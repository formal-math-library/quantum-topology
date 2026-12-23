import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.TubeSystem
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SlamDunk
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Moving the cores of one system of tubes off those of another

Inside a tube the second system meets only a null set of disc coordinates. Moving the disc of each
tube of the first system by a compactly supported diffeomorphism moves its cores off the second.

## Main results

* `Canon.IsTubeSystem.exists_displacement`, `Canon.IsTubeSystem.exists_disc_avoiding_finite`
-/

noncomputable section

open Set Filter Function Topology Module
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n m : ℕ} {σ : Fin n → ℝ × ℂ → M} {τ : Fin m → ℝ × ℂ → M}

/-- A diffeomorphism of the plane, the identity far out, carrying the origin to a given point. -/
theorem exists_planeMove {a : ℂ} (ha : a ≠ 0) :
    ∃ (g : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (R : ℝ), g 0 = a ∧ ∀ x, R < ‖x‖ → g x = x := by
  obtain ⟨g, R, -, hg, -, hfar, -⟩ := SlamDunk.exists_discShift
  let L : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
    { toEquiv := Equiv.mulLeft₀ (-a) (neg_ne_zero.2 ha)
      contMDiff_toFun := (contDiff_const.mul contDiff_id).contMDiff
      contMDiff_invFun := (contDiff_const.mul contDiff_id).contMDiff }
  refine ⟨L.symm.trans (g.trans L), ‖a‖ * R, ?_, fun x hx => ?_⟩
  · change -a * g ((-a)⁻¹ * 0) = a
    rw [mul_zero, hg 0 (by simp)]
    ring
  · change -a * g ((-a)⁻¹ * x) = x
    rw [hfar _ ?_, mul_inv_cancel_left₀ (neg_ne_zero.2 ha)]
    rw [norm_mul, norm_inv, norm_neg, le_inv_mul_iff₀ (norm_pos_iff.2 ha)]
    exact hx.le

namespace IsTubeSystem

omit [IsManifold (𝓡 3) ∞ M] in
/-- The disc coordinates at which countably many smooth curves meet a tube avoid some nonzero
point. -/
theorem exists_disc_avoiding_curves (h : IsTubeSystem σ) {ι : Type*} [Countable ι]
    {c : ι → ℝ → M} (hc : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c j)) (i : Fin n) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ s j t, σ i (s, a) ≠ c j t := by
  classical
  let f : ι → ℝ → ℂ := fun j t =>
    if hex : ∃ p, σ i p = c j t then hex.choose.2 else 0
  let U : ι → Set ℝ := fun j => {t | c j t ∈ range (σ i)}
  have hf : ∀ j s (a : ℂ) t, σ i (s, a) = c j t → f j t = a := fun j s a t e => by
    have hex : ∃ p, σ i p = c j t := ⟨_, e⟩
    change dite _ _ _ = a
    rw [dif_pos hex]
    exact (h.eq_imp i i _ _ (hex.choose_spec.trans e.symm)).2.1
  have hsmooth : ∀ j, ∀ t ∈ U j, ContDiffAt ℝ 1 (f j) t := by
    rintro j t ⟨p, hp⟩
    obtain ⟨Φ, hpΦ, hΦ⟩ := h.isLocalDiffeomorph i p
    have ht : c j t ∈ Φ.target := by
      rw [← hp, hΦ hpΦ]
      exact Φ.map_source hpΦ
    have hg : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun t => (Φ.symm (c j t)).2) t :=
      (contDiff_snd.contMDiff _).comp t
        ((Φ.symm.contMDiffOn_toFun.contMDiffAt (Φ.open_target.mem_nhds ht)).comp t (hc j t))
    refine ((hg.congr_of_eventuallyEq ?_).of_le (by simp)).contDiffAt
    filter_upwards [(hc j).continuous.continuousAt.preimage_mem_nhds
      (Φ.open_target.mem_nhds ht)] with t' ht'
    refine hf j (Φ.symm (c j t')).1 _ t' ?_
    rw [Prod.mk.eta, hΦ (Φ.symm.map_source ht')]
    exact Φ.right_inv ht'
  have hdim : dimH ((⋃ j, f j '' U j) ∪ {0}) < finrank ℝ ℂ := by
    rw [dimH_union, dimH_singleton, max_eq_left zero_le, dimH_iUnion]
    calc ⨆ j, dimH (f j '' U j) ≤ 1 := iSup_le fun j => ?_
      _ < finrank ℝ ℂ := by simp [Complex.finrank_real_complex]
    refine (dimH_image_le_of_locally_lipschitzOn fun t ht => ?_).trans
      ((dimH_mono (subset_univ _)).trans (Real.dimH_univ_eq_finrank ℝ).le) |>.trans (by simp)
    obtain ⟨C, u, hu, hC⟩ := (hsmooth j t ht).exists_lipschitzOnWith
    exact ⟨C, u, mem_nhdsWithin_of_mem_nhds hu, hC⟩
  obtain ⟨a, ha⟩ := (dense_compl_of_dimH_lt_finrank hdim).nonempty
  simp only [mem_compl_iff, mem_union, mem_singleton_iff, not_or] at ha
  exact ⟨a, ha.2, fun s j t e => ha.1 (mem_iUnion.2 ⟨j, t, ⟨_, e⟩, hf j s a t e⟩)⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The disc coordinates at which the cores of a second system meet a tube avoid some nonzero
point. -/
theorem exists_disc_avoiding (h : IsTubeSystem σ) (h' : IsTubeSystem τ) (i : Fin n) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ s j t, σ i (s, a) ≠ τ j (t, 0) :=
  h.exists_disc_avoiding_curves (c := fun j t => τ j (t, 0))
    (fun j => (h'.isLocalDiffeomorph j).contMDiff.comp
      (contMDiff_id.prodMk_space contMDiff_const)) i

/-- If in each tube some nonzero disc coordinate avoids a set, an orientation-preserving
diffeomorphism moves the cores off that set. -/
theorem exists_displacement_of_avoiding [T2Space M] (o : ManifoldOrientation (𝓡 3) M)
    (h : IsTubeSystem σ) {X : Set M}
    (hX : ∀ i, ∃ a : ℂ, a ≠ 0 ∧ ∀ s, σ i (s, a) ∉ X) :
    ∃ f : M → M, Bijective f ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f ∧
      (∀ x, PreservesOrientationAt o o f x) ∧ Disjoint (f '' tubeCores σ) X := by
  classical
  choose a ha0 ha using hX
  choose g R hg0 hgR using fun i => exists_planeMove (ha0 i)
  let f : M → M := fun x => if hex : ∃ q : Fin n × (ℝ × ℂ), σ q.1 q.2 = x then
    σ hex.choose.1 (hex.choose.2.1, g hex.choose.1 hex.choose.2.2) else x
  have hfσ : ∀ i p, f (σ i p) = σ i (p.1, g i p.2) := fun i p => by
    have hex : ∃ q : Fin n × (ℝ × ℂ), σ q.1 q.2 = σ i p := ⟨(i, p), rfl⟩
    change dite _ _ _ = _
    rw [dif_pos hex]
    obtain ⟨hi, hz, hk⟩ := h.eq_imp _ _ _ _ hex.choose_spec
    exact h.congr_apply ⟨hi, by rw [hi, hz], hk⟩
  have hfout : ∀ x, (∀ i, x ∉ range (σ i)) → f x = x := fun x hx =>
    dif_neg fun ⟨q, hq⟩ => hx q.1 ⟨q.2, hq⟩
  have hinj : Injective f := by
    intro x y e
    by_cases hx : ∃ i, x ∈ range (σ i) <;> by_cases hy : ∃ i, y ∈ range (σ i)
    · obtain ⟨i, p, rfl⟩ := hx
      obtain ⟨j, q, rfl⟩ := hy
      rw [hfσ, hfσ] at e
      obtain ⟨rfl, hz, hk⟩ := h.eq_imp _ _ _ _ e
      exact h.congr_apply ⟨rfl, (g i).injective hz, hk⟩
    · obtain ⟨i, p, rfl⟩ := hx
      rw [hfσ, hfout y (fun j hj => hy ⟨j, hj⟩)] at e
      exact (hy ⟨i, _, e⟩).elim
    · obtain ⟨i, p, rfl⟩ := hy
      rw [hfσ, hfout x (fun j hj => hx ⟨j, hj⟩)] at e
      exact (hx ⟨i, _, e.symm⟩).elim
    · rwa [hfout x (fun j hj => hx ⟨j, hj⟩), hfout y (fun j hj => hy ⟨j, hj⟩)] at e
  have hsurj : Surjective f := by
    intro y
    by_cases hy : ∃ i, y ∈ range (σ i)
    · obtain ⟨i, p, rfl⟩ := hy
      exact ⟨σ i (p.1, (g i).symm p.2), by rw [hfσ, (g i).apply_symm_apply]⟩
    · exact ⟨y, hfout y fun j hj => hy ⟨j, hj⟩⟩
  set C : Set M := ⋃ i, σ i '' (univ ×ˢ Metric.closedBall 0 (R i))
  have hC : IsClosed C :=
    (isCompact_iUnion fun i => h.isCompact_image i (isCompact_closedBall 0 (R i))).isClosed
  have hCid : ∀ x ∉ C, f x = x := fun x hx => by
    by_cases hr : ∃ i, x ∈ range (σ i)
    · obtain ⟨i, p, rfl⟩ := hr
      rw [hfσ, hgR i _ (lt_of_not_ge fun hp => hx (mem_iUnion.2
        ⟨i, p, ⟨mem_univ _, mem_closedBall_zero_iff.2 hp⟩, rfl⟩))]
    · exact hfout x fun j hj => hr ⟨j, hj⟩
  have hout : ∀ x, (∀ i, x ∉ range (σ i)) → x ∉ C := fun x hx hm => by
    obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hm
    exact hx i ⟨p, hp⟩
  have hld : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f := fun x => by
    by_cases hr : ∃ i, x ∈ range (σ i)
    · obtain ⟨i, p, rfl⟩ := hr
      refine (h.isLocalDiffeomorph i p).of_comp_right ?_
      rw [show f ∘ σ i = σ i ∘ fun q : ℝ × ℂ => (q.1, g i q.2) from funext (hfσ i)]
      let G : (ℝ × ℂ) ≃ₘ⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ) :=
        { toEquiv := (Equiv.refl ℝ).prodCongr (g i).toEquiv
          contMDiff_toFun := (contDiff_fst.prodMk
            ((contMDiff_iff_contDiff.1 (g i).contMDiff).comp contDiff_snd)).contMDiff
          contMDiff_invFun := (contDiff_fst.prodMk
            ((contMDiff_iff_contDiff.1 (g i).symm.contMDiff).comp contDiff_snd)).contMDiff }
      exact (G.isLocalDiffeomorph p).comp _ _ (h.isLocalDiffeomorph i _)
    · refine ((Diffeomorph.refl (𝓡 3) M ∞).isLocalDiffeomorph x).congr_of_eventuallyEq ?_
      filter_upwards [hC.isOpen_compl.mem_nhds (hout x fun j hj => hr ⟨j, hj⟩)] with y hy
      exact hCid y hy
  have hid : ∀ x ∉ C, PreservesOrientationAt o o f x := fun x hx =>
    (preservesOrientationAt_id x).congr (by
      filter_upwards [hC.isOpen_compl.mem_nhds hx] with y hy using hCid y hy)
  refine ⟨f, ⟨hinj, hsurj⟩, hld, fun x => ?_, ?_⟩
  · by_cases hr : ∃ i, x ∈ range (σ i)
    · obtain ⟨i, p, rfl⟩ := hr
      have hcont := (h.isLocalDiffeomorph i).contMDiff.continuous
      refine PreservesOrientationAt.of_isPreconnected (x := σ i (0, ((|R i| + 1 : ℝ) : ℂ)))
        (isPreconnected_range hcont) (fun y _ => (hld y).contMDiffAt.of_le (by simp))
        (fun y _ => bijective_differential (hld y) (by simp)) (mem_range_self _) (hid _ ?_)
        (mem_range_self _)
      intro hm
      obtain ⟨j, q, ⟨-, hq⟩, e⟩ := mem_iUnion.1 hm
      obtain ⟨rfl, hz, -⟩ := h.eq_imp _ _ _ _ e
      rw [mem_closedBall_zero_iff, hz, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)] at hq
      linarith [le_abs_self (R j)]
    · exact hid x (hout x fun j hj => hr ⟨j, hj⟩)
  · refine disjoint_left.2 ?_
    rintro _ ⟨_, hx, rfl⟩ hy
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    rw [hfσ, hg0] at hy
    exact ha i s hy

/-- An orientation-preserving diffeomorphism moves the cores of the first system off the cores of
the second. -/
theorem exists_displacement [T2Space M] (o : ManifoldOrientation (𝓡 3) M) (h : IsTubeSystem σ)
    (h' : IsTubeSystem τ) :
    ∃ f : M → M, Bijective f ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f ∧
      (∀ x, PreservesOrientationAt o o f x) ∧ Disjoint (f '' tubeCores σ) (tubeCores τ) :=
  h.exists_displacement_of_avoiding o fun i => by
    obtain ⟨a, ha0, ha⟩ := h.exists_disc_avoiding h' i
    exact ⟨a, ha0, fun s hm => by
      obtain ⟨j, t, e⟩ := mem_iUnion.1 hm
      exact ha s j t e.symm⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- Some nonzero disc coordinate of a tube avoids finitely many points. -/
theorem exists_disc_avoiding_finite (h : IsTubeSystem σ) {X : Set M} (hX : X.Finite) (i : Fin n) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ s, σ i (s, a) ∉ X := by
  have hsub : ∀ x ∈ X, {a : ℂ | ∃ s, σ i (s, a) = x}.Subsingleton := by
    rintro x - a ⟨s, hs⟩ b ⟨t, ht⟩
    exact (h.eq_imp i i _ _ (hs.trans ht.symm)).2.1
  have hfin : ((⋃ x ∈ X, {a : ℂ | ∃ s, σ i (s, a) = x}) ∪ {0}).Finite :=
    (hX.biUnion fun x hx => (hsub x hx).finite).union (finite_singleton 0)
  obtain ⟨a, ha⟩ := hfin.infinite_compl.nonempty
  simp only [mem_compl_iff, mem_union, mem_singleton_iff, not_or] at ha
  exact ⟨a, ha.2, fun s hm => ha.1 (mem_biUnion hm ⟨s, rfl⟩)⟩

end IsTubeSystem

end Canon
