import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.BranchExtension
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.DisplacementStep

/-!
# Carrying transversal curves to nearby ones

Closed curves in a surface whose chosen parameters cross transversally are carried, at those
parameters, onto all nearby curves with the same crossings by diffeomorphisms of the surface that
depend smoothly on the curves and start at the identity. They are composed of small displacements
inside finitely many windows.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F] [ChartedSpace H F]
  [IsManifold I ∞ F] {n : ℕ} {C : Type*} [Finite C]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- A smooth family of diffeomorphisms of the surface that is the identity at `z₀`. -/
structure DiffeoFamily (I : ModelWithCorners ℝ E H) (F : Type*) [TopologicalSpace F]
    [ChartedSpace H F] (z₀ : Z) where
  /-- The diffeomorphisms. -/
  toFun : Z × F → F
  /-- Their inverses. -/
  invFun : Z × F → F
  smooth : ContMDiff (𝓘(ℝ, Z).prod I) I ∞ toFun
  smooth_inv : ContMDiff (𝓘(ℝ, Z).prod I) I ∞ invFun
  left_inv : ∀ z x, invFun (z, toFun (z, x)) = x
  right_inv : ∀ z x, toFun (z, invFun (z, x)) = x
  map_base : ∀ x, toFun (z₀, x) = x

/-- The constant family of the identity. -/
def DiffeoFamily.refl (z₀ : Z) : DiffeoFamily I F z₀ where
  toFun := Prod.snd
  invFun := Prod.snd
  smooth := contMDiff_snd
  smooth_inv := contMDiff_snd
  left_inv _ _ := rfl
  right_inv _ _ := rfl
  map_base _ := rfl

omit [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] in
/-- A property of a parameter and a time that holds near `z₀` at all times of the closed periodic
set `B` holds there for all parameters near `z₀`. -/
lemma eventually_forall_periodic_set {z₀ : Z} {B : Set ℝ} (hB : IsClosed B)
    (hBper : ∀ t ∈ B, t - ⌊t⌋ ∈ B) {P : Z → ℝ → Prop}
    (hPper : ∀ z t, P z (t - ⌊t⌋) → P z t)
    (h : ∀ t ∈ B, ∀ᶠ q : Z × ℝ in 𝓝 (z₀, t), P q.1 q.2) :
    ∀ᶠ z in 𝓝 z₀, ∀ t ∈ B, P z t := by
  have hev :=
    (isCompact_Icc.inter_right (s := Icc (0 : ℝ) 1) hB).eventually_forall_of_forall_eventually
    (x₀ := z₀) (P := P) fun t ht => h t ht.2
  filter_upwards [hev] with z hz t ht
  refine hPper z t (hz _ ⟨?_, hBper t ht⟩)
  rw [Int.self_sub_floor]
  exact ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

/-- Curves carried onto their neighbours over a part of the surface are carried there over the
part together with a smaller disc of one further window. -/
theorem IsCrossingSystem.exists_step {g : Fin n → ℝ → F} {A : Set (Fin n × ℝ)}
    {a : C × Bool → Fin n × ℝ} (hsys : IsCrossingSystem I g A a)
    (ha : ∀ c, g (a (c, true)).1 (a (c, true)).2 = g (a (c, false)).1 (a (c, false)).2)
    (hE : Module.finrank ℝ E = 2) {z₀ : Z} {G : Fin n → Z × ℝ → F}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, Z × ℝ) I ∞ (G i))
    (hGper : ∀ i z (t : ℝ) (k : ℤ), G i (z, t + k) = G i (z, t))
    (hG₀ : ∀ i t, G i (z₀, t) = g i t) {φ : ℝ × ℝ → F} (hφ : IsSurfaceWindow I φ) {D : Set F}
    (Ψ : DiffeoFamily I F z₀)
    (hΨ : ∀ᶠ z in 𝓝 z₀, (∀ c, G (a (c, true)).1 (z, (a (c, true)).2) =
        G (a (c, false)).1 (z, (a (c, false)).2)) →
      ∀ p ∈ A, g p.1 p.2 ∈ D → Ψ.toFun (z, g p.1 p.2) = G p.1 (z, p.2)) :
    ∃ Ψ' : DiffeoFamily I F z₀, ∀ᶠ z in 𝓝 z₀, (∀ c, G (a (c, true)).1 (z, (a (c, true)).2) =
        G (a (c, false)).1 (z, (a (c, false)).2)) →
      ∀ p ∈ A, g p.1 p.2 ∈ D ∪ φ '' Metric.ball 0 1 →
        Ψ'.toFun (z, g p.1 p.2) = G p.1 (z, p.2) := by
  let σ : ContDiffBump (0 : ℝ × ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let σF : F → ℝ := fun x => windowExtend φ (fun q : ℝ × ℝ × ℝ => σ q.2) (fun _ => 0) (0, x)
  have hσF : ContMDiff I 𝓘(ℝ) ∞ σF :=
    (contMDiff_windowExtend hφ hE (σ.contDiff.comp contDiff_snd).contMDiff contMDiff_const
      σ.hasCompactSupport.isCompact fun _ u hu =>
        show σ u = 0 from image_eq_zero_of_notMem_tsupport hu).comp
      ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  have hσφ : ∀ u, σF (φ u) = σ u := fun u => windowExtend_of_mem hφ.2.1 _ _ _ _
  set Q : Set F := φ '' Metric.closedBall 0 2
  set O : Set F := φ '' Metric.ball 0 3
  have hQ : IsClosed Q := ((isCompact_closedBall _ _).image hφ.1.continuous).isClosed
  have hO : IsOpen O := (hφ.isOpenEmbedding hE).isOpenMap _ Metric.isOpen_ball
  have hQO : Q ⊆ O := image_mono (Metric.closedBall_subset_ball (by norm_num))
  have hOr : O ⊆ range φ := image_subset_range _ _
  have hσ0 : ∀ x ∉ Q, σF x = 0 := fun x hx => by
    by_cases hr : x ∈ range φ
    · obtain ⟨u, rfl⟩ := hr
      rw [hσφ]
      exact σ.zero_of_le_dist (not_lt.1 fun h => hx ⟨u, le_of_lt (show dist u 0 < 2 from h), rfl⟩)
    · simp [σF, windowExtend, hr]
  have hgfract : ∀ i t, g i (t - ⌊t⌋) = g i t := fun i t => by
    rw [show (⌊t⌋ : ℝ) = ⌊t⌋ * 1 by ring]
    exact (hsys.curve_periodic i).sub_int_mul_eq ⌊t⌋
  have hGfract : ∀ i z t, G i (z, t - ⌊t⌋) = G i (z, t) := fun i z t => by
    rw [show t - (⌊t⌋ : ℝ) = t + ((-⌊t⌋ : ℤ) : ℝ) by push_cast; ring, hGper]
  have hΨg : ∀ i, ContMDiff 𝓘(ℝ, Z × ℝ) I ∞ fun q : Z × ℝ => Ψ.toFun (q.1, g i q.2) := fun i =>
    Ψ.smooth.comp (contDiff_fst.contMDiff.prodMk ((hsys.smooth i).comp contDiff_snd.contMDiff))
  have hnear : ∀ᶠ z in 𝓝 z₀, ∀ i t, g i t ∈ Q →
      G i (z, t) ∈ O ∧ Ψ.toFun (z, g i t) ∈ O := by
    refine eventually_all.2 fun i => ?_
    refine eventually_forall_periodic_set (P := fun z t => G i (z, t) ∈ O ∧
      Ψ.toFun (z, g i t) ∈ O) (hQ.preimage (hsys.smooth i).continuous)
      (fun t ht => by rw [mem_preimage, hgfract]; exact ht)
      (fun z t h => by rwa [hGfract, hgfract] at h) fun t ht => ?_
    exact ((hG i).continuous.continuousAt.eventually (hO.mem_nhds
        (show G i (z₀, t) ∈ O from (hG₀ i t).symm ▸ hQO ht))).and
      ((hΨg i).continuous.continuousAt.eventually (hO.mem_nhds
        (show Ψ.toFun (z₀, g i t) ∈ O from (Ψ.map_base _).symm ▸ hQO ht)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  let β : ContDiffBump z₀ := ⟨δ / 4, δ / 2, by linarith, by linarith⟩
  -- the wanted displacement along the curves
  let f : Fin n → Z × ℝ → ℝ × ℝ := fun i q => (β q.1 * σF (g i q.2)) •
    (Function.invFun φ (G i q) - Function.invFun φ (Ψ.toFun (q.1, g i q.2)))
  have hf : ∀ i, ContDiff ℝ ∞ (f i) := fun i => contMDiff_iff_contDiff.1 fun q => by
    by_cases hq : q.1 ∈ Metric.closedBall z₀ (δ / 2) ∧ g i q.2 ∈ Q
    · obtain ⟨h₁, h₂⟩ := hball (show dist q.1 z₀ < δ by
        linarith [Metric.mem_closedBall.1 hq.1]) i q.2 hq.2
      exact (((β.contDiff.comp contDiff_fst).contMDiff.contMDiffAt).mul
        ((hσF.comp ((hsys.smooth i).comp contDiff_snd.contMDiff)).contMDiffAt)).smul
        (((hφ.contMDiffAt_invFun hE (hOr h₁)).comp q (hG i).contMDiffAt).sub
          ((hφ.contMDiffAt_invFun hE (hOr h₂)).comp q (hΨg i).contMDiffAt))
    · refine (contMDiffAt_const (c := (0 : ℝ × ℝ))).congr_of_eventuallyEq ?_
      rw [not_and_or] at hq
      rcases hq with hq | hq
      · filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
          (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hq)] with w hw
        simp [f, β.zero_of_le_dist (x := w.1) (le_of_lt (not_le.1 hw))]
      · filter_upwards [((hsys.smooth i).continuous.comp
          continuous_snd).continuousAt.preimage_mem_nhds (hQ.isOpen_compl.mem_nhds hq)] with w hw
        have h0 : σF (g i w.2) = 0 := hσ0 _ hw
        simp [f, h0]
  obtain ⟨X, hX, hX₀, hXf⟩ := hsys.exists_extension hE (z₀ := z₀) hf
    (fun i z t k => by
      simp only [f, hGper, show g i (t + k) = g i t by
        simpa using (hsys.curve_periodic i).int_mul k t])
    (fun i t => by simp [f, hG₀, Ψ.map_base])
  obtain ⟨S, R, hS, hR, hRS, hS₀, hSout, hSev⟩ := exists_windowDisplacement hφ hE (z₀ := z₀)
    (Y := fun q => X (q.1, Ψ.invFun (q.1, φ q.2)))
    (contMDiff_iff_contDiff.1 (hX.comp (contDiff_fst.contMDiff.prodMk (Ψ.smooth_inv.comp
      (contDiff_fst.contMDiff.prodMk (hφ.1.comp contDiff_snd.contMDiff))))))
    (fun u => hX₀ _) (isCompact_closedBall (0 : ℝ × ℝ) 3)
  refine ⟨⟨fun q => S (q.1, Ψ.toFun q), fun q => Ψ.invFun (q.1, R q),
    hS.comp (contMDiff_fst.prodMk Ψ.smooth), Ψ.smooth_inv.comp (contMDiff_fst.prodMk hR),
    fun z x => ?_, fun z x => ?_, fun x => ?_⟩, ?_⟩
  · simp only [(hRS z _).1, Ψ.left_inv]
  · simp only [Ψ.right_inv, (hRS z _).2]
  · simp only [Ψ.map_base, hS₀]
  filter_upwards [hΨ, hSev, Metric.closedBall_mem_nhds z₀ β.rIn_pos] with z hz hSz hzβ hgood p hp hD
  have hβ1 : β z = 1 := β.one_of_mem_closedBall hzβ
  have hzδ : dist z z₀ < δ := by
    have : dist z z₀ ≤ δ / 4 := hzβ
    linarith
  have hgoodf : ∀ c, f (a (c, true)).1 (z, (a (c, true)).2) =
      f (a (c, false)).1 (z, (a (c, false)).2) := fun c => by simp only [f, ha c, hgood c]
  have hXp := hXf z hgoodf p hp
  have hY : ∀ u, φ u = Ψ.toFun (z, g p.1 p.2) →
      X (z, Ψ.invFun (z, φ u)) = f p.1 (z, p.2) := fun u hu => by rw [hu, Ψ.left_inv, hXp]
  show S (z, Ψ.toFun (z, g p.1 p.2)) = G p.1 (z, p.2)
  by_cases hQp : g p.1 p.2 ∈ Q
  · obtain ⟨h₁, h₂⟩ := hball hzδ p.1 p.2 hQp
    obtain ⟨u, hu, hue⟩ := h₂
    rw [← hue, (hSz u).2 (Metric.ball_subset_closedBall hu), hY u hue]
    simp only [f, hβ1, one_mul, ← hue, hφ.invFun_apply]
    rcases hD with hD | ⟨w, hw, hwe⟩
    · rw [← hz hgood p hp hD, ← hue, hφ.invFun_apply, sub_self, smul_zero, add_zero]
    · rw [show σF (g p.1 p.2) = 1 by
        rw [← hwe, hσφ]
        exact σ.one_of_mem_closedBall (Metric.ball_subset_closedBall hw), one_smul, add_sub_cancel,
        IsSurfaceWindow.apply_invFun (hOr h₁)]
  · have hp0 : f p.1 (z, p.2) = 0 := by simp [f, hσ0 _ hQp]
    have hD' : g p.1 p.2 ∈ D := hD.resolve_right fun h =>
      hQp (image_mono (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by norm_num))) h)
    rw [← hz hgood p hp hD']
    by_cases hr : Ψ.toFun (z, g p.1 p.2) ∈ range φ
    · obtain ⟨u, hu⟩ := hr
      rw [← hu]
      exact (hSz u).1 ((hY u hu).trans hp0)
    · exact hSout z _ hr

/-- The curves of a crossing system are carried, at the chosen parameters, onto nearby curves
that agree at the listed crossings by a smooth family of diffeomorphisms of the surface. -/
theorem IsCrossingSystem.exists_deformation {g : Fin n → ℝ → F} {A : Set (Fin n × ℝ)}
    {a : C × Bool → Fin n × ℝ} (hsys : IsCrossingSystem I g A a)
    (ha : ∀ c, g (a (c, true)).1 (a (c, true)).2 = g (a (c, false)).1 (a (c, false)).2)
    (hE : Module.finrank ℝ E = 2) {z₀ : Z} {G : Fin n → Z × ℝ → F}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, Z × ℝ) I ∞ (G i))
    (hGper : ∀ i z (t : ℝ) (k : ℤ), G i (z, t + k) = G i (z, t))
    (hG₀ : ∀ i t, G i (z₀, t) = g i t) :
    ∃ Ψ : DiffeoFamily I F z₀, ∀ᶠ z in 𝓝 z₀, (∀ c, G (a (c, true)).1 (z, (a (c, true)).2) =
        G (a (c, false)).1 (z, (a (c, false)).2)) →
      ∀ p ∈ A, Ψ.toFun (z, g p.1 p.2) = G p.1 (z, p.2) := by
  let K : Set F := ⋃ i, g i '' (Icc 0 1 ∩ Prod.mk i ⁻¹' A)
  have hK : IsCompact K := isCompact_iUnion fun i =>
    (isCompact_Icc.inter_right (hsys.closed.preimage (by fun_prop))).image
      (hsys.smooth i).continuous
  have hgK : ∀ p ∈ A, g p.1 p.2 ∈ K := fun p hp => mem_iUnion.2 ⟨p.1, Int.fract p.2,
    ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by
      have := hsys.periodic p hp (-⌊p.2⌋)
      show (p.1, Int.fract p.2) ∈ A
      rwa [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor] at this⟩, by
    rw [← Int.self_sub_floor, show (⌊p.2⌋ : ℝ) = ⌊p.2⌋ * 1 by ring]
    exact (hsys.curve_periodic p.1).sub_int_mul_eq ⌊p.2⌋⟩
  have hwin : ∀ x ∈ K, ∃ φ : ℝ × ℝ → F, IsSurfaceWindow I φ ∧ φ 0 = x := fun x hx => by
    obtain ⟨i, t, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨φ, hφ, h0, -⟩ := exists_isSurfaceWindow hE (hsys.interior (i, t) ht) univ_mem
    exact ⟨φ, hφ, h0⟩
  suffices ∃ D : Set F, K ⊆ D ∧ ∃ Ψ : DiffeoFamily I F z₀, ∀ᶠ z in 𝓝 z₀,
      (∀ c, G (a (c, true)).1 (z, (a (c, true)).2) =
        G (a (c, false)).1 (z, (a (c, false)).2)) →
      ∀ p ∈ A, g p.1 p.2 ∈ D → Ψ.toFun (z, g p.1 p.2) = G p.1 (z, p.2) by
    obtain ⟨D, hD, Ψ, hΨ⟩ := this
    exact ⟨Ψ, hΨ.mono fun z hz hgood p hp => hz hgood p hp (hD (hgK p hp))⟩
  -- the compact set is covered by finitely many windows
  choose! φ hφ hφ0 using hwin
  obtain ⟨s, hsK, hcov⟩ := hK.elim_nhds_subcover (fun x => φ x '' Metric.ball 0 1) fun x hx => by
    have h := image_mem_map (m := φ x) (Metric.ball_mem_nhds (0 : ℝ × ℝ) one_pos)
    rwa [((hφ x hx).isOpenEmbedding hE).map_nhds_eq, hφ0 x hx] at h
  refine ⟨_, hcov, ?_⟩
  clear hcov
  classical
  induction s using Finset.induction with
  | empty => exact ⟨DiffeoFamily.refl z₀, Eventually.of_forall fun z _ p _ h => by simp at h⟩
  | insert x s hxs ih =>
    obtain ⟨Ψ, hΨ⟩ := ih fun y hy => hsK y (Finset.mem_insert_of_mem hy)
    obtain ⟨Ψ', hΨ'⟩ := hsys.exists_step ha hE hG hGper hG₀
      (hφ x (hsK x (Finset.mem_insert_self x s))) Ψ hΨ
    rw [Finset.set_biUnion_insert, Set.union_comm]
    exact ⟨Ψ', hΨ'⟩

end Canon
