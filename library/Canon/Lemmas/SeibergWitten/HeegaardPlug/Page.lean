/-
The lines of a three-manifold with a Heegaard plug that run through the Heegaard surface.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Spread
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Back
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Core

/-!
# The lines through the surface

* `SeibergWitten.HeegaardPlug.Plug.exists_page`: the lines of the plug and those near it are
  coordinates, with values in the product of an interval and the surface without the basepoint.
-/

open Filter HeegaardFloer Manifold Metric Set Topology
open FurtherProofs.ContactClass.Stein (mem_maximalAtlas_real)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The inversion of the plane is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_inv {p : ℂ × ℝ} (hp : p.1 ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ (fun p : ℂ × ℝ => (p.1⁻¹, p.2)) p := by
  have ho : IsOpen {p : ℂ × ℝ | p.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
  have h : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ (fun p : ℂ × ℝ => (p.1⁻¹, p.2)) {p | p.1 ≠ 0} :=
    ContDiffOn.contMDiffOn fun p hp =>
      ((contDiffAt_fst.inv hp).prodMk contDiffAt_snd).contDiffWithinAt
  exact ⟨{ toFun := fun p => (p.1⁻¹, p.2)
           invFun := fun p => (p.1⁻¹, p.2)
           source := {p | p.1 ≠ 0}
           target := {p | p.1 ≠ 0}
           map_source' := fun _ => inv_ne_zero
           map_target' := fun _ => inv_ne_zero
           left_inv' := fun p _ => Prod.ext (inv_inv p.1) rfl
           right_inv' := fun p _ => Prod.ext (inv_inv p.1) rfl
           open_source := ho
           open_target := ho
           contMDiffOn_toFun := h
           contMDiffOn_invFun := h }, hp, fun _ _ => rfl⟩

variable {M X S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) X} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} {β : OpenPartialHomeomorph (ℂ × ℝ) X}
  {T s : ℝ} {E : Ellipsoid o' T}

/-- The lines through the surface are coordinates. -/
theorem Plug.exists_page (hT : 6 < T) (hs : 0 < s) (hs1 : s < 1 / 8)
    (hβ : E.IsBox s β) (P : Plug o ι a b c μ β) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hct : closedBall 0 2 ⊆ c.target)
    (hca : ∀ i, Disjoint (range (a i)) (c.symm '' closedBall 0 2))
    (hcb : ∀ i, Disjoint (range (b i)) (c.symm '' closedBall 0 2)) :
    ∃ page : OpenPartialHomeomorph (S × ℝ) M,
      IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) page ∧
      page.source = pageDomain a b {c.symm 0} (3 / 4) (9 / 4) ∧
      (∀ q ∈ P.strip.source, q.2 ∈ Ioo (3 / 4) (9 / 4) → page q = P.strip q) ∧
      ∀ w ≠ 0, ‖w‖ < 2 → ∀ t ∈ Ioo (3 / 4) (9 / 4),
        page (c.symm w, t) = P.outer (E.line (1 / 2 + s * w⁻¹, t)) := by
  classical
  let F (p : ℂ × ℝ) : M := P.outer (E.line (1 / 2 + s * p.1⁻¹, p.2))
  let f (q : S × ℝ) : M := if q.1 ∈ c.symm '' closedBall 0 1 then F (c q.1, q.2) else P.strip q
  let V : Set (ℂ × ℝ) := {p | p.1 ≠ 0 ∧ ‖p.1‖ < 2 ∧ p.2 ∈ Ioo (3 / 4) (9 / 4)}
  have hct' {w : ℂ} (hw : ‖w‖ < 2) : w ∈ c.target := hct (mem_closedBall_zero_iff.2 hw.le)
  have h1 (q : S × ℝ) (hq : q ∈ P.strip.source) : f q = P.strip q := by
    rw [P.strip_source] at hq
    exact if_neg hq.1
  have h2 (p : ℂ × ℝ) (hp : p ∈ V) : f (c.symm p.1, p.2) = F p := by
    by_cases h : ‖p.1‖ ≤ 1
    · refine (if_pos ⟨p.1, mem_closedBall_zero_iff.2 h, rfl⟩).trans ?_
      rw [c.right_inv (hct' hp.2.1)]
    · have h0 : c.symm p.1 ∉ c.symm '' closedBall 0 1 := by
        rintro ⟨w, hw, hw'⟩
        have hw := mem_closedBall_zero_iff.1 hw
        exact h (c.symm.injOn (hct' (hw.trans_lt one_lt_two)) (hct' hp.2.1) hw' ▸ hw)
      have h3 : 1 < ‖p.1‖ := not_le.1 h
      refine (if_neg h0).trans ((P.strip_outer p.1 h3 hp.2.1 p.2 ⟨by linarith [hp.2.2.1],
        by linarith [hp.2.2.2]⟩).trans (congrArg P.outer (hβ.apply (p.1⁻¹, p.2) ?_)))
      refine hβ.cylinder_subset hs hs1 ⟨?_, by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩
      rw [mem_closedBall_zero_iff, norm_inv]
      exact inv_le_one_of_one_le₀ h3.le
  have hV : IsOpen V := (isOpen_ne_fun continuous_fst continuous_const).inter
    ((isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_Ioo.preimage continuous_snd))
  have hF (p : ℂ × ℝ) (hp : p ∈ V) : E.line (1 / 2 + s * p.1⁻¹, p.2) ∈ P.outer.source := by
    refine P.line_mem_source (q := (p.1⁻¹, p.2)) hs hs1 hβ (by linarith [hp.2.2.1])
      (by linarith [hp.2.2.2]) fun _ => ?_
    rw [norm_inv, one_div]
    exact inv_strictAnti₀ (norm_pos_iff.2 hp.1) hp.2.1
  have hFd (p : ℂ × ℝ) (hp : p ∈ V) :
      IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ F p := by
    have h := ((isLocalDiffeomorphAt_inv hp.1).comp (𝓡 3) X
      (E.isLocalDiffeomorphAt_scale hs (p.1⁻¹, p.2))).comp (𝓡 3) M
        (P.isSmoothChart_outer.isLocalDiffeomorphAt (hF p hp))
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  have hne (q : S × ℝ) (hq : q ∈ P.strip.source) (p : ℂ × ℝ) (hp : p ∈ V) (hp1 : ‖p.1‖ ≤ 1) :
      P.strip q ≠ F p := by
    intro h
    have h3 : core β P.outer ∈ 𝓝 (F p) :=
      h ▸ mem_interior_iff_mem_nhds.1 (P.strip_target (P.strip.map_source hq))
    have h4 : Tendsto (fun r : ℝ => ((r * p.1 : ℂ), p.2)) (𝓝[<] 1) (𝓝 p) := by
      have h : Continuous fun r : ℝ => ((r * p.1 : ℂ), p.2) :=
        (Complex.continuous_ofReal.mul continuous_const).prodMk continuous_const
      simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
    obtain ⟨r, h5, h6, h7⟩ := ((h4.eventually ((hFd p hp).contMDiffAt.continuousAt h3)).and
      (Ioo_mem_nhdsLT zero_lt_one)).exists
    have h8 : ‖(r * p.1 : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h6.le]
      nlinarith [norm_nonneg p.1]
    have h9 : ((r * p.1 : ℂ), p.2) ∈ V :=
      ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 h6.ne') hp.1, h8.trans one_lt_two, hp.2.2⟩
    obtain ⟨u, hu, hu'⟩ := P.exists_of_mem_core (hF _ h9) h5
    rw [hβ.apply u (hβ.cylinder_subset hs hs1 hu.1)] at hu'
    obtain rfl := E.eq_of_scale_eq (q := ((r * p.1 : ℂ)⁻¹, p.2)) hs hu'
      (abs_lt.2 ⟨by linarith [hu.1.2.2, hp.2.2.1], by linarith [hu.1.2.1, hp.2.2.2]⟩)
    have h10 := mem_closedBall_zero_iff.1 hu.1.1
    rw [norm_inv] at h10
    exact (inv_le_one₀ (norm_pos_iff.2 h9.1)).1 h10 |>.not_gt h8
  have hU (q : S × ℝ) (hq : q ∈ pageDomain a b {c.symm 0} (3 / 4) (9 / 4)) :
      q ∈ P.strip.source ∨ ∃ p ∈ V, ‖p.1‖ ≤ 1 ∧ (c.symm p.1, p.2) = q := by
    by_cases h : q.1 ∈ c.symm '' closedBall 0 1
    · obtain ⟨w, hw, hwq⟩ := h
      have hw := mem_closedBall_zero_iff.1 hw
      exact .inr ⟨(w, q.2), ⟨fun h0 : w = 0 => hq.1 (h0 ▸ hwq.symm), hw.trans_lt one_lt_two,
        hq.2.1⟩, hw, Prod.ext hwq rfl⟩
    · rw [P.strip_source]
      exact .inl ⟨h, ⟨by linarith [hq.2.1.1], by linarith [hq.2.1.2]⟩, hq.2.2⟩
  have hW (p : ℂ × ℝ) (hp : p ∈ V) :
      (c.symm p.1, p.2) ∈ pageDomain a b {c.symm 0} (3 / 4) (9 / 4) := by
    have h : c.symm p.1 ∈ c.symm '' closedBall 0 2 :=
      mem_image_of_mem _ (mem_closedBall_zero_iff.2 hp.2.1.le)
    exact ⟨fun h0 => hp.1 (c.symm.injOn (hct' hp.2.1) (hct' (by simp)) h0), hp.2.2,
      fun _ i h' => disjoint_left.1 (hca i) h' h, fun _ i h' => disjoint_left.1 (hcb i) h' h⟩
  let d := c.symm.prod (OpenPartialHomeomorph.refl ℝ)
  have hd (p : ℂ × ℝ) (hp : p ∈ V) : p ∈ d.source := ⟨hct' hp.2.1, trivial⟩
  have ho : IsOpen (pageDomain a b {c.symm 0} (3 / 4) (9 / 4)) := by
    refine isOpen_iff_mem_nhds.2 fun q hq => ?_
    obtain h | ⟨p, hp, -, rfl⟩ := hU q hq
    · filter_upwards [P.strip.open_source.mem_nhds h,
        (isOpen_Ioo.preimage continuous_snd).mem_nhds hq.2.1] with q' h3 h4
      rw [P.strip_source] at h3
      exact ⟨fun h0 => h3.1 (h0 ▸ mem_image_of_mem _ (by simp)), h4, h3.2.2⟩
    · refine mem_of_superset (d.image_mem_nhds (hd p hp) (hV.mem_nhds hp)) ?_
      rintro _ ⟨p', hp', rfl⟩
      exact hW p' hp'
  have : Nonempty S := ⟨c.symm 0⟩
  have hinj : InjOn f (pageDomain a b {c.symm 0} (3 / 4) (9 / 4)) := by
    intro q hq q' hq' h
    obtain h3 | ⟨p, hp, hp1, rfl⟩ := hU q hq <;> obtain h4 | ⟨p', hp', hp1', rfl⟩ := hU q' hq'
    · rw [h1 q h3, h1 q' h4] at h
      exact P.strip.injOn h3 h4 h
    · rw [h1 q h3, h2 p' hp'] at h
      exact (hne q h3 p' hp' hp1' h).elim
    · rw [h1 q' h4, h2 p hp] at h
      exact (hne q' h4 p hp hp1 h.symm).elim
    · rw [h2 p hp, h2 p' hp'] at h
      obtain ⟨h3, h4⟩ := Prod.mk.inj (E.eq_of_scale_eq (p := (p.1⁻¹, p.2)) (q := (p'.1⁻¹, p'.2)) hs
        (P.outer.injOn (hF p hp) (hF p' hp') h)
        (abs_lt.2 ⟨by linarith [hp.2.2.2, hp'.2.2.1], by linarith [hp.2.2.1, hp'.2.2.2]⟩))
      rw [inv_injective h3, h4]
  have hdiff (q : S × ℝ) (hq : q ∈ pageDomain a b {c.symm 0} (3 / 4) (9 / 4)) :
      IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f q := by
    obtain h | ⟨p, hp, -, rfl⟩ := hU q hq
    · refine isLocalDiffeomorphAt_congr_of_eventuallyEq
        (P.isSmoothChart_strip.isLocalDiffeomorphAt h) ?_
      filter_upwards [P.strip.open_source.mem_nhds h] with q' hq' using (h1 q' hq').symm
    · have h3 : IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) d := by
        have hc' := mem_maximalAtlas_real hc
        exact ⟨(contMDiffOn_symm_of_mem_maximalAtlas hc').prodMap contMDiffOn_id,
          (contMDiffOn_of_mem_maximalAtlas hc').prodMap contMDiffOn_id⟩
      refine isLocalDiffeomorphAt_of_eventually_comp_eq (j := d) (w := p)
        (h3.isLocalDiffeomorphAt (hd p hp)) (hFd p hp) ?_
      filter_upwards [hV.mem_nhds hp] with p' hp' using h2 p' hp'
  obtain ⟨page, h3, h4, h5⟩ := exists_isSmoothChart ho hinj hdiff
  refine ⟨page, h3, h4, fun q hq _ => (congrFun h5 q).trans (h1 q hq), fun w hw hw' t ht => ?_⟩
  exact (congrFun h5 _).trans (h2 (w, t) ⟨hw, hw', ht⟩)

end SeibergWitten.HeegaardPlug
