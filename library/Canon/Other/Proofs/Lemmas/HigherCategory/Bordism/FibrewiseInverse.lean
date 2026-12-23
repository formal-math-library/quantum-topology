import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseCalculus
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TimeProjection

/-!
# The inverse function theorem with a continuous parameter

A map on `E × P` over `P`, smooth along the fibres continuously in the parameter and with
invertible derivative along the fibre at a point, is near that point a homeomorphism over `P`
whose inverse is smooth along the fibres continuously in the parameter.
-/

open Set Filter
open scoped ContDiff Topology NNReal

namespace Canon.Bordism

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {P : Type*} [TopologicalSpace P] {h : E × P → F}
  {U : Set (E × P)}

omit [CompleteSpace F] in
/-- A continuous fibre-preserving right inverse of a map which is smooth along fibres with
invertible derivative is differentiable along fibres to every order. -/
theorem IsSmoothAlongFibres.isContDiffAlongFibres_of_inverse [CompleteSpace E] {V : Set (F × P)}
    (hh : IsSmoothAlongFibres h U) (hU : IsOpen U)
    (hinv : ∀ q ∈ U, ∃ A : E ≃L[ℝ] F, (A : E →L[ℝ] F) = Bordism.fibreDeriv h q)
    {g : F × P → E} (hV : IsOpen V) (hg : ContinuousOn g V)
    (hmap : MapsTo (fun y ↦ (g y, y.2)) V U) (hright : ∀ y ∈ V, h (g y, y.2) = y.1) :
    ∀ k : ℕ, IsContDiffAlongFibres k g V := by
  have hd : ∀ y ∈ V, HasFDerivAt (fun x ↦ g (x, y.2))
      (Bordism.fibreDeriv h (g y, y.2)).inverse y.1 := by
    intro y hy
    obtain ⟨A, hA⟩ := hinv _ (hmap hy)
    rw [← hA, ContinuousLinearMap.inverse_equiv]
    refine HasFDerivAt.of_local_left_inverse (f := fun e ↦ h (e, y.2))
      ((hg.continuousAt (hV.mem_nhds hy)).comp (x := y.1)
        (Continuous.prodMk_left y.2).continuousAt) (hA ▸ hh.hasFDerivAt (hmap hy)) ?_
    exact ((hV.preimage (Continuous.prodMk_left y.2)).eventually_mem hy).mono fun x hx ↦ hright _ hx
  intro k
  induction k with
  | zero => exact (IsContDiffAlongFibres.zero_iff hV).2 hg
  | succ k ih =>
    refine (IsContDiffAlongFibres.succ_iff hV).2
      ⟨hg, fun y hy ↦ (hd y hy).differentiableAt, ?_⟩
    set W : Set (E →L[ℝ] F) := range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F)
    have hD : IsContDiffAlongFibres k (fun y ↦ Bordism.fibreDeriv h (g y, y.2)) V :=
      ((hh.fibreDeriv hU).contDiffAlongFibres k).comp hV hU ih hmap
    have hW : IsOpen W := ContinuousLinearEquiv.isOpen
    have hi : ContDiffOn ℝ k ContinuousLinearMap.inverse W := by
      rintro _ ⟨A, rfl⟩
      exact (contDiffAt_map_inverse A).contDiffWithinAt
    refine ((IsContDiffAlongFibres.of_contDiffOn hW hi).comp hV (hW.prod isOpen_univ) hD
      fun y hy ↦ ⟨hinv _ (hmap hy), trivial⟩).congr hV fun y hy ↦ ?_
    exact (hd y hy).fderiv

/-- A map over the parameters which is smooth and injective on an open set, with invertible
derivatives along fibres there, is a homeomorphism onto an open set with smooth inverse. -/
theorem IsSmoothAlongFibres.exists_openPartialHomeomorph_of_injOn [FiniteDimensional ℝ E]
    [Nonempty (E × P)] (hU : IsOpen U) (hh : IsSmoothAlongFibres h U)
    (hinv : ∀ q ∈ U, ∃ A : E ≃L[ℝ] F, (A : E →L[ℝ] F) = Bordism.fibreDeriv h q)
    (hinj : InjOn (fun x : E × P ↦ (h x, x.2)) U) :
    ∃ G : OpenPartialHomeomorph (E × P) (F × P),
      G.source = U ∧ (∀ x, G x = (h x, x.2)) ∧
        IsSmoothAlongFibres (fun y ↦ (G.symm y).1) G.target := by
  have hcont : ContinuousOn (fun x : E × P ↦ (h x, x.2)) U :=
    hh.continuousOn.prodMk continuous_snd.continuousOn
  have hopen : IsOpenMap (U.domRestrict fun x : E × P ↦ (h x, x.2)) := by
    refine IsOpenMap.of_nhds_le fun x W hW ↦ ?_
    rw [mem_map, nhds_subtype_eq_comap, mem_comap] at hW
    obtain ⟨W₀, hW₀, hsub⟩ := hW
    obtain ⟨A', hA'⟩ := hinv x x.2
    have hsurj : (fderiv ℝ (fun e ↦ h (e, x.1.2)) x.1.1).range = ⊤ := by
      rw [show fderiv ℝ (fun e ↦ h (e, x.1.2)) x.1.1 = (A' : E →L[ℝ] F) from hA'.symm]
      exact LinearMap.range_eq_top.2 A'.surjective
    refine mem_of_superset (hh.image_mem_nhds hU x.2 hsurj
      (inter_mem hW₀ (hU.mem_nhds x.2))) ?_
    rintro _ ⟨z, ⟨hz₀, hzU⟩, rfl⟩
    exact hsub (a := ⟨z, hzU⟩) hz₀
  let G := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hinj.toPartialEquiv (fun x : E × P ↦ (h x, x.2)) U) hcont hopen hU
  refine ⟨G, rfl, fun x ↦ rfl, ?_⟩
  have hGt : ∀ y ∈ G.target, (G.symm y).2 = y.2 ∧ h (G.symm y) = y.1 := fun y hy ↦
    ⟨congrArg Prod.snd (G.right_inv hy), congrArg Prod.fst (G.right_inv hy)⟩
  refine isSmoothAlongFibres_iff_forall.2 (hh.isContDiffAlongFibres_of_inverse hU hinv
    G.open_target (continuous_fst.comp_continuousOn G.continuousOn_symm) (fun y hy ↦ ?_)
    fun y hy ↦ ?_)
  · show ((G.symm y).1, y.2) ∈ U
    rw [← (hGt y hy).1]
    exact G.map_target hy
  · show h ((G.symm y).1, y.2) = y.1
    rw [← (hGt y hy).1]
    exact (hGt y hy).2

/-- The inverse function theorem with a continuous parameter. -/
theorem IsSmoothAlongFibres.exists_openPartialHomeomorph [FiniteDimensional ℝ E] (hU : IsOpen U)
    (hh : IsSmoothAlongFibres h U) {q : E × P} (hq : q ∈ U) (A : E ≃L[ℝ] F)
    (hA : (A : E →L[ℝ] F) = Bordism.fibreDeriv h q) :
    ∃ G : OpenPartialHomeomorph (E × P) (F × P),
      q ∈ G.source ∧ G.source ⊆ U ∧ (∀ x ∈ G.source, G x = (h x, x.2)) ∧
        IsSmoothAlongFibres (fun y ↦ (G.symm y).1) G.target := by
  have : Nonempty (E × P) := ⟨q⟩
  have hDc : ContinuousOn (Bordism.fibreDeriv h) U := (hh.fibreDeriv hU).continuousOn
  set N : ℝ≥0 := ‖(A.symm : F →L[ℝ] E)‖₊
  obtain ⟨c, hc₀, hc⟩ : ∃ c : ℝ≥0, 0 < c ∧ (Subsingleton E ∨ c < N⁻¹) := by
    rcases A.subsingleton_or_nnnorm_symm_pos with hs | hN
    · exact ⟨1, one_pos, Or.inl hs⟩
    · exact ⟨N⁻¹ / 2, by positivity, Or.inr (NNReal.half_lt_self (inv_ne_zero hN.ne'))⟩
  have hev : ∀ᶠ x in 𝓝 q, x ∈ U ∧ ‖Bordism.fibreDeriv h x - (A : E →L[ℝ] F)‖ ≤ c ∧
      Bordism.fibreDeriv h x ∈ range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) := by
    refine (hU.eventually_mem hq).and (Eventually.and ?_ ?_)
    · have := (hDc.continuousAt (hU.mem_nhds hq)).eventually
        (Metric.closedBall_mem_nhds _ (NNReal.coe_pos.2 hc₀))
      exact this.mono fun x hx ↦ by rw [hA]; simpa [dist_eq_norm] using hx
    · exact (hDc.continuousAt (hU.mem_nhds hq)).eventually
        (ContinuousLinearEquiv.isOpen.mem_nhds ⟨A, hA⟩)
  rw [nhds_prod_eq] at hev
  obtain ⟨pE, hpE, pP, hpP, hpp⟩ := eventually_prod_iff.1 hev
  obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.1 hpE
  obtain ⟨B, hBp, hB, hqB⟩ := eventually_nhds_iff.1 hpP
  set S : Set (E × P) := Metric.ball q.1 ε ×ˢ B
  have hS : ∀ x ∈ S, x ∈ U ∧ ‖Bordism.fibreDeriv h x - (A : E →L[ℝ] F)‖ ≤ c ∧
      Bordism.fibreDeriv h x ∈ range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) :=
    fun x hx ↦ hpp (hεA hx.1) (hBp _ hx.2)
  have hSo : IsOpen S := Metric.isOpen_ball.prod hB
  have hinj : InjOn (fun x : E × P ↦ (h x, x.2)) S := by
    rintro ⟨e, s⟩ ⟨he, hs⟩ ⟨e', s'⟩ ⟨he', -⟩ heq
    obtain rfl : s = s' := congrArg Prod.snd heq
    have happ : ApproximatesLinearOn (fun z ↦ h (z, s)) (A : E →L[ℝ] F)
        (Metric.ball q.1 ε) c := by
      intro z hz z' hz'
      exact Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := fun z ↦ h (z, s))
        (fun w hw ↦ (hh.hasFDerivAt (q := (w, s)) (hS (w, s) ⟨hw, hs⟩).1).differentiableAt)
        (fun w hw ↦ (hS (w, s) ⟨hw, hs⟩).2.1) (convex_ball _ _) hz' hz
    exact Prod.ext (happ.injOn hc he he' (congrArg Prod.fst heq)) rfl
  obtain ⟨G, hGs, hG, hGsmooth⟩ := (hh.mono fun x hx ↦ (hS x hx).1)
    |>.exists_openPartialHomeomorph_of_injOn hSo (fun x hx ↦ (hS x hx).2.2) hinj
  exact ⟨G, hGs ▸ ⟨Metric.mem_ball_self hε, hqB⟩, fun x hx ↦ (hS x (hGs ▸ hx)).1, fun x _ ↦ hG x,
    hGsmooth⟩

end Canon.Bordism
