/-
The integral of a form over the fibres of a smooth map.
-/
import Canon.Lemmas.FieldTheory.BVBFV.WedgeIntegralLinear
import Canon.Lemmas.Manifold.CompactCutoff
import Canon.Lemmas.Manifold.DifferentialForm.PullbackComp
import Canon.Lemmas.Manifold.Integral.WedgeNondegenerate
import Canon.Lemmas.Manifold.LocalCohomology.PairingDetection
import Canon.Lemmas.Manifold.Propagator.FormsOn
import Canon.Published3.Manifold.DeRhamPullback

/-!
# Integrals over the fibres of a smooth map

The integral of a form `θ` on `X` over the fibres of a smooth map `f` from `X` to `Y` is the form
`L` on `Y` for which `∫ L ∧ η = ∫ θ ∧ f^* η` for all smooth forms `η`.

## Main definitions

* `Manifold.IsIntegralOverFibres`: the form `L` is the integral of `θ` over the fibres of `f`.

## Main results

* `Manifold.IsIntegralOverFibres.apply_eq`: **uniqueness** in the interior of `Y`.
* `Manifold.IsIntegralOverFibres.integral_prod`: the formula for a product of pulled-back forms.

This file contains lemmas and auxiliary definitions only.
-/

open Function Module Set
open scoped Manifold ContDiff Topology
open Published3.DeRhamForms (of of_apply of_mul_of pullback_of pullbackForm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type v} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] {d r : ℕ}

/-- A smooth form is zero if its products with all smooth forms have integral zero. -/
theorem apply_eq_zero_of_forall_integral_wedgeForms [CompactSpace X] (o : Orientation I X)
    {θ : (x : X) → TangentSpace I x [⋀^Fin r]→L[ℝ] ℝ} (hθ : IsSmoothForm I θ)
    (h : ∀ {s : ℕ} {η : (x : X) → TangentSpace I x [⋀^Fin s]→L[ℝ] ℝ}, IsSmoothForm I η →
      integral I o (wedgeForms θ η) = 0) (x : X) : θ x = 0 := by
  by_contra hne
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (not_lt.1 fun h' =>
    hne (ContinuousAlternatingMap.eq_zero_of_finrank_lt (E := E) h' (θ x)))
  obtain ⟨a, ha⟩ := WedgeAlgebra.exists_wedgeAt_ne_zero (E := E) (p := s)
    (by rw [hs, Nat.add_comm]) hne
  obtain ⟨κ, hκ, rfl, -⟩ :=
    LocalCohomology.exists_isSmoothForm_apply_eq_of_mem_nhds (I := I) (x := x) Filter.univ_mem a
  have h0 : wedgeForms θ κ x = 0 := apply_eq_zero_of_forall_exists_integral_smul_eq_zero o hs.symm
    ((WedgeAlgebra.isSmoothForm_wedgeForms hθ hκ).continuousInCharts I) fun U hU => by
      obtain ⟨g, -, hg⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 hU
      refine ⟨g, g.continuous, fun y => g.nonneg, g.eq_one.trans_ne one_ne_zero,
        fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (hg h), ?_⟩
      refine Eq.trans ?_ (h (IsSmoothForm.fun_smul g.contMDiff hκ))
      exact congrArg _ (funext fun y => (WedgeAlgebra.wedgeAt_smul_right _ _ _).symm)
  exact ha (ContinuousAlternatingMap.ext fun v => (WedgeAlgebra.wedgeAt_comm (E := E) _ _ v).trans
    (smul_eq_zero_of_right _ (DFunLike.congr_fun h0 _)))

variable [SigmaCompactSpace X] {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {Y : Type v} [TopologicalSpace Y] [ChartedSpace G Y]
  [IsManifold J ∞ Y] [T2Space Y]

/-- The form `L` on `Y` is the **integral of the form `θ` over the fibres** of the map `f` from `X`
to `Y`: it is smooth in the interior of `Y`, and for every smooth form `η` on `Y` the integral of
`L ∧ η` is that of `θ ∧ f^* η`. -/
def IsIntegralOverFibres [SigmaCompactSpace Y] (oX : Orientation I X) (oY : Orientation J Y)
    (f : X → Y) (θ : (x : X) → TangentSpace I x [⋀^Fin d]→L[ℝ] ℝ)
    (L : (y : Y) → TangentSpace J y [⋀^Fin r]→L[ℝ] ℝ) : Prop :=
  IsSmoothFormOn J (J.interior Y) L ∧
    ∀ {s : ℕ} {η : (y : Y) → TangentSpace J y [⋀^Fin s]→L[ℝ] ℝ}, IsSmoothForm J η →
      integral J oY (wedgeForms L η) = integral I oX (wedgeForms θ (pullback I J f η))

variable {oX : Orientation I X} {oY : Orientation J Y} {f : X → Y}
  {θ : (x : X) → TangentSpace I x [⋀^Fin d]→L[ℝ] ℝ}
  {L L' : (y : Y) → TangentSpace J y [⋀^Fin r]→L[ℝ] ℝ}

/-- **Uniqueness**: in the interior two integrals of a form over the fibres are the same. -/
theorem IsIntegralOverFibres.apply_eq [CompactSpace Y] (h : IsIntegralOverFibres oX oY f θ L)
    (h' : IsIntegralOverFibres oX oY f θ L') {y : Y} (hy : y ∈ J.interior Y) : L y = L' y := by
  obtain ⟨χ, hχ, -, hχW, hχ1, -⟩ := exists_contMDiff_eq_one_nhdsSet J (isCompact_singleton (x := y))
    (ModelWithCorners.isOpen_interior (n := ∞) (by simp)) (singleton_subset_iff.2 hy)
  have hs {L : (y : Y) → TangentSpace J y [⋀^Fin r]→L[ℝ] ℝ}
      (h : IsIntegralOverFibres oX oY f θ L) : IsSmoothForm J fun y => χ y • L y :=
    IsSmoothFormOn.isSmoothForm (IsSmoothFormOn.fun_smul (U := J.interior Y)
      (h.1.mono inter_subset_right) hχ hχW)
  have hi {L : (y : Y) → TangentSpace J y [⋀^Fin r]→L[ℝ] ℝ} (h : IsIntegralOverFibres oX oY f θ L)
      {s : ℕ} {η : (y : Y) → TangentSpace J y [⋀^Fin s]→L[ℝ] ℝ} (hη : IsSmoothForm J η) :
      integral J oY (wedgeForms (fun y => χ y • L y) η) =
        integral I oX (wedgeForms θ (pullback I J f fun y => χ y • η y)) := by
    refine Eq.trans (congrArg _ (funext fun y => ?_)) (h.2 (IsSmoothForm.fun_smul hχ hη))
    exact (WedgeAlgebra.wedgeAt_smul_left _ _ _).trans (WedgeAlgebra.wedgeAt_smul_right _ _ _).symm
  have h0 := apply_eq_zero_of_forall_integral_wedgeForms oY ((hs h).add ((hs h').const_smul (-1)))
    (fun hη => by
      rw [BVBFV.integral_wedgeForms_add_left oY (hs h) ((hs h').const_smul (-1)) hη,
        BVBFV.integral_wedgeForms_smul_left, hi h hη, hi h' hη]
      ring) y
  have h1 : χ y = 1 := hχ1.self_of_nhdsSet y rfl
  have h2 : χ y • L y + (-1 : ℝ) • χ y • L' y = 0 := h0
  rwa [h1, one_smul, one_smul, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h2

variable {F' : Type u} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {G' : Type*} [TopologicalSpace G']
  {K : ModelWithCorners ℝ F' G'} {Z : Type v} [TopologicalSpace Z] [ChartedSpace G' Z]
  [IsManifold K ∞ Z]

/-- The integral of the part of top degree of a homogeneous form. -/
theorem integral_of_apply (o : Orientation I X) (α : smoothForms I X d) {D : ℕ}
    (hD : D = finrank ℝ E) : integral I o (of I X d α D).1 = integral I o α.1 := by
  by_cases h : d = D
  · rw [← h, of_apply]
  · rw [show of I X d α D = 0 from DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), integral, integral,
      dif_pos hD, dif_neg (hD ▸ h)]
    exact finsum_eq_zero_of_forall_eq_zero fun c =>
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y _ => smul_zero _

/-- **The integral over the fibres times pulled-back forms**: forms on a third manifold are pulled
back along maps `g a` from `Y`, and along their composites `g' a` with `f`. -/
theorem IsIntegralOverFibres.integral_prod [SigmaCompactSpace Y] {f : C^∞⟮I, X; J, Y⟯}
    {θ : smoothForms I X d} (h : IsIntegralOverFibres oX oY f θ.1 L) {k : ℕ}
    {g : Fin k → C^∞⟮J, Y; K, Z⟯} {g' : Fin k → C^∞⟮I, X; K, Z⟯} (hg : ∀ a x, g a (f x) = g' a x)
    {q : Fin k → ℕ} (β : ∀ a, smoothForms K Z (q a)) {D : ℕ} (hD : D = finrank ℝ E) :
    integral J oY (wedgeForms L ((List.ofFn fun a =>
        Published3.DeRhamForms.pullback (g a) (of K Z (q a) (β a))).prod (∑ a, q a)).1) =
      integral I oX ((of I X d θ * (List.ofFn fun a =>
        Published3.DeRhamForms.pullback (g' a) (of K Z (q a) (β a))).prod) D).1 := by
  obtain ⟨η, hη⟩ : ∃ η : smoothForms J Y (∑ a, q a), (List.ofFn fun a =>
      Published3.DeRhamForms.pullback (g a) (of K Z (q a) (β a))).prod = of J Y _ η := by
    have hs : (List.finRange k).dProdIndex q = ∑ a, q a := by
      rw [List.dProdIndex_eq_map_sum, ← List.ofFn_eq_map, List.sum_ofFn]
    simp only [pullback_of]
    rw [← hs]
    exact ⟨_, DirectSum.list_prod_ofFn_of_eq_dProd (fun q : ℕ => smoothForms J Y q) k q _⟩
  have hX : (List.ofFn fun a => Published3.DeRhamForms.pullback (g' a) (of K Z (q a) (β a))).prod =
      of I X _ (pullbackForm f _ η) := by
    rw [← pullback_of, ← hη, map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun a => ?_))
    rw [comp_apply, pullback_of, pullback_of, pullback_of]
    refine congrArg (of I X (q a)) (Subtype.ext (funext fun x => ?_))
    refine Eq.trans ?_ (pullback_pullback_apply (f.contMDiff.mdifferentiable (by simp) x)
      ((g a).contMDiff.mdifferentiable (by simp) _) (β a).1).symm
    exact congrArg (fun f : X → Z => pullback I K f (β a).1 x) (funext fun x => (hg a x).symm)
  rw [hη, of_apply, hX, of_mul_of, integral_of_apply oX _ hD]
  exact h.2 η.2

end Manifold
