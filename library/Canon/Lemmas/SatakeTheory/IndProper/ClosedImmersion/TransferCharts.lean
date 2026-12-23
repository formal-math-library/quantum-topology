import Canon.ClassicalLanglands.DModule.DirectImage
import Canon.DerivedGeometry.DModules
import Canon.Lemmas.ClassicalLanglands.DModule.TransferImmersion
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Sheaf
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferFormValue
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferPowerLocalizing

/-!
# Charts for the transfer bimodule of an immersion

For an immersion `j : Z → X` of smooth schemes and adapted coordinates on an affine open `U` of
`X`, `D_{X←Z}` is over the preimage of `U` free from the right and localizing for the left action
of functions, so `j_* (D_{X←Z} ⊗ L)` is generated on `U` by a copy of `L`.

These are the results of `ClassicalLanglands.TransferCharts` that do not need the direct image
along an affine immersion, proved without importing it.

## Main results

* `SatakeTheory.ClosedImmersion.isLeftLocalizingOn_transferBimoduleLeft`
* `SatakeTheory.ClosedImmersion.exists_isFreeBelow_transferBimoduleLeft`
* `SatakeTheory.ClosedImmersion.isGeneratedAlong_pushforwardModules`
-/

noncomputable section

universe w w' w₁ w₂ w₃ u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands

namespace SatakeTheory.ClosedImmersion

section

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Z.hom] (f : Z ⟶ X) {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
  (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (hn : U ≤ dimensionLocus X n)
  (hV : IsAffineOpen (f.left ⁻¹ᵁ U)) {m : ℕ}
  (cV : CoordinateSystem k Γ(Z.left, f.left ⁻¹ᵁ U) (Fin m))
  (hm : f.left ⁻¹ᵁ U ≤ dimensionLocus Z m)

include hU c hn hV cV hm in
/-- **The transfer bimodule is localizing for the left action of functions.** -/
theorem isLeftLocalizingOn_transferBimoduleLeft :
    (transferBimoduleLeft f).IsLeftLocalizingOn f.left
      (structureToDifferentialOperatorSheaf X ≫ operatorsToPushforward f) U := by
  classical
  let V := f.left ⁻¹ᵁ U
  have hscal : ∀ (b : Γ(X.left, U)) (W : Z.left.Opens) (hW : W ≤ V),
      ((inverseImageRing f.left.base (differentialOperatorSheaf X).obj).obj.map
        (homOfLE hW).op).hom (RelativeBimodule.leftScalar f.left
          (structureToDifferentialOperatorSheaf X ≫ operatorsToPushforward f) b) =
          toGerms hW (mulOn X U b) := fun b W hW => rfl
  refine ⟨fun g t => ?_, fun g t ht => ?_⟩
  all_goals
    let W := f.left ⁻¹ᵁ X.left.basicOpen g
    have hWV : W ≤ V := f.left.preimage_mono (X.left.basicOpen_le g)
    let := pullAlgebra f (le_refl V)
    let := pullAlgebra f hWV
    let := restrictionAlgebra Z hWV
    have := pullAlgebra_isScalarTower f (le_refl V)
    have := pullAlgebra_isScalarTower f hWV
    have : IsScalarTower Γ(X.left, U) Γ(Z.left, V) Γ(Z.left, W) :=
      .of_algebraMap_eq fun a => (restrict_pullbackSections f (le_refl V) hWV a).symm
    have hWaff : IsAffineOpen W := by
      show IsAffineOpen (f.left ⁻¹ᵁ X.left.basicOpen g)
      rw [Scheme.preimage_basicOpen]
      exact hV.basicOpen _
    have : IsLocalization.Away (algebraMap Γ(X.left, U) Γ(Z.left, V) g) Γ(Z.left, W) := by
      have e : W = Z.left.basicOpen (pullbackSections f (le_refl V) g) := by
        show f.left ⁻¹ᵁ X.left.basicOpen g = _
        rw [Scheme.preimage_basicOpen, Scheme.Hom.app_eq_appLE]
        rfl
      exact IsAffineOpen.isLocalization_of_eq_basicOpen hV _ (homOfLE hWV) e
    have hinjV := transferFormValue_injective f hU c hn hV cV hm le_rfl (le_refl V)
    have hinjW := transferFormValue_injective f hU c hn hV cV hm le_rfl hWV
  · obtain ⟨N, hN⟩ := exists_isDifferentialOperatorLE_transferFormValue f hU c hn hV cV hm
      le_rfl hWV hWaff.isCompact t
    obtain ⟨e, q, hq⟩ := c.exists_comp_pow_eq_comp (B := Γ(Z.left, V)) g hN
    obtain ⟨φ, hφ⟩ := exists_transferFormValue_eq f hU c hn hV cV hm le_rfl (le_refl V)
      (c.isDifferentialOperatorLE_transferOperator Γ(Z.left, V) le_rfl : IsDifferentialOperatorLE
        Γ(X.left, U) q.totalDegree (c.transferOperator Γ(Z.left, V) q))
    refine ⟨e, φ, hinjW (LinearMap.ext fun a => ?_)⟩
    refine (transferFormValue_restrict f hU c hn hV cV hm le_rfl le_rfl hWV φ a).trans ?_
    refine Eq.trans (congrArg (restrictSections Z hWV) (LinearMap.congr_fun hφ a)) ?_
    refine (hq a).trans ?_
    refine (transferFormValue_smul f hU c hn hV cV hm le_rfl hWV (g ^ e) t a).symm.trans ?_
    refine congrArg (fun s => transferFormValue f hU c hn hV cV hm le_rfl hWV s a) ?_
    refine congrArg (fun s => (formRelativeAction f).smul s t) ?_
    refine ((hscal (g ^ e) W hWV).symm.trans ?_)
    rw [map_pow, map_pow, RelativeBimodule.map_leftScalar]
  · obtain ⟨N, hN⟩ := exists_isDifferentialOperatorLE_transferFormValue f hU c hn hV cV hm
      le_rfl (le_refl V) hV.isCompact t
    obtain ⟨e, he⟩ := c.exists_comp_pow_eq_zero (B' := Γ(Z.left, W)) g hN fun a =>
      (transferFormValue_restrict f hU c hn hV cV hm le_rfl le_rfl hWV t a).symm.trans
        ((LinearMap.congr_fun
          (congrArg (transferFormValue f hU c hn hV cV hm le_rfl hWV) ht) a).trans
          (LinearMap.congr_fun (map_zero (transferFormValue f hU c hn hV cV hm le_rfl hWV)) a))
    refine ⟨e, hinjV (LinearMap.ext fun a => ?_)⟩
    rw [← map_pow]
    refine (transferFormValue_smul f hU c hn hV cV hm le_rfl le_rfl (g ^ e) t a).trans ?_
    exact (he a).trans
      (LinearMap.congr_fun (map_zero (transferFormValue f hU c hn hV cV hm le_rfl le_rfl)) a).symm

end

section

open RelativeBimodule

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))}
  [Smooth Z.hom] [Smooth X.hom] (j : Z ⟶ X) [IsImmersion j.left] {U : X.left.Opens}
  (hU : IsAffineOpen U) (hb : U ≤ j.left.coborderRange) {r d : ℕ}
  (c : CoordinateSystem k Γ(X.left, U) (Fin r ⊕ Fin d))
  (hker : RingHom.ker (preimageSections j U) = c.subspaceIdeal)

include hU hb c hker in
/-- **The transfer bimodule in adapted coordinates.** It is free from the right on the operators
of `U` applied to one section, on which functions and tangent coordinate fields move to the right,
and localizing for the left action of functions. -/
theorem exists_isFreeBelow_transferBimoduleLeft :
    (transferBimoduleLeft j).IsLeftLocalizingOn j.left
      (structureToDifferentialOperatorSheaf X ≫ operatorsToPushforward j) U ∧
      ∃ (ι : Type u) (e : ι → (transferBimoduleLeft j).carrier.obj (op (j.left ⁻¹ᵁ U))) (a₀ : ι),
        (transferBimoduleLeft j).IsFreeBelow e ∧
        (∀ a, ∃ P : differentialOperatorsOn X U,
          e a = operatorScalar j (operatorsToPushforward j) P • e a₀) ∧
        (∀ b : Γ(X.left, U), operatorScalar j (operatorsToPushforward j) (mulOn X U b) • e a₀ =
          rightAction j (transferBimoduleLeft j)
            (mulOn Z (j.left ⁻¹ᵁ U) (preimageSections j U b)) (e a₀)) ∧
        ∀ (i : Fin r) (Q : differentialOperatorsOn Z (j.left ⁻¹ᵁ U)),
          (∀ b, (evalOperators Z (isAffineOpen_preimage_of_le_coborderRange j hU hb).isCompact
              Q).1 (preimageSections j U b) = preimageSections j U (c.deriv (.inl i) b)) →
          operatorScalar j (operatorsToPushforward j)
              ((differentialFrameOn X hU (c.reindex finSumFinEquiv)).op (Fin.castAdd d i)) •
              e a₀ =
            rightAction j (transferBimoduleLeft j) Q (e a₀) := by
  have hV := isAffineOpen_preimage_of_le_coborderRange j hU hb
  have hπ := surjective_preimageSections j hU hb
  obtain ⟨c', hc'⟩ := exists_coordinateSystem_deriv j c hπ hker
  have := smooth_sections (X := X) hU
  have := smooth_sections (X := Z) hV
  have hnX := le_dimensionLocus_of_coordinateSystem hU (c.reindex finSumFinEquiv)
  have hnZ := le_dimensionLocus_of_coordinateSystem hV c'
  have hloc := isLeftLocalizingOn_transferBimoduleLeft j hU (c.reindex finSumFinEquiv) hnX hV c'
    hnZ
  let e₀ := transferImmersionGenerator j c hU hV c' hnZ hnX
  have hfun := smul_transferImmersionGenerator j c hU hV c' hnZ hnX
  have hfield := op_smul_transferImmersionGenerator j c hπ hU hV c' hnZ hnX hc'
  have he := isFreeBelow_normalMonomial j (operatorsToPushforward j) (transferBimoduleLeft j)
    hU hb c hker e₀ hfun hfield
    (exists_smul_transferImmersionGenerator_eq j c hπ hU hV c' hnZ hnX)
    (eq_zero_of_rightAction_transferImmersionGenerator j c hπ hU hV c' hnZ hnX)
    (formRelativeAction j).isSheaf (fun g t => ?_) fun g t ht => ?_
  · have h₀ : operatorScalar j (operatorsToPushforward j) (normalMonomial hU c 0) • e₀ = e₀ := by
      rw [show normalMonomial hU c 0 = 1 by
        rw [normalMonomial, Finsupp.mapDomain_zero]
        exact DifferentialFrame.opMonomial_zero _]
      exact operatorScalar_one_smul j (operatorsToPushforward j) (transferBimoduleLeft j) e₀
    refine ⟨hloc, _, _, ULift.up 0, he, fun a => ⟨normalMonomial hU c a.down, ?_⟩, ?_, ?_⟩
    all_goals dsimp only; rw [h₀]
    · exact hfun
    · exact hfield
  · obtain ⟨n, t', ht'⟩ := hloc.exists_lift g t
    refine ⟨n, t', ht'.trans (congrArg (· • t) ?_)⟩
    exact (map_pow (leftScalar j.left
      (structureToDifferentialOperatorSheaf X ≫ operatorsToPushforward j)) _ n).symm
  · obtain ⟨n, hn⟩ := hloc.exists_torsion g t ht
    refine ⟨n, (congrArg (· • t) ?_).trans hn⟩
    exact map_pow (leftScalar j.left
      (structureToDifferentialOperatorSheaf X ≫ operatorsToPushforward j)) g n

/-- **The direct image is generated along the subscheme by a copy of the module.** -/
theorem isGeneratedAlong_pushforwardModules (L : SheafOfModules.{u} (differentialOperatorSheaf Z))
    (hU : IsAffineOpen U) (hV : IsAffineOpen (j.left ⁻¹ᵁ U)) (hb : U ≤ j.left.coborderRange)
    (c : CoordinateSystem k Γ(X.left, U) (Fin r ⊕ Fin d))
    (hker : RingHom.ker (preimageSections j U) = c.subspaceIdeal) :
    IsGeneratedAlong j
      ((pushforwardModules j).obj ((transferBimoduleLeft j).sheafTensorOnSheaves.obj L)) L
      hU hV c := by
  obtain ⟨-, ι, e, a₀, he, hcyc, hfun, hfield⟩ :=
    exists_isFreeBelow_transferBimoduleLeft j hU hb c hker
  exact isGeneratedAlong_pushforward_sheafTensor j (operatorsToPushforward j)
    (transferBimoduleLeft j) L hU hV c he a₀ hcyc hfun hfield

end

end SatakeTheory.ClosedImmersion

end
