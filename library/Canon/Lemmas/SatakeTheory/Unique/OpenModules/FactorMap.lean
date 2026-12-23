import Canon.Lemmas.SatakeTheory.Unique.OpenModules.FactorOperators

/-!
# Maps of D-modules over a map of one factor of a product

A map `φ` of D-modules over `1 × f : X × Y' → X × Y` obeys the chain rule for the operators of the
factors `Y'` and `Y` alone: a vector field of `Y'` kills the functions from `X`, and in a product of
charts the derivations by the coordinates of `Y` are those of the product.

## Main results

* `SatakeTheory.IsFactorOperator.restrict_eq_op`
* `SatakeTheory.IsFactorOperator.operatorSMul_app`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry LanglandsSatake Opposite
  TopologicalSpace

namespace SatakeTheory

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X} {q : Z ⟶ Y}

/-- A vector field of a factor kills the functions from the other one. -/
theorem IsFactorOperator.apply_pullback_eq_zero {V : Y.left.Opens} {P : differentialOperatorsOn Y V}
    {W : Z.left.Opens} {Q : differentialOperatorsOn Z W} (h : IsFactorOperator p q P Q)
    (hQ : IsVectorField Q) {A : X.left.Opens} {T : Z.left.Opens} (hT : T ≤ W)
    (hTA : T ≤ p.left ⁻¹ᵁ A) (a : Γ(X.left, A)) :
    Q.1 ⟨T, hT⟩ (pullbackSections p hTA a) = 0 := by
  have h1 := hQ ⟨T, hT⟩ 1 1
  rw [mul_one, one_mul, left_eq_add] at h1
  rw [← mul_one (pullbackSections p hTA a), h.apply_mul, h1, mul_zero]

variable [CharZero k] [Smooth X.hom] (H : IsPullback p.left q.left X.hom Y.hom)

/-- On a product of charts the coordinate derivations of a factor are those of the product. -/
theorem IsFactorOperator.restrict_eq_op {A : X.left.Opens} (hA : IsAffineOpen A) {m : ℕ}
    (c : CoordinateSystem k Γ(X.left, A) (Fin m)) {B : Y.left.Opens} (hB : IsAffineOpen B) {n : ℕ}
    (e : CoordinateSystem k Γ(Y.left, B) (Fin n)) {j : Fin n}
    {R : differentialOperatorsOn Z (q.left ⁻¹ᵁ B)}
    (hQ : IsFactorOperator p q ((differentialFrameOn Y hB e).op j) R) (hR : IsVectorField R) :
    restrictOperators Z (inf_le_left : prodOpen q p B A ≤ q.left ⁻¹ᵁ B) R =
      (differentialFrameOn Z (isAffineOpen_prodOpen H.flip hB hA)
        (prodCoordinates H.flip hB hA e c)).op (Fin.castAdd m j) := by
  classical
  have hC := isAffineOpen_prodOpen H.flip hB hA
  let c' := prodCoordinates H.flip hB hA e c
  let δ := toDerivation (prodOpen q p B A) ⟨restrictOperators Z inf_le_left R,
    fun T => hR ⟨T.1, T.2.trans inf_le_left⟩⟩
  have hδ : δ = c'.deriv (Fin.castAdd m j) := c'.derivation_ext fun l => by
    rw [CoordinateSystem.deriv_coord, prodCoordinates_coord]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · rw [Fin.append_left]
      refine (hQ.apply_pullback le_rfl inf_le_left inf_le_left _).trans ?_
      rw [show ((differentialFrameOn Y hB e).op j).1 ⟨B, le_rfl⟩ (e.coord i) = _ from
          differentialFrameOn_op_apply Y hB e j _,
        CoordinateSystem.deriv_coord, apply_ite (pullbackSections q _), map_one, map_zero]
      simp only [Fin.castAdd_inj]
    · rw [Fin.append_right, if_neg fun h => absurd (congrArg Fin.val h) (by simp; omega)]
      exact hQ.apply_pullback_eq_zero hR inf_le_left inf_le_right (c.coord i)
  refine differentialOperatorsOn_ext hC (LinearMap.ext fun b => ?_)
  exact (DFunLike.congr_fun hδ b).trans (differentialFrameOn_op_apply Z hC c' _ b).symm

variable {Y' Z' : Over (Spec (CommRingCat.of k))} {p' : Z' ⟶ X} {q' : Z' ⟶ Y'}
  {f : Y' ⟶ Y} {F : Z' ⟶ Z} (hp : F ≫ p = p')
  (hq : F ≫ q = q' ≫ f) {M : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Z')} (ψ : DModuleMap F M N)

include hq in
omit [CharZero k] [Smooth X.hom] in
/-- Preimages of opens of the factors under a commutative square. -/
theorem preimage_le_preimage {V : Y.left.Opens} {T : Y'.left.Opens} (h : T ≤ f.left ⁻¹ᵁ V) :
    q'.left ⁻¹ᵁ T ≤ F.left ⁻¹ᵁ (q.left ⁻¹ᵁ V) := fun z hz => by
  have e : (F ≫ q).left z = (q' ≫ f).left z := by rw [hq]
  have h' : (q' ≫ f).left z ∈ V := h hz
  rw [← e] at h'
  exact h'

include H hp in
/-- Vector fields of a factor act on the image of a map over a map of products by the chain rule. -/
theorem IsFactorOperator.operatorSMul_app {B : Y.left.Opens} (hB : IsAffineOpen B) {n : ℕ}
    (e : CoordinateSystem k Γ(Y.left, B) (Fin n))
    {D : Fin n → differentialOperatorsOn Z (q.left ⁻¹ᵁ B)}
    (hD : ∀ j, IsFactorOperator p q ((differentialFrameOn Y hB e).op j) (D j))
    (hDv : ∀ j, IsVectorField (D j)) {T : Y'.left.Opens} (h : T ≤ f.left ⁻¹ᵁ B)
    {w : differentialOperatorsOn Y' T} {R : differentialOperatorsOn Z' (q'.left ⁻¹ᵁ T)}
    (hQ : IsFactorOperator p' q' w R) (hR : IsVectorField R) (m : DSections M (q.left ⁻¹ᵁ B)) :
    operatorSMul N R (restrictDSection N (preimage_le_preimage hq h) (ψ.app _ m)) =
      ∑ j, functionSMul N (pullbackSections q' le_rfl
          (w.1 ⟨T, le_rfl⟩ (pullbackSections f h (e.coord j))))
        (restrictDSection N (preimage_le_preimage hq h) (ψ.app _ (operatorSMul M (D j) m))) := by
  subst hp
  refine dSections_ext_nhds fun z hz => ?_
  obtain ⟨A, hzA, hA, r, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem X (p.left (F.left z))
  let W : Z'.left.Opens := q'.left ⁻¹ᵁ T ⊓ F.left ⁻¹ᵁ prodOpen q p B A
  have hWT : W ≤ q'.left ⁻¹ᵁ T := inf_le_left
  have hWC : W ≤ F.left ⁻¹ᵁ prodOpen q p B A := inf_le_right
  refine ⟨W, hWT, ⟨hz, preimage_le_preimage hq h hz, hzA⟩, ?_⟩
  have hv : IsVectorField (restrictOperators Z' hWT R) := fun S => hR ⟨S.1, S.2.trans hWT⟩
  have hres (t : DSections M (q.left ⁻¹ᵁ B)) : restrictDSection N hWT
      (restrictDSection N (preimage_le_preimage hq h) (ψ.app _ t)) =
        restrictDSection N hWC (ψ.app (prodOpen q p B A) (restrictDSection M inf_le_left t)) := by
    rw [ψ.app_restrict, restrictDSection_restrictDSection, restrictDSection_restrictDSection]
  have hWA : W ≤ (F ≫ p).left ⁻¹ᵁ A := hWC.trans (F.left.preimage_mono inf_le_right)
  have hX (i : Fin r) : (restrictOperators Z' hWT R).1 ⟨W, le_rfl⟩
      (pullbackSections F hWC ((prodCoordinates H.flip hB hA e c).coord (Fin.natAdd n i))) = 0 := by
    rw [prodCoordinates_coord, Fin.append_right]
    exact (congrArg _ (pullbackSections_eq_comp rfl hWA hWC inf_le_right _).symm).trans
      (hQ.apply_pullback_eq_zero hR hWT hWA _)
  have hY (j : Fin n) : (restrictOperators Z' hWT R).1 ⟨W, le_rfl⟩
      (pullbackSections F hWC ((prodCoordinates H.flip hB hA e c).coord (Fin.castAdd r j))) =
        pullbackSections q' hWT (w.1 ⟨T, le_rfl⟩ (pullbackSections f h (e.coord j))) := by
    rw [prodCoordinates_coord, Fin.append_left]
    exact (congrArg _ (pullbackSections_swap hq hWC inf_le_left hWT h _)).trans
      (hQ.apply_pullback le_rfl hWT hWT _)
  have key := ψ.operatorSMul_restrict_app F (isAffineOpen_prodOpen H.flip hB hA)
    (prodCoordinates H.flip hB hA e c) hWC hv (restrictDSection M inf_le_left m)
  rw [Fin.sum_univ_add] at key
  refine (restrictDSection_operatorSMul hWT _ _).trans ?_
  rw [hres, map_sum]
  refine key.trans ((congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
    (Finset.sum_eq_zero fun i _ => ?_)).trans (add_zero _))
  · refine Eq.trans ?_ (restrictDSection_operatorSMul hWT (DerivedGeometry.mulOn Z' _ _) _).symm
    rw [hres, hY, restrictOperators_mulOn, restrict_pullbackSections]
    refine congrArg
      (fun t => functionSMul N _ (restrictDSection N hWC (ψ.app (prodOpen q p B A) t))) ?_
    exact (congrArg (operatorSMul M · _)
      ((hD j).restrict_eq_op H hA c hB e (hDv j)).symm).trans
        (restrictDSection_operatorSMul inf_le_left (D j) m).symm
  · rw [hX]
    exact zero_smul Γ(Z'.left, W) (A := Γ((forgetAction Z').obj N, W)) _

end SatakeTheory

end
