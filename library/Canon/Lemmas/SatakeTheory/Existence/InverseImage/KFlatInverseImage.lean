import Canon.ClassicalLanglands.DModule.InverseImage
import Canon.Lemmas.Algebra.Homology.KProjectiveKFlat
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedDerivedExchange
import Canon.Lemmas.ClassicalLanglands.SixOperations.StalkFrame
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.KProjective
import Canon.Lemmas.SatakeTheory.Existence.InverseImage.TransferStalk

/-!
# K-flat complexes compute derived inverse images of D-modules

On complexes of D-modules bounded above with K-flat stalks over the functions, the derived inverse
image is the tensor product with the transfer bimodule.

## Main results

* `SatakeTheory.quasiIso_tensorComplexAugmentation_of_isKFlat`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands ClassicalLanglands.DerivedTensor

namespace SatakeTheory

/-- A natural map of functors of complexes that is a quasi-isomorphism at `P` is one at every `K`
with an arrow from `P` that both functors carry to quasi-isomorphisms. -/
theorem quasiIso_app_of_map {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] [CategoryWithHomology D] {T : C ⥤ D} [T.Additive]
    {F G : CochainComplex C ℤ ⥤ CochainComplex D ℤ} (τ : F ⟶ G) {P K : CochainComplex C ℤ}
    (a : P ⟶ K) (hF : QuasiIso (F.map a)) (hT : IsQuasiIsoUnder T a)
    (e : G = T.mapHomologicalComplex _) (hP : QuasiIso (τ.app P)) : QuasiIso (τ.app K) := by
  subst e
  have : QuasiIso _ := hT
  have : QuasiIso (F.map a ≫ τ.app K) := τ.naturality a ▸ inferInstance
  exact quasiIso_of_comp_left (F.map a) (τ.app K)

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth Y.hom]

/-- The germs of differential operators are projective over the germs of functions. -/
theorem projective_operatorStalk (y : Y.left) :
    Module.Projective (Y.left.presheaf.stalk y) ((ModuleCat.restrictScalars (stalkCoeff Y y)).obj
      (ModuleCat.of (OperatorStalk Y y) (OperatorStalk Y y))) := by
  obtain ⟨V, hV, hVa, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem (X := Y) y
  let Φ := stalkFrame Y hVa c hV
  let M := (ModuleCat.restrictScalars (stalkCoeff Y y)).obj
      (ModuleCat.of (OperatorStalk Y y) (OperatorStalk Y y))
  let e : MvPolynomial (Fin n) (Y.left.presheaf.stalk y) ≃+ M := Φ.nf
  exact Module.Projective.of_equiv (e.toLinearEquiv fun r s => by
    show Φ.nf (r • s) = stalkCoeff Y y r * Φ.nf s
    rw [← MvPolynomial.C_mul', Φ.nf_C_mul]
    rfl)

/-- The resolutions of complexes bounded above have K-flat stalks over the functions. -/
theorem isKFlat_functionStalk_sheafResolution
    (K : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Y)) ℤ) {b : ℤ}
    (hK : ∀ p, b < p → IsZero (K.X p)) (y : Y.left) :
    CochainComplex.IsKFlat (((functionStalk Y y).mapHomologicalComplex _).obj
      ((sheafResolution (constantsHom Y)).obj K)) := by
  let S := SheafOfModules.forget (differentialOperatorSheaf Y) ⋙
    moduleStalk (differentialOperatorSheaf Y).obj y
  let P : CochainComplex (ModuleCat.{u} (OperatorStalk Y y)) ℤ :=
    (S.mapHomologicalComplex (ComplexShape.up ℤ)).obj ((sheafResolution (constantsHom Y)).obj K)
  have : P.IsStrictlyLE b := (CochainComplex.isStrictlyLE_iff _ _).2 fun n hn =>
    S.map_isZero (isZero_sheafResolution_X (constantsHom Y) K hK n hn)
  have (n : ℤ) : Projective (P.X n) := by
    obtain ⟨M, hM, ⟨e⟩⟩ := exists_sheafResolution_X_iso (constantsHom Y) K n
    exact Projective.of_iso (S.mapIso e) (projective_moduleStalk_sheafification _ hM y)
  have := CochainComplex.isKProjective_of_projective P b
  have := projective_operatorStalk y
  have := ModuleCat.isKProjective_restrictScalars (stalkCoeff Y y) P
  exact CochainComplex.isKFlat_of_isKProjective
    (((ModuleCat.restrictScalars (stalkCoeff Y y)).mapHomologicalComplex _).obj P)

/-- A complex with K-flat stalks computes the derived inverse image if it is quasi-isomorphic to a
complex bounded above. -/
theorem quasiIso_tensorComplexAugmentation_of_quasiIso (f : X ⟶ Y)
    {K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Y)) ℤ} (j : L ⟶ K)
    [QuasiIso j] {b : ℤ} (hL : ∀ p, b < p → IsZero (L.X p))
    (hK : ∀ y, CochainComplex.IsKFlat (((functionStalk Y y).mapHomologicalComplex _).obj K)) :
    QuasiIso ((RelativeBimodule.tensorComplexAugmentation (constantsHom Y)
      (transferBimodule f)).app K) := by
  obtain ⟨ε, _⟩ : ∃ ε : (sheafResolution (constantsHom Y)).obj L ⟶ L, QuasiIso ε :=
    ⟨_, quasiIso_sheafResolutionAugmentation_app (constantsHom Y) L hL⟩
  exact quasiIso_app_of_map _ (ε ≫ j)
    (quasiIso_tensorComplex_map (constantsHom Y) (transferBimodule f) (ε ≫ j))
    (quasiIso_transferComplex_map f (ε ≫ j) (isKFlat_functionStalk_sheafResolution L hL) hK) rfl
    (RelativeBimodule.quasiIso_tensorComplexAugmentation_app_sheafResolution
      (constantsHom Y) (transferBimodule f) L hL)

/-- **K-flat complexes compute derived inverse images.** -/
theorem quasiIso_tensorComplexAugmentation_of_isKFlat (f : X ⟶ Y)
    (K : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Y)) ℤ) (b : ℤ) [K.IsLE b]
    (hK : ∀ y, CochainComplex.IsKFlat (((functionStalk Y y).mapHomologicalComplex _).obj K)) :
    QuasiIso ((RelativeBimodule.tensorComplexAugmentation (constantsHom Y)
      (transferBimodule f)).app K) :=
  quasiIso_tensorComplexAugmentation_of_quasiIso f (K.ιTruncLE b)
    (fun p hp => (K.truncLE b).isZero_of_isStrictlyLE b p hp) hK

end SatakeTheory
