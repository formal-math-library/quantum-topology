import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.ClassicalLanglands.DModule.InverseImage
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.SingleHomology
import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentShiftProperties
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferStalkInduced
import Canon.Lemmas.LanglandsSatake.Exact.RegularFibreTor
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DerivedFibrePoint

/-!
# The extraordinary inverse image of a module at a rational point

For a D-module `M` and a rational point `x` in the part of dimension `n` the cohomology of `x^! M`
in degree `n - j` is the `j`-th Tor over the functions at `x` of the stalk of `M` with the residue
field.  So `x^! M` is in degrees at least `n - r` when these Tor vanish above `r`.

## Main results

* `LanglandsSatake.isGE_derivedInverseImage_point`
* `LanglandsSatake.isGE_shriekPullback_point`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands TopologicalSpace

namespace SatakePackage.LanglandsSatake

open SatakePackage

attribute [local instance] sectionsAlgebra LanglandsSatake.additive_extendScalars

/-- A module projective over a ring with a differential frame is projective over the functions. -/
theorem projective_restrictScalars_coeff {R D : Type u} [CommRing R] [Ring D] {n : ℕ}
    (Φ : DifferentialFrame R D n) (N : ModuleCat.{u} D) [Projective N] :
    Projective ((ModuleCat.restrictScalars Φ.coeff).obj N) := by
  let := Module.compHom D Φ.coeff
  let := Module.compHom (↑N : Type u) Φ.coeff
  have hnf : ∀ (c : R) (p : MvPolynomial (Fin n) R), Φ.nf (c • p) = c • Φ.nf p := fun c p => by
    induction p using MvPolynomial.induction_on' with
    | monomial α a =>
      rw [MvPolynomial.smul_monomial, Φ.nf_monomial, Φ.nf_monomial, smul_eq_mul, map_mul, mul_assoc]
      rfl
    | add p q hp hq => rw [smul_add, map_add, map_add, smul_add, hp, hq]
  have : Module.Free R D := Module.Free.of_equiv (Φ.nf.toLinearEquiv hnf)
  have : Module.Projective D N := (IsProjective.iff_projective (R := D) N).2 inferInstance
  obtain ⟨r, hr⟩ := Module.projective_def'.1 this
  have : Module.Projective R N := by
    refine Module.Projective.of_split (M := (↑N : Type u) →₀ D)
      { toFun := r
        map_add' := map_add r
        map_smul' := fun c x => (map_smul r (Φ.coeff c) x).trans
          (Finsupp.ext fun _ => rfl) }
      { toFun := Finsupp.linearCombination D id
        map_add' := map_add _
        map_smul' := fun c x => ?_ }
      (LinearMap.ext fun x => DFunLike.congr_fun hr x)
    refine Eq.trans (congrArg (Finsupp.linearCombination D id) (Finsupp.ext fun _ => ?_))
      (map_smul (Finsupp.linearCombination D (id : (↑N : Type u) → N)) (Φ.coeff c) x)
    rfl
  exact (IsProjective.iff_projective (R := R) ((ModuleCat.restrictScalars Φ.coeff).obj N)).1 this

/-- Tor of a module over the operators through its restriction to the functions. -/
theorem isZero_leftDerived_restrictScalars_iff {R D B : Type u} [CommRing R] [Ring D] [CommRing B]
    {n : ℕ} (Φ : DifferentialFrame R D n) (φ : R →+* B)
    {F : ModuleCat.{u} D ⥤ AddCommGrpCat.{u}} [F.Additive]
    (e : ModuleCat.restrictScalars Φ.coeff ⋙ ModuleCat.extendScalars.{u, u, u} φ ⋙
      forget₂ (ModuleCat.{u} B) AddCommGrpCat.{u} ≅ F) (N : ModuleCat.{u} D) (j : ℕ) :
    IsZero ((F.leftDerived j).obj N) ↔ IsZero (((ModuleCat.extendScalars.{u, u, u} φ).leftDerived
      j).obj ((ModuleCat.restrictScalars Φ.coeff).obj N)) := by
  let G := forget₂ (ModuleCat.{u} B) AddCommGrpCat.{u}
  have : (ModuleCat.restrictScalars.{u} Φ.coeff).PreservesProjectiveObjects :=
    ⟨fun {P} hP => @projective_restrictScalars_coeff _ _ _ _ _ Φ P hP⟩
  have : (ModuleCat.restrictScalars.{u} Φ.coeff).PreservesHomology :=
    Functor.preservesHomology_of_map_exact _ fun S hS => by
      rw [ShortComplex.exact_iff_exact_map_forget₂] at hS ⊢
      exact hS
  let P := projectiveResolution N
  let Q := (ModuleCat.restrictScalars.{u} Φ.coeff).mapProjectiveResolution P
  let C := ((ModuleCat.extendScalars.{u, u, u} φ).mapHomologicalComplex _).obj Q.complex
  have e' : (F.leftDerived j).obj N ≅ G.obj (C.homology j) :=
    P.isoLeftDerivedObj F j ≪≫ (HomologicalComplex.homologyFunctor _ _ j).mapIso
      ((NatIso.mapHomologicalComplex e.symm _).app P.complex) ≪≫ ((C.sc j).mapHomologyIso G : _)
  rw [e'.isZero_iff, (Q.isoLeftDerivedObj (ModuleCat.extendScalars.{u, u, u} φ) j).isZero_iff]
  exact ⟨fun h => (ModuleCat.isZero_iff_subsingleton).2
    (AddCommGrpCat.subsingleton_of_isZero h), fun h => G.map_isZero h⟩

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'}
    (SheafOfModules.{u} (differentialOperatorSheaf (Over.mk (𝟙 (Spec (CommRingCat.of k))))))]

/-- **The derived fibre at a rational point** of a module without Tor above `r` is in degrees at
least `-r`. -/
theorem isGE_derivedInverseImage_point
    (P : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {r : ℕ}
    (h : ∀ (L : Type u) [CommRing L], IsField L →
      ∀ π : X.left.presheaf.stalk (P.left (IsLocalRing.closedPoint k)) →+* L,
        Function.Surjective π → ∀ j, r < j →
          IsZero (((ModuleCat.extendScalars.{u, u, u} π).leftDerived j).obj
            ((stalkScalars (stalkCoeff X (P.left (IsLocalRing.closedPoint k)))).obj M))) :
    ((derivedInverseImage P).obj ((DerivedCategory.singleFunctor _ 0).obj M)).IsGE (-(r : ℤ)) := by
  refine (DerivedCategory.isGE_iff _ _).2 fun i hi => SheafOfModules.isZero_of_stalkAb _ fun z => ?_
  obtain rfl : z = IsLocalRing.closedPoint k :=
    (inferInstance : Subsingleton (PrimeSpectrum k)).elim _ _
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = -((m + 1 : ℕ) : ℤ) := ⟨(-i).toNat - 1, by omega⟩
  refine IsZero.of_iso ?_ ((SheafOfModules.stalkAb _ _).mapIso
    ((RelativeBimodule.derivedTensorSingleHomology (constantsHom X) (transferBimodule P)
      (-((m + 1 : ℕ) : ℤ))).app M) ≪≫
    RelativeBimodule.tensorResolutionStalkHomologyIso (constantsHom X) (transferBimodule P) M _ m)
  have : IsClosedImmersion P.left := isClosedImmersion_of_comp_eq_id X.hom _ (Over.w P)
  let z : (Over.mk (𝟙 (Spec (CommRingCat.of k)))).left := IsLocalRing.closedPoint k
  obtain ⟨V, hzV, hV, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem (X := X) (P.left z)
  let := stalkPullbackModule P z
  obtain ⟨e⟩ := (transferBimodule P).nonempty_extendScalars_iso_stalkTensor (P.left.stalkMap z)
    (isInducedRight_transferStalk P hV c hzV)
  exact (isZero_leftDerived_restrictScalars_iff (stalkFrame X hV c hzV) (P.left.stalkMap z).hom e
    _ _).2 (h _ (isField_stalk_spec_field z) _ (P.left.stalkMap_surjective z) (m + 1) (by omega))

omit [CharZero k]
  [HasDerivedCategory.{w'}
    (SheafOfModules.{u} (differentialOperatorSheaf (Over.mk (𝟙 (Spec (CommRingCat.of k))))))] in
/-- The point is in its part of dimension zero. -/
theorem mem_dimensionLocus_zero_point (z : (Over.mk (𝟙 (Spec (CommRingCat.of k)))).left) :
    z ∈ dimensionLocus (Over.mk (𝟙 (Spec (CommRingCat.of k)))) 0 := by
  refine Opens.mem_sSup.2 ⟨⊤, ?_, trivial⟩
  change SmoothOfRelativeDimension 0 (Scheme.Opens.ι _ ≫ 𝟙 _)
  rw [Category.comp_id]
  infer_instance

omit [CharZero k] in
/-- **The extraordinary inverse image at a rational point** in the part of dimension `n` is the
derived inverse image shifted by `-n`. -/
theorem nonempty_shriekPullback_point_iso [Smooth (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom]
    [QuasiCompact (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom]
    (P : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) {n : ℕ}
    (hn : P.left (IsLocalRing.closedPoint k) ∈ dimensionLocus X n)
    (K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) :
    Nonempty ((shriekPullback P).obj K ≅ ((derivedInverseImage P).obj K)⟦(-(n : ℤ))⟧) := by
  let pt := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  have : CompactSpace pt.left := compactSpace_of_quasiCompact pt
  have : CompactSpace pt.left.toTopCat := compactSpace_of_quasiCompact pt
  let (p : ℕ × ℕ) := HasDerivedCategory.standard (SheafOfModules.{u}
    (restrictSheafRing (dimensionPairLocus P p) (differentialOperatorSheaf pt)))
  have hd : ∀ p : ℕ × ℕ, dimensionPairLocus P p ≠ ⊥ → (p.1 : ℤ) - p.2 = -(n : ℤ) := by
    rintro ⟨p₁, p₂⟩ hp
    obtain ⟨z, hz₁, hz₂⟩ := (Opens.ne_bot_iff_nonempty _).1 hp
    obtain rfl : z = IsLocalRing.closedPoint k :=
      (inferInstance : Subsingleton (PrimeSpectrum k)).elim _ _
    have h₁ : p₁ = 0 := by
      by_contra hne
      exact (pairwise_disjoint_dimensionLocus pt hne).le
        (show IsLocalRing.closedPoint k ∈ dimensionLocus pt p₁ ⊓ dimensionLocus pt 0 from
          ⟨hz₁, mem_dimensionLocus_zero_point _⟩)
    have h₂ : p₂ = n := by
      by_contra hne
      exact (pairwise_disjoint_dimensionLocus X hne).le
        (show P.left (IsLocalRing.closedPoint k) ∈ dimensionLocus X p₂ ⊓ dimensionLocus X n from
          ⟨hz₂, hn⟩)
    simp [h₁, h₂]
  exact ⟨((componentShiftCongr (pairwise_disjoint_dimensionPairLocus P) (iSup_dimensionPairLocus P)
        hd) ≪≫ componentShiftConstIso (pairwise_disjoint_dimensionPairLocus P)
          (iSup_dimensionPairLocus P) (-(n : ℤ))).app _⟩

/-- **The costalk at a rational point** in the part of dimension `n` of a module without Tor
above `r` is in degrees at least `n - r`. -/
theorem isGE_shriekPullback_point [Smooth (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom]
    [QuasiCompact (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom]
    (P : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {r n : ℕ} {a : ℤ}
    (hn : P.left (IsLocalRing.closedPoint k) ∈ dimensionLocus X n) (ha : a + r ≤ n)
    (h : ∀ (L : Type u) [CommRing L], IsField L →
      ∀ π : X.left.presheaf.stalk (P.left (IsLocalRing.closedPoint k)) →+* L,
        Function.Surjective π → ∀ j, r < j →
          IsZero (((ModuleCat.extendScalars.{u, u, u} π).leftDerived j).obj
            ((stalkScalars (stalkCoeff X (P.left (IsLocalRing.closedPoint k)))).obj M))) :
    ((shriekPullback P).obj ((DerivedCategory.singleFunctor _ 0).obj M)).IsGE a := by
  let A := (derivedInverseImage P).obj ((DerivedCategory.singleFunctor _ 0).obj M)
  have hA : A.IsGE (-(r : ℤ)) := isGE_derivedInverseImage_point P M h
  obtain ⟨e⟩ := nonempty_shriekPullback_point_iso P hn
    ((DerivedCategory.singleFunctor _ 0).obj M)
  have : A⟦(-(n : ℤ))⟧.IsGE ((n : ℤ) - r) := DerivedCategory.TStructure.t.isGE_shift A (-(r : ℤ))
    (-(n : ℤ)) ((n : ℤ) - r) (by omega)
  have : ((shriekPullback P).obj ((DerivedCategory.singleFunctor _ 0).obj M)).IsGE ((n : ℤ) - r) :=
    DerivedCategory.TStructure.t.isGE_of_iso e.symm _
  exact DerivedCategory.TStructure.t.isGE_of_ge _ a ((n : ℤ) - r) (by omega)

end SatakePackage.LanglandsSatake

end
