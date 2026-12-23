import Canon.Lemmas.StatementNotions.WebsterWilliamson.OpenExtension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StratumStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LargeComplexes

/-!
# The stalks of the restriction of a complex to an open part

The restriction of a complex of Weil sheaves to an open part, extended by zero, has the same stalks
at the points of this part, and no stalks at the other points. This stays true with coefficients in
the algebraic closure of the `ℓ`-adic numbers.

## Main definitions and results

* `WebsterWilliamson.homologyExtendedIso F R U j`: the cohomology of the restriction.
* `WebsterWilliamson.extendedStalkIso R f hP`: its stalks at the points of the open part.
* `WebsterWilliamson.isZeroAt_largeOpen`: the stalks with coefficients in the algebraic closure.
-/

open CategoryTheory Limits DerivedCategory Opposite Idempotents StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

section

variable {A B C D K H : Type*} [Category* A] [Category* B] [Category* C] [Category* D]

/-- A direct summand `M` of a value of `I` has no value under `G ⋙ T`, if the values of
`I ⋙ G ⋙ T` factor through a zero object. -/
theorem isZero_of_retract_comp {A' C' : Type*} [Category* A'] [Category* C'] [HasZeroMorphisms C']
    [HasZeroMorphisms D] {I : A ⥤ B} {G : B ⥤ C} {T : C ⥤ D} {I' : A ⥤ A'} {G' : A' ⥤ C'}
    {T' : C' ⥤ D} [T'.PreservesZeroMorphisms] (e : I ⋙ G ⋙ T ≅ I' ⋙ G' ⋙ T') {L : A} {M : B}
    (r : Retract M (I.obj L)) (h : IsZero (G'.obj (I'.obj L))) : IsZero (T.obj (G.obj M)) :=
  .of_mono (r.map (G ⋙ T)).i ((T'.map_isZero h).of_iso (e.app L))

variable [CommRing K] [Monoid H] {a : H}

/-- A zero representation has no elements except zero. -/
theorem eq_zero_of_isZero {T : C ⥤ Rep.{1} K H} {X : C} (h : IsZero (T.obj X)) (v : T.obj X) :
    v = 0 :=
  congr(($(h.eq_of_src (𝟙 _) 0)).hom v)
/-- A functor that does not change the values of `T` does not change their fixed elements. -/
theorem eq_zero_of_comp_iso {G : C ⥤ C} {T : C ⥤ Rep.{1} K H} {X : C} (e : G ⋙ T ≅ T)
    (h : ∀ v : T.obj X, (T.obj X).ρ a v = v → v = 0) (v : T.obj (G.obj X))
    (hv : (T.obj (G.obj X)).ρ a v = v) : v = 0 := by
  have h₁ := h ((e.hom.app X).hom v)
    ((Rep.hom_comm_apply (e.hom.app X) a v).symm.trans (congrArg _ hv))
  exact (congr(($(e.hom_inv_id_app X)).hom v)).symm.trans
    ((congrArg (e.inv.app X).hom h₁).trans (map_zero _))

end

open QuotientStack Weil

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

section

variable {R : Type} [CommRing R] {P : GeometricPoint S F} {n : ℕ}
  (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint) {U : OpenPart S}

variable (R) in
/-- The restriction to an open part, extended by zero, does not change the stalks at the points of
this part. -/
def extendedStalkIso (hP : P.point ∈ U.1 F) :
    extendedPart F R U ⋙ systemStalk f ≅ systemStalk f :=
  have (V : WeilSystem S F R) : IsIso ((systemStalk f).map
      ((Adjunction.ofIsRightAdjoint (restriction F U R)).counit.app V)) :=
    isIso_systemStalk_map f _ (isIso_memberStalk_counit hP _)
  NatIso.ofComponents (fun V ↦ asIso ((systemStalk f).map
    ((Adjunction.ofIsRightAdjoint (restriction F U R)).counit.app V))) fun g ↦
      ((systemStalk f).map_comp _ _).symm.trans ((congrArg _
        ((Adjunction.ofIsRightAdjoint (restriction F U R)).counit.naturality g)).trans
          ((systemStalk f).map_comp _ _))

/-- The extension by zero from an open part has no stalks outside this part. -/
theorem isZero_productRep (hP : P.point ∉ U.1 F) (V : WeilSystem S F R) :
    IsZero ((extendedPart F R U ⋙ systemStalk f ⋙ productRep R).obj V) := by
  rw [IsZero.iff_id_eq_zero]
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v ↦ funext fun m ↦ ?_))
  exact @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero
    (isZero_sheafFiber_leftAdjoint hP ((restriction F U R).obj V) (op m.down))) _ _

variable (F R U) in
/-- The cohomology of the restriction of a complex to an open part, extended by zero. -/
def homologyExtendedIso (j : ℤ) : (extendedPart F R U).rightDerivedFunctorPlus ⋙
    Plus.homologyFunctor _ j ≅ Plus.homologyFunctor _ j ⋙ extendedPart F R U :=
  have h := exact_comp_extension (Adjunction.ofIsRightAdjoint (restriction F U R))
    (Adjunction.ofIsLeftAdjoint (restriction F U R))
  have := h.1
  have := h.2
  homologyRightDerivedIso (extendedPart F R U) j

variable (E U) in
/-- The stalks of the restriction of a complex to an open part, with coefficients in the algebraic
closure. -/
def largeOpenCohomologyIso (j : ℤ) : (ScalarExtension.of _ _ _ ⋙ toKaroubi _) ⋙
      largeOpen E U ⋙ largeCohomology f j ≅ Plus.homologyFunctor _ j ⋙
        ((extendedPart F (IntegerRing E) U ⋙ systemStalk f ⋙ productRep _) ⋙ extendRep _ _ _) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (ScalarExtension.ofKaroubiIso _ _) (largeCohomology f j) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (homologyStalkIso E f j) ≪≫
        Functor.isoWhiskerRight (homologyExtendedIso F _ U j)
          ((systemStalk f ⋙ productRep _) ⋙ extendRep _ _ _)

variable (E) in
/-- The restriction to an open part does not change the stalks at the points of this part, for
complexes with coefficients in the algebraic closure. -/
def largeOpenStalkIso (hP : P.point ∈ U.1 F) (j : ℤ) :
    largeOpen E U ⋙ largeCohomology f j ≅ largeCohomology f j :=
  ScalarExtension.karoubiNatIso <| largeOpenCohomologyIso E f U j ≪≫
    Functor.isoWhiskerLeft (Plus.homologyFunctor _ j) (Functor.isoWhiskerRight
      (Functor.isoWhiskerRight (extendedStalkIso _ f hP) (productRep _)) (extendRep _ _ _)) ≪≫
        (homologyStalkIso E f j).symm

end

omit [FiniteDimensional ℚ_[ℓ] E] in
variable (E) in
/-- The restriction to an open part has no stalks outside this part, and no stalk in a degree in
which the complex has none. -/
theorem eq_zero_of_largeOpen {P : GeometricPoint S F} {U : OpenPart S} {X : LargeComplex S F E}
    {n : ℕ} (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint) {j : ℤ} (h : P.point ∈ U.1 F →
      ∀ v : (largeCohomology f j).obj X, ((largeCohomology f j).obj X).ρ (1, .ofAdd 1) v = v →
        v = 0) (v : (largeCohomology f j).obj ((largeOpen E U).obj X))
    (hv : ((largeCohomology f j).obj ((largeOpen E U).obj X)).ρ (1, .ofAdd 1) v = v) : v = 0 := by
  by_cases hP : P.point ∈ U.1 F
  · exact eq_zero_of_comp_iso (largeOpenStalkIso E f hP j) (h hP) v hv
  · obtain ⟨L, ⟨r⟩⟩ := ScalarExtension.exists_retract X
    have h₁ := isZero_of_retract_comp (largeOpenCohomologyIso E f U j) r (isZero_productRep f hP _)
    exact eq_zero_of_isZero h₁ v

omit [FiniteDimensional ℚ_[ℓ] E] in
variable (E) in
/-- The restriction to an open part has no stalks outside this part. -/
theorem isZeroAt_largeOpen {P : GeometricPoint S F} {U : OpenPart S} {X : LargeComplex S F E}
    (h : P.point ∈ U.1 F → IsZeroAt P X) : IsZeroAt P ((largeOpen E U).obj X) := fun n f hn j ↦
  eq_zero_of_largeOpen E f fun hP ↦ h hP n f hn j

end WebsterWilliamson
