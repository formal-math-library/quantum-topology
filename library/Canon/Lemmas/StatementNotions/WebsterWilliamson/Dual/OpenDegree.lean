import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Localisation
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.OneDegree
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.ZeroStalks

/-!
# Complexes with stalks in one degree

Let `U` and `V` be open parts. If an object of the equivariant derived category has no stalks on `U`
and stalks in one degree only on `V`, then its restriction to `V` is a direct summand of a Weil
sheaf, in this degree, that has no stalks on `U`.

## Main results

* `WebsterWilliamson.exists_retract_largeOpen`
-/

open CategoryTheory Limits Idempotents DerivedCategory Pretriangulated
  StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

/-- Let `A` and `C` be a localisation. A direct summand of an object is a direct summand of the
value of `C`, if `A` vanishes on it. -/
theorem ScalarExtension.nonempty_retract_of_isLocalisation {R K D : Type*} [CommRing R] [Field K]
    [CharZero K] [Algebra R K] [FaithfulSMul R K] [Algebra.IsAlgebraic R K] [Category* D]
    [Preadditive D] [Linear R D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D n).Linear R]
    [Pretriangulated D] {A C : D ⥤ D} {τ : A ⟶ 𝟭 D} {η : 𝟭 D ⟶ C} (h : IsLocalisation τ η)
    {A' : Karoubi (ScalarExtension R K D) ⥤ Karoubi (ScalarExtension R K D)} [A'.Additive]
    [A'.Linear K] (a : (of R K D ⋙ toKaroubi _) ⋙ A' ≅ A ⋙ of R K D ⋙ toKaroubi _)
    {M : Karoubi (ScalarExtension R K D)} (hM : IsZero (A'.obj M)) {L : D}
    (r : Retract M ((of R K D ⋙ toKaroubi _).obj L)) :
    Nonempty (Retract M ((of R K D ⋙ toKaroubi _).obj (C.obj L))) := by
  let I := of R K D ⋙ toKaroubi _
  obtain ⟨δ, hδ⟩ := h.1 L
  let σ : A' ⟶ 𝟭 _ := karoubiNatTrans (a.hom ≫ Functor.whiskerRight τ I)
  have h₁ : σ.app (I.obj L) = a.hom.app L ≫ I.map (τ.app L) := karoubiNatTrans_app _ L
  have h₂ : σ.app (I.obj L) ≫ r.r = 0 :=
    (σ.naturality r.r).symm.trans (by rw [hM.eq_of_src (σ.app M) 0, comp_zero])
  have h₃ : I.map (τ.app L) ≫ r.r = 0 := by
    rw [← cancel_epi (a.hom.app L), ← Category.assoc, ← h₁, h₂, comp_zero]
  exact nonempty_retract_obj₃ I hδ r
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r.i) h₃).trans zero_comp))

open QuotientStack Weil

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

variable (F) in
/-- The restriction of a Weil sheaf to the closed complement of `U`. -/
abbrev closedQuotient (O : Type) [CommRing O] (U : OpenPart S) :
    WeilSystem S F O ⥤ WeilSystem S F O :=
  cokernel (Adjunction.ofIsRightAdjoint (restriction F U O)).counit

omit [FiniteDimensional ℚ_[ℓ] E] in
/-- A direct summand of a complex is a direct summand of the restriction of the complex to the
closed complement of an open part, if it vanishes on the open part. -/
theorem nonempty_retract_closedQuotient {U : OpenPart S} {M : LargeComplex S F E}
    (hM : IsZero ((largeOpen E U).obj M)) {L : Plus (WeilSystem S F (IntegerRing E))}
    (r : Retract M ((ScalarExtension.of _ _ _ ⋙ toKaroubi _).obj L)) :
    Nonempty (Retract M ((ScalarExtension.of _ _ _ ⋙ toKaroubi _).obj
      ((closedQuotient F (IntegerRing E) U).rightDerivedFunctorPlus.obj L))) :=
  ScalarExtension.nonempty_retract_of_isLocalisation
    (isLocalisation_extension (Adjunction.ofIsRightAdjoint (restriction F U (IntegerRing E)))
      (Adjunction.ofIsLeftAdjoint (restriction F U _))) (largeOpenIso F E U) hM r

section

variable {O : Type} [CommRing O] (U : OpenPart S)

/-- The cohomology of the restriction of a complex to a closed complement. -/
theorem nonempty_homology_closedQuotient_iso (K : Plus (WeilSystem S F O)) (j : ℤ) :
    Nonempty ((Plus.homologyFunctor _ j).obj
        ((closedQuotient F O U).rightDerivedFunctorPlus.obj K) ≅
      (closedQuotient F O U).obj ((Plus.homologyFunctor _ j).obj K)) := by
  obtain ⟨_, _⟩ := exact_cokernel_counit (Adjunction.ofIsRightAdjoint (restriction F U O))
    (Adjunction.ofIsLeftAdjoint (restriction F U O))
  exact ⟨(homologyRightDerivedIso (closedQuotient F O U) j).app K⟩

/-- The restriction of a complex to a closed complement is bounded if the complex is. -/
theorem isLE_closedQuotient {K : Plus (WeilSystem S F O)} {b : ℤ} (hK : K.IsLE b) :
    ((closedQuotient F O U).rightDerivedFunctorPlus.obj K).IsLE b := by
  rw [← Plus.isLE_ι_obj_iff, isLE_iff]
  intro j hj
  obtain ⟨i⟩ := nonempty_homology_closedQuotient_iso U K j
  exact ((closedQuotient F O U).map_isZero (Plus.isZero_homology_of_isLE K b j hj)).of_iso i

variable [IsNoetherianRing O] {V : WeilSystem S F O}

/-- The restriction of a uniform Weil sheaf to a closed complement is uniform. -/
theorem uniformSystem_closedQuotient (hV : uniformSystem S F O V) :
    uniformSystem S F O ((closedQuotient F O U).obj V) :=
  have h := shortExact_counit (Adjunction.ofIsRightAdjoint (restriction F U O)) V
  prop_of_epi h.exact h.epi_g (uniformSystem_leftAdjoint U hV) hV

/-- The restriction of a Weil sheaf to a closed complement has nearly adic stalks if the sheaf
has. -/
theorem isNearlyAdic_closedQuotient {a : O} {P : GeometricPoint S F}
    (h : IsNearlyAdic a ((stalkSystem P.toPoint).obj V)) :
    IsNearlyAdic a ((stalkSystem P.toPoint).obj ((closedQuotient F O U).obj V)) := by
  by_cases hP : P.point ∈ U.1 F
  · exact isNearlyAdic_of_isZero (Functor.isZero _ fun m ↦ isZero_memberStalk_closed hP _ m)
  · have h' : IsIso ((stalkSystem P.toPoint).map ((cokernel.π (Adjunction.ofIsRightAdjoint
        (restriction F U O)).counit).app V)) :=
      @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (isIso_memberStalk_cokernel_π hP V)
    exact ObjectProperty.prop_of_iso (IsNearlyAdic a) (@asIso _ _ _ _ _ h') h

end

variable {T : Type} [CommRing T] [Algebra k T] [Algebra.FiniteType k T] {x : S.Points T}

/-- A direct summand of a bounded complex with uniform cohomology is a direct summand of a Weil
sheaf without stalks on `U`, in degree `e`, if it has no stalks on `U`, and no stalks in the other
degrees. -/
theorem exists_retract_of_stalks (hx : IsAtlas x) {L : Plus (WeilSystem S F (IntegerRing E))}
    {b : ℤ} (hb : L.IsLE b) (hL : cohomologyProperty (uniformSystem S F _) L)
    (hL' : ∀ j (P : GeometricPoint S F), IsNearlyAdic (ℓ : IntegerRing E)
      ((stalkSystem P.toPoint).obj ((Plus.homologyFunctor _ j).obj L))) {M : LargeComplex S F E}
    (r : Retract M ((ScalarExtension.of _ _ _ ⋙ toKaroubi _).obj L)) {U : OpenPart S}
    (hU : ∀ P : GeometricPoint S F, P.point ∈ U.1 F → IsZeroAt P M) {e : ℤ}
    (h : ∀ (P : GeometricPoint S F) (n : ℕ) (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint), n ≠ 0 →
      ∀ j ≠ e, ∀ v : (largeCohomology f j).obj M,
        ((largeCohomology f j).obj M).ρ (1, .ofAdd 1) v = v → v = 0) :
    ∃ W : WeilSystem S F (IntegerRing E), uniformSystem S F _ W ∧
      (∀ P : GeometricPoint S F, IsNearlyAdic (ℓ : IntegerRing E) ((stalkSystem P.toPoint).obj W)) ∧
      (∀ P : GeometricPoint S F, P.point ∈ U.1 F → ∀ m, IsZero ((memberStalk P.toPoint m).obj W)) ∧
      Nonempty (Retract M ((ScalarExtension.of _ _ _ ⋙ toKaroubi _).obj
        (((Plus.singleFunctor _ 0).obj W)⟦-e⟧))) := by
  obtain ⟨s⟩ := nonempty_retract_of_iso (largeOpenIso F E U) r
  obtain ⟨t⟩ := nonempty_retract_closedQuotient (isZero_of_forall_isZeroAt hx
    (isLE_extendedPart U hb) (fun j ↦ ObjectProperty.prop_of_iso _
      ((homologyExtendedIso F _ U j).app L).symm (uniformSystem_leftAdjoint U (hL j)))
        (fun j P ↦ isNearlyAdic_extendedPart U (hL' j P)) s fun P ↦ isZeroAt_largeOpen E (hU P)) r
  obtain ⟨u⟩ := ScalarExtension.nonempty_retract_homology (isLE_closedQuotient U hb) t
    (T := largeHomology E) (fun _ ↦ rfl) fun j hj ↦
      isZero_largeHomology hx (hL j) (hL' j) r fun P n f hn ↦ h P n f hn j hj
  obtain ⟨i⟩ := nonempty_homology_closedQuotient_iso U L e
  exact ⟨_, ObjectProperty.prop_of_iso _ i.symm (uniformSystem_closedQuotient U (hL e)),
    fun P ↦ ObjectProperty.prop_of_iso (IsNearlyAdic _) ((stalkSystem P.toPoint).mapIso i.symm)
      (isNearlyAdic_closedQuotient U (hL' e P)), fun P hP m ↦
        (isZero_memberStalk_closed hP _ m).of_iso ((memberStalk P.toPoint m).mapIso i), ⟨u⟩⟩

variable [S.IsAlgebraic] [NeZero (ℓ : k)]

/-- **Complexes with stalks in one degree.** If, on `V`, an object of the equivariant derived
category has stalks in degree `e` only, and none on `U`, then its restriction to `V` is a direct
summand of a Weil sheaf, in degree `e`, without stalks on `U`. -/
theorem exists_retract_largeOpen (hx : IsAtlas x) {X : RationalComplex S F E} {U V : OpenPart S}
    {e : ℤ} (hU : ∀ P : GeometricPoint S F, P.point ∈ V.1 F → P.point ∈ U.1 F →
      IsZeroAt P ((toLarge S F E).obj X))
    (hV : ∀ P : GeometricPoint S F, P.point ∈ V.1 F →
      ∀ (n : ℕ) (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint), n ≠ 0 → ∀ j ≠ e,
        ∀ v : (largeCohomology f j).obj ((toLarge S F E).obj X),
          ((largeCohomology f j).obj ((toLarge S F E).obj X)).ρ (1, .ofAdd 1) v = v → v = 0) :
    ∃ W : WeilSystem S F (IntegerRing E), uniformSystem S F _ W ∧
      (∀ P : GeometricPoint S F, IsNearlyAdic (ℓ : IntegerRing E) ((stalkSystem P.toPoint).obj W)) ∧
      (∀ P : GeometricPoint S F, P.point ∈ U.1 F → ∀ m, IsZero ((memberStalk P.toPoint m).obj W)) ∧
      Nonempty (Retract ((largeOpen E V).obj ((toLarge S F E).obj X))
        ((ScalarExtension.of _ _ _ ⋙ toKaroubi _).obj
          (((Plus.singleFunctor _ 0).obj W)⟦-e⟧))) := by
  obtain ⟨L, ⟨r⟩⟩ := exists_retract_ofLattice X
  obtain ⟨b, hb⟩ := exists_isLE L.property
  obtain ⟨s⟩ := nonempty_retract_of_iso (toLargeIso S F E) r
  obtain ⟨t⟩ := nonempty_retract_of_iso (largeOpenIso F E V) s
  exact exists_retract_of_stalks hx (isLE_extendedPart V hb) (fun j ↦ ObjectProperty.prop_of_iso _
    ((homologyExtendedIso F _ V j).app L.obj).symm
      (uniformSystem_leftAdjoint V (cohomologyProperty_uniformSystem L.property j)))
    (fun j P ↦ isNearlyAdic_extendedPart V (isNearlyAdic_homology L.property j P))
    (M := (largeOpen E V).obj ((toLarge S F E).obj X)) t
    (fun P hP ↦ isZeroAt_largeOpen E fun h ↦ hU P h hP)
    fun P n f hn j hj ↦ eq_zero_of_largeOpen E f fun hP ↦ hV P hP n f hn j hj

end WebsterWilliamson
