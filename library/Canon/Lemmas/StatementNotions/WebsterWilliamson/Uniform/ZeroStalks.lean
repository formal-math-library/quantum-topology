import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Cohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.BraidAtlas
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Complexes
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.OpenStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.StalkMaps

/-!
# Complexes without stalks are zero

An object of the equivariant derived category is zero if its stalks at the points over the finite
fields are. Its restriction to an open part is zero if its stalks at the points of this part are.

## Main results

* `WebsterWilliamson.isZero_of_isZeroAt`
* `WebsterWilliamson.isZero_largeOpen`
-/

open CategoryTheory Limits DerivedCategory Idempotents StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

section

variable {A B C D K H ι : Type*} [Category* A] [Category* B] [Category* C] [Category* D]

/-- A commutative square of functors preserves direct summands. -/
theorem nonempty_retract_of_iso {I : A ⥤ B} {T : B ⥤ D} {T' : A ⥤ C} {J : C ⥤ D}
    (e : I ⋙ T ≅ T' ⋙ J) {L : A} {M : B} (r : Retract M (I.obj L)) :
    Nonempty (Retract (T.obj M) (J.obj (T'.obj L))) :=
  ⟨(r.map T).trans (.ofIso (e.app L))⟩

/-- A direct summand `T X` of an object `Y` is zero, if functors to representations detect the maps
of `Y` on the fixed elements, and have no fixed elements at `T X`. -/
theorem isZero_of_forall_rep [CommRing K] [Monoid H] {a : H} [HasZeroMorphisms D] {T : C ⥤ D}
    (G : ι → D ⥤ Rep.{1} K H) {Q : ι → C ⥤ Rep.{1} K H} (hQ : ∀ i, Q i = T ⋙ G i) {X : C} {Y : D}
    (s : Retract (T.obj X) Y) (hY : ∀ g : Y ⟶ Y, (∀ i (v : (G i).obj Y),
      ((G i).obj Y).ρ a v = v → ((G i).map g).hom v = 0) → g = 0)
    (hX : ∀ i (v : (Q i).obj X), ((Q i).obj X).ρ a v = v → v = 0) : IsZero (T.obj X) := by
  obtain rfl : Q = fun i ↦ T ⋙ G i := funext hQ
  have h : s.i ≫ (s.r ≫ s.i) ≫ s.r = 𝟙 _ := by simp
  rw [IsZero.iff_id_eq_zero, ← h, hY (s.r ≫ s.i) fun i v hv ↦ ?_, zero_comp, comp_zero]
  have h₁ := hX i (((G i).map s.r).hom v)
    ((Rep.hom_comm_apply ((G i).map s.r) a v).symm.trans (congrArg _ hv))
  exact (congr(($((G i).map_comp s.r s.i)).hom v)).trans
    ((congrArg ((G i).map s.i).hom h₁).trans (map_zero _))

end

/-- A direct summand of a bounded complex is zero if its cohomology is. The functors `T j` are the
cohomology. -/
theorem ScalarExtension.isZero_of_forall_isZero {R K A : Type*} [CommRing R] [Field K] [Algebra R K]
    [FaithfulSMul R K] [Category* A] [Abelian A] [Linear R A] [HasDerivedCategory A] [CharZero K]
    [Algebra.IsAlgebraic R K] {M : Karoubi (ScalarExtension R K (Plus A))} {L : Plus A} {b : ℤ}
    (hL : L.IsLE b) (r : Retract M ((of R K _ ⋙ toKaroubi _).obj L))
    {T : ℤ → Karoubi (ScalarExtension R K (Plus A)) ⥤ Karoubi (ScalarExtension R K A)}
    (hT : ∀ j, T j = mapKaroubi R K (Plus.homologyFunctor A j)) (h : ∀ j, IsZero ((T j).obj M)) :
    IsZero M := by
  obtain rfl : T = fun j ↦ mapKaroubi R K (Plus.homologyFunctor A j) := funext hT
  exact isZero_of_isZero_homology hL r h

instance {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    (t : Triangulated.TStructure C) : t.minus.IsStableUnderRetracts where
  of_retract r := fun ⟨n, h⟩ ↦ ⟨n, by
    rw [t.isLE_iff_isZero_truncGT_obj] at h ⊢
    exact .of_mono (r.map (t.truncGT n)).i h⟩

/-- The extension of a fully faithful functor to extensions of scalars detects zero objects. -/
theorem ScalarExtension.isZero_of_mapKaroubi {R A C D : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Category* C] [Preadditive C] [Linear R C] [Category* D] [Preadditive D]
    [Linear R D] (T : C ⥤ D) [T.Additive] [T.Linear R] [T.Full] [T.Faithful]
    {X : Karoubi (ScalarExtension R A C)}
    (h : IsZero ((mapKaroubi R A T).obj X)) : IsZero X := by
  let e : (X.X.obj ⟶ X.X.obj) ≃ₗ[R] (T.obj X.X.obj ⟶ T.obj X.X.obj) :=
    .ofBijective (T.mapLinearMap R) ⟨T.map_injective, T.map_surjective⟩
  have h₁ : (mapKaroubi R A T).map (𝟙 X) = (mapKaroubi R A T).map 0 := h.eq_of_src _ _
  exact (IsZero.iff_id_eq_zero _).2
    (Karoubi.hom_ext _ _ ((e.lTensor A).injective (congrArg Karoubi.Hom.f h₁)))

open QuotientStack Weil

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {T : Type} [CommRing T] [Algebra k T] [Algebra.FiniteType k T] {x : S.Points T}

variable (S F E) in
/-- The cohomology sheaves of a complex that has coefficients in a finite extension. -/
def largeHomologyIso (j : ℤ) :
    (ScalarExtension.of _ _ _ ⋙ toKaroubi _) ⋙ largeHomology (S := S) (F := F) E j ≅
      Plus.homologyFunctor _ j ⋙ ScalarExtension.of _ _ _ ⋙ toKaroubi _ :=
  ScalarExtension.ofKaroubiIso _ _

/-- A direct summand of a complex with uniform cohomology in a degree has no cohomology in this
degree, if it has no stalks in it. -/
theorem isZero_largeHomology (hx : IsAtlas x) {L : Plus (WeilSystem S F (IntegerRing E))} {j : ℤ}
    (hL : uniformSystem S F _ ((Plus.homologyFunctor _ j).obj L))
    (hL' : ∀ P : GeometricPoint S F, IsNearlyAdic (ℓ : IntegerRing E)
      ((stalkSystem P.toPoint).obj ((Plus.homologyFunctor _ j).obj L))) {M : LargeComplex S F E}
    (r : Retract M ((ScalarExtension.of _ _ _ ⋙ toKaroubi _).obj L))
    (h : ∀ (P : GeometricPoint S F) (n : ℕ) (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint), n ≠ 0 →
      ∀ v : (largeCohomology f j).obj M, ((largeCohomology f j).obj M).ρ (1, .ofAdd 1) v = v →
        v = 0) : IsZero ((largeHomology E j).obj M) := by
  obtain ⟨s⟩ := nonempty_retract_of_iso (largeHomologyIso S F E j) r
  exact isZero_of_forall_rep (T := largeHomology E j)
    (ι := { i : Σ (P : GeometricPoint S F) (n : ℕ),
      frobeniusPoint^[n] P.toPoint ≅ P.toPoint // i.2.1 ≠ 0 }) (fun i ↦ largeStalk E i.1.2.2)
    (Q := fun i ↦ largeCohomology i.1.2.2 j) (fun _ ↦ rfl) (a := (1, .ofAdd 1)) s
    (fun g hg ↦ eq_zero_of_largeStalk hx hL hL' hL g fun P n f hn ↦ hg ⟨⟨P, n, f⟩, hn⟩)
      fun i ↦ h i.1.1 i.1.2.1 i.1.2.2 i.2

/-- A direct summand of a bounded complex with uniform cohomology is zero if its stalks are. -/
theorem isZero_of_forall_isZeroAt (hx : IsAtlas x) {L : Plus (WeilSystem S F (IntegerRing E))}
    {b : ℤ} (hb : L.IsLE b) (hL : cohomologyProperty (uniformSystem S F _) L)
    (hL' : ∀ j (P : GeometricPoint S F), IsNearlyAdic (ℓ : IntegerRing E)
      ((stalkSystem P.toPoint).obj ((Plus.homologyFunctor _ j).obj L))) {M : LargeComplex S F E}
    (r : Retract M ((ScalarExtension.of _ _ _ ⋙ toKaroubi _).obj L)) (h : ∀ P, IsZeroAt P M) :
    IsZero M :=
  ScalarExtension.isZero_of_forall_isZero hb r (T := largeHomology E) (fun _ ↦ rfl) fun j ↦
    isZero_largeHomology hx (hL j) (hL' j) r fun P n f hn ↦ h P n f hn j

/-- An equivariant complex is bounded. -/
theorem exists_isLE [S.IsAlgebraic] {L : Plus (WeilSystem S F (IntegerRing E))}
    (hL : latticeComplex S F E L) : ∃ b, L.IsLE b := by
  have key : latticeComplex S F E ≤ Plus.TStructure.t.minus := by
    refine (ObjectProperty.triangEnvelope_le_iff _).2 ?_
    rintro K ⟨V, hV, ⟨e⟩⟩
    exact Plus.TStructure.t.minus.prop_of_iso e ⟨0, inferInstance⟩
  exact key _ hL

/-- The restriction of a complex to an open part, extended by zero, is bounded if the complex is. -/
theorem isLE_extendedPart {R : Type} [CommRing R] (U : OpenPart S) {L : Plus (WeilSystem S F R)}
    {b : ℤ} (hL : L.IsLE b) : ((extendedPart F R U).rightDerivedFunctorPlus.obj L).IsLE b := by
  rw [← Plus.isLE_ι_obj_iff, isLE_iff]
  exact fun i hi ↦ ((extendedPart F R U).map_isZero (Plus.isZero_homology_of_isLE L b i hi)).of_iso
    ((homologyExtendedIso F R U i).app L)

/-- The restriction of a complex to an open part, extended by zero, has nearly adic stalks if the
complex has. -/
theorem isNearlyAdic_extendedPart {R : Type} [CommRing R] [IsNoetherianRing R] {a : R}
    {P : GeometricPoint S F} (U : OpenPart S) {L : Plus (WeilSystem S F R)} {j : ℤ}
    (h : IsNearlyAdic a ((stalkSystem P.toPoint).obj ((Plus.homologyFunctor _ j).obj L))) :
    IsNearlyAdic a ((stalkSystem P.toPoint).obj ((Plus.homologyFunctor _ j).obj
      ((extendedPart F R U).rightDerivedFunctorPlus.obj L))) := by
  refine ObjectProperty.prop_of_iso (IsNearlyAdic a) ((stalkSystem P.toPoint).mapIso
    ((homologyExtendedIso F R U j).app L)).symm ?_
  by_cases hP : P.point ∈ U.1 F
  · exact ObjectProperty.prop_of_iso (IsNearlyAdic a) ((Endofunctor.Algebra.forget _).mapIso
      ((extendedStalkIso R (n := 0) (.refl P.toPoint) hP).app _)).symm h
  · exact isNearlyAdic_of_isZero (Functor.isZero _ fun m ↦ isZero_sheafFiber_leftAdjoint hP _ m)

variable [S.IsAlgebraic] [NeZero (ℓ : k)]

variable (E) in
/-- The inclusion of the equivariant derived category is faithful, so it detects zero objects. -/
theorem isZero_of_toLarge {X : RationalComplex S F E} (h : IsZero ((toLarge S F E).obj X)) :
    IsZero X :=
  .of_full_of_faithful_of_isZero (toLattices S F E) X (ScalarExtension.isZero_of_mapKaroubi _ h)

variable (F E) in
/-- The restriction to an open part, on complexes that have coefficients in a finite extension. -/
def largeOpenIso (U : OpenPart S) :
    (ScalarExtension.of _ _ _ ⋙ toKaroubi _) ⋙ largeOpen (F := F) E U ≅
      (extendedPart F (IntegerRing E) U).rightDerivedFunctorPlus ⋙
        ScalarExtension.of _ _ _ ⋙ toKaroubi _ :=
  ScalarExtension.ofKaroubiIso _ _

/-- An object of the equivariant derived category is zero if its stalks are. -/
theorem isZero_of_isZeroAt (hx : IsAtlas x) {X : RationalComplex S F E}
    (h : ∀ P, IsZeroAt P ((toLarge S F E).obj X)) : IsZero X := by
  obtain ⟨L, ⟨r⟩⟩ := exists_retract_ofLattice X
  obtain ⟨b, hb⟩ := exists_isLE L.property
  obtain ⟨s⟩ := nonempty_retract_of_iso (toLargeIso S F E) r
  exact isZero_of_toLarge E (isZero_of_forall_isZeroAt hx hb
    (cohomologyProperty_uniformSystem L.property) (isNearlyAdic_homology L.property) s h)

/-- The restriction of an object of the equivariant derived category to an open part is zero if its
stalks at the points of this part are. -/
theorem isZero_largeOpen (hx : IsAtlas x) {X : RationalComplex S F E} {U : OpenPart S}
    (h : ∀ P : GeometricPoint S F, P.point ∈ U.1 F → IsZeroAt P ((toLarge S F E).obj X)) :
    IsZero ((largeOpen E U).obj ((toLarge S F E).obj X)) := by
  obtain ⟨L, ⟨r⟩⟩ := exists_retract_ofLattice X
  obtain ⟨b, hb⟩ := exists_isLE L.property
  obtain ⟨s⟩ := nonempty_retract_of_iso (toLargeIso S F E) r
  obtain ⟨t⟩ := nonempty_retract_of_iso (largeOpenIso F E U) s
  refine isZero_of_forall_isZeroAt hx (isLE_extendedPart U hb) (fun j ↦ ?_) (fun j P ↦ ?_) t
    fun P ↦ isZeroAt_largeOpen E (h P)
  · exact ObjectProperty.prop_of_iso _ ((homologyExtendedIso F _ U j).app L.obj).symm
      (uniformSystem_leftAdjoint U (cohomologyProperty_uniformSystem L.property j))
  · exact isNearlyAdic_extendedPart U (isNearlyAdic_homology L.property j P)

end WebsterWilliamson
