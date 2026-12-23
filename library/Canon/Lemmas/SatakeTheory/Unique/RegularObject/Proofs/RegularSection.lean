import Canon.Lemmas.SatakeTheory.Unique.RegularObject.Proofs.TorsorBaseChange
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.Proofs.TorsorValues

/-!
# Universal arrows along the trivial bundle

A quasi-coherent sheaf on a classifying stack that represents the maps of the fibres at the trivial
torsor to the unit has a pullback that does so on every product with the classifying stack: it
represents the maps of the pullbacks along the trivial bundle to the structure sheaf.

## Main results

* `SatakeTheory.exists_universal_trivialBundle`: the product with a prestack.
* `SatakeTheory.exists_universal_section`: prestacks with the sheaves of such a product.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.TrivialTorsors
  DerivedGeometry.PerfectStacks LanglandsSpectral
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

section Universal

variable {S Q C M : Type*} [Category* S] [Category* Q] [Category* C] [Category* M]

/-- A functor is bijective on the maps into an object if these are read by universal arrows before
and after it. -/
theorem exists_universal_of_square {F : S ⥤ Q} {T : Q ⥤ M} {P : S ⥤ C} {I : C ⥤ M}
    (w : F ⋙ T = P ⋙ I) (A : S) (N : C) (α : P.obj A ⟶ N)
    (hα : ∀ B, Function.Bijective fun f : B ⟶ A => P.map f ≫ α)
    (h : ∀ (e : T.obj (F.obj A) = I.obj (P.obj A)) (β : T.obj (F.obj A) ⟶ I.obj N),
      β = eqToHom e ≫ I.map α → ∀ B, Function.Bijective fun f : B ⟶ F.obj A => T.map f ≫ β)
    (O : M) (hO : I.obj N = O) : ∃ β : T.obj (F.obj A) ⟶ O,
      (∀ B, Function.Bijective fun f : B ⟶ F.obj A => T.map f ≫ β) ∧
        ∀ B, Function.Bijective (I.map : (P.obj B ⟶ N) → _) →
          Function.Bijective (F.map : (B ⟶ A) → _) := by
  subst hO
  have e (B) : T.obj (F.obj B) = I.obj (P.obj B) := Functor.congr_obj w B
  refine ⟨_, h (e A) _ rfl, fun B hB => (Function.Bijective.of_comp_iff' (h (e A) _ rfl _) _).1 ?_⟩
  refine (congrArg Function.Bijective (funext fun f => ?_)).mpr
    ((eqToIso (e B)).symm.homFromEquiv.bijective.comp (hB.comp (hα B)))
  have h := Functor.congr_hom w f
  simp only [Functor.comp_map] at h
  simp [h]

/-- Bijective maps of composite functors. -/
theorem bijective_map_of_full {P : S ⥤ Q} {J : Q ⥤ C} [J.Full] [J.Faithful] {E : C ⥤ M}
    {I : Q ⥤ M} (hI : I = J ⋙ E) {D : S ⥤ C} (hD : D = P ⋙ J) {B : S} {N : Q} {O : C}
    (hN : J.obj N = O) (h : Function.Bijective (E.map : (D.obj B ⟶ O) → _)) :
    Function.Bijective (I.map : (P.obj B ⟶ N) → _) := by
  subst hI hD hN
  exact h.comp (Functor.FullyFaithful.ofFullyFaithful J).homEquiv.bijective

/-- Universal arrows along functors that agree up to an equivalence. -/
theorem exists_universal_of_equivalence {F : S ⥤ Q} {E : Q ⥤ C} [E.IsEquivalence] {V : S ⥤ C}
    (hV : V = F ⋙ E) {T : Q ⥤ M} {T' : C ⥤ M} (θ : E ⋙ T' ≅ T) {A : S} {O : M}
    {β : T.obj (F.obj A) ⟶ O}
    (hβ : ∀ B, Function.Bijective fun f : B ⟶ F.obj A => T.map f ≫ β) :
    (∃ β' : T'.obj (V.obj A) ⟶ O, ∀ B, Function.Bijective fun f : B ⟶ V.obj A => T'.map f ≫ β') ∧
      ∀ B, Function.Bijective (F.map : (B ⟶ A) → _) →
        Function.Bijective (V.map : (B ⟶ A) → _) := by
  subst hV
  exact ⟨exists_universal_of_value (F := E) (L := T') (E := 𝟭 M) θ β hβ (Iso.refl O), fun B h =>
    (Functor.FullyFaithful.ofFullyFaithful E).homEquiv.bijective.comp h⟩

end Universal

variable {k : Type u} [Field k] [CharZero k] {W : Prestack k} {π : point k ⟶ W}
  {A : qcohHo.obj (op W)} {α : (sheafPullback π).obj A ⟶ Tori.unitSheaf (point k)}
  (hα : ∀ M, Function.Bijective fun f : M ⟶ A => (sheafPullback π).map f ≫ α)

include hα in
/-- Universal arrows of a point come from the slice under it. -/
theorem exists_universal_slice {z : W.points _⦋0⦌} {j : point k ⟶ pointSlice W z}
    (hj : j ≫ pointSlice.toBase W z = π) (hj' : IsPointwiseEquivalence j) :
    ∃ α' : (sheafPullback (pointSlice.toBase W z)).obj A ⟶ Tori.unitSheaf (pointSlice W z),
      ∀ M, Function.Bijective fun f : M ⟶ A =>
          (sheafPullback (pointSlice.toBase W z)).map f ≫ α' := by
  have := quasicategory_dgAlgebra k
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have : (sheafPullback j).IsEquivalence := hj'.isEquivalence_qcohHo_map
  exact exists_universal_of_value (F := 𝟭 _) (L := sheafPullback (pointSlice.toBase W z))
    (E := sheafPullback j) (v := sheafPullback π)
    (eqToIso (by rw [Functor.id_comp, ← sheafPullback_comp, hj])) α hα
      (eqToIso (Tori.sheafPullback_unitSheaf j).symm)

variable {z : W.points _⦋0⦌} (hz : IsStronglyInitial (W.proj.app _ z))
  (ha : IsAffineMorphism (Hom.points (pointSlice.toBase W z))) {j : point k ⟶ pointSlice W z}
  (hj : j ≫ pointSlice.toBase W z = π) (hj' : IsPointwiseEquivalence j)

include hα hz ha hj hj' in
/-- **Universal arrows along the trivial bundle** on a prestack. -/
theorem exists_universal_trivialBundle (K : Prestack k) :
    ∃ β : (sheafPullback (prod.lift (toPoint K ≫ π) (𝟙 K))).obj
        ((sheafPullback (prod.fst W K)).obj A) ⟶ Tori.unitSheaf K,
      (∀ M, Function.Bijective fun f : M ⟶ (sheafPullback (prod.fst W K)).obj A =>
        (sheafPullback (prod.lift (toPoint K ≫ π) (𝟙 K))).map f ≫ β) ∧
      ∀ M, Function.Bijective ((sheafPullback (toPoint K)).map :
          ((sheafPullback π).obj M ⟶ Tori.unitSheaf (point k)) → _) →
        Function.Bijective ((sheafPullback (prod.fst W K)).map : (M ⟶ A) → _) := by
  have := quasicategory_dgAlgebra k
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  subst hj
  obtain ⟨α', hα'⟩ := exists_universal_slice hα rfl hj'
  have ht : prod.lift (toPoint K ≫ j ≫ pointSlice.toBase W z) (𝟙 K) ≫ prod.fst W K =
      (toPoint K ≫ j) ≫ pointSlice.toBase W z :=
    (prod.lift_fst _ _).trans (Category.assoc _ _ _).symm
  have hK := keepsHomUniversal_trivialBundle z hz ha (toPoint K ≫ j)
  rw [Category.assoc] at hK
  obtain ⟨β, hβ, h⟩ := exists_universal_of_square (sheafPullback_square ht) A _ α' hα'
    (bijective_sheafPullback hK ht A _ α' hα') _ (Tori.sheafPullback_unitSheaf _)
  refine ⟨β, hβ, fun M hM => h M ?_⟩
  have : (sheafPullback j).IsEquivalence := hj'.isEquivalence_qcohHo_map
  exact bijective_map_of_full (sheafPullback_comp _ _) (sheafPullback_comp _ _)
    (Tori.sheafPullback_unitSheaf j) hM

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {η : classifyingPoints k H ⟶ W.obj} (hη : IsClassifyingStack k H η)
  (hπ : IsTrivialTorsorPoint k H η π)

include hη hπ hα in
/-- **Universal arrows along the trivial bundle**, for prestacks with the sheaves of a product with
the classifying stack. -/
theorem exists_universal_section {K R : Prestack k} {s : K ⟶ R} {v : R ⟶ W} {t : R ⟶ K}
    (he : (sheafPullback (prod.lift v t)).IsEquivalence)
    (θ : sheafPullback (prod.lift v t) ⋙ sheafPullback s ≅
      sheafPullback (prod.lift (toPoint K ≫ π) (𝟙 K))) :
    (∃ β : (sheafPullback s).obj ((sheafPullback v).obj A) ⟶ Tori.unitSheaf K,
      ∀ M, Function.Bijective fun f : M ⟶ (sheafPullback v).obj A => (sheafPullback s).map f ≫ β) ∧
      ∀ M, Function.Bijective ((sheafPullback (toPoint K)).map :
          ((sheafPullback π).obj M ⟶ Tori.unitSheaf (point k)) → _) →
        Function.Bijective ((sheafPullback v).map : (M ⟶ A) → _) := by
  obtain ⟨j, hj, -⟩ := exists_lift_pointSlice_trivialTorsor (isEquivalence_toAnimated k) hπ
  have ha := isAffineMorphism_trivialTorsor hη
  have hj' : IsPointwiseEquivalence j := isPointwiseEquivalence_of_section (p := toPoint _)
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Hom.points_proj j)))
    (rlp_monomorphisms_pointSlice_proj W _ ha.2)
  obtain ⟨β, hβ, h⟩ := exists_universal_trivialBundle hα ha.2 ha.1 hj hj' K
  have hv : sheafPullback v = sheafPullback (prod.fst W K) ⋙ sheafPullback (prod.lift v t) := by
    rw [← sheafPullback_comp, prod.lift_fst]
  have h' := exists_universal_of_equivalence hv θ hβ
  exact ⟨h'.1, fun M hM => h'.2 M (h M hM)⟩

end SatakeTheory
