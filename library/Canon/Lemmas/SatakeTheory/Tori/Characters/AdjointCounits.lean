import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.SatakeTheory.Tori.Characters.AdjointParts

/-!
# Parts of the values of right adjoints, with a counit

Let `RB` and `RA` be right adjoint to `PB` and `PA`.  Let `PB` correspond to a functor `P`, and let
`PA` do so on the values of functors `Φ i`.  Then the values of `RB` and `RA` at corresponding
objects have the same parts for the functors `Φ i`, and those of `RB` have couniversal arrows for
`P`.

## Main results

* `SatakeTheory.Tori.HaveSameParts`: functors with the same parts;
* `SatakeTheory.Tori.haveSameParts_of_adjunctions`: the statement for categories;
* `SatakeTheory.Tori.haveSameParts_of_maps`: the statement for maps of infinity-categories.
-/

universe u

open CategoryTheory SSet InfinityCat

namespace SatakeTheory.Tori

section

variable {𝓜 C D E A B ι : Type*} [Category* 𝓜] [Category* C] [Category* D] [Category* E]
  [Category* A] [Category* B]

/-- Functors `F` and `G` with **the same parts** for functors `Φ i`, where the values of `F` are
couniversal for a functor `P`. -/
def HaveSameParts (P : C ⥤ E) (Q : 𝓜 ⥤ E) (Φ : ι → D ⥤ C) (F G : 𝓜 ⥤ C) : Prop :=
  ∃ (v : F ⋙ P ⟶ Q) (N : ι → 𝓜 ⥤ D) (a : ∀ i, N i ⋙ Φ i ⟶ F) (b : ∀ i, N i ⋙ Φ i ⟶ G),
    (∀ M Z, Function.Bijective fun g : Z ⟶ F.obj M => P.map g ≫ v.app M) ∧
    (∀ i M Z, Function.Bijective fun g : Z ⟶ (N i).obj M => (Φ i).map g ≫ (a i).app M) ∧
      ∀ i M Z, Function.Bijective fun g : Z ⟶ (N i).obj M => (Φ i).map g ≫ (b i).app M

variable {PB : C ⥤ B} {RB : B ⥤ C} (adjB : PB ⊣ RB) {PA : C ⥤ A} {RA : A ⥤ C} (adjA : PA ⊣ RA)
  {QB : 𝓜 ⥤ B} {QA : 𝓜 ⥤ A} {P : C ⥤ E} {Q : 𝓜 ⥤ E} {K : E ⥤ B} [K.IsEquivalence] {L : E ⥤ A}
  [L.IsEquivalence] (p : P ⋙ K ≅ PB) (q : Q ⋙ K ≅ QB) (l : Q ⋙ L ≅ QA) {Φ : ι → D ⥤ C}
  (hΦ : ∀ i, (Φ i).IsLeftAdjoint) (h : ∀ i, Nonempty (Φ i ⋙ PA ≅ (Φ i ⋙ P) ⋙ L))

include adjB adjA p q l hΦ h in
/-- **Parts of the values of right adjoints**, together with the counit of one adjunction, for
functors on whose values the left adjoints correspond. -/
theorem haveSameParts_of_adjunctions : HaveSameParts P Q Φ (QB ⋙ RB) (QA ⋙ RA) := by
  obtain ⟨v, hv⟩ := exists_natTrans_couniversal_of_adjunction adjB p q
  let T : B ⥤ A := K.inv ⋙ L
  let t : K ⋙ T ≅ L := (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight K.asEquivalence.unitIso.symm L ≪≫ Functor.leftUnitor L
  choose F a b ha hb using fun i => exists_parts_of_adjunctions (Φ := Φ i) adjB adjA (T := T)
    (Functor.isoWhiskerRight q.symm T ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft Q t ≪≫ l)
    ((h i).some ≪≫ Functor.isoWhiskerLeft (Φ i ⋙ P) t.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (Φ i) p) T)
  exact ⟨v, F, a, b, hv, ha, hb⟩

end

/-- **Parts of the values of right adjoints** for maps of infinity-categories. -/
theorem haveSameParts_of_maps {C T N VA VB : SSet.{u}} [Quasicategory C] [Quasicategory N]
    {φB : C ⟶ VB} {PB : VB ⟶ C}
    (adjB : (hoFunctor.map φB).toFunctor ⊣ (hoFunctor.map PB).toFunctor) {φA : C ⟶ VA} {PA : VA ⟶ C}
    (adjA : (hoFunctor.map φA).toFunctor ⊣ (hoFunctor.map PA).toFunctor) {R : C ⟶ T} {G : N ⟶ T}
    {K : T ⟶ VB} (hK : IsEquivalence K) {L : T ⟶ VA} (hL : IsEquivalence L) {jB : N ⟶ VB}
    {jA : N ⟶ VA} (p : AreNaturallyEquivalent (R ≫ K) φB) (q : AreNaturallyEquivalent jB (G ≫ K))
    (l : AreNaturallyEquivalent jA (G ≫ L)) {D ι : Type*} [Category* D]
    {Φ : ι → D ⥤ hoFunctor.obj C} (hΦ : ∀ i, (Φ i).IsLeftAdjoint)
    (h : ∀ i, Nonempty (Φ i ⋙ (hoFunctor.map φA).toFunctor ≅
      Φ i ⋙ (hoFunctor.map (R ≫ L)).toFunctor)) :
    HaveSameParts (hoFunctor.map R).toFunctor (hoFunctor.map G).toFunctor Φ
      (hoFunctor.map (jB ≫ PB)).toFunctor (hoFunctor.map (jA ≫ PA)).toFunctor := by
  have := hK.2.1
  have := hL.2.1
  have := isEquivalence_hoFunctor_map hK
  have := isEquivalence_hoFunctor_map hL
  obtain ⟨p⟩ := p.nonempty_iso_hoFunctor
  obtain ⟨q⟩ := q.nonempty_iso_hoFunctor
  obtain ⟨l⟩ := l.nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp] at p q l
  rw [hoFunctor.map_comp] at h
  rw [hoFunctor.map_comp, hoFunctor.map_comp]
  exact haveSameParts_of_adjunctions adjB adjA p q.symm l.symm hΦ h

end SatakeTheory.Tori
