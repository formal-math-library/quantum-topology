import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.HomCongr

/-!
# Couniversal arrows in squares of functors

An arrow `η : F M ⟶ y` is couniversal when every arrow from a value of `F` to `y` factors through
it in one way.  If pushing along squares keeps couniversal arrows for `S` and for `P ⋙ S`, it
keeps them for `P`, and for `P` followed by an equivalence.

## Main results

* `SatakeTheory.Tori.bijective_map_comp_iff`: composition and cancellation;
* `SatakeTheory.Tori.couniversal_of_comp`: squares of two functors;
* `SatakeTheory.Tori.couniversal_of_equivalence`, `SatakeTheory.Tori.exists_couniversal_of_equivalence`:
  functors followed by equivalences.
-/

open CategoryTheory

namespace SatakeTheory.Tori

variable {C D E C' D' E' : Type*} [Category* C] [Category* D] [Category* E] [Category* C']
  [Category* D'] [Category* E']

/-- Before a couniversal arrow, an arrow is couniversal exactly when the composite is. -/
theorem bijective_map_comp_iff (P : C ⥤ D) {S : D ⥤ E} {V : D} {y : E} {c : S.obj V ⟶ y}
    (hc : ∀ Z, Function.Bijective fun φ : Z ⟶ V => S.map φ ≫ c) {M : C} (η : P.obj M ⟶ V) :
    (∀ Z, Function.Bijective fun φ : Z ⟶ M => S.map (P.map φ) ≫ S.map η ≫ c) ↔
      ∀ Z, Function.Bijective fun φ : Z ⟶ M => P.map φ ≫ η :=
  forall_congr' fun Z => by
    rw [show (fun φ : Z ⟶ M => S.map (P.map φ) ≫ S.map η ≫ c) =
      (fun ψ => S.map ψ ≫ c) ∘ fun φ => P.map φ ≫ η from funext fun φ => by simp]
    exact Function.Bijective.of_comp_iff' (hc _) _

/-- **Couniversal arrows of the first of two functors are kept** by squares that keep those of the
second and of the composite. -/
theorem couniversal_of_comp {P : C ⥤ D} {S : D ⥤ E} {P' : C' ⥤ D'} {S' : D' ⥤ E'} {s : C ⥤ C'}
    {t : D ⥤ D'} {r : E ⥤ E'} (e : P ⋙ t = s ⋙ P') (e' : S ⋙ r = t ⋙ S') {V : D} {y : E}
    {c : S.obj V ⟶ y} (hc : ∀ Z, Function.Bijective fun φ : Z ⟶ V => S.map φ ≫ c)
    (hc' : ∀ Z, Function.Bijective fun φ : Z ⟶ t.obj V =>
      S'.map φ ≫ eqToHom (Functor.congr_obj e' V).symm ≫ r.map c) {M : C}
    (h : ∀ q : S.obj (P.obj M) ⟶ y,
      (∀ Z, Function.Bijective fun φ : Z ⟶ M => S.map (P.map φ) ≫ q) →
        ∀ Z, Function.Bijective fun φ : Z ⟶ s.obj M => S'.map (P'.map φ) ≫
          eqToHom (((Functor.congr_obj e' (P.obj M)).trans
            (congrArg S'.obj (Functor.congr_obj e M))).symm) ≫ r.map q)
    {η : P.obj M ⟶ V} (hη : ∀ Z, Function.Bijective fun φ : Z ⟶ M => P.map φ ≫ η) :
    ∀ Z, Function.Bijective fun φ : Z ⟶ s.obj M =>
      P'.map φ ≫ eqToHom (Functor.congr_obj e M).symm ≫ t.map η := by
  refine (bijective_map_comp_iff P' hc' _).1 ?_
  have key := h _ ((bijective_map_comp_iff P hc η).2 hη)
  refine fun Z => Eq.mp (congrArg Function.Bijective (funext fun φ => congrArg (_ ≫ ·) ?_)) (key Z)
  have hn := Functor.congr_hom e' η
  simp only [Functor.comp_map] at hn
  simp [hn, eqToHom_map]

/-- An arrow followed by an equivalence and an isomorphism is couniversal exactly when the arrow
is. -/
theorem bijective_equivalence_comp_iff (P : C ⥤ D) (K : D ⥤ E) [K.IsEquivalence] {V : D} {y : E}
    (i : K.obj V ≅ y) {M : C} (η : P.obj M ⟶ V) :
    (∀ Z, Function.Bijective fun φ : Z ⟶ M => K.map (P.map φ) ≫ K.map η ≫ i.hom) ↔
      ∀ Z, Function.Bijective fun φ : Z ⟶ M => P.map φ ≫ η :=
  bijective_map_comp_iff P (fun _ => i.homToEquiv.bijective.comp
    ⟨K.map_injective, K.map_surjective⟩) η

/-- **Couniversal arrows of a functor followed by an equivalence are kept** by a square when those
of the functor are. -/
theorem couniversal_of_equivalence {P : C ⥤ D} {K : D ⥤ D} [K.IsEquivalence] {P' : C' ⥤ D'}
    {K' : D' ⥤ D'} [K'.IsEquivalence] {s : C ⥤ C'} {t : D ⥤ D'} (e : P ⋙ t = s ⋙ P')
    (κ : K ⋙ t ≅ t ⋙ K') {V : D} {M : C}
    (h : ∀ V' : D, Nonempty (K.obj V' ≅ V) → ∀ η : P.obj M ⟶ V',
      (∀ Z, Function.Bijective fun φ : Z ⟶ M => P.map φ ≫ η) →
        ∀ Z, Function.Bijective fun φ : Z ⟶ s.obj M =>
          P'.map φ ≫ eqToHom (Functor.congr_obj e M).symm ≫ t.map η)
    {a : K.obj (P.obj M) ⟶ V}
    (ha : ∀ Z, Function.Bijective fun φ : Z ⟶ M => K.map (P.map φ) ≫ a) :
    ∀ Z, Function.Bijective fun φ : Z ⟶ s.obj M => K'.map (P'.map φ) ≫
      (K'.map (eqToHom (Functor.congr_obj e M).symm) ≫ κ.inv.app (P.obj M)) ≫ t.map a := by
  let i := K.objObjPreimageIso V
  obtain ⟨η, hη⟩ := K.map_surjective (a ≫ i.inv)
  obtain rfl : a = K.map η ≫ i.hom := by rw [hη, Category.assoc, i.inv_hom_id, Category.comp_id]
  have h' := (bijective_equivalence_comp_iff P' K' ((κ.symm.app _ ≪≫ t.mapIso i)) _).2
    (h _ ⟨i⟩ η ((bijective_equivalence_comp_iff P K i η).1 ha))
  have hn := κ.inv.naturality η
  simp only [Functor.comp_map] at hn
  simpa [reassoc_of% hn] using h'

/-- An object that an equivalence carries to one with a couniversal arrow has one. -/
theorem exists_couniversal_of_equivalence {S : D ⥤ E} {K : D ⥤ D} [K.IsEquivalence] {K' : E ⥤ E}
    [K'.IsEquivalence] (κ : K ⋙ S ≅ S ⋙ K') {V V' : D} (i : K.obj V' ≅ V) {y : E}
    {v : S.obj V ⟶ y} (hv : ∀ Z, Function.Bijective fun φ : Z ⟶ V => S.map φ ≫ v) :
    ∃ (y' : E) (v' : S.obj V' ⟶ y'),
      ∀ Z, Function.Bijective fun φ : Z ⟶ V' => S.map φ ≫ v' := by
  let j := K'.objObjPreimageIso y
  obtain ⟨v', hv'⟩ := K'.map_surjective (κ.inv.app V' ≫ S.map i.hom ≫ v ≫ j.inv)
  refine ⟨_, v', fun Z => ?_⟩
  have hK : Function.Bijective fun ψ : S.obj Z ⟶ K'.objPreimage y => K'.map ψ :=
    ⟨K'.map_injective, K'.map_surjective⟩
  refine (Function.Bijective.of_comp_iff' hK _).1 ?_
  have h := ((κ.app Z).homCongr j.symm).bijective.comp ((hv _).comp
    (i.homToEquiv.bijective.comp (⟨K.map_injective, K.map_surjective⟩ :
      Function.Bijective fun φ : Z ⟶ V' => K.map φ)))
  refine Eq.mp (congrArg Function.Bijective (funext fun φ => ?_)) h
  have hn := κ.inv.naturality φ
  simp only [Functor.comp_map] at hn
  simp [hv', Iso.homCongr, reassoc_of% hn]

/-- **Couniversal arrows of a functor followed by an equivalence are kept**, on objects with a
couniversal arrow of a second functor, when the squares keep those of the second functor and of the
composite. -/
theorem exists_iso_couniversal {P : C ⥤ D} {K : D ⥤ D} [K.IsEquivalence] {S : D ⥤ E} {N : E ⥤ E}
    [N.IsEquivalence] {P' : C' ⥤ D'} {K' : D' ⥤ D'} [K'.IsEquivalence] {S' : D' ⥤ E'} {s : C ⥤ C'}
    {t : D ⥤ D'} {r : E ⥤ E'} (e : P ⋙ t = s ⋙ P') (e' : S ⋙ r = t ⋙ S') (κ : K ⋙ t ≅ t ⋙ K')
    (κ' : K ⋙ S ≅ S ⋙ N)
    (hS : ∀ {V : D} {y : E} (v : S.obj V ⟶ y),
      (∀ Z, Function.Bijective fun φ : Z ⟶ V => S.map φ ≫ v) →
        ∀ Z, Function.Bijective fun φ : Z ⟶ t.obj V =>
          S'.map φ ≫ eqToHom (Functor.congr_obj e' V).symm ≫ r.map v)
    (h : ∀ {M : C} {y : E} (q : (P ⋙ S).obj M ⟶ y),
      (∀ Z, Function.Bijective fun φ : Z ⟶ M => (P ⋙ S).map φ ≫ q) →
        ∀ Z, Function.Bijective fun φ : Z ⟶ s.obj M => (P' ⋙ S').map φ ≫
          eqToHom (((Functor.congr_obj e' (P.obj M)).trans
            (congrArg S'.obj (Functor.congr_obj e M))).symm) ≫ r.map q) :
    ∃ θ : (P ⋙ K) ⋙ t ≅ s ⋙ P' ⋙ K', ∀ {V : D} {y : E} (v : S.obj V ⟶ y),
      (∀ Z, Function.Bijective fun φ : Z ⟶ V => S.map φ ≫ v) →
        ∀ {M : C} (a : (P ⋙ K).obj M ⟶ V),
          (∀ Z, Function.Bijective fun φ : Z ⟶ M => (P ⋙ K).map φ ≫ a) →
            ∀ Z, Function.Bijective fun φ : Z ⟶ s.obj M =>
              (P' ⋙ K').map φ ≫ θ.inv.app M ≫ t.map a := by
  refine ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ κ ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (eqToIso e) _ ≪≫
      Functor.associator _ _ _, fun {V y} v hv {M} a ha Z => ?_⟩
  have key := couniversal_of_equivalence e κ (V := V) (M := M) (fun V' ⟨i⟩ η hη => by
    obtain ⟨y', v', hv'⟩ := exists_couniversal_of_equivalence κ' i hv
    exact couniversal_of_comp e e' hv' (hS v' hv') h hη) ha Z
  simpa using key

end SatakeTheory.Tori
