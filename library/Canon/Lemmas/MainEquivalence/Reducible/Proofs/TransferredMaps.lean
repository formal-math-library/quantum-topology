import Canon.Lemmas.MainEquivalence.Contraction.Proofs.CarriedMaps
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SeenValues
import Canon.Lemmas.MainEquivalence.Reducible.WordTransfers
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.ExternalComparison

/-!
# Maps from words to the crystals on two stacks

Let words have values on two stacks, and let a half-twisted crystal `F` on the first and `F'` on the
second have the same maps to the crystals that vanish on a class of points, up to a shift.  If the
values of words on both stacks agree over an open part of the second stack that carries `F'`, then
the maps from words to crystals that begin at `F` are those that begin at `F'`.

## Main results

* `SatakeTheory.MainEquivalence.bijective_colourPullback_of_isCarriedOver`: maps from a carried
  crystal.
* `SatakeTheory.MainEquivalence.WordValues.nonempty_isoAlong`: maps from words.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Function AlgebraicGeometry ClassicalLanglands DerivedGeometry
  LanglandsSpectral LanglandsSpectral.RankOne LanglandsStatement SatakeTheory.CoarseFunctor
  _root_.MainEquivalence
open DerivedGeometry.ClassicalPrestack (deRhamMap restrictPointsι)
open DerivedGeometry.Prestack hiding deRhamMap

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- Maps between isomorphic objects. -/
theorem bijective_map_of_iso {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] {F : 𝒞 ⥤ 𝒟}
    {A A' Z Z' : 𝒞} (i : A ≅ A') (j : Z ≅ Z') (h : Bijective (F.map : (A' ⟶ Z') → _)) :
    Bijective (F.map : (A ⟶ Z) → _) := by
  have h' : (F.map : (A ⟶ Z) → _) =
      (((F.mapIso i).homCongr (F.mapIso j)).symm ∘ F.map) ∘ i.homCongr j := by
    funext f
    simp
  rw [h']
  exact ((Equiv.bijective _).comp h).comp (Equiv.bijective _)

section Parts

variable {B : ClassicalPrestack k} {L : StackLine B} {T : ObjectProperty B.obj}
  (hT : B.IsOpenPart T)

variable (L) in
/-- The gerbe of square roots over an open part. -/
abbrev gerbePart : (squareRootGerbe (L.pullback (restrictPointsι B T hT.of_hom))).deRham ⟶
    (squareRootGerbe L).deRham :=
  deRhamMap (squareRootGerbeMap (restrictPointsι B T hT.of_hom) (.refl _))

/-- Maps from a carried crystal are seen on the gerbe over the part that carries it. -/
theorem bijective_colourPullback_of_isCarriedOver {A : HoHalfTwisted L} (hA : IsCarriedOver T A)
    (hB : ∀ a : (squareRootGerbe L).obj, IsReduced ((squareRootGerbe L).p.obj a) →
      ∃ x : (squareRootGerbe L).obj,
        Algebra.FiniteType k ((squareRootGerbe L).p.obj x) ∧ Nonempty (x ⟶ a))
    (Z : HoHalfTwisted L) : Bijective ((colourPullback (gerbePart L hT)).map :
      ((halfTwistedSheaf L).obj A ⟶ (halfTwistedSheaf L).obj Z) → _) := by
  let ι := restrictPointsι B T hT.of_hom
  let R := pullHalfTwisted ι (.refl (L.pullback ι))
  let q : R ⋙ halfTwistedSheaf _ ≅ halfTwistedSheaf L ⋙ colourPullback (gerbePart L hT) :=
    (Functor.isoWhiskerRight (eqToIso (pullHalfTwisted_comp_ofHalfTwisted (L := L) ι
      (.refl (L.pullback ι)))) (toSheafColours _) :) ≪≫
        (Functor.isoWhiskerLeft (ofHalfTwisted L) (toSheafColoursIso (gerbePart L hT)) :)
  have hf {B : ClassicalPrestack k} (L : StackLine B) {A A' : HoHalfTwisted L} :
      Bijective ((halfTwistedSheaf L).map : (A ⟶ A') → _) :=
    have : (toSheafColours (squareRootGerbe L).deRham).IsEquivalence :=
      InfinityCat.Operators.isEquivalence_underlyingToColours (sheafTensor _)
    ((Functor.FullyFaithful.ofFullyFaithful (ofHalfTwisted L)).comp
      (.ofFullyFaithful (toSheafColours (squareRootGerbe L).deRham))).map_bijective A A'
  refine (Bijective.of_comp_iff _ (hf L)).1 ?_
  have h := (hf (L.pullback ι)).comp (hA.bijective_map hT hB Z)
  refine (congrArg Bijective (funext fun φ => ?_)).mp
    (((q.app A).homCongr (q.app Z)).bijective.comp h)
  exact (congrArg (q.inv.app A ≫ ·) (q.hom.naturality φ)).trans (by simp)

end Parts

/-- Arrows that see the vanishing crystals, after an isomorphism. -/
theorem SeesVanishing.iso_comp {B : ClassicalPrestack k} {L : StackLine B}
    {U : ObjectProperty B.obj} {Y : Prestack k} {z : Y ⟶ (squareRootGerbe L).deRham}
    {S : HoHalfTwisted L} {M M' : sheafColours Y}
    {w : M ⟶ (colourPullback z).obj ((halfTwistedSheaf L).obj S)} (hw : SeesVanishing U z w)
    (i : M' ≅ M) : SeesVanishing U z (i.hom ≫ w) := fun T hT =>
  (congrArg Bijective (funext fun _ => (Category.assoc _ _ _).symm)).mp
    (i.symm.homFromEquiv.bijective.comp (hw T hT))

variable {B B' : ClassicalPrestack k} {L : StackLine B} {L' : StackLine B'}
  {X : Over (Spec (CommRingCat.of k))} {U : ObjectProperty B.obj}
  (hU : ∀ {a b : B.obj}, (a ⟶ b) → U a → U b) {T : ObjectProperty B'.obj} (hT : B'.IsOpenPart T)
  (hB' : ∀ a : (squareRootGerbe L').obj, IsReduced ((squareRootGerbe L').p.obj a) →
    ∃ x : (squareRootGerbe L').obj,
      Algebra.FiniteType k ((squareRootGerbe L').p.obj x) ∧ Nonempty (x ⟶ a))
  -- the objects where the words begin
  {J₀ : HoHalfTwisted L ⥤ HoHalfTwisted L'}
  {z : (squareRootGerbe L').deRham ⟶ (squareRootGerbe L).deRham}
  (q : J₀ ⋙ halfTwistedSheaf L' ≅ halfTwistedSheaf L ⋙ colourPullback z) {F : HoHalfTwisted L}
  {F' Y : HoHalfTwisted L'} {m : ℤ} (i : F' ≅ Y⟦-m⟧) (hF' : IsCarriedOver T F')
  {c : ∀ {T}, (F ⟶ T) → (Y ⟶ (J₀ ⋙ shiftFunctor _ m).obj T)}
  (hc : IsDualPair (vanishingHalfTwisted L U) (J₀ ⋙ shiftFunctor _ m) c)
  (hF : ∃ (S : HoHalfTwisted L) (r : F ⟶ S), vanishingHalfTwisted L U S ∧
    ∀ T, vanishingHalfTwisted L U T → Bijective fun φ : S ⟶ T => r ≫ φ)
  -- the values of words
  {𝔚 : Type*} [Quiver 𝔚] {v : 𝔚 → 𝔚} {W' : HoHalfTwisted L ⥤ HoHalfTwisted L}
  {Λ' : HoHalfTwisted L' ⥤ HoHalfTwisted L'} {D : WordValues 𝔚 v W' (squareRootGerbe L).deRham}
  {D' : WordValues 𝔚 v Λ' (squareRootGerbe L').deRham}
  (hD : ∀ a, ∃ (Y : Prestack k) (c : Y ⟶ D.tuples a), IsPerfectCover c)
  (hD' : ∀ a, ∃ (Y : Prestack k) (c : Y ⟶ D'.tuples a), IsPerfectCover c)
  {𝒪 : ℕ → ObjectProperty (HoHalfTwisted L)} {E : ℕ → 𝔚 → Prop}
  (h : ∀ {d a}, E d a → ∀ {T}, 𝒪 d T → vanishingValues X L U _ ((D.value a).obj T))
  (h' : ∀ a T, vanishingValues X L' ⊥ _ ((D'.value a).obj T))
  {J : ℕ → HoHalfTwisted L ⥤ HoHalfTwisted L'} {τ : ∀ d, J (d + 1) ⋙ Λ' ⟶ W' ⋙ J d}
  (θ : ∀ M, Nonempty (WordMaps.IsoAlong (D.maps (gerbePart L' hT ≫ z) M)
    (D'.maps (gerbePart L' hT) M) J τ 𝒪 E))

include hU hB' q i hF' hc hF hD hD' h h' θ in
/-- **Maps from words** to the crystals on one stack are those to the crystals on another one. -/
theorem WordValues.nonempty_isoAlong :
    Nonempty (WordMaps.IsoAlong (D.maps (𝟙 _) ((halfTwistedSheaf L).obj F))
      (D'.maps (𝟙 _) ((halfTwistedSheaf L').obj F')) J τ 𝒪 E) := by
  let j := gerbePart L' hT
  obtain ⟨S, r, hS, hr⟩ := hF
  obtain ⟨w, hw⟩ := exists_seesVanishing r hr
  obtain ⟨w', hw'⟩ := exists_seesVanishing_of_isDualPair q hc hS r hr
  replace hw' := hw'.iso_comp ((halfTwistedSheaf L').mapIso i)
  replace hw' := hw'.restrict (z' := j ≫ z) rfl fun T₁ _ =>
    bijective_map_of_iso (Iso.refl _) (q.symm.app T₁)
      (bijective_colourPullback_of_isCarriedOver hT hF' hB' _)
  obtain ⟨φ⟩ := D.nonempty_iso (𝒪 := 𝒪) (E := E) hU hD h hw hw'
  obtain ⟨θ⟩ := θ ((colourPullback j).obj ((halfTwistedSheaf L').obj F'))
  obtain ⟨w₁, hw₁⟩ := exists_seesVanishing (U := ⊥) (𝟙 F') fun T _ =>
    (congrArg Bijective (funext fun _ => (Category.id_comp _).symm)).mp bijective_id
  obtain ⟨e, -, -⟩ := exists_colourPullback_id (Category.comp_id (𝟙 (squareRootGerbe L').deRham))
  let e := eqToIso (colourPullback_of_comp
    (Category.comp_id (𝟙 (squareRootGerbe L').deRham))).symm ≪≫ e
  have hw₂ := hw₁.restrict (j := j) (z' := j) (Category.comp_id _) fun T₁ _ =>
    bijective_map_of_iso (Iso.refl _) (e.app _)
      (bijective_colourPullback_of_isCarriedOver hT hF' hB' T₁)
  obtain ⟨ψ⟩ := D'.nonempty_iso (𝒪 := fun _ => ⊤) (E := E) (fun _ h => h) hD'
    (fun {_ a} _ {T₁} _ => h' a T₁) hw₂ hw₁
  exact ⟨θ.trans φ ψ⟩

end SatakeTheory.MainEquivalence
