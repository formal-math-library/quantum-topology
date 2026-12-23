import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.VanishingProducts
import Canon.Lemmas.MainEquivalence.Reducible.DualPairs
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordValues

/-!
# Maps from words to crystals that vanish on a part

Let `S` be a half-twisted crystal, and let the maps from `S` to the half-twisted crystals that
vanish on a class of points be seen along an arrow from a sheaf to an inverse image of `S`.  If the
values of words vanish on the class, then the maps from exterior products of the sheaf to these
values are those from exterior products of `S`, so they are the same for all such arrows.

## Main definitions

* `SatakeTheory.MainEquivalence.vanishingValues`: values that vanish on a class of points.
* `SatakeTheory.MainEquivalence.SeesVanishing`: arrows along which maps to these crystals are seen.

## Main results

* `SatakeTheory.MainEquivalence.SeesVanishing.bijective_pull`: maps from exterior products.
* `SatakeTheory.MainEquivalence.exists_seesVanishing_of_isDualPair`: arrows from dual pairs.
* `SatakeTheory.MainEquivalence.WordValues.nonempty_iso`: maps from words.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Function AlgebraicGeometry ClassicalLanglands DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne LanglandsStatement
  SatakeTheory.CoarseFunctor
open SatakeTheory.Tori (bundlePart)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {B : ClassicalPrestack k}
  {X : Over (Spec (CommRingCat.of k))} {L : StackLine B} {U : ObjectProperty B.obj}
  (hU : ∀ {a b : B.obj}, (a ⟶ b) → U a → U b)

variable (X L U) in
/-- The restrictions of half-twisted crystals with labels that vanish on a class of points. -/
def vanishingValues (T : Prestack k) :
    ObjectProperty (sheafColours (prod (squareRootGerbe L).deRham T)) :=
  fun M => ∃ (ι : Type u) (N : HoHalfTwistedProd L (pointsStack X ι)) (f : T ⟶ tuplesDeRham X ι)
    (σ : prod (squareRootGerbe L).deRham T ⟶ ((squareRootGerbe L).prod (pointsStack X ι)).deRham),
    vanishingHalfTwistedProd L U _ N ∧ σ ≫ bundlePart X (squareRootGerbe L) ι = prod.fst _ _ ∧
      σ ≫ Tori.tuplePart (squareRootGerbe L) ι = prod.snd _ _ ≫ f ∧
        Nonempty (M ≅ (colourPullback σ).obj ((halfTwistedProdSheaf L _).obj N))

variable (U) in
/-- An arrow to an inverse image of `S` **sees the vanishing crystals** if the maps from `S` to them
are the composites with it. -/
def SeesVanishing {Y : Prestack k} (z : Y ⟶ (squareRootGerbe L).deRham) {S : HoHalfTwisted L}
    {M : sheafColours Y} (w : M ⟶ (colourPullback z).obj ((halfTwistedSheaf L).obj S)) : Prop :=
  ∀ T, vanishingHalfTwisted L U T → Bijective fun φ : S ⟶ T =>
    w ≫ (colourPullback z).map ((halfTwistedSheaf L).map φ)

include hU in
/-- Maps from exterior products to vanishing values are seen along arrows that see the vanishing
crystals. -/
theorem SeesVanishing.bijective_pull {Y : Prestack k} {z : Y ⟶ (squareRootGerbe L).deRham}
    {S : HoHalfTwisted L} {E : sheafColours Y}
    {w : E ⟶ (colourPullback z).obj ((halfTwistedSheaf L).obj S)} (hw : SeesVanishing U z w)
    {T Y₀ : Prestack k} {c : Y₀ ⟶ T} (hc : IsPerfectCover c)
    {M : sheafColours (prod (squareRootGerbe L).deRham T)} (hM : vanishingValues X L U T M)
    (P : sheafColours T) :
    Bijective (ExteriorHom.pull (P := P) (M := M) (Category.comp_id z) w) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨ι, N, f, σ, hN, hσ, hσ', ⟨j⟩⟩ := hM
  have hid (A : Prestack k) : IsIso (prod.lift (prod.fst A T) (prod.snd A T)) := by
    have h : prod.lift (prod.fst A T) (prod.snd A T) = 𝟙 _ :=
      prod.hom_ext ((prod.lift_fst _ _).trans (Category.id_comp _).symm)
        ((prod.lift_snd _ _).trans (Category.id_comp _).symm)
    rw [h]
    infer_instance
  have h := bijective_exteriorArrow_comp (prod.map_fst z (𝟙 T)).symm
    ((prod.map_snd z (𝟙 T)).trans (Category.comp_id _)) w (hid _) (hid _) hc
    (N := (colourPullback (prod.map (𝟙 _) (𝟙 T))).obj M)
    (fun {d} hd hd' V _ _ F a ha => ?_) P
  · refine (congrArg Bijective (funext fun r => ?_)).mp ((eqToIso (colourPullback_obj_of_comp
      (by simp [prod.map_map]) M).symm).homToEquiv.bijective.comp h)
    simp only [ExteriorHom.pull, restrictArrow, comp_apply, Iso.homToEquiv_apply, eqToIso.hom,
      Category.assoc]
  · have e := colourPullback_of_comp (by simp [prod.map_id_id] :
      d ≫ prod.map (𝟙 (squareRootGerbe L).deRham) (𝟙 T) = d)
    let i := (colourPullback d).mapIso j ≪≫ eqToIso (Functor.congr_obj
      (colourPullback_comp (rfl : d ≫ σ = _)) ((halfTwistedProdSheaf L _).obj N)).symm
    obtain ⟨T', hT', ⟨q⟩⟩ := exists_iso_of_isDirectImage hU hN hc.isPerfectArtinStack (c := c ≫ f)
      (d := d ≫ σ) (by rw [Category.assoc, hσ, hd])
      (by rw [Category.assoc, hσ', ← Category.assoc, hd', Category.assoc]) V
      (ha.comp_iso (whiskerRightIso (eqToIso (Functor.congr_obj e M) ≪≫ i) _))
    have : (toSheafColours (squareRootGerbe L).deRham).IsEquivalence :=
      InfinityCat.Operators.isEquivalence_underlyingToColours (sheafTensor _)
    have hf : Bijective ((halfTwistedSheaf L).map : (S ⟶ T') → _) :=
      ((Functor.FullyFaithful.ofFullyFaithful (ofHalfTwisted L)).comp
        (.ofFullyFaithful (toSheafColours (squareRootGerbe L).deRham))).map_bijective S T'
    refine (Bijective.of_comp_iff _ (q.homToEquiv.bijective.comp hf)).1 ?_
    refine (congrArg Bijective (funext fun φ => ?_)).mp
      (((colourPullback z).mapIso q).homToEquiv.bijective.comp (hw T' hT'))
    exact (Category.assoc _ _ _).trans (congrArg (w ≫ ·) ((colourPullback z).map_comp _ _).symm)

/-- Reflections to the vanishing crystals see them. -/
theorem exists_seesVanishing {F S : HoHalfTwisted L} (r : F ⟶ S)
    (hr : ∀ T, vanishingHalfTwisted L U T → Bijective fun φ : S ⟶ T => r ≫ φ) :
    ∃ w : (halfTwistedSheaf L).obj F ⟶ (colourPullback (𝟙 _)).obj ((halfTwistedSheaf L).obj S),
      SeesVanishing U (𝟙 _) w := by
  obtain ⟨e, -, -⟩ := exists_colourPullback_id (Category.comp_id (𝟙 (squareRootGerbe L).deRham))
  let e := eqToIso (colourPullback_of_comp
    (Category.comp_id (𝟙 (squareRootGerbe L).deRham))).symm ≪≫ e
  have : (toSheafColours (squareRootGerbe L).deRham).IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours (sheafTensor _)
  refine ⟨(halfTwistedSheaf L).map r ≫ e.inv.app _, fun T hT => ?_⟩
  have hf : Bijective ((halfTwistedSheaf L).map : (F ⟶ T) → _) :=
    ((Functor.FullyFaithful.ofFullyFaithful (ofHalfTwisted L)).comp
      (.ofFullyFaithful (toSheafColours (squareRootGerbe L).deRham))).map_bijective F T
  refine (congrArg Bijective (funext fun φ => ?_)).mp
    ((e.symm.app ((halfTwistedSheaf L).obj T)).homToEquiv.bijective.comp (hf.comp (hr T hT)))
  have h := e.inv.naturality ((halfTwistedSheaf L).map φ)
  refine (congrArg (· ≫ _) ((halfTwistedSheaf L).map_comp r φ)).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg _ h).trans (Category.assoc _ _ _).symm)

/-- Restrictions of arrows that see the vanishing crystals, if the maps to inverse images of these
are those of the restrictions. -/
theorem SeesVanishing.restrict {Y Y' : Prestack k} {z : Y ⟶ (squareRootGerbe L).deRham}
    {S : HoHalfTwisted L} {M : sheafColours Y}
    {w : M ⟶ (colourPullback z).obj ((halfTwistedSheaf L).obj S)} (hw : SeesVanishing U z w)
    {j : Y' ⟶ Y} {z' : Y' ⟶ (squareRootGerbe L).deRham} (hz : j ≫ z = z')
    (hj : ∀ T, vanishingHalfTwisted L U T → Bijective ((colourPullback j).map :
      (M ⟶ (colourPullback z).obj ((halfTwistedSheaf L).obj T)) → _)) :
    SeesVanishing U z' (restrictArrow (colourPullback j) (colourPullback_of_comp hz) w) := by
  intro T hT
  refine (congrArg Bijective (funext fun φ => ?_)).mp ((eqToIso (colourPullback_obj_of_comp hz
    ((halfTwistedSheaf L).obj T)).symm).homToEquiv.bijective.comp ((hj T hT).comp (hw T hT)))
  exact restrictArrow_comp _ (colourPullback_of_comp hz) w _

/-- **Dual pairs** give arrows that see the vanishing crystals. -/
theorem exists_seesVanishing_of_isDualPair {B' : ClassicalPrestack k} {L' : StackLine B'}
    {P : HoHalfTwisted L ⥤ HoHalfTwisted L'}
    {z : (squareRootGerbe L').deRham ⟶ (squareRootGerbe L).deRham}
    (q : P ⋙ halfTwistedSheaf L' ≅ halfTwistedSheaf L ⋙ colourPullback z) {m : ℤ}
    {F S : HoHalfTwisted L} {Y : HoHalfTwisted L'}
    {c : ∀ {T}, (F ⟶ T) → (Y ⟶ (P ⋙ shiftFunctor _ m).obj T)}
    (hc : IsDualPair (vanishingHalfTwisted L U) (P ⋙ shiftFunctor _ m) c)
    (hS : vanishingHalfTwisted L U S) (r : F ⟶ S)
    (hr : ∀ T, vanishingHalfTwisted L U T → Bijective fun φ : S ⟶ T => r ≫ φ) :
    ∃ w : (halfTwistedSheaf L').obj (Y⟦-m⟧) ⟶ (colourPullback z).obj ((halfTwistedSheaf L).obj S),
      SeesVanishing U z w := by
  let e (T) : (shiftFunctor (HoHalfTwisted L') (-m)).obj ((P ⋙ shiftFunctor _ m).obj T) ≅ P.obj T :=
    (shiftEquiv (HoHalfTwisted L') m).unitIso.symm.app (P.obj T)
  have : (toSheafColours (squareRootGerbe L').deRham).IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours (sheafTensor _)
  have hf {A A' : HoHalfTwisted L'} : Bijective ((halfTwistedSheaf L').map : (A ⟶ A') → _) :=
    ((Functor.FullyFaithful.ofFullyFaithful (ofHalfTwisted L')).comp
      (.ofFullyFaithful (toSheafColours (squareRootGerbe L').deRham))).map_bijective A A'
  refine ⟨(halfTwistedSheaf L').map ((c r)⟦-m⟧' ≫ (e S).hom) ≫ q.hom.app S, fun T hT => ?_⟩
  have h₁ : Bijective ((shiftFunctor (HoHalfTwisted L') (-m)).map :
      (Y ⟶ (P ⋙ shiftFunctor _ m).obj T) → _) :=
    (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor (HoHalfTwisted L') (-m))).map_bijective _ _
  refine (congrArg Bijective (funext fun φ => ?_)).mp ((q.app T).homToEquiv.bijective.comp
    (hf.comp ((e T).homToEquiv.bijective.comp (h₁.comp ((hc.bijective hT).comp (hr T hT))))))
  have h₂ : (c (r ≫ φ))⟦-m⟧' ≫ (e T).hom = ((c r)⟦-m⟧' ≫ (e S).hom) ≫ P.map φ := by
    rw [hc.map_comp hS hT, Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg _ ((shiftEquiv (HoHalfTwisted L') m).unitIso.inv.naturality (P.map φ))
  exact (congrArg (fun t => (halfTwistedSheaf L').map t ≫ q.hom.app T) h₂).trans
    ((congrArg (· ≫ _) ((halfTwistedSheaf L').map_comp _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg _ (q.hom.naturality φ)).trans (Category.assoc _ _ _).symm)))

variable {𝔚 : Type*} [Quiver 𝔚] {v : 𝔚 → 𝔚} {W' : HoHalfTwisted L ⥤ HoHalfTwisted L}

include hU in
/-- **Maps from words to vanishing values** are the same for all arrows that see the vanishing
crystals. -/
theorem WordValues.nonempty_iso (D : WordValues 𝔚 v W' (squareRootGerbe L).deRham)
    (hD : ∀ a, ∃ (Y : Prestack k) (c : Y ⟶ D.tuples a), IsPerfectCover c)
    {𝒪 : ℕ → ObjectProperty (HoHalfTwisted L)} {E : ℕ → 𝔚 → Prop}
    (h : ∀ {d a}, E d a → ∀ {T}, 𝒪 d T → vanishingValues X L U _ ((D.value a).obj T))
    {S : HoHalfTwisted L} {Y Y' : Prestack k} {z : Y ⟶ (squareRootGerbe L).deRham}
    {z' : Y' ⟶ (squareRootGerbe L).deRham} {M : sheafColours Y} {M' : sheafColours Y'}
    {w : M ⟶ (colourPullback z).obj ((halfTwistedSheaf L).obj S)} (hw : SeesVanishing U z w)
    {w' : M' ⟶ (colourPullback z').obj ((halfTwistedSheaf L).obj S)}
    (hw' : SeesVanishing U z' w') : Nonempty ((D.maps z M).Iso (D.maps z' M') 𝒪 E) := by
  choose Y₀ c hc using hD
  have key {Y : Prestack k} {z : Y ⟶ (squareRootGerbe L).deRham} {M : sheafColours Y}
      {w : M ⟶ (colourPullback z).obj ((halfTwistedSheaf L).obj S)} (hw : SeesVanishing U z w) :
      Nonempty ((D.maps (𝟙 _) ((halfTwistedSheaf L).obj S)).Iso (D.maps z M) 𝒪 E) :=
    ⟨(D.pull (Category.comp_id _) w).toIso fun {_ a} ha {_} hT =>
      hw.bijective_pull hU (hc a) (h ha hT) _⟩
  obtain ⟨φ⟩ := key hw
  obtain ⟨ψ⟩ := key hw'
  exact ⟨φ.symm.trans ψ⟩

end SatakeTheory.MainEquivalence
