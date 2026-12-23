import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.FamilyValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.FusedDiagonals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.SheafPullback
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.SheafColours

/-!
# Sheaves as colours

Let objects over colours with labels be read as tuples of sheaves.  Then the sheaves over tuples of
points are colours, with restriction to diagonals and exterior products.  A family of colours whose
readings are the restrictions of sheaves over the Ran space consists of the colours of these
restrictions.

See more: Beilinson–Drinfeld, *Chiral algebras*, Section 3.4.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.SheafReading.sheafColours`: sheaves as colours.
* `SatakeTheory.CoarseFunctor.SheafReading.exists_ranValues`: the values of sheaves on the Ran space.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement InfinityCat InfinityCat.Operators LanglandsSpectral LanglandsSpectral.RankOne
open CategoryTheory.Functor (BaseChange)
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.HeckeActionOperad (leftLabel rightLabel)

noncomputable section

namespace SatakeTheory.CoarseFunctor.SheafReading

open NewLabels

/-- For strict pullbacks the arrow along a square is an identification. -/
private theorem exists_squareArrow {S : Type*} [Category* S] {𝒜 : S → Type*} [∀ A, Category* (𝒜 A)]
    [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
    (hF : F.IsStrict) {B B' E E₁ : S} {p : B ⟶ E} {q : B ⟶ B'} {p' : B' ⟶ E₁} {r : E ⟶ E₁}
    (w : q ≫ p' = p ≫ r) (c : 𝒜 E₁) :
    ∃ e, TensorPullback.squareArrow w (𝟙 ((F.map r).obj c)) = eqToHom e := by
  obtain ⟨e, he⟩ := hF.exists_square w c
  exact ⟨e, (congrArg (· ≫ _) ((F.map p).map_id _)).trans ((Category.id_comp _).trans he)⟩

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} (R : SheafReading hm X W P O)
  {F : TensorPullback (ColoursQCoh hm)} (hF : F = colourPullbacks hm)

section Restriction

variable {Q Q' Q'' : NewLabels.{u + 1} 0} (s : Q ⟶ Q') (s' : Q' ⟶ Q'')
  {d : spreadPrestack X W (Labels.{u} Q'.card) ⟶ spreadPrestack X W (Labels.{u} Q.card)}
  {d' : spreadPrestack X W (Labels.{u} Q''.card) ⟶ spreadPrestack X W (Labels.{u} Q'.card)}
  {d'' : spreadPrestack X W (Labels.{u} Q''.card) ⟶ spreadPrestack X W (Labels.{u} Q.card)}
  (hd : d = spreadDiagonal X W fun i => ⟨Hom.label s i.down⟩)
  (hd' : d' = spreadDiagonal X W fun i => ⟨Hom.label s' i.down⟩)
  (hd'' : d'' = spreadDiagonal X W fun i => ⟨Hom.label (s ≫ s') i.down⟩)

/-- The arrows to the pullbacks along a map of the labels. -/
def restrictAlong : R.colour Q.card ⟶ F.map d ⋙ R.colour Q'.card := by
  subst hF hd
  exact
    { app A := (R.restrictHom s A).total
      naturality _ _ f := R.restrictHom_naturality s f }

private theorem isStronglyCocartesian_restrictAlong
    (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Q.card))) :
    P.IsStronglyCocartesian (NewLabels.colour.map s) ((R.restrictAlong hF s hd).app A) := by
  subst hF hd
  exact R.isStronglyCocartesian_restrictHom s A

private theorem restrictAlong_comp (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Q.card)))
    (e : (F.map d').obj ((F.map d).obj A) = (F.map d'').obj A) :
    (R.restrictAlong hF s hd).app A ≫ (R.restrictAlong hF s' hd').app _ ≫
      (R.colour Q''.card).map (eqToHom e) = (R.restrictAlong hF (s ≫ s') hd'').app A := by
  subst hF hd hd' hd''
  exact R.restrictHom_comp s s' A

end Restriction

section Convolution

variable {Z Z' : NewLabels.{u + 1} 0 × NewLabels.{u + 1} 0} {T T' : 𝒳}
  {A A' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Z.1.card))}
  {B B' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Z.2.card))}
  {a : T ⟶ (R.colour Z.1.card).obj A} {b : T ⟶ (R.colour Z.2.card).obj B}
  (ha : P.IsHomLift (keepLabels.app Z) a) (hb : P.IsHomLift (keepFurther.app Z) b)
  {l : spreadPrestack X W (Labels.{u} (union.obj Z).card) ⟶
    spreadPrestack X W (Labels.{u} Z.1.card)}
  {r : spreadPrestack X W (Labels.{u} (union.obj Z).card) ⟶
    spreadPrestack X W (Labels.{u} Z.2.card)}
  (hl : l = spreadDiagonal X W fun i => ⟨leftLabel Z.1.card Z.2.card i.down⟩)
  (hr : r = spreadDiagonal X W fun i => ⟨rightLabel Z.1.card Z.2.card i.down⟩)

/-- The convolution of two colours. -/
def fuseAlong : T ⟶ (R.colour (union.obj Z).card).obj ((F.map r).obj B ⊗ (F.map l).obj A) := by
  subst hF hl hr
  exact (R.fuseHom (IsHomLift.domain_eq P (keepLabels.app Z) a) ha hb).total

private theorem isStronglyCocartesian_fuseAlong (ha : P.IsStronglyCocartesian (keepLabels.app Z) a)
    (hb : P.IsStronglyCocartesian (keepFurther.app Z) b) :
    P.IsStronglyCocartesian (convolve.app Z)
      (R.fuseAlong hF ha.toIsHomLift hb.toIsHomLift hl hr) := by
  subst hF hl hr
  exact R.isStronglyCocartesian_fuseHom _ ha hb

private theorem fuseAlong_naturality {a' : T' ⟶ (R.colour Z.1.card).obj A'}
    {b' : T' ⟶ (R.colour Z.2.card).obj B'} (ha' : P.IsHomLift (keepLabels.app Z) a')
    (hb' : P.IsHomLift (keepFurther.app Z) b') {k : T ⟶ T'} {f : A ⟶ A'} {g : B ⟶ B'}
    (hf : a ≫ (R.colour _).map f = k ≫ a') (hg : b ≫ (R.colour _).map g = k ≫ b') :
    R.fuseAlong hF ha hb hl hr ≫ (R.colour _).map ((F.map r).map g ⊗ₘ (F.map l).map f) =
      k ≫ R.fuseAlong hF ha' hb' hl hr := by
  subst hF hl hr
  exact R.fuseHom_naturality _ ha hb _ ha' hb' hf hg

private theorem fuseAlong_restrictAlong (t : Z ⟶ Z')
    {dA : spreadPrestack X W (Labels.{u} Z'.1.card) ⟶ spreadPrestack X W (Labels.{u} Z.1.card)}
    {dB : spreadPrestack X W (Labels.{u} Z'.2.card) ⟶ spreadPrestack X W (Labels.{u} Z.2.card)}
    {d : spreadPrestack X W (Labels.{u} (union.obj Z').card) ⟶
      spreadPrestack X W (Labels.{u} (union.obj Z).card)}
    {l' : spreadPrestack X W (Labels.{u} (union.obj Z').card) ⟶
      spreadPrestack X W (Labels.{u} Z'.1.card)}
    {r' : spreadPrestack X W (Labels.{u} (union.obj Z').card) ⟶
      spreadPrestack X W (Labels.{u} Z'.2.card)}
    (hA : dA = spreadDiagonal X W fun i => ⟨Hom.label t.1 i.down⟩)
    (hB : dB = spreadDiagonal X W fun i => ⟨Hom.label t.2 i.down⟩)
    (hd : d = spreadDiagonal X W fun i => ⟨Hom.label (union.map t) i.down⟩)
    (hl' : l' = spreadDiagonal X W fun i => ⟨leftLabel Z'.1.card Z'.2.card i.down⟩)
    (hr' : r' = spreadDiagonal X W fun i => ⟨rightLabel Z'.1.card Z'.2.card i.down⟩)
    (e : (F.map l').obj ((F.map dA).obj A) = (F.map d).obj ((F.map l).obj A))
    (e' : (F.map r').obj ((F.map dB).obj B) = (F.map d).obj ((F.map r).obj B))
    {a' : T' ⟶ (R.colour Z'.1.card).obj ((F.map dA).obj A)}
    {b' : T' ⟶ (R.colour Z'.2.card).obj ((F.map dB).obj B)}
    (ha' : P.IsHomLift (keepLabels.app Z') a') (hb' : P.IsHomLift (keepFurther.app Z') b')
    {k : T ⟶ T'} (h : a ≫ (R.restrictAlong hF t.1 hA).app A = k ≫ a')
    (h' : b ≫ (R.restrictAlong hF t.2 hB).app B = k ≫ b') :
    R.fuseAlong hF ha hb hl hr ≫ (R.restrictAlong hF (union.map t) hd).app _ =
      k ≫ R.fuseAlong hF ha' hb' hl' hr' ≫ (R.colour _).map
        ((eqToHom e' ⊗ₘ eqToHom e) ≫ Functor.LaxMonoidal.μ (F.map d) _ _) := by
  subst hF hl hr hA hB hd hl' hr'
  exact R.fuseHom_restrictHom _ t ha hb _ ha' hb' h h'

end Convolution

/-- **Sheaves over tuples of points as colours.** -/
def sheafColours : SheafColours P F (labelledSpreads X W) (firstLabels X W) (secondLabels X W) where
  colour Q := R.colour Q.card
  isHomLift_map f := R.isHomLift_colour f
  existsUnique h := R.existsUnique h
  restrict s := R.restrictAlong hF s rfl
  isStronglyCocartesian_restrict s A := R.isStronglyCocartesian_restrictAlong hF s rfl A
  restrict_comp s s' A := by
    obtain ⟨e, he⟩ := (hF ▸ isStrict_colourPullbacks hm : F.IsStrict)
      ((labelledSpreads X W).map_comp s'.op s.op).symm A
    rw [he]
    exact R.restrictAlong_comp hF s s' rfl rfl rfl A e
  fuse {J Q _ _ _ _ _} ha hb :=
    R.fuseAlong (Z := (J, Q)) hF ha.toIsHomLift hb.toIsHomLift rfl rfl
  isStronglyCocartesian_fuse ha hb := R.isStronglyCocartesian_fuseAlong hF rfl rfl ha hb
  fuse_naturality ha hb _ _ ha' hb' _ _ _ hf hg :=
    R.fuseAlong_naturality hF ha.toIsHomLift hb.toIsHomLift rfl rfl ha'.toIsHomLift
      hb'.toIsHomLift hf hg
  fuse_restrict {J J' Q Q'} t s {_ _ A B _ _} ha hb _ _ ha' hb' _ h h' := by
    have hs : F.IsStrict := hF ▸ isStrict_colourPullbacks hm
    obtain ⟨e, he⟩ := exists_squareArrow hs
      ((firstLabels X W).naturality (Quiver.Hom.op ((t, s) : (J, Q) ⟶ (J', Q')))) A
    obtain ⟨e', he'⟩ := exists_squareArrow hs
      ((secondLabels X W).naturality (Quiver.Hom.op ((t, s) : (J, Q) ⟶ (J', Q')))) B
    exact (R.fuseAlong_restrictAlong (Z := (J, Q)) (Z' := (J', Q')) hF ha.toIsHomLift
      hb.toIsHomLift rfl rfl (t, s) rfl rfl rfl rfl rfl e e' ha'.toIsHomLift hb'.toIsHomLift
        h h').trans (congrArg (fun f => _ ≫ _ ≫ (R.colour _).map (f ≫ _))
          (congrArg₂ (· ⊗ₘ ·) he'.symm he.symm))

/-- **The values of sheaves over the Ran space.**  Families of colours whose readings are the
restrictions of sheaves to tuples consist of the colours of these restrictions. -/
theorem exists_ranValues {ℱ : Type*} [Category* ℱ] (V : ℱ × NewLabels.{u + 1} 0 ⥤ 𝒳)
    (hV : ∀ {Z Z' : ℱ × NewLabels.{u + 1} 0} (f : Z ⟶ Z'),
      P.IsHomLift (NewLabels.colour.map f.2) (V.map f))
    (N : ℱ ⥤ ColoursQCoh hm (ranSpread X W))
    (hread : ∀ Q, BaseChange.lift _ P (CategoryTheory.Prod.snd ℱ (Over Q) ⋙ CommonLabels.over Q)
      ((𝟭 ℱ).prod (Over.forget Q) ⋙ V) (fun f => hV (((𝟭 ℱ).prod (Over.forget Q)).map f)) ⋙
        R.read Q.card = CategoryTheory.Prod.fst _ _ ⋙
          (N ⋙ pullbackColourMap hm (spreadRange X W (Labels.{u} Q.card))) ⋙
            Functor.Fiber.fiberInclusion ⋙ (R.sheaf Q.card).functor) :
    ∃ ν : ∀ (G : ℱ) (J : NewLabels.{u + 1} 0), V.obj (G, J) ≅ ((R.sheafColours hF).colour J).obj
        ((F.map (spreadRange X W (Labels.{u} J.card))).obj (N.obj G)),
      (∀ G J, P.IsHomLift (𝟙 (NewLabels.colour.obj J)) (ν G J).hom) ∧
      ∀ {G G' : ℱ} {J J' : NewLabels.{u + 1} 0} (g : G ⟶ G') (t : J ⟶ J'),
        V.map ((g, t) : (G, J) ⟶ (G', J')) ≫ (ν G' J').hom = (ν G J).hom ≫
          ((R.sheafColours hF).restrict t).app _ ≫ ((R.sheafColours hF).colour J').map
            ((F.comp (labelledSpreads_map_comp_spreadRange X W t)).hom.app _ ≫
              (F.map _).map (N.map g)) := by
  have key : ∃ ν : ∀ (G : ℱ) (J : NewLabels.{u + 1} 0), V.obj (G, J) ≅ (R.colour J.card).obj
        ((F.map (spreadRange X W (Labels.{u} J.card))).obj (N.obj G)),
      (∀ G J, P.IsHomLift (𝟙 (NewLabels.colour.obj J)) (ν G J).hom) ∧
      ∀ {G G' : ℱ} {J J' : NewLabels.{u + 1} 0} (g : G ⟶ G') (t : J ⟶ J')
        {d : spreadPrestack X W (Labels.{u} J'.card) ⟶ spreadPrestack X W (Labels.{u} J.card)}
        (hd : d = spreadDiagonal X W fun i => ⟨Hom.label t i.down⟩)
        (e : (F.map d).obj ((F.map (spreadRange X W (Labels.{u} J.card))).obj (N.obj G)) =
          (F.map (spreadRange X W (Labels.{u} J'.card))).obj (N.obj G)),
        V.map ((g, t) : (G, J) ⟶ (G', J')) ≫ (ν G' J').hom = (ν G J).hom ≫
          (R.restrictAlong hF t hd).app _ ≫ (R.colour J'.card).map
            (eqToHom e ≫ (F.map _).map (N.map g)) := by
    subst hF
    obtain ⟨ν, hν, h⟩ := R.exists_values V hV
      (fun Q => N ⋙ pullbackColourMap hm (spreadRange X W (Labels.{u} Q.card))) (fun s G =>
        Functor.congr_obj (pullbackColourMap_comp hm (labelledSpreads_map_comp_spreadRange X W s))
          (N.obj G)) hread
    refine ⟨ν, hν, fun g t d hd e => ?_⟩
    subst hd
    exact h g t
  obtain ⟨ν, hν, h⟩ := key
  refine ⟨ν, hν, fun {G G' J J'} g t => ?_⟩
  obtain ⟨e, he⟩ := (hF ▸ isStrict_colourPullbacks hm : F.IsStrict)
    (labelledSpreads_map_comp_spreadRange X W t) (N.obj G)
  rw [he]
  exact h g t rfl e

end SatakeTheory.CoarseFunctor.SheafReading

end
