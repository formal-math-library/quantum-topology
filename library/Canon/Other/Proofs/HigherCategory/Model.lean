import Canon.Other.Proofs.HigherCategory.PresentableQuasicategory
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.HomotopyPullback
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.RestrictedNerve
import Canon.Other.Proofs.HigherCategory.StrictNCategory.CellEquation
import Canon.Other.Proofs.HigherCategory.StrictNCategory.Cellular
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Basic

/-!
# Axiomatic models of `(∞, n)`-category theory

An axiomatic model is a presentable quasicategory with a fully faithful functor from `Υₙ` which
satisfies the four axioms of Barwick and Schommer-Pries: strong generation, internal homs over
cells, the colimit equations, and universality among theories with the first three properties.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

namespace Canon

namespace PresentableQuasicategory

variable (Q : PresentableQuasicategory) {K : Type} [SmallCategory K]
  (f : K ⥤ Q.Index ⥤ SSet.{0})

/-- The map from a discrete space of morphisms to the mapping space of their images. -/
def homToMapSpace (a b : K) :
    (Functor.const SimplexCategoryᵒᵖ).obj (a ⟶ b) ⟶ mapSpace (f.obj a) (f.obj b) where
  app l := ↾fun g ↦ mapSpace.proj (f.obj a) _ ≫ f.map g
  naturality l l' u := by
    refine ConcreteCategory.hom_ext _ _ fun g ↦ ?_
    show mapSpace.proj (f.obj a) _ ≫ f.map g =
      Functor.whiskerLeft (f.obj a) ((tensoringRight SSet.{0}).map (SSet.stdSimplex.map u.unop)) ≫
        mapSpace.proj (f.obj a) _ ≫ f.map g
    rw [← Category.assoc]
    exact congrArg (· ≫ f.map g) (NatTrans.ext (funext fun _ ↦ rfl))

/-- A fully faithful functor from a small category: its values are objects, and on morphisms it
is a weak equivalence from the discrete set to the mapping space.


-/
structure IsFullyFaithful : Prop where
  /-- The values are objects. -/
  isObject : ∀ a, Q.IsObject (f.obj a)
  /-- Morphisms correspond to the points of the mapping spaces, which are homotopy discrete. -/
  map : ∀ a b, IsWeakEquivalence (homToMapSpace Q f a b)

/-- The functor strongly generates: the restricted nerve `X ↦ Map(f -, X)` into presheaves of
spaces is fully faithful, which says that each object is the canonical colimit of the `f r` over
maps `f r ⟶ X`.


-/
def IsStronglyGenerated : Prop :=
  ∀ X Y, Q.IsObject X → Q.IsObject Y → ∃ (W : Kᵒᵖ ⥤ SSet.{0}) (j : restrictedNerve f Y ⟶ W),
    IsLevelwiseWeakEquivalence j ∧ IsInjectivelyFibrant W ∧
      IsWeakEquivalence (restrictedNerveMap f X Y ≫ mapSpace.postcomp _ j)

end PresentableQuasicategory

section Axioms

variable {n : ℕ} (Q : PresentableQuasicategory) (f : Upsilon n ⥤ Q.Index ⥤ SSet.{0})

lemma precomp_comm {J : Type} [SmallCategory J] {B L R T : J ⥤ SSet.{0}} {b : B ⟶ L} {c : B ⟶ R}
    {p : L ⟶ T} {q : R ⟶ T} (w : b ≫ p = c ≫ q) (X : J ⥤ SSet.{0}) :
    mapSpace.precomp p X ≫ mapSpace.precomp b X = mapSpace.precomp q X ≫ mapSpace.precomp c X := by
  rw [← mapSpace.precomp_comp, ← mapSpace.precomp_comp, w]

lemma precomp_comm_pair {J : Type} [SmallCategory J] {L T : J ⥤ SSet.{0}}
    {B R : Fin 2 → J ⥤ SSet.{0}} {b : ∀ i, B i ⟶ L} {c : ∀ i, B i ⟶ R i} {p : L ⟶ T}
    {q : ∀ i, R i ⟶ T} (w : ∀ i, b i ≫ p = c i ≫ q i) (X : J ⥤ SSet.{0}) :
    mapSpace.precomp p X ≫
        CartesianMonoidalCategory.lift (mapSpace.precomp (b 0) X) (mapSpace.precomp (b 1) X) =
      CartesianMonoidalCategory.lift (mapSpace.precomp (q 0) X) (mapSpace.precomp (q 1) X) ≫
        (mapSpace.precomp (c 0) X ⊗ₘ mapSpace.precomp (c 1) X) := by
  rw [CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.lift_map,
    precomp_comm (w 0) X, precomp_comm (w 1) X]

/-- The colimit equations hold: the empty category goes to an initial object; each square of `Υₙ`
isomorphic to a cell equation goes to a pushout; and each pair of spans isomorphic to a completeness
equation goes to a colimit, that is `f T` is the pushout of `f L` and `f R₀ ⊔ f R₁` along
`f B₀ ⊔ f B₁`.


-/
def SatisfiesColimitEquations : Prop :=
  (∀ E : Upsilon n, IsEmpty (Fin E.card) → ∀ X, Q.IsObject X →
    IsWeakEquivalence (toUnit (mapSpace (f.obj E) X))) ∧
  (∀ (B L R T : Upsilon n) (b : B ⟶ L) (c : B ⟶ R) (p : L ⟶ T) (q : R ⟶ T)
    (w : b ≫ p = c ≫ q) (B' L' R' T' : StrictNCat n) (b' : B' ⟶ L') (c' : B' ⟶ R')
    (p' : L' ⟶ T') (q' : R' ⟶ T') (eB : Upsilon.inclusion.obj B ≅ B')
    (eL : Upsilon.inclusion.obj L ≅ L') (eR : Upsilon.inclusion.obj R ≅ R')
    (eT : Upsilon.inclusion.obj T ≅ T'),
    StrictNCat.IsCellEquation b' c' p' q' → Upsilon.inclusion.map b ≫ eL.hom = eB.hom ≫ b' →
    Upsilon.inclusion.map c ≫ eR.hom = eB.hom ≫ c' →
    Upsilon.inclusion.map p ≫ eT.hom = eL.hom ≫ p' →
    Upsilon.inclusion.map q ≫ eT.hom = eR.hom ≫ q' →
    ∀ (X : Q.Index ⥤ SSet.{0}) (hX : Q.IsObject X),
      haveI : SSet.KanComplex (mapSpace (f.obj B) X) := mapSpace.kanComplex hX.fibrant
      IsHomotopyPullback (f := mapSpace.precomp (f.map b) X) (g := mapSpace.precomp (f.map c) X)
        (mapSpace.precomp (f.map p) X) (mapSpace.precomp (f.map q) X)
        (precomp_comm (by rw [← f.map_comp, ← f.map_comp, w]) X)) ∧
  ∀ (L T : Upsilon n) (B R : Fin 2 → Upsilon n) (b : ∀ i, B i ⟶ L) (c : ∀ i, B i ⟶ R i)
    (p : L ⟶ T) (q : ∀ i, R i ⟶ T) (w : ∀ i, b i ≫ p = c i ≫ q i) (L' T' : StrictNCat n)
    (B' R' : Fin 2 → StrictNCat n) (b' : ∀ i, B' i ⟶ L') (c' : ∀ i, B' i ⟶ R' i) (p' : L' ⟶ T')
    (q' : ∀ i, R' i ⟶ T') (eL : Upsilon.inclusion.obj L ≅ L')
    (eT : Upsilon.inclusion.obj T ≅ T') (eB : ∀ i, Upsilon.inclusion.obj (B i) ≅ B' i)
    (eR : ∀ i, Upsilon.inclusion.obj (R i) ≅ R' i),
    StrictNCat.IsColimitEquation T' (.spans b' c' p' q') →
    (∀ i, Upsilon.inclusion.map (b i) ≫ eL.hom = (eB i).hom ≫ b' i) →
    (∀ i, Upsilon.inclusion.map (c i) ≫ (eR i).hom = (eB i).hom ≫ c' i) →
    Upsilon.inclusion.map p ≫ eT.hom = eL.hom ≫ p' →
    (∀ i, Upsilon.inclusion.map (q i) ≫ eT.hom = (eR i).hom ≫ q' i) →
    ∀ (X : Q.Index ⥤ SSet.{0}) (hX : Q.IsObject X),
      haveI : SSet.KanComplex (mapSpace (f.obj (B 0)) X ⊗ mapSpace (f.obj (B 1)) X) :=
        haveI := mapSpace.kanComplex (X := f.obj (B 0)) hX.fibrant
        haveI := mapSpace.kanComplex (X := f.obj (B 1)) hX.fibrant
        kanComplex_tensor
      IsHomotopyPullback
        (f := CartesianMonoidalCategory.lift (mapSpace.precomp (f.map (b 0)) X)
          (mapSpace.precomp (f.map (b 1)) X))
        (g := mapSpace.precomp (f.map (c 0)) X ⊗ₘ mapSpace.precomp (f.map (c 1)) X)
        (mapSpace.precomp (f.map p) X)
        (CartesianMonoidalCategory.lift (mapSpace.precomp (f.map (q 0)) X)
          (mapSpace.precomp (f.map (q 1)) X))
        (precomp_comm_pair (b := fun i ↦ f.map (b i)) (c := fun i ↦ f.map (c i))
          (q := fun i ↦ f.map (q i)) (fun i ↦ by rw [← f.map_comp, ← f.map_comp, w i]) X)

/-- The first three axioms for a functor from `Υₙ` to a presentable quasicategory: it is fully
faithful and strongly generates, the objects over each cell have internal homs, and the colimit
equations hold.

-/
structure IsPreModel : Prop where
  /-- The functor from `Υₙ` is fully faithful. -/
  fullyFaithful : Q.IsFullyFaithful f
  /-- (A1) Strong generation. -/
  generates : Q.IsStronglyGenerated f
  /-- (A2) Internal homs over cells. -/
  internalHoms : ∀ k : Fin (n + 1), Q.HasInternalHomsOver (f.obj (Upsilon.cell k))
  /-- (A3) The colimit equations. -/
  colimitEquations : SatisfiesColimitEquations Q f

/-- The axioms (A1)–(A4): the first three hold and the theory is universal with them, in that
every other such theory is a reflective localisation of it compatibly with the functors from
`Υₙ`, or what is the same, each restricted nerve of an object of the other is the restricted
nerve of one of its own.


-/
structure IsAxiomaticModel : Prop extends IsPreModel Q f where
  /-- (A4) Universality. -/
  universal : ∀ (Q' : PresentableQuasicategory) (g : Upsilon n ⥤ Q'.Index ⥤ SSet.{0}),
    IsPreModel Q' g → ∀ Y, Q'.IsObject Y →
      ∃ (X : Q.Index ⥤ SSet.{0}) (W : (Upsilon n)ᵒᵖ ⥤ SSet.{0})
        (u : restrictedNerve f X ⟶ W) (v : restrictedNerve g Y ⟶ W),
        Q.IsObject X ∧ IsLevelwiseWeakEquivalence u ∧ IsLevelwiseWeakEquivalence v

end Axioms

end Canon
