/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.FamilyFibres
import Canon.Lemmas.InfinityCat.Limits.DiagramSwapNaturality
import Canon.Lemmas.Supplements.PresentableMorita.FibreChains
import Canon.Lemmas.Quasicategory.EvalAtRestriction
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SectionPairs

/-!
# Chains of diagrams as diagrams of chains

Chains of diagrams in the powers of `V` are diagrams in the powers of the chains in `V`.  For a map
`w` from `W` to `V` this gives a pullback square.  The chains whose members are diagrams of
`w`-coCartesian edges are the diagrams of chains with coCartesian members.

## Main definitions and results

* `Supplements.exchangeChains`: chains of diagrams as diagrams of chains.
* `Supplements.isPullback_exchangeChains`
* `Supplements.exists_comp_exchangeChains_iff`: the chains with coCartesian members.
* `Supplements.isPullback_of_exists_comp`: pullback squares of subobjects.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite InfinityCat
open InfinityFoundations (map_comp_evalAt)
open MonoidalClosed (curry uncurry pre)

noncomputable section

namespace Supplements

section Factor

variable {P X T Z V W K : SSet.{u}}

/-- A family of diagrams factors through a map of the target if its map of two variables does. -/
theorem exists_comp_ihom_map_iff (j : P ⟶ X) (f : Z ⟶ (ihom T).obj X) :
    (∃ g, g ≫ (ihom T).map j = f) ↔ ∃ g, g ≫ j = uncurry f := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨uncurry g, (MonoidalClosed.uncurry_natural_right _ _).symm⟩
  · rintro ⟨g, hg⟩
    exact ⟨curry g, by rw [← MonoidalClosed.curry_natural_right, hg, MonoidalClosed.curry_uncurry]⟩

/-- A map factors through a subcomplex if its image lies in it. -/
theorem exists_comp_ι_iff (S : X.Subcomplex) (f : Z ⟶ X) :
    (∃ g, g ≫ S.ι = f) ↔ SSet.Subcomplex.range f ≤ S := by
  constructor
  · rintro ⟨g, rfl⟩ d _ ⟨x, rfl⟩
    exact (g.app d x).2
  · exact fun h => ⟨SSet.Subcomplex.lift f h, rfl⟩

/-- A map factors through a monomorphism if its image lies in that of the monomorphism. -/
theorem exists_comp_iff (i : P ⟶ X) [Mono i] (f : Z ⟶ X) :
    (∃ g, g ≫ i = f) ↔ SSet.Subcomplex.range f ≤ SSet.Subcomplex.range i := by
  refine ⟨?_, FieldTheoryResults.DefectTriple.exists_fac_mono i f⟩
  rintro ⟨g, rfl⟩ d _ ⟨x, rfl⟩
  exact ⟨g.app d x, rfl⟩

/-- The image of a composite. -/
theorem range_comp_le_iff (f : Z ⟶ X) (g : X ⟶ P) (S : P.Subcomplex) :
    SSet.Subcomplex.range (f ≫ g) ≤ S ↔ SSet.Subcomplex.range f ≤ S.preimage g := by
  rw [SSet.Subcomplex.range_comp, SSet.Subcomplex.image_le_iff]

/-- A family of diagrams has coCartesian members if each value lies in the left part. -/
theorem exists_comp_leftDiagrams_iff (w : W ⟶ V) (f : Z ⟶ (ihom K).obj W) :
    (∃ g, g ≫ (leftDiagrams w K).ι = f) ↔
      ∀ k, ∃ g, g ≫ (Straightening.leftPart w).ι = f ≫ SSet.evalAt W k := by
  rw [exists_comp_ι_iff, leftDiagrams, le_iInf_iff]
  exact forall_congr' fun k => (range_comp_le_iff _ _ _).symm.trans (exists_comp_ι_iff _ _).symm

/-- Restriction of the diagrams with coCartesian members. -/
def leftDiagrams.precomp (w : W ⟶ V) (s : T ⟶ K) :
    (leftDiagrams w K : SSet.{u}) ⟶ (leftDiagrams w T : SSet.{u}) :=
  SSet.Subcomplex.lift ((leftDiagrams w K).ι ≫ (pre s).app W) (by
    rintro n _ ⟨x, rfl⟩
    refine mem_leftDiagrams.2 fun k => ?_
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.pre_app_comp_evalAt s W k) n) x.1
    exact (congrArg (· ∈ (Straightening.leftPart w).obj n) h).mpr
      (mem_leftDiagrams.1 x.2 (s.app _ k)))

end Factor

section Exchange

variable (A T G N : SSet.{u}) {X Y : SSet.{u}}

/-- Chains of diagrams of objects of the powers, as diagrams of chains. -/
def exchangeChains (X : SSet.{u}) : (ihom A).obj ((ihom T).obj ((ihom G).obj X ⊗ N)) ⟶
    (ihom T).obj ((ihom G).obj ((ihom A).obj X)) :=
  (ihom A).map ((ihom T).map (fst _ _)) ≫ diagramSwap A T _ ≫ (ihom T).map (diagramSwap A G X)

/-- Chains of diagrams in `X` are those in `Y` with lifts of their diagrams of chains. -/
theorem isPullback_exchangeChains (w : X ⟶ Y) :
    IsPullback (exchangeChains A T G N X) ((ihom A).map ((ihom T).map ((ihom G).map w ▷ N)))
      ((ihom T).map ((ihom G).map ((ihom A).map w))) (exchangeChains A T G N Y) := by
  have h {A B : SSet.{u}} {X Y : SSet.{u}} (w : X ⟶ Y) : IsPullback (diagramSwap A B X)
      ((ihom A).map ((ihom B).map w)) ((ihom B).map ((ihom A).map w)) (diagramSwap A B Y) :=
    .of_horiz_isIso ⟨(map_map_comp_diagramSwap w).symm⟩
  exact (((isPullback_fst_whiskerRight ((ihom G).map w) N).map (ihom T)).map (ihom A)).paste_horiz
    ((h _).paste_horiz ((h w).map (ihom T)))

/-- The members of the diagrams of chains. -/
theorem exchangeChains_comp_evalAt (a : A _⦋0⦌) :
    exchangeChains A T G N X ≫ (ihom T).map ((ihom G).map (SSet.evalAt X a)) =
      SSet.evalAt _ a ≫ (ihom T).map (fst _ _) := by
  rw [exchangeChains, Category.assoc, Category.assoc, ← (ihom T).map_comp,
    diagramSwap_comp_map_evalAt, diagramSwap_comp_map_evalAt, map_comp_evalAt]

/-- The diagrams of chains at an object of the power. -/
theorem exchangeChains_comp_map_evalAt (g : G _⦋0⦌) :
    exchangeChains A T G N X ≫ (ihom T).map (SSet.evalAt _ g) =
      (ihom A).map ((ihom T).map (fst _ _ ≫ SSet.evalAt X g)) ≫ diagramSwap A T X := by
  rw [exchangeChains, Category.assoc, Category.assoc, ← (ihom T).map_comp, diagramSwap_comp_evalAt,
    ← map_map_comp_diagramSwap, ← Category.assoc, ← (ihom A).map_comp, ← (ihom T).map_comp]

/-- **Chains with coCartesian members** are diagrams of such chains. -/
theorem exists_comp_exchangeChains_iff {V W Z : SSet.{u}} (w : W ⟶ V)
    (f : Z ⟶ (ihom A).obj ((ihom T).obj ((ihom G).obj W ⊗ N))) :
    (∃ g, g ≫ (ihom T).map ((ihom G).map (leftDiagrams w A).ι) = f ≫ exchangeChains A T G N W) ↔
      ∀ a, SSet.Subcomplex.range f ≤ (SSet.Subcomplex.range ((ihom T).map
        ((ihom G).map (Straightening.leftPart w).ι ▷ N))).preimage (SSet.evalAt _ a) := by
  rw [exists_comp_ihom_map_iff, exists_comp_ihom_map_iff, exists_comp_leftDiagrams_iff]
  refine forall_congr' fun a => ?_
  let j := (ihom G).map (Straightening.leftPart w).ι
  have : Mono (j ▷ N) := ⟨fun a b h => CartesianMonoidalCategory.hom_ext _ _ ((cancel_mono j).1
    (by simpa using h =≫ fst _ _)) (by simpa using h =≫ snd _ _)⟩
  have sq := (isPullback_fst_whiskerRight j N).map (ihom T)
  rw [← range_comp_le_iff, ← exists_comp_iff, ← MonoidalClosed.uncurry_natural_right,
    ← MonoidalClosed.uncurry_natural_right, ← exists_comp_ihom_map_iff, ← exists_comp_ihom_map_iff,
    Category.assoc, exchangeChains_comp_evalAt]
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨l, -, hl⟩ := sq.exists_lift g (f ≫ SSet.evalAt _ a) (by rw [hg, Category.assoc])
    exact ⟨l, hl⟩
  · rintro ⟨g, hg⟩
    exact ⟨g ≫ (ihom T).map (fst _ _), by rw [Category.assoc, sq.w, reassoc_of% hg]⟩

end Exchange

/-- In a pullback square, a subobject of the upper left corner that is cut out by subobjects of its
neighbours is the pullback of these. -/
theorem isPullback_of_exists_comp {C : Type*} [Category* C] {E D L X X' Y Y' : C} {e : E ⟶ L}
    {p : E ⟶ D} {i : E ⟶ X} {j : D ⟶ X'} {k : L ⟶ Y} {f : X ⟶ X'} {g : X ⟶ Y} {f' : Y ⟶ Y'}
    {g' : X' ⟶ Y'} (_ : Mono i) (_ : Mono j) [Mono k] (sq : IsPullback g f f' g')
    (he : e ≫ k = i ≫ g) (hp : p ≫ j = i ≫ f) (h : ∀ {Z : C} (a : Z ⟶ X),
      (∃ b, b ≫ i = a) ↔ (∃ b, b ≫ j = a ≫ f) ∧ ∃ b, b ≫ k = a ≫ g) :
    IsPullback e p (k ≫ f') (j ≫ g') := by
  refine IsPullback.mk' ?_ (fun Z a b h₁ h₂ => ?_) fun Z a b hab => ?_
  · rw [reassoc_of% he, sq.w, reassoc_of% hp]
  · refine (cancel_mono i).1 (sq.hom_ext ?_ ?_)
    · rw [Category.assoc, ← he, reassoc_of% h₁, Category.assoc, he]
    · rw [Category.assoc, ← hp, reassoc_of% h₂, Category.assoc, hp]
  · obtain ⟨c, hc₁, hc₂⟩ := sq.exists_lift (a ≫ k) (b ≫ j) (by simpa using hab)
    obtain ⟨l, hl⟩ := (h c).2 ⟨⟨b, hc₂.symm⟩, ⟨a, hc₁.symm⟩⟩
    exact ⟨l, (cancel_mono k).1 (by rw [Category.assoc, he, reassoc_of% hl, hc₁]),
      (cancel_mono j).1 (by rw [Category.assoc, hp, reassoc_of% hl, hc₂])⟩

end Supplements

end
