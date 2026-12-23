/-
The coloured tangle of a framed link and the morphism that it represents, after §7.2 of
Lyubashenko's paper of 1995 on three-manifold invariants from quantum groups at roots of unity.
-/
import Canon.Lemmas.Tangle.Coloured.ValueRules
import Canon.Lemmas.Tangle.FramedExamples
import Canon.Tangle.FramedRibbon

/-!
# The coloured tangle of a framed link

A framed link of `ℝ³` with `m` components is cut open once on every component and the cuts are
led down to one line.  What remains is a framed tangle without closed components, all of whose
`2m` ends lie on the bottom line, the ends of every component next to each other: a morphism of
the category `TangleB.FT` of framed tangles from the word `↑↓↑↓⋯↑↓` to the empty word.  It is
recognised by the link: when the neighbouring ends are joined again by little arcs, the framed
link comes back.  Colouring the `i`-th pair of ends by `X i` and its dual makes it a coloured
tangle, which has a value in every ribbon category.

## Main definitions

* `Lyubashenko.IsCutTangle f L`: `f` is a tangle `T_L` of the framed link `L`, uncoloured.
* `Lyubashenko.cTangleMorphism`: the morphism `Φ(T_L; X₁, …, X_m)` from
  `X₁ ⊗ X₁∨ ⊗ ⋯ ⊗ X_m ⊗ X_m∨` to the unit object.
-/

universe v u

open CategoryTheory MonoidalCategory Autonomous

namespace Lyubashenko

/-- The bottom word of a tangle cut out of a link with `m` components: for each component an
upward end followed by a downward end. -/
def cutWord : ℕ → List Bool
  | 0 => []
  | m + 1 => false :: true :: cutWord m

/-- The number of the component at each of the `2m` ends: `0, 0, 1, 1, …, m - 1, m - 1`. -/
def endLabels (m : ℕ) : List (Fin m) :=
  (List.finRange m).flatMap fun i => [i, i]

/-- The little arcs under the cuts: `m` cups side by side, the `i`-th of which joins the two
neighbouring ends of the `i`-th component. -/
noncomputable def cutCups :
    (m : ℕ) → (TangleB.FT.of [] ⟶ TangleB.FT.of (cutWord m))
  | 0 => 𝟙 _
  | m + 1 => (λ_ (TangleB.FT.of [])).inv ≫
      ((TangleB.FramedHom.cup false : TangleB.FT.of [] ⟶ TangleB.FT.of [false, true]) ⊗ₘ
        cutCups m)

/-- The morphism `f` of the category of framed tangles, from the word of `m` pairs of ends
`↑↓` to the empty word, is a tangle `T_L` of the framed link `L` of `ℝ³` with `m` components,
before colours are put on it:

* it has no closed component, and each of its strings joins the two ends of one pair;
* when the two ends of every pair are joined by a little arc below it, the closed framed tangle
  so obtained, its component through the `i`-th pair of ends being given the number `i`, is
  isotopic to `L` as a framed link whose components keep their numbers.

Thus the `i`-th pair of ends, counted along the line, is the cut of the component `i` of `L`.
The first end of every cut is the one directed upwards, and the ends may move along the line in an
isotopy.  Thus
`T_L` is recognised by its closure, whatever the plane projection and the arcs along which it was
cut.
-/
def IsCutTangle {m : ℕ} (f : TangleB.FT.of (cutWord m) ⟶ TangleB.FT.of [])
    (L : Knot.FramedLink (ℝ × ℝ × ℝ) m) : Prop :=
  TangleB.FramedHom.NoCircles f ∧
    TangleB.FramedHom.Admits f ((endLabels m).map Fin.val) ([] : List ℕ) ∧
    ∃ (a b c d : ℕ) (S : FramedTangleB a b) (T : FramedTangleB c d) (P : FramedTangleB 0 m),
      TangleB.FT.IsMember (cutCups m) S ∧ TangleB.FT.IsMember f T ∧ T.IsProduct S P ∧
      List.Forall₂ (fun e i => S.endPoint e ∈ Set.range (P.circle i))
        (S.faceEnds true) (endLabels m) ∧
      P.circleFramedLink.IsotopicB L

section Morphism

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The colours of the `2m` ends: the pair of the component `i` has the colour `(X i)∨`, carried
by an upward end, whose object is the dual `(X i)∨ᘁ ≅ X i`, and by a downward end, whose object
is `(X i)∨` itself. -/
def cutColours : (m : ℕ) → (Fin m → C) → List (C × Bool)
  | 0, _ => []
  | m + 1, X => ((ᘁ(X 0) : C), false) :: ((ᘁ(X 0) : C), true) ::
      cutColours m fun i => X i.succ

/-- The object `X₁ ⊗ X₁∨ ⊗ ⋯ ⊗ X_m ⊗ X_m∨`, bracketed in pairs to the right and ended by the
unit object. -/
def cutObj : (m : ℕ) → (Fin m → C) → C
  | 0, _ => 𝟙_ C
  | m + 1, X => (X 0 ⊗ (ᘁ(X 0) : C)) ⊗ cutObj m fun i => X i.succ

/-- The identification of `X₁ ⊗ X₁∨ ⊗ ⋯ ⊗ X_m ⊗ X_m∨` with the object of the coloured ends,
through the canonical isomorphisms `X ≅ (X∨)ᘁ`. -/
noncomputable def cutObjIso : (m : ℕ) → (X : Fin m → C) →
    (cutObj m X ≅ listObj TangleB.RibbonCat.signedObj (cutColours m X))
  | 0, _ => Iso.refl _
  | m + 1, X =>
    (whiskerRightIso (rightDualIso (X := (ᘁ(X 0) : C)) (Y₁ := X 0) inferInstance
        (RightRigidCategory.rightDual (ᘁ(X 0) : C)).exact) (ᘁ(X 0) : C) ⊗ᵢ
      cutObjIso m fun i => X i.succ) ≪≫ α_ _ _ _

/-- The signs of the colours of the ends are the letters of the bottom word. -/
theorem cutColours_map_snd : ∀ (m : ℕ) (X : Fin m → C), (cutColours m X).map Prod.snd = cutWord m
  | 0, _ => rfl
  | m + 1, X => by
    simp only [cutColours, cutWord, List.map_cons, cutColours_map_snd m fun i => X i.succ]

/-- A tangle of a framed link admits one colour for each component, at both ends of its cut. -/
theorem IsCutTangle.admits_cutColours {m : ℕ} {f : TangleB.FT.of (cutWord m) ⟶ TangleB.FT.of []}
    {L : Knot.FramedLink (ℝ × ℝ × ℝ) m} (h : IsCutTangle f L) (X : Fin m → C) :
    TangleB.FramedHom.Admits f ((cutColours m X).map Prod.fst) ([] : List C) := by
  have key : ∀ (n : ℕ) (Y : Fin n → C), (cutColours n Y).map Prod.fst =
      (endLabels n).map fun i => (ᘁ(Y i) : C) := by
    intro n
    induction n with
    | zero => intro Y; rfl
    | succ n ih =>
      intro Y
      simp [cutColours, endLabels, List.finRange_succ, ih, List.flatMap_map, List.map_flatMap]
  rw [key]
  have h' := h.2.1.map fun k => if hk : k < m then (ᘁ(X ⟨k, hk⟩) : C) else 𝟙_ C
  simpa [List.map_map, Function.comp_def] using h'

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The morphism `Φ(T_L; X₁, …, X_m) : X₁ ⊗ X₁∨ ⊗ ⋯ ⊗ X_m ⊗ X_m∨ ⟶ 𝟙` of a ribbon category
that the tangle `T_L` of a framed link `L` represents when the `i`-th cut is coloured by `X i` at
its first end and by `(X i)∨` at its second: the value of the coloured tangle under the functor
from coloured framed tangles.  This is the one morphism that is obtained by putting the tangle
together by stacking and juxtaposition from vertical strands, crossings, cups and caps, which
stand for identities, braidings, and the evaluations and coevaluations of the category, the two
backward ones carrying the twist (`TangleB.FramedHom.existsUnique_hasValue`).

See more: lyubashenko-invariants-mcg p.53
Convention: `T_L` (`IsCutTangle`) is recognised by its closure, ends moving on the line; cuts stand in the order of the components `L_i`, coloured `x_i`, first end upwards; any preadditive ribbon category; `X∨` is `ᘁX`, `X` identified with `(X∨)ᘁ`, which takes the place of the powers of `u₀²`. -/
noncomputable def cTangleMorphism (hθ : TensorCat.IsRibbon θ) {m : ℕ}
    {f : TangleB.FT.of (cutWord m) ⟶ TangleB.FT.of []} {L : Knot.FramedLink (ℝ × ℝ × ℝ) m}
    (hf : IsCutTangle f L) (X : Fin m → C) : cutObj m X ⟶ 𝟙_ C :=
  (cutObjIso m X).hom ≫
    (TangleB.FramedHom.existsUnique_hasValue (vb := cutColours m X) (vt := []) hθ hf.1
      (hf.admits_cutColours X) (cutColours_map_snd m X) rfl).exists.choose

end Morphism

end Lyubashenko
