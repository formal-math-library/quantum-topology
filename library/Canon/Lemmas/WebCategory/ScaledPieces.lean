/-
Monoidal functors on planar webs whose values on the pieces agree up to scalars.
-/
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.WebCategory.FullFaithful
import Canon.Lemmas.WebCategory.FunctorUnique
import Canon.Lemmas.WebCategory.SpiderMorphism

/-!
# Monoidal functors on planar webs that agree on pieces up to scalars

Let the values of two linear monoidal functors on the strands be identified, and let the values on
every cup, cap and vertex agree up to a scalar.  Then the values on a web agree up to the product of
the scalars of its pieces.  If the scalar of every piece is the quotient of the values of a function
on words, then the values on all morphisms agree up to the quotient for their two words, and the
functors are isomorphic.

## Main results

* `Skein.PlanarWebCategory.smul_wordMap_cap`: the scalar of a cap is inverse to that of a cup.
* `Skein.PlanarWebCategory.wordMap_layerProd`: the comparison on a web.
* `Skein.PlanarWebCategory.smul_wordMap_eq`: the comparison on all morphisms.
* `Skein.PlanarWebCategory.nonempty_iso_of_scaledPieces`: the functors are isomorphic.
-/

open CategoryTheory MonoidalCategory PresentedBicategory

namespace Skein.PlanarWebCategory

open PlanarWebSignature Functor.LaxMonoidal Functor.OplaxMonoidal

universe u v w

variable {K : Type u} [CommRing K] {S : PlanarWebSignature} {rel : S.Relations K}

/-- A vertex is a piece. -/
theorem vertex_eq_piece (v : S.Vertex) : vertex rel v = piece rel (.vertex v) := by
  rw [vertex, eqToHom_eq_homMk]
  exact Hom₂.mk_congr (mul_one _)

variable {C : Type v} [Category.{w} C] [MonoidalCategory C] [Preadditive C] [Linear K C]
  [MonoidalPreadditive C] [MonoidalLinear K C]
  {F F' : PlanarWebCategory S rel ⥤ C} [F.Monoidal] [F'.Monoidal] {f : S.Colour → C}
  {e : ∀ c, F.obj (ofColour rel c) ≅ f c} {e' : ∀ c, F'.obj (ofColour rel c) ≅ f c}

omit [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C] in
/-- A vertex that does not go to zero has a value that is not zero. -/
theorem wordMap_vertex_ne_zero {v : S.Vertex} (h : F.map (vertex rel v) ≠ 0) :
    wordMap F e (piece rel (.vertex v)) ≠ 0 := fun h₀ => h <| by
  have key {s t : List S.Colour} {g : (⟨s⟩ : PlanarWebCategory S rel) ⟶ ⟨t⟩}
      (h : wordMap F e g = 0) : F.map g = 0 := by
    simpa [wordMap] using
      congrArg (fun z => (wordIso F e s).hom ≫ z ≫ (wordIso F e t).inv) h
  rw [vertex_eq_piece]
  exact key h₀

omit [MonoidalPreadditive C] [MonoidalLinear K C] in
/-- The values of a piece, read as a web between two words that are equal to its own. -/
theorem wordMap_piece_congr {p : S.Piece} {x y : List S.Colour} (hx : p.dom = x) (hy : p.cod = y)
    (hm : layer K [] p [] ∈ webSpan K x y) (c : K) :
    wordMap F e (homMk (rel := rel) (s := ⟨x⟩) (t := ⟨y⟩) _ hm) =
        c • wordMap F' e' (homMk (rel := rel) (s := ⟨x⟩) (t := ⟨y⟩) _ hm) ↔
      wordMap F e (piece rel p) = c • wordMap F' e' (piece rel p) := by
  subst hx hy
  rfl

/-- Two exact pairings whose copairings agree up to a scalar have pairings that agree up to the
inverse scalar. -/
theorem smul_evaluation_eq {X Y : C} (P P' : ExactPairing X Y) {c : K}
    (h : P.coevaluation' = c • P'.coevaluation') : c • P.evaluation' = P'.evaluation' := by
  refine (@tensorRightHomEquiv C _ _ Y X Y (𝟙_ C) P').injective ?_
  change (ρ_ _).inv ≫ _ ◁ P'.coevaluation' ≫ (α_ _ _ _).inv ≫ (c • P.evaluation') ▷ _ =
    (ρ_ _).inv ≫ _ ◁ P'.coevaluation' ≫ (α_ _ _ _).inv ≫ P'.evaluation' ▷ _
  rw [P'.coevaluation_evaluation', ← P.coevaluation_evaluation', h]
  simp

/-- The scalar of a cap is the inverse of the scalar of the cup with which it is paired. -/
theorem smul_wordMap_cap {d : S.Colour} {c : K}
    (h : wordMap F e (piece rel (.cup (S.dual d))) =
      c • wordMap F' e' (piece rel (.cup (S.dual d)))) :
    c • wordMap F e (piece rel (.cap d)) = wordMap F' e' (piece rel (.cap d)) := by
  let pairing (G : PlanarWebCategory S rel ⥤ C) [G.Monoidal]
      (i : ∀ c, G.obj (ofColour rel c) ≅ f c) : ExactPairing (f (S.dual d)) (f d) :=
    let := strandPairing rel d
    let := Functor.Monoidal.mapExactPairing G (ofColour rel (S.dual d)) (ofColour rel d)
    exactPairingCongr (i (S.dual d)).symm (i d).symm
  have hcap (G : PlanarWebCategory S rel ⥤ C) [G.Monoidal]
      (i : ∀ c, G.obj (ofColour rel c) ≅ f c) :
      wordMap G i (piece rel (.cap d)) = f d ◁ (ρ_ _).hom ≫ (pairing G i).evaluation' := by
    refine (wordMap_cap G i d).trans (congrArg (_ ≫ ·) ?_)
    change ((i d).inv ⊗ₘ (i (S.dual d)).inv) ≫ μ G _ _ ≫ G.map (cap rel d) ≫ η G =
      f d ◁ (i (S.dual d)).inv ≫ (i d).inv ▷ _ ≫ μ G _ _ ≫ G.map (cap rel d) ≫ η G
    rw [tensorHom_def', Category.assoc]
  let u : (⟨[]⟩ : PlanarWebCategory S rel) ⟶ ⟨[S.dual d, d]⟩ :=
    (strandPairing rel d).coevaluation'
  have hcup (G : PlanarWebCategory S rel ⥤ C) [G.Monoidal]
      (i : ∀ c, G.obj (ofColour rel c) ≅ f c) :
      (pairing G i).coevaluation' = wordMap G i u ≫ f (S.dual d) ◁ (ρ_ _).hom := by
    have key {A A' B B' X X' : C} (a : 𝟙_ C ⟶ A) (a' : A ⟶ A') (b : A' ⟶ B ⊗ B') (j : B ⟶ X)
        (j' : B' ⟶ X') : ((a ≫ a' ≫ b) ≫ B ◁ j') ≫ j ▷ X' =
          (a ≫ a' ≫ b ≫ (j ⊗ₘ j') ≫ X ◁ (ρ_ X').inv) ≫ X ◁ (ρ_ X').hom := by
      simp [tensorHom_def']
    exact (key (ε G) (G.map u) _ (i (S.dual d)).hom (i d).hom).trans
      (congrArg (fun z => (ε G ≫ G.map u ≫ z) ≫ _) (wordIso_pair G i (S.dual d) d).symm)
  have h₁ := smul_evaluation_eq (pairing F e) (pairing F' e') (c := c) ?_
  · rw [hcap, hcap, ← h₁]
    exact (Linear.comp_smul ..).symm
  · rw [hcup, hcup]
    exact (congrArg (· ≫ _) ((wordMap_piece_congr rfl (by simp [Piece.cod, S.dual_dual]) _ c).2
      h)).trans (Linear.smul_comp ..)

/-- A piece with further strands on both sides is scaled like the piece. -/
theorem wordMap_layer {p : S.Piece} {c : K}
    (h : wordMap F e (piece rel p) = c • wordMap F' e' (piece rel p)) (l r : List S.Colour) :
    wordMap F e (s := l ++ p.dom ++ r) (t := l ++ p.cod ++ r)
        (((⟨l⟩ : PlanarWebCategory S rel) ◁ piece rel p) ▷ ⟨r⟩) =
      c • wordMap F' e' (s := l ++ p.dom ++ r) (t := l ++ p.cod ++ r)
        (((⟨l⟩ : PlanarWebCategory S rel) ◁ piece rel p) ▷ ⟨r⟩) := by
  rw [wordMap_whiskerRight F e (s := l ++ p.dom) (t := l ++ p.cod),
    wordMap_whiskerRight F' e' (s := l ++ p.dom) (t := l ++ p.cod),
    wordMap_whiskerLeft F e, wordMap_whiskerLeft F' e', h]
  simp

/-- **The values on a web agree up to the product of the scalars of its pieces.** -/
theorem wordMap_layerProd {κ : S.Piece → K}
    (h : ∀ p, wordMap F e (piece rel p) = κ p • wordMap F' e' (piece rel p)) {d : List S.Layer}
    {x y : List S.Colour} (hd : S.IsWeb x y d) :
    wordMap F e (homMk (rel := rel) (s := ⟨x⟩) (t := ⟨y⟩) (layerProd K d) (prod_mem_cells hd)) =
      (d.map fun l => κ l.2.1).prod •
        wordMap F' e' (homMk (rel := rel) (layerProd K d) (prod_mem_cells hd)) := by
  induction d generalizing x with
  | nil =>
    obtain rfl := isDiag_nil_iff.1 hd
    rw [List.map_nil, List.prod_nil, one_smul]
    exact (wordMap_id F e x).trans (wordMap_id F' e' x).symm
  | cons l d ih =>
    obtain ⟨-, -, rfl, h₂⟩ := isDiag_cons_iff.1 hd
    have hl : ∀ (G : PlanarWebCategory S rel ⥤ C) [G.Monoidal]
        (a : ∀ c, G.obj (ofColour rel c) ≅ f c),
        wordMap G a (homMk (rel := rel) (layerProd K (l :: d)) (prod_mem_cells hd)) =
          wordMap G a (s := l.1 ++ l.2.1.dom ++ l.2.2) (t := l.1 ++ l.2.1.cod ++ l.2.2)
            (((⟨l.1⟩ : PlanarWebCategory S rel) ◁ piece rel l.2.1) ▷ ⟨l.2.2⟩) ≫
          wordMap G a (homMk (rel := rel) (layerProd K d) (prod_mem_cells h₂)) := by
      intro G _ a
      rw [← wordMap_comp]
      exact congrArg (wordMap G a) (Hom₂.mk_congr (by simp [layerProd, layer]))
    rw [hl F e, hl F' e', wordMap_layer (h l.2.1), ih h₂, List.map_cons, List.prod_cons,
      Linear.smul_comp, Linear.comp_smul, mul_smul]

/-- A vertex in the next position is a web of the vertex, a cup and a cap, and is scaled by the
product of their scalars. -/
theorem wordMap_turn {κ : S.Piece → K}
    (h : ∀ p, wordMap F e (piece rel p) = κ p • wordMap F' e' (piece rel p)) {v : S.Vertex}
    {c : S.Colour} {t : List S.Colour} (hc : S.legs v = c :: t) :
    wordMap F e (piece rel (.vertex (S.turn v))) =
      (κ (.cup (S.dual c)) * κ (.vertex v) * κ (.cap (S.dual c))) •
        wordMap F' e' (piece rel (.vertex (S.turn v))) := by
  have ht : S.legs (S.turn v) = t ++ [c] := by rw [S.legs_turn, hc]; simp
  have h₁ : S.IsWeb [] (t ++ [c]) [([], .cup (S.dual c), []), ([S.dual c], .vertex v, [c]),
      ([], .cap (S.dual c), t ++ [c])] :=
    ⟨rfl, rfl, rfl, rfl, rfl, by simp [Piece.dom, Piece.cod, S.dual_dual], rfl, rfl,
      by simp [Piece.dom, Piece.cod, hc, S.dual_dual], isDiag_nil _ _⟩
  have h₂ : layer K [] (.vertex (S.turn v)) [] ∈ webSpan K [] (t ++ [c]) :=
    layer_mem_webSpan rfl (by simp [Piece.cod, ht])
  have h₃ : homMk (rel := rel) (s := ⟨[]⟩) (t := ⟨t ++ [c]⟩) (layerProd K _) (prod_mem_cells h₁) =
      homMk (layer K [] (.vertex (S.turn v)) []) h₂ :=
    Hom₂.mk_eq_mk_iff.2 (mem_ideal_of_mem
      (Or.inl ⟨_, _, .turn v c t hc, by simp [layerProd, layer]⟩)
      (Submodule.sub_mem _ (prod_mem_cells h₁) h₂))
  refine (wordMap_piece_congr (p := .vertex (S.turn v)) (x := []) rfl ht h₂ _).1 ?_
  rw [← h₃, wordMap_layerProd h h₁]
  simp [mul_assoc]

/-- The cup of the dual of the first leg of a vertex does not go to zero if the vertex in the next
position does not, because that is a web with this cup. -/
theorem wordMap_cup_ne_zero {v : S.Vertex} {c : S.Colour} {t : List S.Colour}
    (hc : S.legs v = c :: t) (h : wordMap F e (piece rel (.vertex (S.turn v))) ≠ 0) :
    wordMap F e (piece rel (.cup (S.dual c))) ≠ 0 := fun h₀ => by
  classical
  have h₁ (p : S.Piece) : wordMap F e (piece rel p) =
      (if p = .cup (S.dual c) then 0 else 1 : K) • wordMap F e (piece rel p) := by
    split_ifs with hp
    · rw [hp, h₀, smul_zero]
    · rw [one_smul]
  exact h (by simpa using wordMap_turn h₁ hc)

omit [Linear K C] [MonoidalLinear K C] in
/-- The identity of a strand does not go to zero if the cup does not. -/
theorem id_ne_zero_of_cup {c : S.Colour} (h : wordMap F e (piece rel (.cup c)) ≠ 0) :
    𝟙 (tensorWord f [c]) ≠ 0 := fun h₀ => by
  have key {X Y Z : C} (h₀ : 𝟙 (X ⊗ 𝟙_ C) = 0) (g : Z ⟶ X ⊗ Y) : g = 0 := by
    have h₁ : 𝟙 X = 0 := by simpa using congrArg (fun z => (ρ_ X).inv ≫ z ≫ (ρ_ X).hom) h₀
    rw [← Category.comp_id g, ← id_whiskerRight, h₁]
    simp
  exact h (key h₀ _)

/-- The scalars of the pieces of a web multiply to the quotient for its two words. -/
theorem prod_mul_eq {κ : S.Piece → K} {χ : List S.Colour → K}
    (hχ : ∀ p l r, κ p * χ (l ++ p.dom ++ r) = χ (l ++ p.cod ++ r)) {d : List S.Layer}
    {x y : List S.Colour} (hd : S.IsWeb x y d) : (d.map fun l => κ l.2.1).prod * χ x = χ y := by
  induction d generalizing x with
  | nil =>
    obtain rfl := isDiag_nil_iff.1 hd
    simp
  | cons l d ih =>
    obtain ⟨-, -, rfl, h₂⟩ := isDiag_cons_iff.1 hd
    rw [List.map_cons, List.prod_cons, mul_right_comm, hχ, mul_comm, ih h₂]

/-- **The values on all morphisms agree up to scalars** that depend on their two words alone, if
this holds for the pieces with further strands on both sides. -/
theorem smul_wordMap_eq [F.Additive] [F'.Additive] [F.Linear K] [F'.Linear K] {κ : S.Piece → K}
    {χ : List S.Colour → K}
    (h : ∀ p, wordMap F e (piece rel p) = κ p • wordMap F' e' (piece rel p))
    (hχ : ∀ p l r, κ p * χ (l ++ p.dom ++ r) = χ (l ++ p.cod ++ r)) {s t : List S.Colour}
    (g : (⟨s⟩ : PlanarWebCategory S rel) ⟶ ⟨t⟩) :
    χ s • wordMap F e g = χ t • wordMap F' e' g := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk g
  change _ • wordMap F e (homMk m hm) = _ • wordMap F' e' (homMk m hm)
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    refine (congrArg (χ s • ·) (wordMap_layerProd h hd)).trans ?_
    rw [← mul_smul, mul_comm, prod_mul_eq hχ hd]
    rfl
  | zero =>
    change _ • wordMap F e (0 : (⟨s⟩ : PlanarWebCategory S rel) ⟶ ⟨t⟩) =
      _ • wordMap F' e' (0 : (⟨s⟩ : PlanarWebCategory S rel) ⟶ ⟨t⟩)
    simp [wordMap]
  | add a b ha hb h₁ h₂ =>
    have key (G : PlanarWebCategory S rel ⥤ C) [G.Monoidal] [G.Additive]
        (i : ∀ c, G.obj (ofColour rel c) ≅ f c) :
        wordMap G i (homMk a ha + homMk b hb : (⟨s⟩ : PlanarWebCategory S rel) ⟶ ⟨t⟩) =
          wordMap G i (homMk a ha) + wordMap G i (homMk b hb) := by
      simp [wordMap, G.map_add]
    refine (congrArg (χ s • ·) (key F e)).trans (.trans ?_ (congrArg (χ t • ·) (key F' e')).symm)
    rw [smul_add, smul_add, h₁, h₂]
  | smul c a ha h =>
    have key (G : PlanarWebCategory S rel ⥤ C) [G.Monoidal] [G.Linear K]
        (i : ∀ c, G.obj (ofColour rel c) ≅ f c) :
        wordMap G i (c • homMk a ha : (⟨s⟩ : PlanarWebCategory S rel) ⟶ ⟨t⟩) =
          c • wordMap G i (homMk a ha) := by
      simp [wordMap, G.map_smul]
    refine (congrArg (χ s • ·) (key F e)).trans (.trans ?_ (congrArg (χ t • ·) (key F' e')).symm)
    rw [smul_comm, h, smul_comm]

/-- **Functors that agree on pieces up to scalars are isomorphic** if the scalars are quotients of
the values of a function on words. -/
theorem nonempty_iso_of_scaledPieces [F.Additive] [F'.Additive] [F.Linear K] [F'.Linear K]
    {κ : S.Piece → K} {χ : List S.Colour → Kˣ}
    (h : ∀ p, wordMap F e (piece rel p) = κ p • wordMap F' e' (piece rel p))
    (hχ : ∀ p l r, κ p * χ (l ++ p.dom ++ r) = χ (l ++ p.cod ++ r)) : Nonempty (F ≅ F') := by
  refine ⟨NatIso.ofComponents (fun x => ⟨(χ x.word)⁻¹ • (comparison F F' e e' x).hom,
    χ x.word • (comparison F F' e e' x).inv, by simp, by simp⟩) fun {x y} g => ?_⟩
  have h₁ : χ x.word • wordMap F e g = χ y.word • wordMap F' e' g :=
    smul_wordMap_eq (χ := fun x => (χ x : K)) h hχ g
  have h₂ : χ x.word • F.map g ≫ (comparison F F' e e' y).hom =
      χ y.word • (comparison F F' e e' x).hom ≫ F'.map g := by
    simpa [wordMap, comparison] using
      congrArg (fun z => (wordIso F e x.word).hom ≫ z ≫ (wordIso F' e' y.word).inv) h₁
  rw [Linear.comp_units_smul, Linear.units_smul_comp, inv_smul_eq_iff, smul_comm, ← h₂,
    inv_smul_smul]

/-- The scalars of a web on one strand multiply to one if a relation makes the web a multiple of the
strand that is not zero. -/
theorem prod_eq_one {k : Type u} [Field k] {rel : S.Relations k} [Linear k C] [MonoidalLinear k C]
    {F F' : PlanarWebCategory S rel ⥤ C} [F.Monoidal] [F'.Monoidal] [F.Additive] [F'.Additive]
    [F.Linear k] [F'.Linear k] {e : ∀ c, F.obj (ofColour rel c) ≅ f c}
    {e' : ∀ c, F'.obj (ofColour rel c) ≅ f c} {κ : S.Piece → k}
    (h : ∀ p, wordMap F e (piece rel p) = κ p • wordMap F' e' (piece rel p)) {c : S.Colour}
    {d : List S.Layer} (hd : S.IsWeb [c] [c] d) {z : k} (hz : z ≠ 0)
    (hrel : layerProd k d + z • 1 ∈ rel [c] [c]) (hc : 𝟙 (tensorWord f [c]) ≠ 0) :
    (d.map fun l => κ l.2.1).prod = 1 := by
  let b : (⟨[c]⟩ : PlanarWebCategory S rel) ⟶ ⟨[c]⟩ := homMk (layerProd k d) (prod_mem_cells hd)
  have hb : b = (-z) • 𝟙 _ := by
    refine Hom₂.mk_eq_mk_iff.2 ?_
    rw [neg_smul, sub_neg_eq_add]
    exact mem_ideal_of_mem (Or.inr hrel)
      (add_mem (prod_mem_cells hd) (Submodule.smul_mem _ _ (one_mem_cells () _)))
  have hval (G : PlanarWebCategory S rel ⥤ C) [G.Monoidal] [G.Additive] [G.Linear k]
      (i : ∀ c, G.obj (ofColour rel c) ≅ f c) : wordMap G i b = (-z) • 𝟙 _ := by
    rw [hb]
    simp [wordMap, G.map_smul]
  exact (mul_eq_right₀ (neg_ne_zero.2 hz)).1 (smul_left_injective k hc ((hval F e).symm.trans
    ((wordMap_layerProd h hd).trans ((congrArg _ (hval F' e')).trans (mul_smul ..).symm)))).symm

end Skein.PlanarWebCategory
