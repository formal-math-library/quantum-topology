import Canon.Lemmas.Tangle.Ribbon.Presented

/-!
# Words of slabs in the presented ribbon category

A word of slabs (crossings, cups and caps between passive strands) that is a path from a sign
word `v` to a sign word `w` gives a morphism `TangleB.RibbonCat.ofWord` of the presented ribbon
category. The empty word is the identity, a one-slab word is its generator between passive
strands, concatenation of words is composition, and passive strands on the two sides of a word
are whiskerings. The *window principle* `TangleB.RibbonCat.ofWord_eq_of_window` replaces a part
of a word, between passive strands and between a lower and an upper word, by a word with the
same morphism.
-/

open CategoryTheory MonoidalCategory Autonomous.WordCat

namespace TangleB

namespace RibbonCat

/-- The morphism of the ribbon category given by a word of slabs that is a path from the sign
word `v` to the sign word `w`. -/
def ofWord {v w : List Bool} (W : List (Slab sig)) (h : IsPath v W w) :
    ofList v ⟶ ofList w :=
  proj.map (homMk (X := (Obj.mk v : Obj sig)) (Y := (Obj.mk w : Obj sig)) ⟨W, h⟩)

/-- The morphism of a word depends only on its slabs. -/
theorem ofWord_congr {v w : List Bool} {W W' : List (Slab sig)} (e : W = W') (h : IsPath v W w)
    (h' : IsPath v W' w) : ofWord W h = ofWord W' h' := by
  subst e
  rfl

/-- The empty word is the identity. -/
theorem ofWord_nil (v : List Bool) : ofWord [] (rfl : IsPath (S := sig) v [] v) = 𝟙 (ofList v) :=
  rfl

/-- A one-slab word is its generator between the passive strands. -/
theorem ofWord_singleton (L : List Bool) (g : Gen sig) (R : List Bool)
    (h : IsPath (L ++ (g.dom ++ R)) [⟨L, g, R⟩] (L ++ (g.cod ++ R))) :
    ofWord [⟨L, g, R⟩] h = ofList L ◁ (proj.map (genHom g) ▷ ofList R) :=
  congrArg proj.map (homMk_slab (S := sig) (Slab.mk L g R) h)

/-- A word is its first slab followed by the rest. -/
theorem ofWord_cons {v w : List Bool} (s : Slab sig) (W : List (Slab sig))
    (h : IsPath v (s :: W) w) :
    ofWord (s :: W) h = ofWord [s] (⟨h.1, rfl⟩ : IsPath v [s] s.tgt) ≫ ofWord W h.2 :=
  rfl

/-- A0. Concatenation of words is composition. -/
theorem ofWord_append {u v w : List Bool} {W W' : List (Slab sig)} (h : IsPath u W v)
    (h' : IsPath v W' w) : ofWord (W ++ W') (h.append h') = ofWord W h ≫ ofWord W' h' :=
  rfl

/-- Passive strands on the two sides of a word are whiskerings of its morphism. -/
theorem ofWord_map {l l' : List Bool} {x : List (Slab sig)} (L R : List Bool)
    (h : IsPath l x l')
    (h' : IsPath (L ++ (l ++ R)) (x.map (Slab.addLeft L ∘ Slab.addRight R)) (L ++ (l' ++ R))) :
    ofWord _ h' = ofList L ◁ (ofWord x h ▷ ofList R) :=
  congrArg proj.map (homMk_congr
    (List.map_map (g := Slab.addLeft L) (f := Slab.addRight R) (l := x)).symm)

/-- The target of a path is determined by its source and its slabs. -/
theorem isPath_tgt_unique {S : Sig} {X Y Y' : List S.Label} {W : List (Slab S)}
    (h : IsPath X W Y) (h' : IsPath X W Y') : Y = Y' := by
  induction W generalizing X with
  | nil => exact h.symm.trans h'
  | cons s W ih => exact ih h.2 h'.2

/-- The source of a path is determined by its target and its slabs. -/
theorem isPath_src_unique {S : Sig} {X X' Y : List S.Label} {W : List (Slab S)}
    (h : IsPath X W Y) (h' : IsPath X' W Y) : X = X' := by
  cases W with
  | nil => exact h.trans h'.symm
  | cons s W => exact h.1.trans h'.1.symm

/-- A path of slabs between the passive strands `L` and `R` that starts at a sign word between
`L` and `R` ends at such a word, and is a path between the middle words without the passive
strands. -/
theorem exists_isPath_of_map {S : Sig} {L R l b : List S.Label} {x : List (Slab S)}
    (h : IsPath (L ++ (l ++ R)) (x.map (Slab.addLeft L ∘ Slab.addRight R)) b) :
    ∃ l', b = L ++ (l' ++ R) ∧ IsPath l x l' := by
  induction x generalizing l with
  | nil => exact ⟨l, h.symm, rfl⟩
  | cons s x ih =>
    obtain ⟨h1, h2⟩ := h
    have e : l = s.src := by
      have h3 : L ++ (l ++ R) = L ++ (s.src ++ R) := by simpa using h1
      exact List.append_cancel_right (List.append_cancel_left h3)
    have h4 : IsPath (L ++ (s.tgt ++ R)) (x.map (Slab.addLeft L ∘ Slab.addRight R)) b := by
      simpa using h2
    obtain ⟨l', hb, hl⟩ := ih h4
    exact ⟨l', hb, e, hl⟩

private theorem ofWord_window_aux {x x' : List (Slab sig)} {L R l b : List Bool}
    (h : IsPath (L ++ (l ++ R)) (x.map (Slab.addLeft L ∘ Slab.addRight R)) b)
    (h' : IsPath (L ++ (l ++ R)) (x'.map (Slab.addLeft L ∘ Slab.addRight R)) b)
    (hx : ∀ (l l' : List Bool) (h : IsPath l x l') (h' : IsPath l x' l'),
      ofWord x h = ofWord x' h') : ofWord _ h = ofWord _ h' := by
  obtain ⟨l', rfl, hl⟩ := exists_isPath_of_map h
  obtain ⟨l'', e, hl'⟩ := exists_isPath_of_map h'
  obtain rfl : l' = l'' := List.append_cancel_right (List.append_cancel_left e)
  rw [ofWord_map L R hl h, ofWord_map L R hl' h', hx l l' hl hl']

/-- A1. The window principle: a part of a word, between passive strands `L` and `R` and
between a lower and an upper word, may be replaced by a word with the same morphism. -/
theorem ofWord_eq_of_window {v w : List Bool} {wb wt x x' : List (Slab sig)}
    {L R : List Bool}
    (hp : IsPath v (wb ++ (x.map (Slab.addLeft L ∘ Slab.addRight R) ++ wt)) w)
    (hp' : IsPath v (wb ++ (x'.map (Slab.addLeft L ∘ Slab.addRight R) ++ wt)) w)
    (hx : ∀ (l l' : List Bool) (h : IsPath l x l') (h' : IsPath l x' l'),
      ofWord x h = ofWord x' h') : ofWord _ hp = ofWord _ hp' := by
  obtain ⟨a, h1, h2⟩ := isPath_append_iff.1 hp
  obtain ⟨b, h3, h4⟩ := isPath_append_iff.1 h2
  obtain ⟨a', h1', h2'⟩ := isPath_append_iff.1 hp'
  obtain ⟨b', h3', h4'⟩ := isPath_append_iff.1 h2'
  obtain rfl := isPath_tgt_unique h1 h1'
  obtain rfl := isPath_src_unique h4 h4'
  have key : ofWord _ h3 = ofWord _ h3' := by
    rcases x with _ | ⟨s, x⟩
    · rcases x' with _ | ⟨s', x'⟩
      · rfl
      · obtain rfl : a = L ++ (s'.src ++ R) := by simpa using h3'.1
        exact ofWord_window_aux h3 h3' hx
    · obtain rfl : a = L ++ (s.src ++ R) := by simpa using h3.1
      exact ofWord_window_aux h3 h3' hx
  calc ofWord _ hp = ofWord wb h1 ≫ ofWord _ h3 ≫ ofWord wt h4 := rfl
    _ = ofWord wb h1 ≫ ofWord _ h3' ≫ ofWord wt h4 := by rw [key]
    _ = ofWord _ hp' := rfl

end RibbonCat

end TangleB
