/-
Mirror images of words of cups and caps.
-/
import Canon.CategoryTheory.Dagger.Monoidal
import Canon.Lemmas.Autonomous.WordCat
import Canon.Lemmas.PlaneTangle.Strands

/-!
# Mirror images of plane tangles

The mirror image of a word of cups and caps is the word read backwards, with caps in place of cups.
It turns the category of these words into a dagger monoidal category.

## Main definitions

* `PlaneTangle.mirror`: the mirror image of a word.
-/

open CategoryTheory MonoidalCategory Autonomous.WordCat

namespace PlaneTangle

/-- The mirror image of a generator: cups and caps change places. -/
def mirrorGen : Gen strandSig → Gen strandSig
  | .cup x => .cap !x
  | .cap x => .cup !x

/-- The source of the mirror image of a generator is its target. -/
theorem mirrorGen_dom (g : Gen strandSig) : (mirrorGen g).dom = g.cod := by
  obtain _ | x | x := g
  · contradiction
  all_goals cases x <;> rfl

/-- The target of the mirror image of a generator is its source. -/
theorem mirrorGen_cod (g : Gen strandSig) : (mirrorGen g).cod = g.dom := by
  obtain _ | x | x := g
  · contradiction
  all_goals cases x <;> rfl

/-- The mirror image of the mirror image of a generator is the generator. -/
@[simp] theorem mirrorGen_mirrorGen (g : Gen strandSig) : mirrorGen (mirrorGen g) = g := by
  obtain _ | x | x := g
  · contradiction
  all_goals cases x <;> rfl

/-- The mirror image of a word of slabs. -/
def mirror (w : List (Slab strandSig)) : List (Slab strandSig) :=
  (w.map fun s => ⟨s.left, mirrorGen s.gen, s.right⟩).reverse

/-- Mirror images reverse the order of composition. -/
@[simp] theorem mirror_append (w w' : List (Slab strandSig)) :
    mirror (w ++ w') = mirror w' ++ mirror w := by simp [mirror]

/-- The mirror image of the mirror image of a word is the word. -/
@[simp] theorem mirror_mirror (w : List (Slab strandSig)) : mirror (mirror w) = w := by
  simp [mirror, Function.comp_def]

/-- The mirror image of a path from `X` to `Y` is a path from `Y` to `X`. -/
theorem isPath_mirror {X Y : List strandSig.Label} {w : List (Slab strandSig)}
    (h : IsPath X w Y) : IsPath Y (mirror w) X := by
  induction w generalizing X with
  | nil => exact h.symm
  | cons s w ih =>
    have h' : IsPath s.tgt [⟨s.left, mirrorGen s.gen, s.right⟩] X := by
      simp [IsPath, Slab.src, Slab.tgt, mirrorGen_dom, mirrorGen_cod, h.1]
    simpa [mirror] using (ih h.2).append h'

/-- The mirror images of two words related by a rewriting step are related by one, in one of the
two directions. -/
theorem step_mirror {w w' : List (Slab strandSig)} (h : Step w w') :
    Step (mirror w) (mirror w') ∨ Step (mirror w') (mirror w) := by
  obtain ⟨p, q, hb⟩ := h
  suffices H : ∀ {u v : List (Slab strandSig)}, Basic u v →
      Basic (mirror u) (mirror v) ∨ Basic (mirror v) (mirror u) by
    refine (H hb).imp (fun h => ?_) fun h => ?_ <;>
      simpa [List.append_assoc] using Step.mk (mirror q) (mirror p) h
  intro u v h
  cases h with
  | interchange l m r g g' =>
    have := Basic.interchange l m r (mirrorGen g) (mirrorGen g')
    exact .inr (by simpa [mirror, mirrorGen_dom, mirrorGen_cod] using this)
  | zig l r x => exact .inl (by
      simpa [mirror, mirrorGen] using Basic.zag (S := strandSig) l r (!x))
  | zag l r x => exact .inl (by
      simpa [mirror, mirrorGen] using Basic.zig (S := strandSig) l r (!x))

/-- The mirror image of a typed word. -/
def mirrorWord {X Y : Obj strandSig} (w : Word X Y) : Word Y X :=
  ⟨mirror w.slabs, isPath_mirror w.isPath⟩

/-- The adjoint of a plane tangle is its mirror image. -/
instance : DaggerCategory (Obj strandSig) where
  dagger f := Quot.lift (fun w => homMk (mirrorWord w)) (fun _ _ h =>
    (step_mirror h).elim (fun h => homMk_sound h) fun h => (homMk_sound h).symm) f
  dagger_id _ := rfl
  dagger_comp f g := by
    induction f using hom_induction with | _ w =>
    induction g using hom_induction with | _ w' =>
    exact homMk_congr (mirror_append _ _)
  dagger_dagger f := by
    induction f using hom_induction with | _ w =>
    exact homMk_congr (mirror_mirror _)

/-- The plane tangles form a dagger monoidal category. -/
instance : IsDaggerMonoidal (Obj strandSig) where
  dagger_tensorHom {X₁ Y₁ X₂ Y₂} f g := by
    have hl : (Y₁ ◁ g)† = Y₁ ◁ g† := by
      induction g using hom_induction with | _ w =>
      exact homMk_congr (by
        simp [mirrorWord, mirror, Word.whiskerLeft, Function.comp_def, Slab.addLeft])
    have hr : (f ▷ X₂)† = f† ▷ X₂ := by
      induction f using hom_induction with | _ w =>
      exact homMk_congr (by
        simp [mirrorWord, mirror, Word.whiskerRight, Function.comp_def, Slab.addRight])
    rw [MonoidalCategory.tensorHom_def, DaggerCategory.dagger_comp, hl, hr,
      ← MonoidalCategory.tensorHom_def']
  isUnitary_associator _ _ _ := ⟨rfl, rfl⟩
  isUnitary_leftUnitor _ := ⟨rfl, rfl⟩
  isUnitary_rightUnitor _ := ⟨rfl, rfl⟩

end PlaneTangle
