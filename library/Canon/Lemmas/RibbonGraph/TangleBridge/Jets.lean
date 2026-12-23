/-
The points and velocities of the tangles of a ribbon diagram, and their blackboard framings.
-/
import Canon.Lemmas.RibbonGraph.TangleBridge.Ends
import Canon.Lemmas.Tangle.MorseOneIsotopy
import Canon.Lemmas.Tangle.MorseWordWindow

/-!
# Diagrams without coupons as framed tangles: points, velocities, blackboard framings

The word of a tangle is read from its points with their velocities. For a tangle of a ribbon
diagram these are the rotated points of the figure of the diagram with positive multiples of the
opposites of its tangent vectors, so the word of the tangle can be read from the figure.

* `RibbonGraphB.Diagram.IsTangle.exists_of_mem_jets`, `RibbonGraphB.Diagram.IsTangle.exists_jet`:
  the points with velocities of a tangle of a diagram and the figure of the diagram.
* `RibbonGraphB.Diagram.IsTangle.exists_blackboard`: a diagram whose figure is framed towards
  the viewer and has no horizontal tangent has a tangle with the blackboard framing on every
  underlying tangle of its tangles.
* `TangleB.FramedHom.IsClassOf.of_isMorseWord`: a class of framed tangles that has a member with
  the blackboard framing whose diagram reads as a word of at most one slab has every such
  framed tangle as a member.
-/

open Set
open scoped ContDiff

universe v u

namespace TangleB

namespace FramedHom

/-- A class of framed tangles with a member that has the blackboard framing and whose diagram
reads as a word of at most one slab contains every framed tangle with the blackboard framing
whose diagram reads as the same word, with the same word of signs on the bottom line if the word
is empty. -/
theorem IsClassOf.of_isMorseWord {u v : List Bool} {f : FramedHom u v} {a c a' c' : ℕ}
    {T : FramedTangleB a c} {S : FramedTangleB a' c'} (hf : f.IsClassOf T) (hT : T.IsBlackboard)
    (hS : S.IsBlackboard) {w : List (Autonomous.WordCat.Slab RibbonCat.sig)} (hw : w.length ≤ 1)
    (h : T.toTangleB.IsMorseWord w) (h' : S.toTangleB.IsMorseWord w)
    (hb : w = [] → T.botWord = S.botWord) : f.IsClassOf S := by
  obtain ⟨rfl, rfl⟩ := IsMorseWord.components_eq hw h h' hb
  exact hf.of_freeEndIsotopic
    (FramedTangleB.freeEndIsotopic_of_isMorseWord_of_length_le_one hT hS hw h h' hb)

end FramedHom

end TangleB

noncomputable section

namespace RibbonGraphB

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B} {a c : ℕ}

/-- A point of a tangle of a diagram, with its velocity, is a rotated point of the figure of the
diagram with the opposite of one of its tangent vectors. -/
theorem IsTangle.exists_of_mem_jets {T : FramedTangleB a c} (hT : D.IsTangle T)
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.toTangleB.jets) :
    ∃ z ∈ D.figure.1, j = (toBox z.1, -toBoxL z.2.1) := by
  have h := T.toTangleB.jets_subset_orientedCarrier hj
  rw [hT.2.2.1] at h
  obtain ⟨z, hz, e⟩ := h
  exact ⟨z, hz, e.symm⟩

/-- Over a rotated point of the figure of a diagram lies a point of every tangle of the diagram,
and its velocity is a positive multiple of the opposite of the rotated tangent vector. -/
theorem IsTangle.exists_jet {T : FramedTangleB a c} (hT : D.IsTangle T)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ D.figure.1) :
    ∃ k : ℝ, 0 < k ∧ (toBox z.1, k • -toBoxL z.2.1) ∈ T.toTangleB.jets := by
  have h : (toBox z.1, -toBoxL z.2.1) ∈ T.toTangleB.orientedCarrier := by
    rw [hT.2.2.1]
    exact ⟨z, hz, rfl⟩
  obtain ⟨u, hu, k, hk, rfl⟩ := T.toTangleB.exists_mem_jets_of_mem_orientedCarrier h
  exact ⟨k, hk, hu⟩

/-- **Blackboard framings.** Let the figure of a diagram have no horizontal tangent vector, and
let it be framed towards the viewer: at every point the first coordinate direction is one of
its framing vectors. Then every underlying tangle of a tangle of the diagram carries the
blackboard framing, and this framed tangle is again a tangle of the diagram. -/
theorem IsTangle.exists_blackboard {T : FramedTangleB a c} (hT : D.IsTangle T)
    (hv : ∀ z ∈ D.figure.1, z.2.1.2.2 ≠ 0)
    (hf : ∀ z ∈ D.figure.1, (z.1, z.2.1, ((1 : ℝ), (0 : ℝ), (0 : ℝ)), z.2.2.2) ∈ D.figure.1) :
    ∃ T' : FramedTangleB a c, T'.toTangleB = T.toTangleB ∧ T'.IsBlackboard ∧ D.IsTangle T' := by
  have key : ∀ j ∈ T.toTangleB.jets, j.2.2.2 ≠ 0 := by
    intro j hj
    obtain ⟨z, hz, rfl⟩ := hT.exists_of_mem_jets hj
    simpa using hv z hz
  have harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      (deriv (T.arc i) t).1 ≠ 0 ∨ (deriv (T.arc i) t).2.2 ≠ 0 :=
    fun i t ht => Or.inr (key _ (Or.inl ⟨i, t, ht, rfl⟩))
  have hcirc : ∀ j t, (deriv (T.circle j) t).1 ≠ 0 ∨ (deriv (T.circle j) t).2.2 ≠ 0 :=
    fun j t => Or.inr (key _ (Or.inr ⟨j, t, rfl⟩))
  refine ⟨FramedTangleB.blackboard T.toTangleB harc hcirc, rfl,
    ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩, hT.1, hT.2.1, hT.2.2.1, ?_⟩
  have hpt : ∀ p : ℝ × ℝ × ℝ, p ∈ T.toTangleB.carrier →
      ∃ z ∈ D.figure.1, (p, ((0 : ℝ), (-1 : ℝ), (0 : ℝ))) = (toBox z.1, toBoxL z.2.2.1) := by
    intro p hp
    rw [← TangleB.image_fst_orientedCarrier, hT.2.2.1] at hp
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hp
    exact ⟨_, hf z hz, by simp⟩
  rintro q (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
  · exact hpt _ (T.toTangleB.arc_mem_carrier i ht)
  · exact hpt _ (T.toTangleB.circle_mem_carrier j t)

end Diagram

end RibbonGraphB

end
