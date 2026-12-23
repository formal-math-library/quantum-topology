import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Translation
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Action
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Points
import Canon.Lemmas.MainEquivalence.CasselmanShalika.IrreducibleMoves

/-!
# Lines of loops acting on the affine Grassmannian

A loop over an algebra whose non-zero functions have finitely many zeros among given points gives a
loop over the ground field at each of these points.  If one of these loops is the unit and almost
all of them move a maximal irreducible subset of a set `Y` of points of the affine Grassmannian into
`Y`, then all of them move it into its closure, and into itself as far as the images lie in `Y`.

## Main results

* `AlgebraicGeometry.loop_mul_mem_of_line`: the images in `Y`.
* `AlgebraicGeometry.loop_mul_mem_closure_of_line`: all images.
-/

noncomputable section

universe u v w

open CategoryTheory

namespace AlgebraicGeometry

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] {R : CommAlgCat.{u} k} {κ : Type v}
  {ev : κ → (R ⟶ CommAlgCat.of k k)} (hev : ∀ f : R, f ≠ 0 → {c | ev c f = 0}.Finite)
include hev

/-- A closed set contains the values of a point over the algebra at all given points or at
finitely many. -/
theorem finite_or_forall_map_mem {F : CommAlgCat.{u} k ⥤ Type w} (p : F.obj R)
    {C : Set (F.obj (CommAlgCat.of k k))} (hC : IsClosed C) :
    {c | F.map (ev c) p ∈ C}.Finite ∨ ∀ c, F.map (ev c) p ∈ C := by
  obtain ⟨Z, hZ, rfl⟩ := isClosed_zariskiTopologyPoints_iff.1 hC
  obtain ⟨I, hI⟩ := hZ R p
  simp only [hI]
  by_cases h : ∀ f ∈ I, f = 0
  · exact Or.inr fun c f hf => by rw [h f hf, map_zero]
  · push Not at h
    obtain ⟨f, hf, h0⟩ := h
    exact Or.inl ((hev f h0).subset fun c hc => hc f hf)

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [IsAlgClosed k] [Infinite κ]
  (L : LoopGroup k H R) {Y Z : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
  (hZ : Maximal (fun W => W ⊆ Y ∧ IsIrreducible W) Z) {o : κ} (ho : loopBaseChange (ev o) L = 1)
  (hY : ∀ g : LoopGroup k H k, loopQuotientPoint k H (CommAlgCat.of k k) g ∈ Z →
    {c | loopQuotientPoint k H (CommAlgCat.of k k) (loopBaseChange (ev c) L * g) ∉ Y}.Finite)
include hZ ho hY

omit [Infinite κ] hZ in
private theorem exists_line :
    ∃ γ : κ → (loopQuotient k H).obj (CommAlgCat.of k k) →
        (loopQuotient k H).obj (CommAlgCat.of k k),
      (∀ c g, γ c (loopQuotientPoint k H (CommAlgCat.of k k) g) =
        loopQuotientPoint k H (CommAlgCat.of k k) (loopBaseChange (ev c) L * g)) ∧
      (∀ c, Continuous (γ c)) ∧
      (∀ z C, IsClosed C → {c | γ c z ∈ C}.Finite ∨ ∀ c, γ c z ∈ C) ∧ (∀ z, γ o z = z) ∧
      ∀ z ∈ Z, {c | γ c z ∉ Y}.Finite := by
  choose τ hτ hτL using fun g => exists_homeomorph_loopQuotient_translation k H g
  refine ⟨fun c => τ (loopBaseChange (ev c) L), fun c g => hτL _ g, fun c => (hτ _).continuous,
    fun z C hC => ?_, fun z => ?_, fun z hz => ?_⟩
  · obtain ⟨g, rfl⟩ := loopQuotientPoint_ground_surjective z
    have h : ∀ c, τ (loopBaseChange (ev c) L) (loopQuotientPoint k H (CommAlgCat.of k k) g) =
        (loopQuotient k H).map (ev c)
          (loopQuotientPoint k H R (L * constantLoop k H R g)) := fun c => by
      rw [hτL, loopQuotientPoint_baseChange, map_mul]
      refine congrArg (fun x => loopQuotientPoint k H _ (_ * x)) ?_
      exact ((map_constantLoop k H (ev c) g).trans (constantLoop_self k H g)).symm
    simp only [h]
    exact finite_or_forall_map_mem hev _ hC
  · obtain ⟨g, rfl⟩ := loopQuotientPoint_ground_surjective z
    exact (hτL _ g).trans (by rw [ho, one_mul])
  · obtain ⟨g, rfl⟩ := loopQuotientPoint_ground_surjective z
    simp only [hτL]
    exact hY g hz

/-- **A line of loops through the unit keeps a maximal irreducible subset** of a set that it keeps
for almost all parameters. -/
theorem loop_mul_mem_of_line {c : κ} {g : LoopGroup k H k}
    (hg : loopQuotientPoint k H (CommAlgCat.of k k) g ∈ Z)
    (hc : loopQuotientPoint k H (CommAlgCat.of k k) (loopBaseChange (ev c) L * g) ∈ Y) :
    loopQuotientPoint k H (CommAlgCat.of k k) (loopBaseChange (ev c) L * g) ∈ Z := by
  obtain ⟨γ, hγL, hγ, hline, hγo, hγY⟩ := exists_line hev L ho hY
  rw [← hγL] at hc ⊢
  exact IsIrreducible.mem_of_line hZ hγ hline hγo hγY hg hc

/-- **A line of loops moves such a subset into its closure.** -/
theorem loop_mul_mem_closure_of_line (c : κ) {g : LoopGroup k H k}
    (hg : loopQuotientPoint k H (CommAlgCat.of k k) g ∈ Z) :
    loopQuotientPoint k H (CommAlgCat.of k k) (loopBaseChange (ev c) L * g) ∈ closure Z := by
  obtain ⟨γ, hγL, hγ, hline, hγo, hγY⟩ := exists_line hev L ho hY
  rw [← hγL]
  exact IsIrreducible.mem_closure_of_line hZ hγ hline hγo hγY c hg

end AlgebraicGeometry
