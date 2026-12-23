import Canon.Lemmas.ShortProofs.FusionTwo.GradedPaths.FiniteSemisimple

/-!
# Graded paths with infinitely many degrees

A space with one vertex is simple, and equivalent spaces have the same degrees, so the strict
2-category of graded paths over infinitely many degrees has infinitely many simple objects up to
equivalence and is not finite semisimple.

## Main results

* `ShortProofs.GradedPaths.image_deg_eq_of_equivalence`: equivalent spaces have the same degrees.
* `ShortProofs.GradedPaths.finite_of_isFiniteSemisimpleTwoCategory`: finitely many degrees when
  finite semisimple.
* `ShortProofs.GradedPaths.not_isFiniteSemisimpleTwoCategory`: the failing case.
-/

open CategoryTheory Bicategory HigherFusion GradedTwoVect
open scoped Classical

noncomputable section

namespace ShortProofs.GradedPaths

variable {k M : Type} [Monoid M] [Field k]

/-- An equivalence has a path at each vertex of its source. -/
theorem exists_path_of_equivalence {X Y : Space k M} (e : Bicategory.Equivalence X Y)
    {v : Vertex M} (hv : v ∈ X.pts) : ∃ x ∈ e.hom.paths, x.1 = v := by
  by_contra h
  push Not at h
  have h₁ := congrArg (fun t => mat t (v, []) (v, [])) e.unit.hom_inv_id
  simp only [mat_comp, mat_id, true_and, mem_id, hv] at h₁
  refine one_ne_zero (h₁.symm.trans (Finset.sum_eq_zero fun z hz => ?_))
  rw [not_not.1 fun hne => h (head e.hom.steps z) (mem_comp.1 hz).1
    ((mat_supp e.unit.hom hne).2.2.1.symm), zero_mul]

/-- Equivalent spaces have the same degrees. -/
theorem image_deg_eq_of_equivalence {X Y : Space k M} (e : Bicategory.Equivalence X Y) :
    X.pts.image deg = Y.pts.image deg := by
  have aux : ∀ {X Y : Space k M}, Bicategory.Equivalence X Y →
      X.pts.image deg ⊆ Y.pts.image deg := fun {X Y} e a ha => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨x, hx, rfl⟩ := exists_path_of_equivalence e hv
    exact Finset.mem_image.2 ⟨_, e.hom.tgt_mem x hx, e.hom.deg_eq x hx⟩
  exact (aux e).antisymm (aux (.mkOfAdjointifyCounit e.counit.symm e.unit.symm))

/-- The space with one vertex of degree `g`. -/
def singleton (g : M) : Space k M where
  len := 1
  pts := {[(0, g)]}
  length_eq := by simp

/-- A space with one vertex is simple. -/
theorem simple_id_singleton (g : M) : Simple (𝟙 (singleton (k := k) g)) := by
  let X : Space k M := singleton g
  have : Unique (forgetObj X).ι :=
    { default := ⟨[(0, g)], Finset.mem_singleton_self _⟩
      uniq := fun v => Subtype.ext (Finset.mem_singleton.1 v.2) }
  have : Unique (forgetMap (𝟙 X)).basis := (idEquiv X).unique
  have := isEquivalence_mapFunctor X X
  have := (GradedTwoVect.isFiniteSemisimple_hom (k := k) ((forget k M).obj X)
    ((forget k M).obj X)).1
  refine (Reduction.simple_iff_of_closed ((forget k M).mapFunctor X X)
    (fun X' Y r => HigherFusion.exists_iso_of_retract _ X' Y r) (𝟙 X)).1 ?_
  exact simple_of_unique (forgetMap (𝟙 X))

/-- A finite semisimple 2-category of graded paths has finitely many degrees. -/
theorem finite_of_isFiniteSemisimpleTwoCategory
    (h : IsFiniteSemisimpleTwoCategory (Space k M) k) : Finite M := by
  have := h.finite_equivalenceClasses
  let q : M → Quot fun X Y : {X : Space k M // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1) :=
    fun g => Quot.mk _ ⟨singleton g, simple_id_singleton g⟩
  refine Finite.of_injective q fun g g' e => ?_
  have h' := congrArg (Quot.lift (fun X : {X : Space k M // Simple (𝟙 X)} => X.1.pts.image deg)
    fun _ _ he => he.elim image_deg_eq_of_equivalence) e
  simpa [q, singleton, deg] using h'

/-- With infinitely many degrees the 2-category of graded paths is not finite semisimple. -/
theorem not_isFiniteSemisimpleTwoCategory [Infinite M] :
    ¬IsFiniteSemisimpleTwoCategory (Space k M) k := fun h =>
  have := finite_of_isFiniteSemisimpleTwoCategory h
  not_finite M

end ShortProofs.GradedPaths

end
