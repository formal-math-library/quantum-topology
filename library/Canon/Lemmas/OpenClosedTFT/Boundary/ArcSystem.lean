/-
Arc systems: the combinatorics of the free boundary of an open-closed surface.
-/
import Canon.Lemmas.Bordism.Cospan

/-!
# Arc systems

The free boundary of an open-closed surface is a space `F` in which every black interval `i` has a
first point `start i` and a last point `finish i`, every component of `F` that contains one of
these points being an arc from the last point of one interval to the first point of another, or of
the same, interval.  Such data is a `BoundaryArcs F I`.  It determines the successor permutation
`BoundaryArcs.succ` of the intervals and the windows, the components without an end point.

## Main definitions and results

* `OpenClosedTFT.BoundaryArcs`: the structure.
* `OpenClosedTFT.BoundaryArcs.succ`, `OpenClosedTFT.BoundaryArcs.succ_eq_iff`: the successor.
* `OpenClosedTFT.BoundaryArcs.Window`, `OpenClosedTFT.BoundaryArcs.componentsEquiv`: the windows,
  and the components as the intervals together with the windows.
* `OpenClosedTFT.BoundaryArcs.map`, `OpenClosedTFT.BoundaryArcs.sum`: transport and disjoint union,
  with their successors and windows.
-/

open Function Set

noncomputable section

namespace OpenClosedTFT

/-- End points of the intervals in a space whose components are arcs from a last point to a first
point, or have no end point: every component of a last point contains exactly one first point,
and conversely. -/
structure BoundaryArcs (F : Type*) [TopologicalSpace F] (I : Type*) where
  /-- The first point of an interval. -/
  start : I → F
  /-- The last point of an interval. -/
  finish : I → F
  /-- The component of a last point contains exactly one first point. -/
  existsUnique_start : ∀ i, ∃! j,
    ConnectedComponents.mk (finish i) = ConnectedComponents.mk (start j)
  /-- The component of a first point contains exactly one last point. -/
  existsUnique_finish : ∀ j, ∃! i,
    ConnectedComponents.mk (finish i) = ConnectedComponents.mk (start j)

namespace BoundaryArcs

variable {F F' : Type*} [TopologicalSpace F] [TopologicalSpace F'] {I I' : Type*}
  (A : BoundaryArcs F I) (B : BoundaryArcs F' I')

/-- The successor of an interval: the interval at which the arc from its last point ends. -/
def succ : Equiv.Perm I where
  toFun i := Classical.choose (A.existsUnique_start i).exists
  invFun j := Classical.choose (A.existsUnique_finish j).exists
  left_inv i := (A.existsUnique_finish _).unique
    (Classical.choose_spec (A.existsUnique_finish _).exists)
    (Classical.choose_spec (A.existsUnique_start i).exists)
  right_inv j := (A.existsUnique_start _).unique
    (Classical.choose_spec (A.existsUnique_start _).exists)
    (Classical.choose_spec (A.existsUnique_finish j).exists)

/-- The last point of an interval and the first point of its successor lie in one component. -/
theorem mk_finish_eq_mk_start_succ (i : I) :
    ConnectedComponents.mk (A.finish i) = ConnectedComponents.mk (A.start (A.succ i)) :=
  Classical.choose_spec (A.existsUnique_start i).exists

/-- The successor is characterised by the component of the last point. -/
theorem succ_eq_iff (i j : I) :
    A.succ i = j ↔ ConnectedComponents.mk (A.finish i) = ConnectedComponents.mk (A.start j) :=
  ⟨fun h => h ▸ A.mk_finish_eq_mk_start_succ i,
    fun h => (A.existsUnique_start i).unique (A.mk_finish_eq_mk_start_succ i) h⟩

/-- Different intervals have their last points in different components. -/
theorem injective_mk_finish : Injective fun i => ConnectedComponents.mk (A.finish i) := by
  intro i i' h
  refine (A.existsUnique_finish (A.succ i)).unique (A.mk_finish_eq_mk_start_succ i) ?_
  rw [← A.mk_finish_eq_mk_start_succ i]
  exact h.symm

/-- The components of the first points are the components of the last points. -/
theorem range_mk_start :
    range (fun i => ConnectedComponents.mk (A.start i)) =
      range fun i => ConnectedComponents.mk (A.finish i) := by
  ext c
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨A.succ.symm j, by simp only [A.mk_finish_eq_mk_start_succ, Equiv.apply_symm_apply]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨A.succ i, (A.mk_finish_eq_mk_start_succ i).symm⟩

/-- A window: a component without an end point. -/
def Window : Type _ :=
  {c : ConnectedComponents F // c ∉ range fun i => ConnectedComponents.mk (A.finish i)}

/-- The components are the arcs, one leaving each interval, and the windows. -/
def componentsEquiv : I ⊕ A.Window ≃ ConnectedComponents F :=
  haveI := Classical.decPred (· ∈ range fun i => ConnectedComponents.mk (A.finish i))
  ((Equiv.ofInjective _ A.injective_mk_finish).sumCongr (Equiv.refl _)).trans
    (Equiv.sumCompl _)

/-- An interval corresponds to the component of its last point. -/
@[simp]
theorem componentsEquiv_inl (i : I) :
    A.componentsEquiv (.inl i) = ConnectedComponents.mk (A.finish i) := by
  simp [componentsEquiv]
  rfl

/-- A window corresponds to itself as a component. -/
@[simp]
theorem componentsEquiv_inr (c : A.Window) : A.componentsEquiv (.inr c) = c.1 := by
  simp [componentsEquiv]
  rfl

/-- The windows are finite in number if the space has finitely many components. -/
theorem finite_window [Finite (ConnectedComponents F)] : Finite A.Window :=
  Subtype.finite

/-- The transport of an arc system along a homeomorphism and a bijection of the intervals. -/
def map (e : F ≃ₜ F') (σ : I ≃ I') : BoundaryArcs F' I' where
  start j := e (A.start (σ.symm j))
  finish j := e (A.finish (σ.symm j))
  existsUnique_start i := by
    simp only [← Homeomorph.connectedComponentsEquiv_mk,
      e.connectedComponentsEquiv.injective.eq_iff]
    exact σ.symm.bijective.existsUnique_iff.1 (A.existsUnique_start (σ.symm i))
  existsUnique_finish j := by
    simp only [← Homeomorph.connectedComponentsEquiv_mk,
      e.connectedComponentsEquiv.injective.eq_iff]
    exact σ.symm.bijective.existsUnique_iff.1 (A.existsUnique_finish (σ.symm j))

/-- The successor of a transported arc system is the conjugated successor. -/
theorem map_succ (e : F ≃ₜ F') (σ : I ≃ I') : (A.map e σ).succ = σ.permCongr A.succ := by
  ext j
  rw [succ_eq_iff]
  simp only [map, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    ← Homeomorph.connectedComponentsEquiv_mk]
  rw [A.mk_finish_eq_mk_start_succ]

/-- The windows of arc systems which a homeomorphism carries into each other correspond. -/
def windowCongr (e : F ≃ₜ F') (σ : I ≃ I') (hf : ∀ i, e (A.finish i) = B.finish (σ i)) :
    A.Window ≃ B.Window :=
  e.connectedComponentsEquiv.subtypeEquiv fun c => by
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      exact ⟨σ i, by simp [← hf]⟩
    · rintro ⟨j, hj⟩
      obtain ⟨i, rfl⟩ := σ.surjective j
      exact ⟨i, e.connectedComponentsEquiv.injective (by simpa [hf] using hj)⟩

/-- The transport of windows is that of components along the homeomorphism. -/
@[simp]
theorem windowCongr_coe (e : F ≃ₜ F') (σ : I ≃ I')
    (hf : ∀ i, e (A.finish i) = B.finish (σ i)) (c : A.Window) :
    (A.windowCongr B e σ hf c).1 = e.connectedComponentsEquiv c.1 :=
  rfl

/-- The disjoint union of two arc systems. -/
def sum : BoundaryArcs (F ⊕ F') (I ⊕ I') where
  start := Sum.map A.start B.start
  finish := Sum.map A.finish B.finish
  existsUnique_start := by
    simp only [← (ConnectedComponents.equivSum F F').injective.eq_iff]
    rintro (i | i)
    · obtain ⟨j, hj, hu⟩ := A.existsUnique_start i
      refine ⟨.inl j, by simp [hj], ?_⟩
      rintro (j' | j') h
      · rw [hu j' (by simpa using h)]
      · simp at h
    · obtain ⟨j, hj, hu⟩ := B.existsUnique_start i
      refine ⟨.inr j, by simp [hj], ?_⟩
      rintro (j' | j') h
      · simp at h
      · rw [hu j' (by simpa using h)]
  existsUnique_finish := by
    simp only [← (ConnectedComponents.equivSum F F').injective.eq_iff]
    rintro (j | j)
    · obtain ⟨i, hi, hu⟩ := A.existsUnique_finish j
      refine ⟨.inl i, by simp [hi], ?_⟩
      rintro (i' | i') h
      · rw [hu i' (by simpa using h)]
      · simp at h
    · obtain ⟨i, hi, hu⟩ := B.existsUnique_finish j
      refine ⟨.inr i, by simp [hi], ?_⟩
      rintro (i' | i') h
      · simp at h
      · rw [hu i' (by simpa using h)]

/-- The successor of a disjoint union. -/
theorem sum_succ : (A.sum B).succ = Equiv.sumCongr A.succ B.succ := by
  ext i
  rw [succ_eq_iff, ← (ConnectedComponents.equivSum F F').injective.eq_iff]
  rcases i with i | i
  · simp [sum, A.mk_finish_eq_mk_start_succ]
  · simp [sum, B.mk_finish_eq_mk_start_succ]

/-- The windows of a disjoint union are the windows of the two summands. -/
def sumWindowEquiv : (A.sum B).Window ≃ A.Window ⊕ B.Window :=
  ((ConnectedComponents.equivSum F F').subtypeEquiv
    (q := Sum.elim (fun c => c ∉ range fun i => ConnectedComponents.mk (A.finish i))
      (fun c => c ∉ range fun i => ConnectedComponents.mk (B.finish i))) fun c => by
      obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
      rcases z with z | z <;>
        simp [sum, ← (ConnectedComponents.equivSum F F').injective.eq_iff]).trans
    (Equiv.subtypeSum)

end BoundaryArcs

end OpenClosedTFT
