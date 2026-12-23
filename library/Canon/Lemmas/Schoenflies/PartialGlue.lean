/-
Gluing an open partial homeomorphism with the identity of an open set.
-/
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Conjugating and gluing open partial homeomorphisms

Tools for building homeomorphisms of a space out of partially defined ones, used in the proof of
the generalized Schoenflies theorem in this folder.

* `Schoenflies.conjHomeo e f`: the conjugate `x ↦ e.symm (f (e x))` of a homeomorphism `f` by an
  open partial homeomorphism `e`.
* `Schoenflies.glueId e O`: `e` glued with the identity of the open set `O`.
* `Schoenflies.exists_homeomorph_of_eq_id_off`: an open partial homeomorphism which is the
  identity off a closed set inside its source and target extends to a homeomorphism.
-/

open Set Topology

namespace Schoenflies


variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Conjugate a homeomorphism `f` of `Y` by an open partial homeomorphism `e` from `X` to `Y`:
the open partial homeomorphism `x ↦ e.symm (f (e x))` of `X`. -/
noncomputable def conjHomeo (e : OpenPartialHomeomorph X Y) (f : Y ≃ₜ Y) :
    OpenPartialHomeomorph X X :=
  (e.trans f.toOpenPartialHomeomorph).trans e.symm

/-- A point lies in the source of the conjugate when it lies in the source of `e` and `f` keeps its image in the target of `e`. -/
theorem mem_conjHomeo_source {e : OpenPartialHomeomorph X Y} {f : Y ≃ₜ Y} {x : X} :
    x ∈ (conjHomeo e f).source ↔ x ∈ e.source ∧ f (e x) ∈ e.target := by
  simp [conjHomeo]

/-- A point lies in the target of the conjugate when it lies in the source of `e` and the inverse of `f` keeps its image in the target of `e`. -/
theorem mem_conjHomeo_target {e : OpenPartialHomeomorph X Y} {f : Y ≃ₜ Y} {x : X} :
    x ∈ (conjHomeo e f).target ↔ x ∈ e.source ∧ f.symm (e x) ∈ e.target := by
  simp [conjHomeo]

/-- The conjugate acts as `x ↦ e.symm (f (e x))`. -/
theorem conjHomeo_apply (e : OpenPartialHomeomorph X Y) (f : Y ≃ₜ Y) (x : X) :
    conjHomeo e f x = e.symm (f (e x)) := rfl

/-- The inverse of the conjugate acts as `x ↦ e.symm (f.symm (e x))`. -/
theorem conjHomeo_symm_apply (e : OpenPartialHomeomorph X Y) (f : Y ≃ₜ Y) (x : X) :
    (conjHomeo e f).symm x = e.symm (f.symm (e x)) := rfl

section Glue

variable {X : Type*} [TopologicalSpace X]

open Classical in
/-- Glue an open partial homeomorphism `e` of `X` with the identity of an open set `O`, when `e`
and its inverse are the identity on the overlaps. The result has source `e.source ∪ O` and target
`e.target ∪ O`. -/
noncomputable def glueId (e : OpenPartialHomeomorph X X) (O : Set X) (hO : IsOpen O)
    (h : ∀ x ∈ e.source ∩ O, e x = x) (h' : ∀ y ∈ e.target ∩ O, e.symm y = y) :
    OpenPartialHomeomorph X X where
  toFun x := if x ∈ e.source then e x else x
  invFun y := if y ∈ e.target then e.symm y else y
  source := e.source ∪ O
  target := e.target ∪ O
  map_source' := by
    intro x hx
    by_cases hxs : x ∈ e.source
    · simp only [hxs, if_true]
      exact Or.inl (e.map_source hxs)
    · simp only [hxs, if_false]
      exact Or.inr (hx.resolve_left hxs)
  map_target' := by
    intro y hy
    by_cases hys : y ∈ e.target
    · simp only [hys, if_true]
      exact Or.inl (e.map_target hys)
    · simp only [hys, if_false]
      exact Or.inr (hy.resolve_left hys)
  left_inv' := by
    intro x hx
    by_cases hxs : x ∈ e.source
    · simp only [hxs, if_true, e.map_source hxs, e.left_inv hxs]
    · simp only [hxs, if_false]
      by_cases hxt : x ∈ e.target
      · simp only [hxt, if_true]
        exact h' x ⟨hxt, hx.resolve_left hxs⟩
      · simp only [hxt, if_false]
  right_inv' := by
    intro y hy
    by_cases hys : y ∈ e.target
    · simp only [hys, if_true, e.map_target hys, e.right_inv hys]
    · simp only [hys, if_false]
      by_cases hyt : y ∈ e.source
      · simp only [hyt, if_true]
        exact h y ⟨hyt, hy.resolve_left hys⟩
      · simp only [hyt, if_false]
  open_source := e.open_source.union hO
  open_target := e.open_target.union hO
  continuousOn_toFun := by
    refine ContinuousOn.union_of_isOpen ?_ ?_ e.open_source hO
    · exact e.continuousOn.congr fun x hx => by simp only [hx, if_true]
    · refine continuousOn_id.congr fun x hx => ?_
      by_cases hxs : x ∈ e.source
      · simp only [hxs, if_true, id]
        exact h x ⟨hxs, hx⟩
      · simp only [hxs, if_false, id]
  continuousOn_invFun := by
    refine ContinuousOn.union_of_isOpen ?_ ?_ e.open_target hO
    · exact e.continuousOn_symm.congr fun x hx => by simp only [hx, if_true]
    · refine continuousOn_id.congr fun y hy => ?_
      by_cases hys : y ∈ e.target
      · simp only [hys, if_true, id]
        exact h' y ⟨hys, hy⟩
      · simp only [hys, if_false, id]

variable (e : OpenPartialHomeomorph X X) (O : Set X) (hO : IsOpen O)
  (h : ∀ x ∈ e.source ∩ O, e x = x) (h' : ∀ y ∈ e.target ∩ O, e.symm y = y)

/-- The source of the glued map. -/
@[simp]
theorem glueId_source : (glueId e O hO h h').source = e.source ∪ O := rfl

/-- The target of the glued map. -/
@[simp]
theorem glueId_target : (glueId e O hO h h').target = e.target ∪ O := rfl

open Classical in
/-- On the source of `e` the glued map is `e`. -/
theorem glueId_apply_of_mem_source {x : X} (hx : x ∈ e.source) : glueId e O hO h h' x = e x := by
  show (if x ∈ e.source then e x else x) = e x
  simp only [hx, if_true]

open Classical in
/-- On the open set `O` the glued map is the identity. -/
theorem glueId_apply_of_mem {x : X} (hx : x ∈ O) : glueId e O hO h h' x = x := by
  show (if x ∈ e.source then e x else x) = x
  by_cases hxs : x ∈ e.source
  · simp only [hxs, if_true]
    exact h x ⟨hxs, hx⟩
  · simp only [hxs, if_false]

open Classical in
/-- On the target of `e` the inverse of the glued map is the inverse of `e`. -/
theorem glueId_symm_apply_of_mem_target {y : X} (hy : y ∈ e.target) :
    (glueId e O hO h h').symm y = e.symm y := by
  show (if y ∈ e.target then e.symm y else y) = e.symm y
  simp only [hy, if_true]

/-- Extension by the identity: an open partial homeomorphism `e` of `X` which maps a closed set
`K`, contained in its source and in its target, into itself and is the identity on the rest of its
source extends to a homeomorphism of `X` which is the identity off `K`. -/
theorem exists_homeomorph_of_eq_id_off (e : OpenPartialHomeomorph X X) {K : Set X}
    (hK : IsClosed K) (hKs : K ⊆ e.source) (hKt : K ⊆ e.target) (hmaps : MapsTo e K K)
    (hid : ∀ x ∈ e.source, x ∉ K → e x = x) :
    ∃ σ : X ≃ₜ X, (∀ x ∈ e.source, σ x = e x) ∧ (∀ x, x ∉ K → σ x = x) ∧
      (∀ y ∈ e.target, σ.symm y = e.symm y) := by
  have h1 : ∀ x ∈ e.source ∩ Kᶜ, e x = x := fun x hx => hid x hx.1 hx.2
  have h2 : ∀ y ∈ e.target ∩ Kᶜ, e.symm y = y := by
    rintro y ⟨hyt, hyK⟩
    have hxs : e.symm y ∈ e.source := e.map_target hyt
    by_cases hxK : e.symm y ∈ K
    · exact absurd (by simpa [e.right_inv hyt] using hmaps hxK) hyK
    · have := hid _ hxs hxK
      rw [e.right_inv hyt] at this
      exact this.symm
  let g := glueId e Kᶜ hK.isOpen_compl h1 h2
  have hs : g.source = univ := by
    rw [glueId_source]
    exact eq_univ_of_forall fun x => (em (x ∈ K)).elim (fun hx => Or.inl (hKs hx)) Or.inr
  have ht : g.target = univ := by
    rw [glueId_target]
    exact eq_univ_of_forall fun x => (em (x ∈ K)).elim (fun hx => Or.inl (hKt hx)) Or.inr
  refine ⟨g.toHomeomorphOfSourceEqUnivTargetEqUniv hs ht, fun x hx => ?_, fun x hx => ?_,
    fun y hy => ?_⟩
  · exact glueId_apply_of_mem_source e _ hK.isOpen_compl h1 h2 hx
  · exact glueId_apply_of_mem e _ hK.isOpen_compl h1 h2 hx
  · exact glueId_symm_apply_of_mem_target e _ hK.isOpen_compl h1 h2 hy

end Glue

end Schoenflies
