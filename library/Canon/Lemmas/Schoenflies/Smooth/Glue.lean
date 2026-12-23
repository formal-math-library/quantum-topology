/-
Smoothness of conjugated and glued open partial homeomorphisms of a normed space.
-/
import Canon.Lemmas.Schoenflies.PartialGlue
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Smooth open partial homeomorphisms: conjugation and gluing

The constructions of `Canon.Lemmas.Schoenflies.PartialGlue` keep smoothness.  An open partial
homeomorphism of a real normed space is called smooth both ways when it is smooth at every point
of its source and its inverse is smooth at every point of its target.

* `Schoenflies.IsSmoothPartial e`: the predicate.
* `Schoenflies.IsSmoothPartial.trans`, `Schoenflies.IsSmoothPartial.symm`,
  `Schoenflies.IsSmoothPartial.conjHomeo`, `Schoenflies.IsSmoothPartial.glueId`: compositions,
  inverses, conjugates by diffeomorphisms and gluings with the identity are smooth both ways.
* `Schoenflies.exists_diffeo_of_eq_id_off`: extension by the identity to a diffeomorphism.
-/

open Set Topology
open scoped ContDiff

namespace Schoenflies

section GlueSymm

variable {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X X) (O : Set X)
  (hO : IsOpen O) (h : ∀ x ∈ e.source ∩ O, e x = x) (h' : ∀ y ∈ e.target ∩ O, e.symm y = y)

open Classical in
/-- On the open set `O` the inverse of the glued map is the identity. -/
theorem glueId_symm_apply_of_mem {y : X} (hy : y ∈ O) : (glueId e O hO h h').symm y = y := by
  show (if y ∈ e.target then e.symm y else y) = y
  by_cases hyt : y ∈ e.target
  · simp only [hyt, if_true]
    exact h' y ⟨hyt, hy⟩
  · simp only [hyt, if_false]

end GlueSymm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An open partial homeomorphism of a real normed space is smooth both ways: it is smooth at
every point of its source and its inverse is smooth at every point of its target. -/
def IsSmoothPartial (e : OpenPartialHomeomorph E E) : Prop :=
  (∀ x ∈ e.source, ContDiffAt ℝ ∞ e x) ∧ ∀ y ∈ e.target, ContDiffAt ℝ ∞ e.symm y

/-- The inverse of an open partial homeomorphism which is smooth both ways is smooth both
ways. -/
theorem IsSmoothPartial.symm {e : OpenPartialHomeomorph E E} (h : IsSmoothPartial e) :
    IsSmoothPartial e.symm :=
  ⟨fun x hx => h.2 x hx, fun y hy => h.1 y hy⟩

/-- The composition of two open partial homeomorphisms which are smooth both ways is smooth both
ways. -/
theorem IsSmoothPartial.trans {e e' : OpenPartialHomeomorph E E} (h : IsSmoothPartial e)
    (h' : IsSmoothPartial e') : IsSmoothPartial (e.trans e') := by
  constructor
  · intro x hx
    rw [OpenPartialHomeomorph.trans_source] at hx
    have hc : ContDiffAt ℝ ∞ (e' ∘ e) x := ContDiffAt.comp x (h'.1 (e x) hx.2) (h.1 x hx.1)
    exact hc
  · intro y hy
    rw [OpenPartialHomeomorph.trans_target] at hy
    have hc : ContDiffAt ℝ ∞ (e.symm ∘ e'.symm) y :=
      ContDiffAt.comp y (h.2 (e'.symm y) hy.2) (h'.2 y hy.1)
    exact hc

/-- A homeomorphism of a normed space which is smooth with smooth inverse is, as an open partial
homeomorphism, smooth both ways. -/
theorem isSmoothPartial_of_contDiff (f : E ≃ₜ E) (hf : ContDiff ℝ ∞ f)
    (hf' : ContDiff ℝ ∞ f.symm) : IsSmoothPartial f.toOpenPartialHomeomorph :=
  ⟨fun _ _ => hf.contDiffAt, fun _ _ => hf'.contDiffAt⟩

/-- The conjugate of a diffeomorphism by an open partial homeomorphism which is smooth both ways
is smooth both ways. -/
theorem IsSmoothPartial.conjHomeo {e : OpenPartialHomeomorph E E} (h : IsSmoothPartial e)
    {f : E ≃ₜ E} (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f.symm) :
    IsSmoothPartial (conjHomeo e f) :=
  (h.trans (isSmoothPartial_of_contDiff f hf hf')).trans h.symm

/-- Gluing an open partial homeomorphism which is smooth both ways with the identity of an open
set gives an open partial homeomorphism which is smooth both ways. -/
theorem IsSmoothPartial.glueId {e : OpenPartialHomeomorph E E} (he : IsSmoothPartial e)
    (O : Set E) (hO : IsOpen O) (h : ∀ x ∈ e.source ∩ O, e x = x)
    (h' : ∀ y ∈ e.target ∩ O, e.symm y = y) :
    IsSmoothPartial (Schoenflies.glueId e O hO h h') := by
  constructor
  · intro x hx
    rw [glueId_source] at hx
    by_cases hxs : x ∈ e.source
    · have hev : ∀ᶠ z in 𝓝 x, Schoenflies.glueId e O hO h h' z = e z := by
        filter_upwards [e.open_source.mem_nhds hxs] with z hz
        exact glueId_apply_of_mem_source e O hO h h' hz
      exact (he.1 x hxs).congr_of_eventuallyEq hev
    · have hxO : x ∈ O := hx.resolve_left hxs
      have hev : ∀ᶠ z in 𝓝 x, Schoenflies.glueId e O hO h h' z = id z := by
        filter_upwards [hO.mem_nhds hxO] with z hz
        exact glueId_apply_of_mem e O hO h h' hz
      exact contDiffAt_id.congr_of_eventuallyEq hev
  · intro y hy
    rw [glueId_target] at hy
    by_cases hyt : y ∈ e.target
    · have hev : ∀ᶠ z in 𝓝 y, (Schoenflies.glueId e O hO h h').symm z = e.symm z := by
        filter_upwards [e.open_target.mem_nhds hyt] with z hz
        exact glueId_symm_apply_of_mem_target e O hO h h' hz
      exact (he.2 y hyt).congr_of_eventuallyEq hev
    · have hyO : y ∈ O := hy.resolve_left hyt
      have hev : ∀ᶠ z in 𝓝 y, (Schoenflies.glueId e O hO h h').symm z = id z := by
        filter_upwards [hO.mem_nhds hyO] with z hz
        exact glueId_symm_apply_of_mem e O hO h h' hz
      exact contDiffAt_id.congr_of_eventuallyEq hev

/-- Extension by the identity to a diffeomorphism: an open partial homeomorphism `e` of a normed
space, smooth both ways, which maps a closed set `K`, contained in its source and in its target,
into itself and is the identity on the rest of its source extends to a homeomorphism of the space
which is smooth with smooth inverse and is the identity off `K`. -/
theorem exists_diffeo_of_eq_id_off (e : OpenPartialHomeomorph E E) (he : IsSmoothPartial e)
    {K : Set E} (hK : IsClosed K) (hKs : K ⊆ e.source) (hKt : K ⊆ e.target)
    (hmaps : MapsTo e K K) (hid : ∀ x ∈ e.source, x ∉ K → e x = x) :
    ∃ σ : E ≃ₜ E, ContDiff ℝ ∞ σ ∧ ContDiff ℝ ∞ σ.symm ∧ (∀ x ∈ e.source, σ x = e x) ∧
      (∀ x, x ∉ K → σ x = x) ∧ ∀ y ∈ e.target, σ.symm y = e.symm y := by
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
  have hg : IsSmoothPartial g := he.glueId Kᶜ hK.isOpen_compl h1 h2
  have hs : g.source = univ := by
    rw [glueId_source]
    exact eq_univ_of_forall fun x => (em (x ∈ K)).elim (fun hx => Or.inl (hKs hx)) Or.inr
  have ht : g.target = univ := by
    rw [glueId_target]
    exact eq_univ_of_forall fun x => (em (x ∈ K)).elim (fun hx => Or.inl (hKt hx)) Or.inr
  refine ⟨g.toHomeomorphOfSourceEqUnivTargetEqUniv hs ht, ?_, ?_, fun x hx => ?_, fun x hx => ?_,
    fun y hy => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    exact hg.1 x (by rw [hs]; exact mem_univ x)
  · rw [contDiff_iff_contDiffAt]
    intro y
    exact hg.2 y (by rw [ht]; exact mem_univ y)
  · exact glueId_apply_of_mem_source e _ hK.isOpen_compl h1 h2 hx
  · exact glueId_apply_of_mem e _ hK.isOpen_compl h1 h2 hx
  · exact glueId_symm_apply_of_mem_target e _ hK.isOpen_compl h1 h2 hy

end Schoenflies
