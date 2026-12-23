import Canon.Lemmas.Manifold.QuotientManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Gluing manifolds along surjective local homeomorphisms

Let `q : M → Y` be a surjective local homeomorphism from a `C^n` manifold `M` onto a topological
space `Y`. Mathlib's `IsLocalHomeomorph.chartedSpace` pushes the charts of `M` forward to `Y`,
and `Canon.Lemmas.Manifold.QuotientManifold` shows that `Y` is then a `C^n` manifold and `q` a
`C^n` local diffeomorphism as soon as the identifications made by `q` are `C^n`. This file names
that hypothesis (`Manifold.HasContMDiffTransitions`) and adds what is needed to glue manifolds
along open subsets: take for `M` a disjoint union of pieces and for `q` the map to the glued
space, each piece being openly embedded.

## Main results

* `Manifold.isManifold_chartedSpace`, `Manifold.isLocalDiffeomorph_chartedSpace`: the
  pushed-forward structure is a `C^n` manifold and `q` is a `C^n` local diffeomorphism.
* `Manifold.isLocalHomeomorph_sumElim`, `Manifold.hasContMDiffTransitions_sumElim`: the
  hypotheses for a map out of a disjoint union, piece by piece.
* `IsLocalDiffeomorph.contMDiff_comp_iff`: a map out of the target of a surjective local
  diffeomorphism `q` is `C^n` if and only if its composite with `q` is.
* `IsLocalDiffeomorph.contMDiff_comp_iff_left`: a continuous map into the source of a local
  diffeomorphism `g` is `C^n` if and only if its composite with `g` is.
* `IsLocalDiffeomorph.image_boundary`: a surjective local diffeomorphism carries the boundary
  onto the boundary.
* `Manifold.contMDiff_id_of_isLocalDiffeomorph`: two manifold structures on `Y` for which `q` is
  a surjective local diffeomorphism are diffeomorphic by the identity, so the glued structure
  does not depend on the choices made in its construction.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

universe u v w x

namespace Manifold

variable {𝕜 E H : Type u} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : WithTop ℕ∞}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M]

section Transitions

variable {Y : Type w} [TopologicalSpace Y] {q : M → Y}

/-- The map `q : M → Y` has `C^n` transition maps: whenever `q x = q y`, some map `φ : M → M`
that is `C^n` at `x` sends `x` to `y` and satisfies `q (φ z) = q z` for all `z` near `x`.
For a local homeomorphism `q` the germ of such a `φ` at `x` is unique; the condition says that
the identifications made by `q` are `C^n`. -/
def HasContMDiffTransitions (I : ModelWithCorners 𝕜 E H) (n : WithTop ℕ∞) (q : M → Y) : Prop :=
  ∀ x y : M, q x = q y →
    ∃ φ : M → M, ContMDiffAt I I n φ x ∧ φ x = y ∧ ∀ᶠ z in 𝓝 x, q (φ z) = q z

omit [TopologicalSpace Y] in
/-- An injective map has `C^n` transition maps: the only transition is the identity. -/
theorem hasContMDiffTransitions_of_injective (hq : Injective q) :
    HasContMDiffTransitions I n q := fun _ _ h =>
  ⟨id, contMDiffAt_id, hq h, Eventually.of_forall fun _ => rfl⟩

variable [IsManifold I n M] (hq : IsLocalHomeomorph q) (hsurj : Surjective q)

/-- **Pushforward of a manifold structure.** If `q : M → Y` is a surjective local homeomorphism
from a `C^n` manifold and the transition maps of `q` are `C^n`, then the charted space structure
`IsLocalHomeomorph.chartedSpace` on `Y` is a `C^n` manifold structure. -/
theorem isManifold_chartedSpace (h : HasContMDiffTransitions I n q) :
    @IsManifold 𝕜 _ E _ _ H _ I n Y _ (hq.chartedSpace hsurj) :=
  hq.isManifold_chartedSpaceOfRightInverse _ h

/-- If `q : M → Y` is a surjective local homeomorphism from a `C^n` manifold with `C^n`
transition maps, then `q` is a `C^n` local diffeomorphism onto `Y` with the pushed-forward
structure `IsLocalHomeomorph.chartedSpace`. -/
theorem isLocalDiffeomorph_chartedSpace (h : HasContMDiffTransitions I n q) :
    @IsLocalDiffeomorph 𝕜 _ E _ _ E _ _ H _ H _ I I M _ _ Y _ (hq.chartedSpace hsurj) n q :=
  @IsLocalHomeomorph.isLocalDiffeomorph_of_chartedSpaceOfRightInverse 𝕜 _ E _ _ H _ I n M _ _ _
    Y _ (hq.chartedSpace hsurj) q hq _ hsurj.hasRightInverse.choose_spec rfl h

end Transitions

section LocalDiffeomorph

variable {E' H' E'' H'' : Type u} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [TopologicalSpace H'']
  {J : ModelWithCorners 𝕜 E' H'} {K : ModelWithCorners 𝕜 E'' H''}
  {N : Type w} [TopologicalSpace N] [ChartedSpace H' N]
  {P : Type x} [TopologicalSpace P] [ChartedSpace H'' P]

/-- Precomposition with a local diffeomorphism does not change smoothness: if `q` is a `C^n`
local diffeomorphism at `x`, then `f ∘ q` is `C^n` at `x` if and only if `f` is `C^n` at `q x`. -/
theorem _root_.IsLocalDiffeomorphAt.contMDiffAt_comp_iff {q : M → N} {x : M}
    (hq : IsLocalDiffeomorphAt I J n q x) {f : N → P} :
    ContMDiffAt I K n (f ∘ q) x ↔ ContMDiffAt J K n f (q x) := by
  refine ⟨fun h => ?_, fun h => h.comp x hq.contMDiffAt⟩
  have h2 : hq.localInverse (q x) = x := hq.localInverse_left_inv hq.localInverse_mem_target
  have h3 : ContMDiffAt J K n ((f ∘ q) ∘ hq.localInverse) (q x) :=
    ContMDiffAt.comp (q x) (by rw [h2]; exact h) hq.localInverse_contMDiffAt
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hq.localInverse_eventuallyEq_right] with y hy
  have hy' : q (hq.localInverse y) = y := hy
  rw [comp_apply, comp_apply, hy']

/-- A map out of the target of a surjective `C^n` local diffeomorphism `q` is `C^n` if and only
if its composite with `q` is. -/
theorem _root_.IsLocalDiffeomorph.contMDiff_comp_iff {q : M → N}
    (hq : IsLocalDiffeomorph I J n q) (hsurj : Surjective q) {f : N → P} :
    ContMDiff I K n (f ∘ q) ↔ ContMDiff J K n f := by
  refine ⟨fun h y => ?_, fun h => h.comp hq.contMDiff⟩
  obtain ⟨x, rfl⟩ := hsurj y
  exact (hq x).contMDiffAt_comp_iff.1 (h x)

/-- Postcomposition with a local diffeomorphism does not change smoothness of a continuous map:
if `g` is a `C^n` local diffeomorphism at `f x` and `f` is continuous at `x`, then `g ∘ f` is
`C^n` at `x` if and only if `f` is. -/
theorem _root_.IsLocalDiffeomorphAt.contMDiffAt_comp_iff_left {g : N → P} {f : M → N} {x : M}
    (hg : IsLocalDiffeomorphAt J K n g (f x)) (hf : ContinuousAt f x) :
    ContMDiffAt I K n (g ∘ f) x ↔ ContMDiffAt I J n f x := by
  refine ⟨fun h => ?_, fun h => hg.contMDiffAt.comp x h⟩
  have h2 : ContMDiffAt I J n (hg.localInverse ∘ (g ∘ f)) x :=
    ContMDiffAt.comp x hg.localInverse_contMDiffAt h
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hf.eventually hg.localInverse_eventuallyEq_left] with z hz
  exact hz.symm

/-- A continuous map into the source of a `C^n` local diffeomorphism `g` is `C^n` if and only
if its composite with `g` is. -/
theorem _root_.IsLocalDiffeomorph.contMDiff_comp_iff_left {g : N → P}
    (hg : IsLocalDiffeomorph J K n g) {f : M → N} (hf : Continuous f) :
    ContMDiff I K n (g ∘ f) ↔ ContMDiff I J n f :=
  forall_congr' fun x => (hg (f x)).contMDiffAt_comp_iff_left hf.continuousAt

/-- A surjective local diffeomorphism of class `C^n`, `n ≠ 0`, carries the boundary of its
source onto the boundary of its target. -/
theorem _root_.IsLocalDiffeomorph.image_boundary {q : M → N} (hq : IsLocalDiffeomorph I J n q)
    (hn : n ≠ 0) (hsurj : Surjective q) : q '' I.boundary M = J.boundary N := by
  rw [← IsLocalDiffeomorph.preimage_boundary hn hq, image_preimage_eq _ hsurj]

end LocalDiffeomorph

section Uniqueness

variable {Y : Type w} [TopologicalSpace Y] {q : M → Y}

/-- **Uniqueness of the pushed-forward structure.** If `q : M → Y` is a surjective `C^n` local
diffeomorphism for two charted space structures `c` and `c'` on `Y`, then the identity of `Y` is
`C^n` from `c` to `c'`. Applied twice, the two structures are diffeomorphic by the identity. -/
theorem contMDiff_id_of_isLocalDiffeomorph (c c' : ChartedSpace H Y)
    (hq : @IsLocalDiffeomorph 𝕜 _ E _ _ E _ _ H _ H _ I I M _ _ Y _ c n q)
    (hq' : @IsLocalDiffeomorph 𝕜 _ E _ _ E _ _ H _ H _ I I M _ _ Y _ c' n q)
    (hsurj : Surjective q) :
    @ContMDiff 𝕜 _ E _ _ H _ I Y _ c E _ _ H _ I Y _ c' n id :=
  (@IsLocalDiffeomorph.contMDiff_comp_iff 𝕜 E H _ _ _ _ I n M _ _ E H E H _ _ _ _ _ _ I I
    Y _ c Y _ c' q hq hsurj id).1
    (@IsLocalDiffeomorph.contMDiff 𝕜 _ E _ _ E _ _ H _ H _ I I M _ _ Y _ c' n q hq')

end Uniqueness

section Sum

variable {M' : Type w} [TopologicalSpace M'] [ChartedSpace H M']
  {Y : Type x} [TopologicalSpace Y] {j₁ : M → Y} {j₂ : M' → Y}

variable {E' H' : Type u} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} {N : Type x} [TopologicalSpace N] [ChartedSpace H' N]

/-- A map out of a disjoint union of manifolds is `C^n` at a point of the left summand if and
only if its restriction to the left summand is. -/
theorem contMDiffAt_sum_inl_iff {F : M ⊕ M' → N} {a : M} :
    ContMDiffAt I J n F (Sum.inl a) ↔ ContMDiffAt I J n (F ∘ Sum.inl) a :=
  ((isLocalDiffeomorphAt_inl a).contMDiffAt_comp_iff).symm

/-- A map out of a disjoint union of manifolds is `C^n` at a point of the right summand if and
only if its restriction to the right summand is. -/
theorem contMDiffAt_sum_inr_iff {F : M ⊕ M' → N} {b : M'} :
    ContMDiffAt I J n F (Sum.inr b) ↔ ContMDiffAt I J n (F ∘ Sum.inr) b :=
  ((isLocalDiffeomorphAt_inr b).contMDiffAt_comp_iff).symm

omit [ChartedSpace H M] [ChartedSpace H M'] in
/-- The map out of a disjoint union induced by two local homeomorphisms is a local
homeomorphism. In particular this holds for two open embeddings. -/
theorem isLocalHomeomorph_sumElim (h₁ : IsLocalHomeomorph j₁) (h₂ : IsLocalHomeomorph j₂) :
    IsLocalHomeomorph (Sum.elim j₁ j₂) := by
  refine IsLocalHomeomorph.mk _ ?_
  rintro (a | b)
  · obtain ⟨e, ha, he⟩ := h₁ a
    have : Nonempty Y := ⟨j₁ a⟩
    refine ⟨e.lift_openEmbedding IsOpenEmbedding.inl, mem_image_of_mem _ ha, ?_⟩
    rintro _ ⟨a', -, rfl⟩
    rw [e.lift_openEmbedding_apply, Sum.elim_inl, he]
  · obtain ⟨e, hb, he⟩ := h₂ b
    have : Nonempty Y := ⟨j₂ b⟩
    refine ⟨e.lift_openEmbedding IsOpenEmbedding.inr, mem_image_of_mem _ hb, ?_⟩
    rintro _ ⟨b', -, rfl⟩
    rw [e.lift_openEmbedding_apply, Sum.elim_inr, he]

omit [TopologicalSpace Y] in
/-- Transition maps of a map out of a disjoint union: `Sum.elim j₁ j₂` has `C^n` transition maps
if `j₁` and `j₂` have, and the identifications between the two summands are `C^n` in both
directions. -/
theorem hasContMDiffTransitions_sumElim (h₁ : HasContMDiffTransitions I n j₁)
    (h₂ : HasContMDiffTransitions I n j₂)
    (h₁₂ : ∀ a b, j₁ a = j₂ b →
      ∃ φ : M → M', ContMDiffAt I I n φ a ∧ φ a = b ∧ ∀ᶠ z in 𝓝 a, j₂ (φ z) = j₁ z)
    (h₂₁ : ∀ b a, j₂ b = j₁ a →
      ∃ φ : M' → M, ContMDiffAt I I n φ b ∧ φ b = a ∧ ∀ᶠ z in 𝓝 b, j₁ (φ z) = j₂ z) :
    HasContMDiffTransitions I n (Sum.elim j₁ j₂) := by
  rintro (a | b) (a' | b') hab
  · obtain ⟨φ, hφ, hφa, hφq⟩ := h₁ a a' hab
    refine ⟨Sum.map φ id, contMDiffAt_sum_inl_iff.2 ?_, by simp [hφa], ?_⟩
    · exact (ContMDiff.inl.contMDiffAt (x := φ a)).comp a hφ
    · rw [← IsOpenEmbedding.inl.map_nhds_eq, eventually_map]
      filter_upwards [hφq] with z hz using by simpa using hz
  · obtain ⟨φ, hφ, hφa, hφq⟩ := h₁₂ a b' hab
    refine ⟨Sum.elim (Sum.inr ∘ φ) Sum.inr, contMDiffAt_sum_inl_iff.2 ?_, by simp [hφa], ?_⟩
    · exact (ContMDiff.inr.contMDiffAt (x := φ a)).comp a hφ
    · rw [← IsOpenEmbedding.inl.map_nhds_eq, eventually_map]
      filter_upwards [hφq] with z hz using by simpa using hz
  · obtain ⟨φ, hφ, hφb, hφq⟩ := h₂₁ b a' hab
    refine ⟨Sum.elim Sum.inl (Sum.inl ∘ φ), contMDiffAt_sum_inr_iff.2 ?_, by simp [hφb], ?_⟩
    · exact (ContMDiff.inl.contMDiffAt (x := φ b)).comp b hφ
    · rw [← IsOpenEmbedding.inr.map_nhds_eq, eventually_map]
      filter_upwards [hφq] with z hz using by simpa using hz
  · obtain ⟨φ, hφ, hφb, hφq⟩ := h₂ b b' hab
    refine ⟨Sum.map id φ, contMDiffAt_sum_inr_iff.2 ?_, by simp [hφb], ?_⟩
    · exact (ContMDiff.inr.contMDiffAt (x := φ b)).comp b hφ
    · rw [← IsOpenEmbedding.inr.map_nhds_eq, eventually_map]
      filter_upwards [hφq] with z hz using by simpa using hz

end Sum

end Manifold
