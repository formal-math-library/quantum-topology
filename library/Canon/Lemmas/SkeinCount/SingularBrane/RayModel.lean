/-
The chains of the rays of a vector field near a zero, in coordinates.
-/
import Canon.Lemmas.AlgebraicTopology.LocallyFiniteChains
import Canon.Lemmas.Manifold.AntipodalCycle
import Mathlib.LinearAlgebra.Ray

/-!
# The rays over a neighbourhood of a zero

Near a transverse zero of a vector field the components `y` of the field are coordinates of the
manifold, so tangent vectors are pairs of vectors, and those on the ray through the field are pairs
on one ray.  The vectors `c y` and `-c y`, with a positive function `c`, form two chains.  In odd
dimension their sum bounds, up to tangent vectors that are not zero, the sum of a chain of vectors
on the rays through the field and a chain of vectors on the opposite rays.

## Main results

* `SkeinsOnBranes.exists_rayModel`: the two chains.
-/

open AlgebraicTopology Set Module
open scoped unitInterval

noncomputable section

namespace SkeinsOnBranes

variable {A V : Type} [TopologicalSpace A] [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}

/-- The homotopy which moves the base points of the vectors `c y` to the origin. -/
private def rayHomotopy (y : C(A, V)) (c : C(A, ℝ)) : C(I × A, V × V) :=
  ⟨fun p => ((1 - p.1 : ℝ) • y p.2, c p.2 • y p.2), by fun_prop⟩

private theorem boundary_prism (y : C(A, V)) {c : C(A, ℝ)} (hc : ∀ a, c a ≠ 0)
    {b : singularChain A (d + 1)}
    (hb : succBoundary A d b ∈ singularChainsIn A {a | y a ≠ 0} d) :
    succBoundary (V × V) (d + 1) (prismOperator (rayHomotopy y c) (d + 1) b) -
      (singularChainPush (d + 1) ((ContinuousMap.const A 0).prodMk (c • y)) b -
        singularChainPush (d + 1) (y.prodMk (c • y)) b) ∈
      singularChainsIn (V × V) {p | p.2 ≠ 0} (d + 1) := by
  have h1 : homotopySlice (rayHomotopy y c) 1 = (ContinuousMap.const A 0).prodMk (c • y) := by
    ext a <;> simp [homotopySlice, rayHomotopy]
  have h0 : homotopySlice (rayHomotopy y c) 0 = y.prodMk (c • y) := by
    ext a <;> simp [homotopySlice, rayHomotopy]
  have h : succBoundary (V × V) (d + 1) (prismOperator (rayHomotopy y c) (d + 1) b) = _ :=
    singularChainBoundary_prismOperator_succ (rayHomotopy y c) d b
  rw [h, h0, h1, sub_sub_cancel_left]
  exact Submodule.neg_mem _ (prismOperator_mem_singularChainsIn _ d
    (fun a ha t => smul_ne_zero (hc a) ha) hb)

/-- **The chains of the rays near a zero.**  Let `b` be a chain in a space with a map `y` to a
vector space of odd dimension, the degree of `b`, whose boundary misses the zeros of `y`, and let
`c` be a positive function.  The images of `b` under `(y, c y)` and `(y, -c y)` have sum the
boundary of a chain of pairs on one ray and a chain of pairs on opposite rays, up to pairs `(v, w)`
with `w ≠ 0`. -/
theorem exists_rayModel [FiniteDimensional ℝ V] (hV : finrank ℝ V = d + 1) (hd : Even d)
    (y : C(A, V)) {c : C(A, ℝ)} (hc : ∀ a, 0 < c a) {b : singularChain A (d + 1)}
    (hb : succBoundary A d b ∈ singularChainsIn A {a | y a ≠ 0} d) :
    ∃ e₁ e₂ : singularChain (V × V) (d + 2),
      e₁ ∈ singularChainsIn (V × V) {p | SameRay ℝ p.1 p.2} (d + 2) ∧
      e₂ ∈ singularChainsIn (V × V) {p | SameRay ℝ p.1 (-p.2)} (d + 2) ∧
      succBoundary (V × V) (d + 1) e₁ ∈
        singularChainsIn (V × V) {p | p.1 = 0 ∨ p.2 ≠ 0} (d + 1) ∧
      succBoundary (V × V) (d + 1) e₂ ∈
        singularChainsIn (V × V) {p | p.1 = 0 ∨ p.2 ≠ 0} (d + 1) ∧
      succBoundary (V × V) (d + 1) (e₁ + e₂) -
        (singularChainPush (d + 1) (y.prodMk (c • y)) b +
          singularChainPush (d + 1) (y.prodMk (-c • y)) b) ∈
        singularChainsIn (V × V) {p | p.2 ≠ 0} (d + 1) := by
  let N : C(V, V) := ⟨fun v => -v, continuous_neg⟩
  let j : C(V, V × V) := (ContinuousMap.const V 0).prodMk (ContinuousMap.id V)
  let S : Set (V × V) := {p | p.1 = 0 ∨ p.2 ≠ 0}
  have hpush {B W : Type} [TopologicalSpace B] [TopologicalSpace W] {k : ℕ} (f : C(B, W))
      {T : Set W} (h : ∀ a, f a ∈ T) (z : singularChain B k) :
      singularChainPush k f z ∈ singularChainsIn W T k :=
    singularChainPush_mem_singularChainsIn k f (S := univ) (fun a _ => h a)
      ((mem_singularChainsIn_iff _).2 fun _ _ _ => trivial)
  have hS : {p : V × V | p.2 ≠ 0} ⊆ S := fun p hp => .inr hp
  have hray {c : C(A, ℝ)} (hc : ∀ a, c a ≠ 0) :
      succBoundary (V × V) (d + 1) (prismOperator (rayHomotopy y c) (d + 1) b) ∈
        singularChainsIn (V × V) S (d + 1) := by
    have h := Submodule.add_mem _ (singularChainsIn_mono hS _ (boundary_prism y hc hb))
      (Submodule.sub_mem _ (hpush ((ContinuousMap.const A 0).prodMk (c • y)) (T := S)
        (fun a => .inl rfl) b) (hpush (y.prodMk (c • y)) (T := S) (fun a => by
          by_cases h : y a = 0
          · exact .inl h
          · exact .inr (smul_ne_zero (hc a) h)) b))
    rwa [sub_add_cancel] at h
  have h₁ := boundary_prism y (fun a => (hc a).ne') hb
  have h₂ := boundary_prism y (c := -c) (fun a => neg_ne_zero.2 (hc a).ne') hb
  have hcy : singularChainBoundary V (d + 1) (singularChainPush (d + 1) (c • y) b) ∈
      singularChainsIn V {0}ᶜ d := by
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn d _ (fun a ha => smul_ne_zero (hc a).ne' ha) hb
  obtain ⟨w, u, hu, hw⟩ := Manifold.homologousRel_add_push_neg hV hd hcy
  have hprism {c : C(A, ℝ)} {T : Set (V × V)}
      (h : ∀ a (t : I), ((1 - t : ℝ) • y a, c a • y a) ∈ T) :
      prismOperator (rayHomotopy y c) (d + 1) b ∈ singularChainsIn (V × V) T (d + 2) :=
    prismOperator_mem_singularChainsIn _ _ (S := univ) (fun a _ t => h a t)
      ((mem_singularChainsIn_iff _).2 fun _ _ _ => trivial)
  refine ⟨-prismOperator (rayHomotopy y c) (d + 1) b - singularChainPush (d + 2) j w,
    -prismOperator (rayHomotopy y (-c)) (d + 1) b, ?_, ?_, ?_, ?_, ?_⟩
  · refine Submodule.sub_mem _ (Submodule.neg_mem _ (hprism fun a t => ?_))
      (hpush j (fun v => SameRay.zero_left v) w)
    exact ((SameRay.refl (y a)).nonneg_smul_left (sub_nonneg.2 t.2.2)).nonneg_smul_right (hc a).le
  · refine Submodule.neg_mem _ (hprism fun a t => ?_)
    change SameRay ℝ ((1 - t : ℝ) • y a) (-(-c a • y a))
    rw [neg_smul, neg_neg]
    exact ((SameRay.refl (y a)).nonneg_smul_left (sub_nonneg.2 t.2.2)).nonneg_smul_right (hc a).le
  · rw [map_sub, map_neg]
    refine Submodule.sub_mem _ (Submodule.neg_mem _ (hray fun a => (hc a).ne')) ?_
    exact succBoundary_mem (hpush j (fun a => .inl rfl) w)
  · rw [map_neg]
    exact Submodule.neg_mem _ (hray fun a => neg_ne_zero.2 (hc a).ne')
  · have hju : singularChainPush (d + 1) j u ∈ singularChainsIn (V × V) {p | p.2 ≠ 0} (d + 1) :=
      singularChainPush_mem_singularChainsIn _ j (fun v hv => hv) hu
    have hjw : succBoundary (V × V) (d + 1) (singularChainPush (d + 2) j w) = _ :=
      (singularChainBoundary_singularChainPush (d + 2) j w).trans
        (congrArg (singularChainPush (d + 1) j) hw)
    have e₁ : singularChainPush (d + 1) ((ContinuousMap.const A 0).prodMk (c • y)) b =
        singularChainPush (d + 1) j (singularChainPush (d + 1) (c • y) b) := by
      rw [← singularChainPush_comp]
      rfl
    have e₂ : singularChainPush (d + 1) ((ContinuousMap.const A 0).prodMk (-c • y)) b =
        singularChainPush (d + 1) j (singularChainPush (d + 1) N
          (singularChainPush (d + 1) (c • y) b)) := by
      rw [← singularChainPush_comp, ← singularChainPush_comp]
      congr 2
      ext a <;> simp [j, N]
    rw [e₁] at h₁
    rw [e₂] at h₂
    convert Submodule.sub_mem _ hju (Submodule.add_mem _ h₁ h₂) using 1
    rw [map_add, map_sub, map_neg, map_neg, hjw, map_sub, map_sub, map_add, map_zero]
    abel

end SkeinsOnBranes
