import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.UnitInterval

/-!
# Stratifications of the cube by local graphs

A function sending a point of `[0,1]ⁿ` to a dimension is a way to give a stratification: the
strata are the connected components of its level sets. Here they are required to be local graphs
over the last coordinates.
-/

open Set Topology Filter
open scoped ContDiff unitInterval

noncomputable section

namespace CategoryTheory

/-- The stratum through `p`: the component of `p` among the points of its dimension. -/
def dimStratum {n : ℕ} (dim : (Fin n → I) → ℕ) (p : Fin n → I) : Set (Fin n → I) :=
  connectedComponentIn {q | dim q = dim p} p

/-- `dim` stratifies the cube `[0,1]ⁿ` into smooth manifolds with finitely many strata, each
stratum meeting the closure of another lying in it and being of no larger dimension, every
`j`-stratum being locally a graph over the last `j` coordinates (which says that its projection to
them is regular) and meeting the boundary of the cube only inside `(0,1)ⁿ⁻ʲ × ∂([0,1]ʲ)`. -/
def IsGraphStratification {n : ℕ} (dim : (Fin n → I) → ℕ) : Prop :=
  (∀ p, dim p ≤ n) ∧
  ((range (dimStratum dim)).Finite) ∧
  (∀ p q, (dimStratum dim p ∩ closure (dimStratum dim q)).Nonempty →
    dim p ≤ dim q ∧ dimStratum dim p ⊆ closure (dimStratum dim q)) ∧
  (∀ p, ∃ f : (Fin n → ℝ) → Fin n → ℝ, ContDiff ℝ ∞ f ∧
    (∀ x y : Fin n → ℝ, (∀ i : Fin n, n - dim p ≤ i.val → x i = y i) → f x = f y) ∧
    ∀ᶠ q in 𝓝 p, (dim q = dim p ↔
      ∀ i : Fin n, i.val < n - dim p → (q i : ℝ) = f (fun l => (q l : ℝ)) i)) ∧
  (∀ p (i : Fin n), i.val < n - dim p → (p i : ℝ) ∈ Ioo (0 : ℝ) 1)

namespace IsGraphStratification

variable {n : ℕ} {dim : (Fin n → I) → ℕ}

/-- The five conditions give a stratification by local graphs. -/
theorem intro
    (dim_le : ∀ p, dim p ≤ n)
    (finite_strata : (range (dimStratum dim)).Finite)
    (frontier : ∀ p q, (dimStratum dim p ∩ closure (dimStratum dim q)).Nonempty →
    dim p ≤ dim q ∧ dimStratum dim p ⊆ closure (dimStratum dim q))
    (exists_graph : ∀ p, ∃ f : (Fin n → ℝ) → Fin n → ℝ, ContDiff ℝ ∞ f ∧
    (∀ x y : Fin n → ℝ, (∀ i : Fin n, n - dim p ≤ i.val → x i = y i) → f x = f y) ∧
    ∀ᶠ q in 𝓝 p, (dim q = dim p ↔
      ∀ i : Fin n, i.val < n - dim p → (q i : ℝ) = f (fun l => (q l : ℝ)) i))
    (boundary : ∀ p (i : Fin n), i.val < n - dim p → (p i : ℝ) ∈ Ioo (0 : ℝ) 1) :
    IsGraphStratification dim :=
  ⟨dim_le, finite_strata, frontier, exists_graph, boundary⟩

/-- No stratum has dimension above that of the cube. -/
theorem dim_le (H : IsGraphStratification dim) :
    ∀ p, dim p ≤ n :=
  H.1

/-- There are finitely many strata. -/
theorem finite_strata (H : IsGraphStratification dim) :
    (range (dimStratum dim)).Finite :=
  H.2.1

/-- A stratum meeting the closure of another lies in it and is of no larger dimension. -/
theorem frontier (H : IsGraphStratification dim) :
    ∀ p q, (dimStratum dim p ∩ closure (dimStratum dim q)).Nonempty →
    dim p ≤ dim q ∧ dimStratum dim p ⊆ closure (dimStratum dim q) :=
  H.2.2.1

/-- Each stratum is locally a graph over the last coordinates. -/
theorem exists_graph (H : IsGraphStratification dim) :
    ∀ p, ∃ f : (Fin n → ℝ) → Fin n → ℝ, ContDiff ℝ ∞ f ∧
    (∀ x y : Fin n → ℝ, (∀ i : Fin n, n - dim p ≤ i.val → x i = y i) → f x = f y) ∧
    ∀ᶠ q in 𝓝 p, (dim q = dim p ↔
      ∀ i : Fin n, i.val < n - dim p → (q i : ℝ) = f (fun l => (q l : ℝ)) i) :=
  H.2.2.2.1

/-- The first coordinates stay inside the open interval. -/
theorem boundary (H : IsGraphStratification dim) :
    ∀ p (i : Fin n), i.val < n - dim p → (p i : ℝ) ∈ Ioo (0 : ℝ) 1 :=
  H.2.2.2.2

/-- A point lies in its stratum. -/
theorem mem_dimStratum (p : Fin n → I) : p ∈ dimStratum dim p :=
  mem_connectedComponentIn (F := {q | dim q = dim p}) rfl

/-- The dimension is constant on a stratum. -/
theorem dim_eq_of_mem_dimStratum {p q : Fin n → I} (h : q ∈ dimStratum dim p) : dim q = dim p :=
  connectedComponentIn_subset {r | dim r = dim p} p h

/-- A stratum is the stratum of each of its points. -/
theorem dimStratum_eq_of_mem {p q : Fin n → I} (h : q ∈ dimStratum dim p) :
    dimStratum dim q = dimStratum dim p := by
  have h' := connectedComponentIn_eq h
  unfold dimStratum at h ⊢
  rw [dim_eq_of_mem_dimStratum h, ← h']

/-- Where the skeleta are closed, the dimension drops at limit points of a stratum. -/
theorem dim_le_of_nonempty (hc : ∀ j, IsClosed {r | dim r ≤ j}) {p q : Fin n → I}
    (h : (dimStratum dim p ∩ closure (dimStratum dim q)).Nonempty) : dim p ≤ dim q := by
  obtain ⟨z, hzp, hzq⟩ := h
  rw [← dim_eq_of_mem_dimStratum hzp]
  exact closure_minimal (fun r hr => (dim_eq_of_mem_dimStratum hr).le) (hc _) hzq

/-- The skeleta are closed, being finite unions of closures of strata. -/
theorem isClosed_skeleton (H : IsGraphStratification dim) (j : ℕ) :
    IsClosed {p | dim p ≤ j} := by
  have e : {p | dim p ≤ j} = ⋃ S ∈ dimStratum dim '' {q | dim q ≤ j}, closure S := by
    ext p
    simp only [mem_iUnion, mem_image, exists_prop]
    refine ⟨fun h => ⟨_, ⟨p, h, rfl⟩, subset_closure (mem_dimStratum p)⟩, ?_⟩
    rintro ⟨_, ⟨q, hq, rfl⟩, hp⟩
    exact (H.frontier p q ⟨p, mem_dimStratum p, hp⟩).1.trans hq
  rw [e]
  exact (H.finite_strata.subset (image_subset_range _ _)).isClosed_biUnion fun _ _ =>
    isClosed_closure

/-- The `0`-strata are isolated among themselves. -/
theorem eventually_eq_of_dim_eq_zero
    (hg : ∀ p, ∃ f : (Fin n → ℝ) → Fin n → ℝ, ContDiff ℝ ∞ f ∧
      (∀ x y : Fin n → ℝ, (∀ i : Fin n, n - dim p ≤ i.val → x i = y i) → f x = f y) ∧
      ∀ᶠ q in 𝓝 p, (dim q = dim p ↔
        ∀ i : Fin n, i.val < n - dim p → (q i : ℝ) = f (fun l => (q l : ℝ)) i))
    {p : Fin n → I} (hp : dim p = 0) : ∀ᶠ q in 𝓝 p, dim q = 0 → q = p := by
  obtain ⟨f, -, hf, he⟩ := hg p
  rw [hp] at hf he
  have hpp := he.self_of_nhds.1 hp
  filter_upwards [he] with q hq h0
  funext i
  refine Subtype.ext ?_
  rw [hq.1 h0 i (by omega), hpp i (by omega), hf _ _ (fun l hl => absurd hl (by omega))]

/-- A stratum is closed among the points of its dimension. -/
theorem mem_dimStratum_of_mem_closure {p q : Fin n → I}
    (h : p ∈ closure (dimStratum dim q)) (hpq : dim p = dim q) : p ∈ dimStratum dim q := by
  have hsub : insert p (dimStratum dim q) ⊆ {r | dim r = dim q} :=
    insert_subset hpq (connectedComponentIn_subset _ _)
  exact ((isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
    (insert_subset h subset_closure)).subset_connectedComponentIn
      (mem_insert_of_mem _ (mem_dimStratum q)) hsub) (mem_insert _ _)

/-- Distinct strata in the closure of a stratum have smaller dimension. -/
theorem dim_lt_of_ne (H : IsGraphStratification dim) {p q : Fin n → I}
    (h : (dimStratum dim p ∩ closure (dimStratum dim q)).Nonempty)
    (hne : dimStratum dim p ≠ dimStratum dim q) : dim p < dim q := by
  refine (H.frontier p q h).1.lt_of_ne fun e => hne ?_
  obtain ⟨z, hzp, hzq⟩ := h
  rw [← dimStratum_eq_of_mem hzp,
    dimStratum_eq_of_mem (mem_dimStratum_of_mem_closure hzq
      ((dim_eq_of_mem_dimStratum hzp).trans e))]

end IsGraphStratification

end CategoryTheory
