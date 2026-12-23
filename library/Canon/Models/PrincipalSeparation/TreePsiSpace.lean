import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Order.Filter.AtTopBot.Basic

namespace TreePsi

open Set Filter Topology

/-- The points of the space: the nodes of the binary tree and its branches. -/
inductive Space
  /-- A node: a finite word. -/
  | node (s : List Bool)
  /-- A branch: an infinite word. -/
  | branch (x : ℕ → Bool)

open Space

/-- The word of the first `n` letters of the infinite word `x`. -/
def pre (x : ℕ → Bool) (n : ℕ) : List Bool := (List.range n).map x

/-- The word of the first `n` letters has length `n`. -/
theorem length_pre (x : ℕ → Bool) (n : ℕ) : (pre x n).length = n := by
  simp [pre]

/-- Two equal prefixes have the same length and agree letter by letter. -/
theorem pre_inj {x y : ℕ → Bool} {n n' : ℕ} (h : pre x n = pre y n') :
    n = n' ∧ ∀ i < n, x i = y i := by
  have h1 : n = n' := by simpa [length_pre] using congrArg List.length h
  subst h1
  refine ⟨rfl, fun i hi ↦ ?_⟩
  have h2 := congrArg (fun l : List Bool ↦ l[i]?) h
  simpa [pre, hi] using h2

/-- The infinite word that extends a finite word by `false`. -/
def ext (s : List Bool) (i : ℕ) : Bool := s.getD i false

/-- A finite word is the prefix of its extension by `false`. -/
theorem pre_ext (s : List Bool) : pre (ext s) s.length = s := by
  refine List.ext_getElem (by simp [length_pre]) fun i h1 h2 ↦ ?_
  simp [pre, ext, List.getElem?_eq_getElem h2]

/-- The basic neighbourhood `{x} ∪ {x|n : n ≥ m}` of the branch `x`. -/
def nbhd (x : ℕ → Bool) (m : ℕ) : Set Space :=
  insert (branch x) ((fun n ↦ node (pre x n)) '' Ici m)

/-- The generating open sets: the single nodes and the basic neighbourhoods of branches. -/
def gens : Set (Set Space) :=
  (range fun s ↦ {node s}) ∪ range fun p : (ℕ → Bool) × ℕ ↦ nbhd p.1 p.2

/-- The topology of the Ψ-space. -/
instance : TopologicalSpace Space := .generateFrom gens

/-- A node is an open point. -/
theorem isOpen_node (s : List Bool) : IsOpen ({node s} : Set Space) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨s, rfl⟩)

/-- A basic neighbourhood of a branch is open. -/
theorem isOpen_nbhd (x : ℕ → Bool) (m : ℕ) : IsOpen (nbhd x m) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨(x, m), rfl⟩)

/-- The set of nodes is open. -/
theorem isOpen_range_node : IsOpen (range node) := by
  rw [← iUnion_singleton_eq_range]
  exact isOpen_iUnion isOpen_node

/-- A branch lies in a basic neighbourhood of a branch if and only if the two are equal. -/
theorem branch_mem_nbhd_iff {x y : ℕ → Bool} {m : ℕ} : branch y ∈ nbhd x m ↔ y = x := by
  simp [nbhd]

/-- A node lies in the basic neighbourhood of `x` from `m` on when it is a prefix `x|n`,
`n ≥ m`. -/
theorem node_mem_nbhd_iff {x : ℕ → Bool} {m : ℕ} {s : List Bool} :
    node s ∈ nbhd x m ↔ ∃ n, m ≤ n ∧ pre x n = s := by
  simp [nbhd]

/-- The prefixes of a branch converge to it. -/
theorem tendsto_pre (x : ℕ → Bool) :
    Tendsto (fun n ↦ node (pre x n)) atTop (𝓝 (branch x)) := by
  rw [TopologicalSpace.nhds_generateFrom]
  simp only [tendsto_iInf, tendsto_principal]
  rintro s ⟨hx, hs⟩
  rcases hs with ⟨t, rfl⟩ | ⟨⟨y, m⟩, rfl⟩
  · simp at hx
  · obtain rfl := branch_mem_nbhd_iff.1 hx
    exact eventually_atTop.2 ⟨m, fun n hn ↦ node_mem_nbhd_iff.2 ⟨n, hn, rfl⟩⟩

/-- A basic neighbourhood of a branch is closed. -/
theorem isClosed_nbhd (x : ℕ → Bool) (m : ℕ) : IsClosed (nbhd x m) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro b hb
  cases b with
  | node s => exact ⟨{node s}, singleton_subset_iff.2 hb, isOpen_node s, rfl⟩
  | branch y =>
    have hxy : y ≠ x := fun h ↦ hb (branch_mem_nbhd_iff.2 h)
    obtain ⟨j, hj⟩ : ∃ j, y j ≠ x j := Function.ne_iff.1 hxy
    refine ⟨nbhd y (j + 1), fun b hb' hbU ↦ ?_, isOpen_nbhd y (j + 1), mem_insert _ _⟩
    rcases hb' with rfl | ⟨n, hn, rfl⟩
    · exact hb hbU
    · obtain ⟨n', -, h⟩ := node_mem_nbhd_iff.1 hbU
      obtain ⟨rfl, hi⟩ := pre_inj h
      exact hj (hi j (by simp only [mem_Ici] at hn; omega)).symm

/-- A basic neighbourhood of a branch is clopen. -/
theorem isClopen_nbhd (x : ℕ → Bool) (m : ℕ) : IsClopen (nbhd x m) :=
  ⟨isClosed_nbhd x m, isOpen_nbhd x m⟩

/-- Every node lies in a basic neighbourhood of some branch. -/
theorem node_mem_nbhd_ext (s : List Bool) : node s ∈ nbhd (ext s) 0 :=
  node_mem_nbhd_iff.2 ⟨s.length, Nat.zero_le _, pre_ext s⟩

end TreePsi
