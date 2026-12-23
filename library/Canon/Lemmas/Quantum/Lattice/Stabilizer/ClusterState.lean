/-
The cluster state: an entangled unique gapped ground state on the square lattice.
-/
import Canon.Lemmas.Quantum.Lattice.Stabilizer.UniqueGroundState
import Mathlib.Data.Fin.VecNotation

/-!
# Cluster states

On the sites of a locally finite graph the cluster interaction has the terms `(1 - K x) / 2`, where
`K x` is the product of `σˣ` at the site `x` and of `σᶻ` at its neighbours. These terms commute, and
no term acts on a single site if every site has a neighbour. There is exactly one ground state, the
cluster state, with the gap one.

## Main definitions

* `Quantum.Lattice.clusterWord N x`: the stabilizer at `x` for the neighbours `N`.
* `Quantum.Lattice.squareNeighbours`: the four neighbours in the square lattice.

## Main results

* `Quantum.Lattice.exists_isGappedGroundState_clusterWord`: graphs.
* `Quantum.Lattice.exists_isGappedGroundState_square`: the square lattice.
-/

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V] {N : V → Finset V}

/-- The stabilizer of the cluster state at `x`, for the neighbours `N x`: `σˣ` at `x` and `σᶻ` at
its neighbours. -/
noncomputable def clusterWord (N : V → Finset V) (x : V) : V →₀ ZMod 2 × ZMod 2 :=
  Finsupp.onFinset (insert x (N x))
    (fun y => (if y = x then 1 else 0, if y ∈ N x then 1 else 0)) fun y hy => by
      by_contra h
      rw [Finset.mem_insert, not_or] at h
      exact hy (by rw [if_neg h.1, if_neg h.2]; rfl)

theorem clusterWord_apply (x y : V) :
    clusterWord N x y = (if y = x then 1 else 0, if y ∈ N x then 1 else 0) :=
  rfl

theorem support_clusterWord (x : V) : (clusterWord N x).support = insert x (N x) := by
  ext y
  simp only [Finsupp.mem_support_iff, clusterWord_apply, Finset.mem_insert, ne_eq, Prod.mk_eq_zero]
  by_cases h1 : y = x <;> by_cases h2 : y ∈ N x <;> simp [h1, h2]

/-- A word anticommutes with the stabilizer at `x` if it has `σᶻ` at `x` and `σˣ` at its neighbours
an odd number of times together. -/
theorem wordPairing_clusterWord (x : V) (q : V →₀ ZMod 2 × ZMod 2) :
    wordPairing (clusterWord N x) q = ∑ y ∈ N x, (q y).1 + (q x).2 := by
  rw [wordPairing, wordSign_eq_sum (support_clusterWord x).subset, wordSign,
    Finsupp.sum_of_support_subset (s := insert x q.support) _ (Finset.subset_insert _ _) _
      (by simp)]
  simp only [clusterWord_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' (insert x q.support) x, if_pos (Finset.mem_insert_self _ _),
    ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.2 (Finset.subset_insert x (N x))]

/-- The stabilizers of a graph are self-adjoint and commute. -/
theorem isStabilizerFamily_clusterWord (hirr : ∀ x, x ∉ N x) (hsymm : ∀ x y, y ∈ N x → x ∈ N y) :
    IsStabilizerFamily (clusterWord N) := by
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · rw [wordSign_eq_sum subset_rfl]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [clusterWord_apply]
    by_cases h : y = x
    · simp [h, hirr x]
    · simp [h]
  · rw [wordPairing_clusterWord]
    simp only [clusterWord_apply, Finset.sum_ite_eq']
    by_cases h : y ∈ N x
    · rw [if_pos h, if_pos (hsymm x y h)]
      rfl
    · rw [if_neg h, if_neg fun h' => h (hsymm y x h'), add_zero]

/-- **The cluster state of a graph.** On a locally finite graph without two sites that have the same
closed neighbourhood, the cluster interaction has exactly one ground state, with the gap one. It has
the value one at every stabilizer. -/
theorem exists_isGappedGroundState_clusterWord [Countable V] {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset V, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
    (hirr : ∀ x, x ∉ N x) (hsymm : ∀ x y, y ∈ N x → x ∈ N y)
    (hinj : Function.Injective fun x => insert x (N x)) :
    ∃ φ : A →ₗ[ℂ] ℂ, (∀ x, φ (pauliWord ι (clusterWord N x)) = 1) ∧
      IsGappedGroundState ι (stabilizerInteraction (clusterWord N)) φ 1 := by
  refine (isStabilizerFamily_clusterWord hirr hsymm).exists_isGappedGroundState hι
    (fun x y h => hinj ?_) (fun q => ?_) (fun x => ⟨Finsupp.single x (0, 1), fun y => ?_⟩)
    fun q hq => ?_
  · simpa only [support_clusterWord] using h
  · refine finite_wordPairing_ne_zero
      (fun y => (insert y (N y)).finite_toSet.subset fun x hx => ?_) q
    have h1 : y ∈ insert x (N x) := support_clusterWord (N := N) x ▸ Finsupp.mem_support_iff.2 hx
    rcases Finset.mem_insert.1 h1 with rfl | h1
    · simp
    · simp [hsymm x y h1]
  · rw [wordPairing_clusterWord, Finset.sum_eq_zero fun z _ => ?_]
    · by_cases h : y = x
      · simp [h]
      · simp [h, Finsupp.single_eq_of_ne h]
    · by_cases h : z = x
      · simp [h]
      · simp [Finsupp.single_eq_of_ne h]
  · -- remove the factors `σˣ` by stabilizers: nothing is left
    set t := ∑ x ∈ q.support, (q x).1 • clusterWord N x with ht
    have hmem : t ∈ Submodule.span (ZMod 2) (Set.range (clusterWord N)) :=
      sum_mem fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
    have h1 : ∀ y, ((q + t) y).1 = 0 := fun y => by
      have h : ∀ x, (((q x).1 • clusterWord N x) y).1 = if y = x then (q x).1 else 0 := fun x => by
        rw [Finsupp.smul_apply, clusterWord_apply, Prod.smul_fst, smul_eq_mul, mul_ite, mul_one,
          mul_zero]
      rw [ht, Finsupp.add_apply, Finsupp.finsetSum_apply, Prod.fst_add, Prod.fst_sum]
      simp only [h, Finset.sum_ite_eq]
      split_ifs with hy
      · exact CharTwo.add_self_eq_zero _
      · rw [Finsupp.notMem_support_iff.1 hy]
        rfl
    have h2 := (isStabilizerFamily_clusterWord hirr hsymm).wordPairing_eq_zero_of_mem_span hmem
    have h3 : q + t = 0 := by
      ext x
      · exact h1 x
      · have h := wordPairing_clusterWord (N := N) x (q + t)
        rw [wordPairing_add_right, hq, h2, add_zero, Finset.sum_eq_zero fun y _ => h1 y,
          zero_add] at h
        exact h.symm
    rwa [show q = t by rw [← add_zero q, ← word_add_self t, ← add_assoc, h3, zero_add]]

/-- A state with the value one at every stabilizer of a graph without isolated sites vanishes at the
Pauli matrices of a single site. -/
theorem apply_single_eq_zero {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset V, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
    (hirr : ∀ x, x ∉ N x) (hsymm : ∀ x y, y ∈ N x → x ∈ N y) {φ : A →ₗ[ℂ] ℂ}
    (hφ : CStarAlgebra.IsState φ) (h1 : ∀ x, φ (pauliWord ι (clusterWord N x)) = 1) {x : V}
    (hx : (N x).Nonempty) {p : ZMod 2 × ZMod 2} (hp : p ≠ 0) :
    φ (pauliWord ι (Finsupp.single x p)) = 0 := by
  have h : IsSignState ι (clusterWord N) (fun _ => 1) φ :=
    ⟨hφ, fun x => by rw [h1, Complex.ofReal_one]⟩
  obtain ⟨y, hy⟩ : ∃ y, wordPairing (clusterWord N y) (Finsupp.single x p) ≠ 0 := by
    by_cases h2 : p.2 = 0
    · obtain ⟨y, hy⟩ := hx
      have hyx : y ≠ x := fun h => hirr x (h ▸ hy)
      refine ⟨y, ?_⟩
      rw [wordPairing_clusterWord, Finsupp.single_eq_of_ne hyx, Finset.sum_eq_single x
        (fun z _ hz => by rw [Finsupp.single_eq_of_ne hz]; rfl) fun h => absurd (hsymm x y hy) h,
        Finsupp.single_eq_same]
      simpa using fun h1 => hp (Prod.ext h1 h2)
    · refine ⟨x, ?_⟩
      have h3 : ∀ z ∈ N x, (Finsupp.single x p z).1 = 0 := fun z hz => by
        have hzx : z ≠ x := fun h => hirr x (h ▸ hz)
        rw [Finsupp.single_eq_of_ne hzx]
        rfl
      rwa [wordPairing_clusterWord, Finsupp.single_eq_same, Finset.sum_eq_zero h3, zero_add]
  refine h.apply_eq_zero (isStabilizerFamily_clusterWord hirr hsymm) hι (fun _ => mul_one 1)
    (i := y) ?_
  rw [hι.pauliWord_comm, (bit_eq_zero_or_one _).resolve_left hy, bitSign_one, neg_smul, one_smul]

/-- The four nearest neighbours of a site of the square lattice. -/
def squareNeighbours (x : Fin 2 → ℤ) : Finset (Fin 2 → ℤ) :=
  {![x 0 + 1, x 1], ![x 0 - 1, x 1], ![x 0, x 1 + 1], ![x 0, x 1 - 1]}

theorem mem_squareNeighbours {x y : Fin 2 → ℤ} : y ∈ squareNeighbours x ↔
    (y 1 = x 1 ∧ (y 0 = x 0 + 1 ∨ y 0 = x 0 - 1)) ∨
      (y 0 = x 0 ∧ (y 1 = x 1 + 1 ∨ y 1 = x 1 - 1)) := by
  simp only [squareNeighbours, Finset.mem_insert, Finset.mem_singleton, funext_iff,
    Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  tauto

/-- **The cluster state of the square lattice.** It is the unique gapped ground state of an
interaction of commuting terms on five sites, with the gap one. It has the value one at every
stabilizer and zero at the Pauli matrices of a single site: every site is entangled with the
others. -/
theorem exists_isGappedGroundState_square {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ∃ φ : A →ₗ[ℂ] ℂ,
      IsGappedGroundState ι (stabilizerInteraction (clusterWord squareNeighbours)) φ 1 ∧
      (∀ x, φ (pauliWord ι (clusterWord squareNeighbours x)) = 1) ∧
      ∀ x, ∀ p ≠ 0, φ (pauliWord ι (Finsupp.single x p)) = 0 := by
  have hirr : ∀ x, x ∉ squareNeighbours x := fun x => by
    rw [mem_squareNeighbours]
    omega
  have hsymm : ∀ x y, y ∈ squareNeighbours x → x ∈ squareNeighbours y := fun x y => by
    rw [mem_squareNeighbours, mem_squareNeighbours]
    omega
  obtain ⟨φ, h1, hφ⟩ := exists_isGappedGroundState_clusterWord hι hirr hsymm fun x y h => by
    have h1 : ∀ z : Fin 2 → ℤ,
        z ∈ insert x (squareNeighbours x) ↔ z ∈ insert y (squareNeighbours y) := fun z => by
      rw [show insert x (squareNeighbours x) = insert y (squareNeighbours y) from h]
    simp only [Finset.mem_insert, mem_squareNeighbours, funext_iff, Fin.forall_fin_two] at h1
    have ha := (h1 ![x 0 + 1, x 1]).1 (by simp)
    have hb := (h1 ![x 0 - 1, x 1]).1 (by simp)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha hb
    ext k
    fin_cases k <;> simp <;> omega
  exact ⟨φ, hφ, h1, fun x p hp => apply_single_eq_zero hι hirr hsymm hφ.isGroundState.isState h1
    ⟨_, Finset.mem_insert_self _ _⟩ hp⟩

end Quantum.Lattice
