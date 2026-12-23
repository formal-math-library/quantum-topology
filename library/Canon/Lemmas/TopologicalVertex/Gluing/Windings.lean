/-
Graphs over finitely many lines as sums over winding partitions.
-/
import Canon.Lemmas.Combinatorics.GraphSum.Factor
import Canon.Lemmas.Combinatorics.GraphSum.Naturality
import Canon.Lemmas.TopologicalVertex.Gluing.CharacterGluing
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Graphs as sums over winding partitions

The edges of a graph cover finitely many lines, each with a degree.  Numbered edges divided by
`e!` count as one partition of the degrees over each line, divided by the factorials of its
multiplicities, so the coefficient of a class in the sum over all graphs is a sum over one
partition for each line of the products over the fixed points.

## Main definitions

* `TopologicalVertex.Windings μ`: the parts of a family of partitions.
* `TopologicalVertex.windingFlags`: the values of the two ends of these parts.

## Main results

* `TopologicalVertex.sum_coeff_allEdges`: the sum over winding partitions.
-/

noncomputable section

open Finset GraphSum SymmetricFunction AddMonoidAlgebra

namespace TopologicalVertex

variable {ι : Type*}

/-- The parts of partitions, one for each line: a line, the index of a size that occurs, and a
number below its multiplicity. -/
def Windings (μ : ι → ℕ →₀ ℕ) : Type _ :=
  Σ i, Σ j : ↥(μ i).support, Fin (μ i j)

instance [Fintype ι] (μ : ι → ℕ →₀ ℕ) : Fintype (Windings μ) :=
  inferInstanceAs (Fintype (Σ i, Σ j : ↥(μ i).support, Fin (μ i j)))

variable {A : Type*}

/-- The value of a flag of a part: the line, the size of the part and the end. -/
def windingFlags (val : ι → ℕ → Bool → A) (μ : ι → ℕ →₀ ℕ) (h : Windings μ × Bool) : A :=
  val h.1.1 ((h.1.2.1 : ℕ) + 1) h.2

variable {L : Type*} [CommRing L] [Algebra ℚ L] {S : Type*} [Fintype S] [DecidableEq S]
  [Fintype ι] [DecidableEq ι] {M : Type*} [AddCommMonoid M] [DecidableEq M]

/-- **All graphs in a class as a sum over winding partitions.**  `T` lists the total windings of
the lines in the class `β`, the lines have classes `cls` and a cover of degree `d` of the line `i`
the weight `c i d`; `N` bounds the windings and `E` their sum. -/
theorem sum_coeff_allEdges {φ : Multiset A → L} (hφ : φ 0 = 0) (τ : A → S)
    (hmix : ∀ m : Multiset A, ∀ a ∈ m, ∀ b ∈ m, τ a ≠ τ b → φ m = 0)
    (val : ι → ℕ → Bool → A) (c : ι → ℕ → L) (cls : ι → M) (β : M)
    {T : Finset (ι → ℕ)} (hT : ∀ n : ι → ℕ, n ∈ T ↔ ∑ i, n i • cls i = β)
    {N E : ℕ} (hN : ∀ n ∈ T, ∀ i, n i ≤ N) (hE : ∀ n ∈ T, ∑ i, n i ≤ E) :
    ∑ e ∈ range (E + 1),
        (allEdges (fun m => single (0 : M) (φ m))
          (fun x : ι × Fin N => val x.1 ((x.2 : ℕ) + 1))
          (fun x => single (((x.2 : ℕ) + 1) • cls x.1) (c x.1 ((x.2 : ℕ) + 1))) e).coeff β =
      ∑ n ∈ T, ∑ μ ∈ Fintype.piFinset fun i => cycleTypes (n i),
        (∏ i, (μ i).prod fun j k => invFactorial k * c i (j + 1) ^ k) *
          ∏ s, setPartitionSum φ
            fun h : {h : Windings μ × Bool // τ (windingFlags val μ h) = s} =>
              windingFlags val μ h.1 := by
  classical
  set φ' : Multiset A → AddMonoidAlgebra L M := fun m => single (0 : M) (φ m) with hφ'
  have hφ0 : φ' 0 = 0 := by simp [hφ', hφ]
  have hmix' : ∀ m : Multiset A, ∀ a ∈ m, ∀ b ∈ m, τ a ≠ τ b → φ' m = 0 :=
    fun m a ha b hb h => by simp [hφ', hmix m a ha b hb h]
  let G : (ι × Fin N → ℕ) → L := fun m =>
    (∏ x, invFactorial (m x) * c x.1 ((x.2 : ℕ) + 1) ^ m x) *
      setPartitionSum φ fun h : (Σ x : ι × Fin N, Fin (m x)) × Bool =>
        val h.1.1.1 ((h.1.1.2 : ℕ) + 1) h.2
  have hterm : ∀ e, (allEdges φ' (fun x : ι × Fin N => val x.1 ((x.2 : ℕ) + 1))
      (fun x => single (((x.2 : ℕ) + 1) • cls x.1) (c x.1 ((x.2 : ℕ) + 1))) e).coeff β =
      ∑ m ∈ piAntidiag (univ : Finset (ι × Fin N)) e with
        ∑ x, m x • (((x.2 : ℕ) + 1) • cls x.1) = β, G m := fun e => by
    rw [allEdges_eq_sum hφ0 τ hmix', coeff_sum, Finsupp.finsetSum_apply, sum_filter]
    refine sum_congr rfl fun m _ => ?_
    rw [← setPartitionSum_eq_prod hφ0 τ hmix'
      fun h : (Σ x : ι × Fin N, Fin (m x)) × Bool => val h.1.1.1 ((h.1.1.2 : ℕ) + 1) h.2,
      show φ' = fun m => singleZeroRingHom (φ m) from rfl, ← map_setPartitionSum]
    have hinv : ∀ k : ℕ, (invFactorial k : AddMonoidAlgebra L M) =
        single (0 : M) (invFactorial k) := fun k => by
      simp [invFactorial, AddMonoidAlgebra.coe_algebraMap]
    simp only [hinv, single_pow, single_mul_single, zero_add, prod_single]
    rw [show (singleZeroRingHom (setPartitionSum φ fun h : (Σ x : ι × Fin N, Fin (m x)) × Bool =>
      val h.1.1.1 ((h.1.1.2 : ℕ) + 1) h.2) : AddMonoidAlgebra L M) = single (0 : M) _ from rfl,
      single_mul_single, add_zero, coeff_single, Finsupp.single_apply]
  simp only [hterm]
  rw [sum_sigma', sum_sigma']
  refine (sum_bij' (fun p _ => (⟨∑ x : ι × Fin N, p.2 x.1 x.2, fun x => p.2 x.1 x.2⟩ :
        Σ _ : ℕ, ι × Fin N → ℕ))
    (fun p _ => (⟨fun i => ∑ j : Fin N, p.2 (i, j) * ((j : ℕ) + 1),
        fun i => Finsupp.onFinset (range N)
          (fun j => if h : j < N then p.2 (i, ⟨j, h⟩) else 0)
          (fun j hj => mem_range.2 (by_contra fun h => hj (dif_neg h)))⟩ :
        Σ _ : ι → ℕ, ι → ℕ →₀ ℕ))
    ?_ ?_ ?_ ?_ ?_).symm
  · rintro ⟨n, μ⟩ hp
    simp only [mem_sigma, Fintype.mem_piFinset, mem_cycleTypes] at hp
    have hw : ∀ i, ∑ j : Fin N, μ i j * ((j : ℕ) + 1) = n i := fun i => by
      rw [← hp.2 i, Finsupp.weight_apply, Finsupp.sum_of_support_subset _ (s := range N) ?_ _
        (fun j _ => by simp), Fin.sum_univ_eq_sum_range fun j => μ i j * (j + 1)]
      · exact sum_congr rfl fun j _ => by simp [partWeight]
      · intro j hj
        have := (Finset.mem_finsupp_iff.1 (mem_finsupp_of_weight_eq (hp.2 i))).1 hj
        have := hN n hp.1 i
        simp only [mem_range] at *
        omega
    simp only [mem_sigma, mem_range, mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true,
      Fintype.sum_prod_type, smul_smul, ← sum_smul]
    refine ⟨Nat.lt_succ_of_le ((sum_le_sum fun i _ => ?_).trans (hE n hp.1)), trivial, ?_⟩
    · rw [← hw i]
      exact sum_le_sum fun j _ => Nat.le_mul_of_pos_right _ (by omega)
    · rw [← (hT n).1 hp.1]
      exact sum_congr rfl fun i _ => by rw [hw i]
  · rintro ⟨e, m⟩ hp
    simp only [mem_sigma, mem_filter, Fintype.sum_prod_type, smul_smul, ← sum_smul] at hp
    simp only [mem_sigma, Fintype.mem_piFinset, mem_cycleTypes]
    refine ⟨(hT _).2 hp.2.2, fun i => ?_⟩
    rw [Finsupp.weight_apply, Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _
        (fun j _ => by simp), ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun j _ => by simp [partWeight]
  · rintro ⟨n, μ⟩ hp
    simp only [mem_sigma, Fintype.mem_piFinset, mem_cycleTypes] at hp
    have hsub : ∀ i, (μ i).support ⊆ range N := fun i j hj => by
      have := (Finset.mem_finsupp_iff.1 (mem_finsupp_of_weight_eq (hp.2 i))).1 hj
      have := hN n hp.1 i
      simp only [mem_range] at *
      omega
    have hμ : (fun i => Finsupp.onFinset (range N)
        (fun j => if h : j < N then μ i j else 0)
        (fun j hj => mem_range.2 (by_contra fun h => hj (dif_neg h)))) = μ :=
      funext fun i => Finsupp.ext fun j => by
        by_cases h : j < N
        · simp [h]
        · simp [h, Finsupp.notMem_support_iff.1 fun hj => h (mem_range.1 (hsub i hj))]
    refine Sigma.ext (funext fun i => ?_) (heq_of_eq hμ)
    change ∑ j : Fin N, μ i j * ((j : ℕ) + 1) = n i
    rw [← hp.2 i, Finsupp.weight_apply, Finsupp.sum_of_support_subset _ (hsub i) _
      (fun j _ => by simp), Fin.sum_univ_eq_sum_range fun j => μ i j * (j + 1)]
    exact sum_congr rfl fun j _ => by simp [partWeight]
  · rintro ⟨e, m⟩ hp
    simp only [mem_sigma, mem_filter, mem_piAntidiag] at hp
    have hm : (fun x : ι × Fin N => if h : (x.2 : ℕ) < N then m (x.1, ⟨x.2, h⟩) else 0) = m :=
      funext fun x => by simp
    refine Sigma.ext ?_ (heq_of_eq hm)
    simpa using hp.2.1.1
  · rintro ⟨n, μ⟩ hp
    simp only [mem_sigma, Fintype.mem_piFinset, mem_cycleTypes] at hp
    have hsub : ∀ i, (μ i).support ⊆ range N := fun i j hj => by
      have := (Finset.mem_finsupp_iff.1 (mem_finsupp_of_weight_eq (hp.2 i))).1 hj
      have := hN n hp.1 i
      simp only [mem_range] at *
      omega
    simp only [G, Fintype.prod_prod_type]
    refine congrArg₂ (· * ·) (prod_congr rfl fun i _ => ?_) ?_
    · rw [Finsupp.prod_of_support_subset _ (hsub i) _ (fun j _ => by simp [invFactorial]),
        Fin.prod_univ_eq_prod_range fun j => invFactorial (μ i j) * c i (j + 1) ^ μ i j]
    · rw [← setPartitionSum_eq_prod hφ τ hmix]
      let x : Windings μ ≃ Σ x : ι × Fin N, Fin (μ x.1 x.2) :=
        { toFun := fun h => ⟨(h.1, ⟨h.2.1, mem_range.1 (hsub _ h.2.1.2)⟩), h.2.2⟩
          invFun := fun h => ⟨h.1.1,
            ⟨h.1.2, Finsupp.mem_support_iff.2 (fun h0 => (h0 ▸ h.2 : Fin 0).elim0)⟩, h.2⟩
          left_inv := fun h => rfl
          right_inv := fun h => rfl }
      rw [setPartitionSum_congr φ (x.prodCongr (Equiv.refl Bool))
        fun h : (Σ x : ι × Fin N, Fin (μ x.1 x.2)) × Bool => val h.1.1.1 ((h.1.1.2 : ℕ) + 1) h.2]
      exact setPartitionSum_eq_of_map_eq _ _ rfl

end TopologicalVertex
