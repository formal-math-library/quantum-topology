import Canon.Lemmas.Analysis.EuclideanFinsupp
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Diagonal sign actions on `ℝ^∞`

A family of characters `χ i : G →* ℤˣ` of a group `G`, indexed by the natural numbers, gives the
diagonal action `EuclideanFinsupp.diagAct χ` of `G` on the space `ℝ^∞` of finitely supported
real sequences. This file proves the properties of these actions that make them universes for
equivariant stable homotopy theory when the family `χ` is periodic: every vector lies in a
finite-dimensional invariant subspace, and every finite-dimensional invariant subspace has
infinitely many pairwise orthogonal isomorphic copies.
-/

open scoped RealInnerProductSpace

namespace EuclideanFinsupp

variable {G : Type*} [Group G] (χ : ℕ → G →* ℤˣ)

/-- The sequences that vanish outside a finite set of indices. -/
noncomputable def supportedOn (t : Finset ℕ) : Submodule ℝ (EuclideanFinsupp ℕ) :=
  Finsupp.supported ℝ ℝ (t : Set ℕ)

theorem mem_supportedOn {t : Finset ℕ} {x : EuclideanFinsupp ℕ} :
    x ∈ supportedOn t ↔ ∀ i, x i ≠ 0 → i ∈ t := by
  refine Finsupp.mem_supported ℝ _ |>.trans ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · exact Finset.mem_coe.1 (h (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 hi)))
  · exact Finset.mem_coe.2 (h i (Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hi)))

instance finiteDimensional_supportedOn (t : Finset ℕ) : FiniteDimensional ℝ (supportedOn t) :=
  Module.Finite.equiv (Finsupp.supportedEquivFinsupp (M := ℝ) (R := ℝ) (t : Set ℕ)).symm

theorem diagAct_mem_supportedOn (t : Finset ℕ) (g : G) {x : EuclideanFinsupp ℕ}
    (hx : x ∈ supportedOn t) : diagAct χ g x ∈ supportedOn t :=
  mem_supportedOn.2 fun i hi => mem_supportedOn.1 hx i fun h => hi (by
    rw [diagAct_apply, h, mul_zero])

theorem supportedOn_mono {s t : Finset ℕ} (h : s ⊆ t) : supportedOn s ≤ supportedOn t :=
  fun _ hx => mem_supportedOn.2 fun i hi => h (mem_supportedOn.1 hx i hi)

theorem supportedOn_empty : supportedOn ∅ = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun x hx => ext fun i => by
    by_contra h
    exact Finset.notMem_empty i (mem_supportedOn.1 hx i h)

theorem single_mem_supportedOn {t : Finset ℕ} {i : ℕ} {a : ℝ} (ha : a ≠ 0) :
    single i a ∈ supportedOn t ↔ i ∈ t := by
  refine ⟨fun h => mem_supportedOn.1 h i (by rwa [single_apply_self]), fun h => ?_⟩
  refine mem_supportedOn.2 fun j hj => ?_
  by_contra hji
  exact hj (single_apply_of_ne (fun h' : j = i => hji (h' ▸ h)) a)

/-- Every sequence vanishes from some index on. -/
theorem exists_mem_supportedOn_range (x : EuclideanFinsupp ℕ) :
    ∃ n, x ∈ supportedOn (Finset.range n) :=
  ⟨(x : ℕ →₀ ℝ).support.sup id + 1, mem_supportedOn.2 fun _ hi => Finset.mem_range.2
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hi)))⟩

theorem supportedOn_ne_top (t : Finset ℕ) : supportedOn t ≠ ⊤ := fun h => by
  obtain ⟨j, hj⟩ := t.exists_notMem
  exact hj ((single_mem_supportedOn one_ne_zero).1 (h ▸ Submodule.mem_top))

/-- Every sequence lies in a finite-dimensional subspace that is invariant under the diagonal
action. -/
theorem exists_finiteDimensional_invariant_mem (x : EuclideanFinsupp ℕ) :
    ∃ V : Submodule ℝ (EuclideanFinsupp ℕ), FiniteDimensional ℝ V ∧
      (∀ g, ∀ v ∈ V, diagAct χ g v ∈ V) ∧ x ∈ V :=
  ⟨supportedOn (x : ℕ →₀ ℝ).support, inferInstance, fun g _ hv => diagAct_mem_supportedOn χ _ g hv,
    mem_supportedOn.2 fun _ hi => Finsupp.mem_support_iff.2 hi⟩

/-- Every finite-dimensional subspace lies in the subspace of the sequences that vanish outside
a finite set. -/
theorem exists_le_supportedOn (V : Submodule ℝ (EuclideanFinsupp ℕ)) [FiniteDimensional ℝ V] :
    ∃ t : Finset ℕ, V ≤ supportedOn t := by
  classical
  obtain ⟨S, hS⟩ := (Submodule.fg_iff_finiteDimensional V).2 inferInstance
  refine ⟨S.biUnion fun v => (v : ℕ →₀ ℝ).support, ?_⟩
  rw [← hS, Submodule.span_le]
  exact fun v hv => mem_supportedOn.2 fun i hi =>
    Finset.mem_biUnion.2 ⟨v, hv, Finsupp.mem_support_iff.2 hi⟩

/-- A coordinate line on which the group acts trivially is a nonzero subspace of fixed
vectors. -/
theorem exists_ne_bot_fixed {i : ℕ} (hi : χ i = 1) :
    ∃ V : Submodule ℝ (EuclideanFinsupp ℕ), V ≠ ⊥ ∧ ∀ g, ∀ v ∈ V, diagAct χ g v = v := by
  refine ⟨Submodule.span ℝ {single i 1}, fun h => single_ne_zero i one_ne_zero
    ((Submodule.eq_bot_iff _).1 h _ (Submodule.mem_span_singleton_self _)), fun g v hv => ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
  rw [map_smul, diagAct_single, hi, MonoidHom.one_apply, Units.val_one, Int.cast_one, one_mul]

theorem apply_add_mul_eq {p : ℕ} (hχ : ∀ i, χ (i + p) = χ i) (n i : ℕ) : χ (i + n * p) = χ i := by
  induction n with
  | zero => rw [Nat.zero_mul, Nat.add_zero]
  | succ n ih => rw [Nat.succ_mul, ← Nat.add_assoc, hχ, ih]

/-- Translating a subspace of sequences that vanish from the index `q` on by different
multiples of `q` gives orthogonal subspaces. -/
theorem isOrtho_map_reindexLinear {V : Submodule ℝ (EuclideanFinsupp ℕ)} {q : ℕ}
    (hq : ∀ v ∈ V, ∀ i, v i ≠ 0 → i < q) {m n : ℕ} (hmn : m ≠ n) :
    V.map (reindexLinear fun i => i + m * q) ⟂ V.map (reindexLinear fun i => i + n * q) := by
  refine Submodule.isOrtho_iff_inner_eq.2 fun w hw w' hw' => ?_
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hw
  obtain ⟨v', hv', rfl⟩ := Submodule.mem_map.1 hw'
  refine inner_reindexLinear_of_disjoint v v' fun i hi j hj h => ?_
  have hi' := hq v hv i (Finsupp.mem_support_iff.1 hi)
  have hj' := hq v' hv' j (Finsupp.mem_support_iff.1 hj)
  have h' : i + m * q = j + n * q := h
  rcases Nat.lt_or_gt_of_ne hmn with hlt | hlt
  · have := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this
    omega
  · have := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this
    omega

/-- Every finite-dimensional subspace consists of sequences that vanish from some positive
multiple of a given positive number on. -/
theorem exists_forall_lt_mul (V : Submodule ℝ (EuclideanFinsupp ℕ)) [FiniteDimensional ℝ V]
    {p : ℕ} (hp : 0 < p) : ∃ c : ℕ, 0 < c ∧ ∀ v ∈ V, ∀ i, v i ≠ 0 → i < p * c := by
  obtain ⟨t, ht⟩ := exists_le_supportedOn V
  exact ⟨t.sup id + 1, Nat.succ_pos _, fun v hv i hi =>
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) (mem_supportedOn.1 (ht hv) i hi)))
      (Nat.le_mul_of_pos_left _ hp)⟩

theorem injective_reindexLinear_add (a : ℕ) :
    Function.Injective (reindexLinear fun i : ℕ => i + a) :=
  (reindex _ (add_left_injective a)).injective

/-- For a periodic family of characters, every finite-dimensional invariant subspace of `ℝ^∞`
has infinitely many pairwise orthogonal invariant copies, each isomorphic to it by an
equivariant linear isomorphism. -/
theorem exists_orthogonal_copies {p : ℕ} (hp : 0 < p) (hχ : ∀ i, χ (i + p) = χ i)
    (V : Submodule ℝ (EuclideanFinsupp ℕ)) [FiniteDimensional ℝ V]
    (hV : ∀ g, ∀ v ∈ V, diagAct χ g v ∈ V) :
    ∃ W : ℕ → Submodule ℝ (EuclideanFinsupp ℕ), (∀ n g, ∀ w ∈ W n, diagAct χ g w ∈ W n) ∧
      Pairwise (fun m n => W m ⟂ W n) ∧
      ∀ n, ∃ e : V ≃ₗ[ℝ] W n, ∀ g (v : V) (hv : diagAct χ g v ∈ V),
        (e ⟨diagAct χ g v, hv⟩ : EuclideanFinsupp ℕ) = diagAct χ g (e v) := by
  obtain ⟨c, -, hlt⟩ := exists_forall_lt_mul V hp
  have hequiv : ∀ (k : ℕ) g (x : EuclideanFinsupp ℕ),
      diagAct χ g (reindexLinear (fun i => i + k * (p * c)) x) =
        reindexLinear (fun i => i + k * (p * c)) (diagAct χ g x) := fun k g x =>
    diag_reindexLinear (fun i => χ i g) _ (fun i => by
      rw [show k * (p * c) = k * c * p by ring, apply_add_mul_eq χ hχ]) x
  refine ⟨fun k => V.map (reindexLinear fun i => i + k * (p * c)), fun k g w hw => ?_,
    fun m n hmn => isOrtho_map_reindexLinear hlt hmn, fun k =>
      ⟨Submodule.equivMapOfInjective _ (injective_reindexLinear_add _) V, fun g v hv => ?_⟩⟩
  · obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hw
    rw [hequiv]
    exact Submodule.mem_map_of_mem (hV g v hv)
  · rw [Submodule.coe_equivMapOfInjective_apply, Submodule.coe_equivMapOfInjective_apply]
    exact (hequiv k g v).symm

/-- For a family of characters that is trivial from some index on, every finite-dimensional
subspace of `ℝ^∞` has infinitely many pairwise orthogonal copies that consist of fixed vectors,
each isomorphic to it as a vector space. -/
theorem exists_orthogonal_fixed_copies {N : ℕ} (hχ : ∀ i, N ≤ i → χ i = 1)
    (V : Submodule ℝ (EuclideanFinsupp ℕ)) [FiniteDimensional ℝ V] :
    ∃ W : ℕ → Submodule ℝ (EuclideanFinsupp ℕ), (∀ n g, ∀ w ∈ W n, diagAct χ g w = w) ∧
      Pairwise (fun m n => W m ⟂ W n) ∧ ∀ n, Nonempty (V ≃ₗ[ℝ] W n) := by
  obtain ⟨c, hc, hlt⟩ := exists_forall_lt_mul V (Nat.succ_pos N)
  refine ⟨fun k => V.map (reindexLinear fun i => i + (k + 1) * ((N + 1) * c)), fun k g w hw => ?_,
    fun m n hmn => isOrtho_map_reindexLinear hlt fun h => hmn (Nat.succ_injective h), fun k =>
      ⟨Submodule.equivMapOfInjective _ (injective_reindexLinear_add _) V⟩⟩
  obtain ⟨v, -, rfl⟩ := Submodule.mem_map.1 hw
  refine ext fun i => ?_
  rw [diagAct_apply]
  by_cases hi : i ∈ Set.range fun i : ℕ => i + (k + 1) * ((N + 1) * c)
  · obtain ⟨j, rfl⟩ := hi
    have hN : N ≤ j + (k + 1) * ((N + 1) * c) := by
      have h1 : (N + 1) * 1 ≤ (N + 1) * c := Nat.mul_le_mul_left _ hc
      have h2 : 1 * ((N + 1) * c) ≤ (k + 1) * ((N + 1) * c) :=
        Nat.mul_le_mul_right _ (Nat.succ_pos k)
      omega
    rw [hχ _ hN, MonoidHom.one_apply, Units.val_one, Int.cast_one, one_mul]
  · rw [reindexLinear_apply_of_notMem_range _ _ hi, mul_zero]

end EuclideanFinsupp
