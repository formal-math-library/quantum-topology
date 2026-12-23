/-
The Sugawara operator of a vector field, ordered by the splitting of its curve.
-/
import Canon.Lemmas.ConformalBlock.Propagation.Loops
import Canon.Lemmas.ConformalBlock.Sugawara.ConformalRelations
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Duality

/-!
# The Sugawara operator of a global vector field

On a vector the Sugawara operator of a vector field at one point is a finite sum of products of
two loops with the non-negative modes on the right and the negative ones on the left.  Replacing
each negative mode by a function, finitely many fixed tuples and a regular part, and moving the
functions to the left, shows that on blocks the operator of a global vector field is a number.

## Main definitions

* `FarTopology.ConformalBlocks.Connection.pairAction`: the product of two loops summed over dual
  bases.

## Main results

* `FarTopology.ConformalBlocks.Connection.seriesOperator_sugawara_apply`: one point.
* `FarTopology.ConformalBlocks.Connection.apply_tupleOperator_eq_smul`: blocks.
-/

open scoped TensorProduct
open HahnSeries Finset LieAlgebra LieAlgebra.AffineLaurent CFT
open CFT.InsertionData (powerTuples)

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks.Connection

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {β : Type*} [Fintype β] [DecidableEq β]
  (hκn : κ.Nondegenerate) (b : Module.Basis β ℂ g)

section OnePoint

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

include hκs in
/-- A normally ordered product has the negative mode on the left. -/
theorem orderedPair_eq (J : Currents κ ℓ M) (n p : ℤ) :
    J.orderedPair hκn b n p =
      if 0 ≤ n - p then J.pairMode hκn b p (n - p) else J.pairMode hκn b (n - p) p := by
  rw [Currents.orderedPair, Currents.orderConstant]
  split_ifs with h1 h2 h3
  · omega
  · rw [J.pairMode_comm hκn b hκs, add_sub_cancel, if_pos h1.1, add_sub_cancel_right]
  · rw [zero_smul, sub_zero]
  · rw [zero_smul, sub_zero, J.pairMode_comm hκn b hκs, add_sub_cancel,
      if_neg fun hn => h1 ⟨hn, by omega⟩, zero_smul, add_zero]

variable (ρ : LevelModule hκ hκs ℓ M) (hρ : IsSmoothModule ρ) (h : ℂ)

/-- **The operator of a vector field at one point**, with the non-negative modes on the right and
the negative ones on the left. -/
theorem seriesOperator_sugawara_apply (hℓ : ℓ + h ≠ 0)
    (hL : ∀ v, ∃ N : ℤ, ∀ n, N < n → (currents ρ hρ).sugawara hκn b hκs h n v = 0)
    {a : LaurentSeries ℂ} {u : M} {N : ℕ}
    (hu : ∀ (c : LaurentSeries ℂ) (x : g), (∀ k < (N : ℤ), c.coeff k = 0) →
      ρ.toLieHom (loop hκ hκs (c ⊗ₜ x)) u = 0)
    {lo : ℕ} (ha : ∀ k < -(lo : ℤ), a.coeff k = 0) {M₀ : ℕ} (hM : N + lo ≤ M₀) :
    (2 * (ℓ + h)) • LaurentSeries.seriesOperator hL (single (-1 : ℤ) (1 : ℂ) * a) u =
      ∑ q ∈ range M₀, ∑ β₀, ρ.toLieHom (loop hκ hκs ((a * single (-((q : ℤ) + 1)) 1) ⊗ₜ b β₀))
          (ρ.toLieHom (loop hκ hκs (single (q : ℤ) (1 : ℂ) ⊗ₜ κ.dualBasis hκn b β₀)) u) +
        ∑ q ∈ range M₀, ∑ β₀,
          ρ.toLieHom (loop hκ hκs (single (-((q : ℤ) + 1)) (1 : ℂ) ⊗ₜ b β₀))
            (ρ.toLieHom (loop hκ hκs ((a * single (q : ℤ) 1) ⊗ₜ κ.dualBasis hκn b β₀)) u) := by
  set J := currents ρ hρ with hJ
  have hv : ∀ m, (N : ℤ) ≤ m → ∀ x, J.mode m x u = 0 := fun m hm x =>
    hu _ x fun k hk => coeff_single_of_ne (by omega)
  set b' := κ.dualBasis hκn b
  obtain ⟨L₀, hL₀⟩ := hL u
  -- one bound for the sum over `n`
  set B : ℕ := M₀ + N + L₀.toNat + 1 with hB
  have hc : ∀ k < -((B : ℤ) + 1), (single (-1 : ℤ) (1 : ℂ) * a).coeff k = 0 := fun k hk => by
    have h1 := coeff_single_mul_add (r := (1 : ℂ)) (b := (-1 : ℤ)) (a := k + 1) (x := a)
    rw [one_mul, add_neg_cancel_right] at h1
    rw [h1, ha _ (by omega)]
  have hsum : (2 * (ℓ + h)) • LaurentSeries.seriesOperator hL (single (-1 : ℤ) (1 : ℂ) * a) u =
      ∑ n ∈ Icc (-((B : ℤ) + 1)) B, ∑ q ∈ Icc (-(3 * (B : ℤ) + 3)) (3 * B + 3),
        a.coeff (n + 1) • (if 0 ≤ q then J.pairMode hκn b (n - q) q u
          else J.pairMode hκn b q (n - q) u) := by
    rw [LaurentSeries.seriesOperator_apply_eq_sum hL hc (hi := (B : ℤ))
      (fun n hn => hL₀ n (by omega)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [mem_Icc] at hn
    have h1 := coeff_single_mul_add (r := (1 : ℂ)) (b := (-1 : ℤ)) (a := n + 1) (x := a)
    rw [one_mul, add_neg_cancel_right] at h1
    rw [h1, ← Finset.smul_sum, smul_comm]
    congr 1
    rw [Currents.sugawara, LinearMap.smul_apply, smul_smul,
      mul_inv_cancel₀ (mul_ne_zero two_ne_zero hℓ), one_smul,
      J.sugawaraSum_apply_eq_sum hκn b hκs n (Int.natCast_nonneg N) hv
        (a := n - (3 * B + 3)) (c := n + (3 * B + 3)) (by omega) (by omega)]
    refine Finset.sum_nbij' (fun p => n - p) (fun q => n - q) ?_ ?_ (fun p _ => by simp)
      (fun q _ => by simp) fun p _ => ?_
    · intro p hp
      simp only [mem_Icc] at hp ⊢
      omega
    · intro q hq
      simp only [mem_Icc] at hq ⊢
      omega
    · rw [orderedPair_eq (hκs := hκs) hκn b J n p, sub_sub_cancel]
      split_ifs <;> rfl
  rw [hsum, Finset.sum_comm]
  have hpair : ∀ p q, J.pairMode hκn b p q u =
      ∑ β₀, J.mode p (b β₀) (J.mode q (b' β₀) u) := fun p q => by
    simp [Currents.pairMode, LinearMap.sum_apply, Module.End.mul_apply, b']
  -- the mode on the right is that of one monomial, the other side a loop
  have hright : ∀ q : ℤ, (N : ℤ) ≤ q → ∀ p, J.pairMode hκn b p q u = 0 := fun q hq p =>
    J.pairMode_apply_eq_zero hκn b (hv q hq)
  have hneg : ∀ q : ℤ, q < 0 → ∀ x,
      ∑ n ∈ Icc (-((B : ℤ) + 1)) B, a.coeff (n + 1) • J.mode (n - q) x u =
        ρ.toLieHom (loop hκ hκs ((a * single (-q - 1) 1) ⊗ₜ x)) u := by
    intro q hq x
    have hlo : ∀ k < -(B : ℤ) - 1 - q, (a * single (-q - 1) (1 : ℂ)).coeff k = 0 := fun k hk =>
      LaurentSeries.coeff_mul_eq_zero_of_lt (a := -(B : ℤ)) (b := -q - 1)
        (fun j hj => ha j (by omega)) (fun j hj => coeff_single_of_ne hj.ne) (by omega)
    rw [loop_apply_eq_sum ρ (N := (N : ℤ)) (fun d hd => hu d x hd) hlo (hi := (B : ℤ) - q)
      (by omega)]
    refine Finset.sum_nbij' (fun n => n - q) (fun k => k + q) ?_ ?_ (fun n _ => by simp)
      (fun k _ => by simp) fun n _ => ?_
    · intro n hn
      simp only [mem_Icc] at hn ⊢
      omega
    · intro k hk
      simp only [mem_Icc] at hk ⊢
      omega
    · have h1 := coeff_single_mul_add (r := (1 : ℂ)) (b := -q - 1) (a := n + 1) (x := a)
      rw [one_mul, show n + 1 + (-q - 1) = n - q by ring, mul_comm] at h1
      rw [h1]
      rfl
  set K := range M₀
  rw [show Icc (-(3 * (B : ℤ) + 3)) (3 * B + 3) =
      (Icc (-(3 * (B : ℤ) + 3)) (-1)) ∪ (Icc (0 : ℤ) (3 * B + 3)) by
        ext q; simp only [mem_Icc, mem_union]; omega,
    Finset.sum_union (Finset.disjoint_left.2 fun q hq hq' => by
      simp only [mem_Icc] at hq hq'; omega), add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · -- non-negative modes on the right
    rw [← Finset.sum_subset (s₁ := K.map Nat.castEmbedding) (s₂ := Icc (0 : ℤ) (3 * B + 3))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun q hq => ?_
      simp only [K, mem_range] at hq
      simp only [Nat.castEmbedding_apply, if_pos (Int.natCast_nonneg q), hpair, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β₀ _ => ?_
      set w := ρ.toLieHom (loop hκ hκs (single (q : ℤ) (1 : ℂ) ⊗ₜ b' β₀)) u
      obtain ⟨Nw, hNw⟩ := hρ w
      set c := a * single (-((q : ℤ) + 1)) (1 : ℂ)
      have hlo : ∀ k < -(B : ℤ) - 1 - q, c.coeff k = 0 := fun k hk =>
        LaurentSeries.coeff_mul_eq_zero_of_lt (a := -(B : ℤ)) (b := -((q : ℤ) + 1))
          (fun j hj => ha j (by omega)) (fun j hj => coeff_single_of_ne hj.ne) (by omega)
      have hbig : ∀ n, (B : ℤ) < n → J.mode (n - q) (b β₀) w = 0 := by
        intro n hn
        have hc1 := LinearMap.congr_fun (J.commutator (n - q) q (b β₀) (b' β₀)) u
        simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply,
          LinearMap.smul_apply, Module.End.one_apply, sub_add_cancel] at hc1
        rw [hv (n - q) (by omega), map_zero, sub_zero, hv n (by omega), if_neg (by omega),
          zero_smul, add_zero] at hc1
        exact hc1
      rw [loop_apply_eq_sum ρ (fun d hd => hNw d _ hd) hlo (hi := (B : ℤ) - q + Nw.natAbs)
        (by omega), ← Finset.sum_subset (s₁ := Icc (-(B : ℤ) - 1 - q) ((B : ℤ) - q))
        (s₂ := Icc (-(B : ℤ) - 1 - q) ((B : ℤ) - q + Nw.natAbs))
        (fun k hk => by simp only [mem_Icc] at hk ⊢; omega) fun k hk hk' => by
          simp only [mem_Icc] at hk hk'
          have := hbig (k + q) (by omega)
          rw [add_sub_cancel_right] at this
          show c.coeff k • J.mode k _ w = 0
          rw [this, smul_zero]]
      refine Finset.sum_nbij' (fun n => n - (q : ℤ)) (fun k => k + (q : ℤ)) ?_ ?_
        (fun n _ => by simp) (fun k _ => by simp) fun n _ => ?_
      · intro n hn
        simp only [mem_Icc] at hn ⊢
        omega
      · intro k hk
        simp only [mem_Icc] at hk ⊢
        omega
      · have h1 := coeff_single_mul_add (r := (1 : ℂ)) (b := -((q : ℤ) + 1)) (a := n + 1) (x := a)
        rw [one_mul, show n + 1 + -((q : ℤ) + 1) = n - q by ring, mul_comm] at h1
        rw [h1]
        rfl
    · intro q hq
      simp only [K, mem_map, mem_range, Nat.castEmbedding_apply] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      simp only [mem_Icc]
      omega
    · intro q hq hq'
      simp only [mem_Icc] at hq
      refine Finset.sum_eq_zero fun n _ => ?_
      rw [if_pos hq.1, hright q ?_, smul_zero]
      by_contra hlt
      exact hq' (Finset.mem_map.2 ⟨q.toNat, Finset.mem_range.2 (by omega), by
        simp only [Nat.castEmbedding_apply]; omega⟩)
  · -- negative modes on the left
    rw [← Finset.sum_subset (s₁ := K.image fun q : ℕ => -((q : ℤ) + 1))
      (s₂ := Icc (-(3 * (B : ℤ) + 3)) (-1))]
    · rw [Finset.sum_image (fun p _ q _ e => by omega)]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [if_neg (show ¬0 ≤ -((q : ℤ) + 1) by omega), hpair, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β₀ _ => ?_
      have h1 := hneg (-((q : ℤ) + 1)) (by omega) (b' β₀)
      rw [show -(-((q : ℤ) + 1)) - 1 = q by ring] at h1
      rw [← h1, map_sum]
      exact Finset.sum_congr rfl fun n _ => (map_smul _ _ _).symm
    · intro q hq
      simp only [K, mem_image, mem_range] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      simp only [mem_Icc]
      omega
    · intro q hq hq'
      simp only [mem_Icc] at hq
      refine Finset.sum_eq_zero fun n _ => ?_
      have hqM : q ≤ -((M₀ : ℤ) + 1) := by
        by_contra hlt
        exact hq' (Finset.mem_image.2 ⟨(-q - 1).toNat, Finset.mem_range.2 (by omega), by omega⟩)
      rw [if_neg (by omega)]
      by_cases hn : n + 1 < -(lo : ℤ)
      · rw [ha _ hn, zero_smul]
      · rw [hright (n - q) (by omega), smul_zero]

end OnePoint

section Tuples

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ι → Type*} [∀ i, AddCommGroup (H i)]
  [∀ i, Module ℂ (H i)] (ρ : ∀ i, LevelModule hκ hκs ℓ (H i))

/-- The product of two tuples of loops summed over a basis and its dual. -/
def pairAction : (ι → LaurentSeries ℂ) →ₗ[ℂ] (ι → LaurentSeries ℂ) →ₗ[ℂ]
    Module.End ℂ (⨂[ℂ] i, H i) :=
  ∑ β₀, (LinearMap.mul ℂ (Module.End ℂ (⨂[ℂ] i, H i))).compl₁₂
    ((tupleAction ρ).flip (b β₀)) ((tupleAction ρ).flip (κ.dualBasis hκn b β₀))

/-- The summed product as a formula. -/
theorem pairAction_apply (c d : ι → LaurentSeries ℂ) :
    pairAction hκn b ρ c d =
      ∑ β₀, tupleAction ρ c (b β₀) * tupleAction ρ d (κ.dualBasis hκn b β₀) := by
  simp [pairAction]

/-- The two orders differ by the residue pairing. -/
theorem pairAction_comm (c d : ι → LaurentSeries ℂ) :
    pairAction hκn b ρ c d =
      pairAction hκn b ρ d c + (Fintype.card β * pairingSum c d * ℓ) • 1 := by
  have hswap := LinearMap.BilinForm.sum_apply_dualBasis_comm hκn hκs b
    ((LinearMap.mul ℂ (Module.End ℂ (⨂[ℂ] i, H i))).compl₁₂ (tupleAction ρ d) (tupleAction ρ c))
  simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply'] at hswap
  rw [pairAction_apply, pairAction_apply, hswap, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun β₀ _ => CFT.Propagation.tupleAction_comm ρ c d (b β₀)
      (κ.dualBasis hκn b β₀), Finset.sum_add_distrib, ← map_sum,
    LinearMap.BilinForm.sum_lie_dualBasis_self hκn hκs b, map_zero, zero_add, ← Finset.sum_smul]
  congr 1
  rw [← Finset.sum_mul, ← Finset.sum_mul, LinearMap.BilinForm.sum_apply_dualBasis_self hκn hκs b,
    pairingSum_apply]

/-- A loop at one point, twice. -/
theorem pairAction_single_single (i : ι) (c d : LaurentSeries ℂ) :
    pairAction hκn b ρ (Pi.single i c) (Pi.single i d) = factorMap H i
      (∑ β₀, (ρ i).toLieHom (loop hκ hκs (c ⊗ₜ b β₀)) *
        (ρ i).toLieHom (loop hκ hκs (d ⊗ₜ κ.dualBasis hκn b β₀))) := by
  simp only [pairAction_apply, tupleAction_single, loopMap_apply, factorMap_mul, map_sum]

variable (hρ : ∀ i, IsSmoothModule (ρ i)) (h : ℂ) {E : Submodule ℂ (ι → LaurentSeries ℂ)}
  {base : ι → ι} {a : ι → LaurentSeries ℂ} {η : ι → ℕ → ι → LaurentSeries ℂ}
  {σ : ι → LaurentSeries ℂ}

/-- **On blocks the Sugawara operator of a global vector field is a number**: the level times the
dimension over twelve times `ℓ + h`, times the sum of the residues with the projective
connection. -/
theorem apply_tupleOperator_eq_smul (hℓ : ℓ + h ≠ 0)
    (hL : ∀ i, ∀ v, ∃ N : ℤ, ∀ n, N < n → (currents (ρ i) (hρ i)).sugawara hκn b hκs h n v = 0)
    (hE : IsFieldData E base a η) (hσ0 : ∀ j, ∀ n < 0, (σ j).coeff n = 0)
    (hσ : ∀ j (k : ℕ), (σ j).coeff (k : ℤ) =
      6 * ∑ m ∈ Finset.range (k + 1), (m + 1 : ℂ) * (η j m j).coeff ((k : ℤ) - m))
    {Φ : Module.Dual ℂ (⨂[ℂ] i, H i)} (hΦ : Φ ∈ (tupleRelations ρ E).dualAnnihilator)
    (w : ⨂[ℂ] i, H i) :
    Φ (tupleOperator H
        (fun i => LaurentSeries.seriesOperator (hL i) (single (-1 : ℤ) (1 : ℂ) * a i)) w) =
      ℓ * Fintype.card β / (ℓ + h) / 12 * (∑ j, (σ j * a j).coeff (-1)) * Φ w := by
  set T := tupleOperator H
    (fun i => LaurentSeries.seriesOperator (hL i) (single (-1 : ℤ) (1 : ℂ) * a i))
  set S : ℂ := ∑ j, (σ j * a j).coeff (-1)
  suffices hmain : Φ.comp T = (ℓ * Fintype.card β / (ℓ + h) / 12 * S) • Φ from
    LinearMap.congr_fun hmain w
  refine PiTensorProduct.ext (MultilinearMap.ext fun u => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    smul_eq_mul]
  set v := PiTensorProduct.tprod ℂ u
  obtain ⟨P⟩ := hE.nonempty_reduction
  choose Ni hNi using fun i => hρ i (u i)
  set N : ℕ := ∑ i, (Ni i).toNat with hN
  have hNle : ∀ i, Ni i ≤ N := fun i => by
    have := Finset.single_le_sum (f := fun i => (Ni i).toNat) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  set lo : ℕ := ∑ i, (-(a i).order).toNat with hlo
  have ha : ∀ i, ∀ k < -(lo : ℤ), (a i).coeff k = 0 := fun i k hk => by
    refine coeff_eq_zero_of_lt_order ?_
    have := Finset.single_le_sum (f := fun i => (-(a i).order).toNat) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  set M : ℕ := N + lo + 1 with hM
  -- tuples without terms of low order kill the vector
  have high : ∀ t : ι → LaurentSeries ℂ, (∀ i, ∀ k < (N : ℤ), (t i).coeff k = 0) → ∀ x,
      tupleAction ρ t x v = 0 := fun t ht x => by
    rw [tupleAction_apply, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [loopMap_apply, factorMap_tprod,
      hNi i (t i) x fun k hk => ht i k (lt_of_lt_of_le hk (hNle i))]
    exact (PiTensorProduct.tprod ℂ).map_coord_zero i (Function.update_self ..)
  have highRight : ∀ c t, (∀ i, ∀ k < (N : ℤ), (t i).coeff k = 0) →
      pairAction hκn b ρ c t v = 0 := fun c t ht => by
    simp [pairAction_apply, LinearMap.sum_apply, high t ht]
  -- functions on the left are killed by the form
  have hkill : ∀ f ∈ E, ∀ t, Φ (pairAction hκn b ρ f t v) = 0 := fun f hf t => by
    rw [Submodule.mem_dualAnnihilator] at hΦ
    simp only [pairAction_apply, LinearMap.sum_apply, Module.End.mul_apply, map_sum]
    exact Finset.sum_eq_zero fun β₀ _ => hΦ _ (Submodule.subset_span ⟨f, hf, _, _, rfl⟩)
  have hswap : ∀ c d, Φ (pairAction hκn b ρ c d v) = Φ (pairAction hκn b ρ d c v) +
      Fintype.card β * pairingSum c d * ℓ * Φ v := fun c d => by
    rw [pairAction_comm, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
      map_add, map_smul, smul_eq_mul]
  set up : ι → ℕ → ι → LaurentSeries ℂ := fun j k => Pi.single j (a j * single (k : ℤ) 1) with hup
  set down : ι → ℕ → ι → LaurentSeries ℂ := fun j k =>
    Pi.single j (a j * single (-((k : ℤ) + 1)) 1) with hdown
  have hT : (2 * (ℓ + h)) * Φ (T v) =
      ∑ i, ∑ q ∈ range M, Φ (pairAction hκn b ρ (down i q) (monomialAt i (q : ℤ)) v) +
        ∑ i, ∑ q ∈ range M,
          Φ (pairAction hκn b ρ (monomialAt i (-((q : ℤ) + 1))) (up i q) v) := by
    rw [← smul_eq_mul, ← map_smul, ← Finset.sum_add_distrib]
    simp only [T, tupleOperator_apply, LinearMap.sum_apply, Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hup, hdown, monomialAt, pairAction_single_single, factorMap_tprod,
      LinearMap.sum_apply, Module.End.mul_apply, v]
    rw [← MultilinearMap.map_update_smul,
      seriesOperator_sugawara_apply hκn b (ρ i) (hρ i) h hℓ (hL i) (N := N)
        (fun c x hc => hNi i c x fun k hk => hc k (lt_of_lt_of_le hk (hNle i))) (ha i)
        (M₀ := M) (by omega),
      MultilinearMap.map_update_add, map_add]
    simp only [MultilinearMap.map_update_sum, map_sum]
  -- the negative monomials reduced
  have hφω : ∀ c, Φ (pairAction hκn b ρ (P.φ c)
      (∑ j, ∑ k ∈ range M, (P.ω c j).coeff (k : ℤ) • up j k) v) =
      Fintype.card β * pairingSum (P.φ c) (a * P.ω c) * ℓ * Φ v := by
    intro c
    have hdiff : ∀ i, ∀ k < (N : ℤ),
        ((a * P.ω c - ∑ j, ∑ k ∈ range M, (P.ω c j).coeff (k : ℤ) • up j k) i).coeff k = 0 := by
      intro i k hk
      have hsum : (∑ j, ∑ k ∈ range M, (P.ω c j).coeff (k : ℤ) • up j k) i =
          a i * LaurentSeries.truncation (P.ω c i) 0 ((M : ℤ) - 1) := by
        simp only [Finset.sum_apply, Pi.smul_apply, hup]
        rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj])
          (fun hi => absurd (Finset.mem_univ i) hi), LaurentSeries.truncation,
          show Finset.Icc (0 : ℤ) ((M : ℤ) - 1) = (Finset.range M).map Nat.castEmbedding by
            ext q
            simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
            constructor
            · exact fun hq => ⟨q.toNat, by omega, by omega⟩
            · rintro ⟨p, hp, rfl⟩
              omega,
          Finset.sum_map, Finset.mul_sum]
        simp [series_mul_smul]
      rw [Pi.sub_apply, hsum, Pi.mul_apply, ← mul_sub]
      exact LaurentSeries.coeff_mul_eq_zero_of_lt (ha i)
        (fun q hq => LaurentSeries.coeff_sub_truncation (P.ω_mem c i) hq) (by omega)
    have h0 := congrArg Φ (highRight (P.φ c) _ hdiff)
    rw [map_sub, LinearMap.sub_apply, map_sub, map_zero, sub_eq_zero] at h0
    rw [← h0, hswap, hkill _ (hE.mul_holomorphic _ (P.ω_mem c) (P.residue_ω c)), zero_add]
  -- the regular parts, moved to the right
  set cross : ι → ℕ → ι → LaurentSeries ℂ :=
    fun i r => ∑ j, ∑ k ∈ range M, (P.R j k i).coeff (r : ℤ) • up j k with hcross
  have hR : ∑ j, ∑ k ∈ range M, Φ (pairAction hκn b ρ (P.R j k) (up j k) v) =
      ∑ i, ∑ r ∈ range M, Φ (pairAction hκn b ρ (cross i r) (monomialAt i (r : ℤ)) v) +
        Fintype.card β * (∑ j, ∑ k ∈ range M, pairingSum (P.R j k) (up j k)) * ℓ * Φ v := by
    have htail : ∀ j k, Φ (pairAction hκn b ρ (up j k) (P.R j k) v) = ∑ i, ∑ r ∈ range M,
        (P.R j k i).coeff (r : ℤ) *
          Φ (pairAction hκn b ρ (up j k) (monomialAt i (r : ℤ)) v) := by
      intro j k
      have hdiff : ∀ i, ∀ q < (N : ℤ), ((P.R j k -
          ∑ i, ∑ r ∈ range M, (P.R j k i).coeff (r : ℤ) • monomialAt i (r : ℤ)) i).coeff q = 0 := by
        intro i q hq
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, coeff_sub, HahnSeries.coeff_sum,
          HahnSeries.coeff_smul, smul_eq_mul]
        rw [Finset.sum_eq_single i (fun l _ hl => by simp [monomialAt, Ne.symm hl])
          (fun hi => absurd (Finset.mem_univ i) hi)]
        by_cases hq0 : q < 0
        · rw [P.R_mem j k i q hq0, Finset.sum_eq_zero fun r _ => by
            rw [monomialAt, Pi.single_eq_same, coeff_single_of_ne (by omega), mul_zero], sub_zero]
        · rw [Finset.sum_eq_single q.toNat (fun r _ hr => by
            rw [monomialAt, Pi.single_eq_same, coeff_single_of_ne (by omega), mul_zero])
            (fun hr => absurd (Finset.mem_range.2 (by omega)) hr)]
          rw [monomialAt, Pi.single_eq_same, Int.toNat_of_nonneg (by omega : 0 ≤ q),
            coeff_single_same, mul_one, sub_self]
      have h0 := congrArg Φ (highRight (up j k) _ hdiff)
      rw [map_sub, LinearMap.sub_apply, map_sub, map_zero, sub_eq_zero] at h0
      rw [h0]
      simp [map_sum, LinearMap.sum_apply]
    simp only [hswap (P.R _ _), htail, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    simp only [hcross, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm]
    exact Finset.sum_comm
  have hup' : ∀ i, ∑ q ∈ range M, Φ (pairAction hκn b ρ (monomialAt i (-((q : ℤ) + 1))) (up i q) v)
      = ∑ q ∈ range M, ((∑ c, (P.ω c i).coeff (q : ℤ) * Φ (pairAction hκn b ρ (P.φ c) (up i q) v)) -
          Φ (pairAction hκn b ρ (P.R i q) (up i q) v)) := by
    intro i
    refine Finset.sum_congr rfl fun q _ => ?_
    have h0 := hkill _ (P.mem i q) (up i q)
    simp only [map_add, map_sub, map_sum, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h0
    linear_combination h0
  -- what is left has functions on the left
  set form : ι → ℕ → ι → LaurentSeries ℂ := fun i r => a * P.form i r
  have hform : ∀ i r, r < M →
      Φ (pairAction hκn b ρ (down i r - cross i r) (monomialAt i (r : ℤ)) v) =
      Φ (pairAction hκn b ρ (form i r) (monomialAt i (r : ℤ)) v) := by
    intro i r hr
    set D := form i r - (down i r - cross i r) with hD
    have hdiff : ∀ j, ∀ q < (N : ℤ) + 1, (D j).coeff q = 0 := by
      intro j q hq
      set Rs : LaurentSeries ℂ := HahnSeries.ofSuppBddBelow
        (fun n : ℤ => if 0 ≤ n then (P.R j n.toNat i).coeff (r : ℤ) else 0)
        ⟨0, fun _ hn => le_of_not_gt fun hlt => hn (if_neg (not_le.2 hlt))⟩ with hRs
      have hcr : cross i r j =
          a j * ∑ k ∈ range M, (P.R j k i).coeff (r : ℤ) • single (k : ℤ) 1 := by
        simp only [hcross, hup, Finset.sum_apply, Pi.smul_apply, Finset.mul_sum, series_mul_smul]
        rw [Finset.sum_eq_single j (fun l _ hl => by simp [Ne.symm hl])
          (fun hj => absurd (Finset.mem_univ j) hj)]
        simp
      have hdn : down i r j = a j * monomialAt i (-((r : ℤ) + 1)) j := by
        simp only [hdown, monomialAt]
        rcases eq_or_ne j i with rfl | hji
        · simp
        · simp [hji]
      have hDj : D j =
          -(a j * (Rs - ∑ k ∈ range M, (P.R j k i).coeff (r : ℤ) • single (k : ℤ) 1)) := by
        simp only [hD, form, Pi.sub_apply, Pi.mul_apply, hcr, hdn]
        show a j * (monomialAt i (-((r : ℤ) + 1)) j - Rs) - _ = _
        ring
      rw [hDj, coeff_neg, LaurentSeries.coeff_mul_eq_zero_of_lt (ha j) (b := (M : ℤ))
        (fun p hp => ?_) (by omega), neg_zero]
      simp only [coeff_sub, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul]
      show (if 0 ≤ p then (P.R j p.toNat i).coeff (r : ℤ) else 0) - _ = (0 : ℂ)
      by_cases hp0 : 0 ≤ p
      · rw [if_pos hp0, Finset.sum_eq_single p.toNat (fun k _ hk => by
          rw [coeff_single_of_ne (by omega), mul_zero])
          (fun hk => absurd (Finset.mem_range.2 (by omega)) hk), Int.toNat_of_nonneg hp0,
          coeff_single_same, mul_one, sub_self]
      · rw [if_neg hp0, Finset.sum_eq_zero fun k _ => by
          rw [coeff_single_of_ne (by omega), mul_zero], sub_zero]
    have h0 : Φ (pairAction hκn b ρ D (monomialAt i (r : ℤ)) v) = 0 := by
      rw [hswap, highRight _ D (fun j q hq => hdiff j q (by omega)), map_zero, zero_add]
      have hp0 : pairingSum D (monomialAt i (r : ℤ)) = 0 := by
        rw [pairingSum_apply]
        refine Finset.sum_eq_zero fun j _ => LaurentSeries.coeff_mul_eq_zero_of_lt
          (a := (N : ℤ) + 1) (b := 0) (fun q hq => ?_) (fun q hq => ?_) (by omega)
        · show (q : ℂ) * (D j).coeff q = 0
          rw [hdiff j q hq, mul_zero]
        · rcases eq_or_ne j i with rfl | hji
          · rw [monomialAt, Pi.single_eq_same, coeff_single_of_ne (by omega)]
          · simp [monomialAt, hji]
      rw [hp0]
      simp
    rw [hD, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, map_sub, sub_eq_zero] at h0
    exact h0.symm
  have hzero :
      ∑ i, ∑ r ∈ range M, Φ (pairAction hκn b ρ (form i r) (monomialAt i (r : ℤ)) v) = 0 := by
    rw [Finset.sum_comm, hM, Finset.sum_range_succ', Finset.sum_eq_zero, zero_add]
    · have hsplit : ∀ i, Φ (pairAction hκn b ρ (form i 0) (monomialAt i ((0 : ℕ) : ℤ)) v) =
          Φ (pairAction hκn b ρ (form (base i) 0) (monomialAt i ((0 : ℕ) : ℤ)) v) := fun i => by
        have h0 := hkill _ (P.mul_form_sub_mem hE i) (monomialAt i ((0 : ℕ) : ℤ))
        rw [mul_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, map_sub, sub_eq_zero] at h0
        exact h0
      simp only [hsplit]
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image base) (g := base)
        fun i hi => Finset.mem_image_of_mem _ hi]
      refine Finset.sum_eq_zero fun c hc => ?_
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hc
      rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]]
      rw [← map_sum, ← LinearMap.sum_apply, ← map_sum]
      set one : ι → LaurentSeries ℂ :=
        fun j => single (0 : ℤ) (if base j = base c then (1 : ℂ) else 0)
      have hone : ∑ i with base i = base c, monomialAt i ((0 : ℕ) : ℤ) = one := by
        funext j
        simp only [Finset.sum_apply, monomialAt, Nat.cast_zero, one, Finset.sum_filter]
        rw [Finset.sum_eq_single j (fun l _ hl => by simp [Ne.symm hl])
          (fun hj => absurd (Finset.mem_univ j) hj)]
        split_ifs <;> simp
      rw [hone, hswap, hkill one (hE.indicator_mem c), zero_add]
      have hp0 : pairingSum (form (base c) 0) one = 0 := by
        rw [pairingSum_eq, neg_eq_zero]
        have hd : differential one = 0 := funext fun j => by
          have : LaurentSeries.eulerDerivation ℂ (one j) = 0 := by
            ext n
            rcases eq_or_ne n 0 with rfl | hn
            · simp [LaurentSeries.coeff_eulerDerivation]
            · simp [LaurentSeries.coeff_eulerDerivation, one, coeff_single_of_ne hn]
          show single (-1 : ℤ) (1 : ℂ) * _ = 0
          rw [this, mul_zero]
        rw [hd, map_zero]
      rw [hp0]
      simp
    · exact fun r _ => Finset.sum_eq_zero fun i _ => hkill _ (P.mul_form_mem hE i r) _
  have hscal := P.scalar_eq hE hσ0 hσ (M := M) fun j n hn => ha j n (by omega)
  have hAB : ∑ i, ∑ q ∈ range M, Φ (pairAction hκn b ρ (down i q) (monomialAt i (q : ℤ)) v) -
      ∑ i, ∑ r ∈ range M, Φ (pairAction hκn b ρ (cross i r) (monomialAt i (r : ℤ)) v) = 0 := by
    rw [← Finset.sum_sub_distrib, ← hzero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [← hform i r (Finset.mem_range.1 hr), map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
      map_sub]
  have hC : ∑ i, ∑ q ∈ range M,
      ∑ c, (P.ω c i).coeff (q : ℤ) * Φ (pairAction hκn b ρ (P.φ c) (up i q) v) =
      Fintype.card β * (∑ c, pairingSum (P.φ c) (a * P.ω c)) * ℓ * Φ v := by
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm, Finset.mul_sum,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← hφω c]
    simp [map_sum, LinearMap.sum_apply]
  have hfinal : (2 * (ℓ + h)) * Φ (T v) = Fintype.card β * (S / 6) * ℓ * Φ v := by
    rw [hT, Finset.sum_congr rfl fun i _ => hup' i]
    simp only [Finset.sum_sub_distrib]
    rw [hC, hR, ← hscal]
    simp only [hup]
    linear_combination hAB
  field_simp
  linear_combination 6 * hfinal

end Tuples

end FarTopology.ConformalBlocks.Connection

end
