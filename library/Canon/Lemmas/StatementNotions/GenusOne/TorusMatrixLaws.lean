/-
The laws of the R-matrix with one leg in the quantum group, from those of the quasi-R-matrix.
-/
import Canon.Lemmas.StatementNotions.GenusOne.TorusMatrix

/-!
# The laws of the R-matrix with one leg in the quantum group

The laws of the quasi-R-matrix in each height, summed over the heights and combined with the torus
part, give those of the matrices of `R` and of `R₂₁`.

## Main results

* `HalfRMatrix.IsQuasi.lowerMatrix_mul_comulMatrix`,
  `HalfRMatrix.IsQuasi.upperMatrix_mul_comulOpMatrix`: they exchange the two coproducts.
* `HalfRMatrix.IsQuasi.lowerMatrix_tensor`, `HalfRMatrix.IsQuasi.upperMatrix_tensor`: the matrices
  on a tensor product.
* `HalfRMatrix.IsQuasi.lowerMatrix_unit`, `HalfRMatrix.IsQuasi.upperMatrix_unit`: the matrices on
  the unit object.
-/

open CategoryTheory MonoidalCategory TensorProduct Finset
open QuantumGroup ChainFactorization
open ShortProofs.CharacterVariety.Model

noncomputable section

namespace StatementNotions.GenusOne

open Uq (latticeSpecialization)

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The coproducts of `E_i` and of `F_i` with the first leg on `V`. -/
private def comulMatrix (V : FreeLusztigRep G ℂ q) : I ⊕ I →
    Module.End ℂ V.obj.V ⊗[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q :=
  Sum.elim
    (fun i => V.obj.ρ (RestrictedUq.E _ ℂ q i 1) ⊗ₜ Uq.latticeSpecialization.K ℂ _ q (G.root i) +
      1 ⊗ₜ Uq.latticeSpecialization.E ℂ _ q i)
    fun i => V.obj.ρ (RestrictedUq.F _ ℂ q i 1) ⊗ₜ 1 +
      V.obj.ρ (RestrictedUq.K _ ℂ q (-G.latticeDatum.root i)) ⊗ₜ Uq.latticeSpecialization.F ℂ _ q i

/-- The opposite coproducts of `E_i` and of `F_i` with the first leg on `V`. -/
private def comulOpMatrix (V : FreeLusztigRep G ℂ q) : I ⊕ I →
    Module.End ℂ V.obj.V ⊗[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q :=
  Sum.elim
    (fun i => V.obj.ρ (RestrictedUq.K _ ℂ q (G.latticeDatum.root i)) ⊗ₜ
      Uq.latticeSpecialization.E ℂ _ q i + V.obj.ρ (RestrictedUq.E _ ℂ q i 1) ⊗ₜ 1)
    fun i => 1 ⊗ₜ Uq.latticeSpecialization.F ℂ _ q i +
      V.obj.ρ (RestrictedUq.F _ ℂ q i 1) ⊗ₜ Uq.latticeSpecialization.K ℂ _ q (-G.root i)

section Unit

/-- The elements of positive degree act by zero on the unit object. -/
theorem rho_unit_eq_zero {ι : Type*} {deg : ι → I →₀ ℕ}
    {u : ι → RestrictedUq (RootDatum.rootLattice G.cartan) ℂ q}
    {X : I → ℕ → RestrictedUq (RootDatum.rootLattice G.cartan) ℂ q}
    (hu : ∀ ν, Submodule.span ℂ (u '' {n | deg n = ν}) = Submodule.span ℂ
      {a | ∃ w : List (I × ℕ), (w.map fun p => Finsupp.single p.1 p.2).sum = ν ∧
        (w.map fun p => X p.1 p.2).prod = a}) {ε : ℤ} (hε : ε ≠ 0)
    (hX : ∀ i r x, ∀ v ∈ (𝟙_ (FreeLusztigRep G ℂ q)).obj.weight x,
      (𝟙_ (FreeLusztigRep G ℂ q)).obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (X i r)) v ∈
        (𝟙_ (FreeLusztigRep G ℂ q)).obj.weight (x + ε • r • G.root i)) (n : ι) (hn : deg n ≠ 0) :
    rootRep (𝟙_ (FreeLusztigRep G ℂ q)).obj (u n) = 0 := by
  refine (𝟙_ (FreeLusztigRep G ℂ q)).obj.linearMap_ext fun x v hv => ?_
  by_cases hx : x = 0
  · have h := rho_mem_weight hu hX n hv
    rw [hx, zero_add, weight_trivial_eq_bot _ fun h0 => hn ?_, Submodule.mem_bot] at h
    · exact h
    · refine LinearIndependent.restrict_scalars (R := ℕ) (K := ℤ) (fun m n h => by simpa using h)
        G.linearCombination_root_injective ?_
      rw [map_zero]
      exact (smul_eq_zero.1 h0).resolve_left hε
  · rw [weight_trivial_eq_bot _ hx, Submodule.mem_bot] at hv
    rw [hv, map_zero, map_zero]

/-- The torus part on the unit object. -/
theorem torusMatrix_unit : torusMatrix (𝟙_ (FreeLusztigRep G ℂ q)) = 1 := by
  refine ext_mul_proj fun x => ?_
  rw [torusMatrix_mul_proj, one_mul]
  by_cases hx : x = 0
  · rw [hx, neg_zero, latticeSpecialization.K_zero]
  · have h : (𝟙_ (FreeLusztigRep G ℂ q)).obj.proj x = 0 := LinearMap.ext fun v =>
      (Submodule.mem_bot ℂ).1 (weight_trivial_eq_bot (G := G) (q := q) _ hx ▸
        (𝟙_ (FreeLusztigRep G ℂ q)).obj.proj_mem x v)
    rw [h, TensorProduct.zero_tmul, TensorProduct.zero_tmul]

end Unit

namespace HalfRMatrix.IsQuasi

variable {P : HalfRMatrix G q} (hP : P.IsQuasi) (V : FreeLusztigRep G ℂ q)

include hP

/-- **The matrix of `R` exchanges the two coproducts.** -/
theorem lowerMatrix_mul_comulMatrix (s : I ⊕ I) :
    P.lowerMatrix V * comulMatrix V s = comulOpMatrix V s * P.lowerMatrix V := by
  obtain ⟨N, h0, hN⟩ := P.exists_lowerMatrix_eq V
  let φ : RestrictedUq (RootDatum.rootLattice G.cartan) ℂ q ⊗[ℂ]
      latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] _ :=
    Algebra.TensorProduct.map (rootRep V.obj) (AlgHom.id ℂ _)
  have hφ (a b) : φ (a ⊗ₜ b) = rootRep V.obj a ⊗ₜ b := rfl
  have h1 : (1 : Module.End ℂ V.obj.V) = V.obj.ρ (RestrictedUq.K _ ℂ q 0) := by
    rw [RestrictedUq.K_zero, map_one]
  have h2 : (1 : latticeSpecialization ℂ G.weightDatum q) = latticeSpecialization.K ℂ _ q 0 :=
    latticeSpecialization.K_zero.symm
  rw [hN N le_rfl]
  rcases s with i | i
  · refine (sum_mul_mul_eq φ.toRingHom hP.lower_zero h0 (hP.lower_E i) ?_).trans
      (congrArg (· * _) ?_)
    · change _ = φ _ * _
      rw [map_add, hφ, hφ, rootRep_E, (rootRep_K V i).2, comulMatrix, Sum.elim_inl, mul_add,
        torusMatrix_mul_E_tmul, h1, torusMatrix_mul_tmul_E, sub_self, zero_sub, ← h2, add_mul]
    · change φ _ = _
      rw [map_add, hφ, hφ, rootRep_E, (rootRep_K V i).1, add_comm]
      rfl
  · refine (sum_mul_mul_eq φ.toRingHom hP.lower_zero h0 (hP.lower_F i) ?_).trans
      (congrArg (· * _) ?_)
    · change _ = φ _ * _
      rw [map_add, hφ, hφ, rootRep_F, comulMatrix, Sum.elim_inr, mul_add, h2,
        torusMatrix_mul_F_tmul, torusMatrix_mul_tmul_F, neg_add_cancel, zero_add, ← h1, map_one,
        add_mul, add_comm]
    · change φ _ = _
      rw [map_add, hφ, hφ, rootRep_F, map_one]
      rfl

/-- **The matrix of `R₂₁` exchanges the two coproducts.** -/
theorem upperMatrix_mul_comulOpMatrix (s : I ⊕ I) :
    P.upperMatrix V * comulOpMatrix V s = comulMatrix V s * P.upperMatrix V := by
  obtain ⟨N, h0, hN⟩ := P.exists_upperMatrix_eq V
  let φ : RestrictedUq (RootDatum.rootLattice G.cartan) ℂ q ⊗[ℂ]
      latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] _ :=
    Algebra.TensorProduct.map (rootRep V.obj) (AlgHom.id ℂ _)
  have hφ (a b) : φ (a ⊗ₜ b) = rootRep V.obj a ⊗ₜ b := rfl
  have h1 : (1 : Module.End ℂ V.obj.V) = V.obj.ρ (RestrictedUq.K _ ℂ q 0) := by
    rw [RestrictedUq.K_zero, map_one]
  have h2 : (1 : latticeSpecialization ℂ G.weightDatum q) = latticeSpecialization.K ℂ _ q 0 :=
    latticeSpecialization.K_zero.symm
  rw [hN N le_rfl]
  rcases s with i | i
  · refine (sum_mul_mul_eq φ.toRingHom hP.upper_zero h0 (hP.upper_E i) ?_).trans
      (congrArg (· * _) ?_)
    · change _ = φ _ * _
      rw [map_add, hφ, hφ, rootRep_E, map_one, comulOpMatrix, Sum.elim_inl, mul_add, h2,
        torusMatrix_mul_E_tmul, torusMatrix_mul_tmul_E, sub_self, zero_sub, h1, add_mul]
    · change φ _ = _
      rw [map_add, hφ, hφ, rootRep_E, map_one, add_comm]
      rfl
  · refine (sum_mul_mul_eq φ.toRingHom hP.upper_zero h0 (hP.upper_F i) ?_).trans
      (congrArg (· * _) ?_)
    · change _ = φ _ * _
      rw [map_add, hφ, hφ, rootRep_F, (rootRep_K V i).1, comulOpMatrix, Sum.elim_inr, mul_add, h1,
        torusMatrix_mul_F_tmul, torusMatrix_mul_tmul_F, neg_add_cancel, zero_add, ← h2,
        add_mul, add_comm]
    · change φ _ = _
      rw [map_add, hφ, hφ, rootRep_F, (rootRep_K V i).2]
      rfl

omit V in
/-- **The matrix of `R` on a tensor product.** -/
theorem lowerMatrix_tensor (V W : FreeLusztigRep G ℂ q) : tensorValue P.lowerMatrix V W =
    leftFactor W.obj.V (P.lowerMatrix V) * rightFactor V.obj.V (P.lowerMatrix W) := by
  obtain ⟨N₁, h₁, hN₁⟩ := P.exists_lowerMatrix_eq V
  obtain ⟨N₂, h₂, hN₂⟩ := P.exists_lowerMatrix_eq W
  obtain ⟨N₃, -, hN₃⟩ := P.exists_lowerMatrix_eq (V ⊗ W)
  let N := max N₁ (max N₂ N₃)
  let A : ℕ → Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] latticeSpecialization ℂ G.weightDatum q :=
    fun n => ∑ s ∈ Words.level I n, leftFactor W.obj.V (P.lowerOn V s)
  let B : ℕ → Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] latticeSpecialization ℂ G.weightDatum q :=
    fun n => ∑ s ∈ Words.level I n, leftFactor W.obj.V (Slot.sc _
      (rootRep V.obj (RestrictedUq.K _ ℂ q (-Uq.multisetRoot G.cartan s)))) *
        rightFactor V.obj.V (P.lowerOn W s)
  have hA : ∀ n, N ≤ n → A n = 0 := fun n hn => Finset.sum_eq_zero fun s hs => by
    rw [h₁ s (Words.mem_level.1 hs ▸ (le_max_left _ _).trans hn), map_zero]
  have hB : ∀ n, N ≤ n → B n = 0 := fun n hn => Finset.sum_eq_zero fun s hs => by
    rw [h₂ s (Words.mem_level.1 hs ▸ ((le_max_left _ _).trans (le_max_right _ _)).trans hn),
      map_zero, mul_zero]
  have hA' : leftFactor W.obj.V (∑ m ∈ range N, ∑ s ∈ Words.level I m, P.lowerOn V s) =
      ∑ n ∈ range N, A n := by
    simp only [map_sum, A]
  have hB' : (∑ n ∈ range N, B n) * leftFactor W.obj.V (torusMatrix V) =
      leftFactor W.obj.V (torusMatrix V) *
        rightFactor V.obj.V (∑ m ∈ range N, ∑ s ∈ Words.level I m, P.lowerOn W s) := by
    simp only [map_sum, Finset.mul_sum, Finset.sum_mul, B, P.torusMatrix_mul_lowerOn]
  have key : (∑ n ∈ range N, A n) * (∑ n ∈ range N, B n) *
        (leftFactor W.obj.V (torusMatrix V) * rightFactor V.obj.V (torusMatrix W)) =
      leftFactor W.obj.V (P.lowerMatrix V) * rightFactor V.obj.V (P.lowerMatrix W) := by
    rw [hN₁ N (le_max_left _ _), hN₂ N ((le_max_left _ _).trans (le_max_right _ _)), map_mul,
      map_mul, hA', mul_assoc, ← mul_assoc (∑ n ∈ range N, B n), hB']
    simp only [mul_assoc]
  exact (hN₃ (2 * N) (by omega)).trans ((congrArg₂ (· * ·) ((Finset.sum_congr rfl fun m _ =>
    hP.lower_tensor V W m).trans (sum_antidiagonal_mul A B N hA hB)) (torusMatrix_tensor V W)).trans
      key)

omit V in
/-- **The matrix of `R₂₁` on a tensor product.** -/
theorem upperMatrix_tensor (V W : FreeLusztigRep G ℂ q) : tensorValue P.upperMatrix V W =
    rightFactor V.obj.V (P.upperMatrix W) * leftFactor W.obj.V (P.upperMatrix V) := by
  obtain ⟨N₁, h₁, hN₁⟩ := P.exists_upperMatrix_eq V
  obtain ⟨N₂, h₂, hN₂⟩ := P.exists_upperMatrix_eq W
  obtain ⟨N₃, -, hN₃⟩ := P.exists_upperMatrix_eq (V ⊗ W)
  let N := max N₁ (max N₂ N₃)
  let A : ℕ → Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] latticeSpecialization ℂ G.weightDatum q :=
    fun n => ∑ s ∈ Words.level I n, rightFactor V.obj.V (P.upperOn W s)
  let B : ℕ → Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] latticeSpecialization ℂ G.weightDatum q :=
    fun n => ∑ s ∈ Words.level I n, rightFactor V.obj.V (Slot.sc _
      (rootRep W.obj (RestrictedUq.K _ ℂ q (Uq.multisetRoot G.cartan s)))) *
        leftFactor W.obj.V (P.upperOn V s)
  have hA : ∀ n, N ≤ n → A n = 0 := fun n hn => Finset.sum_eq_zero fun s hs => by
    rw [h₂ s (Words.mem_level.1 hs ▸ ((le_max_left _ _).trans (le_max_right _ _)).trans hn),
      map_zero]
  have hB : ∀ n, N ≤ n → B n = 0 := fun n hn => Finset.sum_eq_zero fun s hs => by
    rw [h₁ s (Words.mem_level.1 hs ▸ (le_max_left _ _).trans hn), map_zero, mul_zero]
  have hA' : rightFactor V.obj.V (∑ m ∈ range N, ∑ s ∈ Words.level I m, P.upperOn W s) =
      ∑ n ∈ range N, A n := by
    simp only [map_sum, A]
  have hB' : (∑ n ∈ range N, B n) * rightFactor V.obj.V (torusMatrix W) =
      rightFactor V.obj.V (torusMatrix W) *
        leftFactor W.obj.V (∑ m ∈ range N, ∑ s ∈ Words.level I m, P.upperOn V s) := by
    simp only [map_sum, Finset.mul_sum, Finset.sum_mul, B, P.torusMatrix_mul_upperOn]
  have key : (∑ n ∈ range N, A n) * (∑ n ∈ range N, B n) *
        (rightFactor V.obj.V (torusMatrix W) * leftFactor W.obj.V (torusMatrix V)) =
      rightFactor V.obj.V (P.upperMatrix W) * leftFactor W.obj.V (P.upperMatrix V) := by
    rw [hN₁ N (le_max_left _ _), hN₂ N ((le_max_left _ _).trans (le_max_right _ _)), map_mul,
      map_mul, hA', mul_assoc, ← mul_assoc (∑ n ∈ range N, B n), hB']
    simp only [mul_assoc]
  exact (hN₃ (2 * N) (by omega)).trans ((congrArg₂ (· * ·) ((Finset.sum_congr rfl fun m _ =>
    hP.upper_tensor V W m).trans (sum_antidiagonal_mul A B N hA hB))
      ((torusMatrix_tensor V W).trans (commute_torusMatrix V W).eq.symm)).trans key)

omit V in
/-- **The matrix of `R` on the unit object.** -/
theorem lowerMatrix_unit : P.lowerMatrix (𝟙_ _) = 1 := by
  obtain ⟨N, -, hN⟩ := P.exists_lowerMatrix_eq (𝟙_ _)
  have h (s : Multiset I) (hs : s ≠ 0) : P.lowerOn (𝟙_ _) s = 0 := by
    rw [lowerOn_eq]
    refine finsum_eq_zero_of_forall_eq_zero fun n => ?_
    rw [rho_unit_eq_zero P.span_lower (ε := -1) (neg_ne_zero.2 one_ne_zero) (fun i r x v hv => by
      rw [RestrictedUq.ofRootLattice_F, neg_one_smul, ← sub_eq_add_neg]
      exact (𝟙_ (FreeLusztigRep G ℂ q)).obj.F_mem i r x v hv) n fun h0 => hs (by
        rw [← n.2, h0, map_zero]), TensorProduct.zero_tmul]
  rw [hN (N + 1) N.le_succ, torusMatrix_unit, mul_one, Finset.sum_eq_single 0 (fun m _ hm =>
      Finset.sum_eq_zero fun s hs => h s fun h0 => hm (by
        rw [← Words.mem_level.1 hs, h0, Multiset.card_zero])) (by simp), Words.level_zero,
    Finset.sum_singleton, lowerOn, hP.lower_zero]
  exact congrArg (· ⊗ₜ 1) (map_one (rootRep (𝟙_ (FreeLusztigRep G ℂ q)).obj))

omit V in
/-- **The matrix of `R₂₁` on the unit object.** -/
theorem upperMatrix_unit : P.upperMatrix (𝟙_ _) = 1 := by
  obtain ⟨N, -, hN⟩ := P.exists_upperMatrix_eq (𝟙_ _)
  have h (s : Multiset I) (hs : s ≠ 0) : P.upperOn (𝟙_ _) s = 0 := by
    rw [upperOn_eq]
    refine finsum_eq_zero_of_forall_eq_zero fun n => ?_
    rw [rho_unit_eq_zero P.span_raise (ε := 1) one_ne_zero (fun i r x v hv => by
      rw [RestrictedUq.ofRootLattice_E, one_smul]
      exact (𝟙_ (FreeLusztigRep G ℂ q)).obj.E_mem i r x v hv) n fun h0 => hs (by
        rw [← n.2, h0, map_zero]), TensorProduct.zero_tmul]
  rw [hN (N + 1) N.le_succ, torusMatrix_unit, mul_one, Finset.sum_eq_single 0 (fun m _ hm =>
      Finset.sum_eq_zero fun s hs => h s fun h0 => hm (by
        rw [← Words.mem_level.1 hs, h0, Multiset.card_zero])) (by simp), Words.level_zero,
    Finset.sum_singleton, upperOn, hP.upper_zero]
  exact congrArg (· ⊗ₜ 1) (map_one (rootRep (𝟙_ (FreeLusztigRep G ℂ q)).obj))

end HalfRMatrix.IsQuasi

end StatementNotions.GenusOne

end
