/-
The Weyl alcoves of the symplectic and of the orthogonal Lie algebras in standard coordinates.
-/
import Canon.Lemmas.RootSystem.HighestLong
import Canon.Lemmas.RootSystem.Walls.AlcoveWeights
import Canon.Lemmas.RootSystem.Walls.Maps
import Canon.Lemmas.Tilting.Vector.Classical

/-!
# The Weyl alcoves in the types `B`, `C` and `D`

The upper wall of the Weyl alcove of a simple Lie algebra is the wall of the highest root or of the
highest short root.  In the standard coordinates of the types `B`, `C` and `D` these are `ε_0`,
`2 ε_0` or `ε_0 + ε_1`, and the pairing with the coroot is read off the first two coordinates.

* `StandardCoordinates.weight_mem_alcove_iff_typeB`,
  `StandardCoordinates.weight_mem_alcove_iff_typeC`,
  `StandardCoordinates.weight_mem_alcove_iff_typeD`: the weights of the alcoves in coordinates.
-/

open Matrix

namespace QuantumGroup.CartanDatum.StandardCoordinates

section General

variable {I : Type*} [Fintype I] {C : CartanDatum I} {n : ℕ} (K : C.StandardCoordinates n)

/-- The vector of a simple root. -/
theorem vector_single [DecidableEq I] (i : I) : K.vector (Pi.single i 1) = K.root i := by
  rw [vector, Finset.sum_eq_single i, Pi.single_eq_same, one_smul]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_smul]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- The highest root has the length of a longest simple root, and its vector has nonnegative dot
products with the simple roots. -/
theorem vector_highestRoot (hC : C.IsSimple) {i₀ : I}
    (h₀ : ∀ i, K.root i ⬝ᵥ K.root i ≤ K.root i₀ ⬝ᵥ K.root i₀) :
    K.vector C.highestRoot ⬝ᵥ K.vector C.highestRoot = K.root i₀ ⬝ᵥ K.root i₀ ∧
      ∀ i, 0 ≤ K.root i ⬝ᵥ K.vector C.highestRoot := by
  classical
  have hθ := hC.1.isGreatest_highestRoot hC.2.1
  constructor
  · obtain ⟨i, hi⟩ := K.exists_vector_dotProduct_eq hC.2.1 hθ.1
    refine le_antisymm (hi ▸ h₀ i) ?_
    rw [← K.vector_single i₀, K.vector_dotProduct_le_iff hC.2.1]
    exact hC.1.rootNorm_le_rootNorm_highestRoot C hC.2.1 (C.single_mem_roots i₀)
  · refine K.isDominant_weight_iff.1 ?_
    rw [K.weight_vector]
    exact IsFiniteType.toWeight_nonneg_of_maximal (S := C.roots)
      (fun i _ hγ => C.rootReflection_mem_roots i hγ) ⟨hθ.1, fun _ hγ _ => hθ.2 hγ⟩

/-- The highest short root has the length of a shortest simple root, and its vector has nonnegative
dot products with the simple roots. -/
theorem vector_highestShortRoot (hC : C.IsSimple) {i₀ : I}
    (h₀ : ∀ i, K.root i₀ ⬝ᵥ K.root i₀ ≤ K.root i ⬝ᵥ K.root i) :
    K.vector C.highestShortRoot ⬝ᵥ K.vector C.highestShortRoot = K.root i₀ ⬝ᵥ K.root i₀ ∧
      ∀ i, 0 ≤ K.root i ⬝ᵥ K.vector C.highestShortRoot := by
  classical
  have hφ := hC.1.isGreatest_highestShortRoot hC.2.1
  constructor
  · obtain ⟨i, hi⟩ := K.exists_vector_dotProduct_eq hC.2.1 hφ.1.1
    refine le_antisymm ?_ (hi ▸ h₀ i)
    rw [← K.vector_single i₀, K.vector_dotProduct_le_iff hC.2.1]
    exact hφ.1.2 _ (C.single_mem_roots i₀)
  · refine K.isDominant_weight_iff.1 ?_
    rw [K.weight_vector]
    exact IsFiniteType.toWeight_nonneg_of_maximal (S := C.shortRoots)
      (fun i β hβ => ⟨C.rootReflection_mem_roots i hβ.1, fun γ hγ => by
        rw [rootNorm_rootReflection]
        exact hβ.2 γ hγ⟩) ⟨hφ.1, fun _ hγ _ => hφ.2 hγ⟩

/-- The pairing with the coroot of a root `β` of a weight shifted by the Weyl vector `ρ`, if `2 ρ`
is the weight of the vector `r`. -/
theorem corootPairing_weight_add_rho_mul (hI : C.IsIndecomposable) {β : I → ℤ} (hβ : β ∈ C.roots)
    {r : Fin n → ℤ} (hr : K.weight r = (2 : ℤ) • C.rho) (v : Fin n → ℤ) :
    C.corootPairing β (K.weight v + C.rho) * (K.vector β ⬝ᵥ K.vector β) =
      K.vector β ⬝ᵥ ((2 : ℤ) • v + r) := by
  classical
  have h := K.corootPairing_weight_mul hI hβ ((2 : ℤ) • v + r)
  rw [map_add, map_zsmul, hr, ← smul_add, C.corootPairing_smul_of_mem_roots hβ] at h
  exact mul_left_cancel₀ two_ne_zero (by linear_combination h)

/-- The lacing number is the ratio of the square lengths of the vectors of the highest root and the
highest short root. -/
theorem lacingNumber_mul_dotProduct (hC : C.IsSimple) :
    C.lacingNumber * (K.vector C.highestShortRoot ⬝ᵥ K.vector C.highestShortRoot) =
      K.vector C.highestRoot ⬝ᵥ K.vector C.highestRoot := by
  classical
  obtain ⟨j⟩ := hC.2.1.1
  have h1 := K.root_dotProduct_mul_form hC.2.1 C.highestShortRoot (K.vector C.highestShortRoot) j
  have h2 := K.root_dotProduct_mul_form hC.2.1 C.highestRoot (K.vector C.highestRoot) j
  rw [K.weight_vector] at h1 h2
  rw [show C.form _ _ = C.rootNorm C.highestShortRoot from rfl, hC.rootNorm_highestShortRoot] at h1
  rw [show C.form _ _ = C.rootNorm C.highestRoot from rfl, hC.rootNorm_highestRoot] at h2
  have hd : (2 * C.d j : ℤ) ≠ 0 := by
    have := C.d_pos j
    positivity
  exact mul_left_cancel₀ hd (by linear_combination h2 - C.lacingNumber * h1)

/-- The weight of a vector lies in the Weyl alcove at `ℓ` when its dot products with the simple
roots are nonnegative and its pairing with the upper wall is below the level of the wall. -/
theorem weight_mem_alcove_iff (hC : C.IsSimple) {ℓ : ℕ} {v : Fin n → ℤ} :
    K.weight v ∈ C.alcove ℓ ↔ (∀ i, 0 ≤ K.root i ⬝ᵥ v) ∧
      if C.lacingNumber ∣ ℓ then
        C.corootPairing C.highestRoot (K.weight v + C.rho) < (ℓ / C.lacingNumber : ℕ)
      else C.corootPairing C.highestShortRoot (K.weight v + C.rho) < ℓ := by
  rw [← K.isDominant_weight_iff, alcove]
  split_ifs
  · exact ⟨fun h => h.2.2, fun h => ⟨hC.1, hC.2.1, h⟩⟩
  · exact ⟨fun h => h.2.2, fun h => ⟨hC.1, hC.2.1, h⟩⟩

end General

open ClassicalSeries (B D eq_B_or_C_or_D)

variable {S : ClassicalSeries} {n : ℕ} (hS : S ≠ .A) (hn : S.minParam ≤ n)

variable {C : CartanDatum (Fin (S.rank n))} (hC : C.cartan = S.cartanMatrix n)

/-- Twice the Weyl vector in standard coordinates. -/
theorem ofSeries_weight_two_rho :
    (ofSeries hS hn hC).weight (fun l => 2 * ((n : ℤ) - l) -
      if S = B then 1 else if S = .C then 0 else 2) = (2 : ℤ) • C.rho := by
  funext i
  have h := (ofSeries hS hn hC).weight_apply_mul (fun l => 2 * ((n : ℤ) - l) -
      if S = B then 1 else if S = .C then 0 else 2) i
  refine mul_right_cancel₀ ((ofSeries hS hn hC).root_dotProduct_pos i).ne' (h.trans ?_)
  rw [Pi.smul_apply, show C.rho i = 1 from rfl, smul_eq_mul, mul_one, ofSeries_root]
  congr 1
  have hil := ClassicalSeries.lt_of_rankIndex hS i
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hil) with hi | hi
  · rw [ClassicalSeries.simpleRoot_dotProduct_self_of_lt hi,
      ClassicalSeries.simpleRoot_dotProduct_of_lt hi]
    push_cast
    ring
  · rw [ClassicalSeries.simpleRoot_dotProduct_self_last hS hn hi]
    have hi' : (n : ℤ) = i + 1 := by exact_mod_cast hi.symm
    rcases eq_B_or_C_or_D hS with rfl | rfl | rfl
    · rw [ClassicalSeries.simpleRoot_dotProduct_last (Or.inl rfl) hi]
      simp [hi']
    · rw [ClassicalSeries.simpleRoot_dotProduct_last (Or.inr rfl) hi]
      simp [hi']
    · have hn2 : 2 ≤ n := hn
      rw [ClassicalSeries.simpleRoot_dotProduct_fork rfl hi hn]
      simp [hi']
      omega

/-- The pairing of a shifted weight with the coroot of the dominant root of square length `1`. -/
theorem corootPairing_of_dotProduct_eq_one (hI : C.IsIndecomposable) {β : Fin (S.rank n) → ℤ}
    (hβ : β ∈ C.roots)
    (h1 : (ofSeries hS hn hC).vector β ⬝ᵥ (ofSeries hS hn hC).vector β = 1)
    (hd : ∀ i, 0 ≤ S.simpleRoot n i ⬝ᵥ (ofSeries hS hn hC).vector β) (h0 : 0 < n) (v : Fin n → ℤ) :
    C.corootPairing β ((ofSeries hS hn hC).weight v + C.rho) =
      2 * v ⟨0, h0⟩ + 2 * n - if S = B then 1 else if S = .C then 0 else 2 := by
  have hv : (ofSeries hS hn hC).vector β = Pi.single ⟨0, h0⟩ 1 :=
    eq_single_of_isDominant hS hn hC h1 ((ofSeries hS hn hC).isDominant_weight_iff.2 hd) h0
  have h := (ofSeries hS hn hC).corootPairing_weight_add_rho_mul hI hβ
    (ofSeries_weight_two_rho hS hn hC) v
  rw [h1, mul_one, hv, single_one_dotProduct] at h
  rw [h]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- The pairing of a shifted weight with the coroot of the dominant root of square length `2`. -/
theorem corootPairing_of_dotProduct_eq_two (hI : C.IsIndecomposable) {β : Fin (S.rank n) → ℤ}
    (hβ : β ∈ C.roots)
    (h2 : (ofSeries hS hn hC).vector β ⬝ᵥ (ofSeries hS hn hC).vector β = 2)
    (hd : ∀ i, 0 ≤ S.simpleRoot n i ⬝ᵥ (ofSeries hS hn hC).vector β) (hn2 : 1 < n)
    (hD : S = D → 2 < n) (v : Fin n → ℤ) :
    C.corootPairing β ((ofSeries hS hn hC).weight v + C.rho) =
      v ⟨0, by omega⟩ + v ⟨1, hn2⟩ + 2 * n - if S = B then 2 else if S = .C then 1 else 3 := by
  have hv : (ofSeries hS hn hC).vector β =
      Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, hn2⟩ 1 := by
    funext l
    rw [ClassicalSeries.apply_eq_of_simpleRoot_dotProduct hS hd (fun h => ⟨hn2, h2 ▸ by
      exact_mod_cast hD h⟩) (h2 ▸ by decide), h2, Pi.add_apply, Pi.single_apply, Pi.single_apply]
    simp only [Fin.ext_iff]
    split_ifs <;> omega
  have h := (ofSeries hS hn hC).corootPairing_weight_add_rho_mul hI hβ
    (ofSeries_weight_two_rho hS hn hC) v
  rw [h2, hv, add_dotProduct, single_one_dotProduct, single_one_dotProduct] at h
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  push_cast at h
  split_ifs at h ⊢ <;> omega

/-- The pairing of a shifted weight with the coroot of the dominant root of square length `4`. -/
theorem corootPairing_of_dotProduct_eq_four (hI : C.IsIndecomposable) {β : Fin (S.rank n) → ℤ}
    (hβ : β ∈ C.roots)
    (h4 : (ofSeries hS hn hC).vector β ⬝ᵥ (ofSeries hS hn hC).vector β = 4)
    (hd : ∀ i, 0 ≤ S.simpleRoot n i ⬝ᵥ (ofSeries hS hn hC).vector β) (h0 : 0 < n) (v : Fin n → ℤ) :
    2 * C.corootPairing β ((ofSeries hS hn hC).weight v + C.rho) =
      2 * v ⟨0, h0⟩ + 2 * n - if S = B then 1 else if S = .C then 0 else 2 := by
  have heven : ∀ l, (ofSeries hS hn hC).vector β l =
      2 * C.corootPairing β ((ofSeries hS hn hC).weight (Pi.single l 1)) := fun l => by
    have h := (ofSeries hS hn hC).corootPairing_weight_mul hI hβ (Pi.single l 1)
    rw [h4, dotProduct_single_one] at h
    omega
  have hv2 : (ofSeries hS hn hC).vector β = (2 : ℤ) • fun l =>
      C.corootPairing β ((ofSeries hS hn hC).weight (Pi.single l 1)) := funext heven
  have hv : (fun l => C.corootPairing β ((ofSeries hS hn hC).weight (Pi.single l 1))) =
      Pi.single ⟨0, h0⟩ 1 := by
    refine eq_single_of_isDominant hS hn hC ?_
      ((ofSeries hS hn hC).isDominant_weight_iff.2 fun i => ?_) h0
    · rw [hv2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h4
      omega
    · have h := hd i
      rw [hv2, dotProduct_smul, smul_eq_mul] at h
      exact nonneg_of_mul_nonneg_right h zero_lt_two
  have h := (ofSeries hS hn hC).corootPairing_weight_add_rho_mul hI hβ
    (ofSeries_weight_two_rho hS hn hC) v
  rw [h4, hv2, hv, smul_dotProduct, single_one_dotProduct] at h
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  push_cast at h
  split_ifs at h ⊢ <;> omega

/-- The Weyl alcove at `ℓ` of type `C`, of rank at least two. -/
theorem weight_mem_alcove_iff_typeC (hn : 1 < n) {C : CartanDatum (Fin (ClassicalSeries.C.rank n))}
    (hC : C.cartan = ClassicalSeries.C.cartanMatrix n) (hs : C.IsSimple) (ℓ : ℕ) (v : Fin n → ℤ) :
    (ofSeries (S := .C) (by decide) hn.le hC).weight v ∈ C.alcove ℓ ↔
      (∀ i, 0 ≤ ClassicalSeries.C.simpleRoot n i ⬝ᵥ v) ∧
        if 2 ∣ ℓ then v ⟨0, hn.le⟩ + n < (ℓ / 2 : ℕ)
        else v ⟨0, hn.le⟩ + v ⟨1, hn⟩ + 2 * n - 1 < ℓ := by
  have hS : ClassicalSeries.C ≠ .A := by decide
  set K := ofSeries hS hn.le hC
  have hr : ∀ i, K.root i ⬝ᵥ K.root i = if (i : ℕ) + 1 = n then 4 else 2 := fun i =>
    ClassicalSeries.simpleRoot_dotProduct_self hS hn.le i
  have hθ := K.vector_highestRoot hs (i₀ := ⟨n - 1, Nat.sub_lt hn.le one_pos⟩) fun i => by
    rw [hr, hr, if_pos (show n - 1 + 1 = n by omega)]
    split_ifs <;> decide
  have hφ := K.vector_highestShortRoot hs (i₀ := ⟨0, hn.le⟩) fun i => by
    rw [hr, hr, if_neg (show ¬ 0 + 1 = n by omega)]
    split_ifs <;> decide
  rw [hr, if_pos (show n - 1 + 1 = n by omega)] at hθ
  rw [hr, if_neg (show ¬ 0 + 1 = n by omega)] at hφ
  have hl := K.lacingNumber_mul_dotProduct hs
  rw [hθ.1, hφ.1] at hl
  have hl2 : C.lacingNumber = 2 := by omega
  rw [K.weight_mem_alcove_iff hs, hl2]
  have h1 := corootPairing_of_dotProduct_eq_four hS hn.le hC
    hs.2.1 (hs.1.isGreatest_highestRoot hs.2.1).1 hθ.1 hθ.2 hn.le v
  have h2 := corootPairing_of_dotProduct_eq_two hS hn.le hC
    hs.2.1 (hs.1.isGreatest_highestShortRoot hs.2.1).1.1 hφ.1 hφ.2 hn (by simp) v
  refine and_congr_right fun _ => ?_
  simp only [reduceCtorEq, if_false, if_true] at h1 h2
  split_ifs
  · rw [← mul_lt_mul_iff_right₀ (zero_lt_two' ℤ), h1]
    constructor <;> intro h <;> linarith
  · rw [h2]

/-- The Weyl alcove at `ℓ` of type `C`, of rank one. -/
theorem weight_mem_alcove_iff_typeC_one {C : CartanDatum (Fin (ClassicalSeries.C.rank 1))}
    (hC : C.cartan = ClassicalSeries.C.cartanMatrix 1) (hs : C.IsSimple) (ℓ : ℕ) (v : Fin 1 → ℤ) :
    (ofSeries (S := .C) (n := 1) (by decide) le_rfl hC).weight v ∈ C.alcove ℓ ↔
      (∀ i, 0 ≤ ClassicalSeries.C.simpleRoot 1 i ⬝ᵥ v) ∧ v 0 + 1 < ℓ := by
  have hS : ClassicalSeries.C ≠ .A := by decide
  have hn : ClassicalSeries.C.minParam ≤ 1 := le_rfl
  set K := ofSeries hS hn hC
  have hr : ∀ i, K.root i ⬝ᵥ K.root i = 4 := fun i =>
    ClassicalSeries.simpleRoot_dotProduct_self_last hS hn
      (congrArg Nat.succ (Nat.lt_one_iff.1 i.isLt))
  have hθ := K.vector_highestRoot hs (i₀ := ⟨0, one_pos⟩) fun i => by rw [hr, hr]
  have hφ := K.vector_highestShortRoot hs (i₀ := ⟨0, one_pos⟩) fun i => by rw [hr, hr]
  rw [hr] at hθ hφ
  have hl := K.lacingNumber_mul_dotProduct hs
  rw [hθ.1, hφ.1] at hl
  have hl2 : C.lacingNumber = 1 := by omega
  rw [K.weight_mem_alcove_iff hs, hl2, if_pos (one_dvd ℓ), Nat.div_one]
  have h1 := corootPairing_of_dotProduct_eq_four hS hn hC
    hs.2.1 (hs.1.isGreatest_highestRoot hs.2.1).1 hθ.1 hθ.2 one_pos v
  refine and_congr_right fun _ => ?_
  simp only [reduceCtorEq, if_false, if_true] at h1
  rw [← mul_lt_mul_iff_right₀ (zero_lt_two' ℤ), h1]
  constructor <;> intro h <;> push_cast at h ⊢ <;> linarith!

/-- The highest root and the highest short root in type `B`, of rank at least two. -/
theorem vector_highestRoot_typeB (hn : 1 < n) {C : CartanDatum (Fin (B.rank n))}
    (hC : C.cartan = B.cartanMatrix n) (hs : C.IsSimple) :
    C.lacingNumber = 2 ∧
      ((ofSeries (S := B) (by decide) hn.le hC).vector C.highestRoot ⬝ᵥ
          (ofSeries (S := B) (by decide) hn.le hC).vector C.highestRoot = 2 ∧
        ∀ i, 0 ≤ B.simpleRoot n i ⬝ᵥ
          (ofSeries (S := B) (by decide) hn.le hC).vector C.highestRoot) ∧
      (ofSeries (S := B) (by decide) hn.le hC).vector C.highestShortRoot ⬝ᵥ
          (ofSeries (S := B) (by decide) hn.le hC).vector C.highestShortRoot = 1 ∧
        ∀ i, 0 ≤ B.simpleRoot n i ⬝ᵥ
          (ofSeries (S := B) (by decide) hn.le hC).vector C.highestShortRoot := by
  have hS : B ≠ .A := by decide
  set K := ofSeries hS hn.le hC
  have hr : ∀ i, K.root i ⬝ᵥ K.root i = if (i : ℕ) + 1 = n then 1 else 2 := fun i =>
    ClassicalSeries.simpleRoot_dotProduct_self hS hn.le i
  have hθ := K.vector_highestRoot hs (i₀ := ⟨0, hn.le⟩) fun i => by
    rw [hr, hr, if_neg (show ¬ 0 + 1 = n by omega)]
    split_ifs <;> decide
  have hφ := K.vector_highestShortRoot hs (i₀ := ⟨n - 1, Nat.sub_lt hn.le one_pos⟩) fun i => by
    rw [hr, hr, if_pos (show n - 1 + 1 = n by omega)]
    split_ifs <;> decide
  rw [hr, if_neg (show ¬ 0 + 1 = n by omega)] at hθ
  rw [hr, if_pos (show n - 1 + 1 = n by omega)] at hφ
  have hl := K.lacingNumber_mul_dotProduct hs
  rw [hθ.1, hφ.1] at hl
  exact ⟨by omega, hθ, hφ⟩

/-- The Weyl alcove at `ℓ` of type `B`, of rank at least two. -/
theorem weight_mem_alcove_iff_typeB (hn : 1 < n) {C : CartanDatum (Fin (B.rank n))}
    (hC : C.cartan = B.cartanMatrix n) (hs : C.IsSimple) (ℓ : ℕ) (v : Fin n → ℤ) :
    (ofSeries (S := B) (by decide) hn.le hC).weight v ∈ C.alcove ℓ ↔
      (∀ i, 0 ≤ B.simpleRoot n i ⬝ᵥ v) ∧
        if 2 ∣ ℓ then v ⟨0, hn.le⟩ + v ⟨1, hn⟩ + 2 * n - 2 < (ℓ / 2 : ℕ)
        else 2 * v ⟨0, hn.le⟩ + 2 * n - 1 < ℓ := by
  have hS : B ≠ .A := by decide
  obtain ⟨hl2, hθ, hφ⟩ := vector_highestRoot_typeB hn hC hs
  rw [(ofSeries hS hn.le hC).weight_mem_alcove_iff hs, hl2]
  have h1 := corootPairing_of_dotProduct_eq_two hS hn.le hC
    hs.2.1 (hs.1.isGreatest_highestRoot hs.2.1).1 hθ.1 hθ.2 hn (by simp) v
  have h2 := corootPairing_of_dotProduct_eq_one hS hn.le hC
    hs.2.1 (hs.1.isGreatest_highestShortRoot hs.2.1).1.1 hφ.1 hφ.2 hn.le v
  refine and_congr_right fun _ => ?_
  simp only [if_true] at h1 h2
  rw [h1, h2]

/-- The Weyl alcove at `ℓ` of type `D`, of rank at least three. -/
theorem weight_mem_alcove_iff_typeD (hn : 2 < n) {C : CartanDatum (Fin (D.rank n))}
    (hC : C.cartan = D.cartanMatrix n) (hs : C.IsSimple) (ℓ : ℕ) (v : Fin n → ℤ) :
    (ofSeries (S := D) (by decide) hn.le hC).weight v ∈ C.alcove ℓ ↔
      (∀ i, 0 ≤ D.simpleRoot n i ⬝ᵥ v) ∧
        v ⟨0, Nat.zero_lt_of_lt hn⟩ + v ⟨1, Nat.lt_of_succ_lt hn⟩ + 2 * n - 3 < ℓ := by
  have hS : D ≠ .A := by decide
  set K := ofSeries hS hn.le hC
  have hr : ∀ i, K.root i ⬝ᵥ K.root i = 2 := fun i =>
    (ClassicalSeries.simpleRoot_dotProduct_self hS hn.le i).trans (by simp)
  have h0 : 0 < n := Nat.zero_lt_of_lt hn
  have hθ := K.vector_highestRoot hs (i₀ := ⟨0, h0⟩) fun i => by rw [hr, hr]
  have hφ := K.vector_highestShortRoot hs (i₀ := ⟨0, h0⟩) fun i => by rw [hr, hr]
  rw [hr] at hθ hφ
  have hl := K.lacingNumber_mul_dotProduct hs
  rw [hθ.1, hφ.1] at hl
  have hl2 : C.lacingNumber = 1 := by omega
  rw [K.weight_mem_alcove_iff hs, hl2, if_pos (one_dvd ℓ), Nat.div_one]
  have h1 := corootPairing_of_dotProduct_eq_two hS hn.le hC
    hs.2.1 (hs.1.isGreatest_highestRoot hs.2.1).1 hθ.1 hθ.2 (by omega) (fun _ => hn) v
  refine and_congr_right fun _ => ?_
  simp only [reduceCtorEq, if_false, ClassicalSeries.orthogonal.injEq, Bool.false_eq_true] at h1
  rw [h1]

end QuantumGroup.CartanDatum.StandardCoordinates
