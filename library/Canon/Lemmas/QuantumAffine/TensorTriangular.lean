import Canon.Lemmas.QuantumAffine.TensorCoproduct
import Canon.Lemmas.QuantumAffine.OfModule
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# The Cartan series of a tensor product are triangular

For an action on `V ⊗ W` with the Drinfeld–Jimbo coproduct, each mode of the Cartan series differs
from the mode of the product of the two series by maps that raise the first factor.

## Main statements

* `QuantumGroup.QuantumAffine.IsTensorAction.phi_sub_mem`.
-/

open Module TensorProduct

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- The commutator, as a bilinear map. -/
noncomputable def bracketMap (A : Type*) [Ring A] [Algebra ℂ A] : A →ₗ[ℂ] A →ₗ[ℂ] A :=
  LinearMap.mul ℂ A - (LinearMap.mul ℂ A).flip

/-- The value of `bracketMap`. -/
theorem bracketMap_apply {A : Type*} [Ring A] [Algebra ℂ A] (a b : A) :
    bracketMap A a b = a * b - b * a := rfl

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V] [AddCommGroup W] [Module ℂ W]
  [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W]

/-- Commutator with a map of the first factor on the left. -/
theorem bracketMap_endTensor_one (a c : End ℂ V) (e : End ℂ W) :
    bracketMap (End ℂ (V ⊗[ℂ] W)) (endTensor ℂ V W a 1) (endTensor ℂ V W c e) =
      endTensor ℂ V W (bracketMap (End ℂ V) a c) e := by
  simp [bracketMap_apply, endTensor_bracket]

/-- Commutator with a map of the first factor on the right. -/
theorem bracketMap_endTensor_one' (a c : End ℂ V) (b : End ℂ W) :
    bracketMap (End ℂ (V ⊗[ℂ] W)) (endTensor ℂ V W a b) (endTensor ℂ V W c 1) =
      endTensor ℂ V W (bracketMap (End ℂ V) a c) b := by
  simp [bracketMap_apply, endTensor_bracket]

/-- Commutator with a map of the second factor on the left. -/
theorem bracketMap_one_endTensor (b e : End ℂ W) (c : End ℂ V) :
    bracketMap (End ℂ (V ⊗[ℂ] W)) (endTensor ℂ V W 1 b) (endTensor ℂ V W c e) =
      endTensor ℂ V W c (bracketMap (End ℂ W) b e) := by
  simp [bracketMap_apply, endTensor_bracket]

omit [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V] in
/-- The identity commutes with everything. -/
theorem bracketMap_one_left {A : Type*} [Ring A] [Algebra ℂ A] (a : A) :
    bracketMap A a 1 = 0 ∧ bracketMap A 1 a = 0 := by
  simp [bracketMap_apply]

/-- `[2]` is not zero. -/
theorem qInt_two_ne_zero {v : ℂˣ} (hv : ¬ IsOfFinOrder v) : qInt v 2 ≠ 0 := fun h => by
  have h1 := sub_inv_mul_qInt v 2
  rw [h, mul_zero, eq_comm, sub_eq_zero] at h1
  have h2 : v ^ (2 : ℤ) = v ^ (-2 : ℤ) := Units.ext h1
  exact absurd (injective_zpow_iff_not_isOfFinOrder.2 hv h2) (by decide)

/-- `[h_{i,1}, x⁻_{i,n}] = -[2] x⁻_{i,n+1}` at central charge one. -/
theorem bracketMap_h_lowering {A : Type*} [Ring A] [Algebra ℂ A]
    (π : QuantumAffine C q →ₐ[ℂ] A) (hπ : π (cHalf C q 1) = 1) (i : I) (n : ℕ) :
    bracketMap A (π (h C q i ⟨1, one_ne_zero⟩)) (π (x C q (-1) i (n : ℤ))) =
      (-qInt (qPow C q i) 2) • π (x C q (-1) i ((n + 1 : ℕ) : ℤ)) := by
  simp [bracketMap_apply, map_h_commutator_x hπ, C.cartan_diag, add_comm (1 : ℤ)]

/-- `[x⁺_{i,0}, x⁻_{i,n}]` is a multiple of `φ⁺_{i,n}` for positive `n`. -/
theorem bracketMap_raise_lowering {A : Type*} [Ring A] [Algebra ℂ A]
    (π : QuantumAffine C q →ₐ[ℂ] A) (hπ : π (cHalf C q 1) = 1) (i : I) (n : ℕ) :
    bracketMap A (π (x C q 1 i 0)) (π (x C q (-1) i ((n + 1 : ℕ) : ℤ))) =
      ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ • π (phi C q 1 i ((n + 1 : ℕ) : ℤ)) := by
  simp only [bracketMap_apply, map_x_commutator hπ, zero_add,
    phi_eq_zero i (s := -1) (n := ((n + 1 : ℕ) : ℤ)) (by simp; omega), map_zero, sub_zero]

/-- On a type 1 module `k_i = k_i⁻¹` only when `k_i = 1`. -/
theorem lsmul_k_eq_one (hV : IsTypeOne C q V) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) {i : I}
    (h : Algebra.lsmul ℂ ℂ V (k C q 1 i) = Algebra.lsmul ℂ ℂ V (k C q (-1) i)) :
    Algebra.lsmul ℂ ℂ V (k C q 1 i) = 1 := by
  refine LinearMap.ext fun v => ?_
  have hv : v ∈ ⨆ y : I → ℤ, weightSpace C q V y := hV.2.symm ▸ Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun v => Algebra.lsmul ℂ ℂ V (k C q 1 i) v = v) hv
    (fun y v hv => ?_) (map_zero _) fun a b ha hb => by rw [map_add, ha, hb]
  rw [Algebra.lsmul_apply, hv i]
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [smul_zero]
  have h1 : k C q 1 i • v = k C q (-1) i • v := LinearMap.congr_fun h v
  have h2 : k C q 1 i • k C q 1 i • v = v := by
    conv_lhs => rw [h1]
    rw [← mul_smul, k_mul_k_neg, one_smul]
  rw [hv i, smul_comm, hv i, smul_smul, ← Units.val_mul, ← zpow_add] at h2
  have h3 : qPow C q i ^ (y i + y i) = 1 := by
    refine Units.ext (smul_left_injective ℂ hv0 ?_)
    simpa using h2
  have h4 : y i = 0 := by
    by_contra hne
    refine hq i ?_
    exact isOfFinOrder_iff_zpow_eq_one.2 ⟨y i + y i, by omega, h3⟩
  rw [h4, zpow_zero, Units.val_one, one_smul]

/-- A node with `k = 1` kills the currents of the nodes joined to it. -/
theorem map_x_eq_zero_of_k_eq_one {A : Type*} [Ring A] [Algebra ℂ A]
    (π : QuantumAffine C q →ₐ[ℂ] A) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) {i j : I}
    (hij : C.cartan i j ≠ 0) (hk : π (k C q 1 i) = 1) (s : ℤˣ) (r : ℤ) :
    π (x C q s j r) = 0 := by
  have h := congrArg π (k_mul_x (C := C) (q := q) s i j r)
  rw [map_smul, map_mul, map_mul, hk, one_mul, mul_one] at h
  have hne : ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) ≠ 1 := fun he => hq i
    (isOfFinOrder_iff_zpow_eq_one.2 ⟨_, mul_ne_zero s.ne_zero hij, Units.ext he⟩)
  have h' : ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • π (x C q s j r) -
      π (x C q s j r) = 0 := sub_eq_zero.2 h.symm
  rw [← one_smul ℂ (π (x C q s j r)), smul_smul, mul_one, ← sub_smul] at h'
  exact (smul_eq_zero.1 h').resolve_left (sub_ne_zero.2 hne)

/-- A map commuting with the `k_i` preserves the heights. -/
theorem apply_mem_heightSpace_of_commute [Fintype I] {c : I → ℚ} {a : End ℂ V}
    (ha : ∀ i, Commute (Algebra.lsmul ℂ ℂ V (k C q 1 i)) a) (h : ℚ) :
    ∀ v ∈ heightSpace C q V c h, a v ∈ heightSpace C q V c h := by
  show heightSpace C q V c h ≤ (heightSpace C q V c h).comap a
  refine iSup₂_le fun y hy v hv => Submodule.mem_iSup_of_mem y
    (Submodule.mem_iSup_of_mem hy fun i => ?_)
  have h1 := LinearMap.congr_fun (ha i).eq v
  simp only [Module.End.mul_apply, Algebra.lsmul_apply, hv i, map_smul] at h1
  exact h1

/-- A map commuting with the `k_i` raises by zero. -/
theorem mem_raisingMaps_zero_of_commute [Fintype I] {c : I → ℚ} {a : End ℂ V}
    (ha : ∀ i, Commute (Algebra.lsmul ℂ ℂ V (k C q 1 i)) a) :
    a ∈ raisingMaps (heightSpace C q V c) 0 :=
  mem_raisingMaps_of_shift fun h v hv => by
    simpa using apply_mem_heightSpace_of_commute ha h v hv

/-- The `k_i` commute with the modes of the Cartan series. -/
theorem commute_lsmul_k_phiMode (hc : ∀ v : V, cHalf C q 1 • v = v) (s : ℤˣ) (i l : I) (m : ℕ) :
    Commute (Algebra.lsmul ℂ ℂ V (k C q 1 l)) (phiMode C q V s i m) := by
  have := commute_phiMode (V := V) hc 1 s l i 0 m
  rwa [show phiMode C q V 1 l 0 = Algebra.lsmul ℂ ℂ V (k C q 1 l) by
    simp [phiMode, phi_zero]] at this

variable [Fintype I] [DecidableEq I] {ρ : QuantumAffine C q →ₐ[ℂ] End ℂ (V ⊗[ℂ] W)} {l : List I}
  {j : I}

namespace IsTensorAction

variable (H : IsTensorAction C q ρ l j) (hV : IsTypeOne C q V) (hW : IsTypeOne C q W)
  (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
include H hV hW hq

/-- When one degree one mode vanishes on the three spaces, so do all currents. -/
theorem currents_eq_zero (hind : C.IsIndecomposable) {i : I}
    (h : tripleHom C q V W ρ (x C q (-1) i 1) = 0 ∨ tripleHom C q V W ρ (x C q 1 i (-1)) = 0)
    (s : ℤˣ) (m : I) (r : ℤ) : tripleHom C q V W ρ (x C q s m r) = 0 := by
  classical
  set τ := tripleHom C q V W ρ
  have hπ := H.tripleHom_cHalf
  -- vanishing of a degree one mode makes the `k` of its node one
  have key : ∀ m, (τ (x C q (-1) m 1) = 0 ∨ τ (x C q 1 m (-1)) = 0) → τ (k C q 1 m) = 1 := by
    intro m hm
    have h0 : τ (k C q 1 m) = τ (k C q (-1) m) := by
      have hcomm : τ (phi C q 1 m 0) - τ (phi C q (-1) m 0) = 0 := by
        have hw : ((qPow C q m : ℂ) - ((qPow C q m)⁻¹ : ℂˣ))⁻¹ ≠ 0 := inv_ne_zero <| by
          rw [Units.val_inv_eq_inv_val]; exact sub_inv_ne_zero_of_not_isOfFinOrder (hq m)
        rcases hm with hm | hm
        · have := map_x_commutator hπ m (-1) 1
          rw [hm, mul_zero, zero_mul, sub_zero, eq_comm, smul_eq_zero,
            or_iff_right hw, neg_add_cancel] at this
          exact this
        · have := map_x_commutator hπ m (-1) 1
          rw [hm, mul_zero, zero_mul, sub_zero, eq_comm, smul_eq_zero,
            or_iff_right hw, neg_add_cancel] at this
          exact this
      rwa [phi_zero, phi_zero, sub_eq_zero] at hcomm
    have h1 := lsmul_k_eq_one hV hq (congrArg Prod.fst h0)
    have h2 := lsmul_k_eq_one hW hq (congrArg (fun a => a.2.1) h0)
    refine Prod.ext h1 (Prod.ext h2 ?_)
    show ρ (k C q 1 m) = 1
    rw [H.kk, tensorDiag]
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, h1, h2, endTensor_one]
  have hstep : ∀ a b, C.cartan a b ≠ 0 → τ (k C q 1 a) = 1 → τ (k C q 1 b) = 1 := fun a b hab ha =>
    key b (.inl (map_x_eq_zero_of_k_eq_one τ hq hab ha _ _))
  have hall : (Finset.univ.filter fun b => τ (k C q 1 b) = 1) = Finset.univ := by
    refine hind.2 _ ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, key i h⟩⟩ fun a ha b hb => ?_
    by_contra hne
    exact hb (Finset.mem_filter.2 ⟨Finset.mem_univ b, hstep a b hne (Finset.mem_filter.1 ha).2⟩)
  refine map_x_eq_zero_of_k_eq_one τ hq (i := m) (by rw [C.cartan_diag]; decide) ?_ s r
  exact (Finset.mem_filter.1 (hall.symm ▸ Finset.mem_univ m :
    m ∈ Finset.univ.filter fun b => τ (k C q 1 b) = 1)).2

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {c : I → ℚ}
  (hc : ∀ j, ∑ i, c i * (C.cartan i j : ℚ) = 1) (hC : C.IsFiniteType)
  (hind : C.IsIndecomposable)
include hc hC hind

omit hV hW [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- `x⁻_{i,1}` modulo raising. -/
theorem x_one_sub_mem (hX : ∀ i, tripleHom C q V W ρ (x C q (-1) i 1) ≠ 0) (i : I) :
    ρ (x C q (-1) i 1) -
        (endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q (-1) i 1)) 1 +
          endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (k C q 1 i))
            (Algebra.lsmul ℂ ℂ W (x C q (-1) i 1))) ∈
      tensorMaps (raisingMaps (heightSpace C q V c) 1) ⊤ := by
  have hF := isFiltration_raisingMaps (G := heightSpace C q V c)
  obtain ⟨h1, -⟩ := H.lowering_shape hC hind hq hX hc i
  have hP : Submodule.span ℂ (Set.range fun a => Algebra.lsmul ℂ ℂ V (x C q 1 a 0)) ≤
      raisingMaps (heightSpace C q V c) 1 := Submodule.span_le.2 <| by
    rintro _ ⟨a, rfl⟩; simpa using lsmul_x_mem_raisingMaps (V := V) hc 1 a 0
  have h3 := hF.tensorMaps_mul (p := 1) (by norm_num)
    (sup_le (tensorMaps_mono hP le_rfl) (tensorMaps_mono (hF.anti (by norm_num)) le_rfl) h1)
    (endTensor_mem (T := ⊤) (b := Algebra.lsmul ℂ ℂ W (k C q 1 i))
      (lsmul_mem_raisingMaps_zero (V := V) (c := c) fun m => k_mul_k_comm m i) Submodule.mem_top)
  have hkk : k C q (-1) i * k C q 1 i = 1 := by
    simpa using k_mul_k_neg (C := C) (q := q) (-1) i
  have hρ : endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (k C q 1 i))
      (Algebra.lsmul ℂ ℂ W (k C q 1 i)) = ρ (k C q 1 i) := (H.kk 1 i).symm
  convert h3 using 1
  simp only [lowerDefect, tripleHom, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    AlgHom.prod_apply, sub_mul, add_mul]
  rw [endTensor_mul, endTensor_mul, hρ, ← map_mul ρ, ← map_mul (Algebra.lsmul ℂ ℂ V),
    ← map_mul (Algebra.lsmul ℂ ℂ W), ← map_mul (Algebra.lsmul ℂ ℂ W), mul_assoc, hkk, mul_one,
    map_one (Algebra.lsmul ℂ ℂ W), one_mul]

/-- `h_{i,1}` modulo raising by two and by the other simple roots. -/
theorem h_one_sub_mem (hX : ∀ i, tripleHom C q V W ρ (x C q (-1) i 1) ≠ 0) (i : I) :
    ρ (h C q i ⟨1, one_ne_zero⟩) -
        (endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (h C q i ⟨1, one_ne_zero⟩)) 1 +
          endTensor ℂ V W 1 (Algebra.lsmul ℂ ℂ W (h C q i ⟨1, one_ne_zero⟩)) +
          (-qInt (qPow C q i) 2 * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))) •
            endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q 1 i 0))
              (Algebra.lsmul ℂ ℂ W (x C q (-1) i 1))) ∈
      tensorMaps (Submodule.span ℂ
          ((fun a => Algebra.lsmul ℂ ℂ V (x C q 1 a 0)) '' {i}ᶜ)) ⊤ ⊔
        tensorMaps (raisingMaps (heightSpace C q V c) 2) ⊤ := by
  set F := raisingMaps (heightSpace C q V c)
  have hF : IsFiltration F := isFiltration_raisingMaps
  set J := tensorMaps (F 1) (⊤ : Submodule ℂ (End ℂ W))
  have hLc : Algebra.lsmul ℂ ℂ V (cHalf C q 1) = 1 := LinearMap.ext hV.1
  have hL'c : Algebra.lsmul ℂ ℂ W (cHalf C q 1) = 1 := LinearMap.ext hW.1
  set B := bracketMap (End ℂ (V ⊗[ℂ] W))
  obtain ⟨-, h2⟩ := H.lowering_shape hC hind hq hX hc i
  obtain ⟨z, hz⟩ := exists_sub_endTensor_mem_left (fun a => Algebra.lsmul ℂ ℂ V (x C q 1 a 0)) i h2
  set P' := Submodule.span ℂ ((fun a => Algebra.lsmul ℂ ℂ V (x C q 1 a 0)) '' {i}ᶜ)
  have hP' : P' ≤ F 1 := Submodule.span_le.2 <| by
    rintro _ ⟨a, -, rfl⟩; simpa using lsmul_x_mem_raisingMaps (V := V) hc 1 a 0
  have he : Algebra.lsmul ℂ ℂ V (x C q 1 i 0) ∈ F 1 := by
    simpa using lsmul_x_mem_raisingMaps (V := V) hc 1 i 0
  have hf : Algebra.lsmul ℂ ℂ V (x C q (-1) i 0) ∈ F (-1) := by
    simpa using lsmul_x_mem_raisingMaps (V := V) hc (-1) i 0
  have hk' : Algebra.lsmul ℂ ℂ V (k C q (-1) i) ∈ F 0 := lsmul_mem_raisingMaps_zero fun m =>
    (commute_k_of_commute (k_mul_k_comm i m) (-1)).symm
  set d : ℂ := -qInt (qPow C q i) 2 with hd
  set R := lowerDefect C q V W 1 (tripleHom C q V W ρ (h C q i ⟨1, one_ne_zero⟩)) -
    endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q 1 i 0)) z with hR
  have hRJ : R ∈ J := sup_le (tensorMaps_mono hP' le_rfl)
    (tensorMaps_mono (hF.anti (by norm_num)) le_rfl) hz
  have hcomm : ∀ p ∈ P', p * Algebra.lsmul ℂ ℂ V (x C q (-1) i 0) = Algebra.lsmul ℂ ℂ V (x C q (-1)
      i 0) * p := fun p hp => by
    refine sub_eq_zero.1 ((?_ : P' ≤ LinearMap.ker (LinearMap.mulRight ℂ (Algebra.lsmul ℂ ℂ V (x C
        q (-1) i 0)) -
      LinearMap.mulLeft ℂ (Algebra.lsmul ℂ ℂ V (x C q (-1) i 0)))) hp)
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    simp [← map_mul, x_mul_x_of_ne (show a ≠ i from ha)]
  have hh : ρ (h C q i ⟨1, one_ne_zero⟩) = endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (h C q i ⟨1,
      one_ne_zero⟩)) 1 +
      endTensor ℂ V W 1 (Algebra.lsmul ℂ ℂ W (h C q i ⟨1, one_ne_zero⟩)) + endTensor ℂ V W
          (Algebra.lsmul ℂ ℂ V (x C q 1 i 0)) z +
        R := by
    simp [R, lowerDefect, tripleHom]
  have hrel : bracketMap _ (Algebra.lsmul ℂ ℂ V (h C q i ⟨1, one_ne_zero⟩)) (Algebra.lsmul ℂ ℂ V (x
      C q (-1) i 0)) =
      d • Algebra.lsmul ℂ ℂ V (x C q (-1) i 1) := bracketMap_h_lowering _ hLc i 0
  have hrel' : bracketMap _ (Algebra.lsmul ℂ ℂ W (h C q i ⟨1, one_ne_zero⟩)) (Algebra.lsmul ℂ ℂ W
      (x C q (-1) i 0)) =
      d • Algebra.lsmul ℂ ℂ W (x C q (-1) i 1) := bracketMap_h_lowering _ hL'c i 0
  have hhk : bracketMap _ (Algebra.lsmul ℂ ℂ V (h C q i ⟨1, one_ne_zero⟩)) (Algebra.lsmul ℂ ℂ V (k
      C q (-1) i)) = 0 := by
    rw [bracketMap_apply, ← map_mul, ← map_mul,
      (commute_k_of_commute (k_mul_h_comm i i ⟨1, one_ne_zero⟩) (-1)).eq, sub_self]
  set w : ℂ := ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ with hwdef
  have hc0 : bracketMap _ (Algebra.lsmul ℂ ℂ V (x C q 1 i 0)) (Algebra.lsmul ℂ ℂ V (x C q (-1) i
      0)) =
      w • (Algebra.lsmul ℂ ℂ V (k C q 1 i) - Algebra.lsmul ℂ ℂ V (k C q (-1) i)) := by
    rw [bracketMap_apply, ← map_mul, ← map_mul, ← map_sub, x_zero_commutator, map_smul, map_sub]
  have hb : bracketMap _ (ρ (h C q i ⟨1, one_ne_zero⟩)) (ρ (x C q (-1) i 0)) =
      d • ρ (x C q (-1) i 1) := bracketMap_h_lowering ρ H.central i 0
  rw [hh, H.xMinus] at hb
  simp only [map_add, LinearMap.add_apply, bracketMap_endTensor_one, bracketMap_endTensor_one',
    bracketMap_one_endTensor, hrel, hrel', hhk,
    map_smul, LinearMap.smul_apply, map_zero, LinearMap.zero_apply, bracketMap_one_left,
    add_zero, zero_add, hc0] at hb
  have hmain : endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (k C q 1 i) - Algebra.lsmul ℂ ℂ V (k C q (-1)
      i))
      (d • Algebra.lsmul ℂ ℂ W (x C q (-1) i 1) - w • z) ∈ J := by
    have e1 : B (endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q 1 i 0)) z)
        (endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (k C q (-1) i)) (Algebra.lsmul ℂ ℂ W (x C q (-1) i
            0))) ∈ J :=
      hF.bracket_mem (by norm_num) (endTensor_mem he Submodule.mem_top)
        (endTensor_mem hk' Submodule.mem_top)
    have e2 : B R (endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q (-1) i 0)) 1) ∈ J :=
      bracket_left_mem hF hf hcomm hz
    have e3 : B R (endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (k C q (-1) i)) (Algebra.lsmul ℂ ℂ W (x C q
        (-1) i 0))) ∈ J :=
      hF.bracket_mem (by norm_num) hRJ (endTensor_mem hk' Submodule.mem_top)
    have e4 := J.smul_mem d (H.x_one_sub_mem hq hc hC hind hX i)
    rw [smul_sub, ← hb] at e4
    convert sub_mem (add_mem e1 (add_mem e2 e3)) e4 using 1
    simp only [map_sub, map_smul, LinearMap.sub_apply, smul_add, B]
    module
  have hw : w ≠ 0 := inv_ne_zero <| by
    rw [Units.val_inv_eq_inv_val]; exact sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
  have hez : endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q 1 i 0)) z =
      (d * w⁻¹) • endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q 1 i 0)) (Algebra.lsmul ℂ ℂ W (x C q
          (-1) i 1)) := by
    rcases mem_or_eq_zero_of_endTensor_mem hmain with h0 | h0
    · have hdiag := eq_zero_of_mem_raisingMaps (iSupIndep_heightSpace hq) (iSup_heightSpace hV)
        one_pos h0 fun hh v hv => sub_mem
          (smul_mem_heightSpace (fun m => k_mul_k_comm m i) hh v hv)
          (smul_mem_heightSpace (fun m => (commute_k_of_commute (k_mul_k_comm i m) (-1)).symm)
            hh v hv)
      have he0 : Algebra.lsmul ℂ ℂ V (x C q 1 i 0) = 0 := map_x_eq_zero_of_k_eq_one (Algebra.lsmul
          ℂ ℂ V) hq (i := i)
        (by rw [C.cartan_diag]; decide) (lsmul_k_eq_one hV hq (sub_eq_zero.1 hdiag)) 1 0
      simp [he0]
    · rw [sub_eq_zero] at h0
      rw [← map_smul, mul_comm, ← smul_smul, h0, smul_smul, inv_mul_cancel₀ hw, one_smul]
  rw [hwdef, inv_inv] at hez
  convert hz using 1
  rw [hh, ← hez]
  abel

/-- The currents `x⁻_{i,r}`, `r ≥ 1`, modulo raising. -/
theorem x_succ_sub_mem (hX : ∀ i, tripleHom C q V W ρ (x C q (-1) i 1) ≠ 0) (i : I) (r : ℕ) :
    ρ (x C q (-1) i ((r + 1 : ℕ) : ℤ)) -
        (endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q (-1) i ((r + 1 : ℕ) : ℤ))) 1 +
          ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal r,
            endTensor ℂ V W (phiMode C q V 1 i ab.1)
              (Algebra.lsmul ℂ ℂ W (x C q (-1) i ((ab.2 + 1 : ℕ) : ℤ)))) ∈
      tensorMaps (raisingMaps (heightSpace C q V c) 1) ⊤ := by
  induction r with
  | zero => simpa [phiMode, phi_zero] using H.x_one_sub_mem hq hc hC hind hX i
  | succ r ih =>
    set F := raisingMaps (heightSpace C q V c)
    have hF : IsFiltration F := isFiltration_raisingMaps
    set J := tensorMaps (F 1) (⊤ : Submodule ℂ (End ℂ W))
    have hLc : Algebra.lsmul ℂ ℂ V (cHalf C q 1) = 1 := LinearMap.ext hV.1
    have hL'c : Algebra.lsmul ℂ ℂ W (cHalf C q 1) = 1 := LinearMap.ext hW.1
    set B := bracketMap (End ℂ (V ⊗[ℂ] W))
    set P' := Submodule.span ℂ ((fun a => Algebra.lsmul ℂ ℂ V (x C q 1 a 0)) '' {i}ᶜ)
    set d : ℂ := -qInt (qPow C q i) 2 with hddef
    set ε : ℂ := (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) with hεdef
    have hε : ε ≠ 0 := by
      rw [hεdef, Units.val_inv_eq_inv_val]; exact sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
    have hd : d ≠ 0 := neg_ne_zero.2 (qInt_two_ne_zero (hq i))
    have hR := H.h_one_sub_mem hV hW hq hc hC hind hX i
    set R := ρ (h C q i ⟨1, one_ne_zero⟩) -
        (endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (h C q i ⟨1, one_ne_zero⟩)) 1 +
          endTensor ℂ V W 1 (Algebra.lsmul ℂ ℂ W (h C q i ⟨1, one_ne_zero⟩)) +
          (d * ε) • endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q 1 i 0)) (Algebra.lsmul ℂ ℂ W (x C q
              (-1) i 1))) with hRdef
    have hP' : P' ≤ F 1 := Submodule.span_le.2 <| by
      rintro _ ⟨a, -, rfl⟩; simpa using lsmul_x_mem_raisingMaps (V := V) hc 1 a 0
    have hRJ : R ∈ J := sup_le (tensorMaps_mono hP' le_rfl)
      (tensorMaps_mono (hF.anti (by norm_num)) le_rfl) hR
    have he' : endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q 1 i 0)) (Algebra.lsmul ℂ ℂ W (x C q (-1)
        i 1)) ∈ J :=
      endTensor_mem (by simpa using lsmul_x_mem_raisingMaps (V := V) hc 1 i 0) Submodule.mem_top
    have hφ : ∀ m, phiMode C q V 1 i m ∈ F 0 := fun m =>
      mem_raisingMaps_zero_of_commute fun a => commute_lsmul_k_phiMode hV.1 1 i a m
    have hh0 : Algebra.lsmul ℂ ℂ V (h C q i ⟨1, one_ne_zero⟩) ∈ F 0 :=
      lsmul_mem_raisingMaps_zero fun m => k_mul_h_comm m i _
    have hf : Algebra.lsmul ℂ ℂ V (x C q (-1) i ((r + 1 : ℕ) : ℤ)) ∈ F (-1) := by
      simpa using lsmul_x_mem_raisingMaps (V := V) hc (-1) i ((r + 1 : ℕ) : ℤ)
    have hcomm : ∀ p ∈ P', p * Algebra.lsmul ℂ ℂ V (x C q (-1) i ((r + 1 : ℕ) : ℤ)) =
        Algebra.lsmul ℂ ℂ V (x C q (-1) i ((r + 1 : ℕ) : ℤ)) * p := fun p hp => by
      refine sub_eq_zero.1 ((?_ : P' ≤ LinearMap.ker
        (LinearMap.mulRight ℂ (Algebra.lsmul ℂ ℂ V (x C q (-1) i ((r + 1 : ℕ) : ℤ))) -
          LinearMap.mulLeft ℂ (Algebra.lsmul ℂ ℂ V (x C q (-1) i ((r + 1 : ℕ) : ℤ))))) hp)
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, ha, rfl⟩
      simp [← map_mul, x_mul_x_of_ne (show a ≠ i from ha)]
    have hhφ : ∀ m, bracketMap _ (Algebra.lsmul ℂ ℂ V (h C q i ⟨1, one_ne_zero⟩)) (phiMode C q V 1
        i m) = 0 :=
      fun m => by
        have := commute_imagMode_phiMode (V := V) hV.1 i i 1 1 m
        rw [imagMode, dif_neg one_ne_zero] at this
        rw [bracketMap_apply, sub_eq_zero]
        exact this.eq
    have hef : bracketMap _ (Algebra.lsmul ℂ ℂ V (x C q 1 i 0)) (Algebra.lsmul ℂ ℂ V (x C q (-1) i
        ((r + 1 : ℕ) : ℤ))) =
        ε⁻¹ • phiMode C q V 1 i (r + 1) := by
      simp only [bracketMap_apply, map_x_commutator (π := Algebra.lsmul ℂ ℂ V)
        (LinearMap.ext hV.1), zero_add,
        phi_eq_zero i (s := -1) (n := ((r + 1 : ℕ) : ℤ)) (by simp; omega), map_zero, sub_zero,
        phiMode, Units.val_one, one_mul, ε]
    set D := ρ (x C q (-1) i ((r + 1 : ℕ) : ℤ)) -
      (endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q (-1) i ((r + 1 : ℕ) : ℤ))) 1 +
        ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal r,
          endTensor ℂ V W (phiMode C q V 1 i ab.1) (Algebra.lsmul ℂ ℂ W (x C q (-1) i ((ab.2 + 1 :
              ℕ) : ℤ))))
      with hD
    have hb := bracketMap_h_lowering ρ H.central i (r + 1)
    rw [show ρ (x C q (-1) i ((r + 1 : ℕ) : ℤ)) =
      endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q (-1) i ((r + 1 : ℕ) : ℤ))) 1 +
        (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal r,
          endTensor ℂ V W (phiMode C q V 1 i ab.1) (Algebra.lsmul ℂ ℂ W (x C q (-1) i ((ab.2 + 1 :
              ℕ) : ℤ)))) + D
        by rw [hD]; abel,
      show ρ (h C q i ⟨1, one_ne_zero⟩) = endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (h C q i ⟨1,
          one_ne_zero⟩)) 1 +
          endTensor ℂ V W 1 (Algebra.lsmul ℂ ℂ W (h C q i ⟨1, one_ne_zero⟩)) +
          (d * ε) • endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q 1 i 0)) (Algebra.lsmul ℂ ℂ W (x C q
              (-1) i 1)) + R by
        rw [hRdef]; abel] at hb
    simp only [map_add, LinearMap.add_apply, map_sum, map_smul, LinearMap.smul_apply,
      bracketMap_endTensor_one, bracketMap_endTensor_one', bracketMap_one_endTensor,
      bracketMap_h_lowering _ hLc i (r + 1), bracketMap_h_lowering _ hL'c i, hhφ, hef, map_zero,
      LinearMap.zero_apply, bracketMap_one_left, add_zero, zero_add] at hb
    have e1 : B (endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (h C q i ⟨1, one_ne_zero⟩)) 1) D ∈ J :=
      hF.bracket_mem (by norm_num) (endTensor_mem hh0 Submodule.mem_top) ih
    have e2 : B (endTensor ℂ V W 1 (Algebra.lsmul ℂ ℂ W (h C q i ⟨1, one_ne_zero⟩))) D ∈ J :=
      hF.bracket_mem (by norm_num) (endTensor_mem hF.one_mem Submodule.mem_top) ih
    have e3 : B (endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q 1 i 0)) (Algebra.lsmul ℂ ℂ W (x C q
        (-1) i 1))) D ∈ J :=
      hF.bracket_mem (by norm_num) he' ih
    have e4 : B R D ∈ J := hF.bracket_mem (by norm_num) hRJ ih
    have e5 : B R (endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q (-1) i ((r + 1 : ℕ) : ℤ))) 1) ∈ J :=
      bracket_left_mem hF hf hcomm hR
    have e6 : (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal r, B R (endTensor ℂ V W
        (phiMode C q V 1 i ab.1) (Algebra.lsmul ℂ ℂ W (x C q (-1) i ((ab.2 + 1 : ℕ) : ℤ))))) ∈ J :=
      sum_mem fun ab _ => hF.bracket_mem (by norm_num) hRJ
        (endTensor_mem (hφ _) Submodule.mem_top)
    have e7 : (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal r,
        B (endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q 1 i 0)) (Algebra.lsmul ℂ ℂ W (x C q (-1) i
            1))) (endTensor ℂ V W
          (phiMode C q V 1 i ab.1) (Algebra.lsmul ℂ ℂ W (x C q (-1) i ((ab.2 + 1 : ℕ) : ℤ))))) ∈ J
              :=
      sum_mem fun ab _ => hF.bracket_mem (by norm_num) he'
        (endTensor_mem (hφ _) Submodule.mem_top)
    rw [Finset.Nat.sum_antidiagonal_succ', ← Submodule.smul_mem_iff _ hd, smul_sub, ← hb]
    convert add_mem (add_mem (add_mem e1 e2) (add_mem e4 (add_mem e5 e6)))
      (J.smul_mem (d * ε) (add_mem e3 e7)) using 1
    simp only [smul_add, Finset.smul_sum, Finset.sum_add_distrib, smul_smul, mul_assoc,
      mul_inv_cancel₀ hε, mul_one, B, Nat.cast_one, zero_add, d]
    module

/-- The positive modes of the Cartan series. -/
theorem phi_plus_sub_mem (hX : ∀ i, tripleHom C q V W ρ (x C q (-1) i 1) ≠ 0) (i : I) (r : ℕ) :
    ρ (phi C q 1 i ((r + 1 : ℕ) : ℤ)) -
        ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (r + 1),
          endTensor ℂ V W (phiMode C q V 1 i ab.1) (phiMode C q W 1 i ab.2) ∈
      tensorMaps (raisingMaps (heightSpace C q V c) 1) ⊤ := by
  set F := raisingMaps (heightSpace C q V c)
  have hF : IsFiltration F := isFiltration_raisingMaps
  set J := tensorMaps (F 1) (⊤ : Submodule ℂ (End ℂ W))
  have hLc : Algebra.lsmul ℂ ℂ V (cHalf C q 1) = 1 := LinearMap.ext hV.1
  have hL'c : Algebra.lsmul ℂ ℂ W (cHalf C q 1) = 1 := LinearMap.ext hW.1
  set ε : ℂ := (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) with hεdef
  have hε : ε ≠ 0 := by
    rw [hεdef, Units.val_inv_eq_inv_val]; exact sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
  have he : Algebra.lsmul ℂ ℂ V (x C q 1 i 0) ∈ F 1 := by
    simpa using lsmul_x_mem_raisingMaps (V := V) hc 1 i 0
  have hlV : ∀ m : ℕ, Algebra.lsmul ℂ ℂ V (phi C q 1 i (m : ℤ)) = phiMode C q V 1 i m :=
    fun m => by simp [phiMode]
  have hlW : ∀ m : ℕ, Algebra.lsmul ℂ ℂ W (phi C q 1 i (m : ℤ)) = phiMode C q W 1 i m := fun m => by
    simp [phiMode]
  set D := ρ (x C q (-1) i ((r + 1 : ℕ) : ℤ)) -
    (endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q (-1) i ((r + 1 : ℕ) : ℤ))) 1 +
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal r,
        endTensor ℂ V W (phiMode C q V 1 i ab.1) (Algebra.lsmul ℂ ℂ W (x C q (-1) i ((ab.2 + 1 : ℕ)
            : ℤ))))
    with hD
  have hDJ : D ∈ J := H.x_succ_sub_mem hV hW hq hc hC hind hX i r
  have hb := bracketMap_raise_lowering ρ H.central i r
  rw [show ρ (x C q (-1) i ((r + 1 : ℕ) : ℤ)) =
    endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q (-1) i ((r + 1 : ℕ) : ℤ))) 1 +
      (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal r,
        endTensor ℂ V W (phiMode C q V 1 i ab.1) (Algebra.lsmul ℂ ℂ W (x C q (-1) i ((ab.2 + 1 : ℕ)
            : ℤ)))) + D
      by rw [hD]; abel, H.xPlus] at hb
  simp only [map_add, LinearMap.add_apply, map_sum, map_smul, LinearMap.smul_apply,
    bracketMap_endTensor_one', bracketMap_one_endTensor, bracketMap_raise_lowering _ hLc i,
    bracketMap_raise_lowering _ hL'c i, hlV, hlW, bracketMap_one_left, map_zero,
    LinearMap.zero_apply,
    add_zero] at hb
  rw [Finset.Nat.sum_antidiagonal_succ', ← Submodule.smul_mem_iff _ (inv_ne_zero hε), smul_sub,
    ← hb]
  convert add_mem (add_mem
      (hF.bracket_mem (by norm_num) (endTensor_mem he (Submodule.mem_top (x := Algebra.lsmul ℂ ℂ W
          (k C q 1 i))))
        hDJ)
      (hF.bracket_mem (by norm_num)
        (endTensor_mem hF.one_mem (Submodule.mem_top (x := Algebra.lsmul ℂ ℂ W (x C q 1 i 0))))
            hDJ))
    (sum_mem (t := Finset.HasAntidiagonal.antidiagonal r) fun ab _ =>
      hF.bracket_mem (p := 1) (by norm_num)
        (endTensor_mem he (Submodule.mem_top (x := Algebra.lsmul ℂ ℂ W (k C q 1 i))))
        (endTensor_mem (mem_raisingMaps_zero_of_commute (c := c) fun a =>
            commute_lsmul_k_phiMode hV.1 1 i a ab.1)
          (Submodule.mem_top (x := Algebra.lsmul ℂ ℂ W (x C q (-1) i ((ab.2 + 1 : ℕ) : ℤ))))))
              using 1
  rw [show phiMode C q W 1 i 0 = Algebra.lsmul ℂ ℂ W (k C q 1 i) by simp [phiMode, phi_zero]]
  simp only [smul_add, Finset.smul_sum, Finset.sum_add_distrib, ← bracketMap_apply,
    Units.val_inv_eq_inv_val, ε]
  module

end IsTensorAction

end QuantumGroup.QuantumAffine
