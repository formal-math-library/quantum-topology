import Canon.Lemmas.QuantumAffine.TensorTriangular

/-!
# The negative Cartan modes of a tensor product are triangular

The mirror of the positive half: the modes `x⁺_{i,-r}`, `h_{i,-1}` and `φ⁻_{i,-r}` of an action on
`V ⊗ W` with the Drinfeld–Jimbo coproduct, modulo maps that raise the first factor.

## Main statements

* `QuantumGroup.QuantumAffine.IsTensorAction.phi_minus_sub_mem`.
-/

open Module TensorProduct

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- `[h_{i,-1}, x⁺_{i,-n}] = [2] x⁺_{i,-n-1}` at central charge one. -/
theorem bracketMap_h_raising {A : Type*} [Ring A] [Algebra ℂ A]
    (π : QuantumAffine C q →ₐ[ℂ] A) (hπ : π (cHalf C q 1) = 1) (i : I) (n : ℕ) :
    bracketMap A (π (h C q i ⟨-1, by decide⟩)) (π (x C q 1 i (-(n : ℤ)))) =
      qInt (qPow C q i) 2 • π (x C q 1 i (-((n + 1 : ℕ) : ℤ))) := by
  simp [bracketMap_apply, map_h_commutator_x hπ, C.cartan_diag, qInt_neg, add_comm (-1 : ℤ)]

/-- `[x⁻_{i,0}, x⁺_{i,-n}]` is a multiple of `φ⁻_{i,-n}` for positive `n`. -/
theorem bracketMap_lower_raising {A : Type*} [Ring A] [Algebra ℂ A]
    (π : QuantumAffine C q →ₐ[ℂ] A) (hπ : π (cHalf C q 1) = 1) (i : I) (n : ℕ) :
    bracketMap A (π (x C q (-1) i 0)) (π (x C q 1 i (-((n + 1 : ℕ) : ℤ)))) =
      ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
        π (phi C q (-1) i (-((n + 1 : ℕ) : ℤ))) := by
  rw [bracketMap_apply, ← neg_sub, map_x_commutator hπ, add_zero,
    phi_eq_zero i (s := 1) (n := -((n + 1 : ℕ) : ℤ)) (by simp; omega), map_zero, zero_sub,
    smul_neg, neg_neg]

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V] [AddCommGroup W] [Module ℂ W]
  [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W]
  [Fintype I] [DecidableEq I] {ρ : QuantumAffine C q →ₐ[ℂ] End ℂ (V ⊗[ℂ] W)} {l : List I}
  {j : I}

namespace IsTensorAction

variable (H : IsTensorAction C q ρ l j) (hV : IsTypeOne C q V) (hW : IsTypeOne C q W)
  (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {c : I → ℚ} (hc : ∀ j, ∑ i, c i * (C.cartan i j : ℚ) = 1) (hC : C.IsFiniteType)
  (hind : C.IsIndecomposable)
include H hV hW hq hc hC hind

omit hV hW in
/-- `x⁺_{i,-1}` modulo raising by two. -/
theorem x_neg_one_sub_mem (hX : ∀ i, tripleHom C q V W ρ (x C q 1 i (-1)) ≠ 0) (i : I) :
    ρ (x C q 1 i (-1)) -
        (endTensor ℂ V W 1 (Algebra.lsmul ℂ ℂ W (x C q 1 i (-1))) +
          endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q 1 i (-1))) (Algebra.lsmul ℂ ℂ W (k C q (-1)
              i))) ∈
      tensorMaps (raisingMaps (heightSpace C q V c) 2) ⊤ := by
  have hF := isFiltration_raisingMaps (G := heightSpace C q V c)
  obtain ⟨h1, -⟩ := H.raising_shape hC hind hq hX hc i
  have h3 := hF.tensorMaps_mul (p := 2) (by norm_num)
    (endTensor_mem (T := ⊤) (b := Algebra.lsmul ℂ ℂ W (k C q (-1) i))
      (lsmul_mem_raisingMaps_zero (V := V) (c := c) fun m =>
        (commute_k_of_commute (k_mul_k_comm i m) (-1)).symm) Submodule.mem_top) h1
  have hkk : k C q (-1) i * k C q 1 i = 1 := by
    simpa using k_mul_k_neg (C := C) (q := q) (-1) i
  have hρ : endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (k C q (-1) i)) (Algebra.lsmul ℂ ℂ W (k C q (-1)
      i)) = ρ (k C q (-1) i) :=
    (H.kk (-1) i).symm
  convert h3 using 1
  simp only [raiseDefect, tripleHom, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    AlgHom.prod_apply, mul_sub, mul_add]
  rw [endTensor_mul, endTensor_mul, hρ, ← map_mul ρ, ← map_mul (Algebra.lsmul ℂ ℂ V), ← map_mul
      (Algebra.lsmul ℂ ℂ V),
    ← map_mul (Algebra.lsmul ℂ ℂ W), ← mul_assoc, hkk, one_mul, map_one (Algebra.lsmul ℂ ℂ V),
        mul_one, add_comm]

/-- `h_{i,-1}` modulo raising by two and by the other simple roots. -/
theorem h_neg_one_sub_mem (hX : ∀ i, tripleHom C q V W ρ (x C q 1 i (-1)) ≠ 0) (i : I) :
    ρ (h C q i ⟨-1, by decide⟩) -
        (endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (h C q i ⟨-1, by decide⟩)) 1 +
          endTensor ℂ V W 1 (Algebra.lsmul ℂ ℂ W (h C q i ⟨-1, by decide⟩)) +
          (qInt (qPow C q i) 2 * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))) •
            endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q 1 i (-1))) (Algebra.lsmul ℂ ℂ W (x C q (-1)
                i 0))) ∈
      tensorMaps (raisingMaps (heightSpace C q V c) 1)
          (Submodule.span ℂ ((fun a => Algebra.lsmul ℂ ℂ W (x C q (-1) a 0)) '' {i}ᶜ)) ⊔
        tensorMaps (raisingMaps (heightSpace C q V c) 2) ⊤ := by
  set F := raisingMaps (heightSpace C q V c)
  have hF : IsFiltration F := isFiltration_raisingMaps
  have hLc : Algebra.lsmul ℂ ℂ V (cHalf C q 1) = 1 := LinearMap.ext hV.1
  have hL'c : Algebra.lsmul ℂ ℂ W (cHalf C q 1) = 1 := LinearMap.ext hW.1
  set J := tensorMaps (F 2) (⊤ : Submodule ℂ (End ℂ W))
  set B := bracketMap (End ℂ (V ⊗[ℂ] W))
  obtain ⟨-, h2⟩ := H.raising_shape hC hind hq hX hc i
  obtain ⟨a, ha, hz⟩ := exists_sub_endTensor_mem_right (fun a => Algebra.lsmul ℂ ℂ W (x C q (-1) a
      0)) i h2
  set P' := Submodule.span ℂ ((fun a => Algebra.lsmul ℂ ℂ W (x C q (-1) a 0)) '' {i}ᶜ)
  have he : Algebra.lsmul ℂ ℂ V (x C q 1 i 0) ∈ F 1 := by
    simpa using lsmul_x_mem_raisingMaps (V := V) hc 1 i 0
  have hx1 : Algebra.lsmul ℂ ℂ V (x C q 1 i (-1)) ∈ F 1 := by
    simpa using lsmul_x_mem_raisingMaps (V := V) hc 1 i (-1)
  set d : ℂ := qInt (qPow C q i) 2 with hd
  set R := raiseDefect C q V W 1 (tripleHom C q V W ρ (h C q i ⟨-1, by decide⟩)) -
    endTensor ℂ V W a (Algebra.lsmul ℂ ℂ W (x C q (-1) i 0)) with hR
  have hR1 : R ∈ tensorMaps (F 1) ⊤ := sup_le (tensorMaps_mono le_rfl le_top)
    (tensorMaps_mono (hF.anti (by norm_num)) le_rfl) hz
  have hcomm : ∀ p ∈ P', p * Algebra.lsmul ℂ ℂ W (x C q 1 i 0) = Algebra.lsmul ℂ ℂ W (x C q 1 i 0)
      * p := fun p hp => by
    refine sub_eq_zero.1 ((?_ : P' ≤ LinearMap.ker (LinearMap.mulRight ℂ (Algebra.lsmul ℂ ℂ W (x C
        q 1 i 0)) -
      LinearMap.mulLeft ℂ (Algebra.lsmul ℂ ℂ W (x C q 1 i 0)))) hp)
    refine Submodule.span_le.2 ?_
    rintro _ ⟨b, hb, rfl⟩
    simp [← map_mul, x_mul_x_of_ne (show i ≠ b from Ne.symm hb)]
  have hh : ρ (h C q i ⟨-1, by decide⟩) =
      endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (h C q i ⟨-1, by decide⟩)) 1 +
        endTensor ℂ V W 1 (Algebra.lsmul ℂ ℂ W (h C q i ⟨-1, by decide⟩)) +
          endTensor ℂ V W a (Algebra.lsmul ℂ ℂ W (x C q (-1) i 0)) + R := by
    simp [R, raiseDefect, tripleHom]
  have hrel : bracketMap _ (Algebra.lsmul ℂ ℂ V (h C q i ⟨-1, by decide⟩)) (Algebra.lsmul ℂ ℂ V (x
      C q 1 i 0)) =
      d • Algebra.lsmul ℂ ℂ V (x C q 1 i (-1)) := bracketMap_h_raising _ hLc i 0
  have hrel' : bracketMap _ (Algebra.lsmul ℂ ℂ W (h C q i ⟨-1, by decide⟩)) (Algebra.lsmul ℂ ℂ W (x
      C q 1 i 0)) =
      d • Algebra.lsmul ℂ ℂ W (x C q 1 i (-1)) := bracketMap_h_raising _ hL'c i 0
  have hhk : bracketMap _ (Algebra.lsmul ℂ ℂ W (h C q i ⟨-1, by decide⟩)) (Algebra.lsmul ℂ ℂ W (k C
      q 1 i)) = 0 := by
    rw [bracketMap_apply, ← map_mul, ← map_mul, k_mul_h_comm, sub_self]
  set w : ℂ := ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ with hwdef
  have hc0 : bracketMap _ (Algebra.lsmul ℂ ℂ W (x C q (-1) i 0)) (Algebra.lsmul ℂ ℂ W (x C q 1 i
      0)) =
      -(w • (Algebra.lsmul ℂ ℂ W (k C q 1 i) - Algebra.lsmul ℂ ℂ W (k C q (-1) i))) := by
    rw [bracketMap_apply, ← map_mul, ← map_mul, ← map_sub, ← neg_sub, x_zero_commutator, map_neg,
      map_smul, map_sub]
  have hone : bracketMap _ (1 : End ℂ V) (Algebra.lsmul ℂ ℂ V (x C q 1 i 0)) = 0 :=
      (bracketMap_one_left _).2
  have hb : bracketMap _ (ρ (h C q i ⟨-1, by decide⟩)) (ρ (x C q 1 i 0)) =
      d • ρ (x C q 1 i (-1)) := bracketMap_h_raising ρ H.central i 0
  rw [hh, H.xPlus] at hb
  simp only [map_add, LinearMap.add_apply, bracketMap_endTensor_one, bracketMap_one_endTensor,
    hrel, hrel', hhk, map_smul, LinearMap.smul_apply, map_zero, bracketMap_one_left,
    LinearMap.zero_apply, add_zero, zero_add] at hb
  have e0 : B (endTensor ℂ V W a (Algebra.lsmul ℂ ℂ W (x C q (-1) i 0)))
      (endTensor ℂ V W 1 (Algebra.lsmul ℂ ℂ W (x C q 1 i 0))) =
      endTensor ℂ V W a (-(w • (Algebra.lsmul ℂ ℂ W (k C q 1 i) - Algebra.lsmul ℂ ℂ W (k C q (-1)
          i)))) := by
    rw [← hc0]; simp [B, bracketMap_apply, endTensor_bracket]
  have hmain : endTensor ℂ V W (d • Algebra.lsmul ℂ ℂ V (x C q 1 i (-1)) - w • a)
      (Algebra.lsmul ℂ ℂ W (k C q 1 i) - Algebra.lsmul ℂ ℂ W (k C q (-1) i)) ∈ J := by
    have e1 : B (endTensor ℂ V W a (Algebra.lsmul ℂ ℂ W (x C q (-1) i 0)))
        (endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q 1 i 0)) (Algebra.lsmul ℂ ℂ W (k C q 1 i))) ∈ J
            :=
      hF.bracket_mem (by norm_num) (endTensor_mem ha Submodule.mem_top)
        (endTensor_mem he Submodule.mem_top)
    have e2 : B R (endTensor ℂ V W 1 (Algebra.lsmul ℂ ℂ W (x C q 1 i 0))) ∈ J :=
      bracket_right_mem hcomm hz
    have e3 : B R (endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q 1 i 0)) (Algebra.lsmul ℂ ℂ W (k C q
        1 i))) ∈ J :=
      hF.bracket_mem (by norm_num) hR1 (endTensor_mem he Submodule.mem_top)
    have e4 := J.smul_mem d (H.x_neg_one_sub_mem hq hc hC hind hX i)
    rw [smul_sub, ← hb] at e4
    convert sub_mem e4 (add_mem e1 (add_mem e2 e3)) using 1
    simp only [B] at e0
    simp only [e0, map_sub, map_smul, map_neg, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_add, smul_sub, B]
    module
  have hw : w ≠ 0 := inv_ne_zero <| by
    rw [Units.val_inv_eq_inv_val]; exact sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
  have hz' : endTensor ℂ V W a (Algebra.lsmul ℂ ℂ W (x C q (-1) i 0)) -
      (d * w⁻¹) • endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q 1 i (-1))) (Algebra.lsmul ℂ ℂ W (x C
          q (-1) i 0)) ∈ J := by
    rcases mem_or_eq_zero_of_endTensor_mem hmain with h0 | h0
    · have h4 := endTensor_mem (b := Algebra.lsmul ℂ ℂ W (x C q (-1) i 0)) ((F 2).smul_mem (-w⁻¹)
          h0)
        (Submodule.mem_top (R := ℂ))
      convert h4 using 1
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_sub,
        smul_smul, neg_mul, inv_mul_cancel₀ hw, neg_smul, one_smul, mul_comm d, map_neg,
        LinearMap.neg_apply]
      module
    · have hf0 : Algebra.lsmul ℂ ℂ W (x C q (-1) i 0) = 0 := map_x_eq_zero_of_k_eq_one
          (Algebra.lsmul ℂ ℂ W) hq (i := i)
        (by rw [C.cartan_diag]; decide) (lsmul_k_eq_one hW hq (sub_eq_zero.1 h0)) (-1) 0
      simp [hf0]
  rw [hwdef, inv_inv] at hz'
  convert add_mem hz (Submodule.mem_sup_right hz' :
    _ ∈ tensorMaps (F 1) P' ⊔ tensorMaps (F 2) ⊤) using 1
  rw [hh]
  abel

/-- The currents `x⁺_{i,-r}`, `r ≥ 1`, modulo raising by two. -/
theorem x_neg_succ_sub_mem (hX : ∀ i, tripleHom C q V W ρ (x C q 1 i (-1)) ≠ 0) (i : I) (r : ℕ) :
    ρ (x C q 1 i (-((r + 1 : ℕ) : ℤ))) -
        (endTensor ℂ V W 1 (Algebra.lsmul ℂ ℂ W (x C q 1 i (-((r + 1 : ℕ) : ℤ)))) +
          ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal r,
            endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q 1 i (-((ab.1 + 1 : ℕ) : ℤ))))
              (phiMode C q W (-1) i ab.2)) ∈
      tensorMaps (raisingMaps (heightSpace C q V c) 2) ⊤ := by
  induction r with
  | zero => simpa [phiMode, phi_zero] using H.x_neg_one_sub_mem hq hc hC hind hX i
  | succ r ih =>
    set F := raisingMaps (heightSpace C q V c)
    have hF : IsFiltration F := isFiltration_raisingMaps
    set J := tensorMaps (F 2) (⊤ : Submodule ℂ (End ℂ W))
    have hLc : Algebra.lsmul ℂ ℂ V (cHalf C q 1) = 1 := LinearMap.ext hV.1
    have hL'c : Algebra.lsmul ℂ ℂ W (cHalf C q 1) = 1 := LinearMap.ext hW.1
    set B := bracketMap (End ℂ (V ⊗[ℂ] W))
    set P' := Submodule.span ℂ ((fun a => Algebra.lsmul ℂ ℂ W (x C q (-1) a 0)) '' {i}ᶜ)
    set d : ℂ := qInt (qPow C q i) 2 with hddef
    set ε : ℂ := (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) with hεdef
    have hε : ε ≠ 0 := by
      rw [hεdef, Units.val_inv_eq_inv_val]; exact sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
    have hd : d ≠ 0 := qInt_two_ne_zero (hq i)
    have hR := H.h_neg_one_sub_mem hV hW hq hc hC hind hX i
    set R := ρ (h C q i ⟨-1, by decide⟩) -
        (endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (h C q i ⟨-1, by decide⟩)) 1 +
          endTensor ℂ V W 1 (Algebra.lsmul ℂ ℂ W (h C q i ⟨-1, by decide⟩)) +
          (d * ε) • endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q 1 i (-1))) (Algebra.lsmul ℂ ℂ W (x
              C q (-1) i 0))) with hRdef
    have hR1 : R ∈ tensorMaps (F 1) ⊤ := sup_le (tensorMaps_mono le_rfl le_top)
      (tensorMaps_mono (hF.anti (by norm_num)) le_rfl) hR
    have hxp : ∀ n, Algebra.lsmul ℂ ℂ V (x C q 1 i n) ∈ F 1 := fun n => by
      simpa using lsmul_x_mem_raisingMaps (V := V) hc 1 i n
    have he' : endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q 1 i (-1))) (Algebra.lsmul ℂ ℂ W (x C q
        (-1) i 0)) ∈
        tensorMaps (F 1) ⊤ := endTensor_mem (hxp _) Submodule.mem_top
    have hh0 : Algebra.lsmul ℂ ℂ V (h C q i ⟨-1, by decide⟩) ∈ F 0 :=
      lsmul_mem_raisingMaps_zero fun m => k_mul_h_comm m i _
    have hcomm : ∀ p ∈ P', p * Algebra.lsmul ℂ ℂ W (x C q 1 i (-((r + 1 : ℕ) : ℤ))) =
        Algebra.lsmul ℂ ℂ W (x C q 1 i (-((r + 1 : ℕ) : ℤ))) * p := fun p hp => by
      refine sub_eq_zero.1 ((?_ : P' ≤ LinearMap.ker
        (LinearMap.mulRight ℂ (Algebra.lsmul ℂ ℂ W (x C q 1 i (-((r + 1 : ℕ) : ℤ)))) -
          LinearMap.mulLeft ℂ (Algebra.lsmul ℂ ℂ W (x C q 1 i (-((r + 1 : ℕ) : ℤ)))))) hp)
      refine Submodule.span_le.2 ?_
      rintro _ ⟨b, hb, rfl⟩
      simp [← map_mul, x_mul_x_of_ne (show i ≠ b from Ne.symm hb)]
    have hhφ : ∀ m, bracketMap _ (Algebra.lsmul ℂ ℂ W (h C q i ⟨-1, by decide⟩)) (phiMode C q W
        (-1) i m) = 0 :=
      fun m => by
        have := commute_imagMode_phiMode (V := W) hW.1 i i (-1) (-1) m
        rw [imagMode, dif_neg (by decide)] at this
        rw [bracketMap_apply, sub_eq_zero]
        exact this.eq
    have hfx : bracketMap _ (Algebra.lsmul ℂ ℂ W (x C q (-1) i 0)) (Algebra.lsmul ℂ ℂ W (x C q 1 i
        (-((r + 1 : ℕ) : ℤ)))) =
        ε⁻¹ • phiMode C q W (-1) i (r + 1) := by
      rw [bracketMap_lower_raising _ hL'c i r, phiMode, Units.val_neg, Units.val_one,
        neg_one_mul]
    have hlead : B (endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q 1 i (-1))) (Algebra.lsmul ℂ ℂ W (x
        C q (-1) i 0)))
        (endTensor ℂ V W 1 (Algebra.lsmul ℂ ℂ W (x C q 1 i (-((r + 1 : ℕ) : ℤ))))) =
        ε⁻¹ • endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q 1 i (-1))) (phiMode C q W (-1) i (r + 1))
            := by
      rw [← map_smul, ← hfx]; simp [B, bracketMap_apply, endTensor_bracket]
    set D := ρ (x C q 1 i (-((r + 1 : ℕ) : ℤ))) -
      (endTensor ℂ V W 1 (Algebra.lsmul ℂ ℂ W (x C q 1 i (-((r + 1 : ℕ) : ℤ)))) +
        ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal r,
          endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q 1 i (-((ab.1 + 1 : ℕ) : ℤ))))
            (phiMode C q W (-1) i ab.2)) with hD
    have hb := bracketMap_h_raising ρ H.central i (r + 1)
    rw [show ρ (x C q 1 i (-((r + 1 : ℕ) : ℤ))) =
      endTensor ℂ V W 1 (Algebra.lsmul ℂ ℂ W (x C q 1 i (-((r + 1 : ℕ) : ℤ)))) +
        (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal r,
          endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q 1 i (-((ab.1 + 1 : ℕ) : ℤ))))
            (phiMode C q W (-1) i ab.2)) + D
        by rw [hD]; abel,
      show ρ (h C q i ⟨-1, by decide⟩) =
          endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (h C q i ⟨-1, by decide⟩)) 1 +
          endTensor ℂ V W 1 (Algebra.lsmul ℂ ℂ W (h C q i ⟨-1, by decide⟩)) +
          (d * ε) • endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q 1 i (-1))) (Algebra.lsmul ℂ ℂ W (x
              C q (-1) i 0)) + R by
        rw [hRdef]; abel] at hb
    simp only [B] at hlead
    simp only [map_add, LinearMap.add_apply, map_sum, map_smul, LinearMap.smul_apply, hlead,
      bracketMap_endTensor_one, bracketMap_one_endTensor,
      bracketMap_h_raising _ hLc i, bracketMap_h_raising _ hL'c i (r + 1), hhφ, map_zero,
      LinearMap.zero_apply, bracketMap_one_left, add_zero, zero_add] at hb
    have e1 : B (endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (h C q i ⟨-1, by decide⟩)) 1) D ∈ J :=
      hF.bracket_mem (by norm_num) (endTensor_mem hh0 Submodule.mem_top) ih
    have e2 : B (endTensor ℂ V W 1 (Algebra.lsmul ℂ ℂ W (h C q i ⟨-1, by decide⟩))) D ∈ J :=
      hF.bracket_mem (by norm_num) (endTensor_mem hF.one_mem Submodule.mem_top) ih
    have e3 : B (endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q 1 i (-1))) (Algebra.lsmul ℂ ℂ W (x C q
        (-1) i 0))) D ∈ J :=
      hF.bracket_mem (by norm_num) he' ih
    have e4 : B R D ∈ J := hF.bracket_mem (by norm_num) hR1 ih
    have e5 : B R (endTensor ℂ V W 1 (Algebra.lsmul ℂ ℂ W (x C q 1 i (-((r + 1 : ℕ) : ℤ))))) ∈ J :=
      bracket_right_mem hcomm hR
    have e6 : (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal r, B R (endTensor ℂ V W
        (Algebra.lsmul ℂ ℂ V (x C q 1 i (-((ab.1 + 1 : ℕ) : ℤ)))) (phiMode C q W (-1) i ab.2))) ∈ J
            :=
      sum_mem fun ab _ => hF.bracket_mem (by norm_num) hR1
        (endTensor_mem (hxp _) Submodule.mem_top)
    have e7 : (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal r,
        B (endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q 1 i (-1))) (Algebra.lsmul ℂ ℂ W (x C q (-1)
            i 0))) (endTensor ℂ V W
          (Algebra.lsmul ℂ ℂ V (x C q 1 i (-((ab.1 + 1 : ℕ) : ℤ)))) (phiMode C q W (-1) i ab.2))) ∈
              J :=
      sum_mem fun ab _ => hF.bracket_mem (by norm_num) he'
        (endTensor_mem (hxp _) Submodule.mem_top)
    rw [Finset.Nat.sum_antidiagonal_succ, ← Submodule.smul_mem_iff _ hd, smul_sub, ← hb]
    convert add_mem (add_mem (add_mem e1 e2) (add_mem e4 (add_mem e5 e6)))
      (J.smul_mem (d * ε) (add_mem e3 e7)) using 1
    simp only [smul_add, Finset.smul_sum, Finset.sum_add_distrib, smul_smul, mul_assoc,
      mul_inv_cancel₀ hε, mul_one, B, Nat.cast_one, zero_add, d]
    module

/-- The negative modes of the Cartan series. -/
theorem phi_minus_sub_mem (hX : ∀ i, tripleHom C q V W ρ (x C q 1 i (-1)) ≠ 0) (i : I) (r : ℕ) :
    ρ (phi C q (-1) i (-((r + 1 : ℕ) : ℤ))) -
        ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (r + 1),
          endTensor ℂ V W (phiMode C q V (-1) i ab.1) (phiMode C q W (-1) i ab.2) ∈
      tensorMaps (raisingMaps (heightSpace C q V c) 1) ⊤ := by
  set F := raisingMaps (heightSpace C q V c)
  have hF : IsFiltration F := isFiltration_raisingMaps
  have hLc : Algebra.lsmul ℂ ℂ V (cHalf C q 1) = 1 := LinearMap.ext hV.1
  have hL'c : Algebra.lsmul ℂ ℂ W (cHalf C q 1) = 1 := LinearMap.ext hW.1
  set J := tensorMaps (F 1) (⊤ : Submodule ℂ (End ℂ W))
  set ε : ℂ := (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) with hεdef
  have hε : ε ≠ 0 := by
    rw [hεdef, Units.val_inv_eq_inv_val]; exact sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
  have hf : Algebra.lsmul ℂ ℂ V (x C q (-1) i 0) ∈ F (-1) := by
    simpa using lsmul_x_mem_raisingMaps (V := V) hc (-1) i 0
  have hk0 : Algebra.lsmul ℂ ℂ V (k C q (-1) i) ∈ F 0 := lsmul_mem_raisingMaps_zero fun m =>
    (commute_k_of_commute (k_mul_k_comm i m) (-1)).symm
  have hxp : ∀ n, Algebra.lsmul ℂ ℂ V (x C q 1 i n) ∈ F 1 := fun n => by
    simpa using lsmul_x_mem_raisingMaps (V := V) hc 1 i n
  have hlV : ∀ m : ℕ, Algebra.lsmul ℂ ℂ V (phi C q (-1) i (-(m : ℤ))) = phiMode C q V (-1) i m :=
      fun m => by
    simp [phiMode]
  have hlW : ∀ m : ℕ, Algebra.lsmul ℂ ℂ W (phi C q (-1) i (-(m : ℤ))) = phiMode C q W (-1) i m :=
      fun m => by
    simp [phiMode]
  set D := ρ (x C q 1 i (-((r + 1 : ℕ) : ℤ))) -
    (endTensor ℂ V W 1 (Algebra.lsmul ℂ ℂ W (x C q 1 i (-((r + 1 : ℕ) : ℤ)))) +
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal r,
        endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q 1 i (-((ab.1 + 1 : ℕ) : ℤ))))
          (phiMode C q W (-1) i ab.2)) with hD
  have hDJ : D ∈ tensorMaps (F 2) ⊤ := H.x_neg_succ_sub_mem hV hW hq hc hC hind hX i r
  have hb := bracketMap_lower_raising ρ H.central i r
  rw [show ρ (x C q 1 i (-((r + 1 : ℕ) : ℤ))) =
    endTensor ℂ V W 1 (Algebra.lsmul ℂ ℂ W (x C q 1 i (-((r + 1 : ℕ) : ℤ)))) +
      (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal r,
        endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (x C q 1 i (-((ab.1 + 1 : ℕ) : ℤ))))
          (phiMode C q W (-1) i ab.2)) + D by rw [hD]; abel, H.xMinus] at hb
  have e0 : bracketMap (End ℂ (V ⊗[ℂ] W))
      (endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (k C q (-1) i)) (Algebra.lsmul ℂ ℂ W (x C q (-1) i 0)))
      (endTensor ℂ V W 1 (Algebra.lsmul ℂ ℂ W (x C q 1 i (-((r + 1 : ℕ) : ℤ))))) =
      ε⁻¹ • endTensor ℂ V W (Algebra.lsmul ℂ ℂ V (k C q (-1) i)) (phiMode C q W (-1) i (r + 1)) :=
          by
    rw [← hlW, ← map_smul, ← bracketMap_lower_raising _ hL'c i r]
    simp [bracketMap_apply, endTensor_bracket]
  simp only [map_add, LinearMap.add_apply, map_sum, map_smul, LinearMap.smul_apply, e0,
    bracketMap_endTensor_one, bracketMap_lower_raising _ hLc i, hlV, bracketMap_one_left,
    map_zero, LinearMap.zero_apply, zero_add] at hb
  rw [Finset.Nat.sum_antidiagonal_succ, ← Submodule.smul_mem_iff _ (inv_ne_zero hε), smul_sub,
    ← hb]
  convert add_mem (add_mem
      (hF.bracket_mem (p := 1) (by norm_num)
        (endTensor_mem hf (Submodule.mem_top (x := (1 : End ℂ W)))) hDJ)
      (hF.bracket_mem (p := 1) (by norm_num)
        (endTensor_mem hk0 (Submodule.mem_top (x := Algebra.lsmul ℂ ℂ W (x C q (-1) i 0)))) hDJ))
    (sum_mem (t := Finset.HasAntidiagonal.antidiagonal r) fun ab _ =>
      hF.bracket_mem (p := 1) (by norm_num)
        (endTensor_mem hk0 (Submodule.mem_top (x := Algebra.lsmul ℂ ℂ W (x C q (-1) i 0))))
        (endTensor_mem (hxp (-((ab.1 + 1 : ℕ) : ℤ)))
          (Submodule.mem_top (x := phiMode C q W (-1) i ab.2)))) using 1
  rw [show phiMode C q V (-1) i 0 = Algebra.lsmul ℂ ℂ V (k C q (-1) i) by simp [phiMode, phi_zero]]
  simp only [smul_add, Finset.smul_sum, Finset.sum_add_distrib, ← bracketMap_apply,
    Units.val_inv_eq_inv_val, ε]
  module

end IsTensorAction

end QuantumGroup.QuantumAffine
