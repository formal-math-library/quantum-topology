import Canon.Lemmas.EichlerIntegral.PartialTheta
import Canon.Lemmas.Plumbing.PrincipalValue
import Canon.Lemmas.Plumbing.ZhatLattice

/-!
# Radial limits of the series of a star with three legs

The series `Ẑ` of a label of a negative definite plumbing graph need not have a limit as `q` goes to
a root of unity along a ray: only certain sums of them do for every graph.  If one vertex has degree
at most `3` and all others have degree at most `2`, then the series of a label is a finite sum of
partial theta series, and it has all these limits.

## Main results

* `Plumbing.Graph.exists_tendsto_zhatFunction`
-/

open Filter Topology Matrix

namespace Plumbing

/-- The coefficients of a vertex of degree at most `2` vanish off `-2, …, 2`. -/
theorem vertexCoeff_eq_zero_of_notMem {d : ℕ} (hd : d ≤ 2) {m : ℤ} (hm : m ∉ Finset.Icc (-2) 2) :
    vertexCoeff d m = 0 := by
  rw [Finset.mem_Icc, not_and_or] at hm
  interval_cases d
  · rw [vertexCoeff_succ, vertexCoeff_one, vertexCoeff_one]
    split_ifs <;> first | omega | norm_num
  · rw [vertexCoeff_one]
    split_ifs <;> first | omega | norm_num
  · rw [vertexCoeff_two, if_neg (by omega)]

/-- The coefficients of a vertex of degree at most `3` are `sign m` times a function of period `2`,
with finitely many exceptions. -/
theorem exists_vertexCoeff_eq_sign_mul {d : ℕ} (hd : d ≤ 3) : ∃ P : ℤ → ℂ,
    Function.Periodic P (2 : ℕ) ∧ ∀ m ∉ Finset.Icc (-2 : ℤ) 2,
      (vertexCoeff d m : ℂ) = m.sign * P m := by
  rcases hd.lt_or_eq with h | rfl
  · exact ⟨0, fun m => rfl, fun m hm => by
      simp [vertexCoeff_eq_zero_of_notMem (Nat.lt_succ_iff.1 h) hm]⟩
  · refine ⟨fun m => if 2 ∣ m then 0 else -1 / 2, fun m => by
      simp only [Nat.cast_ofNat, dvd_add_self_right], fun m _ => ?_⟩
    beta_reduce
    by_cases h2 : 2 ∣ m
    · rw [if_pos h2, mul_zero, vertexCoeff_add_three_eq_zero (k := 0) fun i => by omega,
        Rat.cast_zero]
    · rcases lt_or_ge m 0 with h | h
      · obtain ⟨i, rfl⟩ : ∃ i : ℕ, m = -(((0 : ℕ) : ℤ) + 1 + 2 * i) :=
          ⟨((-m - 1) / 2).toNat, by omega⟩
        rw [(vertexCoeff_add_three_apply 0 i).1, Int.sign_eq_neg_one_of_neg h, if_neg h2]
        norm_num
      · obtain ⟨i, rfl⟩ : ∃ i : ℕ, m = ((0 : ℕ) : ℤ) + 1 + 2 * i :=
          ⟨((m - 1) / 2).toNat, by omega⟩
        rw [(vertexCoeff_add_three_apply 0 i).2, Int.sign_eq_one_of_pos (by omega), if_neg h2]
        norm_num

namespace Graph

variable {s : ℕ} {Γ : Graph s}

/-- The exponent as a function of one entry. -/
theorem exists_zhatExponent_update_eq (h : Γ.IsNegativeDefinite) (l : Fin s → ℤ) (v : Fin s) :
    ∃ e a b : ℚ, 0 < a ∧ ∀ m : ℤ,
      Γ.zhatExponent (Function.update l v m) = e + a * (m + b) ^ 2 := by
  set B := (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ with hB
  set L : Fin s → ℚ := fun w => (Function.update l v 0 w : ℚ) with hL
  have hcast : ∀ m : ℤ, (fun w => (Function.update l v m w : ℚ)) = L + (m : ℚ) • Pi.single v 1 :=
    fun m => funext fun w => by
      rcases eq_or_ne w v with rfl | hw <;> simp [*]
  have hBv : B v v < 0 := by
    have h1 := (sq_le_dotProduct_inv h (Pi.single v 1) v).2
    have h2 : (fun w => ((Pi.single v 1 : Fin s → ℤ) w : ℚ)) = Pi.single v 1 :=
      funext fun w => by rcases eq_or_ne w v with rfl | hw <;> simp [*]
    rw [h2, ← hB, mulVec_single_one, single_dotProduct, one_mul] at h1
    have h3 : (Γ.weight v : ℚ) < 0 := by exact_mod_cast h.weight_neg v
    simp at h1
    by_contra h4
    nlinarith [not_lt.1 h4]
  have hsymm : Bᵀ = B := by
    rw [hB, transpose_nonsing_inv, transpose_map_linkingMatrix]
  refine ⟨(-3 * (s : ℚ) - ∑ w, (Γ.weight w : ℚ)) / 4 - L ⬝ᵥ B *ᵥ L / 4 +
    (B *ᵥ L) v ^ 2 / (4 * B v v), -B v v / 4, (B *ᵥ L) v / B v v, by linarith, fun m => ?_⟩
  have h1 : L ⬝ᵥ B *ᵥ Pi.single v 1 = (B *ᵥ L) v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsymm, dotProduct_single_one]
  rw [zhatExponent_eq h, hcast, ← hB, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    mulVec_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, h1,
    single_dotProduct, single_dotProduct, mulVec_single_one]
  have := hBv.ne
  simp only [smul_eq_mul, col_apply, one_mul]
  field_simp
  ring

/-- Changing an entry by twice the determinant does not leave the class of a label. -/
theorem exists_update_eq_iff (a l : Fin s → ℤ) (v : Fin s) (m : ℤ) :
    (∃ x, Function.update l v (m + (2 * Γ.linkingMatrix.det.natAbs : ℕ)) =
        a + 2 • Γ.linkingMatrix *ᵥ x) ↔
      ∃ x, Function.update l v m = a + 2 • Γ.linkingMatrix *ᵥ x := by
  set y : Fin s → ℤ := Γ.linkingMatrix.det.sign • (Γ.linkingMatrix.adjugate *ᵥ Pi.single v 1)
  have hy : Γ.linkingMatrix *ᵥ y = Pi.single v (Γ.linkingMatrix.det.natAbs : ℤ) := by
    rw [mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul,
      Int.sign_mul_self_eq_natAbs]
    ext w
    rcases eq_or_ne w v with rfl | hw <;> simp [*]
  have hup : Function.update l v (m + (2 * Γ.linkingMatrix.det.natAbs : ℕ)) =
      Function.update l v m + 2 • Γ.linkingMatrix *ᵥ y := by
    rw [hy]
    ext w
    rcases eq_or_ne w v with rfl | hw <;> simp [*]
  rw [hup]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x - y, by rw [mulVec_sub, smul_sub, ← add_sub_assoc, ← hx, add_sub_cancel_right]⟩
  · rintro ⟨x, hx⟩
    exact ⟨x + y, by rw [mulVec_add, smul_add, ← add_assoc, ← hx]⟩

/-- **Radial limits of the series of a star with three legs.**  If one vertex of a negative definite
graph has degree at most `3` and all others have degree at most `2`, the series of every label has
a radial limit at every rational point. -/
theorem exists_tendsto_zhatFunction (h : Γ.IsNegativeDefinite) {v : Fin s} (hv : Γ.degree v ≤ 3)
    (hdeg : ∀ w, w ≠ v → Γ.degree w ≤ 2) (a : Fin s → ℤ) (x : ℚ) : ∃ r : ℂ,
      Tendsto (fun t : ℝ => Γ.zhatFunction a (x + t * Complex.I)) (𝓝[>] 0) (𝓝 r) := by
  classical
  -- the values at the other vertices
  set E : Finset (Fin s → ℤ) :=
    Fintype.piFinset fun w => if w = v then {0} else Finset.Icc (-2) 2 with hE
  -- the terms, extended by `0` to all vectors
  set f : ℂ → (Fin s → ℤ) → ℂ := fun τ l =>
    if ∃ x, l = a + 2 • Γ.linkingMatrix *ᵥ x then Γ.latticeTerm τ l else 0 with hf
  have hval : ∀ τ : ℂ, 0 < τ.im →
      Γ.zhatFunction a τ = ∑ l ∈ E, ∑' m : ℤ, f τ (Function.update l v m) := by
    intro τ hτ
    have hinj := injective_add_mulVec h a
    have hsupp : Function.support (f τ) ⊆ Set.range fun x => a + 2 • Γ.linkingMatrix *ᵥ x :=
      fun l hl => by
        obtain ⟨x, hx⟩ := (ite_ne_right_iff.1 hl).1
        exact ⟨x, hx.symm⟩
    have hfx : ∀ x, f τ (a + 2 • Γ.linkingMatrix *ᵥ x) =
        Γ.latticeTerm τ (a + 2 • Γ.linkingMatrix *ᵥ x) := fun x => if_pos ⟨x, rfl⟩
    set j : {l // l ∈ E} × ℤ → (Fin s → ℤ) := fun p => Function.update p.1 v p.2 with hj
    have hE0 : ∀ l ∈ E, l v = 0 := fun l hl => by simpa using Fintype.mem_piFinset.1 hl v
    have hjinj : Function.Injective j := by
      rintro ⟨⟨l, hl⟩, m⟩ ⟨⟨l', hl'⟩, m'⟩ hjj
      have hm : m = m' := by simpa [hj] using congrFun hjj v
      refine Prod.ext (Subtype.ext (funext fun w => ?_)) hm
      rcases eq_or_ne w v with rfl | hw
      · exact (hE0 l hl).trans (hE0 l' hl').symm
      · simpa [hj, hw] using congrFun hjj w
    have hjsupp : Function.support (f τ) ⊆ Set.range j := by
      intro l hl
      have hl' : ∀ w, vertexCoeff (Γ.degree w) (l w) ≠ 0 := fun w hw => hl (by
        have h0 : ∏ u, (vertexCoeff (Γ.degree u) (l u) : ℂ) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ w) (by rw [hw, Rat.cast_zero])
        simp only [hf, latticeTerm, h0, zero_mul, ite_self])
      refine ⟨(⟨Function.update l v 0, Fintype.mem_piFinset.2 fun w => ?_⟩, l v), ?_⟩
      · rcases eq_or_ne w v with rfl | hw
        · simp
        · simp only [hw, if_false, Function.update_of_ne hw]
          exact not_not.1 fun hc => hl' w (vertexCoeff_eq_zero_of_notMem (hdeg w hw) hc)
      · simp [hj]
    have hsum : Summable (f τ) := (hinj.summable_iff fun l hl => not_not.1 fun hc =>
      hl (hsupp hc)).1 (((hasSum_zhatFunction h a hτ).1.summable).congr fun x => (hfx x).symm)
    calc Γ.zhatFunction a τ = ∑' x, f τ (a + 2 • Γ.linkingMatrix *ᵥ x) := by
          rw [tsum_congr hfx, (hasSum_zhatFunction h a hτ).1.tsum_eq]
      _ = ∑' p, f τ (j p) := (hinj.tsum_eq hsupp).trans (hjinj.tsum_eq hjsupp).symm
      _ = ∑' (l : {l // l ∈ E}) (m : ℤ), f τ (j (l, m)) := (hsum.comp_injective hjinj).tsum_prod
      _ = _ := by rw [tsum_fintype, ← Finset.sum_coe_sort E]
  have hlim : ∀ l ∈ E, ∃ r : ℂ, Tendsto (fun t : ℝ =>
      ∑' m : ℤ, f (x + t * Complex.I) (Function.update l v m)) (𝓝[>] 0) (𝓝 r) := by
    intro l _
    obtain ⟨e, α, β, hα, he⟩ := exists_zhatExponent_update_eq h l v
    obtain ⟨P, hP, hPc⟩ := exists_vertexCoeff_eq_sign_mul hv
    set K : ℂ := ∏ w ∈ Finset.univ.erase v, (vertexCoeff (Γ.degree w) (l w) : ℂ) with hK
    have hprod : ∀ m : ℤ, ∏ w, (vertexCoeff (Γ.degree w) (Function.update l v m w) : ℂ) =
        vertexCoeff (Γ.degree v) m * K := fun m => by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v), Function.update_self, hK]
      congr 1
      exact Finset.prod_congr rfl fun w hw => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
    set C : ℤ → Prop := fun m => ∃ x, Function.update l v m = a + 2 • Γ.linkingMatrix *ᵥ x with hC
    set Q : ℤ → ℂ := fun m => if C m then P m * K else 0 with hQ
    have hdet : 0 < Γ.linkingMatrix.det.natAbs := by
      rw [Int.natAbs_pos]
      intro h0
      have h1 := h.isUnit_det.ne_zero
      rw [show Γ.linkingMatrix.map (Int.cast : ℤ → ℚ) = (Int.castRingHom ℚ).mapMatrix
        Γ.linkingMatrix from rfl, ← RingHom.map_det, h0, map_zero] at h1
      exact h1 rfl
    have hQper : Function.Periodic Q (2 * Γ.linkingMatrix.det.natAbs : ℕ) := fun m => by
      have h1 : P (m + (2 * Γ.linkingMatrix.det.natAbs : ℕ)) = P m := by
        rw [mul_comm, Nat.cast_mul]
        exact hP.int_mul Γ.linkingMatrix.det.natAbs m
      simp only [hQ, hC, exists_update_eq_iff, h1]
    obtain ⟨r, hr⟩ := EichlerIntegral.exists_tendsto_tsum_mul_exp_sq_add
      (c := fun m => if C m then (vertexCoeff (Γ.degree v) m : ℂ) * K else 0)
      (Nat.mul_pos two_pos hdet) hQper (Finset.Icc (-2) 2) (fun m hm => by
        simp only [hQ, hPc m hm]
        split_ifs <;> ring) hα β x
    have hexp : Tendsto (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * (e : ℂ) *
        (x + t * Complex.I))) (𝓝[>] 0) (𝓝 (Complex.exp (2 * Real.pi * Complex.I * (e : ℂ) *
          (x + (0 : ℝ) * Complex.I)))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    refine ⟨_, (hexp.mul hr).congr fun t => ?_⟩
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    simp only [hf, latticeTerm, hprod, he]
    split_ifs
    · rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · rw [zero_mul, mul_zero]
  choose! r hr using hlim
  refine ⟨∑ l ∈ E, r l, (tendsto_finsetSum E hr).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [hval]
  rw [Complex.add_im, ← Complex.ofReal_ratCast, Complex.ofReal_im]
  simpa using ht

end Graph

end Plumbing
