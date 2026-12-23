import Canon.Lemmas.Subfactor.Haagerup.Expectation

/-!
# The model of the Haagerup subfactor: the algebra of the matrices `Γ(a, y)`

For an Izumi system `S` on a star-algebra `A` the matrices
`Γ(a, y) = [[a, √d s⋆ ρ(y)], [y, ρ(a) + √(d - 1) t₀⋆ ρ(y)]]` are closed under products and
adjoints, for all `a`, `y` (`Haagerup.IzumiSystem.Γ_mul`, `Haagerup.IzumiSystem.star_Γ`): entry
by entry these are the intertwining relations of `s` and `t₀` and the associativity identity of
the Q-system. Hence the generating sets of the twisted core, of the big algebra and of the small
algebra are already star-subalgebras (`mem_twistedCore_iff`, `mem_bigAlg_iff`,
`mem_smallAlg_iff`).
-/

open Cuntz

namespace Haagerup

namespace IzumiSystem

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (S : IzumiSystem A)

/-! ### Degrees -/

/-- The product of elements of degrees `k` and `l` has degree `k + l`. -/
theorem mul_mem_gr_of_eq {k l m : ℤ} {a b : A} (ha : a ∈ S.gr k) (hb : b ∈ S.gr l)
    (h : k + l = m) : a * b ∈ S.gr m :=
  h ▸ S.mul_mem_gr ha hb

/-- The adjoint of an element of degree `k` has degree `-k`. -/
theorem star_mem_gr_of_eq {k m : ℤ} {a : A} (ha : a ∈ S.gr k) (h : -k = m) : star a ∈ S.gr m :=
  h ▸ S.star_mem_gr ha

/-- The unit has degree zero. -/
theorem one_mem_gr : (1 : A) ∈ S.gr 0 :=
  one_mem_graded

/-- The endomorphism `S.ρ` preserves degrees. -/
theorem ρ_mem_gr {k : ℤ} {x : A} (hx : x ∈ S.gr k) : S.ρ x ∈ S.gr k :=
  S.ρ_mem_graded k x hx

/-! ### The Cuntz relations of the letters -/

/-- The generator `S.s` is an isometry. -/
theorem star_s_mul_s : star S.s * S.s = 1 := by
  simpa using S.cuntz.star_mul none none

/-- The ranges of `S.s` and `S.t g` are orthogonal: `star S.s * S.t g = 0`. -/
theorem star_s_mul_t (g : ZMod 3) : star S.s * S.t g = 0 := by
  simpa using S.cuntz.star_mul none (some g)

/-- The ranges of `S.t g` and `S.s` are orthogonal: `star (S.t g) * S.s = 0`. -/
theorem star_t_mul_s (g : ZMod 3) : star (S.t g) * S.s = 0 := by
  simpa using S.cuntz.star_mul (some g) none

/-- The generators `S.t g` are isometries with pairwise orthogonal ranges. -/
theorem star_t_mul_t (g h : ZMod 3) : star (S.t g) * S.t h = if g = h then 1 else 0 := by
  simpa using S.cuntz.star_mul (some g) (some h)

/-! ### The relations in adjoint form -/

/-- The adjoint of the isometry `S.s` intertwines the square of `S.ρ` with the identity. -/
theorem star_s_mul_ρ_ρ (x : A) : star S.s * S.ρ (S.ρ x) = x * star S.s := by
  have h := congrArg star (S.ρ_ρ_mul_s (star x))
  simpa [star_mul, map_star] using h

/-- The adjoint of the isometry `S.t 0` intertwines the square of `S.ρ` with `S.ρ`. -/
theorem star_t_mul_ρ_ρ (x : A) : star (S.t 0) * S.ρ (S.ρ x) = S.ρ x * star (S.t 0) := by
  have h := congrArg star (S.ρ_ρ_mul_t 0 (star x))
  rw [S.α_zero] at h
  simpa [star_mul, map_star] using h

/-- The identity `star S.s * star (S.ρ (S.t 0)) = star S.s * star (S.t 0)`. -/
theorem star_s_mul_star_ρ_t : star S.s * star (S.ρ (S.t 0)) = star S.s * star (S.t 0) := by
  have h := congrArg star (S.ρ_t_mul_s 0)
  simpa [star_mul] using h

/-- The square of the complex number `√d` is `d`. -/
theorem sqrt_d_mul_self : (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) = (d : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt d_pos.le]

/-- The square of the complex number `√(d - 1)` is `d - 1`. -/
theorem sqrt_d_sub_one_mul_self :
    (Real.sqrt (d - 1) : ℂ) * (Real.sqrt (d - 1) : ℂ) = (d : ℂ) - 1 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith [three_lt_d])]
  push_cast
  ring

/-- The square root of `d` is not zero. -/
theorem sqrt_d_ne_zero : (Real.sqrt d : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero]
  exact (Real.sqrt_pos.mpr d_pos).ne'

/-- `d` is not zero as a complex number. -/
theorem d_ne_zero : (d : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero]
  exact d_pos.ne'

/-- The adjoint of the associativity identity of the Q-system. -/
theorem star_qsystem :
    (Real.sqrt d : ℂ) • star (S.ρ S.s) + ((d : ℂ) - 1) • (star (S.t 0) * star (S.ρ (S.t 0))) =
      (Real.sqrt d : ℂ) • star S.s + ((d : ℂ) - 1) • (star (S.t 0) * star (S.t 0)) := by
  have h := congrArg star S.qsystem
  have h1 : star ((d : ℂ) - 1) = (d : ℂ) - 1 := by
    simp
  simpa [star_add, star_smul, star_mul, h1] using h

/-! ### Products and adjoints of the matrices `Γ(a, y)` -/

/-- `S.Γ 1 0` is the identity matrix. -/
theorem Γ_one : S.Γ 1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Γ]

/-- `S.Γ` is additive in its two arguments together. -/
theorem Γ_add (a y a' y' : A) : S.Γ (a + a') (y + y') = S.Γ a y + S.Γ a' y' := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Γ, mul_add, add_add_add_comm]

/-- `S.Γ` commutes with scalar multiplication of its two arguments together. -/
theorem Γ_smul (c : ℂ) (a y : A) : S.Γ (c • a) (c • y) = c • S.Γ a y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Γ, smul_smul, mul_comm, -Complex.coe_smul]

/-- The product of `S.Γ a y` and `S.Γ a' y'` is again a matrix `S.Γ`, with explicit arguments. -/
theorem Γ_mul (a y a' y' : A) :
    S.Γ a y * S.Γ a' y' =
      S.Γ (a * a' + (Real.sqrt d : ℂ) • (star S.s * S.ρ y * y'))
        (y * a' + S.ρ a * y' + (Real.sqrt (d - 1) : ℂ) • (star (S.t 0) * S.ρ y * y')) := by
  have h1 : star S.s * (S.ρ (S.ρ a) * S.ρ y') = a * (star S.s * S.ρ y') := by
    rw [← mul_assoc, star_s_mul_ρ_ρ, mul_assoc]
  have h2 : star S.s * (star (S.ρ (S.t 0)) * (S.ρ (S.ρ y) * S.ρ y')) =
      star S.s * (S.ρ y * (star (S.t 0) * S.ρ y')) := by
    rw [← mul_assoc, star_s_mul_star_ρ_t, mul_assoc, ← mul_assoc (star (S.t 0)),
      star_t_mul_ρ_ρ, mul_assoc]
  have k1 : y * (star S.s * S.ρ y') = star S.s * (S.ρ (S.ρ y) * S.ρ y') := by
    rw [← mul_assoc, ← star_s_mul_ρ_ρ, mul_assoc]
  have k2 : star (S.t 0) * (S.ρ (S.ρ a) * S.ρ y') = S.ρ a * (star (S.t 0) * S.ρ y') := by
    rw [← mul_assoc, star_t_mul_ρ_ρ, mul_assoc]
  have k3 : star (S.t 0) * (S.ρ y * (star (S.t 0) * S.ρ y')) =
      star (S.t 0) * (star (S.t 0) * (S.ρ (S.ρ y) * S.ρ y')) := by
    rw [← mul_assoc (S.ρ y), ← star_t_mul_ρ_ρ, mul_assoc]
  have hZ := congrArg (fun x => x * (S.ρ (S.ρ y) * S.ρ y')) S.star_qsystem
  simp only [add_mul, smul_mul_assoc, mul_assoc] at hZ
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Γ, Matrix.mul_apply, Fin.sum_univ_two, -Complex.coe_smul]
  · simp only [Γ, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_add, map_mul, map_smul, map_star]
    simp only [mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, mul_assoc]
    rw [h1, h2]
    module
  · simp [Γ, Matrix.mul_apply, Fin.sum_univ_two, -Complex.coe_smul, add_mul, add_assoc]
  · simp only [Γ, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_add, map_mul, map_smul, map_star]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, mul_assoc]
    rw [k1, k2, k3, sqrt_d_sub_one_mul_self, eq_sub_of_add_eq hZ]
    module

/-- The adjoint of `S.Γ a y` is `S.Γ (star a) (√d • (S.ρ (star y) * S.s))`. -/
theorem star_Γ (a y : A) :
    star (S.Γ a y) = S.Γ (star a) ((Real.sqrt d : ℂ) • (S.ρ (star y) * S.s)) := by
  have hc : star (Real.sqrt d : ℂ) = (Real.sqrt d : ℂ) := by simp
  have he : star (Real.sqrt (d - 1) : ℂ) = (Real.sqrt (d - 1) : ℂ) := by simp
  have h1 : star S.s * (S.ρ (S.ρ (star y)) * S.ρ S.s) = ((d : ℂ)⁻¹) • star y := by
    rw [← mul_assoc, star_s_mul_ρ_ρ, mul_assoc, S.star_s_mul_ρ_s, mul_smul_comm, mul_one]
  have h2 : star (S.t 0) * (S.ρ (S.ρ (star y)) * S.ρ S.s) =
      ((Real.sqrt d : ℂ)⁻¹) • (S.ρ (star y) * S.t 0) := by
    rw [← mul_assoc, star_t_mul_ρ_ρ, mul_assoc, S.star_t_mul_ρ_s, mul_smul_comm]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Γ, Matrix.star_apply]
  · simp only [Γ, Matrix.star_apply, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_smul, map_mul]
    rw [mul_smul_comm, smul_smul, h1, smul_smul, sqrt_d_mul_self, mul_inv_cancel₀ d_ne_zero,
      one_smul]
  · simp only [Γ, Matrix.star_apply, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      star_smul, star_mul, star_star, map_star, hc]
  · simp only [Γ, Matrix.star_apply, Fin.isValue, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one,
      star_add, star_smul, star_mul, star_star, map_star, map_smul, map_mul, he]
    have h2' : star (S.t 0) * (star (S.ρ (S.ρ y)) * S.ρ S.s) =
        ((Real.sqrt d : ℂ)⁻¹) • (star (S.ρ y) * S.t 0) := by
      simpa only [map_star] using h2
    rw [mul_smul_comm, h2', smul_smul (Real.sqrt d : ℂ), mul_inv_cancel₀ sqrt_d_ne_zero,
      one_smul]

/-! ### The three algebras -/

/-- A matrix lies in the twisted core iff its four entries have degrees `0`, `-1`, `1` and `0`. -/
theorem mem_twistedCore_iff {T : Matrix (Fin 2) (Fin 2) A} :
    T ∈ S.twistedCore ↔
      T 0 0 ∈ S.gr 0 ∧ T 0 1 ∈ S.gr (-1) ∧ T 1 0 ∈ S.gr 1 ∧ T 1 1 ∈ S.gr 0 := by
  refine ⟨fun hT => ?_, fun hT => StarAlgebra.subset_adjoin ℂ _ hT⟩
  induction hT using StarAlgebra.adjoin_induction with
  | mem T hT => exact hT
  | algebraMap c =>
    have h1 : algebraMap ℂ A c ∈ S.gr 0 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ S.one_mem_gr
    simp [Matrix.algebraMap_matrix_apply, h1]
  | add T T' _ _ h h' =>
    exact ⟨add_mem h.1 h'.1, add_mem h.2.1 h'.2.1, add_mem h.2.2.1 h'.2.2.1,
      add_mem h.2.2.2 h'.2.2.2⟩
  | mul T T' _ _ h h' =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ⟨add_mem (S.mul_mem_gr_of_eq h.1 h'.1 (by norm_num)) (S.mul_mem_gr_of_eq h.2.1 h'.2.2.1 (by norm_num)),
      add_mem (S.mul_mem_gr_of_eq h.1 h'.2.1 (by norm_num)) (S.mul_mem_gr_of_eq h.2.1 h'.2.2.2 (by norm_num)),
      add_mem (S.mul_mem_gr_of_eq h.2.2.1 h'.1 (by norm_num))
        (S.mul_mem_gr_of_eq h.2.2.2 h'.2.2.1 (by norm_num)),
      add_mem (S.mul_mem_gr_of_eq h.2.2.1 h'.2.1 (by norm_num))
        (S.mul_mem_gr_of_eq h.2.2.2 h'.2.2.2 (by norm_num))⟩
  | star T _ h =>
    simp only [Matrix.star_apply]
    exact ⟨S.star_mem_gr_of_eq h.1 (by norm_num), S.star_mem_gr_of_eq h.2.2.1 (by norm_num),
      S.star_mem_gr_of_eq h.2.1 (by norm_num), S.star_mem_gr_of_eq h.2.2.2 (by norm_num)⟩

/-- The big algebra consists of the matrices `S.Γ a y` with `a` of degree `0` and `y` of degree `1`.
-/
theorem mem_bigAlg_iff {T : Matrix (Fin 2) (Fin 2) A} :
    T ∈ S.bigAlg ↔ ∃ a ∈ S.gr 0, ∃ y ∈ S.gr 1, T = S.Γ a y := by
  refine ⟨fun hT => ?_, fun hT => StarAlgebra.subset_adjoin ℂ _ hT⟩
  induction hT using StarAlgebra.adjoin_induction with
  | mem T hT => exact hT
  | algebraMap c =>
    refine ⟨c • 1, Submodule.smul_mem _ _ S.one_mem_gr, 0, zero_mem _, ?_⟩
    have h := S.Γ_smul c 1 0
    rw [smul_zero, Γ_one] at h
    rw [h, Algebra.algebraMap_eq_smul_one]
  | add T T' _ _ h h' =>
    obtain ⟨a, ha, y, hy, rfl⟩ := h
    obtain ⟨a', ha', y', hy', rfl⟩ := h'
    exact ⟨a + a', add_mem ha ha', y + y', add_mem hy hy', (S.Γ_add a y a' y').symm⟩
  | mul T T' _ _ h h' =>
    obtain ⟨a, ha, y, hy, rfl⟩ := h
    obtain ⟨a', ha', y', hy', rfl⟩ := h'
    have hs : star S.s ∈ S.gr (-2) := S.star_mem_gr_of_eq S.s_mem_gr rfl
    have ht : star (S.t 0) ∈ S.gr (-1) := S.star_mem_gr_of_eq (S.t_mem_gr 0) rfl
    have h1 : star S.s * S.ρ y ∈ S.gr (-1) := S.mul_mem_gr_of_eq hs (S.ρ_mem_gr hy) (by norm_num)
    have h2 : star (S.t 0) * S.ρ y ∈ S.gr 0 := S.mul_mem_gr_of_eq ht (S.ρ_mem_gr hy) (by norm_num)
    refine ⟨_, ?_, _, ?_, S.Γ_mul a y a' y'⟩
    · exact add_mem (S.mul_mem_gr_of_eq ha ha' (by norm_num))
        (Submodule.smul_mem _ _ (S.mul_mem_gr_of_eq h1 hy' (by norm_num)))
    · exact add_mem (add_mem (S.mul_mem_gr_of_eq hy ha' (by norm_num))
        (S.mul_mem_gr_of_eq (S.ρ_mem_gr ha) hy' (by norm_num)))
        (Submodule.smul_mem _ _ (S.mul_mem_gr_of_eq h2 hy' (by norm_num)))
  | star T _ h =>
    obtain ⟨a, ha, y, hy, rfl⟩ := h
    refine ⟨_, S.star_mem_gr_of_eq ha (by norm_num), _, ?_, S.star_Γ a y⟩
    exact Submodule.smul_mem _ _
      (S.mul_mem_gr_of_eq (S.ρ_mem_gr (S.star_mem_gr_of_eq hy rfl)) S.s_mem_gr (by norm_num))

/-- The small algebra consists of the matrices `S.Γ a 0` with `a` of degree `0`. -/
theorem mem_smallAlg_iff {T : Matrix (Fin 2) (Fin 2) A} :
    T ∈ S.smallAlg ↔ ∃ a ∈ S.gr 0, T = S.Γ a 0 := by
  refine ⟨fun hT => ?_, fun hT => StarAlgebra.subset_adjoin ℂ _ hT⟩
  induction hT using StarAlgebra.adjoin_induction with
  | mem T hT => exact hT
  | algebraMap c =>
    refine ⟨c • 1, Submodule.smul_mem _ _ S.one_mem_gr, ?_⟩
    have h := S.Γ_smul c 1 0
    rw [smul_zero, Γ_one] at h
    rw [h, Algebra.algebraMap_eq_smul_one]
  | add T T' _ _ h h' =>
    obtain ⟨a, ha, rfl⟩ := h
    obtain ⟨a', ha', rfl⟩ := h'
    refine ⟨a + a', add_mem ha ha', ?_⟩
    have h := S.Γ_add a 0 a' 0
    rw [add_zero] at h
    exact h.symm
  | mul T T' _ _ h h' =>
    obtain ⟨a, ha, rfl⟩ := h
    obtain ⟨a', ha', rfl⟩ := h'
    refine ⟨a * a', S.mul_mem_gr_of_eq ha ha' (by norm_num), ?_⟩
    rw [Γ_mul]
    simp
  | star T _ h =>
    obtain ⟨a, ha, rfl⟩ := h
    refine ⟨star a, S.star_mem_gr_of_eq ha (by norm_num), ?_⟩
    rw [star_Γ]
    simp

/-- The small algebra is contained in the big algebra. -/
theorem smallAlg_le_bigAlg : S.smallAlg ≤ S.bigAlg := by
  intro T hT
  obtain ⟨a, ha, rfl⟩ := S.mem_smallAlg_iff.mp hT
  exact S.mem_bigAlg_iff.mpr ⟨a, ha, 0, zero_mem _, rfl⟩

/-- `S.Γ a y` lies in the twisted core when `a` has degree `0` and `y` has degree `1`. -/
theorem Γ_mem_twistedCore {a y : A} (ha : a ∈ S.gr 0) (hy : y ∈ S.gr 1) :
    S.Γ a y ∈ S.twistedCore := by
  have hs : star S.s ∈ S.gr (-2) := S.star_mem_gr_of_eq S.s_mem_gr rfl
  have ht : star (S.t 0) ∈ S.gr (-1) := S.star_mem_gr_of_eq (S.t_mem_gr 0) rfl
  refine S.mem_twistedCore_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · simpa [Γ] using ha
  · have h : (Real.sqrt d : ℂ) • (star S.s * S.ρ y) ∈ S.gr (-1) :=
      Submodule.smul_mem _ _ (S.mul_mem_gr_of_eq hs (S.ρ_mem_gr hy) (by norm_num))
    simpa [Γ, -Complex.coe_smul] using h
  · simpa [Γ] using hy
  · have h : S.ρ a + (Real.sqrt (d - 1) : ℂ) • (star (S.t 0) * S.ρ y) ∈ S.gr 0 :=
      add_mem (S.ρ_mem_gr ha)
        (Submodule.smul_mem _ _ (S.mul_mem_gr_of_eq ht (S.ρ_mem_gr hy) (by norm_num)))
    simpa [Γ, -Complex.coe_smul] using h

/-- The big algebra is contained in the twisted core. -/
theorem bigAlg_le_twistedCore : S.bigAlg ≤ S.twistedCore := by
  intro T hT
  obtain ⟨a, ha, y, hy, rfl⟩ := S.mem_bigAlg_iff.mp hT
  exact S.Γ_mem_twistedCore ha hy

/-- The generators `S.yGen l` have degree one. -/
theorem yGen_mem_gr (l : Letter) : S.yGen l ∈ S.gr 1 := by
  cases l with
  | none =>
    exact S.mul_mem_gr_of_eq S.s_mem_gr (S.star_mem_gr_of_eq (S.t_mem_gr 0) rfl) (by norm_num)
  | some g => exact S.t_mem_gr g

/-- The elements `S.qb j` lie in the big algebra. -/
theorem qb_mem_bigAlg (j : Option Letter) : S.qb j ∈ S.bigAlg := by
  cases j with
  | none => exact one_mem _
  | some l => exact S.mem_bigAlg_iff.mpr ⟨0, zero_mem _, S.yGen l, S.yGen_mem_gr l, rfl⟩

end IzumiSystem

end Haagerup
