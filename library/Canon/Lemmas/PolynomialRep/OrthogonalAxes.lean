/-
Representations of the orthogonal group in which the sign changes act as on the coordinates.
-/
import Canon.Lemmas.PolynomialRep.CurveRestriction
import Canon.Lemmas.PolynomialRep.OrthogonalMinimal
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Representations with the coordinate axes as joint eigenlines

A representation of `O(N, ℂ)` with a basis on which the sign changes act as on the coordinate
vectors, whose coefficients on the rotations of one plane are polynomial and which is injective
there, is the vector representation (`OrthogonalGroup.exists_basis_eq_toLin_of_axes`). With
`OrthogonalGroup.exists_basis_weight` this gives `OrthogonalGroup.exists_basis_eq_toLin`.
-/

open Matrix Module

/-- A root of unity separates the powers of exponent other than one and minus one. -/
theorem Complex.exists_units_zpow_eq_one {m : ℤ} (hm : m ≠ 1) (hm' : m ≠ -1) :
    ∃ z : ℂˣ, z ≠ 1 ∧ (z : ℂ) ^ m = 1 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · refine ⟨Units.mk0 2 two_ne_zero, fun h => ?_, zpow_zero _⟩
    have := congrArg Units.val h
    norm_num at this
  have hn : 1 < m.natAbs := by omega
  have hζ := Complex.isPrimitiveRoot_exp m.natAbs (by omega)
  refine ⟨(hζ.isUnit (by omega)).unit, fun h => hζ.ne_one hn (congrArg Units.val h), ?_⟩
  rw [IsUnit.unit_spec]
  exact (hζ.zpow_eq_one_iff_dvd m).2 (Int.natAbs_dvd.2 dvd_rfl)

namespace OrthogonalGroup

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  (ρ : orthogonalGroup (Fin N) ℂ →* Module.End ℂ W) (b : Basis (Fin N) ℂ W)

/-- A function of the parameter obtained from a polynomial in the entries of the rotation is a
polynomial up to a power of the parameter. -/
theorem exists_eval_rot {p q : Fin N} (hpq : p ≠ q) (P : MvPolynomial (Fin N × Fin N) ℂ) :
    ∃ (K : ℕ) (Q : Polynomial ℂ), ∀ z : ℂˣ,
      (z : ℂ) ^ K * MvPolynomial.eval (Function.uncurry (rot hpq z).1) P = Q.eval (z : ℂ) := by
  refine MvPolynomial.exists_pow_mul_eval_eq
    (fun z => Function.uncurry (rot hpq z).1) (fun ij => ?_) P
  let c : Polynomial ℂ := Polynomial.C (1 / 2) * (Polynomial.X ^ 2 + 1)
  let s : Polynomial ℂ := Polynomial.C (1 / (2 * Complex.I)) * (Polynomial.X ^ 2 - 1)
  refine ⟨if ij.1 = p then (if ij.2 = p then c else if ij.2 = q then s else 0)
    else if ij.1 = q then (if ij.2 = p then -s else if ij.2 = q then c else 0)
    else if ij.1 = ij.2 then Polynomial.X else 0, fun z => ?_⟩
  change (z : ℂ) * rotationMatrix p q (rotCos z) (rotSin z) ij.1 ij.2 = _
  simp only [rotationMatrix, Matrix.of_apply]
  have hc : c.eval (z : ℂ) = (z : ℂ) * rotCos z := by
    simp only [c, rotCos, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    field_simp
  have hs : s.eval (z : ℂ) = (z : ℂ) * rotSin z := by
    simp only [s, rotSin, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    field_simp
  split_ifs <;> simp [hc, hs]

section Axes

variable {ρ b} (hb : ∀ i, b i ∈ weightSpace ρ {i})
include hb

/-- The coordinates of the image of a vector under a sign change. -/
theorem repr_signElem (a l : Fin N) (w : W) :
    b.repr (ρ (signElem a) w) l = if a = l then -b.repr w l else b.repr w l := by
  have h : b.coord l ∘ₗ ρ (signElem a) = (if a = l then (-1 : ℂ) else 1) • b.coord l := by
    refine b.ext fun m => ?_
    rw [LinearMap.comp_apply, (mem_weightSpace ρ).1 (hb m) a, LinearMap.smul_apply,
      Basis.coord_apply, Basis.coord_apply]
    by_cases hm : m = l
    · subst hm
      by_cases ha : a = m <;> simp [ha]
    · by_cases ha : a = m <;> simp [ha, Finsupp.single_eq_of_ne, Ne.symm hm]
  have h' := LinearMap.congr_fun h w
  rw [LinearMap.comp_apply, LinearMap.smul_apply, Basis.coord_apply, Basis.coord_apply] at h'
  rw [h', smul_eq_mul]
  split <;> simp

/-- A vector with the signs of the coordinate `j` is a multiple of the basis vector `j`. -/
theorem eq_smul_of_mem_weightSpace {j : Fin N} {w : W} (hw : w ∈ weightSpace ρ {j}) :
    w = b.repr w j • b j := by
  refine b.repr.injective (Finsupp.ext fun i => ?_)
  rw [map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
  by_cases hij : i = j
  · rw [hij, Finsupp.single_eq_same]
  rw [Finsupp.single_eq_of_ne hij]
  have h := repr_signElem hb i i w
  rw [(mem_weightSpace ρ).1 hw i, if_neg (fun h => hij (Finset.mem_singleton.1 h)),
    if_pos rfl] at h
  exact CharZero.eq_neg_self_iff.1 h

/-- A rotation fixes the axes outside its plane. -/
theorem rot_apply_of_ne {p q j : Fin N} (hpq : p ≠ q) (hjp : j ≠ p) (hjq : j ≠ q) (z : ℂˣ) :
    ρ (rot hpq z) (b j) = b j := by
  have hscal : ∀ z : ℂˣ, ∃ c : ℂ, ρ (rot hpq z) (b j) = c • b j := by
    intro z
    let w := ρ (rot hpq z) (b j)
    have hsw : ∀ a, a ≠ p → a ≠ q → ρ (signElem a) w = if a = j then -w else w := by
      intro a hap haq
      change ρ (signElem a) (ρ (rot hpq z) (b j)) = _
      rw [← Module.End.mul_apply, ← map_mul, signElem_mul_rot hpq hap haq, map_mul,
        Module.End.mul_apply, (mem_weightSpace ρ).1 (hb j) a]
      by_cases haj : a = j
      · rw [if_pos (Finset.mem_singleton.2 haj), if_pos haj, map_neg]
      · rw [if_neg (fun h => haj (Finset.mem_singleton.1 h)), if_neg haj]
    refine ⟨b.repr w j, ?_⟩
    have hj : ∀ l, l ≠ j → b.repr w l = 0 := by
      intro l hl
      have h' := repr_signElem hb j l w
      rw [hsw j hjp hjq, if_pos rfl, if_neg hl.symm, map_neg, Finsupp.neg_apply] at h'
      exact CharZero.neg_eq_self_iff.1 h'
    refine b.repr.injective (Finsupp.ext fun l => ?_)
    rw [map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
    by_cases hl : l = j
    · rw [hl, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne hl, show b.repr (ρ (rot hpq z) (b j)) l = 0 from hj l hl]
  choose c hc using hscal
  have hne := b.ne_zero j
  have hmul : ∀ z w, c (z * w) = c w * c z := fun z w => by
    refine smul_left_injective ℂ hne ?_
    change c (z * w) • b j = (c w * c z) • b j
    rw [← hc, map_mul, map_mul, Module.End.mul_apply, hc, map_smul, hc, smul_smul]
  have hone : c 1 = 1 := smul_left_injective ℂ hne (by
    change c 1 • b j = (1 : ℂ) • b j
    rw [← hc, map_one, map_one, one_smul, Module.End.one_apply])
  have hinv : ∀ z, c z⁻¹ = c z := fun z => smul_left_injective ℂ hne (by
    change c z⁻¹ • b j = c z • b j
    have hp : ρ (signElem p) (b j) = b j := by
      rw [(mem_weightSpace ρ).1 (hb j) p, if_neg (fun h => hjp (Finset.mem_singleton.1 h).symm)]
    rw [← hc, ← signElem_mul_rot_mul_signElem_left hpq, map_mul, map_mul, Module.End.mul_apply,
      Module.End.mul_apply, hp, hc, map_smul, hp])
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_eq_mul_self (z : ℂ)
  have hw0 : w ≠ 0 := fun h => z.ne_zero (by rw [hw, h, mul_zero])
  have h2 := hmul (Units.mk0 w hw0)⁻¹ (Units.mk0 w hw0)
  rw [inv_mul_cancel, hone, hinv] at h2
  rw [hc, show z = Units.mk0 w hw0 * Units.mk0 w hw0 from Units.ext hw, hmul, ← h2, one_smul]

/-- The axes can be scaled so that the exchanges of two coordinates exchange them. -/
theorem exists_basis_swap : ∃ f : Basis (Fin N) ℂ W, (∀ i, f i ∈ weightSpace ρ {i}) ∧
    ∀ p q j, ρ (permElem (Equiv.swap p q)) (f j) = f (Equiv.swap p q j) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨b, hb, fun p => p.elim0⟩
  let i₀ : Fin N := ⟨0, hN⟩
  let v : Fin N → W := fun i => ρ (permElem (Equiv.swap i₀ i)) (b i₀)
  have hv : ∀ i, v i ∈ weightSpace ρ {i} := fun i => by
    have := permElem_mem_weightSpace ρ (Equiv.swap i₀ i) (hb i₀)
    simpa using this
  have hinv : ∀ (σ : Equiv.Perm (Fin N)) (w : W), ρ (permElem σ⁻¹) (ρ (permElem σ) w) = w :=
    fun σ w => by
      rw [← Module.End.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one,
        Module.End.one_apply]
  have hv0 : ∀ i, v i ≠ 0 := fun i h => b.ne_zero i₀ (by
    rw [← hinv (Equiv.swap i₀ i) (b i₀), show ρ (permElem (Equiv.swap i₀ i)) (b i₀) = 0 from h,
      map_zero])
  have hli := linearIndependent_of_mem_weightSpace ρ (fun i : Fin N => ({i} : Finset (Fin N)))
    Finset.singleton_injective v hv hv0
  have : Nonempty (Fin N) := ⟨i₀⟩
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli (Module.finrank_eq_card_basis b).symm,
    fun i => by rw [coe_basisOfLinearIndependentOfCardEqFinrank]; exact hv i, ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  have hsame : ∀ w, ρ (permElem (1 : Equiv.Perm (Fin N))) w = w := fun w => by
    rw [map_one, map_one, Module.End.one_apply]
  have hout : ∀ p q j, j ≠ p → j ≠ q → ρ (permElem (Equiv.swap p q)) (v j) = v j := by
    intro p q j hjp hjq
    by_cases hpq : p = q
    · rw [hpq, Equiv.swap_self]
      exact hsame _
    have hfix : ρ (permElem (Equiv.swap p q)) (b j) = b j := by
      rw [permElem_swap hpq, map_mul, Module.End.mul_apply, rot_apply_of_ne hb hpq hjp hjq,
        (mem_weightSpace ρ).1 (hb j) q, if_neg (fun h => hjq (Finset.mem_singleton.1 h).symm)]
    rw [eq_smul_of_mem_weightSpace hb (hv j), map_smul, hfix]
  have hi₀ : v i₀ = b i₀ := by
    change ρ (permElem (Equiv.swap i₀ i₀)) (b i₀) = b i₀
    rw [Equiv.swap_self]
    exact hsame _
  have hbase : ∀ p, ρ (permElem (Equiv.swap i₀ p)) (v i₀) = v p := fun p => by rw [hi₀]
  have hback : ∀ p, ρ (permElem (Equiv.swap i₀ p)) (v p) = v i₀ := fun p => by
    rw [hi₀]
    conv_lhs => rw [show Equiv.swap i₀ p = (Equiv.swap i₀ p)⁻¹ from (Equiv.swap_inv _ _).symm]
    exact hinv _ _
  have hmove : ∀ p q, ρ (permElem (Equiv.swap p q)) (v p) = v q := by
    intro p q
    by_cases hpq : p = q
    · rw [hpq, Equiv.swap_self]
      exact hsame _
    by_cases hp : p = i₀
    · rw [hp, hbase]
    by_cases hq : q = i₀
    · rw [hq, Equiv.swap_comm, hback]
    rw [show Equiv.swap p q =
        Equiv.swap i₀ p * Equiv.swap i₀ q * Equiv.swap i₀ p from ?_]
    · rw [map_mul, map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hback,
        hbase, hout i₀ p q hq (Ne.symm hpq)]
    · have h := Equiv.swap_apply_apply (Equiv.swap i₀ p) i₀ q
      rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hq (Ne.symm hpq),
        Equiv.swap_inv] at h
  intro p q j
  by_cases hjp : j = p
  · rw [hjp, Equiv.swap_apply_left, hmove]
  by_cases hjq : j = q
  · rw [hjq, Equiv.swap_apply_right, Equiv.swap_comm, hmove]
  · rw [Equiv.swap_apply_of_ne_of_ne hjp hjq, hout p q j hjp hjq]

/-- **A representation with the coordinate axes as eigenlines is the vector representation.** -/
theorem exists_basis_eq_toLin_of_axes {p q : Fin N} (hpq : p ≠ q)
    (hpoly : ∀ (v : W) (φ : W →ₗ[ℂ] ℂ), ∃ P : MvPolynomial (Fin N × Fin N) ℂ, ∀ z : ℂˣ,
      φ (ρ (rot hpq z) v) = MvPolynomial.eval (Function.uncurry (rot hpq z).1) P)
    (hinj : ∀ z : ℂˣ, ρ (rot hpq z) = 1 → rot hpq z = 1) :
    ∃ f : Basis (Fin N) ℂ W, ∀ g, ρ g = Matrix.toLinAlgEquiv f g.1 := by
  obtain ⟨f, hf, hswap⟩ := exists_basis_swap hb
  refine ⟨f, fun g => ?_⟩
  let ν : orthogonalGroup (Fin N) ℂ →* Module.End ℂ W :=
    (Matrix.toLinAlgEquiv f).toAlgHom.toMonoidHom.comp (orthogonalGroup (Fin N) ℂ).subtype
  have hν : ∀ g j, ν g (f j) = ∑ i, g.1 i j • f i := fun g j => Matrix.toLinAlgEquiv_self f g.1 j
  suffices h : ρ = ν by rw [h]; rfl
  refine MonoidHom.eq_of_eqOn_dense (closure_generators hpq) fun g hg => ?_
  refine f.ext fun j => ?_
  rw [hν]
  rcases hg with (⟨a, rfl⟩ | ⟨a, c, rfl⟩) | hg
  · change _ = ∑ i, signMatrix a i j • f i
    rw [(mem_weightSpace ρ).1 (hf j) a, Finset.sum_eq_single j
      (fun i _ hij => by rw [signMatrix, diagonal_apply_ne _ hij, zero_smul])
      (fun h => absurd (Finset.mem_univ j) h), signMatrix, diagonal_apply_eq]
    by_cases haj : a = j
    · rw [if_pos (Finset.mem_singleton.2 haj), if_pos haj.symm, neg_smul, one_smul]
    · rw [if_neg (fun h => haj (Finset.mem_singleton.1 h)), if_neg (Ne.symm haj), one_smul]
  · change _ = ∑ i, permMatrixElem (Equiv.swap a c) i j • f i
    simp [hswap, permMatrixElem]
  · obtain ⟨z, rfl⟩ := exists_rot_eq hpq hg
    have hfix : ∀ (z : ℂˣ) l, l ≠ p → l ≠ q → ρ (rot hpq z) (f l) = f l := fun z l hlp hlq =>
      rot_apply_of_ne hf hpq hlp hlq z
    have hsign : ∀ a, a ≠ p → ρ (signElem a) (f p) = f p := fun a hap => by
      rw [(mem_weightSpace ρ).1 (hf p) a, if_neg (fun h => hap (Finset.mem_singleton.1 h))]
    -- the plane is stable
    let A : ℂˣ → ℂ := fun z => f.repr (ρ (rot hpq z) (f p)) p
    let B : ℂˣ → ℂ := fun z => f.repr (ρ (rot hpq z) (f p)) q
    have hplane : ∀ z, ρ (rot hpq z) (f p) = A z • f p + B z • f q := by
      intro z
      have h0 : ∀ l, l ≠ p → l ≠ q → f.repr (ρ (rot hpq z) (f p)) l = 0 := by
        intro l hlp hlq
        have h' := repr_signElem hf l l (ρ (rot hpq z) (f p))
        rw [← Module.End.mul_apply, ← map_mul, signElem_mul_rot hpq hlp hlq, map_mul,
          Module.End.mul_apply, hsign l hlp, if_pos rfl] at h'
        exact CharZero.eq_neg_self_iff.1 h'
      conv_lhs => rw [← f.sum_repr (ρ (rot hpq z) (f p))]
      rw [Finset.sum_eq_add p q hpq (fun l _ hl => by rw [h0 l hl.1 hl.2, zero_smul]) (by simp)
        (by simp)]
    have hJp : ρ (rot hpq quarter) (f p) = -f q := by
      have h := hswap p q p
      rw [permElem_swap hpq, map_mul, Module.End.mul_apply, Equiv.swap_apply_left] at h
      have h' := congrArg (ρ (signElem q)) h
      rw [← Module.End.mul_apply, ← map_mul, signElem_mul_self, map_one, Module.End.one_apply,
        (mem_weightSpace ρ).1 (hf q) q, if_pos (Finset.mem_singleton_self q)] at h'
      exact h'
    have hJq : ρ (rot hpq quarter) (f q) = f p := by
      have h := hswap p q q
      rw [permElem_swap hpq, map_mul, Module.End.mul_apply, Equiv.swap_apply_right] at h
      have h' := congrArg (ρ (signElem q)) h
      rw [← Module.End.mul_apply, ← map_mul, signElem_mul_self, map_one, Module.End.one_apply,
        (mem_weightSpace ρ).1 (hf p) q,
        if_neg (fun h => hpq (Finset.mem_singleton.1 h).symm)] at h'
      exact h'
    have hplane' : ∀ z, ρ (rot hpq z) (f q) = (-B z) • f p + A z • f q := by
      intro z
      have h : ρ (rot hpq z) (ρ (rot hpq quarter) (f p)) =
          ρ (rot hpq quarter) (ρ (rot hpq z) (f p)) := by
        rw [← Module.End.mul_apply, ← map_mul, ← map_mul, mul_comm, map_mul, map_mul,
          Module.End.mul_apply]
      rw [hJp, hplane, map_neg, map_add, map_smul, map_smul, hJp, hJq] at h
      linear_combination (norm := module) -h
    have hA : ∀ z w, A (z * w) = A z * A w - B z * B w := fun z w => by
      change f.repr (ρ (rot hpq (z * w)) (f p)) p = _
      rw [map_mul, map_mul, Module.End.mul_apply, hplane w, map_add, map_smul, map_smul, hplane z,
        hplane' z]
      simp [hpq]
      ring
    have hB : ∀ z w, B (z * w) = A z * B w + B z * A w := fun z w => by
      change f.repr (ρ (rot hpq (z * w)) (f p)) q = _
      rw [map_mul, map_mul, Module.End.mul_apply, hplane w, map_add, map_smul, map_smul, hplane z,
        hplane' z]
      simp [hpq.symm]
      ring
    have h1 : A 1 = 1 ∧ B 1 = 0 := by
      simp only [A, B, map_one, Module.End.one_apply, f.repr_self, Finsupp.single_eq_same]
      exact ⟨trivial, Finsupp.single_eq_of_ne hpq.symm⟩
    have hinv : ∀ z, A z⁻¹ = A z ∧ B z⁻¹ = -B z := fun z => by
      simp only [A, B, ← signElem_mul_rot_mul_signElem_right hpq z, map_mul, Module.End.mul_apply,
        (mem_weightSpace ρ).1 (hf p) q, Finset.mem_singleton, hpq.symm, if_false]
      rw [hplane z, map_add, map_smul, map_smul, (mem_weightSpace ρ).1 (hf p) q,
        (mem_weightSpace ρ).1 (hf q) q]
      simp [hpq, hpq.symm]
    have hsq : ∀ z, A z * A z + B z * B z = 1 := fun z => by
      have h := hA z z⁻¹
      rw [mul_inv_cancel, h1.1, (hinv z).1, (hinv z).2] at h
      linear_combination -h
    -- the parameter of the image
    let u : ℂ → ℂ := fun w =>
      if hw : w = 0 then 0 else A (Units.mk0 w hw) - Complex.I * B (Units.mk0 w hw)
    have hu : ∀ z : ℂˣ, u (z : ℂ) = A z - Complex.I * B z := fun z => by
      change dite _ _ _ = _
      rw [dif_neg z.ne_zero, Units.mk0_val]
    have humul : ∀ z w, z ≠ 0 → w ≠ 0 → u (z * w) = u z * u w := fun z w hz hw => by
      have h := hu (Units.mk0 z hz * Units.mk0 w hw)
      rw [Units.val_mul, Units.val_mk0, Units.val_mk0] at h
      have hz' := hu (Units.mk0 z hz)
      have hw' := hu (Units.mk0 w hw)
      rw [Units.val_mk0] at hz' hw'
      rw [h, hz', hw', hA, hB]
      linear_combination -(B (Units.mk0 z hz) * B (Units.mk0 w hw)) * Complex.I_mul_I
    obtain ⟨K₁, Q₁, hQ₁⟩ : ∃ (K : ℕ) (Q : Polynomial ℂ),
        ∀ z : ℂˣ, (z : ℂ) ^ K * A z = Q.eval (z : ℂ) := by
      obtain ⟨P, hP⟩ := hpoly (f p) (f.coord p)
      obtain ⟨K, Q, hQ⟩ := exists_eval_rot hpq P
      exact ⟨K, Q, fun z => by rw [← hQ z, ← hP z]; rfl⟩
    obtain ⟨K₂, Q₂, hQ₂⟩ : ∃ (K : ℕ) (Q : Polynomial ℂ),
        ∀ z : ℂˣ, (z : ℂ) ^ K * B z = Q.eval (z : ℂ) := by
      obtain ⟨P, hP⟩ := hpoly (f p) (f.coord q)
      obtain ⟨K, Q, hQ⟩ := exists_eval_rot hpq P
      exact ⟨K, Q, fun z => by rw [← hQ z, ← hP z]; rfl⟩
    obtain ⟨m, hm⟩ := Polynomial.exists_zpow_of_mul u humul
      (by simpa [h1.1, h1.2] using hu 1)
      (K₁ + K₂) (Polynomial.X ^ K₂ * Q₁ - Polynomial.C Complex.I * (Polynomial.X ^ K₁ * Q₂))
      (fun w hw => by
        have h₁ := hQ₁ (Units.mk0 w hw)
        have h₂ := hQ₂ (Units.mk0 w hw)
        have h := hu (Units.mk0 w hw)
        simp only [Units.val_mk0] at h₁ h₂ h
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, ← h₁, ← h₂, h]
        ring)
    have hconj : ∀ z : ℂˣ, A z + Complex.I * B z = ((z : ℂ) ^ m)⁻¹ := fun z => by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← hm _ z.ne_zero, hu]
      linear_combination hsq z - B z * B z * Complex.I_mul_I
    have hq : u Complex.I = Complex.I := by
      have h := hu quarter
      simp only [quarter, Units.val_mk0] at h
      rw [h]
      simp only [A, B]
      rw [show Units.mk0 Complex.I Complex.I_ne_zero = quarter from rfl, hJp]
      simp [hpq]
    have hm1 : m = 1 := by
      by_contra hne
      by_cases hneg : m = -1
      · rw [hm _ Complex.I_ne_zero, hneg, zpow_neg_one, Complex.inv_I, neg_eq_self] at hq
        exact Complex.I_ne_zero hq
      obtain ⟨w, hw, hwm⟩ := Complex.exists_units_zpow_eq_one hne hneg
      have ha := hconj w
      have hb' := hm _ w.ne_zero
      rw [hu, hwm] at hb'
      rw [hwm, inv_one] at ha
      have hAw : A w = 1 := by linear_combination (ha + hb') / 2
      have hBw : B w = 0 := by
        refine (mul_eq_zero.1 (?_ : Complex.I * B w = 0)).resolve_left Complex.I_ne_zero
        linear_combination (ha - hb') / 2
      have hrot : rot hpq w = 1 := hinj w (f.ext fun l => by
        rw [Module.End.one_apply]
        by_cases hlp : l = p
        · rw [hlp, hplane, hAw, hBw, one_smul, zero_smul, add_zero]
        by_cases hlq : l = q
        · rw [hlq, hplane', hAw, hBw, neg_zero, one_smul, zero_smul, zero_add]
        · exact hfix w l hlp hlq)
      have hcos := congrArg (fun g : orthogonalGroup (Fin N) ℂ => g.1 p p) hrot
      have hsin := congrArg (fun g : orthogonalGroup (Fin N) ℂ => g.1 p q) hrot
      change rotationMatrix p q (rotCos w) (rotSin w) p p = (1 : Matrix (Fin N) (Fin N) ℂ) p p
        at hcos
      change rotationMatrix p q (rotCos w) (rotSin w) p q = (1 : Matrix (Fin N) (Fin N) ℂ) p q
        at hsin
      simp [rotationMatrix, hpq, hpq.symm, rotCos, rotSin] at hcos hsin
      exact hw (Units.ext (by
        rw [Units.val_one]
        linear_combination hcos + hsin / 2))
    have hz : A z = rotCos z ∧ B z = -rotSin z := by
      have ha := hconj z
      have hb' := hm _ z.ne_zero
      rw [hu, hm1, zpow_one] at hb'
      rw [hm1, zpow_one] at ha
      constructor
      · rw [rotCos]
        linear_combination (ha + hb') / 2
      · refine mul_left_cancel₀ Complex.I_ne_zero ?_
        rw [rotSin, ← neg_div, mul_div, mul_comm Complex.I, eq_div_iff (by simp [Complex.I_ne_zero])]
        linear_combination Complex.I * (ha - hb')
    change _ = ∑ i, rotationMatrix p q (rotCos z) (rotSin z) i j • f i
    by_cases hjp : j = p
    · rw [hjp, hplane, hz.1, hz.2, Finset.sum_eq_add p q hpq
        (fun l _ hl => by simp [rotationMatrix, hl.1, hl.2]) (by simp) (by simp)]
      simp [rotationMatrix, hpq.symm]
    by_cases hjq : j = q
    · rw [hjq, hplane', hz.1, hz.2, Finset.sum_eq_add p q hpq
        (fun l _ hl => by simp [rotationMatrix, hl.1, hl.2]) (by simp) (by simp)]
      simp [rotationMatrix, hpq.symm]
    · rw [hfix z j hjp hjq, Finset.sum_eq_single j
        (fun l _ hl => by simp [rotationMatrix, hjp, hjq, hl]) (by simp)]
      simp [rotationMatrix, hjp, hjq]

end Axes

/-- The product of a representation with the determinant. -/
noncomputable def detTwist : orthogonalGroup (Fin N) ℂ →* Module.End ℂ W where
  toFun g := g.1.det • ρ g
  map_one' := by rw [OneMemClass.coe_one, det_one, one_smul, map_one]
  map_mul' g h := by rw [Submonoid.coe_mul, det_mul, map_mul, smul_mul_smul_comm]

/-- **Faithful representations of dimension `N`.** For `3 ≤ N` a faithful polynomial
representation of `O(N, ℂ)` of dimension `N` is the vector representation or its product with the
determinant. -/
theorem exists_basis_eq_toLin [FiniteDimensional ℂ W] (hN : 3 ≤ N) (hdim : finrank ℂ W = N)
    (hinj : Function.Injective ρ)
    (hpoly : ∀ (v : W) (φ : W →ₗ[ℂ] ℂ), ∃ P : MvPolynomial (Fin N × Fin N) ℂ,
      ∀ g : orthogonalGroup (Fin N) ℂ, φ (ρ g v) = MvPolynomial.eval (Function.uncurry g.1) P) :
    ∃ f : Basis (Fin N) ℂ W, (∀ g, ρ g = Matrix.toLinAlgEquiv f g.1) ∨
      ∀ g, ρ g = g.1.det • Matrix.toLinAlgEquiv f g.1 := by
  have hne : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne Nat.zero_ne_one
  obtain ⟨A, b, hb, hA⟩ := exists_basis_weight ρ hN hdim hinj
  rcases hA with hA | hA
  · obtain ⟨f, hf⟩ := exists_basis_eq_toLin_of_axes (ρ := ρ) (fun i => hA i ▸ hb i) hne
      (fun v φ => (hpoly v φ).imp fun P hP z => hP _) fun z hz => hinj (hz.trans (map_one ρ).symm)
    exact ⟨f, Or.inl hf⟩
  · have hrot : ∀ z, detTwist ρ (rot hne z) = ρ (rot hne z) := fun z => by
      change (rot hne z).1.det • ρ (rot hne z) = _
      rw [det_rot, one_smul]
    have hb' : ∀ i, b i ∈ weightSpace (detTwist ρ) {i} := fun i => by
      refine (mem_weightSpace _).2 fun a => ?_
      change ((signElem a).1.det • ρ (signElem a)) (b i) = _
      rw [LinearMap.smul_apply, det_signElem, (mem_weightSpace ρ).1 (hA i ▸ hb i) a]
      by_cases h : a = i <;> simp [h]
    obtain ⟨f, hf⟩ := exists_basis_eq_toLin_of_axes hb' hne
      (fun v φ => (hpoly v φ).imp fun P hP z => by rw [hrot]; exact hP _)
      (fun z hz => hinj (((hrot z).symm.trans hz).trans (map_one ρ).symm))
    refine ⟨f, Or.inr fun g => ?_⟩
    rw [← hf g]
    change ρ g = g.1.det • g.1.det • ρ g
    rw [smul_smul, det_mul_det, one_smul]

end OrthogonalGroup
