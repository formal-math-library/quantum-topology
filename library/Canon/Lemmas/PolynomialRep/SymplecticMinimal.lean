/-
Faithful representations of the symplectic group of the dimension of the vector representation.
-/
import Canon.Lemmas.PolynomialRep.OrthogonalAxes
import Canon.Lemmas.PolynomialRep.SymplecticWeights
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Representations of `Sp(2N, ℂ)` of dimension `2N`

For `2 ≤ N` a faithful polynomial representation of `Sp(2N, ℂ)` of dimension `2N` is the vector
representation (`SymplecticGroup.exists_basis_eq_toLin`): the orthogonal group on both halves of
the coordinates acts as on coordinates by `OrthogonalGroup.exists_basis_eq_toLin_of_axes`, and
each copy of `SL(2)` then acts on one plane only, necessarily in the standard way.
-/

open Matrix Module

namespace SymplecticGroup

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  (ρ : symplecticGroup (Fin N) ℂ →* Module.End ℂ W) {m : ℕ} {b : Basis (Fin N ⊕ Fin N) ℂ W}

/-- The powers of two with opposite non-zero exponents differ. -/
theorem two_zpow_ne {p q : ℤ} (h : p ≠ q) : (2 : ℂ) ^ p ≠ (2 : ℂ) ^ q := by
  intro h'
  have h2 : (((2 : ℝ) ^ p : ℝ) : ℂ) = (((2 : ℝ) ^ q : ℝ) : ℂ) := by
    push_cast
    exact h'
  exact h (zpow_right_injective₀ two_pos (by norm_num) (Complex.ofReal_inj.1 h2))

/-- An operator that commutes with an element acting diagonally keeps the coordinates with the
other eigenvalues zero. -/
theorem repr_eq_zero_of_commute {ι : Type*} (b : Basis ι ℂ W) {T : Module.End ℂ W} {χ : ι → ℂ}
    (hT : ∀ l, T (b l) = χ l • b l) {X : Module.End ℂ W} (hX : T * X = X * T) {x : W} {c : ℂ}
    (hx : T x = c • x) {l : ι} (hl : χ l ≠ c) : b.repr (X x) l = 0 := by
  have h := exteriorPower.repr_apply_of_forall_smul b T χ hT (X x) l
  rw [← Module.End.mul_apply, hX, Module.End.mul_apply, hx, map_smul, map_smul,
    Finsupp.smul_apply, smul_eq_mul] at h
  have h' : (χ l - c) * b.repr (X x) l = 0 := by linear_combination -h
  exact (mul_eq_zero.1 h').resolve_left (sub_ne_zero.2 hl)

section Basis

variable {ρ} (hm : 0 < m) (hl : ∀ k, IsWeight ρ (Pi.single k (m : ℤ)) (b (Sum.inl k)))
  (hr : ∀ k, IsWeight ρ (Pi.single k (-m : ℤ)) (b (Sum.inr k)))
include hm hl hr

omit hm in
/-- The weights of the basis vectors. -/
theorem isWeight_basis (l : Fin N ⊕ Fin N) :
    IsWeight ρ (l.elim (fun k => Pi.single k (m : ℤ)) fun k => Pi.single k (-m : ℤ)) (b l) := by
  rcases l with k | k
  exacts [hl k, hr k]

/-- The copy of `SL(2)` of one pair keeps the plane of that pair. -/
theorem repr_plane_eq_zero {k i : Fin N} (hik : i ≠ k) (M : SpecialLinearGroup (Fin 2) ℂ)
    {x : W} {μ : ℤ} (hx : IsWeight ρ (Pi.single k μ) x) :
    b.repr (ρ (pairsHom {k} M) x) (Sum.inl i) = 0 ∧
      b.repr (ρ (pairsHom {k} M) x) (Sum.inr i) = 0 := by
  let z : ℂˣ := Units.mk0 2 two_ne_zero
  have hX : ρ (torusHom i z) * ρ (pairsHom {k} M) = ρ (pairsHom {k} M) * ρ (torusHom i z) := by
    rw [← map_mul, ← map_mul]
    exact congrArg ρ (pairsHom_mul_comm (by simpa using hik) _ _)
  have hxi : ρ (torusHom i z) x = (1 : ℂ) • x := by
    rw [hx i z, Pi.single_eq_of_ne hik, zpow_zero]
  constructor <;>
    refine repr_eq_zero_of_commute b (fun l => isWeight_basis hl hr l i z) hX hxi ?_
  · simp only [Sum.elim_inl, Pi.single_eq_same, z, Units.val_mk0]
    exact fun h => two_zpow_ne (p := (m : ℤ)) (q := 0) (by omega) (h.trans (zpow_zero _).symm)
  · simp only [Sum.elim_inr, Pi.single_eq_same, z, Units.val_mk0]
    exact fun h => two_zpow_ne (p := -(m : ℤ)) (q := 0) (by omega) (h.trans (zpow_zero _).symm)

/-- The copy of `SL(2)` of one pair fixes the basis vectors of the other pairs. -/
theorem pairsHom_apply_of_ne {j : Fin N} (l : Fin N ⊕ Fin N) (hlj : l.elim id id ≠ j)
    (M : SpecialLinearGroup (Fin 2) ℂ) : ρ (pairsHom {j} M) (b l) = b l := by
  classical
  let k := l.elim id id
  let z : ℂˣ := Units.mk0 2 two_ne_zero
  have hscal : ∀ M, ∃ c : ℂ, ρ (pairsHom {j} M) (b l) = c • b l := fun M => by
    refine ⟨b.repr (ρ (pairsHom {j} M) (b l)) l, b.repr.injective (Finsupp.ext fun i => ?_)⟩
    rw [map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
    by_cases hil : i = l
    · rw [hil, Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne hil]
    have hX : ρ (torusHom k z) * ρ (pairsHom {j} M) = ρ (pairsHom {j} M) * ρ (torusHom k z) := by
      rw [← map_mul, ← map_mul]
      exact congrArg ρ (pairsHom_mul_comm (by simpa [k] using hlj) _ _)
    refine repr_eq_zero_of_commute b (fun r => isWeight_basis hl hr r k z) hX
      (isWeight_basis hl hr l k z) (two_zpow_ne ?_)
    rcases i with i | i <;> rcases l with l | l <;>
      simp only [k, Sum.elim_inl, Sum.elim_inr, id_eq, Pi.single_eq_same] <;>
      by_cases hli : i = l <;>
      simp [hli, Ne.symm, Pi.single_eq_of_ne] at hil ⊢ <;> omega
  choose χ hχ using hscal
  have hmul : ∀ M M', χ (M * M') = χ M' * χ M := fun M M' =>
    smul_left_injective ℂ (b.ne_zero l) (by
      change χ (M * M') • b l = (χ M' * χ M) • b l
      rw [← hχ, map_mul, map_mul, Module.End.mul_apply, hχ, map_smul, hχ, smul_smul])
  have hone : χ 1 = 1 := smul_left_injective ℂ (b.ne_zero l) (by
    change χ 1 • b l = (1 : ℂ) • b l
    rw [← hχ, map_one, map_one, one_smul, Module.End.one_apply])
  have hne : ∀ M, χ M ≠ 0 := fun M h => zero_ne_one (α := ℂ) (by
    rw [← hone, ← mul_inv_cancel M, hmul, h, mul_zero])
  have hu : ∀ c, χ (upper c) = 1 := by
    have hu4 : ∀ c, χ (upper c) ^ 3 = 1 := fun c => by
      have h := congrArg χ (torus_mul_upper z c)
      rw [hmul, hmul, mul_comm, mul_right_inj' (hne _)] at h
      rw [show (z : ℂ) * z * c = c + c + (c + c) by simp [z]; ring, upper_add, upper_add,
        hmul, hmul] at h
      refine mul_left_cancel₀ (hne (upper c)) ?_
      linear_combination -h
    intro c
    rw [show c = c / 3 + (c / 3 + c / 3) by ring, upper_add, upper_add, hmul, hmul]
    linear_combination hu4 (c / 3)
  have hK : ∀ M, χ M = 1 := by
    intro M
    have hw : χ weyl = 1 := by
      have hlow : χ (lower 1) = 1 := by
        rw [lower_eq, hmul, hmul, hu, one_mul, ← hmul, mul_inv_cancel, hone]
      rw [weyl_eq, hmul, hmul, hu, hlow, one_mul, one_mul]
    let K : Subgroup (SpecialLinearGroup (Fin 2) ℂ) :=
      { carrier := {M | χ M = 1}
        one_mem' := hone
        mul_mem' := fun {M M'} h h' => show χ (M * M') = 1 by
          rw [hmul, show χ M = 1 from h, show χ M' = 1 from h', one_mul]
        inv_mem' := fun {M} h => show χ M⁻¹ = 1 by
          have := hmul M M⁻¹
          rw [mul_inv_cancel, hone, show χ M = 1 from h, mul_one] at this
          exact this.symm }
    have := eq_top_of_upper_mem K hu hw
    exact (Subgroup.eq_top_iff' K).1 this M
  rw [hχ, hK, one_smul]

/-- **The plane of one pair.** On the plane of its pair a copy of `SL(2)` acts in the standard
way. -/
theorem pairsHom_apply_plane
    (hpoly : ∀ (v : W) (φ : W →ₗ[ℂ] ℂ), ∃ P : MvPolynomial ((Fin N ⊕ Fin N) × (Fin N ⊕ Fin N)) ℂ,
      ∀ g : symplecticGroup (Fin N) ℂ, φ (ρ g v) = MvPolynomial.eval (Function.uncurry g.1) P)
    (hinj : Function.Injective ρ)
    (hw : ∀ k, ρ (pairsHom Finset.univ weyl) (b (Sum.inl k)) = b (Sum.inr k)) (hodd : Odd m)
    (k : Fin N) :
    (∀ c : ℂ, ρ (pairsHom {k} (upper c)) (b (Sum.inl k)) = b (Sum.inl k) ∧
      ρ (pairsHom {k} (upper c)) (b (Sum.inr k)) = c • b (Sum.inl k) + b (Sum.inr k)) ∧
    ρ (pairsHom {k} weyl) (b (Sum.inl k)) = b (Sum.inr k) ∧
      ρ (pairsHom {k} weyl) (b (Sum.inr k)) = -b (Sum.inl k) := by
  classical
  let f := b (Sum.inl k)
  let f' := b (Sum.inr k)
  have hne : (Sum.inl k : Fin N ⊕ Fin N) ≠ Sum.inr k := Sum.inl_ne_inr
  -- the quarter turn
  have hwl : ρ (pairsHom {k} weyl) f = f' := by
    have hd : Disjoint (Finset.univ.erase k) ({k} : Finset (Fin N)) := by simp
    have hs : (Finset.univ : Finset (Fin N)) = (Finset.univ.erase k).disjUnion {k} hd := by
      ext i
      by_cases hi : i = k <;> simp [hi]
    have hfix : ∀ s : Finset (Fin N), k ∉ s → ρ (pairsHom s weyl) f = f := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        intro _
        have : pairsHom (∅ : Finset (Fin N)) weyl = 1 :=
          Subtype.ext (Matrix.ext_of_mulVec_single fun b => funext fun a => by
            rw [OneMemClass.coe_one, one_mulVec]
            rcases a with i | i
            · simp [pairsHom_mulVec_inl]
            · simp [pairsHom_mulVec_inr])
        rw [this, map_one, Module.End.one_apply]
      | cons a s ha ih =>
        intro hk
        rw [show Finset.cons a s ha = ({a} : Finset (Fin N)).disjUnion s
            (Finset.disjoint_singleton_left.2 ha) from (Finset.singleton_disjUnion _ _ _).symm,
          pairsHom_disjUnion, map_mul, Module.End.mul_apply,
          ih fun h => hk (Finset.mem_cons.2 (Or.inr h)),
          pairsHom_apply_of_ne hm hl hr (Sum.inl k)
            (fun h => hk (Finset.mem_cons.2 (Or.inl h)))]
    have h := hw k
    rw [hs, pairsHom_disjUnion, pairsHom_mul_comm hd, map_mul, Module.End.mul_apply,
      hfix _ (Finset.notMem_erase k _)] at h
    exact h
  have hwr : ρ (pairsHom {k} weyl) f' = -f := by
    rw [← hwl, ← Module.End.mul_apply, ← map_mul, ← map_mul,
      show weyl * weyl = torus (-1) from Subtype.ext (by
        rw [SpecialLinearGroup.coe_mul, torus_val]
        ext i j; fin_cases i <;> fin_cases j <;> simp [weyl, mul_apply, Fin.sum_univ_two]),
      show ρ (pairsHom {k} (torus (-1))) f = _ from hl k k (-1), Pi.single_eq_same,
      zpow_natCast, Units.val_neg, Units.val_one, hodd.neg_one_pow, neg_smul, one_smul]
  -- the plane
  let A : SpecialLinearGroup (Fin 2) ℂ → W → ℂ := fun M x =>
    b.repr (ρ (pairsHom {k} M) x) (Sum.inl k)
  let B : SpecialLinearGroup (Fin 2) ℂ → W → ℂ := fun M x =>
    b.repr (ρ (pairsHom {k} M) x) (Sum.inr k)
  have hplane : ∀ M x μ, IsWeight ρ (Pi.single k μ) x →
      ρ (pairsHom {k} M) x = A M x • f + B M x • f' := by
    intro M x μ hx
    conv_lhs => rw [← b.sum_repr (ρ (pairsHom {k} M) x)]
    rw [Finset.sum_eq_add (Sum.inl k) (Sum.inr k) hne (fun l _ hlk => ?_) (by simp) (by simp)]
    rcases l with i | i
    · rw [(repr_plane_eq_zero hm hl hr (fun h : i = k => hlk.1 (congrArg Sum.inl h)) M hx).1,
        zero_smul]
    · rw [(repr_plane_eq_zero hm hl hr (fun h : i = k => hlk.2 (congrArg Sum.inr h)) M hx).2,
        zero_smul]
  have hcoord : ∀ p q : ℂ, b.repr (p • f + q • f') (Sum.inl k) = p ∧
      b.repr (p • f + q • f') (Sum.inr k) = q := fun p q => by simp [f, f', hne, hne.symm]
  -- homogeneity under the torus
  have hscale : ∀ (x : W) (μ : ℤ), IsWeight ρ (Pi.single k μ) x → ∀ (z : ℂˣ) (c : ℂ),
      (z : ℂ) ^ μ * A (upper (z * z * c)) x = A (upper c) x * (z : ℂ) ^ (m : ℤ) ∧
      (z : ℂ) ^ μ * B (upper (z * z * c)) x = B (upper c) x * (z : ℂ) ^ (-m : ℤ) := by
    intro x μ hx z c
    have h := congrArg (fun g => ρ g x) (congrArg (pairsHom {k}) (torus_mul_upper z c))
    simp only [map_mul, Module.End.mul_apply] at h
    rw [show ρ (pairsHom {k} (torus z)) x = _ from hx k z, Pi.single_eq_same, map_smul,
      hplane _ x μ hx, hplane _ x μ hx, map_add, map_smul, map_smul,
      show ρ (pairsHom {k} (torus z)) f = _ from hl k k z,
      show ρ (pairsHom {k} (torus z)) f' = _ from hr k k z, Pi.single_eq_same,
      Pi.single_eq_same, smul_smul, smul_smul, smul_add, smul_smul, smul_smul] at h
    have h1 := congrArg (fun w => b.repr w (Sum.inl k)) h
    have h2 := congrArg (fun w => b.repr w (Sum.inr k)) h
    simp only [f, f'] at hcoord h1 h2
    simp only [hcoord] at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  have hsquare : ∀ c : ℂ, c ≠ 0 → ∃ z : ℂˣ, c = z * z * 1 := fun c hc => by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_eq_mul_self c
    exact ⟨Units.mk0 w fun h => hc (by rw [hw, h, mul_zero]), by simp [hw]⟩
  have hdouble : ∀ x, ρ (pairsHom {k} (upper 2)) x =
      ρ (pairsHom {k} (upper 1)) (ρ (pairsHom {k} (upper 1)) x) := fun x => by
    rw [← Module.End.mul_apply, ← map_mul, ← map_mul, ← upper_add, one_add_one_eq_two]
  have hupper0 : upper 0 = 1 := by
    have h := upper_add 0 0
    rw [add_zero] at h
    exact mul_eq_left.1 h.symm
  -- the first vector is fixed
  have hA : ∀ c, c ≠ 0 → A (upper c) f = A (upper 1) f := fun c hc => by
    obtain ⟨z, rfl⟩ := hsquare c hc
    have h := (hscale f m (hl k) z 1).1
    rw [mul_comm] at h
    exact mul_right_cancel₀ (zpow_ne_zero _ z.ne_zero) h
  have hBzero : ∀ c, B (upper c) f = 0 := by
    obtain ⟨P, hP⟩ := hpoly f (b.coord (Sum.inr k))
    obtain ⟨Q, hQ⟩ := MvPolynomial.exists_eval_polynomial_curve
      (fun c => Function.uncurry (pairsHom {k} (upper c)).1) (fun st => by
        obtain ⟨s, t⟩ := st
        refine ⟨if s = Sum.inl k ∧ t = Sum.inr k then Polynomial.X
          else if s = t then 1 else 0, fun c => ?_⟩
        change pairsMatrix {k} (upper c).1 s t = _
        rcases s with i | i <;> rcases t with j | j <;> by_cases hi : i = k <;>
          by_cases hij : i = j <;>
          simp [pairsMatrix, upper, hi, hij, Matrix.diagonal_apply, Matrix.one_apply] <;>
          first | done | (subst hi; simp [hij, Ne.symm hij]) | (subst hij; simp [hi]))
      P
    have hB : ∀ c, B (upper c) f = Q.eval c := fun c => by
      rw [← hQ c, ← hP]; rfl
    have hQm : Q * Polynomial.X ^ m = Polynomial.C (B (upper 1) f) := by
      refine Polynomial.eq_of_infinite_eval_eq _ _
        ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun c hc => ?_)
      change (Q * Polynomial.X ^ m).eval c = (Polynomial.C (B (upper 1) f)).eval c
      obtain ⟨z, rfl⟩ := hsquare c hc
      have h := (hscale f m (hl k) z 1).2
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, ← hB,
        mul_one]
      rw [zpow_natCast, _root_.zpow_neg, zpow_natCast, mul_one] at h
      field_simp [z.ne_zero] at h
      rw [← h]
      ring_nf
    intro c
    have h1 := congrArg (Polynomial.eval (0 : ℂ)) hQm
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zero_pow hm.ne', mul_zero,
      Polynomial.eval_C] at h1
    have hQ0 : Q = 0 := by
      rw [← h1, Polynomial.C_0] at hQm
      exact (mul_eq_zero.1 hQm).resolve_right (pow_ne_zero _ Polynomial.X_ne_zero)
    rw [hB, hQ0, Polynomial.eval_zero]
  have hA1 : A (upper 1) f = 1 := by
    have h := hdouble f
    rw [hplane _ f m (hl k), hplane _ f m (hl k), hBzero, hBzero, zero_smul, add_zero, add_zero,
      hA 2 two_ne_zero, map_smul, hplane _ f m (hl k), hBzero, zero_smul, add_zero, smul_smul] at h
    have h' := smul_left_injective ℂ (b.ne_zero (Sum.inl k)) h
    have hne0 : A (upper 1) f ≠ 0 := fun h0 => apply_ne_zero ρ (pairsHom {k} (upper 1))
      (b.ne_zero (Sum.inl k)) (by rw [hplane _ _ m (hl k), h0, hBzero]; simp)
    exact mul_left_cancel₀ hne0 (h'.symm.trans (mul_one _).symm)
  have hfix : ∀ c, ρ (pairsHom {k} (upper c)) f = f := fun c => by
    by_cases hc : c = 0
    · rw [hc, hupper0, map_one, map_one, Module.End.one_apply]
    · rw [hplane _ f m (hl k), hA c hc, hA1, hBzero, one_smul, zero_smul, add_zero]
  -- the second vector
  have hD : ∀ c, c ≠ 0 → B (upper c) f' = B (upper 1) f' := fun c hc => by
    obtain ⟨z, rfl⟩ := hsquare c hc
    have h := (hscale f' (-m) (hr k) z 1).2
    rw [mul_comm] at h
    exact mul_right_cancel₀ (zpow_ne_zero _ z.ne_zero) h
  have hG : ∀ c, c ≠ 0 → A (upper c) f' = c ^ m * A (upper 1) f' := fun c hc => by
    obtain ⟨z, rfl⟩ := hsquare c hc
    have h := (hscale f' (-m) (hr k) z 1).1
    rw [zpow_natCast, _root_.zpow_neg, zpow_natCast] at h
    field_simp [z.ne_zero] at h
    simp only [mul_one] at h ⊢
    rw [← sq, h, ← pow_mul, ← pow_mul, mul_comm m 2]
  have hu' : ∀ c, c ≠ 0 → ρ (pairsHom {k} (upper c)) f' =
      (c ^ m * A (upper 1) f') • f + B (upper 1) f' • f' := fun c hc => by
    rw [hplane _ f' (-m) (hr k), hD c hc, hG c hc]
  have h12 := hdouble f'
  rw [hu' 2 two_ne_zero, hu' 1 one_ne_zero, one_pow, one_mul, map_add, map_smul, map_smul, hfix,
    hu' 1 one_ne_zero, one_pow, one_mul, smul_add, smul_smul, smul_smul, ← add_assoc,
    ← add_smul] at h12
  have e1 := congrArg (fun w => b.repr w (Sum.inl k)) h12
  have e2 := congrArg (fun w => b.repr w (Sum.inr k)) h12
  simp only [hcoord] at e1 e2
  have hD1 : B (upper 1) f' = 1 := by
    have hne0 : B (upper 1) f' ≠ 0 := by
      intro h0
      have h : ρ (pairsHom {k} (upper 1)) (f' - A (upper 1) f' • f) = 0 := by
        rw [map_sub, map_smul, hfix, hu' 1 one_ne_zero, h0]
        simp
      have hz : f' - A (upper 1) f' • f = 0 := by
        by_contra hz
        exact apply_ne_zero ρ _ hz h
      have := congrArg (fun w => b.repr w (Sum.inr k)) hz
      simp [f, f'] at this
    exact mul_left_cancel₀ hne0 (e2.symm.trans (mul_one _).symm)
  have hG1 : A (upper 1) f' ≠ 0 := by
    intro h0
    have hu1 : ρ (pairsHom {k} (upper 1)) = 1 := b.ext fun l => by
      rw [Module.End.one_apply]
      by_cases hlk : l.elim id id = k
      · rcases l with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr, id_eq] at hlk <;> subst hlk
        · exact hfix 1
        · exact (hu' 1 one_ne_zero).trans (by rw [h0, hD1]; simp [f'])
      · exact pairsHom_apply_of_ne hm hl hr l hlk _
    have h1 : pairsHom {k} (upper 1) = 1 := hinj (hu1.trans (map_one ρ).symm)
    have h2 := congrArg (fun g : symplecticGroup (Fin N) ℂ =>
      (g.1 *ᵥ Pi.single (Sum.inr k) 1) (Sum.inl k)) h1
    simp only [pairsHom_mulVec_inl, OneMemClass.coe_one, one_mulVec] at h2
    simp [upper] at h2
  have hm1 : m = 1 := by
    rw [hD1, one_mul] at e1
    have h2 : (2 : ℂ) ^ m = (2 : ℂ) ^ 1 := mul_right_cancel₀ hG1 (e1.trans (by ring))
    exact Nat.pow_right_injective (le_refl 2) (show (2 : ℕ) ^ m = 2 ^ 1 by exact_mod_cast h2)
  have hu'' : ∀ c, ρ (pairsHom {k} (upper c)) f' = (c * A (upper 1) f') • f + f' := fun c => by
    by_cases hc : c = 0
    · rw [hc, hupper0, map_one, map_one, Module.End.one_apply, zero_mul, zero_smul, zero_add]
    · rw [hu' c hc, hm1, pow_one, hD1, one_smul]
  -- the value of the remaining scalar
  have hwinv : ρ (pairsHom {k} weyl⁻¹) f' = f ∧ ρ (pairsHom {k} weyl⁻¹) f = -f' := by
    have h : ∀ x, ρ (pairsHom {k} weyl⁻¹) (ρ (pairsHom {k} weyl) x) = x := fun x => by
      rw [← Module.End.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one,
        Module.End.one_apply]
    have h1 := h f
    have h2 := h f'
    rw [hwl] at h1
    rw [hwr, map_neg, neg_eq_iff_eq_neg] at h2
    exact ⟨h1, h2⟩
  have hlow : ρ (pairsHom {k} (lower 1)) f = f + A (upper 1) f' • f' := by
    rw [lower_eq, map_mul, map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      hwinv.2, map_neg, hu'', map_neg, map_add, map_smul, hwl, hwr]
    module
  have hlow' : ρ (pairsHom {k} (lower 1)) f' = f' := by
    rw [lower_eq, map_mul, map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      hwinv.1, hfix, hwl]
  have hκ : A (upper 1) f' = 1 := by
    have h := hwl
    rw [weyl_eq, map_mul, map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      hfix, hlow, map_add, map_smul, hfix, hu''] at h
    have h' := congrArg (fun w => b.repr w (Sum.inr k)) h
    simpa [f, f', hne] using h'
  refine ⟨fun c => ⟨hfix c, ?_⟩, hwl, hwr⟩
  rw [show ρ (pairsHom {k} (upper c)) (b (Sum.inr k)) = _ from hu'' c, hκ, mul_one]

end Basis

/-- **Faithful representations of dimension `2N`.** For `2 ≤ N` a faithful polynomial
representation of `Sp(2N, ℂ)` of dimension `2N` is the vector representation. -/
theorem exists_basis_eq_toLin [FiniteDimensional ℂ W] (hN : 2 ≤ N)
    (hdim : finrank ℂ W = 2 * N) (hinj : Function.Injective ρ)
    (hpoly : ∀ (v : W) (φ : W →ₗ[ℂ] ℂ), ∃ P : MvPolynomial ((Fin N ⊕ Fin N) × (Fin N ⊕ Fin N)) ℂ,
      ∀ g : symplecticGroup (Fin N) ℂ, φ (ρ g v) = MvPolynomial.eval (Function.uncurry g.1) P) :
    ∃ F : Basis (Fin N ⊕ Fin N) ℂ W, ∀ g, ρ g = Matrix.toLinAlgEquiv F g.1 := by
  classical
  have hne : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne Nat.zero_ne_one
  obtain ⟨m, b, hodd, hl, hr, hw⟩ := exists_basis_isWeight ρ hpoly hN hdim hinj
  have hm : 0 < m := hodd.pos
  let z₂ : ℂˣ := Units.mk0 2 two_ne_zero
  -- the orthogonal group on the first half
  let E : (Fin N → ℂ) →ₗ[ℂ] W := Fintype.linearCombination ℂ fun k => b (Sum.inl k)
  let π : W →ₗ[ℂ] (Fin N → ℂ) := LinearMap.pi fun k => b.coord (Sum.inl k)
  have hE : ∀ k, E (Pi.single k 1) = b (Sum.inl k) := fun k => by
    simp [E, Fintype.linearCombination_apply_single]
  have hπE : ∀ x, π (E x) = x := fun x => funext fun k => by
    simp [π, E, Fintype.linearCombination_apply, Finsupp.single_apply]
  have hT : ∀ l, ρ (pairsHom Finset.univ (torus z₂)) (b l) =
      (2 : ℂ) ^ (Sum.elim (fun _ => (m : ℤ)) (fun _ => (-m : ℤ)) l) • b l := by
    intro l
    rw [(isWeight_basis hl hr l).pairsHom_torus ρ Finset.univ z₂]
    rcases l with k | k <;> simp [z₂, Finset.sum_pi_single']
  have hstab : ∀ A x, E (π (ρ (diagHom A) (E x))) = ρ (diagHom A) (E x) := by
    intro A x
    refine b.repr.injective (Finsupp.ext fun l => ?_)
    rcases l with k | k
    · simp [π, E, Fintype.linearCombination_apply, Finsupp.single_apply]
    · have hx : ρ (pairsHom Finset.univ (torus z₂)) (E x) = (2 : ℂ) ^ (m : ℤ) • E x := by
        rw [Fintype.linearCombination_apply, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, hT, Sum.elim_inl, smul_comm]
      rw [repr_eq_zero_of_commute b hT (X := ρ (diagHom A))
        (by rw [← map_mul, ← map_mul, diagHom_mul_pairsHom_univ]) hx
        (by simp only [Sum.elim_inr]; exact two_zpow_ne (by omega))]
      simp [π, E, Fintype.linearCombination_apply]
  let ρY : orthogonalGroup (Fin N) ℂ →* Module.End ℂ (Fin N → ℂ) :=
    { toFun := fun A => π ∘ₗ ρ (diagHom A) ∘ₗ E
      map_one' := LinearMap.ext fun x => by
        rw [map_one, map_one]
        exact hπE x
      map_mul' := fun A A' => LinearMap.ext fun x => by
        rw [map_mul, map_mul]
        exact congrArg (fun w => π (ρ (diagHom A) w)) (hstab A' x).symm }
  have hρY : ∀ A x, E (ρY A x) = ρ (diagHom A) (E x) := hstab
  have hsign : ∀ a : Fin N,
      diagHom (OrthogonalGroup.signElem a) = torusHom a (-1 : ℂˣ) := fun a => by
    refine Subtype.ext (Matrix.ext_of_mulVec_single fun c => funext fun r => ?_)
    change _ = ((pairsHom {a} (torus (-1))).1 *ᵥ _) r
    rcases r with i | i
    · rw [diagHom_mulVec_inl, pairsHom_mulVec_inl, OrthogonalGroup.signElem_mulVec, torus_val]
      simp
    · rw [diagHom_mulVec_inr, pairsHom_mulVec_inr, OrthogonalGroup.signElem_mulVec, torus_val]
      simp [inv_neg]
  have hb₀ : ∀ i, Pi.basisFun ℂ (Fin N) i ∈ OrthogonalGroup.weightSpace ρY {i} := fun i => by
    refine (OrthogonalGroup.mem_weightSpace ρY).2 fun a => ?_
    rw [Pi.basisFun_apply]
    change π (ρ (diagHom (OrthogonalGroup.signElem a)) (E _)) = _
    rw [hsign, hE, hl i a (-1), map_smul, ← hE, hπE]
    by_cases hai : a = i
    · rw [if_pos (Finset.mem_singleton.2 hai), hai, Pi.single_eq_same, zpow_natCast,
        Units.val_neg, Units.val_one, hodd.neg_one_pow, neg_smul, one_smul]
    · rw [if_neg (mt Finset.mem_singleton.1 hai), Pi.single_eq_of_ne hai, zpow_zero, one_smul]
  obtain ⟨f, hf⟩ := OrthogonalGroup.exists_basis_eq_toLin_of_axes hb₀ hne (fun v φ => by
      obtain ⟨P, hP⟩ := hpoly (E v) (φ ∘ₗ π)
      let sub : (Fin N ⊕ Fin N) × (Fin N ⊕ Fin N) → MvPolynomial (Fin N × Fin N) ℂ := fun st =>
        fromBlocks (Matrix.of fun i j => MvPolynomial.X (i, j)) 0 0
          (Matrix.of fun i j => MvPolynomial.X (i, j)) st.1 st.2
      refine ⟨MvPolynomial.bind₁ sub P, fun z => ?_⟩
      refine (hP (diagHom (OrthogonalGroup.rot hne z))).trans ?_
      change _ = MvPolynomial.eval₂Hom (RingHom.id ℂ) _ (MvPolynomial.bind₁ sub P)
      rw [MvPolynomial.eval₂Hom_bind₁]
      refine congrArg (fun e => MvPolynomial.eval e P) (funext fun st => ?_)
      obtain ⟨s, t⟩ := st
      change fromBlocks (OrthogonalGroup.rot hne z).1 0 0 (OrthogonalGroup.rot hne z).1 s t = _
      rcases s with i | i <;> rcases t with j | j <;> simp [sub, Function.uncurry])
    (fun z hz => by
      have hfixl : ∀ k, ρ (diagHom (OrthogonalGroup.rot hne z)) (b (Sum.inl k)) = b (Sum.inl k) :=
        fun k => by rw [← hE, ← hρY, hz, Module.End.one_apply]
      have h1 : ρ (diagHom (OrthogonalGroup.rot hne z)) = 1 := b.ext fun l => by
        rcases l with k | k
        · exact hfixl k
        · rw [Module.End.one_apply, ← hw, ← Module.End.mul_apply, ← map_mul,
            diagHom_mul_pairsHom_univ, map_mul, Module.End.mul_apply, hfixl]
      have h2 := congrArg (fun g : symplecticGroup (Fin N) ℂ => g.1.toBlocks₁₁)
        (hinj (h1.trans (map_one ρ).symm))
      refine Subtype.ext ?_
      change ((fromBlocks (OrthogonalGroup.rot hne z).1 0 0 _).toBlocks₁₁) =
        (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ).toBlocks₁₁ at h2
      rw [toBlocks_fromBlocks₁₁, ← fromBlocks_one, toBlocks_fromBlocks₁₁] at h2
      exact h2)
  -- the multiples of the axes
  have hsupp : ∀ k i, i ≠ k → f k i = 0 := by
    intro k i hik
    have h := congrFun (LinearMap.congr_fun (hf (OrthogonalGroup.signElem i)) (f k)) i
    rw [Matrix.toLinAlgEquiv_self, Finset.sum_eq_single k
      (fun j _ hj => by
        change OrthogonalGroup.signMatrix i j k • _ = _
        rw [OrthogonalGroup.signMatrix, diagonal_apply_ne _ hj, zero_smul])
      (by simp)] at h
    change π (ρ (diagHom (OrthogonalGroup.signElem i)) (E (f k))) i =
      (OrthogonalGroup.signMatrix i k k • f k) i at h
    rw [OrthogonalGroup.signMatrix, diagonal_apply_eq, if_neg (Ne.symm hik), one_smul, hsign] at h
    have hc := exteriorPower.repr_apply_of_forall_smul b (ρ (torusHom i (-1 : ℂˣ))) _
      (fun l => isWeight_basis hl hr l i (-1)) (E (f k)) (Sum.inl i)
    change b.repr (ρ (torusHom i (-1)) (E (f k))) (Sum.inl i) = f k i at h
    rw [hc, Sum.elim_inl, Pi.single_eq_same, zpow_natCast, Units.val_neg, Units.val_one,
      hodd.neg_one_pow, show b.repr (E (f k)) (Sum.inl i) = f k i from congrFun (hπE (f k)) i,
      neg_one_mul] at h
    exact CharZero.neg_eq_self_iff.1 h
  have hEf : ∀ k, E (f k) = f k k • b (Sum.inl k) := fun k => by
    rw [Fintype.linearCombination_apply, Finset.sum_eq_single k
      (fun i _ hi => by rw [hsupp k i hi, zero_smul]) (by simp)]
  have hf0 : ∀ k, f k k ≠ 0 := fun k h => f.ne_zero k (funext fun i => by
    by_cases hi : i = k
    · rw [hi, h]; rfl
    · rw [hsupp k i hi]; rfl)
  let F := b.unitsSMul (Sum.elim (fun k => Units.mk0 _ (hf0 k)) fun k => Units.mk0 _ (hf0 k))
  have hFl : ∀ k, F (Sum.inl k) = E (f k) := fun k => by
    rw [hEf, Basis.unitsSMul_apply, Sum.elim_inl]
    rfl
  have hFw : ∀ k, ρ (pairsHom Finset.univ weyl) (F (Sum.inl k)) = F (Sum.inr k) := fun k => by
    rw [Basis.unitsSMul_apply, Basis.unitsSMul_apply, Sum.elim_inl, Sum.elim_inr, Units.smul_def,
      map_smul, hw]
    rfl
  have hFwl : ∀ k, IsWeight ρ (Pi.single k (m : ℤ)) (F (Sum.inl k)) := fun k j z => by
    rw [Basis.unitsSMul_apply, Units.smul_def, map_smul, hl k j z, smul_comm]
  have hFwr : ∀ k, IsWeight ρ (Pi.single k (-m : ℤ)) (F (Sum.inr k)) := fun k j z => by
    rw [Basis.unitsSMul_apply, Units.smul_def, map_smul, hr k j z, smul_comm]
  -- agreement with the vector representation
  refine ⟨F, fun g => ?_⟩
  let ν : symplecticGroup (Fin N) ℂ →* Module.End ℂ W :=
    (Matrix.toLinAlgEquiv F).toAlgHom.toMonoidHom.comp (symplecticGroup (Fin N) ℂ).subtype
  suffices h : ρ = ν by rw [h]; rfl
  refine MonoidHom.eq_of_eqOn_dense (closure_generators hne) fun g hg => ?_
  rcases hg with ⟨A, rfl⟩ | ⟨k, M, rfl⟩
  · refine F.ext fun l => ?_
    change _ = Matrix.toLinAlgEquiv F (diagHom A).1 (F l)
    rw [Matrix.toLinAlgEquiv_self, Fintype.sum_sum_type]
    change _ = ∑ i, fromBlocks A.1 0 0 A.1 (Sum.inl i) l • F (Sum.inl i) +
      ∑ i, fromBlocks A.1 0 0 A.1 (Sum.inr i) l • F (Sum.inr i)
    have hcol : ∀ j, ρ (diagHom A) (F (Sum.inl j)) = ∑ i, A.1 i j • F (Sum.inl i) := fun j => by
      rw [hFl, ← hρY, hf, Matrix.toLinAlgEquiv_self, map_sum]
      simp only [map_smul, hFl]
    rcases l with j | j
    · simp [hcol]
    · rw [← hFw, ← Module.End.mul_apply, ← map_mul, diagHom_mul_pairsHom_univ, map_mul,
        Module.End.mul_apply, hcol, map_sum]
      simp [map_smul, hFw]
  · obtain ⟨hu, hwl, hwr⟩ := pairsHom_apply_plane hm hFwl hFwr hpoly hinj hFw hodd k
    suffices h : (ρ.comp (pairsHom {k})).eqLocus (ν.comp (pairsHom {k})) = ⊤ from
      (Subgroup.eq_top_iff' _).1 h M
    have key : ∀ (L : SpecialLinearGroup (Fin 2) ℂ),
        ρ (pairsHom {k} L) (F (Sum.inl k)) = L.1 0 0 • F (Sum.inl k) + L.1 1 0 • F (Sum.inr k) →
        ρ (pairsHom {k} L) (F (Sum.inr k)) = L.1 0 1 • F (Sum.inl k) + L.1 1 1 • F (Sum.inr k) →
        ρ (pairsHom {k} L) = ν (pairsHom {k} L) := by
      intro L h1 h2
      refine F.ext fun l => ?_
      change _ = Matrix.toLinAlgEquiv F (pairsMatrix {k} L.1) (F l)
      rw [Matrix.toLinAlgEquiv_self, Fintype.sum_sum_type]
      by_cases hlk : l.elim id id = k
      · rcases l with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr, id_eq] at hlk <;> subst hlk
        · rw [h1]
          simp [pairsMatrix, Matrix.diagonal_apply]
        · rw [h2]
          simp [pairsMatrix, Matrix.diagonal_apply]
      · rw [pairsHom_apply_of_ne hm hFwl hFwr l hlk]
        rcases l with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr, id_eq] at hlk <;>
          simp [pairsMatrix, Matrix.diagonal_apply, hlk]
    refine eq_top_of_upper_mem _ (fun c => key (upper c) ?_ ?_) (key weyl ?_ ?_)
    · rw [(hu c).1]; simp [upper]
    · rw [(hu c).2]; simp [upper]
    · rw [hwl]; simp [weyl]
    · rw [hwr]; simp [weyl]

end SymplecticGroup
