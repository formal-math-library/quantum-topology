import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.EndTraces
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# The characters of a two-bridge knot group

The characters of the group of a two-bridge knot with the fraction `n / d` are the zeros of one
polynomial in the trace `x` of a meridian and the trace `y` of the product of the two generators,
of degree `|d|` in `y` with a sign as leading coefficient. At `x = 0` it has `(|d| + 1) / 2`
different zeros, the characters of the binary dihedral representations, and so no polynomial of
smaller degree in `y` vanishes on all characters.

## Main results

* `Canon.CharacterVariety.exists_traceCoordinates`
* `Canon.CharacterVariety.eq_zero_of_forall_root`
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace Canon.CharacterVariety

open UnorientedVirtualTangleDiagram

variable {R : Type*} [CommRing R]

/-- The polynomial in `y` whose roots are the characters of a two-bridge knot group with a given
trace `x` of the meridian. -/
def relationPolynomial (l : List ℤ) (x : R) : Polynomial R :=
  (endTraces (Polynomial.C (x * x)) Polynomial.X true l).1 - 2

theorem eval_relationPolynomial (l : List ℤ) (x y : R) :
    (relationPolynomial l x).eval y = (endTraces (x * x) y true l).1 - 2 := by
  have h := map_endTraces (Polynomial.evalRingHom y) (Polynomial.C (x * x)) Polynomial.X true l
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X] at h
  rw [relationPolynomial, Polynomial.eval_sub, Polynomial.eval_ofNat]
  exact congrArg (· - 2) (congrArg Prod.fst h)

theorem map_relationPolynomial {S : Type*} [CommRing S] (φ : R →+* S) (l : List ℤ) (x : R) :
    (relationPolynomial l x).map φ = relationPolynomial l (φ x) := by
  have h := map_endTraces (Polynomial.mapRingHom φ) (Polynomial.C (x * x)) Polynomial.X true l
  simp only [Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.map_X, map_mul] at h
  rw [relationPolynomial, relationPolynomial, Polynomial.map_sub, Polynomial.map_ofNat, map_mul,
    Polynomial.C_mul, ← h]
  rfl

theorem natDegree_relationPolynomial_le (l : List ℤ) (x : R) :
    (relationPolynomial l x).natDegree ≤ (continuedFractionPair l).2.natAbs := by
  obtain ⟨ε, h, -, -⟩ := exists_closurePolynomial l (x * x)
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le h ?_)
  rw [Polynomial.natDegree_ofNat]
  exact Nat.zero_le _

theorem exists_coeff_relationPolynomial {l : List ℤ}
    (hd : 0 < (continuedFractionPair l).2.natAbs) (x : R) :
    ∃ ε : ℤˣ, (relationPolynomial l x).coeff (continuedFractionPair l).2.natAbs =
        ((ε : ℤ) : R) := by
  obtain ⟨ε, -, h, -⟩ := exists_closurePolynomial l (x * x)
  refine ⟨ε, ?_⟩
  rw [relationPolynomial, Polynomial.coeff_sub, h hd,
    show (2 : Polynomial R) = Polynomial.C 2 from (map_ofNat _ 2).symm,
    Polynomial.coeff_C_of_ne_zero hd.ne', sub_zero]

/-- A pair satisfying the relation of a two-bridge knot gives a root. -/
theorem eval_relationPolynomial_eq_zero {l : List ℤ} {x : R} {u v : SL(2, R)} (hu : u.1.trace = x)
    (hv : v.1.trace = x) (h : TwoBridgeRelation l (u, v)) :
    (relationPolynomial l x).eval ((u * v).1.trace) = 0 := by
  rw [eval_relationPolynomial, ← (traces_pairEnds hu hv true l).2, endsTrace]
  rw [TwoBridgeRelation] at h
  rw [h, mul_inv_cancel]
  simp [Matrix.trace_one]

/-- The diagonal matrices of determinant one. -/
def diagonalHom : ℂˣ →* SL(2, ℂ) where
  toFun c := ⟨Matrix.diagonal ![(c : ℂ), (c⁻¹ : ℂˣ)], by simp [Matrix.det_diagonal]⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' c d := Subtype.ext <| by
    show _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i => by fin_cases i <;> simp [mul_comm])

theorem trace_diagonalHom (c : ℂˣ) : (diagonalHom c).1.trace = c + (c : ℂ)⁻¹ := by
  show Matrix.trace (Matrix.diagonal _) = _
  simp

theorem exists_unit_add_inv_eq (z : ℂ) : ∃ c : ℂˣ, (c : ℂ) + (c : ℂ)⁻¹ = z := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root
    (Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C (-z) * Polynomial.X + Polynomial.C 1)
    (by rw [Polynomial.degree_quadratic one_ne_zero]; decide)
  simp at hc
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  refine ⟨Units.mk0 c hc0, ?_⟩
  rw [Units.val_mk0]
  field_simp
  linear_combination hc

/-- A root on a line of abelian characters is the character of two units satisfying the
relation. -/
theorem exists_units_of_root {l : List ℤ} {x y : ℂ} (h : (relationPolynomial l x).IsRoot y)
    (hred : y = 2 ∨ y = x * x - 2) :
    ∃ c d : ℂˣ, TwoBridgeRelation l (c, d) ∧ (c : ℂ) + (c : ℂ)⁻¹ = x ∧
      (d : ℂ) + (d : ℂ)⁻¹ = x ∧ (↑(c * d) : ℂ) + (↑(c * d) : ℂ)⁻¹ = y := by
  rw [Polynomial.IsRoot.def, eval_relationPolynomial, sub_eq_zero] at h
  obtain ⟨c, hc⟩ := exists_unit_add_inv_eq x
  obtain ⟨d, hd, hdy⟩ : ∃ d : ℂˣ, (d : ℂ) + (d : ℂ)⁻¹ = x ∧
      (↑(c * d) : ℂ) + (↑(c * d) : ℂ)⁻¹ = y := by
    rcases hred with rfl | rfl
    · refine ⟨c⁻¹, ?_, by simp; norm_num⟩
      rw [← hc, Units.val_inv_eq_inv_val, inv_inv, add_comm]
    · refine ⟨c, hc, ?_⟩
      rw [← hc, Units.val_mul]
      field_simp
      ring
  refine ⟨c, d, ?_, hc, hd, hdy⟩
  have hu : (diagonalHom c).1.trace = x := by rw [trace_diagonalHom, hc]
  have hv : (diagonalHom d).1.trace = x := by rw [trace_diagonalHom, hd]
  have htr := (traces_pairEnds hu hv true l).2
  rw [← map_mul, trace_diagonalHom, hdy] at htr
  rw [← htr] at h
  have hmap := map_pairEnds diagonalHom true l (c, d)
  rw [← hmap] at h
  change (diagonalHom _ * diagonalHom _).1.trace = 2 at h
  rw [← map_mul, trace_diagonalHom] at h
  set e := (pairEnds true l (c, d) 0 * pairEnds true l (c, d) 3 : ℂˣ) with he
  have he1 : e = 1 := by
    refine Units.ext (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_))
    have := e.ne_zero
    field_simp at h
    rw [Units.val_one]
    linear_combination h
  exact eq_inv_of_mul_eq_one_right (he ▸ he1)

/-- Every root is the character of a pair satisfying the relation. -/
theorem exists_pair_of_root {l : List ℤ} {x y : ℂ} (h : (relationPolynomial l x).IsRoot y) :
    ∃ u v : SL(2, ℂ),
      TwoBridgeRelation l (u, v) ∧ u.1.trace = x ∧ v.1.trace = x ∧ (u * v).1.trace = y := by
  by_cases hred : y = 2 ∨ y = x * x - 2
  · obtain ⟨c, d, hrel, hc, hd, hdy⟩ := exists_units_of_root h hred
    refine ⟨diagonalHom c, diagonalHom d, ?_, by rw [trace_diagonalHom, hc],
      by rw [trace_diagonalHom, hd], by rw [← map_mul, trace_diagonalHom, hdy]⟩
    have hmap := map_pairEnds diagonalHom true l (c, d)
    show pairEnds true l (diagonalHom c, diagonalHom d) 3 = _
    rw [← hmap, Function.comp_apply, Function.comp_apply, ← map_inv]
    exact congrArg diagonalHom hrel
  · rw [Polynomial.IsRoot.def, eval_relationPolynomial, sub_eq_zero] at h
    push Not at hred
    obtain ⟨c, hc⟩ := exists_unit_add_inv_eq y
    let u : SL(2, ℂ) := ⟨!![x, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
    let v : SL(2, ℂ) := ⟨!![0, c; -(c : ℂ)⁻¹, x], by simp [Matrix.det_fin_two]⟩
    have hu : u.1.trace = x := by simp [u, Matrix.trace_fin_two]
    have hv : v.1.trace = x := by simp [v, Matrix.trace_fin_two]
    have huv : (u * v).1.trace = y := by
      rw [← hc, SpecialLinearGroup.coe_mul]
      simp [u, v, Matrix.trace_fin_two]
      ring
    refine ⟨u, v, twoBridgeRelation_of_trace_eq_two hu hv ?_ ?_ ?_, hu, hv, huv⟩ <;> rw [huv]
    exacts [h, hred.1, hred.2]

/-- At trace zero of the meridian there are `(|d| + 1) / 2` different roots. -/
theorem exists_roots_at_zero {l : List ℤ} (hd : Odd (continuedFractionPair l).2.natAbs) :
    ∃ s : Finset ℂ, s.card = ((continuedFractionPair l).2.natAbs + 1) / 2 ∧
      ∀ y ∈ s, (relationPolynomial l (0 : ℂ)).IsRoot y := by
  classical
  obtain ⟨ε, -, -, h⟩ := exists_closurePolynomial l ((0 : ℂ) * 0)
  set p := (continuedFractionPair l).2.natAbs with hp
  have hp0 : (p : ℝ) ≠ 0 := by
    obtain ⟨k, hk⟩ := hd; exact_mod_cast (by omega : p ≠ 0)
  let θ : ℕ → ℝ := fun k => 2 * Real.pi * k / p
  have hmem : ∀ k < (p + 1) / 2, θ k ∈ Set.Icc 0 Real.pi := fun k hk => by
    have h2 : (2 * k : ℝ) ≤ p := by exact_mod_cast (by omega : 2 * k ≤ p)
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    calc 2 * Real.pi * k = Real.pi * (2 * k) := by ring
      _ ≤ Real.pi * p := mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
  let sgn : ℂ := if ε = 1 then 1 else -1
  let y : ℕ → ℂ := fun k => sgn * (2 * Real.cos (θ k))
  refine ⟨(Finset.range ((p + 1) / 2)).image y, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    have hs : sgn ≠ 0 := by simp only [sgn]; split_ifs <;> simp
    have hcos : Real.cos (θ a) = Real.cos (θ b) := by
      have h1 := mul_left_cancel₀ hs hab
      exact_mod_cast mul_left_cancel₀ (two_ne_zero (α := ℂ)) h1
    have := Real.injOn_cos (hmem a (Finset.mem_range.1 ha)) (hmem b (Finset.mem_range.1 hb)) hcos
    have h1 : 2 * Real.pi * a = 2 * Real.pi * b := by
      simpa [θ, div_left_inj' hp0] using this
    exact_mod_cast mul_left_cancel₀ (by positivity) h1
  · intro z hz
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    rw [Polynomial.IsRoot.def, relationPolynomial, h (zero_mul 0), Polynomial.eval_sub,
      Polynomial.eval_ofNat, ← Polynomial.Chebyshev.C_natAbs, ← hp, Polynomial.eval_smul,
      zsmul_eq_mul, sub_eq_zero]
    have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp0
    have h1 : (Polynomial.Chebyshev.C ℂ (p : ℤ)).eval (2 * Complex.cos (θ k)) = 2 := by
      rw [Polynomial.Chebyshev.C_two_mul_complex_cos,
        show ((p : ℤ) : ℂ) * (θ k : ℂ) = (k : ℤ) * (2 * Real.pi) by
          simp only [θ]; push_cast; field_simp, Complex.cos_int_mul_two_pi, mul_one]
    have h2 : (Polynomial.Chebyshev.C ℂ (p : ℤ)).eval (2 * Complex.cos (θ k + Real.pi)) = -2 := by
      obtain ⟨j, hj⟩ := hd
      rw [Polynomial.Chebyshev.C_two_mul_complex_cos,
        show ((p : ℤ) : ℂ) * ((θ k : ℂ) + Real.pi) =
          ((k + j : ℕ) : ℤ) * (2 * Real.pi) + Real.pi by
          simp only [θ]
          have : ((p : ℕ) : ℂ) = 2 * j + 1 := by exact_mod_cast hj
          push_cast
          field_simp
          linear_combination this,
        Complex.cos_add_pi, Complex.cos_int_mul_two_pi]
      norm_num
    rw [Complex.cos_add_pi, mul_neg] at h2
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simpa [y, sgn] using h1
    · simp [y, sgn, show (-1 : ℤˣ) ≠ 1 by decide, h2]

open Polynomial in
/-- No polynomial of degree below `(|d| + 1) / 2` in `y` vanishes at all roots. -/
theorem eq_zero_of_forall_root {l : List ℤ} (hd : Odd (continuedFractionPair l).2.natAbs)
    {g : ℂ[X][X]} (hg : g.natDegree < ((continuedFractionPair l).2.natAbs + 1) / 2)
    (h : ∀ x y : ℂ, x ≠ 0 → (relationPolynomial l x).IsRoot y → g.evalEval x y = 0) : g = 0 := by
  classical
  set p := (continuedFractionPair l).2.natAbs with hp
  by_contra hg0
  have hprime : Prime (C X : ℂ[X][X]) := Polynomial.prime_C_iff.2 prime_X
  obtain ⟨g', hgg', hX⟩ := FiniteMultiplicity.exists_eq_pow_mul_and_not_dvd
    (FiniteMultiplicity.of_prime_left hprime hg0)
  have hg'0 : g' ≠ 0 := fun h => hg0 (by rw [hgg', h, mul_zero])
  have hdeg : g'.natDegree < (p + 1) / 2 := by
    rw [hgg', natDegree_mul (pow_ne_zero _ hprime.ne_zero) hg'0, natDegree_pow, natDegree_C] at hg
    omega
  have h' : ∀ x y : ℂ, x ≠ 0 → (relationPolynomial l x).IsRoot y → g'.evalEval x y = 0 := by
    intro x y hx hy
    have := h x y hx hy
    rw [hgg', evalEval_mul, evalEval_pow, evalEval_C, eval_X] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hx)
  -- the monic polynomial with the same roots
  set F : ℂ[X][X] := relationPolynomial l X
  obtain ⟨ε, hε⟩ := exists_coeff_relationPolynomial (R := ℂ[X]) (l := l) hd.pos X
  set G : ℂ[X][X] := C (((ε : ℤ) : ℂ[X])) * F with hG
  have hεε : ((ε : ℤ) : ℂ[X]) * (ε : ℤ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  have hFdeg : F.natDegree ≤ p := natDegree_relationPolynomial_le l X
  have hGc : G.coeff p = 1 := by rw [hG, coeff_C_mul, hε, hεε]
  have hGm : G.Monic :=
    monic_of_natDegree_le_of_coeff_eq_one p ((natDegree_C_mul_le _ _).trans hFdeg) hGc
  have hspec : ∀ x : ℂ, G.map (evalRingHom x) =
      C ((ε : ℤ) : ℂ) * relationPolynomial l x := fun x => by
    rw [hG, Polynomial.map_mul, map_C, map_relationPolynomial, coe_evalRingHom, eval_X,
        eval_intCast]
  have hεC : (((ε : ℤ) : ℂ)) ≠ 0 := by simp
  have hrem : g' ^ p %ₘ G = 0 := by
    by_contra hr
    obtain ⟨i, hi⟩ := Polynomial.support_nonempty.2 hr
    rw [mem_support_iff] at hi
    refine ((Set.finite_singleton (0 : ℂ)).union (finite_setOfPred_isRoot hi)).not_infinite
      (Set.infinite_univ.mono fun x _ => ?_)
    by_cases hx : x = 0
    · exact .inl hx
    refine .inr ?_
    have hdiv : G.map (evalRingHom x) ∣ (g' ^ p).map (evalRingHom x) := by
      rw [hspec, (isUnit_C.2 (Ne.isUnit hεC)).mul_left_dvd, Polynomial.map_pow]
      by_cases hz : g'.map (evalRingHom x) = 0
      · rw [hz, zero_pow hd.pos.ne']; exact dvd_zero _
      have hF0 : relationPolynomial l x ≠ 0 := fun h0 => by
        have hm := congrArg (Polynomial.coeff · p) (hspec x)
        simp [coeff_map, hGc, h0] at hm
      rw [(IsAlgClosed.splits (relationPolynomial l x)).dvd_iff_roots_le_roots hF0
        (pow_ne_zero _ hz), Multiset.le_iff_count]
      intro y
      rw [roots_pow, Multiset.count_nsmul]
      by_cases hy : y ∈ (relationPolynomial l x).roots
      · have h1 : 0 < (g'.map (evalRingHom x)).roots.count y := by
          rw [Multiset.count_pos, mem_roots hz, IsRoot.def, map_evalRingHom_eval]
          exact h' x y hx (isRoot_of_mem_roots hy)
        calc Multiset.count y (relationPolynomial l x).roots
            ≤ (relationPolynomial l x).roots.card := Multiset.count_le_card _ _
          _ ≤ p := (card_roots' _).trans (natDegree_relationPolynomial_le l x)
          _ ≤ p * (g'.map (evalRingHom x)).roots.count y := Nat.le_mul_of_pos_right _ h1
      · rw [Multiset.count_eq_zero.2 hy]; exact Nat.zero_le _
    have h0 : (g' ^ p %ₘ G).map (evalRingHom x) = 0 := by
      rw [map_modByMonic _ hGm, (modByMonic_eq_zero_iff_dvd (hGm.map _)).2 hdiv]
    have := congrArg (Polynomial.coeff · i) h0
    simpa [coeff_map] using this
  -- at `x = 0`
  have hdvd := map_dvd (evalRingHom (0 : ℂ)) ((modByMonic_eq_zero_iff_dvd hGm).1 hrem)
  rw [hspec, Polynomial.map_pow] at hdvd
  obtain ⟨s, hs, hsroot⟩ := exists_roots_at_zero hd
  have hzero : g'.map (evalRingHom 0) = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ s (fun y hy => ?_)
      (natDegree_map_le.trans_lt (hs ▸ hdeg))
    obtain ⟨q, hq⟩ := hdvd
    have := congrArg (Polynomial.eval y) hq
    rw [eval_pow, eval_mul, eval_mul, (hsroot y hy).eq_zero, mul_zero, zero_mul] at this
    exact pow_eq_zero_iff hd.pos.ne' |>.1 this
  refine hX ((C_dvd_iff_dvd_coeff _ _).2 fun i => ?_)
  have := congrArg (Polynomial.coeff · i) hzero
  rw [coeff_map, coe_evalRingHom, coeff_zero, ← coeff_zero_eq_eval_zero] at this
  exact X_dvd_iff.2 this

/-- A group with the universal property of a two-bridge knot group is generated by its pair. -/
theorem closure_pair_eq_top {G : Type} [Group G] {l : List ℤ} {a b : G}
    (hrel : TwoBridgeRelation l (a, b))
    (huniq : ∀ (H : Type) [Group H] (φ ψ : G →* H), φ a = ψ a → φ b = ψ b → φ = ψ)
    (hexists : ∀ (H : Type) [Group H] (u v : H), TwoBridgeRelation l (u, v) →
      ∃ φ : G →* H, φ a = u ∧ φ b = v) :
    Subgroup.closure ({a, b} : Set G) = ⊤ := by
  set H := Subgroup.closure ({a, b} : Set G)
  let a' : H := ⟨a, Subgroup.subset_closure (.inl rfl)⟩
  let b' : H := ⟨b, Subgroup.subset_closure (.inr rfl)⟩
  have hrel' : TwoBridgeRelation l (a', b') := Subtype.ext <| by
    have h := map_pairEnds H.subtype true l (a', b')
    exact (congrFun h 3).trans (hrel.trans (congrArg (·⁻¹) (congrFun h 0).symm))
  obtain ⟨φ, hφa, hφb⟩ := hexists H a' b' hrel'
  have hid : H.subtype.comp φ = MonoidHom.id _ :=
    huniq _ _ _ (congrArg Subtype.val hφa) (congrArg Subtype.val hφb)
  refine (Subgroup.eq_top_iff' H).2 fun z => ?_
  have hz : (φ z : G) = z := DFunLike.congr_fun hid z
  exact hz ▸ (φ z).2

/-- The characters of a two-bridge knot group in the traces of a meridian and of the product of
two generators. -/
theorem exists_traceCoordinates {D : LinkDiagram} {l : List ℤ} (hD : D.IsKnotDiagram)
    (x₀ : Fin D.numCrossings × Fin 4)
    (hiso : D.toUnorientedDiagram.IsIso (denominatorClosure (rationalTangle l))) :
    ∃ a b : D.WirtingerGroup, Subgroup.closure ({a, b} : Set D.WirtingerGroup) = ⊤ ∧
      (∀ ρ : D.WirtingerGroup →* SL(2, ℂ),
        (ρ a).1.trace = (ρ (D.arcGen x₀)).1.trace ∧ (ρ b).1.trace = (ρ (D.arcGen x₀)).1.trace ∧
          (relationPolynomial l ((ρ (D.arcGen x₀)).1.trace)).IsRoot ((ρ (a * b)).1.trace)) ∧
      ∀ x y : ℂ, (relationPolynomial l x).IsRoot y →
        ∃ ρ : D.WirtingerGroup →* SL(2, ℂ), (ρ (D.arcGen x₀)).1.trace = x ∧ (ρ (a * b)).1.trace
            = y := by
  obtain ⟨a, b, hrel, hconj, huniq, hexists⟩ :=
    LinkDiagram.exists_pair_of_denominatorClosure hD x₀ hiso
  have htr : ∀ (ρ : D.WirtingerGroup →* SL(2, ℂ)) (z : D.WirtingerGroup),
      IsConj z (D.arcGen x₀) ∨ IsConj z (D.arcGen x₀)⁻¹ → (ρ z).1.trace = (ρ
          (D.arcGen x₀)).1.trace := by
    rintro ρ z (h | h) <;> obtain ⟨c, hc⟩ := isConj_iff.1 h
    · rw [← hc, map_mul, map_mul, map_inv, trace_conj_sl]
    · have := congrArg (fun g => (ρ g).1.trace) hc
      simp only [map_mul, map_inv, trace_conj_sl, trace_inv_sl] at this
      exact this
  refine ⟨a, b, closure_pair_eq_top hrel huniq hexists,
    fun ρ => ⟨htr ρ a (hconj a (.inl rfl)), htr ρ b (hconj b (.inr rfl)), ?_⟩, fun x y h => ?_⟩
  · rw [Polynomial.IsRoot.def, map_mul]
    refine eval_relationPolynomial_eq_zero (htr ρ a (hconj a (.inl rfl)))
      (htr ρ b (hconj b (.inr rfl))) ?_
    have h := map_pairEnds ρ true l (a, b)
    show pairEnds true l (ρ a, ρ b) 3 = (pairEnds true l (ρ a, ρ b) 0)⁻¹
    rw [← h, Function.comp_apply, Function.comp_apply, ← map_inv]
    exact congrArg ρ hrel
  · obtain ⟨u, v, huv, hu, hv, hy⟩ := exists_pair_of_root h
    obtain ⟨ρ, rfl, rfl⟩ := hexists _ u v huv
    exact ⟨ρ, (htr ρ a (hconj a (.inl rfl))).symm.trans hu, by rw [map_mul]; exact hy⟩

end Canon.CharacterVariety

end
