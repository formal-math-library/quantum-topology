import Canon.Other.Proofs.Lemmas.KnotPolynomial.CharacteristicVariety
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.Descent
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.LocalizedPairing
import Canon.Other.Proofs.Lemmas.Skein.Torus.Spanning
import Mathlib.RingTheory.Filtration

/-!
# The classical limit of a peripheral pairing

If the module of a knot exterior is finite over the polynomials in the meridian, the paired
sequence has annihilators whose top, or bottom, coefficient survives at `t = -1`. If moreover a
power of an element of the skein algebra of the torus maps the module into `(t + 1)` times it, the
Artin–Rees lemma gives an annihilator that takes at `t = -1` a power of the classical value of
the element. Over a torus the threaded curve `(p, q)` has the classical value
`(-1) ^ (p + q + p q) (l ^ p m ^ q + l ^ (-p) m ^ (-q))`.

## Main results

* `Canon.KnotPolynomial.exists_annihilator_coeff_natCast`
* `Canon.KnotPolynomial.exists_annihilator_coeff_zero`
* `Canon.KnotPolynomial.exists_annihilator_negOneValue_pow`
-/

noncomputable section

open Polynomial LaurentPolynomial Canon.Skein Canon.Skein.Torus Canon.QuantumTorus

namespace Canon.KnotPolynomial

/-- In a finite module over a Noetherian ring the pairs of one index are eventually combinations of
those of smaller index, with coefficients `a + b M`, where `M ^ 2 = -x M - 1`. -/
theorem exists_relation_top {K S : Type*} [CommRing K] [IsNoetherianRing K] [AddCommGroup S]
    [Module K S] [Module.Finite K S] (x : K) (p q : ℕ → S) :
    ∃ (n : ℕ) (a b : ℕ → K), a n = 1 ∧ b n = 0 ∧
      ∑ i ∈ Finset.range (n + 1), (a i • p i - b i • q i) = 0 ∧
      ∑ i ∈ Finset.range (n + 1), (a i • q i + b i • (p i - x • q i)) = 0 := by
  classical
  let v : ℕ ⊕ ℕ → S × S := Sum.elim (fun i => (p i, q i)) fun i => (-q i, p i - x • q i)
  let N : ℕ →o Submodule K (S × S) :=
    ⟨fun n => Submodule.span K
        (v '' ((↑(Finset.range n) : Set ℕ).image Sum.inl ∪ (↑(Finset.range n) : Set ℕ).image
            Sum.inr)),
      fun m n h => Submodule.span_mono (Set.image_mono (Set.union_subset_union
        (Set.image_mono (Finset.coe_subset.2 (Finset.range_subset_range.2 h)))
        (Set.image_mono (Finset.coe_subset.2 (Finset.range_subset_range.2 h)))))⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian K (S × S)) N
  have hmem : v (Sum.inl n) ∈ N n := by
    rw [hn (n + 1) n.le_succ]
    exact Submodule.subset_span ⟨_, .inl ⟨n, by simp, rfl⟩, rfl⟩
  have hset : v '' ((↑(Finset.range n) : Set ℕ).image Sum.inl ∪
      (↑(Finset.range n) : Set ℕ).image Sum.inr) =
      Set.range fun i : Fin n ⊕ Fin n => v (i.map Fin.val Fin.val) := by
    ext y
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩, rfl⟩
      · exact ⟨.inl ⟨i, by simpa using hi⟩, rfl⟩
      · exact ⟨.inr ⟨i, by simpa using hi⟩, rfl⟩
    · rintro ⟨i | i, rfl⟩
      · exact ⟨_, .inl ⟨i, by simp, rfl⟩, rfl⟩
      · exact ⟨_, .inr ⟨i, by simp, rfl⟩, rfl⟩
  change v (Sum.inl n) ∈ Submodule.span K (v '' _) at hmem
  rw [hset, Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  refine ⟨n, fun i => if h : i < n then -c (.inl ⟨i, h⟩) else 1,
    fun i => if h : i < n then -c (.inr ⟨i, h⟩) else 0, by simp, by simp, ?_, ?_⟩
  · have h := congrArg Prod.fst hc
    simp only [Fintype.sum_sum_type] at h
    rw [Finset.sum_range_succ, Finset.sum_range]
    simp only [Fin.is_lt, dif_pos, lt_self_iff_false, dite_false, one_smul, zero_smul, sub_zero]
    simp [v, Sum.map, Finset.sum_add_distrib] at h ⊢
    simp only [Prod.fst_sum, Finset.sum_neg_distrib] at h
    rw [← h]
    abel
  · have h := congrArg Prod.snd hc
    simp only [Fintype.sum_sum_type] at h
    rw [Finset.sum_range_succ, Finset.sum_range]
    simp only [Fin.is_lt, dif_pos, lt_self_iff_false, dite_false, one_smul, zero_smul, add_zero]
    simp [v, Sum.map, Finset.sum_add_distrib] at h ⊢
    simp only [Prod.snd_sum] at h
    rw [← h]
    abel

/-- The complex Laurent polynomials are Noetherian. -/
instance instIsNoetherianRingComplexLaurent : IsNoetherianRing ℂ[T;T⁻¹] :=
  IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : ℂ[X])) _ inferInstance

/-- The variable at `t = -1`. -/
lemma evalNegOne_tUnit_zpow (k : ℤ) :
    evalNegOne ((tUnit ^ k : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) = (-1 : ℂ) ^ k := by
  have h : Units.map evalNegOne.toMonoidHom tUnit = -1 := Units.ext (by
    simp [evalNegOne, tUnit])
  exact (congrArg Units.val ((map_zpow (Units.map evalNegOne.toMonoidHom) tUnit k).trans
    (by rw [h]))).trans (by simp [Units.val_zpow_eq_zpow_val])

/-- The parameter of the recurrence is the square of the variable. -/
lemma tUnit_sq : tUnit ^ 2 = variableSquare :=
  Units.ext (by simp [tUnit, variableSquare, T_pow])

/-- The variable is no fourth root of unity. -/
lemma tUnit_sq_sub_ne_zero :
    (tUnit : ℂ[T;T⁻¹]) ^ 2 - (↑tUnit⁻¹ : ℂ[T;T⁻¹]) ^ 2 ≠ 0 := by
  intro h
  have h' := congrArg (fun r : ℂ[T;T⁻¹] => r * (tUnit : ℂ[T;T⁻¹]) ^ 2)
    (sub_eq_zero.1 h)
  simp only [← mul_pow, Units.inv_mul, one_pow] at h'
  have := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 2 two_ne_zero)) h'
  simp [tUnit] at this
  norm_num at this

/-- The classical value at `(l, m)` of a combination of threaded curves. -/
def classicalValue (c : ℤ × ℤ →₀ ℂ[T;T⁻¹]) (l m : ℂˣ) : ℂ :=
  c.sum fun v r => evalNegOne r * (-1) ^ (v.1 + v.2 + v.1 * v.2) *
    (((l ^ v.1 : ℂˣ) : ℂ) * ((m ^ v.2 : ℂˣ) : ℂ) +
      ((l ^ (-v.1) : ℂˣ) : ℂ) * ((m ^ (-v.2) : ℂˣ) : ℂ))

/-- The element of the skein algebra of the torus with given coefficients at threaded curves. -/
def curveCombination (c : ℤ × ℤ →₀ ℂ[T;T⁻¹]) :
    SkeinAlgebra Torus.orientation ℂ[T;T⁻¹] tUnit :=
  c.sum fun v r => r • threaded tUnit v.1 v.2

/-- The Weyl element of exponents `v` in the quantum torus. -/
def weylTerm (v : ℤ × ℤ) : QuantumTorus ℂ[T;T⁻¹] variableSquare :=
  term variableSquare (LaurentPolynomial.C
    (((-1) ^ (v.1 + v.2) * tUnit ^ (-(v.1 * v.2)) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) * T (-v.1)) v.2

/-- A Weyl element acts as the operator of its exponents. -/
lemma act_weylTerm (v : ℤ × ℤ) (f : ℤ → ℂ[T;T⁻¹]) :
    act variableSquare (weylTerm v) f = Vacuum.weyl tUnit v f := by
  funext n
  rw [weylTerm, act_term, smul_eq_mul, Vacuum.weyl_apply, map_mul, LaurentPolynomial.eval₂_C,
    eval₂_T, RingHom.id_apply, ← Units.val_mul, ← tUnit_sq, Vacuum.factor]
  congr 2
  rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_assoc, ← zpow_add]
  congr 2
  push_cast
  ring

/-- The value of a Weyl element at `t = -1`. -/
lemma negOneValue_weylTerm (l m : ℂˣ) (v : ℤ × ℤ) :
    negOneValue l m (weylTerm v) =
      (-1 : ℂ) ^ (v.1 + v.2 + v.1 * v.2) * ((m ^ (-v.1) : ℂˣ) : ℂ) * ((l ^ v.2 : ℂˣ) : ℂ) := by
  rw [weylTerm, negOneValue_term, map_mul, LaurentPolynomial.eval₂_C, eval₂_T, Units.val_mul,
    map_mul, evalNegOne_tUnit_zpow]
  congr 2
  rw [zpow_add₀ (by norm_num) (v.1 + v.2), zpow_neg, inv_eq_one_div]
  have hneg : evalNegOne (((-1) ^ (v.1 + v.2) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) = (-1) ^ (v.1 + v.2) := by
    rcases Int.even_or_odd (v.1 + v.2) with h | h <;> simp [h.neg_one_zpow]
  rcases Int.even_or_odd (v.1 * v.2) with h | h <;> simp [h.neg_one_zpow, hneg]

variable {S : Type*} [AddCommGroup S] [Module ℂ[T;T⁻¹] S] [Module ℂ[T;T⁻¹][X] S]
  [IsScalarTower ℂ[T;T⁻¹] ℂ[T;T⁻¹][X] S]
  {Φ : SkeinAlgebra Torus.orientation ℂ[T;T⁻¹] tUnit →ₗ[ℂ[T;T⁻¹]] ℤ → ℂ[T;T⁻¹]}
  {θ : SkeinAlgebra Torus.orientation ℂ[T;T⁻¹] tUnit →ₗ[ℂ[T;T⁻¹]] S}
  {Ψ : S →ₗ[ℂ[T;T⁻¹]] ℤ → ℂ[T;T⁻¹]}

/-- A coefficient acts as a scalar. -/
lemma act_term_C (r : ℂ[T;T⁻¹]) (f : ℤ → ℂ[T;T⁻¹]) :
    act variableSquare (term variableSquare (LaurentPolynomial.C r) 0) f = r • f := by
  funext n
  simp [act_term]

/-- An element of the skein algebra of the torus on the left acts on the paired sequences as some
operator of the quantum torus. -/
theorem exists_act_eq_mul (hΦ : IsPeripheralPairing Φ)
    (y : SkeinAlgebra Torus.orientation ℂ[T;T⁻¹] tUnit) :
    ∃ P : QuantumTorus ℂ[T;T⁻¹] variableSquare, ∀ x, act variableSquare P (Φ x) = Φ (y * x) := by
  induction (top_le_span_threadedFamily tUnit (Submodule.mem_top : y ∈ ⊤)) using
      Submodule.span_induction with
  | mem y hy =>
    obtain ⟨_ | v, rfl⟩ := hy
    · exact ⟨1, fun x => by simp [threadedFamily]⟩
    · refine ⟨weylTerm (turned v.1) + weylTerm (-turned v.1), fun x => ?_⟩
      rw [map_add, LinearMap.add_apply, act_weylTerm, act_weylTerm]
      exact (hΦ.apply_threaded_mul (fun a b h => mul_left_cancel₀ tUnit_sq_sub_ne_zero h)
        v.1 x).symm
  | zero => exact ⟨0, fun x => by simp⟩
  | add y y' _ _ h h' =>
    obtain ⟨P, hP⟩ := h
    obtain ⟨P', hP'⟩ := h'
    exact ⟨P + P', fun x => by simp [hP, hP', add_mul]⟩
  | smul r y _ h =>
    obtain ⟨P, hP⟩ := h
    exact ⟨term variableSquare (LaurentPolynomial.C r) 0 * P, fun x => by
      rw [map_mul, Module.End.mul_apply, hP, act_term_C, smul_mul_assoc, map_smul]⟩

/-- A combination of threaded curves acts as an operator with its classical value. -/
theorem exists_act_eq_curveCombination_mul (hΦ : IsPeripheralPairing Φ)
    (c : ℤ × ℤ →₀ ℂ[T;T⁻¹]) :
    ∃ P : QuantumTorus ℂ[T;T⁻¹] variableSquare,
      (∀ x, act variableSquare P (Φ x) = Φ (curveCombination c * x)) ∧
      ∀ l m : ℂˣ, negOneValue l m P = classicalValue c l m := by
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0, fun x => by simp [curveCombination], fun l m => by simp [classicalValue]⟩
  | add c c' h h' =>
    obtain ⟨P, hP, hv⟩ := h
    obtain ⟨P', hP', hv'⟩ := h'
    refine ⟨P + P', fun x => ?_, fun l m => ?_⟩
    · rw [curveCombination, Finsupp.sum_add_index' (by simp) (by simp [add_smul]), add_mul]
      simp [hP, hP', curveCombination]
    · rw [classicalValue, Finsupp.sum_add_index' (by simp) (by intros; simp; ring)]
      simp [hv, hv', classicalValue]
  | single v r =>
    refine ⟨term variableSquare (LaurentPolynomial.C r) 0 *
      (weylTerm (turned v) + weylTerm (-turned v)), fun x => ?_, fun l m => ?_⟩
    · rw [map_mul, Module.End.mul_apply, map_add, LinearMap.add_apply, act_weylTerm, act_weylTerm,
        act_term_C, curveCombination, Finsupp.sum_single_index (by simp), smul_mul_assoc, map_smul]
      congr 1
      exact (hΦ.apply_threaded_mul (fun a b h => mul_left_cancel₀ tUnit_sq_sub_ne_zero h)
        v x).symm
    · rw [map_mul, map_add, negOneValue_term, negOneValue_weylTerm, negOneValue_weylTerm,
        classicalValue, Finsupp.sum_single_index (by simp), LaurentPolynomial.eval₂_C, zpow_zero,
        Units.val_one, mul_one]
      simp only [turned, Prod.fst_neg, Prod.snd_neg, neg_neg]
      have hsign : ∀ i j : ℤ, i = v.1 + v.2 + v.1 * v.2 - 2 * j →
          (-1 : ℂ) ^ i = (-1) ^ (v.1 + v.2 + v.1 * v.2) := fun i j h => by
        rw [h, zpow_sub₀ (by norm_num), zpow_mul]
        norm_num
      rw [hsign _ (v.1 + v.1 * v.2) (by ring), hsign (-v.2 + v.1 + _) (v.2 + v.1 * v.2) (by ring)]
      ring

omit [IsScalarTower ℂ[T;T⁻¹] ℂ[T;T⁻¹][X] S] in
/-- The isolating coefficient of the unit does not vanish at `t = -1`. -/
lemma reduced_isolatedCoeff_one_ne_zero (k : ℤ) : AddMonoidAlgebra.mapRingHom ℤ evalNegOne
    (isolatedCoeff (1 : ℂ[T;T⁻¹][X]) 0 k) ≠ 0 := by
  intro h
  have := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 2 two_ne_zero)) h
  have hC : ∀ r : ℂ[T;T⁻¹], AddMonoidAlgebra.mapRingHom ℤ evalNegOne (LaurentPolynomial.C r) =
      LaurentPolynomial.C (evalNegOne r) := fun r => AddMonoidAlgebra.mapRingHom_single _ _ _
  have hT : AddMonoidAlgebra.mapRingHom ℤ evalNegOne (T 2 : ℂ[T;T⁻¹][T;T⁻¹]) = T 2 := by
    rw [T, T, AddMonoidAlgebra.mapRingHom_single, map_one]
  have hu : evalNegOne (((-1) ^ k : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) ≠ 0 :=
    ((Units.isUnit _).map evalNegOne).ne_zero
  simp [isolatedCoeff, hC, hT, hu] at this
  norm_num at this

/-- If a finite module of an exterior carries the collar, in either direction of `L` the paired
sequence has an annihilator whose outermost coefficient survives at `t = -1`. -/
theorem exists_annihilator_coeff_mul [Module.Finite ℂ[T;T⁻¹][X] S]
    (hΦ : IsPeripheralPairing Φ) (hθΨ : ∀ y, Ψ (θ y) = Φ y)
    (hΨX : ∀ s n, Ψ ((Polynomial.X : ℂ[T;T⁻¹][X]) • s) n =
      -(((tUnit ^ (2 * n) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) +
        ((tUnit ^ (-(2 * n)) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹])) * Ψ s n)
    {ε : ℤ} (hε : ε ≠ 0) :
    ∃ (n : ℕ) (P : QuantumTorus ℂ[T;T⁻¹] variableSquare),
      P ∈ recurrenceIdeal variableSquare (Φ 1) ∧
      (∀ g, P.coeff g ≠ 0 → ∃ i ≤ n, g.exp = ε * (i : ℕ)) ∧
      AddMonoidAlgebra.mapRingHom ℤ evalNegOne
        (P.coeff (QShift.of variableSquare (ε * (n : ℤ)))) ≠ 0 := by
  classical
  obtain ⟨n, a, b, ha, hb, h₁, h₂⟩ := exists_relation_top (Polynomial.X : ℂ[T;T⁻¹][X])
    (fun i => θ (threaded tUnit (ε * (i : ℤ)) 0))
    (fun i => ((tUnit ^ (-(ε * (i : ℤ))) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) •
      θ (threaded tUnit (ε * (i : ℤ)) 1))
  have hact := act_sum_isolatedCoeff hΦ tUnit_sq_sub_ne_zero hθΨ hΨX
    (Finset.range (n + 1)) (fun i : ℕ => ε * (i : ℤ)) a b h₁ h₂
  revert hact
  rw [tUnit_sq]
  intro hact
  have hcoeff : ∀ g, (∑ i ∈ Finset.range (n + 1),
      term variableSquare (isolatedCoeff (a i) (b i) (ε * i)) (ε * i)).coeff g =
      ∑ i ∈ Finset.range (n + 1), if QShift.of variableSquare (ε * i) = g then
        isolatedCoeff (a i) (b i) (ε * i) else 0 := fun g => by
    simp only [term, ← SkewMonoidAlgebra.coeffAddEquiv_apply, map_sum, Finsupp.finsetSum_apply]
    simp [SkewMonoidAlgebra.coeffAddEquiv_apply, Finsupp.single_apply]
  refine ⟨n, _, hact, fun g hg => ?_, ?_⟩
  · rw [hcoeff] at hg
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
    rw [ite_ne_right_iff] at hne
    exact ⟨i, Finset.mem_range_succ_iff.1 hi, by rw [← hne.1, QShift.exp_of]⟩
  · rw [hcoeff, Finset.sum_eq_single n (fun i _ hin => if_neg fun e => hin ?_) (by simp),
      if_pos rfl, ha, hb]
    · exact reduced_isolatedCoeff_one_ne_zero _
    · have := congrArg QShift.exp e
      simp only [QShift.exp_of] at this
      exact Int.ofNat_inj.1 (mul_left_cancel₀ hε this)

/-- If a finite module of an exterior carries the collar, some annihilator keeps its top
coefficient at `t = -1`. -/
theorem exists_annihilator_coeff_natCast [Module.Finite ℂ[T;T⁻¹][X] S]
    (hΦ : IsPeripheralPairing Φ) (hθΨ : ∀ y, Ψ (θ y) = Φ y)
    (hΨX : ∀ s n, Ψ ((Polynomial.X : ℂ[T;T⁻¹][X]) • s) n =
      -(((tUnit ^ (2 * n) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) +
        ((tUnit ^ (-(2 * n)) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹])) * Ψ s n) :
    ∃ (n : ℕ) (P : QuantumTorus ℂ[T;T⁻¹] variableSquare),
      P ∈ recurrenceIdeal variableSquare (Φ 1) ∧ InWindow variableSquare (n + 1) P ∧
      AddMonoidAlgebra.mapRingHom ℤ evalNegOne
        (P.coeff (QShift.of variableSquare (n : ℤ))) ≠ 0 := by
  obtain ⟨n, P, hP, hsupp, htop⟩ := exists_annihilator_coeff_mul hΦ hθΨ hΨX one_ne_zero
  refine ⟨n, P, hP, fun g hg => ?_, by simpa using htop⟩
  obtain ⟨i, hi, hgi⟩ := hsupp g hg
  omega

/-- If a finite module of an exterior carries the collar, some annihilator keeps its lowest
coefficient at `t = -1`. -/
theorem exists_annihilator_coeff_zero [Module.Finite ℂ[T;T⁻¹][X] S]
    (hΦ : IsPeripheralPairing Φ) (hθΨ : ∀ y, Ψ (θ y) = Φ y)
    (hΨX : ∀ s n, Ψ ((Polynomial.X : ℂ[T;T⁻¹][X]) • s) n =
      -(((tUnit ^ (2 * n) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) +
        ((tUnit ^ (-(2 * n)) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹])) * Ψ s n) :
    ∃ (n : ℕ) (P : QuantumTorus ℂ[T;T⁻¹] variableSquare),
      P ∈ recurrenceIdeal variableSquare (Φ 1) ∧ InWindow variableSquare (n + 1) P ∧
      AddMonoidAlgebra.mapRingHom ℤ evalNegOne (P.coeff 1) ≠ 0 := by
  obtain ⟨n, P, hP, hsupp, hbot⟩ :=
    exists_annihilator_coeff_mul hΦ hθΨ hΨX (by decide : (-1 : ℤ) ≠ 0)
  have hco : ∀ g, (term variableSquare 1 (n : ℤ) * P).coeff g = laurentScale
      (variableSquare ^ (n : ℤ))
      (P.coeff ((QShift.of variableSquare (n : ℤ))⁻¹ * g)) := fun g => by
    classical
    rw [SkewMonoidAlgebra.coeff_mul_left, term, SkewMonoidAlgebra.sum_single_index (by simp),
      QShift.smul_laurent_def, QShift.exp_of, one_mul]
  refine ⟨n, term variableSquare 1 (n : ℤ) * P, Ideal.mul_mem_left _ _ hP, fun g hg => ?_, ?_⟩
  · rw [hco] at hg
    obtain ⟨i, hi, hgi⟩ := hsupp _ fun h => hg (by rw [h, map_zero])
    change -(n : ℤ) + g.exp = _ at hgi
    omega
  · rw [hco, mapRingHom_evalNegOne_laurentScale, mul_one,
      show (QShift.of variableSquare (n : ℤ))⁻¹ = QShift.of variableSquare (-1 * (n : ℤ)) by
        rw [neg_one_mul]; rfl]
    exact hbot

/-- If a finite module of an exterior carries the collar and a power of a combination of threaded
curves maps it into `t + 1` times it, some annihilator takes at `t = -1` a power of the classical
value of the combination. -/
theorem exists_annihilator_negOneValue_pow [Module.Finite ℂ[T;T⁻¹][X] S]
    (hΦ : IsPeripheralPairing Φ) (hθΨ : ∀ y, Ψ (θ y) = Φ y)
    (hθX : ∀ y, θ (threaded tUnit 0 1 * y) = (Polynomial.X : ℂ[T;T⁻¹][X]) • θ y)
    (η : SkeinAlgebra Torus.orientation ℂ[T;T⁻¹] tUnit →ₗ[ℂ[T;T⁻¹]] S →ₗ[ℂ[T;T⁻¹]] S)
    (hη : ∀ y y', θ (y * y') = η y (θ y')) {c : ℤ × ℤ →₀ ℂ[T;T⁻¹]} {e : ℕ}
    (hc : ∀ s, ∃ s', η (curveCombination c ^ e) s = (T 1 + 1 : ℂ[T;T⁻¹]) • s') :
    ∃ N : ℕ, ∃ P ∈ recurrenceIdeal variableSquare (Φ 1),
      ∀ l m : ℂˣ, negOneValue l m P = classicalValue c l m ^ N := by
  set π : ℂ[T;T⁻¹] := T 1 + 1
  have hrange : ∀ (r : ℂ[T;T⁻¹][X]) y, ∃ y', θ y' = r • θ y := fun r => by
    induction r using Polynomial.induction_on with
    | C r => exact fun y => ⟨r • y, by rw [map_smul, ← Polynomial.algebraMap_eq, algebraMap_smul]⟩
    | add p q hp hq =>
      intro y
      obtain ⟨y₁, h₁⟩ := hp y
      obtain ⟨y₂, h₂⟩ := hq y
      exact ⟨y₁ + y₂, by rw [map_add, h₁, h₂, add_smul]⟩
    | monomial m r h =>
      intro y
      obtain ⟨y₁, h₁⟩ := h y
      exact ⟨threaded tUnit 0 1 * y₁, by
        rw [hθX, h₁, smul_smul, pow_succ]; ring_nf⟩
  let N : Submodule ℂ[T;T⁻¹][X] S :=
    { carrier := Set.range θ
      zero_mem' := ⟨0, map_zero θ⟩
      add_mem' := by rintro _ _ ⟨y, rfl⟩ ⟨y', rfl⟩; exact ⟨y + y', map_add θ y y'⟩
      smul_mem' := by rintro r _ ⟨y, rfl⟩; exact hrange r y }
  obtain ⟨k, hk⟩ :=
    (Ideal.span {(Polynomial.C π : ℂ[T;T⁻¹][X])}).exists_pow_inf_eq_pow_smul N
  have hiter : ∀ j : ℕ, ∃ s, θ (curveCombination c ^ (e * j)) = π ^ j • s := fun j => by
    induction j with
    | zero => exact ⟨_, by rw [pow_zero, one_smul]⟩
    | succ j ih =>
      obtain ⟨s, hs⟩ := ih
      obtain ⟨s', hs'⟩ := hc s
      exact ⟨s', by rw [Nat.mul_succ, add_comm, pow_add, hη, hs, map_smul, hs', smul_smul,
        ← pow_succ]⟩
  obtain ⟨s, hs⟩ := hiter (k + 1)
  have hmem : θ (curveCombination c ^ (e * (k + 1))) ∈
      Ideal.span {(Polynomial.C π : ℂ[T;T⁻¹][X])} ^ (k + 1) • ⊤ ⊓ N := by
    refine ⟨?_, _, rfl⟩
    rw [hs, ← algebraMap_smul ℂ[T;T⁻¹][X] (π ^ (k + 1)), Polynomial.algebraMap_eq, map_pow]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _) trivial
  rw [hk _ k.le_succ, Nat.succ_sub le_rfl, Nat.sub_self, pow_one] at hmem
  replace hmem := Submodule.smul_mono le_rfl inf_le_right hmem
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨_, ⟨y', rfl⟩, hy'⟩ := hmem
  rw [← Polynomial.algebraMap_eq, algebraMap_smul] at hy'
  obtain ⟨P, hP, hPv⟩ := exists_act_eq_curveCombination_mul hΦ c
  obtain ⟨P', hP'⟩ := exists_act_eq_mul hΦ y'
  have hpow : ∀ (j : ℕ) x, act variableSquare (P ^ j) (Φ x) = Φ (curveCombination c ^ j * x) :=
    fun j => by
      induction j with
      | zero => simp
      | succ j ih => intro x; rw [pow_succ, map_mul, Module.End.mul_apply, hP, ih, pow_succ,
          mul_assoc]
  refine ⟨e * (k + 1), P ^ (e * (k + 1)) - term variableSquare (LaurentPolynomial.C π) 0 * P',
    ?_, fun l m => ?_⟩
  · change act variableSquare _ (Φ 1) = 0
    rw [map_sub, LinearMap.sub_apply, hpow, map_mul (act variableSquare), Module.End.mul_apply, hP',
        act_term_C,
      mul_one, mul_one, ← hθΨ, ← hθΨ, ← hy', map_smul, sub_self]
  · rw [map_sub, map_pow, hPv, map_mul, negOneValue_term]
    simp [π, evalNegOne]

end Canon.KnotPolynomial

end
