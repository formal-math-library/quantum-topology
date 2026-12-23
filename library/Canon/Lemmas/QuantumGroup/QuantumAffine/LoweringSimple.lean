/-
Simple finite-dimensional type 1 modules with a given Drinfeld tuple.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.LoweringFinite
import Canon.Lemmas.QuantumGroup.QuantumAffine.LoweringTopPower
import Canon.QuantumGroup.QuantumAffineDrinfeldTuple
import Mathlib.Algebra.Module.ULift
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Simple modules with given highest ℓ-weights

The lowering words modulo the radical are a simple module over the quantum affine algebra with
highest vector the empty word.  With the highest ℓ-weight of finitely many points at each node it
is finite-dimensional and of type 1, so every Drinfeld tuple occurs.

## Main statements

* `QuantumAffine.exists_simple_typeOne_of_points`.
* `QuantumAffine.exists_simple_typeOne_of_isDrinfeldTuple`.
-/

universe u

namespace QuantumGroup

namespace QuantumAffine

namespace LoweringWord

open Module

variable {I : Type*} [DecidableEq I] {C : CartanDatum I} {q : ℂˣ} {wt : I → ℤ} {η : I → ℤ → ℂ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {e : Basis (List (I × ℤ)) ℂ V}

/-- The class of the empty word is not zero. -/
theorem vacBar_ne_zero : vacBar C q wt η e ≠ 0 := fun h => by
  have := mem_radical.1 ((Submodule.Quotient.mk_eq_zero _).1 h) []
  simp [QuantumLoop.raisingString] at this

/-- A class killed by all raising modes is a multiple of the empty word. -/
theorem exists_eq_smul_vacBar {z : V ⧸ radical C q wt η e}
    (h : ∀ p a, raiseBar C q wt η e p a z = 0) : ∃ c : ℂ, z = c • vacBar C q wt η e := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
  refine ⟨e.coord [] y, ?_⟩
  rw [Submodule.mkQ_apply, vacBar, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  refine mem_radical_of_raise ?_ fun p a => ?_
  · simp [Basis.coord_apply]
  · rw [map_sub, map_smul, raise_basis_nil, smul_zero, sub_zero]
    exact (Submodule.Quotient.mk_eq_zero _).1 (h p a)

/-- A nonzero subspace stable under the raising modes contains the class of the empty word. -/
theorem vacBar_mem_of_raise_stable [Fintype I] {N : Submodule ℂ (V ⧸ radical C q wt η e)}
    (hN : ∀ p a, ∀ z ∈ N, raiseBar C q wt η e p a z ∈ N) {z : V ⧸ radical C q wt η e}
    (hz : z ∈ N) (h0 : z ≠ 0) : vacBar C q wt η e ∈ N := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
  obtain ⟨n, hn⟩ : ∃ n, y ∈ atMost e n := by
    refine ⟨(e.repr y).support.sup List.length, ?_⟩
    refine Submodule.span_mono (Set.image_mono fun w hw => ?_) (e.mem_span_repr_support y)
    exact Finset.le_sup (f := List.length) (Finset.mem_coe.1 hw)
  induction n generalizing y with
  | zero =>
    have h : atMost e 0 ≤ Submodule.span ℂ {e []} := Submodule.span_mono (by
      rintro _ ⟨w, hw, rfl⟩
      rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hw)]
      rfl)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (h hn)
    rw [map_smul] at hz h0
    exact (Submodule.smul_mem_iff _ (left_ne_zero_of_smul h0)).1 hz
  | succ n ih =>
    by_cases h : ∀ p a, raiseBar C q wt η e p a (Submodule.mkQ _ y) = 0
    · obtain ⟨c, hc⟩ := exists_eq_smul_vacBar h
      rw [hc] at hz h0
      exact (Submodule.smul_mem_iff _ (left_ne_zero_of_smul h0)).1 hz
    · push Not at h
      obtain ⟨p, a, hpa⟩ := h
      exact ih (raise C q wt η e p a y) (hN p a _ hz) hpa (raise_mem_atMost p a hn)

/-- A subspace with the class of the empty word that is stable under the lowering modes is
everything. -/
theorem eq_top_of_lower_stable {N : Submodule ℂ (V ⧸ radical C q wt η e)}
    (hvac : vacBar C q wt η e ∈ N) (hN : ∀ j l, ∀ z ∈ N, lowerBar C q wt η e j l z ∈ N) :
    N = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
  refine (Submodule.span_le.2 ?_ : Submodule.span ℂ (Set.range e) ≤
    N.comap (Submodule.mkQ (radical C q wt η e))) (e.mem_span y)
  rintro _ ⟨w, rfl⟩
  show (Submodule.Quotient.mk (e w) : V ⧸ radical C q wt η e) ∈ N
  induction w with
  | nil => exact hvac
  | cons a w ih =>
    rw [← lower_basis, ← lowerBar_mk]
    exact hN _ _ _ ih

/-- The modes of `x^±` act by the raising and lowering modes. -/
theorem toEnd_x (s : ℤˣ) (j : I) (l : ℤ) :
    toEnd (C := C) (q := q) (wt := wt) (η := η) (e := e) (x C q s j l) =
      if s = 1 then raiseBar C q wt η e j l else lowerBar C q wt η e j l := by
  rw [toEnd, x, lift_mk, freeX, FreeAlgebra.lift_ι_apply, genBar]
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp [raiseBar, gen]
  · simp [lowerBar, gen]

/-- The generators `k` act by the zero modes. -/
theorem toEnd_k (s : ℤˣ) (i : I) :
    toEnd (C := C) (q := q) (wt := wt) (η := η) (e := e) (k C q s i) = kBar C q wt η e s i := by
  rw [toEnd, k, lift_mk, freeK, FreeAlgebra.lift_ι_apply, genBar]
  rfl

/-- `c^{1/2}` acts as the identity. -/
theorem toEnd_cHalf :
    toEnd (C := C) (q := q) (wt := wt) (η := η) (e := e) (cHalf C q 1) = 1 := by
  rw [toEnd, cHalf, lift_mk, freeC, FreeAlgebra.lift_ι_apply, genBar]
  exact map_one (onQuotient (radical C q wt η e))

/-- The `φ`'s act by the operators of the words. -/
theorem toEnd_phi_apply (s : ℤˣ) (i : I) (n : ℤ) (y : V) :
    toEnd (C := C) (q := q) (wt := wt) (η := η) (e := e) (phi C q s i n) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (cartan C q wt η e s i n y) := by
  rw [toEnd, phi, lift_mk, lift_genBar, onQuotient_mk]
  simp only [lift_gen_freePhi]

end LoweringWord

open LoweringWord Module

variable {I : Type} [Fintype I] {C : CartanDatum I} {q : ℂˣ}

/-- **Finitely many nonzero points at each node give a simple finite-dimensional type 1 module with
their highest ℓ-weight.** -/
theorem exists_simple_typeOne_of_points (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {N : I → ℕ} (x : ∀ i, Fin (N i) → ℂ) (hx : ∀ i j, x i j ≠ 0) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : Module (QuantumAffine C q) W)
      (_ : IsScalarTower ℂ (QuantumAffine C q) W),
      FiniteDimensional ℂ W ∧ IsSimpleModule (QuantumAffine C q) W ∧ IsTypeOne C q W ∧
        ∃ v : W, IsHighestLWeightVector C q W (fun i => pointPolynomial (qPow C q i) (x i)) v := by
  classical
  set wt : I → ℤ := fun i => N i with hwtdef
  set η : I → ℤ → ℂ := fun i => pointImag (qPow C q i) (x i) with hηdef
  let e : Basis (List (I × ℤ)) ℂ (ULift.{u} (List (I × ℤ) →₀ ℂ)) :=
    Finsupp.basisSingleOne.map ULift.moduleEquiv.symm
  have hη : ∀ i, η i = pointImag (qPow C q i) (x i) := fun i => rfl
  have hwt : ∀ i, wt i = Fintype.card (Fin (N i)) := fun i => by simp [wt]
  have hv : ∀ i, (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0 := fun i h => by
    have h2 : (qPow C q i : ℂ) ^ (1 : ℤ) = (qPow C q i : ℂ) ^ (-1 : ℤ) := by
      simpa [sub_eq_zero, Units.val_inv_eq_inv_val, zpow_neg] using h
    exact absurd (qPow_zpow_injective hq i h2) (by decide)
  have hnil : ∀ (i : I) (z : _ ⧸ radical C q wt η e), ∃ r,
      (lowerBar C q wt η e i 0 ^ r) z = 0 := fun i =>
    exists_pow_lowerBar_eq_zero
      (pow_lower_nil_mem_radical (hv i) (hη i) (hwt i) (hx i) (Nat.lt_succ_self _))
  have hQ : ∀ i, (∏ j, ((1 : Polynomial ℂ) - Polynomial.C (x i j) * Polynomial.X)) =
      pointPolynomial 1 (x i) := fun i => by simp [pointPolynomial]
  have hfg : ∀ ν, (gradedBar C q wt η e ν).FG := by
    refine fg_gradedBar (d := fun i => Fintype.card (Fin (N i)))
      (c := fun i a => (∏ j, ((1 : Polynomial ℂ) - Polynomial.C (x i j) * Polynomial.X)).coeff a)
      (fun i => ?_) (fun i => ?_) fun i n => sum_psi_point_nil (hη i) (hwt i) (hx i) n
    · simp [hQ, (pointPolynomial_natDegree 1 (hx i)).2]
    · obtain ⟨hd, h0⟩ := pointPolynomial_natDegree 1 (hx i)
      simp only [hQ, ← hd, Polynomial.coeff_natDegree, ne_eq, Polynomial.leadingCoeff_eq_zero]
      intro h
      rw [h, Polynomial.coeff_zero] at h0
      exact zero_ne_one h0
  have hfin := finite_quotient hC hq (fun i => Int.natCast_nonneg _) hnil hfg
  let _ : Module (QuantumAffine C q) (ULift.{u} (List (I × ℤ) →₀ ℂ) ⧸ radical C q wt η e) :=
    Module.compHom _ (toEnd (C := C) (q := q) (wt := wt) (η := η) (e := e)).toRingHom
  have hact : ∀ (a : QuantumAffine C q) (z : _ ⧸ radical C q wt η e),
      a • z = toEnd (C := C) (q := q) (wt := wt) (η := η) (e := e) a z := fun a z => rfl
  have hst : IsScalarTower ℂ (QuantumAffine C q)
      (ULift.{u} (List (I × ℤ) →₀ ℂ) ⧸ radical C q wt η e) :=
    ⟨fun c a z => by simp only [hact, map_smul, LinearMap.smul_apply]⟩
  refine ⟨ULift.{u} (List (I × ℤ) →₀ ℂ) ⧸ radical C q wt η e, inferInstance, inferInstance,
    inferInstance, hst, hfin, ?_, ⟨fun z => ?_, ?_⟩, vacBar C q wt η e, vacBar_ne_zero,
    by rw [hact, toEnd_cHalf, Module.End.one_apply], fun i r => ?_, fun i => ?_⟩
  · have : Nontrivial (ULift.{u} (List (I × ℤ) →₀ ℂ) ⧸ radical C q wt η e) :=
      ⟨⟨_, 0, vacBar_ne_zero⟩⟩
    refine isSimpleModule_iff _ _ |>.2 ⟨fun W => ?_⟩
    refine or_iff_not_imp_left.2 fun hW => ?_
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    have hstab : ∀ (a : QuantumAffine C q), ∀ z ∈ W.restrictScalars ℂ,
        toEnd (C := C) (q := q) (wt := wt) (η := η) (e := e) a z ∈ W.restrictScalars ℂ :=
      fun a z hz => hact a z ▸ W.smul_mem a hz
    have hvac := vacBar_mem_of_raise_stable (N := W.restrictScalars ℂ)
      (fun p a z hz => by simpa [toEnd_x] using hstab (QuantumAffine.x C q 1 p a) z hz) hz hz0
    have htop := eq_top_of_lower_stable hvac
      (fun j l z hz => by simpa [toEnd_x] using hstab (QuantumAffine.x C q (-1) j l) z hz)
    exact Submodule.restrictScalars_eq_top_iff _ _ _ |>.1 htop
  · rw [hact, toEnd_cHalf, Module.End.one_apply]
  · rw [eq_top_iff, ← iSup_gradedBar]
    refine iSup_le fun ν z hz => Submodule.mem_iSup_of_mem (wt - C.toWeight ν) fun i => ?_
    rw [hact, toEnd_k, kBar_apply 1 i hz]
    simp
  · rw [hact, toEnd_x, if_pos rfl, vacBar, raiseBar_mk, raise_basis_nil]
    rfl
  · obtain ⟨hdeg, h0⟩ := pointPolynomial_natDegree (qPow C q i) (hx i)
    obtain ⟨hp, hm⟩ := pointSeries_mul (qPow C q i) (hx i)
    refine ⟨h0, pointSeries (qPow C q i) (x i), fun s n => ?_, ?_, ?_⟩
    · rw [hact, vacBar, toEnd_phi_apply, cartan_point_nil (hη i) (hwt i),
        Submodule.Quotient.mk_smul]
    · rw [hdeg]; exact hp
    · rw [hdeg]; exact hm

omit [Fintype I] in
/-- The Frenkel–Reshetikhin polynomial of a product of linear factors is that of the inverse
roots. -/
theorem frPolynomial_prod_X_sub_C (i : I) {ι : Type*} [Fintype ι] {ρ : ι → ℂ}
    (hρ : ∀ j, ρ j ≠ 0) :
    frPolynomial C q i (Polynomial.C ((∏ j, (Polynomial.X - Polynomial.C (ρ j))).coeff 0)⁻¹ *
        ∏ j, (Polynomial.X - Polynomial.C (ρ j))) =
      pointPolynomial (qPow C q i) fun j => (ρ j)⁻¹ := by
  have h0 : (∏ j, (Polynomial.X - Polynomial.C (ρ j))).coeff 0 = ∏ j, -ρ j := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    simp
  rw [frPolynomial, h0, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp,
    pointPolynomial, ← Finset.prod_inv_distrib,
    map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_sub, ← mul_assoc,
    ← Polynomial.C_mul, ← Polynomial.C_mul, Units.val_inv_eq_inv_val,
    show (-ρ j)⁻¹ * ρ j = -1 by rw [inv_neg, neg_mul, inv_mul_cancel₀ (hρ j)],
    show (-ρ j)⁻¹ * (qPow C q i : ℂ)⁻¹ = -((ρ j)⁻¹ / (qPow C q i : ℂ)) by
      rw [inv_neg]; ring,
    map_neg, map_neg, map_one]
  ring

/-- **Every Drinfeld tuple occurs.** -/
theorem exists_simple_typeOne_of_isDrinfeldTuple (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {P : I → Polynomial ℂ} (hP : IsDrinfeldTuple P) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : Module (QuantumAffine C q) W)
      (_ : IsScalarTower ℂ (QuantumAffine C q) W),
      FiniteDimensional ℂ W ∧ IsSimpleModule (QuantumAffine C q) W ∧ IsTypeOne C q W ∧
        HasDrinfeldTuple C q W P := by
  have hne : ∀ i, P i ≠ 0 := fun i h => by simpa [h] using hP i
  set ρ : ∀ i, Fin (P i).roots.toList.length → ℂ := fun i j => (P i).roots.toList.get j
  have hρ : ∀ i j, ρ i j ≠ 0 := fun i j h => by
    have hmem : ρ i j ∈ (P i).roots := Multiset.mem_toList.1 (List.get_mem _ _)
    rw [h, Polynomial.mem_roots (hne i), Polynomial.IsRoot.def,
      ← Polynomial.coeff_zero_eq_eval_zero, hP i] at hmem
    exact one_ne_zero hmem
  obtain ⟨W, _, _, _, _, hfd, hs, h1, v, hv⟩ := exists_simple_typeOne_of_points.{u} hC hq
    (fun i j => (ρ i j)⁻¹) fun i j => inv_ne_zero (hρ i j)
  refine ⟨W, _, _, _, ‹_›, hfd, hs, h1, hP, h1, v, ?_,
    IsSimpleModule.span_singleton_eq_top _ hv.1⟩
  convert hv using 1
  funext i
  have hprod : P i =
      Polynomial.C (P i).leadingCoeff * ∏ j, (Polynomial.X - Polynomial.C (ρ i j)) := by
    conv_lhs => rw [(IsAlgClosed.splits (P i)).eq_prod_roots, ← Multiset.coe_toList (P i).roots,
      Multiset.map_coe, Multiset.prod_coe]
    rw [← List.prod_ofFn]
    congr 2
    exact List.ext_getElem (by simp) fun k hk _ => by simp [ρ]
  have hlead : (P i).leadingCoeff =
      ((∏ j, (Polynomial.X - Polynomial.C (ρ i j))).coeff 0)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← Polynomial.coeff_C_mul, ← hprod, hP i]
  rw [hlead] at hprod
  exact (congrArg (frPolynomial C q i) hprod).trans (frPolynomial_prod_X_sub_C i (hρ i))

end QuantumAffine

end QuantumGroup
