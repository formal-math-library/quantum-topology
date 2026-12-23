import Canon.NumberTheory.PAdicHodge.TateSen.SenSituation
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.AddChar
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Perfect

open Filter Topology Polynomial IntermediateField
open scoped NNReal

noncomputable section

attribute [local instance] krullTopology_t2

namespace NT.Witnesses.NumberTheory.PAdicHodge.TateSen.SenSituation

variable (p : ℕ) [hp : Fact p.Prime]

/-- Galois automorphisms of `K̄/ℚ_p` preserve the spectral norm. -/
theorem norm_gal (g : Gal(PadicAlgCl p/ℚ_[p])) (x : PadicAlgCl p) : ‖g x‖ = ‖x‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  simp only [spectralNorm, minpoly.algEquiv_eq]

/-- Galois automorphisms of `K̄` are uniformly continuous. -/
theorem uniformContinuous_gal (g : Gal(PadicAlgCl p/ℚ_[p])) :
    UniformContinuous (g : PadicAlgCl p → PadicAlgCl p) :=
  (AddMonoidHomClass.isometry_of_norm g (norm_gal p g)).uniformContinuous

/-- `G_{ℚ_p}` acts uniformly continuously on `K̄`. -/
instance : UniformContinuousConstSMul Gal(PadicAlgCl p/ℚ_[p]) (PadicAlgCl p) :=
  ⟨uniformContinuous_gal p⟩

theorem coe_gal_smul (g : Gal(PadicAlgCl p/ℚ_[p])) (x : PadicAlgCl p) :
    g • (x : ℂ_[p]) = ((g x : PadicAlgCl p) : ℂ_[p]) :=
  (UniformSpace.Completion.coe_smul g x).symm

theorem continuous_gal_smul (g : Gal(PadicAlgCl p/ℚ_[p])) :
    Continuous fun x : ℂ_[p] => g • x :=
  continuous_const_smul g

/-- The action of `G_{ℚ_p}` on `ℂ_p`, by continuity from `K̄`. -/
instance galAction : MulSemiringAction Gal(PadicAlgCl p/ℚ_[p]) ℂ_[p] :=
  { (inferInstance : DistribMulAction Gal(PadicAlgCl p/ℚ_[p]) ℂ_[p]) with
    smul_one := fun g => by
      rw [← UniformSpace.Completion.coe_one, coe_gal_smul, map_one]
    smul_mul := fun g x y => by
      refine UniformSpace.Completion.induction_on₂ x y
        (isClosed_eq ((continuous_gal_smul p g).comp continuous_mul)
          (((continuous_gal_smul p g).comp continuous_fst).mul
            ((continuous_gal_smul p g).comp continuous_snd))) fun a b => ?_
      rw [← UniformSpace.Completion.coe_mul, coe_gal_smul, coe_gal_smul, coe_gal_smul, map_mul,
        UniformSpace.Completion.coe_mul] }

theorem norm_smul_eq (g : Gal(PadicAlgCl p/ℚ_[p])) (x : ℂ_[p]) : ‖g • x‖ = ‖x‖ := by
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq (continuous_norm.comp (continuous_gal_smul p g)) continuous_norm) fun a => ?_
  rw [coe_gal_smul, PadicComplex.norm_extends, PadicComplex.norm_extends, norm_gal]

theorem smul_algebraMap_padic (g : Gal(PadicAlgCl p/ℚ_[p])) (c : ℚ_[p]) :
    g • algebraMap ℚ_[p] ℂ_[p] c = algebraMap ℚ_[p] ℂ_[p] c := by
  rw [IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p], ← PadicComplex.coe_eq,
    coe_gal_smul, AlgEquiv.commutes]

/-- `ℤ_p` acts on `K̄` through `ℚ_p`, uniformly continuously. -/
instance : UniformContinuousConstSMul ℤ_[p] (PadicAlgCl p) :=
  ⟨fun a => uniformContinuous_const_smul (a : ℚ_[p])⟩

/-- `ℤ_p ⊆ ℚ_p ⊆ ℂ_p`, the completion of the algebra `ℤ_p → K̄`. -/
instance padicIntAlgebra : Algebra ℤ_[p] ℂ_[p] := UniformSpace.Completion.algebra _ _

theorem algebraMap_padicInt (a : ℤ_[p]) :
    algebraMap ℤ_[p] ℂ_[p] a = algebraMap ℚ_[p] ℂ_[p] (a : ℚ_[p]) := by
  rw [IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p]]
  rfl

instance smulCommClass : SMulCommClass Gal(PadicAlgCl p/ℚ_[p]) ℤ_[p] ℂ_[p] where
  smul_comm g a x := by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', algebraMap_padicInt,
      smul_algebraMap_padic]

open Classical in
/-- `v = -log_p ‖·‖` on `ℂ_p`, `v(0) = ∞`. -/
def vC (x : ℂ_[p]) : WithTop ℝ := if x = 0 then ⊤ else ((-Real.logb p ‖x‖ : ℝ) : WithTop ℝ)

theorem vC_of_ne {x : ℂ_[p]} (hx : x ≠ 0) : vC p x = ((-Real.logb p ‖x‖ : ℝ) : WithTop ℝ) := by
  simp [vC, hx]

theorem one_lt_p : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt

/-- `C ≤ v(x)` iff `‖x‖ ≤ p^{-C}`. -/
theorem le_vC_iff (x : ℂ_[p]) (C : ℝ) : (C : WithTop ℝ) ≤ vC p x ↔ ‖x‖ ≤ (p : ℝ) ^ (-C) := by
  by_cases hx : x = 0
  · simp [vC, hx, Real.rpow_nonneg (by linarith [one_lt_p p] : (0 : ℝ) ≤ p)]
  rw [vC_of_ne p hx, WithTop.coe_le_coe, le_neg, Real.logb_le_iff_le_rpow (one_lt_p p)
    (norm_pos_iff.2 hx)]

theorem vC_le_vC_iff {x y : ℂ_[p]} (hy : y ≠ 0) : vC p x ≤ vC p y ↔ ‖y‖ ≤ ‖x‖ := by
  by_cases hx : x = 0
  · simp [vC, hx, hy]
  rw [vC_of_ne p hx, vC_of_ne p hy, WithTop.coe_le_coe, neg_le_neg_iff,
    Real.logb_le_logb (one_lt_p p) (norm_pos_iff.2 hy) (norm_pos_iff.2 hx)]

theorem vC_mul (x y : ℂ_[p]) : vC p (x * y) = vC p x + vC p y := by
  by_cases hx : x = 0
  · simp [vC, hx]
  by_cases hy : y = 0
  · simp [vC, hy]
  rw [vC_of_ne p hx, vC_of_ne p hy, vC_of_ne p (mul_ne_zero hx hy), norm_mul,
    Real.logb_mul (norm_ne_zero_iff.2 hx) (norm_ne_zero_iff.2 hy), ← WithTop.coe_add, neg_add]

theorem norm_p_C : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have := PadicComplex.norm_extends' p (p : ℚ_[p])
  rw [Padic.norm_p] at this
  rw [← this]
  simp

theorem vC_p : vC p (p : ℂ_[p]) = 1 := by
  have hp0 : (p : ℂ_[p]) ≠ 0 := fun h => by
    have := norm_p_C p
    rw [h, norm_zero] at this
    exact (inv_pos.2 (by linarith [one_lt_p p])).ne this
  rw [vC_of_ne p hp0, norm_p_C, Real.logb_inv, Real.logb_self_eq_one (one_lt_p p), neg_neg,
    WithTop.coe_one]

/-- Input 2 for Sen's situation: `ℂ_p`, `v = -log_p ‖·‖`, the Galois action. -/
def valuedAlgebraC : _root_.TateSen.ValuedAlgebra p Gal(PadicAlgCl p/ℚ_[p]) ℤ_[p] ℂ_[p] where
  v := vC p
  v_eq_top_iff x := by by_cases hx : x = 0 <;> simp [vC, hx]
  v_one := by
    rw [vC_of_ne p one_ne_zero, vC_of_ne p (neg_ne_zero.2 one_ne_zero)]
    simp
  v_add x y := by
    by_cases hxy : x + y = 0
    · simp [vC, hxy]
    rcases le_total ‖x‖ ‖y‖ with h | h
    · refine min_le_of_right_le ((vC_le_vC_iff p hxy).2 ?_)
      exact (PadicComplex.isNonarchimedean p x y).trans (max_le h le_rfl)
    · refine min_le_of_left_le ((vC_le_vC_iff p hxy).2 ?_)
      exact (PadicComplex.isNonarchimedean p x y).trans (max_le le_rfl h)
  v_mul x y := (vC_mul p x y).ge
  v_p := ⟨by rw [vC_p]; exact_mod_cast zero_lt_one, fun x => vC_mul p _ x⟩
  complete s hs := by
    have hc : CauchySeq s := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (one_lt_p p))
      obtain ⟨N, hN⟩ := hs n
      refine ⟨N, fun m hm k hk => ?_⟩
      rw [dist_eq_norm]
      have h := (le_vC_iff p (s m - s k) n).1 (hN m hm k hk)
      refine lt_of_le_of_lt h ?_
      rwa [Real.rpow_neg (by linarith [one_lt_p p]), Real.rpow_natCast, ← inv_pow]
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨x, fun C => ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hx ((p : ℝ) ^ (-C))
      (Real.rpow_pos_of_pos (by linarith [one_lt_p p]) _)
    refine ⟨N, fun n hn => (le_vC_iff p _ C).2 ?_⟩
    rw [← dist_eq_norm]
    exact (hN n hn).le
  v_smul g x := by
    by_cases hx : x = 0
    · simp [hx]
    have hgx : g • x ≠ 0 := fun h => hx (by
      rw [← norm_eq_zero, ← norm_smul_eq p g, h, norm_zero])
    rw [vC_of_ne p hx, vC_of_ne p hgx, norm_smul_eq]
  continuous_orbit x C := by
    have hpos : 0 < (p : ℝ) ^ (-C) := Real.rpow_pos_of_pos (by linarith [one_lt_p p]) _
    obtain ⟨y, hy⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt x hpos
    have hy' : ‖x - (y : ℂ_[p])‖ ≤ (p : ℝ) ^ (-C) := by rw [← dist_eq_norm]; exact hy.le
    have hfin : FiniteDimensional ℚ_[p] ℚ_[p]⟮y⟯ :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
    refine Filter.mem_of_superset ((IntermediateField.fixingSubgroup_isOpen
      ℚ_[p]⟮y⟯).mem_nhds (Subgroup.one_mem _)) fun g hg => ?_
    have hgy : g y = y := hg ⟨y, IntermediateField.mem_adjoin_simple_self ℚ_[p] y⟩
    refine (le_vC_iff p _ C).2 ?_
    have e : g • x - x = g • (x - (y : ℂ_[p])) - (x - (y : ℂ_[p])) := by
      rw [smul_sub, coe_gal_smul, hgy]
      ring
    rw [e, sub_eq_add_neg]
    refine (PadicComplex.isNonarchimedean p _ _).trans ?_
    rw [norm_neg, norm_smul_eq]
    exact max_le hy' hy'

/-- `v(x) = log p · v_p(x)` on `ℚ_[p]`, the valuation with `e^{-v} = ‖·‖`. -/
noncomputable def vp : AddValuation ℚ_[p] (WithTop ℝ) :=
  AddValuation.map ((AddMonoidHom.mulLeft (Real.log p)).comp (Int.castAddHom ℝ)).withTopMap rfl
    (fun s t hst => by
      induction t using WithTop.recTopCoe with
      | top => exact le_top
      | coe t =>
        induction s using WithTop.recTopCoe with
        | top => exact absurd hst (by simp)
        | coe s =>
          exact WithTop.coe_le_coe.2 (mul_le_mul_of_nonneg_left
            (Int.cast_le.2 (WithTop.coe_le_coe.1 hst))
            (Real.log_nonneg (by exact_mod_cast hp.out.one_lt.le))))
    (Padic.addValuation (p := p))

/-- `log p > 0`. -/
theorem log_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.out.one_lt)

/-- `v(x) = log p · v_p(x)` for `x ≠ 0`. -/
theorem vp_apply {x : ℚ_[p]} (hx : x ≠ 0) :
    vp p x = ((Real.log p * x.valuation : ℝ) : WithTop ℝ) := by
  show WithTop.map ((AddMonoidHom.mulLeft (Real.log p)).comp (Int.castAddHom ℝ))
    (Padic.addValuation x) = _
  rw [Padic.addValuation.apply hx]
  rfl

/-- `v(p) = log p`. -/
theorem vp_p : vp p p = ((Real.log p : ℝ) : WithTop ℝ) := by
  rw [vp_apply p (by exact_mod_cast hp.out.ne_zero), Padic.valuation_p]
  simp

/-- `log p · v_p` is a valuation of height one. -/
theorem vp_isHeightOne : (vp p).IsHeightOne where
  top_iff a := by
    refine ⟨fun h => ?_, fun h => by subst h; exact AddValuation.map_zero _⟩
    by_contra ha
    rw [vp_apply p ha] at h
    exact WithTop.coe_ne_top h
  exists_ne_zero_ne_top := ⟨p, by rw [vp_p]; simp [(log_pos p).ne']⟩

/-- `log p · v_p` is discrete. -/
theorem vp_isDiscrete : (vp p).IsDiscrete where
  toIsHeightOne := vp_isHeightOne p
  discreteTopology := by
    refine DiscreteTopology.of_subset
      (inferInstance : DiscreteTopology (AddSubgroup.zmultiples (Real.log p))) ?_
    rintro r ⟨x, hx⟩
    by_cases h0 : x = 0
    · rw [h0, AddValuation.map_zero] at hx
      exact absurd hx.symm WithTop.coe_ne_top
    · rw [vp_apply p h0, WithTop.coe_inj] at hx
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨x.valuation, by rw [zsmul_eq_mul, ← hx, mul_comm]⟩

/-- `e^{-v}` is the `p`-adic norm. -/
theorem vp_expNeg : (vp p).expNeg = NormedField.valuation := by
  ext x
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [AddValuation.expNeg_apply, NormedField.valuation_apply]
    simp only [vp_apply p hx, WithTop.coe_ne_top, ↓reduceDIte, WithTop.untop_coe]
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, coe_nnnorm, Padic.norm_eq_zpow_neg_valuation hx,
      ← Real.rpow_intCast, Real.rpow_def_of_pos (by exact_mod_cast hp.out.pos)]
    congr 1
    push_cast
    ring

/-- The valuation uniformity of `log p · v_p` is the metric one. -/
theorem uniformSpace_vp : (vp p).valued.toUniformSpace = (inferInstance : UniformSpace ℚ_[p]) := by
  rw [AddValuation.valued, vp_expNeg]
  exact (let _ : Valued ℚ_[p] ℝ≥0 := NormedField.toValued; Valued.toUniformSpace_eq ℚ_[p] ℝ≥0).symm

/-- `ℚ_[p]` valued by `log p · v_p`. -/
noncomputable def padicField : ValuationField ℚ_[p] := ⟨vp p, vp_isHeightOne p⟩

/-- The residue field of `ℚ_[p]` is finite. -/
theorem residueField_finite :
    Finite (IsLocalRing.ResidueField (NormedField.valuation (K := ℚ_[p])).valuationSubring) := by
  set R := (NormedField.valuation (K := ℚ_[p])).valuationSubring
  refine Finite.of_surjective (fun i : Fin p => ((i : ℕ) : IsLocalRing.ResidueField R)) fun y => ?_
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := IsLocalRing.maximalIdeal R) y
  have hr : ‖(r : ℚ_[p])‖ ≤ 1 := by
    have h := (Valuation.mem_valuationSubring_iff _ _).1 r.2
    rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one] at h
    exact h
  obtain ⟨n, hn, hmem⟩ := PadicInt.exists_mem_range (⟨r, hr⟩ : ℤ_[p])
  have h2 : ‖(r : ℚ_[p]) - n‖ < 1 := by
    have := PadicInt.mem_nonunits.1 ((IsLocalRing.mem_maximalIdeal _).1 hmem)
    exact this
  have h : (n : R) - r ∈ IsLocalRing.maximalIdeal R := by
    rw [Valuation.mem_maximalIdeal_iff, NormedField.valuation_apply, ← NNReal.coe_lt_coe,
      coe_nnnorm, NNReal.coe_one]
    have h3 : (((n : R) - r : R) : ℚ_[p]) = (n : ℚ_[p]) - r := by simp
    rw [h3, norm_sub_rev]
    exact h2
  exact ⟨⟨n, hn⟩, (map_natCast (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)) n).symm.trans
    (Ideal.Quotient.eq.2 h)⟩

/-- The residue field of `ℚ_[p]` has characteristic `p`. -/
theorem residueField_charP :
    CharP (IsLocalRing.ResidueField (NormedField.valuation (K := ℚ_[p])).valuationSubring) p := by
  set R := (NormedField.valuation (K := ℚ_[p])).valuationSubring
  have hmem : (p : R) ∈ IsLocalRing.maximalIdeal R := by
    rw [Valuation.mem_maximalIdeal_iff, NormedField.valuation_apply, ← NNReal.coe_lt_coe,
      coe_nnnorm, NNReal.coe_one]
    simpa using Padic.norm_p_lt_one (p := p)
  have h0 : IsLocalRing.residue R (p : R) = 0 := (IsLocalRing.residue_eq_zero_iff _).2 hmem
  exact (CharP.charP_iff_prime_eq_zero hp.out).2 (by simpa using h0)

/-- `ℚ_[p]` with `log p · v_p` is a local field (Fontaine–Ouyang, Example A.17). -/
theorem padic_isLocalField : (padicField p).IsLocalField where
  completeSpace := by
    show @CompleteSpace ℚ_[p] (vp p).valued.toUniformSpace
    rw [uniformSpace_vp]
    exact (inferInstance : CompleteSpace ℚ_[p])
  isDiscrete := vp_isDiscrete p
  perfectField := by
    show PerfectField (IsLocalRing.ResidueField (vp p).expNeg.valuationSubring)
    rw [vp_expNeg]
    have := residueField_finite p
    infer_instance
  exists_charP := ⟨p, hp.out, by
    show CharP (IsLocalRing.ResidueField (vp p).expNeg.valuationSubring) p
    rw [vp_expNeg]
    exact residueField_charP p⟩

/-- `ℚ_p` with its `p`-adic valuation is a `p`-adic field. -/
theorem padicField_isPAdicField : (padicField p).IsPAdicField p where
  toIsLocalField := padic_isLocalField p
  charZero := inferInstance
  charP_residueField := by
    show CharP (IsLocalRing.ResidueField (vp p).expNeg.valuationSubring) p
    rw [vp_expNeg]
    exact residueField_charP p

/-- `v(x) = v_p(x)` for `x ∈ ℚ_p^×` inside `ℂ_p`. -/
theorem vC_algebraMap {x : ℚ_[p]} (hx : x ≠ 0) :
    vC p (algebraMap ℚ_[p] ℂ_[p] x) = ((x.valuation : ℝ) : WithTop ℝ) := by
  have hx' : algebraMap ℚ_[p] ℂ_[p] x ≠ 0 := (_root_.map_ne_zero _).2 hx
  have hn : ‖algebraMap ℚ_[p] ℂ_[p] x‖ = ‖x‖ := PadicComplex.norm_extends' p x
  rw [vC_of_ne p hx', hn, Padic.norm_eq_zpow_neg_valuation hx, ← Real.rpow_intCast,
    Real.logb_rpow (by linarith [one_lt_p p]) (one_lt_p p).ne']
  push_cast
  rw [neg_neg]

/-- `v` restricts on `ℚ_p` to a valuation equivalent to `log p · v_p`. -/
theorem vp_le_iff (x y : ℚ_[p]) : vp p x ≤ vp p y ↔
    vC p (algebraMap ℚ_[p] ℂ_[p] x) ≤ vC p (algebraMap ℚ_[p] ℂ_[p] y) := by
  by_cases hy : y = 0
  · subst hy; simp [vC]
  by_cases hx : x = 0
  · subst hx
    simp only [AddValuation.map_zero, map_zero, vC, if_true, top_le_iff, vp_apply p hy,
      WithTop.coe_ne_top]
    simp [hy]
  rw [vp_apply p hx, vp_apply p hy, vC_algebraMap p hx, vC_algebraMap p hy, WithTop.coe_le_coe,
    WithTop.coe_le_coe, mul_le_mul_iff_right₀ (log_pos p), Int.cast_le]

/-- The `p`-adic cyclotomic character of `ℚ_p`, continuous for the Krull topology. -/
def psi : Gal(PadicAlgCl p/ℚ_[p]) →ₜ* ℤ_[p]ˣ where
  toMonoidHom := (cyclotomicCharacter (PadicAlgCl p) p).comp
    (MulSemiringAction.toRingAut Gal(PadicAlgCl p/ℚ_[p]) (PadicAlgCl p))
  continuous_toFun := cyclotomicCharacter.continuous p ℚ_[p] (PadicAlgCl p)

theorem psi_spec (g : Gal(PadicAlgCl p/ℚ_[p])) {n : ℕ} (t : PadicAlgCl p) (ht : t ^ p ^ n = 1) :
    g t = t ^ (((psi p g : ℤ_[p]ˣ) : ℤ_[p]).toZModPow n).val :=
  cyclotomicCharacter.spec p
    (MulSemiringAction.toRingAut Gal(PadicAlgCl p/ℚ_[p]) (PadicAlgCl p) g) t ht

/-- `(X + 1)`-shifted `p^{n+1}`-th cyclotomic polynomial over `ℤ`. -/
abbrev shiftedCyclotomic (n : ℕ) : ℤ[X] := (cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)

omit hp in
theorem shiftedCyclotomic_monic (n : ℕ) : (shiftedCyclotomic p n).Monic :=
  (cyclotomic.monic _ ℤ).comp_X_add_C 1

theorem shiftedCyclotomic_coeff_zero (n : ℕ) : (shiftedCyclotomic p n).coeff 0 = p := by
  rw [coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_one, zero_add,
    eval_one_cyclotomic_prime_pow]

/-- The shifted cyclotomic polynomial is irreducible over `ℤ_p` (Eisenstein). -/
theorem shiftedCyclotomic_irreducible_padicInt (n : ℕ) :
    Irreducible ((shiftedCyclotomic p n).map (Int.castRingHom ℤ_[p])) := by
  have hE := cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt p n
  have hm := (shiftedCyclotomic_monic p n).map (Int.castRingHom ℤ_[p])
  have hdeg : ((shiftedCyclotomic p n).map (Int.castRingHom ℤ_[p])).natDegree =
      (shiftedCyclotomic p n).natDegree :=
    (shiftedCyclotomic_monic p n).natDegree_map _
  have hpos : 0 < (shiftedCyclotomic p n).natDegree := by
    rw [natDegree_comp, natDegree_cyclotomic, show (X + 1 : ℤ[X]) = X + C 1 by simp,
      natDegree_X_add_C, mul_one]
    exact Nat.totient_pos.2 (pow_pos hp.out.pos _)
  refine irreducible_of_eisenstein_criterion (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).isPrime
    ?_ (fun k hk => ?_) ?_ ?_ hm.isPrimitive
  · rw [hm.leadingCoeff]
    exact fun h => (IsLocalRing.mem_maximalIdeal _).1 h isUnit_one
  · rw [coeff_map, PadicInt.maximalIdeal_eq_span_p]
    have hk' : k < (shiftedCyclotomic p n).natDegree := by
      rw [← hdeg]; exact (coe_lt_degree).1 hk
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hE.mem hk')
    rw [Ideal.mem_span_singleton']
    exact ⟨c, by rw [← hc]; simp⟩
  · rw [degree_eq_natDegree hm.ne_zero, hdeg]
    exact_mod_cast hpos
  · rw [coeff_map, shiftedCyclotomic_coeff_zero, PadicInt.maximalIdeal_eq_span_p,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨c, hc⟩
    have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have h1 : (p : ℤ_[p]) * (p * c) = p * 1 := by
      rw [mul_one]; simpa [pow_two, mul_assoc] using hc.symm
    exact PadicInt.p_nonunit (IsUnit.of_mul_eq_one _ (mul_left_cancel₀ hp0 h1))

/-- The shifted cyclotomic polynomial over `ℚ_p`. -/
abbrev shiftedCyclotomicQ (n : ℕ) : ℚ_[p][X] := (shiftedCyclotomic p n).map (Int.castRingHom ℚ_[p])

theorem shiftedCyclotomicQ_irreducible (n : ℕ) : Irreducible (shiftedCyclotomicQ p n) := by
  have h := ((shiftedCyclotomic_monic p n).map (Int.castRingHom ℤ_[p])
    ).irreducible_iff_irreducible_map_fraction_map (K := ℚ_[p]) |>.1
    (shiftedCyclotomic_irreducible_padicInt p n)
  rwa [Polynomial.map_map, RingHom.ext_int ((algebraMap ℤ_[p] ℚ_[p]).comp
    (Int.castRingHom ℤ_[p])) (Int.castRingHom ℚ_[p])] at h

theorem minpoly_sub_one {n : ℕ} {η : PadicAlgCl p} (hη : IsPrimitiveRoot η (p ^ (n + 1))) :
    minpoly ℚ_[p] (η - 1) = shiftedCyclotomicQ p n := by
  refine (minpoly.eq_of_irreducible_of_monic (shiftedCyclotomicQ_irreducible p n) ?_
    ((shiftedCyclotomic_monic p n).map _)).symm
  show aeval (η - 1) ((shiftedCyclotomic p n).map (algebraMap ℤ ℚ_[p])) = 0
  rw [aeval_map_algebraMap, aeval_comp]
  simp only [map_add, aeval_X, map_one, sub_add_cancel]
  rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
  exact (hη.isRoot_cyclotomic (pow_pos hp.out.pos _))

/-- Two primitive `p^{n+1}`-th roots of unity in `K̄` are Galois conjugate over `ℚ_p`. -/
theorem exists_gal_eq {n : ℕ} {ζ η : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ (p ^ (n + 1)))
    (hη : IsPrimitiveRoot η (p ^ (n + 1))) : ∃ g : Gal(PadicAlgCl p/ℚ_[p]), g ζ = η := by
  obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit (PadicAlgCl p)).1
    ((minpoly_sub_one p hη).trans (minpoly_sub_one p hζ).symm)
  refine ⟨g, ?_⟩
  have : g (ζ - 1) = η - 1 := hg
  rwa [map_sub, map_one, sub_left_inj] at this

/-- `‖ζ - 1‖^{φ(p^{n+1})} = p⁻¹` for `ζ` a primitive `p^{n+1}`-th root of unity. -/
theorem norm_sub_one_pow {n : ℕ} {ζ : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    ‖ζ - 1‖ ^ (p ^ (n + 1)).totient = (p : ℝ)⁻¹ := by
  have hprod := congrArg (eval 1) (cyclotomic_eq_prod_X_sub_primitiveRoots hζ)
  rw [eval_one_cyclotomic_prime_pow, eval_prod] at hprod
  have hn := congrArg norm hprod
  rw [norm_prod] at hn
  have hall : ∀ μ ∈ primitiveRoots (p ^ (n + 1)) (PadicAlgCl p),
      ‖eval 1 (X - C μ)‖ = ‖ζ - 1‖ := by
    intro μ hμ
    obtain ⟨g, hg⟩ := exists_gal_eq p hζ ((mem_primitiveRoots (pow_pos hp.out.pos _)).1 hμ)
    rw [eval_sub, eval_X, eval_C, norm_sub_rev, ← hg, ← norm_gal p g (ζ - 1), map_sub, map_one]
  rw [Finset.prod_congr rfl hall, Finset.prod_const, hζ.card_primitiveRoots] at hn
  rw [← hn]
  have h := PadicAlgCl.norm_extends p (p : ℚ_[p])
  rw [Padic.norm_p] at h
  simpa [PadicAlgCl.coe_eq] using h

/-- The continuous character `a ↦ (1 + p²)^a` of `ℤ_p`. -/
def uChar : AddChar ℤ_[p] ℤ_[p] :=
  PadicInt.addChar_of_value_at_one ((p : ℤ_[p]) ^ 2)
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
      rw [norm_pow, PadicInt.norm_p]
      exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (one_lt_p p)) two_ne_zero))

theorem continuous_uChar : Continuous (uChar p) :=
  PadicInt.continuous_addChar_of_value_at_one _

theorem uChar_natCast (n : ℕ) : uChar p n = ((((1 + p ^ 2) ^ n : ℕ)) : ℤ_[p]) := by
  rw [← nsmul_one, AddChar.map_nsmul_eq_pow, uChar, PadicInt.addChar_of_value_at_one_def,
    add_comm]
  push_cast
  ring

theorem uChar_mul_eq_one {b : ℤ_[p]} (hb : uChar p b = 1) (c : ℤ_[p]) : uChar p (b * c) = 1 := by
  have h := PadicInt.denseRange_natCast.equalizer
    ((continuous_uChar p).comp (continuous_const_mul b))
    (continuous_const : Continuous fun _ : ℤ_[p] => (1 : ℤ_[p]))
    (funext fun n : ℕ => by
      simp only [Function.comp_apply]
      rw [mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, hb, one_pow])
  exact congr_fun h c

theorem uChar_eq_one {a : ℤ_[p]} (ha : uChar p a = 1) : a = 0 := by
  by_contra h0
  have h := uChar_mul_eq_one p ha ↑(PadicInt.unitCoeff h0)⁻¹
  have e : a * ↑(PadicInt.unitCoeff h0)⁻¹ = ((p ^ a.valuation : ℕ) : ℤ_[p]) := by
    have hs := PadicInt.unitCoeff_spec h0
    generalize PadicInt.unitCoeff h0 = u at hs ⊢
    generalize a.valuation = k at hs ⊢
    rw [hs, mul_comm, ← mul_assoc, Units.inv_mul, one_mul, Nat.cast_pow]
  rw [e, uChar_natCast] at h
  have h := Nat.cast_eq_one.1 h
  have : 1 < (1 + p ^ 2) ^ p ^ (a.valuation) :=
    Nat.one_lt_pow (pow_ne_zero _ hp.out.ne_zero)
      (Nat.lt_add_of_pos_right (pow_pos hp.out.pos 2))
  omega

/-- `a ↦ (1 + p²)^a` into `ℤ_p^×`. -/
def uUnits : Multiplicative ℤ_[p] →* ℤ_[p]ˣ := (uChar p).toMonoidHom.toHomUnits

theorem continuous_uUnits : Continuous (uUnits p) := by
  rw [Units.continuous_iff]
  refine ⟨(continuous_uChar p).comp continuous_toAdd, ?_⟩
  have : (fun x => (((uUnits p x)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) =
      fun x => uChar p (-Multiplicative.toAdd x) := by
    funext x
    rw [← map_inv]
    rfl
  rw [this]
  exact (continuous_uChar p).comp (continuous_toAdd.neg)

theorem injective_uUnits : Function.Injective (uUnits p) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have : uChar p (Multiplicative.toAdd x) = 1 := congrArg Units.val hx
  exact Multiplicative.toAdd.injective (uChar_eq_one p this)

/-- `a ↦ (1 + p²)^a` as a continuous homomorphism. -/
def uHom : Multiplicative ℤ_[p] →ₜ* ℤ_[p]ˣ :=
  { uUnits p with continuous_toFun := continuous_uUnits p }

instance : CompactSpace (Multiplicative ℤ_[p]) := inferInstanceAs (CompactSpace ℤ_[p])

theorem coprime_one_add_sq (k : ℕ) : Nat.Coprime (1 + p ^ 2) (p ^ k) := by
  refine Nat.Coprime.pow_right _ ?_
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp.out]
  intro h
  have : p ∣ 1 := (Nat.dvd_add_right (dvd_pow_self p two_ne_zero)).1 (by rwa [add_comm] at h)
  exact hp.out.one_lt.ne' (Nat.dvd_one.1 this)

/-- `χ(g) ≡ 1 + p² (mod p^n)` for some `g` (conjugacy of primitive roots of unity). -/
theorem exists_psi_toZModPow (n : ℕ) : ∃ g : Gal(PadicAlgCl p/ℚ_[p]),
    ((psi p g : ℤ_[p]ˣ) : ℤ_[p]).toZModPow n = ((1 + p ^ 2 : ℕ) : ZMod (p ^ n)) := by
  rcases n with _ | n
  · have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact ⟨1, Subsingleton.elim _ _⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ (n + 1))
  obtain ⟨g, hg⟩ := exists_gal_eq p hζ (hζ.pow_of_coprime _ (coprime_one_add_sq p _))
  refine ⟨g, ?_⟩
  refine (cyclotomicCharacter.toZModPow (L := PadicAlgCl p) p
    (MulSemiringAction.toRingAut Gal(PadicAlgCl p/ℚ_[p]) (PadicAlgCl p) g)).trans
    (modularCyclotomicCharacter.unique _ _ _ fun t ht => ?_).symm
  obtain ⟨i, -, rfl⟩ := (hζ.isUnit_unit (NeZero.ne _)).eq_pow_of_mem_rootsOfUnity ht
  simp only [Units.val_pow_eq_pow_val, IsUnit.unit_spec, map_pow]
  change (g ζ) ^ i = _
  rw [hg, ← pow_mul, ← pow_mul, ← pow_mod_orderOf ζ ((1 + p ^ 2) * i),
    ← pow_mod_orderOf ζ (i * _), ← hζ.eq_orderOf, ZMod.val_natCast, mul_comm i]
  rw [Nat.mod_mul_mod]

/-- `χ(g) = 1 + p²` for some `g` (the range of `χ` is compact). -/
theorem exists_psi_eq : ∃ g, psi p g = uUnits p (Multiplicative.ofAdd 1) := by
  have hcl : IsClosed (Set.range fun g : Gal(PadicAlgCl p/ℚ_[p]) =>
      ((psi p g : ℤ_[p]ˣ) : ℤ_[p])) :=
    (isCompact_range (Units.continuous_val.comp (map_continuous (psi p)))).isClosed
  have hmem : ((1 + p ^ 2 : ℕ) : ℤ_[p]) ∈ closure (Set.range fun g : Gal(PadicAlgCl p/ℚ_[p]) =>
      ((psi p g : ℤ_[p]ˣ) : ℤ_[p])) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
    obtain ⟨g, hg⟩ := exists_psi_toZModPow p k
    refine ⟨_, ⟨g, rfl⟩, lt_of_le_of_lt ?_ hk⟩
    rw [dist_comm, dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker, map_sub, hg, map_natCast, sub_self]
  obtain ⟨g, hg⟩ := hcl.closure_eq ▸ hmem
  have hg : ((psi p g : ℤ_[p]ˣ) : ℤ_[p]) = ((1 + p ^ 2 : ℕ) : ℤ_[p]) := hg
  refine ⟨g, Units.ext ?_⟩
  change _ = uChar p (1 : ℤ_[p])
  rw [hg, show (1 : ℤ_[p]) = ((1 : ℕ) : ℤ_[p]) from Nat.cast_one.symm, uChar_natCast, pow_one]

/-- `(1 + p²)^{ℤ_p} ⊆ χ(G_{ℚ_p})`. -/
theorem range_uUnits_subset : Set.range (uUnits p) ⊆ Set.range (psi p) := by
  obtain ⟨g, hg⟩ := exists_psi_eq p
  have hcl : IsClosed (Set.range (psi p)) := (isCompact_range (map_continuous (psi p))).isClosed
  have hS : IsClosed {a : ℤ_[p] | uUnits p (Multiplicative.ofAdd a) ∈ Set.range (psi p)} :=
    hcl.preimage ((continuous_uUnits p).comp continuous_ofAdd)
  have hN : Set.range ((↑) : ℕ → ℤ_[p]) ⊆
      {a | uUnits p (Multiplicative.ofAdd a) ∈ Set.range (psi p)} := by
    rintro _ ⟨n, rfl⟩
    refine ⟨g ^ n, ?_⟩
    rw [map_pow, hg, ← map_pow, ← ofAdd_nsmul, nsmul_one]
  rintro _ ⟨a, rfl⟩
  have := closure_minimal hN hS
    ((PadicInt.denseRange_natCast (p := p)).closure_eq ▸ Set.mem_univ (Multiplicative.toAdd a))
  exact this

/-- `1 + p² ℤ_p ⊆ (1 + p²)^{ℤ_p}` (counting in `(ℤ/p^{n+2})^×`). -/
theorem mem_range_uUnits_of_norm {w : ℤ_[p]ˣ} (hw : ‖(w : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)) :
    w ∈ Set.range (uUnits p) := by
  have h2 : PadicInt.toZModPow 2 (w : ℤ_[p]) = 1 := by
    have := (PadicInt.norm_le_pow_iff_mem_span_pow _ 2).1 (by exact_mod_cast hw)
    rwa [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at this
  have happrox : ∀ n : ℕ, ∃ k : ℕ, PadicInt.toZModPow (n + 2) (((1 + p ^ 2) ^ k : ℕ) : ℤ_[p]) =
      PadicInt.toZModPow (n + 2) (w : ℤ_[p]) := by
    intro n
    have hdvd : p ^ 2 ∣ p ^ (n + 2) := pow_dvd_pow p (by omega)
    have : NeZero (p ^ (n + 2)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    let π := ZMod.unitsMap hdvd
    let u : (ZMod (p ^ (n + 2)))ˣ := ZMod.unitOfCoprime _ (coprime_one_add_sq p (n + 2))
    have hu_val : (u : ZMod (p ^ (n + 2))) = ((1 + p ^ 2 : ℕ) : ZMod (p ^ (n + 2))) := rfl
    have hord : orderOf u = p ^ n := by
      rw [← orderOf_units, hu_val]
      have := ZMod.orderOf_one_add_mul_prime_pow hp.out 2 two_ne_zero
        (by have := hp.out.two_le; omega) 1
        (fun h => hp.out.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)) n
      push_cast at this ⊢
      simpa using this
    have hcardG : Nat.card (ZMod (p ^ (n + 2)))ˣ = p ^ (n + 1) * (p - 1) := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime_pow_succ hp.out]
    have hcardH : Nat.card (ZMod (p ^ 2))ˣ = p * (p - 1) := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime_pow_succ hp.out, pow_one]
    have hker : Nat.card π.ker = p ^ n := by
      have h1 := Subgroup.card_mul_index π.ker
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 (ZMod.unitsMap_surjective hdvd),
        Subgroup.card_top, hcardG, hcardH] at h1
      have hp1 : 0 < p * (p - 1) := Nat.mul_pos hp.out.pos (by have := hp.out.two_le; omega)
      apply Nat.eq_of_mul_eq_mul_right hp1
      rw [h1]
      ring
    have hle : Subgroup.zpowers u ≤ π.ker := by
      rw [Subgroup.zpowers_le, MonoidHom.mem_ker]
      ext
      rw [Units.val_one]
      show ZMod.castHom hdvd (ZMod (p ^ 2)) ((1 + p ^ 2 : ℕ) : ZMod (p ^ (n + 2))) = 1
      rw [map_natCast, Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_one]
    have heq : Subgroup.zpowers u = π.ker :=
      Subgroup.eq_of_le_of_card_ge hle (by rw [hker, Nat.card_zpowers, hord])
    let w' : (ZMod (p ^ (n + 2)))ˣ := Units.map (PadicInt.toZModPow (n + 2)).toMonoidHom w
    have hw' : w' ∈ π.ker := by
      rw [MonoidHom.mem_ker]
      ext
      rw [Units.val_one]
      have := congrArg (fun f => f (w : ℤ_[p]))
        (PadicInt.zmod_cast_comp_toZModPow (p := p) 2 (n + 2) (by omega))
      simp only [RingHom.comp_apply] at this
      exact this.trans h2
    rw [← heq, ← mem_powers_iff_mem_zpowers] at hw'
    obtain ⟨k, hk⟩ := hw'
    have hk : u ^ k = w' := hk
    refine ⟨k, ?_⟩
    rw [map_natCast, Nat.cast_pow, ← hu_val, ← Units.val_pow_eq_pow_val, hk]
    rfl
  have hcl : IsClosed (Set.range fun a : ℤ_[p] => uChar p a) :=
    (isCompact_range (continuous_uChar p)).isClosed
  have hmem : (w : ℤ_[p]) ∈ closure (Set.range fun a : ℤ_[p] => uChar p a) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
    obtain ⟨k, hk⟩ := happrox n
    refine ⟨_, ⟨(k : ℤ_[p]), rfl⟩, lt_of_le_of_lt ?_ hn⟩
    have : ‖(w : ℤ_[p]) - uChar p k‖ ≤ (p : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := by
      rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
        map_sub, uChar_natCast, hk, sub_self]
    rw [dist_eq_norm]
    exact this.trans (zpow_le_zpow_right₀ (one_lt_p p).le (by push_cast; omega))
  obtain ⟨a, ha⟩ := hcl.closure_eq ▸ hmem
  exact ⟨Multiplicative.ofAdd a, Units.ext ha⟩

/-- The topology of `ℤ_p` is the `p`-adic one. -/
theorem padicInt_isAdic : IsAdic (Ideal.span {(p : ℤ_[p])}) := by
  have hmem : ∀ (n : ℕ) (x : ℤ_[p]),
      x ∈ ((Ideal.span {(p : ℤ_[p])} ^ n : Ideal ℤ_[p]) : Set ℤ_[p]) ↔
        x ∈ Metric.closedBall (0 : ℤ_[p]) ((p : ℝ) ^ (-n : ℤ)) := by
    intro n x
    rw [SetLike.mem_coe, Ideal.span_singleton_pow, mem_closedBall_zero_iff,
      PadicInt.norm_le_pow_iff_mem_span_pow]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  rw [isAdic_iff]
  refine ⟨fun n => ?_, fun s hs => ?_⟩
  · rw [show ((Ideal.span {(p : ℤ_[p])} ^ n : Ideal ℤ_[p]) : Set ℤ_[p]) =
      Metric.closedBall 0 ((p : ℝ) ^ (-n : ℤ)) from Set.ext (hmem n)]
    exact IsUltrametricDist.isOpen_closedBall _ (zpow_pos (by linarith) _).ne'
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
    refine ⟨n, fun x hx => hball ?_⟩
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt (mem_closedBall_zero_iff.1 ((hmem n x).1 hx)) ?_
    rwa [zpow_neg, zpow_natCast, ← inv_pow]

/-- `ℤ_p` is `p`-adically separated and complete. -/
theorem padicInt_isAdicComplete : IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] := by
  rw [← PadicInt.maximalIdeal_eq_span_p]
  infer_instance

/-- Input 1 for Sen's situation over `ℚ_p`: `G_{ℚ_p}`, `A = ℤ_p`, `ψ = χ` the cyclotomic
character, whose image contains the open subgroup `(1 + p²)^{ℤ_p} = 1 + p²ℤ_p ≅ ℤ_p`. -/
def groupDataCyc : _root_.TateSen.GroupData p Gal(PadicAlgCl p/ℚ_[p]) ℤ_[p] where
  isAdic := padicInt_isAdic p
  isAdicComplete := padicInt_isAdicComplete p
  ψ := psi p
  exists_zp := ⟨uHom p, injective_uUnits p, range_uUnits_subset p, by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨x, hxψ⟩ ⟨a, ha⟩
    have ha' : uUnits p a = x := ha
    let W : Set ℤ_[p]ˣ := {w | ‖((x⁻¹ * w : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)}
    have hW : IsOpen W := by
      have hb := IsUltrametricDist.isOpen_closedBall (1 : ℤ_[p])
        (zpow_pos (by linarith [one_lt_p p] : (0 : ℝ) < p) (-2 : ℤ)).ne'
      have hc : Continuous fun w : ℤ_[p]ˣ => ((x⁻¹ * w : ℤ_[p]ˣ) : ℤ_[p]) :=
        Units.continuous_val.comp (continuous_const.mul continuous_id)
      convert hb.preimage hc using 1
      ext w
      simp [W, dist_eq_norm]
    have hxW : x ∈ W := by
      simp only [W, Set.mem_ofPred_eq, inv_mul_cancel, Units.val_one, sub_self, norm_zero]
      positivity
    refine Filter.mem_of_superset ((hW.preimage continuous_subtype_val).mem_nhds hxW)
      fun y hy => ?_
    obtain ⟨b, hb⟩ := mem_range_uUnits_of_norm p hy
    refine ⟨a * b, ?_⟩
    change uUnits p (a * b) = y.1
    rw [map_mul, ha', hb, mul_inv_cancel_left]⟩

/-- `ψ = χ` is infinitely ramified: `ζ_{p^{e+1}} - 1 ∈ K_∞` has `v = 1/φ(p^{e+1})`. -/
theorem infinitelyRamified (e : ℕ) : ∃ x ∈ IntermediateField.fixedField (groupDataCyc p).H₀,
    x ≠ 0 ∧ ∀ (y : ℚ_[p]) (n : ℕ), 0 < n → n ≤ e →
      vC p (algebraMap (PadicAlgCl p) ℂ_[p] (x ^ n)) ≠ vC p (algebraMap ℚ_[p] ℂ_[p] y) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ (e + 1))
  have hφ : e < (p ^ (e + 1)).totient := by
    rw [Nat.totient_prime_pow_succ hp.out]
    have h1 : e < p ^ e := Nat.lt_pow_self hp.out.one_lt
    have h2 : 1 ≤ p - 1 := by have := hp.out.two_le; omega
    nlinarith
  have hm1 : p ^ (e + 1) ≠ 1 := (Nat.one_lt_pow (by omega) hp.out.one_lt).ne'
  have hζ1 : ζ - 1 ≠ 0 := sub_ne_zero.2 (hζ.ne_one (Nat.one_lt_pow (by omega) hp.out.one_lt))
  refine ⟨ζ - 1, ?_, hζ1, fun y n hn hne => ?_⟩
  · rw [IntermediateField.mem_fixedField_iff]
    intro g hg
    have h1 : psi p g = 1 := hg
    have := psi_spec p g ζ (n := e + 1) hζ.pow_eq_one
    rw [h1, Units.val_one, map_one, ZMod.val_one'' hm1, pow_one] at this
    rw [map_sub, map_one, this]
  · set φ := (p ^ (e + 1)).totient
    have hc : 0 < ‖ζ - 1‖ := norm_pos_iff.2 hζ1
    have hlog : (φ : ℝ) * Real.logb p ‖ζ - 1‖ = -1 := by
      have := congrArg (Real.logb p) (norm_sub_one_pow p hζ)
      rwa [Real.logb_pow, Real.logb_inv, Real.logb_self_eq_one (one_lt_p p)] at this
    have hne' : algebraMap (PadicAlgCl p) ℂ_[p] ((ζ - 1) ^ n) ≠ 0 :=
      (_root_.map_ne_zero _).2 (pow_ne_zero _ hζ1)
    have hnorm : ‖algebraMap (PadicAlgCl p) ℂ_[p] ((ζ - 1) ^ n)‖ = ‖ζ - 1‖ ^ n := by
      rw [← norm_pow]
      exact PadicComplex.norm_extends p _
    have hφpos : (0 : ℝ) < φ := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le e) hφ)
    rw [vC_of_ne p hne', hnorm, Real.logb_pow]
    by_cases hy : y = 0
    · subst hy
      rw [map_zero, vC, if_pos rfl]
      exact WithTop.coe_ne_top
    rw [vC_algebraMap p hy, Ne, WithTop.coe_inj]
    intro h
    have h' : (n : ℝ) = y.valuation * φ := by
      have : (n : ℝ) * (φ * Real.logb p ‖ζ - 1‖) = -(y.valuation : ℝ) * φ := by
        rw [← h]; ring
      rw [hlog] at this
      linarith
    have h'' : (n : ℤ) = y.valuation * φ := by exact_mod_cast h'
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    have hne'' : (n : ℤ) ≤ e := by exact_mod_cast hne
    have hφ' : (e : ℤ) < φ := by exact_mod_cast hφ
    rcases le_or_gt y.valuation 0 with hv | hv
    · nlinarith
    · nlinarith

/-- Sen's situation over `ℚ_p` (Brinon–Conrad §14.1, the cyclotomic case `A = ℤ_p`, `ψ = χ`):
`K = ℚ_p`, `K̄ = ℚ̄_p`, `C = ℂ_p`, `v = -log_p ‖·‖`, `K_∞ = ℚ_p(μ_{p^∞})`. -/
def senSituationCyclotomic : _root_.TateSen.SenSituation p ℚ_[p] (PadicAlgCl p) ℂ_[p] ℤ_[p] where
  groupData := groupDataCyc p
  valuedAlgebra := valuedAlgebraC p
  isAlgClosed := inferInstance
  denseRange := UniformSpace.Completion.denseRange_coe
  smul_algebraMap g x := coe_gal_smul p g x
  norm_p := norm_p_C p
  v_eq x hx := vC_of_ne p hx
  valuationField := padicField p
  isPAdicField := padicField_isPAdicField p
  v_le_iff := vp_le_iff p
  isDVR := inferInstance
  finite := inferInstance
  injective a b h := by
    rw [algebraMap_padicInt, algebraMap_padicInt] at h
    exact Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective h)
  range_subset := by
    rintro _ ⟨a, rfl⟩
    exact ⟨(a : ℚ_[p]), (algebraMap_padicInt p a).symm⟩
  infinitelyRamified := infinitelyRamified p

/-- Sen's situation at `p = 3`, the cyclotomic case of Brinon–Conrad §14.1 (p. 235, p. 237):
`G₀ = G_{ℚ_3}`, `A = ℤ_3`, `ψ = χ` the `3`-adic cyclotomic character (infinitely ramified,
`K_∞ = ℚ_3(μ_{3^∞})`), `Λ̃ = ℂ_3 = K̄^` with its Galois action and `v = -log_3 ‖·‖`, `v(3) = 1`.
Catalogue: nt-con-sen-s-situation. -/
def senSituationThree : _root_.TateSen.SenSituation 3 ℚ_[3] (PadicAlgCl 3) ℂ_[3] ℤ_[3] :=
  senSituationCyclotomic 3

end NT.Witnesses.NumberTheory.PAdicHodge.TateSen.SenSituation
