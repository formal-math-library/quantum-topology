/-
The pairing of a harmonic class with its rotation is positive.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Pairing
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Degree

/-!
# Positivity of the pairing of Atiyah and Bott

For a non-zero twisted form the pairing of its periods with those of its rotation is positive:
it is the integral of the squared norm of the form times the degree of the relator polygon, which
is positive as the polygon of a point of Teichmüller space has positive area.

## Main results

* `LowDimensionalTopology.TwistedHodge.atiyahBottPairing_harmonicPeriod_pos`
-/

open Complex Matrix Set MeasureTheory FlatConnection QuantumRep.SUn
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups Real

noncomputable section

namespace LowDimensionalTopology.TwistedHodge

variable {g n : ℕ} {d : ZMod n}


variable {ι : (RelatorGroup g) →* SL(2, ℝ)} {ρ : IrreducibleRep g n d}

/-- A law at the generators is one for the whole group. -/
theorem affine_of_generators {P : ℂ → EuclideanSpace ℂ (Fin n × Fin n)} (hP0 : P I = 0)
    {C : Fin g × Fin 2 → EuclideanSpace ℂ (Fin n × Fin n)}
    (hgen : ∀ x, ∀ z ∈ upperHalfPlaneSet, P (moebius (ι (PresentedGroup.of x)) z) =
      C x + adjointRep ρ (PresentedGroup.of x) (P z)) (γ : RelatorGroup g) :
    ∀ z ∈ upperHalfPlaneSet, P (moebius (ι γ) z) = P (moebius (ι γ) I) + adjointRep ρ γ (P z) := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  let H : Subgroup (RelatorGroup g) :=
    { carrier := {γ | ∀ z ∈ upperHalfPlaneSet,
        P (moebius (ι γ) z) = P (moebius (ι γ) I) + adjointRep ρ γ (P z)}
      one_mem' := fun z hz => by simp [moebius_one hz, moebius_one hI, hP0]
      mul_mem' := fun {a b} ha hb z hz => by
        simp only [map_mul, LinearIsometryEquiv.mul_def, LinearIsometryEquiv.trans_apply,
          moebius_mul _ _ hz, moebius_mul _ _ hI, ha _ (moebius_mem _ hz),
          ha _ (moebius_mem _ hI), hb z hz, map_add]
        abel
      inv_mem' := fun {a} ha z hz => by
        have key : ∀ z ∈ upperHalfPlaneSet, P (moebius (ι a⁻¹) z) =
            adjointRep ρ a⁻¹ (P z - P (moebius (ι a) I)) := fun z hz => by
          have e := ha _ (moebius_mem (ι a⁻¹) hz)
          rw [map_inv, moebius_moebius_inv _ hz] at e
          rw [e, add_sub_cancel_left, ← LinearIsometryEquiv.trans_apply,
            ← LinearIsometryEquiv.mul_def, ← map_mul, inv_mul_cancel, map_one, map_inv]
          rfl
        rw [key z hz, key I hI, hP0, ← map_add]
        congr 1
        abel }
  refine PresentedGroup.generated_by _ H (fun x z hz => ?_) γ
  rw [hgen x z hz, hgen x I hI, hP0, map_zero, add_zero]

/-- The transformation law of a twisted form at every element. -/
theorem toVec_smul_moebius {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)
    {f : ℂ → Matrix (Fin n) (Fin n) ℂ} (hf : IsAdjointDifferential h ρ f) (γ : RelatorGroup g) :
    ∀ z ∈ upperHalfPlaneSet, deriv (moebius (ι γ)) z • toVec (f (moebius (ι γ) z)) =
      adjointRep ρ γ (toVec (f z)) := by
  let H : Subgroup (RelatorGroup g) :=
    { carrier := {γ | ∀ z ∈ upperHalfPlaneSet,
        deriv (moebius (ι γ)) z • toVec (f (moebius (ι γ) z)) =
        adjointRep ρ γ (toVec (f z))}
      one_mem' := fun z hz => by
        simp only [map_one, moebius_one hz, (hasDerivAt_moebius 1 hz).deriv]
        simp
      mul_mem' := fun {a b} ha hb z hz => by
        rw [map_mul, map_mul, deriv_moebius_mul _ _ hz, moebius_mul _ _ hz,
          mul_comm, mul_smul, ha _ (moebius_mem _ hz), ← map_smul, hb z hz,
          LinearIsometryEquiv.mul_def, LinearIsometryEquiv.trans_apply]
      inv_mem' := fun {a} ha z hz => by
        have e := ha _ (moebius_mem (ι a⁻¹) hz)
        have h1 : deriv (moebius (1 : SL(2, ℝ))) z = 1 := by
          rw [(hasDerivAt_moebius 1 hz).deriv]; simp
        have h2 := deriv_moebius_mul (ι a) (ι a⁻¹) hz
        rw [← map_mul, mul_inv_cancel, map_one, h1] at h2
        have h3 : moebius (ι a) (moebius (ι a⁻¹) z) = z := by
          rw [map_inv, moebius_moebius_inv _ hz]
        rw [h3] at e
        apply (adjointRep ρ a).injective
        rw [map_smul, ← e, smul_smul, mul_comm, ← h2, one_smul,
          ← LinearIsometryEquiv.trans_apply, ← LinearIsometryEquiv.mul_def, ← map_mul,
          mul_inv_cancel, map_one]
        rfl }
  refine PresentedGroup.generated_by _ H (fun x z hz => ?_) γ
  lift z to UpperHalfPlane using hz
  rw [show (PresentedGroup.of x : RelatorGroup g) = PresentedGroup.mk _ (FreeGroup.of x) from rfl,
    adjointRep_mk, ← hf.2.2 x z, coe_markedGenerator_smul, map_smul,
    show PresentedGroup.mk _ (FreeGroup.of x) = (PresentedGroup.of x : RelatorGroup g) from rfl, hι,
    (hasDerivAt_moebius _ z.im_pos).deriv]
  rfl

/-- A tangent cocycle is the value at the translates of `i` of a primitive of its periods. -/
theorem cocycle_eq_primitive {P : ℂ → EuclideanSpace ℂ (Fin n × Fin n)} (hP0 : P I = 0)
    (haff : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      P (moebius (ι γ) z) = P (moebius (ι γ) I) + adjointRep ρ γ (P z))
    (c : ρ.tangentCocycles)
    (hgen : ∀ x, toVec (c.1 (FreeGroup.of x)) = P (moebius (ι (PresentedGroup.of x)) I))
    (w : FreeGroup (Fin g × Fin 2)) :
    toVec (c.1 w) = P (moebius (ι (PresentedGroup.mk _ w)) I) := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hmul : ∀ u v, toVec (c.1 (u * v)) =
      toVec (c.1 u) + adjointRep ρ (PresentedGroup.mk _ u) (toVec (c.1 v)) := fun u v => by
    rw [c.2.2.1 u v, map_add, adjointRep_mk]
  have hmulP : ∀ u v, P (moebius (ι (PresentedGroup.mk _ (u * v))) I) =
      P (moebius (ι (PresentedGroup.mk _ u)) I) +
        adjointRep ρ (PresentedGroup.mk _ u) (P (moebius (ι (PresentedGroup.mk _ v)) I)) :=
    fun u v => by rw [map_mul, map_mul, moebius_mul _ _ hI, haff _ _ (moebius_mem _ hI)]
  have h1 : c.1 1 = 0 := by
    have e := hmul 1 1
    rw [mul_one, map_one, map_one] at e
    exact toVec.injective (by rw [map_zero]; exact left_eq_add.1 e)
  induction w using FreeGroup.induction_on with
  | C1 => simp [h1, moebius_one hI, hP0]
  | of x => exact hgen x
  | inv_of x hx =>
    have e := hmul (FreeGroup.of x) (FreeGroup.of x)⁻¹
    have e' := hmulP (FreeGroup.of x) (FreeGroup.of x)⁻¹
    rw [mul_inv_cancel, h1, map_zero] at e
    rw [mul_inv_cancel, map_one, map_one, moebius_one hI, hP0] at e'
    rw [hx] at e
    exact (adjointRep ρ _).injective (add_left_cancel (e.symm.trans e'))
  | mul u v hu hv => rw [hmul, hmulP, hu, hv]

/-- The trace of a product is invariant. -/
theorem trace_adjointRep (γ : RelatorGroup g) (p q : EuclideanSpace ℂ (Fin n × Fin n)) :
    Matrix.trace (toVec.symm (adjointRep ρ γ p) * toVec.symm (adjointRep ρ γ q)) =
      Matrix.trace (toVec.symm p * toVec.symm q) := by
  induction γ using PresentedGroup.induction_on with
  | _ w =>
    obtain ⟨A, rfl⟩ := toVec.surjective p
    obtain ⟨B, rfl⟩ := toVec.surjective q
    have h : star (ρ.holonomy w) * ρ.holonomy w = 1 := mul_eq_one_comm.1 (ρ.holonomy_mul_star w)
    simp only [adjointRep_mk, LinearEquiv.symm_apply_apply]
    rw [show ρ.holonomy w * A * star (ρ.holonomy w) *
      (ρ.holonomy w * B * star (ρ.holonomy w)) = ρ.holonomy w * (A * B) * star (ρ.holonomy w) by
        simp only [mul_assoc]; rw [← mul_assoc (star (ρ.holonomy w)) (ρ.holonomy w), h, one_mul],
      trace_mul_cycle, h, one_mul]

/-- **Positivity.**  For a non-zero twisted form the cocycles of its periods and of the periods of
its rotation pair positively. -/
theorem atiyahBottPairing_harmonicPeriod_pos (hg : 2 ≤ g)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    {f : ℂ → Matrix (Fin n) (Fin n) ℂ} (hf : IsAdjointDifferential h ρ f)
    {c c' : ρ.tangentCocycles}
    (hc : ∀ x, c.1 (FreeGroup.of x) = harmonicPeriod h hh hf (PresentedGroup.of (some x)))
    (hc' : ∀ x, c'.1 (FreeGroup.of x) =
      harmonicPeriod h hh hf.negStar (PresentedGroup.of (some x)))
    (hne : ∃ z : UpperHalfPlane, f z ≠ 0) : 0 < atiyahBottPairing c c' := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  obtain ⟨ι, hι, hpc⟩ := exists_surfaceHom hg hh
  obtain ⟨Φ, hΦs, hΦ0, hΦk, hΦd, hΦe⟩ := exists_skewPrimitive hh hf
  obtain ⟨Ψ, hΨs, hΨ0, hΨk, hΨd, hΨe⟩ := exists_skewPrimitive hh hf.negStar
  have haΦ := affine_of_generators (ι := ι) (ρ := ρ) hΦ0 fun x z hz => by
    rw [hι]; exact hΦe x z hz
  have haΨ := affine_of_generators (ι := ι) (ρ := ρ) hΨ0 fun x z hz => by
    rw [hι]; exact hΨe x z hz
  have hfv := toVec_smul_moebius hι hf
  have hH : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ v (k : ℂ),
      toVec (harmonicForm (fun u => k • f u) (moebius (ι γ) z) (deriv (moebius (ι γ)) z * v)) =
        adjointRep ρ γ (toVec (harmonicForm (fun u => k • f u) z v)) := by
    intro γ z hz v k
    have h1 := hfv γ z hz
    induction γ using PresentedGroup.induction_on with
    | _ w =>
      rw [adjointRep_mk, ← map_smul] at h1
      have h2 := toVec.injective h1
      simp only [adjointRep_mk, harmonicForm, smul_smul]
      rw [show deriv (moebius (ι (PresentedGroup.mk _ w))) z * v * k =
        v * k * deriv (moebius (ι (PresentedGroup.mk _ w))) z by ring, mul_smul, h2]
      simp [mul_sub, sub_mul, star_smul, mul_assoc]
  have hinv : ∀ γ, ∀ a ∈ upperHalfPlaneSet, ∀ z ∈ upperHalfPlaneSet, ∀ v,
      pairingDefect f Φ Ψ (moebius (ι γ) a) (moebius (ι γ) z) (deriv (moebius (ι γ)) z * v) =
        pairingDefect f Φ Ψ a z v := by
    intro γ a ha z hz v
    have e1 := hH γ z hz v I
    have e2 := hH γ z hz v 1
    simp only [one_smul] at e2
    rw [show (fun u => I • f u) = negStarDifferential f from rfl] at e1
    simp only [pairingDefect, haΦ γ z hz, haΦ γ a ha, haΨ γ z hz, haΨ γ a ha,
      add_sub_add_left_eq_sub,
      ← map_sub (adjointRep ρ γ)]
    rw [← toVec.symm_apply_apply (harmonicForm (negStarDifferential f) (moebius (ι γ) z) _),
      ← toVec.symm_apply_apply (harmonicForm f (moebius (ι γ) z) _), e1, e2,
      trace_sub, trace_sub, trace_adjointRep, trace_adjointRep, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply]
  have hsum := sum_cornerPairing_eq (h := h) (ι := ι) hι hf.1 hΦs hΨs hΦk hΨk hΦd hΨd hinv
  -- the sum over the corners is the pairing
  have hgen : ∀ {P : ℂ → EuclideanSpace ℂ (Fin n × Fin n)} {f' : ℂ → Matrix (Fin n) (Fin n) ℂ}
      (hf' : IsAdjointDifferential h ρ f'), P I = 0 →
      (∀ x, ∀ w ∈ upperHalfPlaneSet, P (moebius (markedGenerator h x) w) =
        toVec (harmonicPeriod h hh hf' (PresentedGroup.of (some x))) +
          adjointRep ρ (PresentedGroup.of x) (P w)) →
      ∀ x, toVec (harmonicPeriod h hh hf' (PresentedGroup.of (some x))) =
        P (moebius (ι (PresentedGroup.of x)) I) := fun hf' h0 he x => by
    rw [hι, he x I hI, h0, map_zero, add_zero]
  have hcΦ := cocycle_eq_primitive hΦ0 haΦ c fun x => by rw [hc]; exact hgen hf hΦ0 hΦe x
  have hcΨ := cocycle_eq_primitive hΨ0 haΨ c' fun x => by rw [hc']; exact hgen hf.negStar hΨ0 hΨe x
  have hpair : atiyahBottPairing c c' = 1 / (16 * π ^ 2) *
      ∑ l : Fin (surfaceWord g).length,
        chordPairing Φ Ψ (relatorCorner ι l) (relatorCorner ι (l + 1)) := by
    simp only [atiyahBottPairing, Finset.sum_range, re_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [chordPairing, relatorCorner, relatorPrefix, ← hcΦ, ← hcΨ,
      LinearEquiv.symm_apply_apply]
  rw [hpair, hsum]
  refine mul_pos (by positivity) ?_
  -- the degree
  obtain ⟨χ, hχ, hχc, hχU, hχ0, hχ1⟩ := hpc.exists_cutoff
  have hclosed : ∀ q : ℂ → ℂ, ContDiffOn ℝ 1 q upperHalfPlaneSet →
      (∀ γ, ∀ z ∈ upperHalfPlaneSet, deriv (moebius (ι γ)) z * q (moebius (ι γ) z) = q z) →
      ∑ l, (edgeIntegral q (relatorEdge h ι l) (relatorEdgeDeriv h ι l) +
        rayIntegral I q (relatorEdge h ι l 0) - rayIntegral I q (relatorEdge h ι l 1)) = 0 :=
    fun q _ hq => sum_relatorEdge_closed hι hq
  have hv : ContDiffOn ℝ 1 (fun z => toVec (f z)) upperHalfPlaneSet := by
    have : DifferentiableOn ℂ (fun z => toVec (f z)) upperHalfPlaneSet :=
      differentiableOn_euclidean.2 fun p => hf.1 p.1 p.2
    exact (this.contDiffOn isOpen_upperHalfPlaneSet).restrict_scalars ℝ
  have hη : ContDiffOn ℝ 1 (formDensity f) upperHalfPlaneSet :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul (hv.norm_sq ℂ))
  have hηi : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      movedDensity (ι γ) (formDensity f) z = formDensity f z := by
    intro γ z hz
    have e := congrArg norm (hfv γ z hz)
    rw [norm_smul, LinearIsometryEquiv.norm_map] at e
    simp only [movedDensity, formDensity, ← ofReal_mul, ← e]
    congr 1
    ring
  have key := hpc.cone_mul_integral_eq (fun l => isEdge_relatorEdge h ι l) hI hclosed hχ hχc hχU hχ1
    hη (contDiffOn_areaDensity.of_le (by simp)) hηi fun γ z hz => movedDensity_areaDensity _ hz
  set A : ℝ := ∫ z, χ z * (z.im ^ 2)⁻¹ with hA
  set B : ℝ := ∫ z, χ z * (8 * ‖toVec (f z)‖ ^ 2) with hB
  have hAc : (∫ z, (χ z : ℂ) * areaDensity z) = (A : ℂ) := by
    rw [hA, ← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => by simp [areaDensity])
  have hBc : (∫ z, (χ z : ℂ) * formDensity f z) = (B : ℂ) := by
    rw [hB, ← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => by simp [formDensity])
  rw [hAc, hBc] at key
  have key' := congrArg re key
  rw [re_mul_ofReal, re_mul_ofReal, re_sum_coneIntegral_area hι] at key'
  have hpos : ∀ F : ℂ → ℝ, ContinuousOn F upperHalfPlaneSet → (∀ z, 0 ≤ F z) →
      (∃ z, χ z * F z ≠ 0) → 0 < ∫ z, χ z * F z := by
    intro F hF hF0 hex
    obtain ⟨z, hz⟩ := hex
    exact (ContinuousOn.continuous_of_tsupport_subset (hχ.continuous.continuousOn.mul hF)
      isOpen_upperHalfPlaneSet ((tsupport_mul_subset_left).trans hχU))
      |>.integral_pos_of_hasCompactSupport_nonneg_nonzero hχc.mul_right
        (fun w => mul_nonneg (hχ0 w) (hF0 w)) hz
  have hex : ∀ z ∈ upperHalfPlaneSet, ∃ γ, χ (moebius (ι γ) z) ≠ 0 := fun z hz => by
    by_contra hall
    push Not at hall
    have h1 := hχ1 z hz
    simp [periodize, hall] at h1
  have hApos : 0 < A := by
    obtain ⟨γ, hγ⟩ := hex I hI
    refine hpos _ ((continuous_im.continuousOn.pow 2).inv₀ fun z hz =>
      pow_ne_zero 2 (ne_of_gt (show 0 < z.im from hz))) (fun z => inv_nonneg.2 (sq_nonneg _))
      ⟨moebius (ι γ) I, mul_ne_zero hγ (inv_ne_zero (pow_ne_zero 2 (ne_of_gt
        (show 0 < (moebius (ι γ) I).im from moebius_mem _ hI))))⟩
  have hBpos : 0 < B := by
    obtain ⟨z, hz⟩ := hne
    obtain ⟨γ, hγ⟩ := hex z z.im_pos
    refine hpos _ (continuousOn_const.mul (hv.continuousOn.norm.pow 2))
      (fun w => by positivity) ⟨moebius (ι γ) z, mul_ne_zero hγ (mul_ne_zero (by norm_num)
        (pow_ne_zero 2 (norm_ne_zero_iff.2 fun h0 => hz ?_)))⟩
    have e := hfv γ (z : ℂ) z.im_pos
    rw [h0, smul_zero] at e
    exact toVec.injective ((adjointRep ρ γ).injective (by rw [map_zero, map_zero]; exact e.symm))
  exact (mul_pos_iff_of_pos_right hApos).1 (key' ▸ mul_pos hh.2.2.2 hBpos)

end LowDimensionalTopology.TwistedHodge
