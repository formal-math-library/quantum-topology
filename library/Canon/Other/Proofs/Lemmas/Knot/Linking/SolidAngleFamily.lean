import Canon.Other.Proofs.Lemmas.KnotPolynomial.LinkingHom
import Canon.Other.Proofs.Lemmas.Knot.HopfPair
import Canon.Other.Proofs.Lemmas.Topology.LoopWinding
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The solid angle of a family of closed curves

The solid angle at a point depends only on the chords from the point to the curve, and it moves
continuously with the curve, as long as the velocity does. A continuous closed curve is uniformly
approximated by its averages over short intervals, which are continuously differentiable. So the
turns of the solid angle make sense for every continuous family over the circle of closed curves
off the origin and are kept by homotopies of such families.

## Main results

* `Canon.GaussIntegral.continuous_solidAngle_family`
* `Canon.GaussIntegral.hasAngleTurns_of_homotopy`
* `Canon.GaussIntegral.hasAngleTurns_hopfPair`
-/

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace Real

namespace Canon.GaussIntegral

private abbrev V3 := EuclideanSpace ℝ (Fin 3)

/-- The solid angle at a point is that of the translated curve at the origin. -/
lemma solidAngle_eq_sub {γ : ℝ → V3} (hγ : ContDiff ℝ 1 γ) (hγp : Function.Periodic γ 1) {p : V3}
    (hp : ∀ s, γ s ≠ p) : solidAngle γ p = solidAngle (fun t => γ t - p) 0 := by
  obtain ⟨ha, hpole⟩ := poleDirection_spec hγ hp
  have hpole' : IsPole (fun t => γ t - p) (fun _ => (0 : V3)) (poleDirection γ p) 0 := fun s => by
    simpa only [IsPole, zero_sub, neg_sub] using hpole s
  rw [solidAngle_eq (hγ.sub contDiff_const) (fun t => by simp [hγp t])
    (fun s => sub_ne_zero.2 (hp s)) ha hpole', solidAngle]
  congr 2
  simp only [potential, zero_sub, neg_sub]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [deriv_sub_const]

/-- The solid angle at the origin moves continuously in a family of closed curves. -/
theorem continuous_solidAngle_family {Z : Type*} [TopologicalSpace Z] {Γ : Z → ℝ → V3}
    (hd : ∀ z, ContDiff ℝ 1 (Γ z)) (hp : ∀ z, Function.Periodic (Γ z) 1)
    (hc : Continuous (Function.uncurry Γ))
    (hc' : Continuous (Function.uncurry fun z => deriv (Γ z)))
    (h0 : ∀ z s, Γ z s ≠ 0) : Continuous fun z => solidAngle (Γ z) 0 := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  obtain ⟨ha, hpole⟩ := poleDirection_spec (hd z₀) (h0 z₀)
  set a := poleDirection (Γ z₀) 0
  have hev : ∀ᶠ z in 𝓝 z₀, ∀ s ∈ Icc (0 : ℝ) 1, ‖Γ z s‖ - ⟪a, Γ z s⟫ ≠ 0 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have h : Continuous fun q : Z × ℝ => ‖Γ q.1 q.2‖ - ⟪a, Γ q.1 q.2⟫ :=
      hc.norm.sub (continuous_const.inner hc)
    refine (h.continuousAt (x := (z₀, s))).eventually_ne ?_
    simpa [IsPole, inner_neg_right, sub_eq_add_neg] using hpole s
  obtain ⟨W, hW, hWo, hz₀⟩ := eventually_nhds_iff.1 hev
  have hpoleW : ∀ z ∈ W, IsPole (Γ z) (fun _ => (0 : V3)) a 0 := fun z hz s => by
    obtain ⟨s', hs', he⟩ := (hp z).exists_mem_Ico₀ one_pos s
    have := hW z hz s' (Ico_subset_Icc_self hs')
    simpa [he, inner_neg_right, sub_eq_add_neg] using this
  have hcW : Continuous fun z : W => potential (Γ z) a 0 := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (z : W) s => polePotential a ((0 : V3) - Γ z s) (deriv (Γ z) s)) ?_ 0 1
    have h1 : Continuous fun q : W × ℝ => Γ q.1 q.2 :=
      hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    have h2 : Continuous fun q : W × ℝ => deriv (Γ q.1) q.2 :=
      hc'.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    simp only [Function.uncurry_def, polePotential, triple_def]
    refine Continuous.div (by fun_prop) (by fun_prop) fun q => mul_ne_zero ?_ ?_
    · simpa using h0 q.1 q.2
    · exact hpoleW q.1 q.1.2 q.2
  have hW' : ContinuousOn (fun z => potential (Γ z) a 0) W :=
    continuousOn_iff_continuous_domRestrict.2 hcW
  refine (((AddCircle.continuous_mk' 1).continuousAt).comp
    ((hW'.continuousAt (hWo.mem_nhds hz₀)).div_const (4 * π))).congr ?_
  filter_upwards [hWo.mem_nhds hz₀] with z hz
  exact (solidAngle_eq (hd z) (hp z) (h0 z) ha (hpoleW z hz)).symm

/-- The average of a curve over the interval of length `h` after each parameter. -/
def loopAverage (h : ℝ) (c : ℝ → V3) (t : ℝ) : V3 := h⁻¹ • ∫ s in t..t + h, c s

variable {c : ℝ → V3} {h : ℝ}

lemma hasDerivAt_loopAverage (hc : Continuous c) (t : ℝ) :
    HasDerivAt (loopAverage h c) (h⁻¹ • (c (t + h) - c t)) t := by
  have e : loopAverage h c =
      fun t => h⁻¹ • ((∫ s in (0 : ℝ)..t + h, c s) - ∫ s in (0 : ℝ)..t, c s) := funext fun t => by
    rw [loopAverage, intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  rw [e]
  exact ((((hc.integral_hasStrictDerivAt 0 (t + h)).hasDerivAt).comp_add_const t h).sub
    (hc.integral_hasStrictDerivAt 0 t).hasDerivAt).const_smul h⁻¹

lemma deriv_loopAverage (hc : Continuous c) :
    deriv (loopAverage h c) = fun t => h⁻¹ • (c (t + h) - c t) :=
  funext fun t => (hasDerivAt_loopAverage hc t).deriv

lemma contDiff_loopAverage (hc : Continuous c) : ContDiff ℝ 1 (loopAverage h c) :=
  contDiff_one_iff_deriv.2 ⟨fun t => (hasDerivAt_loopAverage hc t).differentiableAt, by
    rw [deriv_loopAverage hc]; fun_prop⟩

lemma periodic_loopAverage (hp : Function.Periodic c 1) :
    Function.Periodic (loopAverage h c) 1 := fun t => by
  rw [loopAverage, loopAverage, add_right_comm, ← intervalIntegral.integral_comp_add_right]
  simp only [hp _]

lemma loopAverage_sub_const (hh : h ≠ 0) (hc : Continuous c) (p : V3) (t : ℝ) :
    loopAverage h (fun s => c s - p) t = loopAverage h c t - p := by
  rw [loopAverage, intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_sub, add_sub_cancel_left,
    smul_smul, inv_mul_cancel₀ hh, one_smul]
  rfl

/-- Averages over short intervals are uniformly near the curves of a compact family. -/
theorem eventually_loopAverage_near {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {Γ : Z → ℝ → V3} (hc : Continuous (Function.uncurry Γ)) (hp : ∀ z, Function.Periodic (Γ z) 1)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ z t, ‖loopAverage h (Γ z) t - Γ z t‖ ≤ η := by
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ q ∈ (univ : Set Z) ×ˢ Icc (0 : ℝ) 1,
      ‖Γ q.1 (q.2 + u) - Γ q.1 q.2‖ ≤ η := by
    refine (isCompact_univ.prod isCompact_Icc).eventually_forall_of_forall_eventually fun q _ => ?_
    have hf : Continuous fun w : ℝ × Z × ℝ => ‖Γ w.2.1 (w.2.2 + w.1) - Γ w.2.1 w.2.2‖ :=
      ((hc.comp ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).add continuous_fst))).sub
        (hc.comp continuous_snd)).norm
    exact ((hf.continuousAt (x := (0, q))).eventually_le_const (by simpa using hη)).mono
      fun w hw => hw
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Ioo_mem_nhdsGT hδ] with h hh z t
  have key : ∀ s ∈ uIoc t (t + h), ‖Γ z s - Γ z t‖ ≤ η := fun s hs => by
    rw [uIoc_of_le (by linarith [hh.1])] at hs
    have h2 := hball (y := s - t) (by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.1])]
      linarith [hs.2, hh.2]) (z, Int.fract t)
      ⟨trivial, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have per : ∀ x, Γ z (x - ⌊t⌋) = Γ z x := fun x => by
      simpa using (hp z).sub_int_mul_eq (n := ⌊t⌋) (x := x)
    rw [show Int.fract t + (s - t) = s - ⌊t⌋ by rw [Int.fract]; ring] at h2
    rwa [per, Int.fract, per] at h2
  have hcz : Continuous (Γ z) := hc.comp (continuous_const.prodMk continuous_id)
  rw [← loopAverage_sub_const hh.1.ne' hcz, loopAverage, norm_smul]
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const key)
    (norm_nonneg _)).trans (le_of_eq ?_)
  rw [add_sub_cancel_left, norm_inv, Real.norm_eq_abs, abs_of_pos hh.1]
  field_simp [hh.1.ne']

/-- The solid angle at the origin of a family of closed curves over the circle turns `k` times,
once the curves are averaged over short intervals. -/
def HasAngleTurns (Γ : ℝ → ℝ → V3) (k : ℤ) : Prop :=
  ∀ᶠ h in 𝓝[>] (0 : ℝ),
    HasLogShift (fun u => AddCircle.toCircle (solidAngle (loopAverage h (Γ u)) 0)) k

/-- The solid angle at the origin of the averages of a family moves continuously. -/
theorem continuous_solidAngle_loopAverage {Z : Type*} [TopologicalSpace Z] {Γ : Z → ℝ → V3}
    (hc : Continuous (Function.uncurry Γ)) (hp : ∀ z, Function.Periodic (Γ z) 1)
    (h0 : ∀ z t, loopAverage h (Γ z) t ≠ 0) :
    Continuous fun z => solidAngle (loopAverage h (Γ z)) 0 := by
  have hcz : ∀ z, Continuous (Γ z) := fun z => hc.comp (continuous_const.prodMk continuous_id)
  refine continuous_solidAngle_family (fun z => contDiff_loopAverage (hcz z))
    (fun z => periodic_loopAverage (hp z)) ?_ ?_ h0
  · refine ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := MeasureTheory.volume) (f := fun (q : Z × ℝ) s => Γ q.1 (s + q.2))
      (hc.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.add (continuous_snd.comp continuous_fst)))) 0 h).const_smul h⁻¹).congr
          fun q => ?_
    show h⁻¹ • (∫ s in (0 : ℝ)..h, Γ q.1 (s + q.2)) = h⁻¹ • ∫ s in q.2..q.2 + h, Γ q.1 s
    rw [intervalIntegral.integral_comp_add_right (fun s => Γ q.1 s), zero_add, add_comm h]
  · refine (((hc.comp (continuous_fst.prodMk (continuous_snd.add (continuous_const (y := h))))).sub
      hc).const_smul h⁻¹).congr fun q => ?_
    exact (congrFun (deriv_loopAverage (h := h) (hcz q.1)) q.2).symm

/-- A homotopy of families of closed curves off the origin keeps the turns. -/
theorem hasAngleTurns_of_homotopy {H : ℝ → ℝ → ℝ → V3}
    (hc : Continuous fun q : ℝ × ℝ × ℝ => H q.1 q.2.1 q.2.2)
    (hu : ∀ s t, Function.Periodic (fun u => H s u t) 1)
    (ht : ∀ s u, Function.Periodic (H s u) 1)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u t, H s u t ≠ 0) {k : ℤ} (hk : HasAngleTurns (H 0) k) :
    HasAngleTurns (H 1) k := by
  let Γ : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ → V3 := fun z => H z.1 z.2
  have hΓ : Continuous (Function.uncurry Γ) := hc.comp
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
  obtain ⟨η, hη, hlow⟩ : ∃ η > 0, ∀ z, ∀ t ∈ Icc (0 : ℝ) 1, η < ‖Γ z t‖ := by
    obtain ⟨q, -, hq⟩ :=
      (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_isMinOn
      (s := (univ : Set (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) ×ˢ Icc (0 : ℝ) 1)
      ⟨((⟨0, by simp⟩, ⟨0, by simp⟩), 0), by simp⟩ hΓ.norm.continuousOn
    have hpos : 0 < ‖Γ q.1 q.2‖ := norm_pos_iff.2 (h0 _ q.1.1.2 _ _)
    exact ⟨‖Γ q.1 q.2‖ / 2, half_pos hpos, fun z t ht' =>
      (half_lt_self hpos).trans_le (hq (a := (z, t)) ⟨trivial, ht'⟩)⟩
  filter_upwards [hk, eventually_loopAverage_near hΓ (fun z => ht _ _) hη] with e he hnear
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u t, loopAverage e (H s u) t ≠ 0 := fun s hs u t heq => by
    obtain ⟨u', hu', eu⟩ := Function.Periodic.exists_mem_Ico₀
      (f := fun u => H s u) (fun u => funext fun t => hu s t u) one_pos u
    obtain ⟨t', ht', et⟩ := (periodic_loopAverage (h := e) (ht s u')).exists_mem_Ico₀ one_pos t
    rw [show H s u = H s u' from eu, et] at heq
    have hn := hnear (⟨s, hs⟩, ⟨u', Ico_subset_Icc_self hu'⟩) t'
    rw [show loopAverage e (Γ _) t' = 0 from heq, zero_sub, norm_neg] at hn
    exact (hlow _ t' (Ico_subset_Icc_self ht')).not_ge hn
  let G : ℝ × ℝ → ℝ → V3 := fun q => H (projIcc (0 : ℝ) 1 zero_le_one q.1) q.2
  have hG : Continuous (Function.uncurry G) := hc.comp
    ((continuous_subtype_val.comp ((continuous_projIcc (h := zero_le_one' ℝ)).comp
      (continuous_fst.comp continuous_fst))).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hang := continuous_solidAngle_loopAverage (h := e) hG (fun q => ht _ _)
    fun q => hne _ (Subtype.mem _) _
  have hF := hasLogShift_of_homotopy (F := fun s u =>
      (AddCircle.toCircle (solidAngle (loopAverage e (G (s, u))) 0) : ℂ))
    (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp hang))
    (fun s u => by
      show ((AddCircle.toCircle (solidAngle (loopAverage e (H _ (u + 1))) 0) : Circle) : ℂ) = _
      rw [show H (projIcc (0 : ℝ) 1 zero_le_one s) (u + 1) = H (projIcc (0 : ℝ) 1 zero_le_one s) u
        from funext fun t => hu _ t u])
    (fun s u => Circle.coe_ne_zero _) (k := k) (a := 0) (by simpa [G] using he) 1
  simpa [G] using hF

/-- The solid angle of the horizontal circle turns once along the vertical circle. -/
theorem hasLogShift_solidAngle_hopfPair : HasLogShift (fun u => AddCircle.toCircle
    (solidAngle HopfPair.horizontalCircle (HopfPair.verticalCircle u))) 1 := by
  have h : AreDisjointLoops HopfPair.horizontalCircle HopfPair.verticalCircle :=
    ⟨HopfPair.contDiff_horizontalCircle, HopfPair.contDiff_verticalCircle,
      HopfPair.periodic_horizontalCircle, HopfPair.periodic_verticalCircle,
      HopfPair.horizontalCircle_ne_verticalCircle⟩
  set J := fun t => ∫ s in (0 : ℝ)..1, density HopfPair.horizontalCircle HopfPair.verticalCircle s t
  have hJ : Continuous J := continuous_inner_integral h.contDiff_left h.contDiff_right h.apply_ne
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective
    (solidAngle HopfPair.horizontalCircle (HopfPair.verticalCircle 0))
  refine ⟨fun u => ((2 * π * (a + (∫ t in (0 : ℝ)..u, J t) / (4 * π)) : ℝ) : ℂ) * Complex.I,
    (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.add
      ((intervalIntegral.continuous_primitive (fun a b => hJ.intervalIntegrable a b) 0).div_const
        _)))).mul continuous_const, fun u => ?_, fun u => ?_⟩
  · show Complex.exp (((2 * π * (a + (∫ t in (0 : ℝ)..u, J t) / (4 * π)) : ℝ) : ℂ) * Complex.I) =
      ((AddCircle.toCircle (solidAngle HopfPair.horizontalCircle (HopfPair.verticalCircle u)) :
        Circle) : ℂ)
    rw [solidAngle_comp_loop h u, ← ha]
    show _ = ((AddCircle.toCircle ((a + (∫ t in (0 : ℝ)..u, J t) / (4 * π) : ℝ) :
      AddCircle (1 : ℝ)) : Circle) : ℂ)
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one]
  · have hper : Function.Periodic J 1 := fun t => by
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp [density, periodic_deriv h.periodic_right t, h.periodic_right t]
    show ((2 * π * (a + (∫ t in (0 : ℝ)..u + 1, J t) / (4 * π)) : ℝ) : ℂ) * Complex.I = _
    rw [hper.intervalIntegral_add_eq_add 0 u fun a b => hJ.intervalIntegrable a b, zero_add,
      show (∫ t in (0 : ℝ)..1, J t) = 4 * π from HopfPair.integral_density]
    push_cast
    field_simp
    ring

/-- The circle seen from the points of the one that it links turns once. -/
theorem hasAngleTurns_hopfPair : HasAngleTurns
    (fun u t => HopfPair.horizontalCircle t - HopfPair.verticalCircle u) 1 := by
  set γ := HopfPair.horizontalCircle
  set δ := HopfPair.verticalCircle
  have hγ := HopfPair.contDiff_horizontalCircle
  have hγp := HopfPair.periodic_horizontalCircle
  obtain ⟨q, -, hq⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_isMinOn
      (f := fun q : ℝ × ℝ => ‖γ q.2 - δ q.1‖) ⟨(0, 0), by simp⟩
      (((hγ.continuous.comp continuous_snd).sub
        (HopfPair.contDiff_verticalCircle.continuous.comp continuous_fst)).norm.continuousOn)
  have hpos : 0 < ‖γ q.2 - δ q.1‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 (HopfPair.horizontalCircle_ne_verticalCircle _ _))
  filter_upwards [eventually_loopAverage_near (Z := Unit) (Γ := fun _ => γ)
    (hγ.continuous.comp continuous_snd) (fun _ => hγp) (half_pos hpos), self_mem_nhdsWithin]
    with e hnear (he : 0 < e)
  set g : ℝ → ℝ → V3 := fun s t =>
    γ t + (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) • (loopAverage e γ t - γ t)
  have hgd : ∀ s, ContDiff ℝ 1 (g s) := fun s =>
    hγ.add (((contDiff_loopAverage hγ.continuous).sub hγ).const_smul _)
  have hgp : ∀ s, Function.Periodic (g s) 1 := fun s t => by
    show γ (t + 1) + _ • (loopAverage e γ (t + 1) - γ (t + 1)) = g s t
    rw [show γ (t + 1) = γ t from hγp t,
      show loopAverage e γ (t + 1) = loopAverage e γ t from periodic_loopAverage hγp t]
  have hg0 : ∀ s u t, g s t - δ u ≠ 0 := fun s u t heq => by
    obtain ⟨u', hu', eu⟩ := HopfPair.periodic_verticalCircle.exists_mem_Ico₀ one_pos u
    obtain ⟨t', ht', et⟩ := (hgp s).exists_mem_Ico₀ one_pos t
    rw [et, show δ u = δ u' from eu] at heq
    have h1 : ‖γ q.2 - δ q.1‖ ≤ ‖γ t' - δ u'‖ :=
      hq (a := (u', t')) ⟨Ico_subset_Icc_self hu', Ico_subset_Icc_self ht'⟩
    have h2 : γ t' - δ u' = -((projIcc (0 : ℝ) 1 zero_le_one s : ℝ) •
        (loopAverage e γ t' - γ t')) := by
      refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ heq)
      simp only [g]; abel
    rw [h2, norm_neg, norm_smul, Real.norm_of_nonneg (Subtype.mem (projIcc (0 : ℝ) 1 _ s)).1] at h1
    nlinarith [hnear () t', (projIcc (0 : ℝ) 1 zero_le_one s).2.2,
      norm_nonneg (loopAverage e γ t' - γ t')]
  have hpr : Continuous fun s : ℝ => (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  have hγc := hγ.continuous
  have hγ' := hγ.continuous_deriv le_rfl
  have hac := (contDiff_loopAverage (h := e) hγc).continuous
  have hac' := (contDiff_loopAverage (h := e) hγc).continuous_deriv le_rfl
  have hang : Continuous fun z : ℝ × ℝ => solidAngle (fun t => g z.1 t - δ z.2) 0 := by
    refine continuous_solidAngle_family (fun z => (hgd _).sub contDiff_const)
      (fun z t => by simp only [hgp z.1 t]) ?_ ?_ fun z => hg0 _ _
    · have hδ := HopfPair.contDiff_verticalCircle.continuous
      simp only [g, δ, Function.uncurry_def]
      fun_prop
    · refine Continuous.congr (f := fun w : (ℝ × ℝ) × ℝ => deriv γ w.2 +
        (projIcc (0 : ℝ) 1 zero_le_one w.1.1 : ℝ) •
          (deriv (loopAverage e γ) w.2 - deriv γ w.2)) (by fun_prop) fun w => ?_
      refine ((((hγ.differentiable one_ne_zero w.2).hasDerivAt.add
        ((((contDiff_loopAverage hγc).differentiable one_ne_zero w.2).hasDerivAt.sub
          (hγ.differentiable one_ne_zero w.2).hasDerivAt).const_smul _)).sub_const _).deriv).symm
  have hF := hasLogShift_of_homotopy (F := fun s u =>
      (AddCircle.toCircle (solidAngle (fun t => g s t - δ u) 0) : ℂ))
    (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp hang))
    (fun s u => by simp only [δ, HopfPair.periodic_verticalCircle u])
    (fun s u => Circle.coe_ne_zero _) (k := 1) (a := 0) ?_ 1
  · convert hF using 2 with u
    rw [funext fun t => loopAverage_sub_const he.ne' hγc (δ u) t]
    simp [g, γ]
  · convert hasLogShift_solidAngle_hopfPair using 2 with u
    rw [solidAngle_eq_sub hγ hγp fun s => HopfPair.horizontalCircle_ne_verticalCircle s u]
    simp [g, γ, δ]

end Canon.GaussIntegral

end
