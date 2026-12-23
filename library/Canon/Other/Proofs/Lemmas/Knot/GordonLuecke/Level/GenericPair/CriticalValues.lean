import Canon.Other.Proofs.Lemmas.Analysis.BirthJet
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.GenericPair.Quadrants
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The values at the critical points of a family

The critical points in space of a family `G` near one of them form a curve when it is
nondegenerate or a birth. Where `∂G/∂t` is not zero the pairs `(t, G)` of the curve lie, at a
nondegenerate point, on a strictly monotone graph with that sign of slope and, at a birth, in one
quadrant of that sign about the pair of the point.

## Main results

* `Canon.BirthJet.exists_graph_of_nondegenerate`
* `Canon.BirthJet.IsBirthJet.exists_quadrant`
-/

noncomputable section

open Set Filter Function Module Metric
open scoped Topology ContDiff

namespace Canon

/-- The zeros of a map to a space of dimension one less form a curve near a zero, parametrised by
a linear function that is injective on the kernel of the derivative there. -/
theorem exists_zero_curve {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : E → F} {q : E} (hK : ContDiffAt ℝ 2 K q) (h0 : K q = 0) (ℓ : E →L[ℝ] ℝ)
    (hℓ : ∀ w, fderiv ℝ K q w = 0 → ℓ w = 0 → w = 0) (hrank : finrank ℝ E = finrank ℝ F + 1) :
    ∃ γ : ℝ → E, γ 0 = q ∧
      (∀ᶠ s in 𝓝 0, ContDiffAt ℝ 2 γ s ∧ K (γ s) = 0 ∧ ℓ (γ s) = ℓ q + s) ∧
      ∀ ε > 0, ∀ᶠ w in 𝓝 q, K w = 0 → ∃ s ∈ Ioo (-ε) ε, γ s = w := by
  set D := fderiv ℝ K q
  have hinj : Injective (D.prod ℓ).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    exact hℓ w (Prod.ext_iff.1 hw).1 (Prod.ext_iff.1 hw).2
  have hdim : finrank ℝ E = finrank ℝ (F × ℝ) := by rw [finrank_prod, finrank_self, hrank]
  set L : E ≃L[ℝ] F × ℝ := (LinearEquiv.ofBijective (D.prod ℓ).toLinearMap
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩)
    |>.toContinuousLinearEquiv
  set Ψ : E → F × ℝ := fun p => (K p, ℓ p - ℓ q)
  have hΨ : ContDiffAt ℝ 2 Ψ q := hK.prodMk (ℓ.contDiff.contDiffAt.sub contDiffAt_const)
  have hd : HasFDerivAt Ψ (L : E →L[ℝ] F × ℝ) q := by
    refine ((hK.differentiableAt (by norm_num)).hasFDerivAt.prodMk
      (ℓ.hasFDerivAt.sub_const (ℓ q))).congr_fderiv ?_
    ext w <;> rfl
  set e := hΨ.toOpenPartialHomeomorph Ψ hd (by norm_num)
  have heq : (e : E → F × ℝ) = Ψ := hΨ.toOpenPartialHomeomorph_coe hd (by norm_num)
  have hq : q ∈ e.source := hΨ.mem_toOpenPartialHomeomorph_source hd (by norm_num)
  have hΨq : Ψ q = (0, 0) := by simp [Ψ, h0]
  set ι : ℝ → F × ℝ := fun s => (0, s)
  have hι : Continuous ι := by fun_prop
  have hιt : ι 0 ∈ e.target := by
    rw [show ι 0 = e q by rw [heq, hΨq]]; exact e.map_source hq
  have hγ0 : e.symm (ι 0) = q := by rw [show ι 0 = e q by rw [heq, hΨq], e.left_inv hq]
  have hsymm : ContDiffAt ℝ 2 e.symm (ι 0) := by
    rw [show ι 0 = Ψ q from hΨq.symm]
    exact hΨ.to_localInverse hd (by norm_num)
  have hγ2 : ContDiffAt ℝ 2 (fun s => e.symm (ι s)) 0 :=
    hsymm.comp 0 (contDiff_const.prodMk contDiff_id).contDiffAt
  refine ⟨fun s => e.symm (ι s), hγ0, ?_, fun ε hε => ?_⟩
  · filter_upwards [hγ2.eventually (by norm_num),
      hι.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hιt)] with s hs hst
    have h1 := congrArg Prod.fst (e.right_inv hst)
    have h2 := congrArg Prod.snd (e.right_inv hst)
    rw [heq] at h1 h2
    exact ⟨hs, h1, sub_eq_iff_eq_add'.1 h2⟩
  · filter_upwards [e.open_source.mem_nhds hq,
      ((ℓ.continuous.sub continuous_const).tendsto' q 0 (sub_self _)).eventually
        (Ioo_mem_nhds (neg_neg_of_pos hε) hε)] with w hw hwε hKw
    refine ⟨ℓ w - ℓ q, hwε, ?_⟩
    rw [show ι (ℓ w - ℓ q) = e w by rw [heq]; exact Prod.ext hKw.symm rfl]
    exact e.left_inv hw

/-- A curve whose slope has the sign `pos` runs on the right of its first point in one quadrant
of that sign. -/
theorem mem_openQuadrantAt_of_hasDerivAt {a b a' l : ℝ → ℝ} {ε : ℝ} {pos right : Bool}
    (ha : ∀ s ∈ Icc 0 ε, HasDerivAt a (a' s) s)
    (hb : ∀ s ∈ Icc 0 ε, HasDerivAt b (l s * a' s) s)
    (hl : ∀ s ∈ Icc 0 ε, bif pos then 0 < l s else l s < 0)
    (ha' : ∀ s ∈ Ioo 0 ε, bif right then 0 < a' s else a' s < 0) {s : ℝ} (hs : s ∈ Ioo 0 ε) :
    (a s, b s) ∈ openQuadrantAt (a 0, b 0) (right, right == pos) := by
  have hca : ContinuousOn a (Icc 0 ε) := fun t ht => (ha t ht).continuousAt.continuousWithinAt
  have hcb : ContinuousOn b (Icc 0 ε) := fun t ht => (hb t ht).continuousAt.continuousWithinAt
  have h0 : (0 : ℝ) ∈ Icc 0 ε := left_mem_Icc.2 (hs.1.trans hs.2).le
  have hs' : s ∈ Icc 0 ε := Ioo_subset_Icc_self hs
  have hint : interior (Icc 0 ε) = Ioo 0 ε := interior_Icc
  cases pos <;> cases right <;>
    simp only [openQuadrantAt, cond_true, cond_false, mem_ofPred, beq_self_eq_true,
      Bool.false_eq_true, Bool.true_eq_false, Bool.beq_eq_decide_eq, decide_false] at hl ha' ⊢
  all_goals refine ⟨?_, ?_⟩
  all_goals first
    | exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 ε) hca
        (fun t ht => (ha t (interior_subset ht)).hasDerivWithinAt)
        (fun t ht => ha' t (hint ▸ ht)) h0 hs' hs.1
    | exact strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 ε) hca
        (fun t ht => (ha t (interior_subset ht)).hasDerivWithinAt)
        (fun t ht => ha' t (hint ▸ ht)) h0 hs' hs.1
    | exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 ε) hcb
        (fun t ht => (hb t (interior_subset ht)).hasDerivWithinAt)
        (fun t ht => by
          have h₁ := hl t (interior_subset ht)
          have h₂ := ha' t (hint ▸ ht)
          nlinarith) h0 hs' hs.1
    | exact strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 ε) hcb
        (fun t ht => (hb t (interior_subset ht)).hasDerivWithinAt)
        (fun t ht => by
          have h₁ := hl t (interior_subset ht)
          have h₂ := ha' t (hint ▸ ht)
          nlinarith) h0 hs' hs.1

namespace BirthJet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set (ℝ × E)}
  {G : ℝ × E → ℝ} {z : ℝ × E}

/-- A derivative splits into the one in time and the one in space. -/
theorem fderiv_apply_eq (G : ℝ × E → ℝ) (z x : ℝ × E) :
    fderiv ℝ G z x = x.1 * timeD G z + spaceD G z x.2 := by
  conv_lhs => rw [show x = x.1 • ((1 : ℝ), (0 : E)) + (0, x.2) by ext <;> simp, map_add, map_smul]
  simp [timeD, spaceD]

/-- The derivative of the differential in space, read at a vector. -/
theorem fderiv_spaceD_apply (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (hz : z ∈ U) (x : ℝ × E)
    (w : E) : fderiv ℝ (spaceD G) z x w = x.1 * timeD (dir w G) z + spaceD (dir w G) z x.2 := by
  have h : DifferentiableAt ℝ (spaceD G) z :=
    ((contDiffOn_spaceD hU hG).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  rw [← fderiv_apply_eq]
  show _ = fderiv ℝ (fun y => spaceD G y w) z x
  simp [fderiv_clm_apply h (differentiableAt_const w)]

/-- The curve of critical points, with the derivatives of the time and the value along it. -/
private theorem exists_critical_curve [FiniteDimensional ℝ E] (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hz : z ∈ U) (h0 : spaceD G z = 0) (ℓ : ℝ × E →L[ℝ] ℝ)
    (hℓ : ∀ x, fderiv ℝ (spaceD G) z x = 0 → ℓ x = 0 → x = 0) :
    ∃ γ : ℝ → ℝ × E, γ 0 = z ∧ ContDiffAt ℝ 2 γ 0 ∧
      fderiv ℝ (spaceD G) z (deriv γ 0) = 0 ∧
      (∀ᶠ s in 𝓝 0, γ s ∈ U ∧ ContDiffAt ℝ 2 γ s ∧ spaceD G (γ s) = 0 ∧ ℓ (γ s) = ℓ z + s ∧
        ℓ (deriv γ s) = 1 ∧ HasDerivAt (fun t => (γ t).1) (deriv γ s).1 s ∧
        HasDerivAt (fun t => G (γ t)) (timeD G (γ s) * (deriv γ s).1) s) ∧
      ∀ ε > 0, ∀ᶠ w in 𝓝 z, spaceD G w = 0 → ∃ s ∈ Ioo (-ε) ε, γ s = w := by
  have hK : ContDiffAt ℝ 2 (spaceD G) z :=
    ((contDiffOn_spaceD hU hG).contDiffAt (hU.mem_nhds hz)).of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨γ, hγ0, hev, hall⟩ := exists_zero_curve hK h0 ℓ hℓ (by
    rw [finrank_prod, finrank_self, ← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E)
      (F' := ℝ)).finrank_eq, finrank_linearMap, finrank_self, mul_one, add_comm])
  have hγ : ContDiffAt ℝ 2 γ 0 := hev.self_of_nhds.1
  refine ⟨γ, hγ0, hγ, ?_, ?_, hall⟩
  · have h1 := (hγ0.symm ▸ (hK.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt
      (0 : ℝ) (hγ.differentiableAt (by norm_num)).hasDerivAt
    rw [hγ0] at h1
    exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : E →L[ℝ] ℝ)).congr_of_eventuallyEq
      (hev.mono fun s hs => hs.2.1))
  · filter_upwards [hev, hev.eventually_nhds,
      hγ.continuousAt.preimage_mem_nhds (hU.mem_nhds (hγ0.symm ▸ hz))] with s hs hs' hsU
    have hd := (hs.1.differentiableAt (by norm_num)).hasDerivAt
    refine ⟨hsU, hs.1, hs.2.1, hs.2.2, (ℓ.hasFDerivAt.comp_hasDerivAt s hd).unique
      (((hasDerivAt_id s).const_add (ℓ z)).congr_of_eventuallyEq (hs'.mono fun t ht => ht.2.2)),
      (hasFDerivAt_fst (p := γ s)).comp_hasDerivAt s hd, ?_⟩
    refine ((differentiableAt_of_mem hU hG hsU).hasFDerivAt.comp_hasDerivAt s hd).congr_deriv ?_
    rw [fderiv_apply_eq, hs.2.1, zero_apply, add_zero, mul_comm]

/-- Near a nondegenerate critical point in space at which `∂G/∂t` is not zero the values at the
critical points lie on a graph over the time with that sign of slope. -/
theorem exists_graph_of_nondegenerate [FiniteDimensional ℝ E] (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hz : z ∈ U) (h0 : spaceD G z = 0)
    (hnd : ∀ v, ¬IsDegenerateJet G z v) (ht : timeD G z ≠ 0) :
    ∃ ψ : ℝ → ℝ, ∃ δ > 0, ψ z.1 = G z ∧ ContinuousOn ψ (closedBall z.1 δ) ∧
      (0 < timeD G z → StrictMonoOn ψ (closedBall z.1 δ)) ∧
      (timeD G z < 0 → StrictAntiOn ψ (closedBall z.1 δ)) ∧
      ∀ᶠ w in 𝓝 z, spaceD G w = 0 → G w = ψ w.1 := by
  obtain ⟨γ, hγ0, hγ, -, hev, hall⟩ := exists_critical_curve hU hG hz h0 (.fst ℝ ℝ E)
    fun x hx hx1 => by
      replace hx1 : x.1 = 0 := hx1
      refine Prod.ext hx1 (by_contra fun hne => hnd x.2 ⟨hne, h0, ?_⟩)
      refine ContinuousLinearMap.ext fun w => ?_
      rw [spaceD_dir_comm hU hG hz]
      simpa [hx1, fderiv_spaceD_apply hU hG hz x w] using DFunLike.congr_fun hx w
  simp only [ContinuousLinearMap.coe_fst'] at hev
  have hc : ContinuousAt (fun s => timeD G (γ s)) 0 := by
    have h : ContinuousAt (timeD G) z :=
      (((hG.fderiv_of_isOpen hU (m := ∞) (by simp)).contDiffAt (hU.mem_nhds hz)).continuousAt
        ).clm_apply continuousAt_const
    exact (hγ0.symm ▸ h).comp hγ.continuousAt
  obtain ⟨δ, hδ, hball⟩ := nhds_basis_closedBall.eventually_iff.1 (hev.and
    ((hc.mul continuousAt_const).eventually_const_lt (show 0 < timeD G (γ 0) * timeD G z by
      rw [hγ0]; exact mul_self_pos.2 ht)))
  have hd : ∀ x ∈ closedBall z.1 δ, HasDerivAt (fun u => G (γ (u - z.1)))
      (timeD G (γ (x - z.1))) x ∧ 0 < timeD G (γ (x - z.1)) * timeD G z := fun x hx => by
    have := hball (x := x - z.1) (by simpa [Real.dist_eq] using hx)
    exact ⟨by simpa [comp_def, this.1.2.2.2.2.1] using
      this.1.2.2.2.2.2.2.comp x ((hasDerivAt_id x).sub_const z.1), this.2⟩
  have hcont : ContinuousOn (fun u => G (γ (u - z.1))) (closedBall z.1 δ) := fun x hx =>
    (hd x hx).1.continuousAt.continuousWithinAt
  refine ⟨fun u => G (γ (u - z.1)), δ, hδ, by simp [hγ0], hcont, fun hpos => ?_, fun hneg => ?_,
    ?_⟩
  · exact strictMonoOn_of_hasDerivWithinAt_pos (convex_closedBall _ _) hcont
      (fun t ht => (hd t (interior_subset ht)).1.hasDerivWithinAt)
      fun t ht => (mul_pos_iff_of_pos_right hpos).1 (hd t (interior_subset ht)).2
  · exact strictAntiOn_of_hasDerivWithinAt_neg (convex_closedBall _ _) hcont
      (fun t ht => (hd t (interior_subset ht)).1.hasDerivWithinAt)
      fun t ht => neg_of_mul_pos_left (hd t (interior_subset ht)).2 hneg.le
  · filter_upwards [hall δ hδ] with w hw hKw
    obtain ⟨s, hs, rfl⟩ := hw hKw
    rw [(hball (x := s)
      (by simpa [Real.dist_eq, abs_le] using And.intro hs.1.le hs.2.le)).1.2.2.2.1,
      add_sub_cancel_left]

/-- Near a birth at which `∂G/∂t` is not zero the pairs of time and value at the critical points
lie in one quadrant with that sign of slope. -/
theorem IsBirthJet.exists_quadrant [FiniteDimensional ℝ E] (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hz : z ∈ U) (hb : IsBirthJet G z) (ht : timeD G z ≠ 0) :
    ∃ k ∈ slopeQuadrants (decide (0 < timeD G z)), ∀ᶠ w in 𝓝 z, spaceD G w = 0 →
      (w.1, G w) = (z.1, G z) ∨ (w.1, G w) ∈ openQuadrantAt (z.1, G z) k := by
  obtain ⟨v, hv⟩ := hb.1
  have hτ : timeD (dir v G) z ≠ 0 := fun h => hb.2 ⟨v, hv, .inr h⟩
  have hcub : dir v (dir v (dir v G)) z ≠ 0 := fun h => hb.2 ⟨v, hv, .inl h⟩
  have hker : ∀ x, fderiv ℝ (spaceD G) z x = 0 → ∃ a : ℝ, x = a • ((0 : ℝ), v) := fun x hx => by
    have h : ∀ w, x.1 * timeD (dir w G) z + spaceD (dir w G) z x.2 = 0 := fun w => by
      rw [← fderiv_spaceD_apply hU hG hz, hx, zero_apply]
    have hx1 : x.1 = 0 := by
      have := h v
      rw [hv.2.2, zero_apply, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_right hτ
    by_cases hx2 : x.2 = 0
    · exact ⟨0, by simpa using Prod.ext_iff.2 ⟨hx1, hx2⟩⟩
    obtain ⟨a, ha⟩ := hb.eq_smul hU hG hz hv ⟨hx2, hv.2.1, ContinuousLinearMap.ext fun w => by
      rw [spaceD_dir_comm hU hG hz, zero_apply]; simpa [hx1] using h w⟩
    exact ⟨a, Prod.ext (by simpa using hx1) (by simpa using ha)⟩
  obtain ⟨ρ, hρ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hv.1
  obtain ⟨γ, hγ0, hγ, hγker, hev, hall⟩ := exists_critical_curve hU hG hz hv.2.1
    (ρ.comp (.snd ℝ ℝ E)) fun x hx hl => by
      obtain ⟨a, rfl⟩ := hker x hx
      obtain rfl : a = 0 := by simpa [hρ] using hl
      exact zero_smul _ _
  have hc : deriv γ 0 = ((0 : ℝ), v) := by
    obtain ⟨a, ha⟩ := hker _ hγker
    obtain rfl : a = 1 := by simpa [ha, hρ] using hev.self_of_nhds.2.2.2.2.1
    rw [ha, one_smul]
  set S := dir v G
  have hS : ContDiffOn ℝ ∞ S U := contDiffOn_dir hU hG v
  have hγ' : ContDiffAt ℝ 1 (deriv γ) 0 :=
    (hγ.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  set γ₂ := deriv (deriv γ) 0
  have hγ₂ : HasDerivAt (deriv γ) γ₂ 0 := (hγ'.differentiableAt (by norm_num)).hasDerivAt
  -- the time turns back
  have ha₂ : γ₂.1 ≠ 0 := by
    have hzero : ∀ᶠ s in 𝓝 0, fderiv ℝ S (γ s) (deriv γ s) = 0 := by
      filter_upwards [hev, hev.eventually_nhds] with s hs hs'
      exact ((differentiableAt_of_mem hU hS hs.1).hasFDerivAt.comp_hasDerivAt s
        (hs.2.1.differentiableAt (by norm_num)).hasDerivAt).unique
          ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
            (hs'.mono fun t ht => by simp [S, dir, ht.2.2.1]))
    have hDS : HasFDerivAt (fderiv ℝ S) (fderiv ℝ (fderiv ℝ S) z) z :=
      (((hS.fderiv_of_isOpen hU (m := ∞) (by simp)).contDiffAt (hU.mem_nhds hz)).differentiableAt
        (by simp)).hasFDerivAt
    have h2 := ((hγ0.symm ▸ hDS).comp_hasDerivAt (0 : ℝ)
      (hγ.differentiableAt (by norm_num)).hasDerivAt).clm_apply hγ₂
    have h3 := h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)
    have h4 : fderiv ℝ (fderiv ℝ S) z (0, v) (0, v) = dir v (dir v S) z := by
      show _ = fderiv ℝ (fun y => fderiv ℝ S y (0, v)) z (0, v)
      simp [fderiv_clm_apply hDS.differentiableAt (differentiableAt_const _)]
    simp only [comp_apply, hγ0, hc, h4, fderiv_apply_eq S z γ₂] at h3
    rw [show spaceD S z = 0 from hv.2.2, zero_apply, add_zero] at h3
    intro h
    rw [h, zero_mul, add_zero] at h3
    exact hcub h3
  set r := decide (0 < γ₂.1) with hr
  set pos := decide (0 < timeD G z) with hpos
  refine ⟨(r, r == pos), by cases r <;> simp [slopeQuadrants], ?_⟩
  have hside : ∀ᶠ s in 𝓝 (0 : ℝ), (0 < s → bif r then 0 < (deriv γ s).1 else (deriv γ s).1 < 0) ∧
      (s < 0 → bif r then 0 < -(deriv γ s).1 else -(deriv γ s).1 < 0) := by
    have hlin := (hasFDerivAt_fst.comp_hasDerivAt (0 : ℝ) hγ₂).isLittleO
    filter_upwards [hlin.def (half_pos (abs_pos.2 ha₂))] with s hs
    simp only [comp_apply, ContinuousLinearMap.coe_fst', sub_zero, smul_eq_mul,
      Real.norm_eq_abs, hc] at hs
    rw [abs_le] at hs
    rcases lt_or_gt_of_ne ha₂ with hlt | hgt
    · simp only [hr, not_lt.2 hlt.le, decide_false, cond_false]
      rw [abs_of_neg hlt] at hs
      refine ⟨fun hp => ?_, fun hp => ?_⟩
      · rw [abs_of_pos hp] at hs; nlinarith
      · rw [abs_of_neg hp] at hs; nlinarith
    · simp only [hr, hgt, decide_true, cond_true]
      rw [abs_of_pos hgt] at hs
      refine ⟨fun hp => ?_, fun hp => ?_⟩
      · rw [abs_of_pos hp] at hs; nlinarith
      · rw [abs_of_neg hp] at hs; nlinarith
  have hsl : ∀ᶠ s in 𝓝 0, bif pos then 0 < timeD G (γ s) else timeD G (γ s) < 0 := by
    have h : ContinuousAt (timeD G) z :=
      (((hG.fderiv_of_isOpen hU (m := ∞) (by simp)).contDiffAt (hU.mem_nhds hz)).continuousAt
        ).clm_apply continuousAt_const
    have hc' : ContinuousAt (fun s => timeD G (γ s)) 0 := (hγ0.symm ▸ h).comp hγ.continuousAt
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · simpa [hpos, not_lt.2 hlt.le] using
        hc'.eventually_lt continuousAt_const (by simpa [hγ0] using hlt)
    · simpa [hpos, hgt] using
        continuousAt_const.eventually_lt hc' (by simpa [hγ0] using hgt)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hev.and hsl).and hside)
  have hmem : ∀ s ∈ Icc 0 (ε / 2), s ∈ ball (0 : ℝ) ε ∧ -s ∈ ball (0 : ℝ) ε := fun s hs => by
    simp only [mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_nonneg hs.1, and_self]
    linarith [hs.2]
  filter_upwards [hall (ε / 2) (half_pos hε)] with w hw hKw
  obtain ⟨s, hs, rfl⟩ := hw hKw
  rcases lt_trichotomy s 0 with hneg | rfl | hposs
  · refine .inr ?_
    have := mem_openQuadrantAt_of_hasDerivAt (a := fun t => (γ (-t)).1) (b := fun t => G (γ (-t)))
      (a' := fun t => -(deriv γ (-t)).1) (l := fun t => timeD G (γ (-t)))
      (ε := ε / 2) (pos := pos) (right := r) (s := -s)
      (fun t ht => by
        simpa [comp_def] using
          ((hball _ (hmem t ht).2).1.1.2.2.2.2.2.1).comp t (hasDerivAt_neg t))
      (fun t ht => by
        simpa [comp_def] using
          ((hball _ (hmem t ht).2).1.1.2.2.2.2.2.2).comp t (hasDerivAt_neg t))
      (fun t ht => (hball _ (hmem t ht).2).1.2)
      (fun t ht => (hball _ (hmem t (Ioo_subset_Icc_self ht)).2).2.2 (neg_neg_of_pos ht.1))
      ⟨neg_pos.2 hneg, by linarith [hs.1]⟩
    simpa [hγ0] using this
  · exact .inl (by rw [hγ0])
  · refine .inr ?_
    have := mem_openQuadrantAt_of_hasDerivAt (a := fun t => (γ t).1) (b := fun t => G (γ t))
      (a' := fun t => (deriv γ t).1) (l := fun t => timeD G (γ t))
      (ε := ε / 2) (pos := pos) (right := r) (s := s)
      (fun t ht => (hball _ (hmem t ht).1).1.1.2.2.2.2.2.1)
      (fun t ht => (hball _ (hmem t ht).1).1.1.2.2.2.2.2.2)
      (fun t ht => (hball _ (hmem t ht).1).1.2)
      (fun t ht => (hball _ (hmem t (Ioo_subset_Icc_self ht)).1).2.1 ht.1) ⟨hposs, hs.2⟩
    simpa [hγ0] using this

end BirthJet

end Canon

end
