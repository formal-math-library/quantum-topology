/-
Homology classes of closed curves with one image.
-/
import Canon.Lemmas.SingularHomology.HomotopicChainMap
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The homology class of a closed curve depends on its image and direction only

Two periodic curves in a Hausdorff space that run once round the same image differ by a monotone
change of the parameter.  On a three-manifold with a one-form that is positive on the velocities
of both, the change is increasing, and the two curves have the same class in homology.

## Main results

* `Manifold3.exists_reparametrisation`
* `Manifold3.cycleClass_eq_of_range_eq`
-/

open AlgebraicTopology Filter Set
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Manifold3

/-- Two periodic curves that run once round one image differ by a monotone change of the
parameter, which is compatible with the periods. -/
theorem exists_reparametrisation {X : Type*} [TopologicalSpace X] [T2Space X] {γ δ : ℝ → X}
    {S T : ℝ} (hT : 0 < T) (hS : 0 < S) (hγ : Continuous γ) (hδ : Continuous δ)
    (hγT : Function.Periodic γ T) (hδS : Function.Periodic δ S) (hγi : InjOn γ (Ico 0 T))
    (hδi : InjOn δ (Ico 0 S)) (hr : range γ = range δ) :
    ∃ h : ℝ → ℝ, Continuous h ∧ (∀ t, δ t = γ (h t)) ∧
      (StrictAnti h ∨ StrictMono h ∧ ∀ t, h (t + S) = h t + T) := by
  have hinj : ∀ {γ : ℝ → X} {T : ℝ}, 0 < T → Function.Periodic γ T → InjOn γ (Ico 0 T) →
      ∀ {a b : ℝ}, γ a = γ b → ∃ n : ℤ, b = a + n • T := fun {γ T} hT hγT hγi a b h => by
    have e : toIcoMod hT 0 a = toIcoMod hT 0 b :=
      hγi (by simpa using toIcoMod_mem_Ico hT 0 a) (by simpa using toIcoMod_mem_Ico hT 0 b) (by
        rw [toIcoMod, toIcoMod, hγT.sub_zsmul_eq, hγT.sub_zsmul_eq, h])
    refine ⟨toIcoDiv hT 0 b - toIcoDiv hT 0 a, ?_⟩
    have h1 := toIcoMod_add_toIcoDiv_zsmul hT 0 a
    have h2 := toIcoMod_add_toIcoDiv_zsmul hT 0 b
    rw [sub_zsmul]
    linarith
  have := Fact.mk hT
  have hL : Topology.IsClosedEmbedding (hγT.lift : AddCircle T → X) := by
    refine Continuous.isClosedEmbedding (continuous_quot_lift _ hγ) fun x y h => ?_
    induction x using QuotientAddGroup.induction_on with | _ a
    induction y using QuotientAddGroup.induction_on with | _ b
    obtain ⟨n, rfl⟩ := hinj hT hγT hγi (a := a) (b := b) h
    simp
  have hmem : ∀ t, δ t ∈ range (hγT.lift : AddCircle T → X) := fun t => by
    obtain ⟨s, hs⟩ : δ t ∈ range γ := hr ▸ mem_range_self t
    exact ⟨s, hs⟩
  let k : C(ℝ, AddCircle T) :=
    ⟨fun t => hL.isEmbedding.toHomeomorph.symm ⟨δ t, hmem t⟩,
      hL.isEmbedding.toHomeomorph.symm.continuous.comp (hδ.subtype_mk hmem)⟩
  have hk : ∀ t, hγT.lift (k t) = δ t := fun t =>
    congrArg Subtype.val (hL.isEmbedding.toHomeomorph.apply_symm_apply ⟨δ t, hmem t⟩)
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (k 0)
  have hcov : IsCoveringMap ((↑) : ℝ → AddCircle T) := AddCircle.isCoveringMap_coe T
  obtain ⟨h, ⟨-, hh⟩, -⟩ := hcov.existsUnique_continuousMap_lifts k 0 c hc
  have hh' : ∀ t, ((h t : ℝ) : AddCircle T) = k t := fun t => congrFun hh t
  have hδh : ∀ t, δ t = γ (h t) := fun t => by rw [← hk, ← hh']; rfl
  obtain ⟨n, hn⟩ := hinj hT hγT hγi (a := h 0) (b := h S) (by
    rw [← hδh, ← hδh, ← hδS 0, zero_add])
  have hn' : ∀ t, h (t + S) = h t + n • T := fun t => by
    refine congrFun (hcov.eq_of_comp_eq
      (g₁ := fun t => h (t + S)) (g₂ := fun t => h t + n • T)
      (h.continuous.comp (continuous_add_const S)) (h.continuous.add continuous_const) ?_ 0
      (by simpa using hn)) t
    funext t
    show ((h (t + S) : ℝ) : AddCircle T) = ((h t + n • T : ℝ) : AddCircle T)
    refine hL.injective ?_
    rw [hh', hk, hδS, ← hk, ← hh']
    simp
  -- no value is taken twice inside one period
  have hval : ∀ {a b : ℝ}, a ∈ Ico 0 S → b ∈ Ico 0 S → ∀ m : ℤ, h a = h b + m • T → a = b :=
    fun {a b} ha hb m e => hδi ha hb (by rw [hδh, hδh, e, hγT.zsmul m])
  have hne : n ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hn
    have hS2 : S / 2 ∈ Ico 0 S := ⟨by linarith, by linarith⟩
    have h0 : (0 : ℝ) ∈ Ico 0 S := ⟨le_rfl, hS⟩
    have key : ∀ g : ℝ → ℝ, Continuous g → g S = g 0 → g 0 < g (S / 2) →
        ∃ a ∈ Ico 0 S, ∃ b ∈ Ico 0 S, a ≠ b ∧ g a = g b := fun g hg e hlt => by
      obtain ⟨v, hv⟩ := exists_between hlt
      obtain ⟨a, ha, rfl⟩ := intermediate_value_Ioo (by linarith : (0 : ℝ) ≤ S / 2)
        hg.continuousOn hv
      obtain ⟨b, hb, hab⟩ := intermediate_value_Ioo' (by linarith : S / 2 ≤ S)
        hg.continuousOn (e.symm ▸ hv)
      exact ⟨a, ⟨ha.1.le, by linarith [ha.2]⟩, b, ⟨by linarith [hb.1], hb.2⟩,
        by linarith [ha.2, hb.1] |> ne_of_lt, hab.symm⟩
    rcases lt_trichotomy (h 0) (h (S / 2)) with hlt | heq | hlt
    · obtain ⟨a, ha, b, hb, hab, e⟩ := key h h.continuous hn hlt
      exact hab (hval ha hb 0 (by simpa using e))
    · exact absurd (hval h0 hS2 0 (by simpa using heq)) (by linarith)
    · obtain ⟨a, ha, b, hb, hab, e⟩ := key (fun t => -h t) h.continuous.neg (by simp [hn])
        (neg_lt_neg hlt)
      exact hab (hval ha hb 0 (by simpa using e))
  have hzs : ∀ (m : ℤ) t, h (t + m • S) = h t + m * n * T := fun m t => by
    have hp : Function.Periodic (fun t => h t - n * T / S * t) S := fun t => by
      show h (t + S) - _ = _
      rw [hn', zsmul_eq_mul]
      field_simp
      ring
    have e : (n : ℝ) * T / S * (m * S) = m * n * T := by field_simp
    have := hp.zsmul m t
    simp only [zsmul_eq_mul] at this ⊢
    linear_combination this + e
  have hinj' : Function.Injective h := fun a b e => by
    obtain ⟨m, rfl⟩ := hinj hS hδS hδi (a := a) (b := b) (by rw [hδh, hδh, e])
    rw [hzs, eq_comm, add_eq_left, mul_eq_zero, mul_eq_zero, Int.cast_eq_zero, Int.cast_eq_zero]
      at e
    rw [(e.resolve_right hT.ne').resolve_right hne, zero_smul, add_zero]
  refine ⟨h, h.continuous, hδh, (h.continuous.strictMono_of_inj hinj').symm.imp_right fun hm =>
    ⟨hm, fun t => ?_⟩⟩
  have hpos : 0 < n • T := by
    have := hm hS
    linarith
  have hn1 : n = 1 := by
    have h1 : 0 < n := by
      by_contra h1
      exact absurd hpos (not_lt.2 (by
        rw [zsmul_eq_mul]
        exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast not_lt.1 h1) hT.le))
    by_contra h2
    have h3 : (2 : ℝ) ≤ n := by exact_mod_cast (show (2 : ℤ) ≤ n by omega)
    obtain ⟨a, ha, e⟩ := intermediate_value_Ioo hS.le h.continuous.continuousOn
      (show h 0 + T ∈ Ioo (h 0) (h S) from ⟨by linarith, by
        rw [hn, zsmul_eq_mul]; nlinarith⟩)
    exact ha.1.ne' (hval ⟨ha.1.le, ha.2⟩ ⟨le_rfl, hS⟩ 1 (by simpa using e))
  rw [hn', hn1, one_smul]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- Along a curve on whose velocity a one-form is positive, the form of the position in a chart
grows. -/
theorem eventually_pos_mul_sub {γ : ℝ → M} {s : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ s)
    (hα : 0 < α (γ s) fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s (1 : ℝ)) {x : M} (hx : x = γ s) :
    ∀ᶠ t in 𝓝[≠] s, 0 < (t - s)⁻¹ * (α x (fun _ => extChartAt (𝓡 3) x (γ t)) -
      α x fun _ => extChartAt (𝓡 3) x (γ s)) := by
  subst hx
  have h : HasDerivAt (fun t => (ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)).symm
      (α (γ s)) (extChartAt (𝓡 3) (γ s) (γ t)))
      (α (γ s) fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s (1 : ℝ)) s := by
    have := hγ.hasMFDerivAt.2
    simp only [mfld_simps] at this
    exact ((ContinuousLinearMap.hasFDerivAt _).comp (f := fun t => extChartAt (𝓡 3) (γ s) (γ t)) s
      (hasFDerivWithinAt_univ.1 this)).hasDerivAt
  have := (hasDerivAt_iff_tendsto_slope.1 h).eventually (lt_mem_nhds hα)
  exact this

/-- Two closed curves that run once round one image, in the direction in which a one-form is
positive, have the same class in homology. -/
theorem cycleClass_eq_of_range_eq [T2Space M] {γ δ : ℝ → M} {S T : ℝ} (hT : 0 < T) (hS : 0 < S)
    (hγ : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 3) γ) (hδ : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 3) δ)
    (hγα : ∀ t, 0 < α (γ t) fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ))
    (hδα : ∀ t, 0 < α (δ t) fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) δ t (1 : ℝ))
    (hγT : Function.Periodic γ T) (hδS : Function.Periodic δ S) (hγi : InjOn γ (Ico 0 T))
    (hδi : InjOn δ (Ico 0 S)) (hr : range γ = range δ) {σ τ : C(stdSimplex ℝ (Fin 2), M)}
    (hσ : ∀ s, σ s = γ (T * (s : Fin 2 → ℝ) 1)) (hτ : ∀ s, τ s = δ (S * (s : Fin 2 → ℝ) 1)) :
    cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 σ) =
      cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 τ) := by
  obtain ⟨h, hc, hh, hm⟩ :=
    exists_reparametrisation hT hS hγ.continuous hδ.continuous hγT hδS hγi hδi hr
  have hm' : ∀ t, h (t + S) = h t + T := by
    refine (hm.resolve_left fun ha => ?_).2
    have h1 := eventually_pos_mul_sub (hγ (h 0)) (hγα (h 0)) rfl
    have h2 := eventually_pos_mul_sub (hδ 0) (hδα 0) (x := γ (h 0)) (hh 0).symm
    have h3 : Tendsto h (𝓝[>] 0) (𝓝[≠] h 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun t ht => (ha ht).ne)
    obtain ⟨t, ⟨ht1, ht2⟩, ht : 0 < t⟩ := (((h3.eventually h1).and
      (h2.filter_mono (nhdsWithin_mono _ fun t (ht : 0 < t) => ht.ne'))).and
      eventually_mem_nhdsWithin).exists
    rw [hh, hh] at ht2
    have h4 : (h t - h 0)⁻¹ < 0 := inv_lt_zero.2 (sub_neg.2 (ha ht))
    have h5 : 0 < (t - 0)⁻¹ := inv_pos.2 (by simpa using ht)
    exact ((pos_iff_pos_of_mul_pos ht2).1 h5).not_gt ((neg_iff_neg_of_mul_pos ht1).1 h4)
  have hd : Function.Periodic (fun t => h t - t * (S⁻¹ * T)) S := fun t => by
    show h (t + S) - _ = _
    rw [hm']
    field_simp
    ring
  have hdc : Continuous (hd.lift : AddCircle S → ℝ) := continuous_quot_lift _ (by fun_prop)
  have hLc : Continuous (hγT.lift : AddCircle T → M) := continuous_quot_lift _ hγ.continuous
  let a := AddCircle.homeomorphAddCircle S T hS.ne' hT.ne'
  let f : C(ULift.{u} (AddCircle S), M) :=
    ⟨fun z => hγT.lift (a z.down), hLc.comp (a.continuous.comp continuous_uliftDown)⟩
  let g : C(ULift.{u} (AddCircle S), M) :=
    ⟨fun z => hγT.lift (a z.down + (hd.lift z.down : ℝ)), hLc.comp
      ((a.continuous.comp continuous_uliftDown).add
        ((AddCircle.continuous_mk' T).comp (hdc.comp continuous_uliftDown)))⟩
  have hfg : f.Homotopic g := ⟨{
    toFun := fun p => hγT.lift (a p.2.down + ((p.1 * hd.lift p.2.down : ℝ) : AddCircle T))
    continuous_toFun := hLc.comp
      ((a.continuous.comp (continuous_uliftDown.comp continuous_snd)).add
        ((AddCircle.continuous_mk' T).comp ((continuous_subtype_val.comp continuous_fst).mul
          (hdc.comp (continuous_uliftDown.comp continuous_snd)))))
    map_zero_left := fun z => by simp [f]
    map_one_left := fun z => by simp [g] }⟩
  let ι : C(stdSimplex ℝ (Fin 2), ULift.{u} (AddCircle S)) :=
    ⟨fun x => ⟨((S * (x : Fin 2 → ℝ) 1 : ℝ) : AddCircle S)⟩, continuous_uliftUp.comp
      ((AddCircle.continuous_mk' _).comp
        (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)))⟩
  have e1 : σ = f.comp ι := ContinuousMap.ext fun x => (hσ x).trans (by
    show _ = γ (S * (x : Fin 2 → ℝ) 1 * (S⁻¹ * T))
    congr 1
    field_simp)
  have e2 : τ = g.comp ι := ContinuousMap.ext fun x => by
    rw [hτ, hh]
    show _ = γ (S * (x : Fin 2 → ℝ) 1 * (S⁻¹ * T) +
      (h (S * (x : Fin 2 → ℝ) 1) - S * (x : Fin 2 → ℝ) 1 * (S⁻¹ * T)))
    rw [add_sub_cancel]
  rw [e1, e2]
  refine cycleClass_ofSimplex_comp_eq_of_homotopic ℤ hfg 1 ι ?_
  have e3 : ι.comp (stdFace 0) = ι.comp (stdFace 1) := ContinuousMap.ext fun x => by
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, stdFace_zero_apply, stdFace_zero_apply]
    show ULift.up ((S * _ : ℝ) : AddCircle S) = ULift.up ((S * _ : ℝ) : AddCircle S)
    simp
  rw [isCycle_succ_iff, singularChainComplexB.d_ofSimplex, Fin.sum_univ_two, e3]
  simp

end Manifold3
