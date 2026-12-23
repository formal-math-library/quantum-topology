import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Flows with prescribed speeds

A convex condition on tangent vectors that can be met near each point of a compact set is met by a
field of compact support near the set, and so by a flow. When the condition fixes the speed of a
function, the function is linear along the orbits near the set; orbits of short times from a level
then form a product.

## Main results

* `Canon.exists_flow_mem_of_local`: the flow.
* `Canon.IsFlowOf.apply_eq_add_mul`: a function of constant speed along an orbit.
* `Canon.isOpenEmbedding_flowProduct`: short orbits from a level form a product.
* `Canon.exists_speed_bound`: a smooth family of functions of a number is uniformly Lipschitz.
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- Where the differential of a map smooth on an open set to a finite dimensional space is onto,
it is onto nearby. -/
theorem eventually_surjective_mfderiv_of_contMDiffOn {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : Set N} (hW : IsOpen W) {G : N → V}
    (hG : ContMDiffOn (𝓡 3) 𝓘(ℝ, V) ∞ G W) {x : N} (hxW : x ∈ W)
    (hx : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G x)) :
    ∀ᶠ y in 𝓝 x, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G y) := by
  obtain ⟨b, -⟩ : ∃ _ : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V, True :=
    ⟨Module.finBasis ℝ V, trivial⟩
  choose U Y hU hxU _ _ hY using fun i => exists_local_field_mfderiv_eq hW hG hxW hx (b i)
  filter_upwards [eventually_all.2 fun i => (hU i).mem_nhds (hxU i)] with y hy w
  set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] V := mfderiv (𝓡 3) 𝓘(ℝ, V) G y
  have h : LinearMap.range D.toLinearMap = ⊤ := top_unique <| b.span_eq.ge.trans <|
    Submodule.span_le.2 <| range_subset_iff.2 fun i => ⟨Y i y, hY i y (hy i)⟩
  exact LinearMap.range_eq_top.1 h w

/-- Where the differential of a smooth map to a finite dimensional space is onto, it is onto
nearby. -/
theorem eventually_surjective_mfderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {G : N → V} (hG : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ G) {x : N}
    (hx : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G x)) :
    ∀ᶠ y in 𝓝 x, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G y) :=
  eventually_surjective_mfderiv_of_contMDiffOn isOpen_univ hG.contMDiffOn (mem_univ x) hx

variable [T2Space N] [SigmaCompactSpace N]

/-- A convex condition on tangent vectors that can be met smoothly near each point of a compact
set is met by the field of a flow near the set. -/
theorem exists_flow_mem_of_local {C : Set N} (hC : IsCompact C)
    (Q : (y : N) → Set (TangentSpace (𝓡 3) y)) (hQ : ∀ y, Convex ℝ (Q y))
    (hloc : ∀ x ∈ C, ∃ (U : Set N) (Y : (y : N) → TangentSpace (𝓡 3) y), IsOpen U ∧ x ∈ U ∧
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle (𝓡 3) N)) U ∧
      ∀ y ∈ U, Y y ∈ Q y) :
    ∃ (Φ : ℝ → N → N) (X : N → EuclideanSpace ℝ (Fin 3)) (V : Set N), IsFlowOf Φ X ∧ IsOpen V ∧
      C ⊆ V ∧ ∀ y ∈ V, X y ∈ Q y := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  choose! U Y hU hxU hY hYQ using hloc
  obtain ⟨L, hL, hCL, hLU⟩ := exists_compact_between hC
    (isOpen_biUnion hU : IsOpen (⋃ x ∈ C, U x)) fun x hx => mem_biUnion hx (hxU x hx)
  set t : (y : N) → Set (TangentSpace (𝓡 3) y) := fun y => {v | y ∈ L → v ∈ Q y}
  have ht : ∀ y, Convex ℝ (t y) := fun y => by
    by_cases hy : y ∈ L
    · rw [show t y = Q y from Set.ext fun v => ⟨fun h => h hy, fun h _ => h⟩]
      exact hQ y
    · rw [show t y = univ from eq_univ_of_forall fun v h => absurd h hy]
      exact convex_univ
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) (𝓡 3)
    (F_fiber := EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3) : N → Type _) t ht fun x₀ => by
    by_cases hx₀ : x₀ ∈ L
    · obtain ⟨x, hx, hx₀U⟩ := mem_iUnion₂.1 (hLU hx₀)
      exact ⟨U x, (hU x hx).mem_nhds hx₀U, Y x, hY x hx, fun y hy _ => hYQ x hx y hy⟩
    · exact ⟨Lᶜ, hL.isClosed.isOpen_compl.mem_nhds hx₀, fun _ => 0,
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) : N → Type _)).contMDiffOn,
        fun y hy h => absurd h hy⟩
  obtain ⟨w, hw1, hw0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3) (n := ⊤)
    hC.isClosed hCL
  set X : N → EuclideanSpace ℝ (Fin 3) := fun y => (w y • s y : TangentSpace (𝓡 3) y)
  have hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y ↦ (⟨y,
      (show TangentSpace (𝓡 3) y from X y)⟩ : TangentBundle (𝓡 3) N)) :=
    w.contMDiff.smul_section s.contMDiff
  have hX0 : ∀ y ∉ L, X y = 0 := fun y hy =>
    show (w y • s y : TangentSpace (𝓡 3) y) = 0 by rw [hw0 y hy, zero_smul]
  obtain ⟨Φ, h0, hadd, hint, -⟩ := exists_flow_of_eq_zero hX hL hX0
  obtain ⟨W, hW, hCW, hW1⟩ := eventually_nhdsSet_iff_exists.1 hw1
  refine ⟨Φ, X, W ∩ interior L, ⟨contMDiff_flow_of_eq_zero hX h0 hint hL hX0, h0, hadd, hint⟩,
    hW.inter isOpen_interior, subset_inter hCW hCL, fun y hy => ?_⟩
  show (w y • s y : TangentSpace (𝓡 3) y) ∈ Q y
  rw [hW1 y hy.1, one_smul]
  exact hs y (interior_subset hy.2)

variable {Φ : ℝ → N → N} {X : N → EuclideanSpace ℝ (Fin 3)}

omit [T2Space N] [SigmaCompactSpace N] in
/-- A function which rises at constant speed along a piece of an orbit is linear there. -/
theorem IsFlowOf.apply_eq_add_mul (hΦ : IsFlowOf Φ X) {f : N → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {c τ : ℝ} {x : N}
    (hX : ∀ r ∈ uIcc 0 τ, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (Φ r x) (X (Φ r x)) = c) :
    f (Φ τ x) = f x + c * τ := by
  have hd : ∀ r ∈ uIcc 0 τ,
      HasDerivWithinAt (fun r => f (Φ r x) - c * r) 0 (uIcc 0 τ) r := fun r hr => by
    have h1 := ((hf (Φ r x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp r
      (hΦ.isIntegralCurve x r)
    let L : ℝ →L[ℝ] ℝ := (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (Φ r x)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (Φ r x)))
    have h3 : L 1 = c :=
      (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (Φ r x)) (one_smul ℝ (X (Φ r x)))).trans (hX r hr)
    have h4 : HasFDerivAt (fun r => f (Φ r x)) L r := h1.hasFDerivAt
    simpa [h3] using (h4.hasDerivAt.fun_sub ((hasDerivAt_id' r).const_mul c)).hasDerivWithinAt
  have := (convex_uIcc 0 τ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (fun r _ => by simp) left_mem_uIcc right_mem_uIcc
  simp only [zero_mul, norm_le_zero_iff, hΦ.map_zero, mul_zero, sub_zero, sub_eq_zero] at this
  linarith

omit [T2Space N] [SigmaCompactSpace N] in
/-- The orbits of times less than `d` from a level form a product in a subset which they sweep out
up to an open set, if the function raised from the level is the time. -/
theorem isOpenEmbedding_flowProduct (hΦ : IsFlowOf Φ X) {f : N → ℝ} (hf : Continuous f)
    {S T O : Set N} (hO : IsOpen O) {d : ℝ} (hd : 0 < d)
    (hmove : ∀ x ∈ S, ∀ τ, |τ| < d → Φ τ x ∈ T ∩ O ∧ f (Φ τ x) = τ)
    (hback : ∀ z ∈ T ∩ O, |f z| < d ∧ Φ (-f z) z ∈ S) :
    ∃ c : S × Ioo (-1 : ℝ) 1 → T, IsOpenEmbedding c ∧ range c = Subtype.val ⁻¹' O ∧
      ∀ p, (c p).1 = Φ (d * p.2) p.1 := by
  have hc := hΦ.contMDiff.continuous
  have ht : ∀ t : Ioo (-1 : ℝ) 1, |d * (t : ℝ)| < d := fun t => by
    rw [abs_mul, abs_of_pos hd]
    exact mul_lt_of_lt_one_right hd (abs_lt.2 t.2)
  let O' : Set T := Subtype.val ⁻¹' O
  let e : S × Ioo (-1 : ℝ) 1 ≃ₜ O' :=
    { toFun := fun p => ⟨⟨Φ (d * p.2) p.1, (hmove _ p.1.2 _ (ht p.2)).1.1⟩,
        (hmove _ p.1.2 _ (ht p.2)).1.2⟩
      invFun := fun z => (⟨Φ (-f z.1.1) z.1.1, (hback _ ⟨z.1.2, z.2⟩).2⟩,
        ⟨f z.1.1 / d, abs_lt.1 <| by
          rw [abs_div, abs_of_pos hd, div_lt_one hd]
          exact (hback _ ⟨z.1.2, z.2⟩).1⟩)
      left_inv := fun p => by
        have h := (hmove _ p.1.2 _ (ht p.2)).2
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · show Φ (-f (Φ (d * p.2) p.1)) (Φ (d * p.2) p.1) = p.1
          rw [h, ← hΦ.map_add, neg_add_cancel, hΦ.map_zero]
        · show f (Φ (d * p.2) p.1) / d = p.2
          rw [h, mul_div_cancel_left₀ _ hd.ne']
      right_inv := fun z => Subtype.ext <| Subtype.ext <| by
        show Φ (d * (f z.1.1 / d)) (Φ (-f z.1.1) z.1.1) = z.1.1
        rw [mul_div_cancel₀ _ hd.ne', ← hΦ.map_add, add_neg_cancel, hΦ.map_zero]
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact hc.comp (f := fun p : S × Ioo (-1 : ℝ) 1 => ((d * p.2.1 : ℝ), p.1.1)) (by fun_prop)
      continuous_invFun := by
        refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
        · exact hc.comp (f := fun z : O' => (-f z.1.1, z.1.1)) (by fun_prop)
        · fun_prop }
  refine ⟨fun p => (e p).1,
    (hO.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding, ?_,
    fun _ => rfl⟩
  rw [range_comp', e.surjective.range_eq, image_univ, Subtype.range_coe]

omit [T2Space N] [SigmaCompactSpace N] in
/-- The derivative in the middle variable of a smooth family of functions of a number is
continuous in all of them. -/
theorem continuous_deriv_slice {F : ℝ → ℝ → N → ℝ}
    (hF : ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × N => F p.1.1 p.1.2 p.2) :
    Continuous fun q : (ℝ × ℝ) × N => deriv (fun s => F q.1.1 s q.2) q.1.2 :=
  continuous_iff_continuousAt.2 fun q => by
    set φ := extChartAt (𝓡 3) q.2
    set G : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) → ℝ := fun p => F p.1.1 p.1.2 (φ.symm p.2)
    set T : Set ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 3)) := univ ×ˢ φ.target
    have hT : IsOpen T := isOpen_univ.prod (isOpen_extChartAt_target q.2)
    have hG : ContDiffOn ℝ ∞ G T := by
      have h1 : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3))
          ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡 3)) ∞ (fun p => (p.1, φ.symm p.2)) T := by
        refine ContMDiffOn.prodMk ?_ ?_
        · refine ContMDiff.contMDiffOn (ContMDiff.prodMk ?_ ?_)
          · exact contDiff_fst.fst.contMDiff
          · exact contDiff_fst.snd.contMDiff
        · exact (contMDiffOn_extChartAt_symm q.2).comp
            (contDiff_snd (𝕜 := ℝ) (E := ℝ × ℝ)
              (F := EuclideanSpace ℝ (Fin 3))).contMDiff.contMDiffOn fun p hp => hp.2
      exact (hF.comp_contMDiffOn h1).contDiffOn
    set e : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) := ((0, 1), 0)
    have hqs : q.2 ∈ φ.source := mem_extChartAt_source q.2
    have hpair : ContinuousAt (fun r : (ℝ × ℝ) × N => (r.1, φ r.2)) q :=
      continuousAt_fst.prodMk ((continuousAt_extChartAt q.2).comp continuousAt_snd)
    have hc : ContinuousAt
        (fun r : (ℝ × ℝ) × N => fderiv ℝ G (r.1, φ r.2) e) q := by
      refine ContinuousAt.clm_apply (ContinuousAt.comp ?_ hpair) continuousAt_const
      exact (hG.continuousOn_fderiv_of_isOpen hT (by simp)).continuousAt
        (hT.mem_nhds ⟨mem_univ _, φ.map_source hqs⟩)
    refine hc.congr ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓡 3) q.2).mem_nhds hqs)] with r hr
    have hd := (((hG.contDiffAt (hT.mem_nhds (x := (r.1, φ r.2))
      ⟨mem_univ _, φ.map_source hr⟩)).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt
        r.1.2 (f := fun s : ℝ => ((r.1.1, s), φ r.2))
        (((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)).prodMk (hasDerivAt_const _ _))
    have hd' : HasDerivAt (fun s => F r.1.1 s r.2) (fderiv ℝ G (r.1, φ r.2) e) r.1.2 := by
      refine hd.congr_of_eventuallyEq (.of_forall fun s => ?_)
      simp only [G, comp_apply, φ.left_inv hr]
    exact hd'.deriv.symm

omit [T2Space N] [SigmaCompactSpace N] in
/-- On a compact set of parameters a smooth family of functions of a number is Lipschitz with one
constant. -/
theorem exists_speed_bound {F : ℝ → ℝ → N → ℝ}
    (hF : ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × N => F p.1.1 p.1.2 p.2)
    {K : Set N} (hK : IsCompact K) :
    ∃ C, ∀ x ∈ K, ∀ τ ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1,
      |F τ s x - F τ s' x| ≤ C * |s - s'| := by
  have hslice : ∀ τ x, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun s => F τ s x := fun τ x =>
    hF.comp (f := fun s : ℝ => ((τ, s), x))
      ((contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const)
  set D : (ℝ × ℝ) × N → ℝ := fun q => deriv (fun s => F q.1.1 s q.2) q.1.2
  have hD : Continuous D := continuous_deriv_slice hF
  obtain ⟨C, hC⟩ := ((isCompact_Icc.prod isCompact_Icc).prod hK).exists_bound_of_continuousOn
    (s := (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ K) hD.continuousOn
  refine ⟨C, fun x hx τ hτ s hs s' hs' => ?_⟩
  simpa [Real.norm_eq_abs] using (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (((contMDiff_iff_contDiff.1 (hslice τ x)).differentiable (by simp)
      u).hasDerivAt).hasDerivWithinAt)
    (fun u hu => hC ((τ, u), x) ⟨⟨hτ, hu⟩, hx⟩) hs' hs

end Canon

end
