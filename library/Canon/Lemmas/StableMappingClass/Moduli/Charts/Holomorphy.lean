/-
Normalised families are families of covers.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Osgood
import Canon.Lemmas.StableMappingClass.Moduli.Charts.SmoothedHolomorphy

/-!
# Holomorphy of normalised families

A normalised family whose values on the core are jointly continuous is holomorphic in all
variables: it is so off the hyperplanes `t = 0`, and continuity extends this across them.  Near a
pole the Cauchy integral over a circle round it gives the numerator, and the leading terms at the
poles and the values at the test points show that no direction fixes the member at the origin to
first order.

## Main definitions

* `CoverDiscs.IsJointlyContinuous`: continuity on the core in parameter and point.

## Main results

* `CoverDiscs.IsNormalisedFamily.differentiableAt_coreValue`
* `CoverDiscs.IsNormalisedFamily.exists_numerator`
* `CoverDiscs.IsNormalisedFamily.eq_zero_of_fderiv_eq_zero`
* `CoverDiscs.IsNormalisedFamily.isCoverFamily`
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C} {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [FiniteDimensional ℂ V] {τ : Type} [Fintype τ] {f : C.carrier → ℂ}
  {P : Finset C.carrier} {r : ℂ} {pole : P → V → C.carrier} {y : τ → F.core} {c : V → τ → ℂ}
  {G : ∀ (q : Param F.crit C.nodes n × V) (hq : ‖q.1‖ < 1 / 8), F.Carrier q.1 hq → ℂ}
  {O : Set (Param F.crit C.nodes n × V)} (N : F.IsNormalisedFamily f P r pole y c G O)

/-- The continuity in parameter and point of the values on the core off the poles. -/
def IsJointlyContinuous (F : CoverDiscs C) (pole : P → V → C.carrier)
    (G : ∀ (q : Param F.crit C.nodes n × V) (hq : ‖q.1‖ < 1 / 8), F.Carrier q.1 hq → ℂ)
    (O : Set (Param F.crit C.nodes n × V)) : Prop :=
  ∀ q ∈ O, ∀ x ∈ F.core, (∀ p, pole p q.2 ≠ x) →
    ContinuousAt (fun a : (Param F.crit C.nodes n × V) × ℂ =>
      F.coreValue G a.1 ((chartAt ℂ x).symm a.2)) (q, chartAt ℂ x x)

omit [FiniteDimensional ℂ V] in
/-- A reading of a function in the chart at one point is locally its reading in the chart at
another, composed with a holomorphic change of coordinate. -/
theorem exists_eq_comp_chart (H : Param F.crit C.nodes n × V → C.carrier → ℂ)
    (q : Param F.crit C.nodes n × V) {x : C.carrier} {z : ℂ} (hz : z ∈ (chartAt ℂ x).target) :
    ∃ T : (Param F.crit C.nodes n × V) × ℂ → (Param F.crit C.nodes n × V) × ℂ,
      DifferentiableAt ℂ T (q, z) ∧
      T (q, z) = (q, chartAt ℂ ((chartAt ℂ x).symm z) ((chartAt ℂ x).symm z)) ∧
      (fun a : (Param F.crit C.nodes n × V) × ℂ => H a.1 ((chartAt ℂ x).symm a.2)) =ᶠ[𝓝 (q, z)]
        (fun a => H a.1 ((chartAt ℂ ((chartAt ℂ x).symm z)).symm a.2)) ∘ T := by
  set φ := chartAt ℂ x
  set ψ := chartAt ℂ (φ.symm z)
  have hs := (contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x)).contMDiffAt
      (φ.open_target.mem_nhds hz)
  have hψ : DifferentiableAt ℂ (ψ ∘ φ.symm) z :=
    mdifferentiableAt_iff_differentiableAt.1 (((contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (φ.symm z)) (mem_chart_source ℂ _)).mdifferentiableAt
        (n := ω) (by simp)).comp z (hs.mdifferentiableAt (by simp)))
  refine ⟨fun a => (a.1, ψ (φ.symm a.2)),
    differentiableAt_fst.prodMk (DifferentiableAt.comp (g := ψ ∘ φ.symm) (f := Prod.snd) (q, z) hψ
      differentiableAt_snd), rfl, ?_⟩
  filter_upwards [(hs.continuousAt.comp' continuousAt_snd).preimage_mem_nhds
    (ψ.open_source.mem_nhds (mem_chart_source ℂ (φ.symm z)))] with a ha
  simp only [comp_apply]
  rw [ψ.left_inv ha]

include N

/-- The values on the core are holomorphic in all variables off the poles. -/
theorem IsNormalisedFamily.differentiableAt_coreValue (hcont : IsJointlyContinuous F pole G O)
    {x : C.carrier} {a : (Param F.crit C.nodes n × V) × ℂ} (ha : a ∈ F.regularSet pole O x) :
    DifferentiableAt ℂ (fun b : (Param F.crit C.nodes n × V) × ℂ =>
      F.coreValue G b.1 ((chartAt ℂ x).symm b.2)) a := by
  set U := F.regularSet pole O x
  set H := fun b : (Param F.crit C.nodes n × V) × ℂ =>
    F.coreValue G b.1 ((chartAt ℂ x).symm b.2)
  have hU : IsOpen U := N.isOpen_regularSet x
  let l : Fin C.nodes → (Param F.crit C.nodes n × V) × ℂ →L[ℂ] ℂ := fun k =>
    (ContinuousLinearMap.snd ℂ ℂ ℂ).comp ((ContinuousLinearMap.proj k).comp
      ((ContinuousLinearMap.fst ℂ (Fin C.nodes → ℂ × ℂ) (Fin n → ℂ)).comp
        ((ContinuousLinearMap.snd ℂ (Fin F.crit → ℂ) _).comp
          ((ContinuousLinearMap.fst ℂ _ V).comp (ContinuousLinearMap.fst ℂ _ ℂ)))))
  have hl : ∀ k b, l k b = (b.1.1.2.1 k).2 := fun _ _ => rfl
  refine (differentiableOn_of_continuousOn_diff_hyperplanes l (fun _ => 0) (fun k h => ?_) hU
    (fun b hb => ContinuousAt.continuousWithinAt ?_) fun b hb => ?_).differentiableAt
      (hU.mem_nhds ha)
  · have := DFunLike.congr_fun h ((((0, Pi.single k (0, 1), 0), 0), 0))
    simp [hl] at this
  · obtain ⟨hbO, hbt, hbc, hbne⟩ := hb
    obtain ⟨T, hT, hTb, heq⟩ := exists_eq_comp_chart (F.coreValue G) b.1 hbt
    exact (ContinuousAt.comp (f := T) (x := (b.1, b.2))
      (by rw [hTb]; exact hcont _ hbO _ hbc hbne) hT.continuousAt).congr heq.symm
  · obtain ⟨⟨hbO, hbt, hbc, hbne⟩, hbZ⟩ := hb
    obtain ⟨T, hT, hTb, heq⟩ := exists_eq_comp_chart (F.coreValue G) b.1 hbt
    have ht : ∀ k, (b.1.1.2.1 k).2 ≠ 0 := fun k hk =>
      hbZ (mem_iUnion.2 ⟨k, (hl k b).trans hk⟩)
    exact ((DifferentiableAt.comp (b.1, b.2)
      (by rw [hTb]; exact N.differentiableAt_of_smoothed hbO ht hbc hbne)
      hT).congr_of_eventuallyEq heq).differentiableWithinAt

omit [FiniteDimensional ℂ V] [Fintype τ] in
/-- Near a pole the value times the coordinate of the distance from it is bounded. -/
theorem IsNormalisedFamily.isBigO_sub_mul_coreValue {q : Param F.crit C.nodes n × V} (hq : q ∈ O)
    (p : P) (hp : pole p q.2 ∈ (chartAt ℂ (p : C.carrier)).source) :
    (fun z => (z - chartAt ℂ (p : C.carrier) (pole p q.2)) *
        F.coreValue G q ((chartAt ℂ (p : C.carrier)).symm z))
      =O[𝓝[≠] chartAt ℂ (p : C.carrier) (pole p q.2)] fun _ => (1 : ℂ) := by
  have hw := N.norm_lt q hq
  let _ := F.riemannSurface_carrier q.1 hw
  set φ := chartAt ℂ (p : C.carrier)
  set π := φ (pole p q.2)
  have hc := N.pole_mem_core hq p
  set Q := F.ofCore q.1 hw ⟨pole p q.2, hc⟩
  set χ := chartAt ℂ Q
  have hl := (F.isLocalDiffeomorph_ofCore_ofPiece q.1 hw).1 ⟨pole p q.2, hc⟩
  -- the coordinate is bounded by the chart of the curve
  set k : F.Carrier q.1 hw → ℂ := fun x => φ (hl.localInverse x : F.core)
  have hinv : hl.localInverse Q = ⟨pole p q.2, hc⟩ :=
    hl.localInverse_left_inv hl.localInverse_mem_target
  have hk : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) k Q := by
    refine MDifferentiableAt.comp (g := φ) Q ?_ (MDifferentiableAt.comp Q
      ((contMDiff_subtype_val (I := 𝓘(ℂ)) (U := F.core) (n := ω)).mdifferentiableAt (by simp))
      (hl.localInverse_contMDiffAt.mdifferentiableAt (by simp)))
    simp only [hinv]
    exact (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hp
      ).mdifferentiableAt (n := ω) (by simp)
  have hd : DifferentiableAt ℂ (k ∘ χ.symm) (χ Q) := by
    refine mdifferentiableAt_iff_differentiableAt.1
      (MDifferentiableAt.comp (g := k) (f := χ.symm) (I' := 𝓘(ℂ)) (χ Q) ?_ ?_)
    · rwa [χ.left_inv (mem_chart_source ℂ Q)]
    · exact ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas Q)
        ).mdifferentiableOn (n := ω) (by simp) _ (mem_chart_target ℂ Q)).mdifferentiableAt
          (χ.open_target.mem_nhds (mem_chart_target ℂ Q))
  have hkχ : (fun x => k x - k Q) =O[𝓝[≠] Q] fun x => χ x - χ Q := by
    refine ((hd.isBigO_sub.comp_tendsto (χ.continuousAt (mem_chart_source ℂ Q)).tendsto).congr'
      ?_ EventuallyEq.rfl).mono nhdsWithin_le_nhds
    filter_upwards [χ.open_source.mem_nhds (mem_chart_source ℂ Q)] with x hx
    simp [χ.left_inv hx, χ.left_inv (mem_chart_source ℂ Q)]
  have hb := (hkχ.mul (Asymptotics.isBigO_refl (G q hw) _)).trans
    ((N.mem_polar q hq hw fun p => N.pole_mem_core hq p).2.2.1 p)
  -- pull back by the coordinate
  set u : ℂ → F.Carrier q.1 hw := fun z => F.ofCore q.1 hw (F.toCore (φ.symm z))
  have hπ : φ.symm π = pole p q.2 := φ.left_inv hp
  have huc : ContinuousAt u π := by
    have h := ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas
      (I := 𝓘(ℂ)) (n := ω) (p : C.carrier))).continuousOn π (φ.map_source hp)).continuousAt
        (φ.open_target.mem_nhds (φ.map_source hp))
    exact (F.model q.1 hw).continuous_inl.continuousAt.comp
      ((mdifferentiableAt_toCore (hπ.symm ▸ hc)).continuousAt.comp h)
  have hu0 : u π = Q := by simp only [u, hπ, toCore_of_mem hc]; rfl
  have hev : ∀ᶠ z in 𝓝 π, z ∈ φ.target ∧ φ.symm z ∈ F.core ∧
      hl.localInverse (u z) = F.toCore (φ.symm z) := by
    have h := φ.continuousAt_symm (φ.map_source hp)
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hp),
      h.preimage_mem_nhds (F.core.2.mem_nhds (hπ.symm ▸ hc)),
      ((mdifferentiableAt_toCore (hπ.symm ▸ hc)).continuousAt.comp h).eventually
        (by rw [comp_apply, hπ, toCore_of_mem hc]; exact hl.localInverse_eventuallyEq_left)]
      with z h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  have hne : Tendsto u (𝓝[≠] π) (𝓝[≠] Q) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hu0 ▸ huc.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with z hz ⟨ht, hzc, _⟩ hzQ
    have h' := congrArg Subtype.val ((F.model q.1 hw).inl_injective hzQ)
    rw [toCore_of_mem hzc] at h'
    exact hz (by rw [← φ.right_inv ht, show φ.symm z = pole p q.2 from h']; rfl)
  refine (hb.comp_tendsto hne).congr' ?_ EventuallyEq.rfl
  filter_upwards [nhdsWithin_le_nhds hev] with z ⟨ht, hzc, hzi⟩
  simp only [comp_apply, k]
  rw [hzi, hinv, coreValue, dif_pos ⟨hw, hzc⟩]
  simp only [u, π, toCore_of_mem hzc, φ.right_inv ht]

/-- **Numerators.**  Near each pole a member is a function holomorphic in all variables divided by
the distance from the pole. -/
theorem IsNormalisedFamily.exists_numerator (hcont : IsJointlyContinuous F pole G O) (p : P) :
    ∃ (Nf : (Param F.crit C.nodes n × V) × ℂ → ℂ)
      (S : Set ((Param F.crit C.nodes n × V) × ℂ)),
      IsOpen S ∧ ((0 : Param F.crit C.nodes n × V), chartAt ℂ (p : C.carrier) p) ∈ S ∧
      DifferentiableOn ℂ Nf S ∧ ∀ a ∈ S, a.1 ∈ O ∧
        (a.2 ≠ chartAt ℂ (p : C.carrier) (pole p a.1.2) →
          a ∈ F.regularSet pole O (p : C.carrier) ∧
          F.coreValue G a.1 ((chartAt ℂ (p : C.carrier)).symm a.2) =
            Nf a / (a.2 - chartAt ℂ (p : C.carrier) (pole p a.1.2))) := by
  classical
  set φ := chartAt ℂ (p : C.carrier) with hφ
  set c₀ := φ p
  set π : Param F.crit C.nodes n × V → ℂ := fun q => φ (pole p q.2)
  have hps : (p : C.carrier) ∈ φ.source := mem_chart_source ℂ _
  have hc₀ : φ.symm c₀ = p := φ.left_inv hps
  have hpc : ((p : C.carrier)) ∈ F.core := N.pole_zero p ▸ N.pole_mem_core N.zero_mem p
  -- a disc with no other pole
  obtain ⟨R, hR, hdisc⟩ : ∃ R > 0, ∀ z ∈ closedBall c₀ R,
      z ∈ φ.target ∧ φ.symm z ∈ F.core ∧ ∀ p' : P, p' ≠ p → φ.symm z ≠ p' := by
    have hs : ContinuousAt φ.symm c₀ := φ.continuousAt_symm (φ.map_source hps)
    refine nhds_basis_closedBall.mem_iff.1 ((φ.open_target.eventually_mem (φ.map_source hps)).and
      ((hs.eventually (F.core.2.eventually_mem (hc₀.symm ▸ hpc))).and
        (eventually_all.2 fun p' => ?_)))
    by_cases h : p' = p
    · exact Eventually.of_forall fun z h' => absurd h h'
    · exact (hs.eventually_ne (by
        rw [hc₀]; exact fun he => h (Subtype.ext he.symm))).mono fun z hz _ => hz
  set K := φ.symm '' closedBall c₀ R
  have hK : IsClosed K := ((isCompact_closedBall c₀ R).image_of_continuousOn
    (φ.continuousOn_symm.mono fun z hz => (hdisc z hz).1)).isClosed
  -- the poles of the nearby members
  have hpole : ∀ p' : P, ContinuousAt (fun q : Param F.crit C.nodes n × V => pole p' q.2) 0 :=
    fun p' => (N.mdifferentiableAt_pole 0 N.zero_mem p').continuousAt.comp'
      (f := Prod.snd) continuousAt_snd
  obtain ⟨U, hU, hUo, hU0⟩ := _root_.eventually_nhds_iff.1
    (show ∀ᶠ q in 𝓝 (0 : Param F.crit C.nodes n × V), q ∈ O ∧ pole p q.2 ∈ φ.source ∧
        π q ∈ ball c₀ (R / 4) ∧ ∀ p' : P, p' ≠ p → pole p' q.2 ∉ K from
      (N.isOpen.eventually_mem N.zero_mem).and
        (((hpole p).eventually (φ.open_source.eventually_mem (by
            simp only [Prod.snd_zero, N.pole_zero]; exact hps))).and
          ((((φ.continuousAt (by simp only [Prod.snd_zero, N.pole_zero]; exact hps)).comp
              (hpole p)).eventually (isOpen_ball.eventually_mem (by
                simp only [comp_apply, Prod.snd_zero, N.pole_zero]
                exact mem_ball_self (by positivity)))).and
            (eventually_all.2 fun p' => by
              by_cases h : p' = p
              · exact Eventually.of_forall fun q h' => absurd h h'
              · refine ((hpole p').eventually (hK.isOpen_compl.eventually_mem ?_)).mono
                  fun q hq _ => hq
                simp only [Prod.snd_zero, N.pole_zero]
                rintro ⟨z, hz, he⟩
                exact (hdisc z hz).2.2 p' h he))))
  have hreg : ∀ q ∈ U, ∀ z ∈ closedBall c₀ R, z ≠ π q →
      ((q, z) : (Param F.crit C.nodes n × V) × ℂ) ∈ F.regularSet pole O (p : C.carrier) := by
    intro q hq z hz hne
    obtain ⟨hqO, hqs, -, hqK⟩ := hU q hq
    refine ⟨hqO, (hdisc z hz).1, (hdisc z hz).2.1, fun p' he => ?_⟩
    by_cases h : p' = p
    · subst h
      exact hne (by
        simp only [π]
        rw [show pole p' q.2 = φ.symm z from he, φ.right_inv (hdisc z hz).1])
    · exact hqK p' h ⟨z, hz, he.symm⟩
  have hπd : ∀ q ∈ U, DifferentiableAt ℂ π q := fun q hq => by
    obtain ⟨hqO, hqs, -, -⟩ := hU q hq
    exact mdifferentiableAt_iff_differentiableAt.1 (((contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (p : C.carrier)) hqs).mdifferentiableAt
        (n := ω) (by simp)).comp q ((N.mdifferentiableAt_pole q hqO p).comp q
          (mdifferentiableAt_iff_differentiableAt.2 differentiableAt_snd)))
  -- the Cauchy integral
  let Φ : ((Param F.crit C.nodes n × V) × ℂ) × ℂ → ℂ := fun b =>
    (b.2 - b.1.2)⁻¹ * ((b.2 - π b.1.1) * F.coreValue G b.1.1 (φ.symm b.2))
  let W : Set (((Param F.crit C.nodes n × V) × ℂ) × ℂ) :=
    {b | (b.1.1, b.2) ∈ F.regularSet pole O (p : C.carrier) ∧ b.1.1 ∈ U ∧ b.2 ≠ b.1.2}
  have hW : IsOpen W := ((N.isOpen_regularSet _).preimage (by fun_prop)).inter
    ((hUo.preimage (by fun_prop)).inter
      (isOpen_ne_fun continuous_snd (continuous_snd.comp continuous_fst)))
  have hΦ : DifferentiableOn ℂ Φ W := fun b ⟨hb, hbU, hbne⟩ => by
    have hbq : DifferentiableAt ℂ
        (fun b : ((Param F.crit C.nodes n × V) × ℂ) × ℂ => π b.1.1) b :=
      DifferentiableAt.comp (g := π) b (hπd _ hbU)
        (differentiableAt_fst.comp b differentiableAt_fst)
    have hd₁ : DifferentiableAt ℂ
        (fun b : ((Param F.crit C.nodes n × V) × ℂ) × ℂ => b.2 - b.1.2) b := by fun_prop
    have hd₂ : DifferentiableAt ℂ
        (fun b : ((Param F.crit C.nodes n × V) × ℂ) × ℂ => (b.1.1, b.2)) b := by fun_prop
    exact ((hd₁.fun_inv (sub_ne_zero.2 hbne)).fun_mul ((differentiableAt_snd.fun_sub hbq).fun_mul
      (DifferentiableAt.comp (g := fun a : (Param F.crit C.nodes n × V) × ℂ =>
        F.coreValue G a.1 (φ.symm a.2)) b (N.differentiableAt_coreValue hcont hb)
          hd₂))).differentiableWithinAt
  refine ⟨fun a => (2 * Real.pi * Complex.I)⁻¹ • ∮ z in C(c₀, R / 2), Φ (a, z),
    U ×ˢ ball c₀ (R / 2), hUo.prod isOpen_ball, ⟨hU0, mem_ball_self (by positivity)⟩, ?_, ?_⟩
  · intro a ⟨haU, haz⟩
    obtain ⟨L, hL, -⟩ := hasFDerivAt_circleIntegral_param hW hΦ (by positivity : 0 ≤ R / 2)
      (b₀ := a) (c := c₀) fun z hz => ⟨hreg _ haU z
        (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hz) fun he =>
          by
            have h1 := mem_ball.1 (hU _ haU).2.2.1
            rw [← he, mem_sphere.1 hz] at h1
            linarith, haU, fun he => by
              have h1 := mem_ball.1 haz
              rw [← he, mem_sphere.1 hz] at h1
              exact lt_irrefl _ h1⟩
    exact (hL.differentiableAt.fun_const_smul _).differentiableWithinAt
  · rintro ⟨q, z⟩ ⟨hqU, hz⟩
    obtain ⟨hqO, hqs, hqπ, -⟩ := hU q hqU
    refine ⟨hqO, fun hne => ?_⟩
    have hzR : z ∈ closedBall c₀ R :=
      closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hz)
    refine ⟨hreg q hqU z hzR hne, ?_⟩
    -- the member times the distance extends over the pole
    let h₀ : ℂ → ℂ := fun ζ => (ζ - π q) * F.coreValue G q (φ.symm ζ)
    have hd : DifferentiableOn ℂ h₀ (ball c₀ R \ {π q}) := fun ζ hζ =>
      ((differentiableAt_id.sub_const _).mul
        (DifferentiableAt.comp
          (g := fun a : (Param F.crit C.nodes n × V) × ℂ => F.coreValue G a.1 (φ.symm a.2))
          (f := fun ζ : ℂ => ((q, ζ) : (Param F.crit C.nodes n × V) × ℂ)) ζ
          (N.differentiableAt_coreValue hcont (hreg q hqU ζ (ball_subset_closedBall hζ.1) hζ.2))
          ((differentiableAt_const q).prodMk differentiableAt_id))).differentiableWithinAt
    have hbd : IsBoundedUnder (· ≤ ·) (𝓝[≠] π q) fun ζ => ‖h₀ ζ - h₀ (π q)‖ := by
      obtain ⟨B, hB⟩ := Asymptotics.isBigO_iff.1 (N.isBigO_sub_mul_coreValue hqO p hqs)
      refine ⟨B + ‖h₀ (π q)‖, eventually_map.2 (hB.mono fun ζ hζ => ?_)⟩
      exact (norm_sub_le _ _).trans (add_le_add_left (by simpa [h₀, π] using hζ) _)
    have hqR : π q ∈ ball c₀ R := ball_subset_ball (by linarith) hqπ
    set h := Function.update h₀ (π q) (limUnder (𝓝[≠] π q) h₀) with hh
    have hhd : DifferentiableOn ℂ h (ball c₀ R) :=
      Complex.differentiableOn_update_limUnder_of_isLittleO (isOpen_ball.mem_nhds hqR) hd
        hbd.isLittleO_sub_self_inv
    have hC :=
      Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (R := R / 2) (c := c₀) (w := z) (f := h) countable_empty hz
      (hhd.continuousOn.mono (closedBall_subset_ball (by linarith)))
      fun ζ hζ => (hhd ζ (ball_subset_ball (by linarith) hζ.1)).differentiableAt
        (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hζ.1))
    have hI : (∮ ζ in C(c₀, R / 2), Φ ((q, z), ζ)) =
        ∮ ζ in C(c₀, R / 2), (ζ - z)⁻¹ • h ζ := by
      refine circleIntegral.integral_congr (by positivity) fun ζ hζ => ?_
      have hζne : ζ ≠ π q := fun he => by
        have h1 := mem_ball.1 hqπ
        rw [← he, mem_sphere.1 hζ] at h1
        linarith
      simp only [Φ, hh, Function.update_of_ne hζne, h₀, smul_eq_mul]
    show _ = ((2 * Real.pi * Complex.I)⁻¹ • ∮ ζ in C(c₀, R / 2), Φ ((q, z), ζ)) / _
    rw [hI, hC, hh, Function.update_of_ne hne]
    exact (mul_div_cancel_left₀ _ (sub_ne_zero.2 hne)).symm

omit [FiniteDimensional ℂ V] [Fintype τ] in
/-- The poles move holomorphically in the charts where they start. -/
theorem IsNormalisedFamily.differentiableAt_chart_pole (p : P) :
    DifferentiableAt ℂ (fun v => chartAt ℂ (p : C.carrier) (pole p v)) 0 :=
  mdifferentiableAt_iff_differentiableAt.1 (((contMDiffAt_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (p : C.carrier))
    ((N.pole_zero p).symm ▸ mem_chart_source ℂ (p : C.carrier))).mdifferentiableAt
      (n := ω) (by simp)).comp (0 : V) (N.mdifferentiableAt_pole 0 N.zero_mem p))

/-- **No direction fixes the member at the origin to first order.**  The leading terms at the poles
see the motion of the poles, the values at the test points the others. -/
theorem IsNormalisedFamily.eq_zero_of_fderiv_eq_zero (hcont : IsJointlyContinuous F pole G O)
    (horder : ∀ p ∈ P, RiemannSurface.order f p = ((-1 : ℤ) : WithTop ℤ)) {v : V}
    (hv : ∀ x ∈ F.core, x ∉ P → fderiv ℂ (fun v => F.coreValue G (0, v) x) 0 v = 0) : v = 0 := by
  refine N.separate v (fun p => ?_) fun i => ?_
  · -- the leading term at a pole
    obtain ⟨Nf, S, hS, h0S, hd, he⟩ := N.exists_numerator hcont p
    set φ := chartAt ℂ (p : C.carrier)
    set c₀ := φ p
    set D := fderiv ℂ (fun v => φ (pole p v)) 0 v
    set ι := ((ContinuousLinearMap.inl ℂ (Param F.crit C.nodes n × V) ℂ).comp
      (ContinuousLinearMap.inr ℂ (Param F.crit C.nodes n) V)) v
    have hkey : ∀ᶠ z in 𝓝[≠] c₀, z ∈ φ.target → φ.symm z ∈ F.core → φ.symm z ∉ P →
        fderiv ℂ Nf (0, z) ι * (z - c₀) + Nf (0, z) * D = 0 := by
      filter_upwards [nhdsWithin_le_nhds ((Continuous.prodMk_right
        (0 : Param F.crit C.nodes n × V)).continuousAt.preimage_mem_nhds (hS.mem_nhds h0S)),
        self_mem_nhdsWithin] with z hzS hzne ht hzc hzP
      have hπ0 : φ (pole p (0 : V)) = c₀ := by rw [N.pole_zero]
      have hin : HasFDerivAt (fun v : V => (((0, v), z) : (Param F.crit C.nodes n × V) × ℂ))
          ((ContinuousLinearMap.inl ℂ (Param F.crit C.nodes n × V) ℂ).comp
            (ContinuousLinearMap.inr ℂ (Param F.crit C.nodes n) V)) 0 :=
        (((hasFDerivAt_const (0 : Param F.crit C.nodes n) (0 : V)).prodMk
          (hasFDerivAt_id (0 : V))).prodMk (hasFDerivAt_const z (0 : V))).congr_fderiv (by
            ext w <;> simp)
      have hNv := HasFDerivAt.comp (0 : V) ((hd _ hzS).differentiableAt
        (hS.mem_nhds hzS)).hasFDerivAt hin
      have hden := ((N.differentiableAt_chart_pole p).hasFDerivAt.const_sub z)
      have hsub : z - φ (pole p (0 : V)) ≠ 0 := by rw [hπ0]; exact sub_ne_zero.2 hzne
      have hval := HasFDerivAt.fun_mul hNv (HasFDerivAt.comp (0 : V) (hasFDerivAt_inv hsub) hden)
      have hev : (fun v : V => F.coreValue G (0, v) (φ.symm z)) =ᶠ[𝓝 (0 : V)]
          fun v => Nf ((0, v), z) / (z - φ (pole p v)) := by
        filter_upwards [hin.continuousAt.preimage_mem_nhds (hS.mem_nhds hzS),
          hden.continuousAt.eventually_ne hsub] with v' hv' hne'
        exact ((he _ hv').2 (sub_ne_zero.1 hne')).2
      simp only [div_eq_mul_inv] at hev
      have h := hv _ hzc hzP
      rw [(hval.congr_of_eventuallyEq hev).fderiv] at h
      have hz0 : z - c₀ ≠ 0 := sub_ne_zero.2 hzne
      have hπ0' : chartAt ℂ (p : C.carrier) (pole p (0 : V)) = c₀ := hπ0
      simp [hπ0'] at h
      simp [D, ι]
      field_simp at h
      linear_combination h
    have hcore : ∀ᶠ z in 𝓝[≠] c₀, z ∈ φ.target ∧ φ.symm z ∈ F.core ∧ φ.symm z ∉ P ∧
        ((0, z) : (Param F.crit C.nodes n × V) × ℂ) ∈ S := by
      have hps : (p : C.carrier) ∈ φ.source := mem_chart_source ℂ _
      filter_upwards [nhdsWithin_le_nhds ((Continuous.prodMk_right
        (0 : Param F.crit C.nodes n × V)).continuousAt.preimage_mem_nhds (hS.mem_nhds h0S)),
        self_mem_nhdsWithin] with z hzS hzne
      obtain ⟨⟨-, ht, hzc, hzp⟩, -⟩ := (he _ hzS).2 (by
        simp only [Prod.snd_zero, N.pole_zero]; exact hzne)
      exact ⟨ht, hzc, fun hP => hzp ⟨_, hP⟩ (by simpa using N.pole_zero ⟨_, hP⟩), hzS⟩
    have hN0 : Nf (0, c₀) ≠ 0 := fun h0 => by
      have hD : IsOpen ((fun z => ((0, z) : (Param F.crit C.nodes n × V) × ℂ)) ⁻¹' S) :=
        hS.preimage (Continuous.prodMk_right _)
      have hg : DifferentiableOn ℂ (fun z => Nf (0, z))
          ((fun z => ((0, z) : (Param F.crit C.nodes n × V) × ℂ)) ⁻¹' S) :=
        hd.comp (((differentiable_const _).prodMk differentiable_id).differentiableOn) fun _ h => h
      have hslope := ((Complex.differentiableOn_dslope (hD.mem_nhds h0S)).2 hg).analyticAt
        (hD.mem_nhds h0S)
      have hfz : f ∘ φ.symm =ᶠ[𝓝[≠] c₀] dslope (fun z => Nf (0, z)) c₀ := by
        filter_upwards [hcore, self_mem_nhdsWithin] with z hz hzne
        obtain ⟨-, hzc, -, hzS⟩ := hz
        have hπ0 : φ (pole p (0 : Param F.crit C.nodes n × V).2) = c₀ := by
          rw [Prod.snd_zero, N.pole_zero]
        have h := ((he _ hzS).2
          (by simpa only [hπ0, mem_compl_iff, mem_singleton_iff] using hzne)).2
        simp only [hπ0] at h
        rw [dslope_of_ne _ hzne, slope_def_field, h0, sub_zero, ← h, coreValue,
          dif_pos ⟨N.norm_lt _ N.zero_mem, hzc⟩]
        exact (congrFun (N.apply_zero 0 N.zero_mem (N.norm_lt _ N.zero_mem))
          (F.ofCore 0 (N.norm_lt _ N.zero_mem) ⟨φ.symm z, hzc⟩)).symm
      have hnn := hslope.meromorphicOrderAt_nonneg
      rw [← meromorphicOrderAt_congr hfz] at hnn
      have ho : meromorphicOrderAt (f ∘ φ.symm) c₀ = ((-1 : ℤ) : WithTop ℤ) := horder p p.2
      rw [ho] at hnn
      exact absurd (WithTop.coe_le_coe.1 hnn) (by norm_num)
    have hlim : Tendsto (fun z => fderiv ℂ Nf (0, z) ι * (z - c₀) + Nf (0, z) * D) (𝓝 c₀)
        (𝓝 (fderiv ℂ Nf (0, c₀) ι * (c₀ - c₀) + Nf (0, c₀) * D)) := by
      have hcz := (Continuous.prodMk_right
        (0 : Param F.crit C.nodes n × V)).continuousAt (x := c₀)
      have h1 : ContinuousAt (fun z => fderiv ℂ Nf (0, z) ι) c₀ :=
        (((differentiableOn_fderiv hS hd).continuousOn.continuousAt
          (hS.mem_nhds h0S)).comp' hcz).clm_apply continuousAt_const
      have h2 : ContinuousAt (fun z => Nf (0, z)) c₀ :=
        ((hd.continuousOn.continuousAt (hS.mem_nhds h0S))).comp' hcz
      exact (h1.mul (continuousAt_id.sub continuousAt_const)).add (h2.mul continuousAt_const)
    have hzero : Tendsto (fun z => fderiv ℂ Nf (0, z) ι * (z - c₀) + Nf (0, z) * D) (𝓝[≠] c₀)
        (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [hkey, hcore] with z h ⟨h₁, h₂, h₃, _⟩
        exact (h h₁ h₂ h₃).symm)
    have h := tendsto_nhds_unique (hlim.mono_left nhdsWithin_le_nhds) hzero
    rw [sub_self, mul_zero, zero_add] at h
    exact (mul_eq_zero.1 h).resolve_left hN0
  · -- the values at the test points
    have hyP : (y i : C.carrier) ∉ P := fun h => N.pole_ne 0 N.zero_mem ⟨_, h⟩ i (by
      simpa using N.pole_zero ⟨_, h⟩)
    have h := hv _ (y i).2 hyP
    have hev : (fun v : V => c v i) =ᶠ[𝓝 (0 : V)] fun v => F.coreValue G (0, v) (y i) := by
      filter_upwards [(Continuous.prodMk_right (0 : Param F.crit C.nodes n)).continuousAt
        |>.preimage_mem_nhds (N.isOpen.mem_nhds (show ((0 : Param F.crit C.nodes n), (0 : V)) ∈ O
          from N.zero_mem))] with v' hv'
      rw [coreValue, dif_pos ⟨N.norm_lt _ hv', (y i).2⟩]
      exact (N.apply_testPoint _ hv' _ i).symm
    rwa [hev.fderiv_eq]

/-- **A normalised family is a family of covers.** -/
theorem IsNormalisedFamily.isCoverFamily (hcont : IsJointlyContinuous F pole G O)
    (horder : ∀ p ∈ P, RiemannSurface.order f p = ((-1 : ℤ) : WithTop ℤ)) :
    F.IsCoverFamily f P r pole G O := by
  refine ⟨N.isOpen, N.zero_mem, N.norm_lt, N.pole_zero,
    fun p => (N.mdifferentiableAt_pole 0 N.zero_mem p).continuousAt, N.pole_injective,
    N.pole_notMem, N.mem_polar, N.apply_zero, fun q hq x hx hne => ?_,
    fun p => ⟨N.differentiableAt_chart_pole p, ?_⟩,
    fun v hv => N.eq_zero_of_fderiv_eq_zero hcont horder hv⟩
  · exact N.differentiableAt_coreValue hcont ⟨hq, mem_chart_target ℂ x,
      by rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)],
      by rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]⟩
  · obtain ⟨Nf, S, hS, h0S, hd, he⟩ := N.exists_numerator hcont p
    exact ⟨Nf, (eventually_mem_set.2 (hS.mem_nhds h0S)).mono fun a ha =>
        (hd a ha).differentiableAt (hS.mem_nhds ha),
      (eventually_mem_set.2 (hS.mem_nhds h0S)).mono fun a ha hne => ((he a ha).2 hne).2⟩

end StableMappingClass.Moduli.CoverDiscs
