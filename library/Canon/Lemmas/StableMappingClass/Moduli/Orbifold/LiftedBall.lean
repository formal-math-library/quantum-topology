/-
Balls with holomorphic lifts in every open set of an orbifold, and the integral along
homeomorphisms.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Atlas
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Uniqueness
import Canon.Lemmas.StableMappingClass.Recon.Gysin.Transport

/-!
# Lifted balls and the invariance of the integral

In every open set of an orbifold atlas some chart has a group acting trivially: at a point near
which a chart map is injective, the weight is the least possible.  Its embedded ball lifts
holomorphically, so the integral is the only functional of top degree which counts these points
with their weights.  Hence the integral does not depend on the model of the space, and in `Type`
it is given by a cycle with duality on every open set.

## Main results

* `StableMappingClass.Moduli.IsOrbifoldAtlas.exists_liftedBall`: the balls.
* `StableMappingClass.Moduli.IsOrbifoldAtlas.eq_integral_of_forall_countsPoint`: uniqueness.
* `StableMappingClass.Moduli.IsOrbifoldAtlas.integral_mapHomeomorph`: invariance.
* `StableMappingClass.Moduli.IsOrbifoldAtlas.integral_eq_evalCycle`,
  `StableMappingClass.Moduli.IsOrbifoldAtlas.exists_integral_eq_evalCycle`: the cycle.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology Filter Metric
open ModuliIntersectionData (CountsPoint IsAffineSimplex)

universe u v

noncomputable section

namespace StableMappingClass.Moduli

variable {d : ℕ} {X : Type u} [TopologicalSpace X]

/-- An element of the group of a chart which fixes an open set acts trivially. -/
theorem OrbifoldChart.act_eq_self_of_isOpen (c : OrbifoldChart d X) {U : Set (Fin d → ℂ)}
    (hU : IsOpen U) {w : Fin d → ℂ} (hw : w ∈ U) {γ : c.G} (hfix : ∀ z ∈ U, c.act γ z = z)
    (z : Fin d → ℂ) : c.act γ z = z := by
  have hev : ∀ᶠ t : ℂ in 𝓝 0, w + t • z ∈ U :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' (0 : ℂ) w
      (by simp)).eventually (hU.mem_nhds hw)
  obtain ⟨t, ht, ht0⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ))).exists
  have h := hfix _ ht
  rw [map_add, _root_.map_smul, hfix w hw, add_right_inj] at h
  exact smul_right_injective _ ht0 h

/-- Where a chart map is injective only the elements acting trivially fix a point. -/
theorem OrbifoldChart.act_eq_self_of_injOn (c : OrbifoldChart d X) {W : Set (Fin d → ℂ)}
    (hW : W ⊆ c.source) (hWo : IsOpen W) (hinj : InjOn c.toFun W) {w : Fin d → ℂ} (hw : w ∈ W)
    {γ : c.G} (hfix : c.act γ w = w) (z : Fin d → ℂ) : c.act γ z = z :=
  c.act_eq_self_of_isOpen (hWo.inter (hWo.preimage (c.act γ).continuous))
    ⟨hw, show c.act γ w ∈ W by rwa [hfix]⟩
    (fun z hz => (hinj hz.1 hz.2 ((c.eq_iff z (hW hz.1) _ (hW hz.2)).2 ⟨γ, rfl⟩)).symm) z

namespace IsOrbifoldAtlas

variable {weight : X → ℕ} {chart : X → OrbifoldChart d X}

/-- **Every open set has a ball with a holomorphic lift into the chart at its centre.** -/
theorem exists_liftedBall (h : IsOrbifoldAtlas weight chart) {O : Set X} (hO : IsOpen O)
    (hne : O.Nonempty) :
    ∃ φ : ball (0 : Fin d → ℂ) 1 → X, IsOpenEmbedding φ ∧ φ ⟨0, mem_ball_self one_pos⟩ ∈ O ∧
      ∃ f : (Fin d → ℂ) → (Fin d → ℂ), DifferentiableOn ℂ f (ball 0 1) ∧
        MapsTo f (ball 0 1) (chart (φ ⟨0, mem_ball_self one_pos⟩)).source ∧
        ∀ b (hb : b ∈ ball (0 : Fin d → ℂ) 1),
          (chart (φ ⟨0, mem_ball_self one_pos⟩)).toFun (f b) = φ ⟨b, hb⟩ := by
  obtain ⟨x, hx⟩ := hne
  set c := chart x
  obtain ⟨W, hW, hWo, ⟨v, hv⟩, hinj⟩ := c.exists_injOn (U := c.source ∩ c.toFun ⁻¹' O)
    inter_subset_left (c.continuousOn.isOpen_inter_preimage c.isOpen_source hO)
    ⟨0, c.zero_mem, by rwa [mem_preimage, h.apply_zero]⟩
  have hWs : W ⊆ c.source := hW.trans inter_subset_left
  set y := c.toFun v
  set c' := chart y
  obtain ⟨W₁, hW₁, hW₁o, ⟨w, hw⟩, ψ, hψ, hψi, hψm, heq⟩ := h.compatible x y
    (W ∩ c.toFun ⁻¹' c'.target) (inter_subset_left.trans hWs)
    ((c.continuousOn.mono hWs).isOpen_inter_preimage hWo c'.isOpen_target)
    ⟨v, hv, 0, c'.zero_mem, h.apply_zero y⟩ fun _ hu => hu.2
  have hopen : IsOpen (ψ '' W₁) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hW₁o hψ.continuousOn hψi
  -- the group of the chart at `y` acts trivially
  have htriv : ∀ (γ : c'.G) z, c'.act γ z = z := fun γ => by
    refine c'.act_eq_self_of_isOpen hopen (mem_image_of_mem ψ hw) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hcard : c'.stabilizerCard (ψ u) = Nat.card c'.G := by
      rw [← h.weight_eq y _ (hψm hu), show c'.toFun (ψ u) = c.toFun u from heq hu,
        h.weight_eq x u (hWs (hW₁ hu).1), h.natCard_group y, h.weight_eq x v (hWs hv)]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun δ =>
        ⟨fun hδ => c.act_eq_self_of_injOn hWs hWo hinj (hW₁ hu).1 hδ v,
          fun hδ => c.act_eq_self_of_injOn hWs hWo hinj hv hδ u⟩)
    obtain ⟨δ, rfl⟩ := (Nat.bijective_iff_injective_and_card _).2
      ⟨Subtype.val_injective (p := fun δ : c'.G => c'.act δ (ψ u) = ψ u), hcard⟩ |>.2 γ
    exact δ.2
  have hinj' : InjOn c'.toFun c'.source := fun a ha b hb hab => by
    obtain ⟨γ, hγ⟩ := (c'.eq_iff a ha b hb).1 hab
    rwa [htriv] at hγ
  -- a small ball around its centre
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (c'.continuousOn.isOpen_inter_preimage c'.isOpen_source hO) 0
    ⟨c'.zero_mem, show c'.toFun 0 ∈ O by rw [h.apply_zero]; exact (hW hv).2⟩
  let A : ball (0 : Fin d → ℂ) 1 → Fin d → ℂ := fun b => (r : ℂ) • (b : Fin d → ℂ)
  have hA : ∀ b ∈ ball (0 : Fin d → ℂ) 1, (r : ℂ) • b ∈ ball (0 : Fin d → ℂ) r := fun b hb => by
    rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hb)
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hAs : ∀ b, A b ∈ c'.source := fun b => (hball (hA _ b.2)).1
  have h0 : c'.toFun (A ⟨0, mem_ball_self one_pos⟩) = y := by simp [A, h.apply_zero, c']
  refine ⟨c'.toFun ∘ A, ?_, ?_, fun b => (r : ℂ) • b, (by fun_prop),
    ?_, fun b hb => ?_⟩
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (c'.continuousOn.comp_continuous (by fun_prop) hAs)
      (fun a b hab => Subtype.ext (smul_right_injective _ hr' (hinj' (hAs a) (hAs b) hab)))
      fun U hU => ?_
    rw [image_comp]
    refine c'.isOpen_image _ (image_subset_iff.2 fun b _ => hAs b) ?_
    exact ((isOpenMap_smul₀ hr').comp isOpen_ball.isOpenMap_subtype_val) U hU
  · exact (hball (hA 0 (mem_ball_self one_pos))).2
  · simp only [Function.comp_apply, h0]
    exact fun b hb => (hball (hA b hb)).1
  · simp only [Function.comp_apply, h0]
    rfl

variable [T2Space X] [CompactSpace X]

/-- **A functional counting the lifted balls with their weights is the integral.** -/
theorem eq_integral_of_forall_countsPoint (h : IsOrbifoldAtlas weight chart) (hd : d ≠ 0)
    {J : ComplexCohomology X →ₗ[ℂ] ℂ}
    (hJ : ∀ k (a : singularCohomologyB ℂ X ℂ k), k ≠ 2 * d →
      J (ComplexCohomology.of k a) = 0)
    (hpts : ∀ φ : ball (0 : Fin d → ℂ) 1 → X, IsOpenEmbedding φ →
      ∀ f : (Fin d → ℂ) → (Fin d → ℂ), DifferentiableOn ℂ f (ball 0 1) →
        MapsTo f (ball 0 1) (chart (φ ⟨0, mem_ball_self one_pos⟩)).source →
        (∀ b (hb : b ∈ ball (0 : Fin d → ℂ) 1),
          (chart (φ ⟨0, mem_ball_self one_pos⟩)).toFun (f b) = φ ⟨b, hb⟩) →
        CountsPoint φ (weight (φ ⟨0, mem_ball_self one_pos⟩)) J) :
    J = h.integral :=
  h.eq_integral hd hJ fun O hO hne => by
    obtain ⟨φ, hφ, hmem, f, hf, hfs, heq⟩ := h.exists_liftedBall hO hne
    refine ⟨φ, _, hφ, hmem, ?_, hpts φ hφ f hf hfs heq,
      h.countsPoint_integral hφ isOpen_ball (mem_ball_self one_pos) Subset.rfl hf hfs heq⟩
    rw [← h.natCard_group]
    exact Nat.card_pos.ne'

/-- **The integral is invariant under homeomorphisms.** -/
theorem integral_mapHomeomorph (h : IsOrbifoldAtlas weight chart) (hd : d ≠ 0) {Y : Type v}
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] (e : X ≃ₜ Y) :
    (h.mapHomeomorph e).integral =
      h.integral.comp (cohomologyRingTransport ℂ (e : C(X, Y))).toLinearMap := by
  refine ((h.mapHomeomorph e).eq_integral_of_forall_countsPoint hd (fun k a hk => ?_)
    fun φ hφ f hf hfs heq p hp s hs u hu => ?_).symm
  · exact (congrArg h.integral (cohomologyRingTransport_of (e : C(X, Y)) k a)).trans
      (h.integral_of_ne hk _)
  · let E : C(X, Y) := e
    let E' : C(Y, X) := e.symm
    let ψ : ball (0 : Fin d → ℂ) 1 → X := fun b => e.symm (φ b)
    have hψ : IsOpenEmbedding ψ := e.symm.isOpenEmbedding.comp hφ
    have hfs' : MapsTo f (ball 0 1) (chart (ψ ⟨0, mem_ball_self one_pos⟩)).source := hfs
    have heq' : ∀ b (hb : b ∈ ball (0 : Fin d → ℂ) 1),
        (chart (ψ ⟨0, mem_ball_self one_pos⟩)).toFun (f b) = ψ ⟨b, hb⟩ := fun b hb =>
      e.injective ((heq b hb).trans (e.apply_symm_apply _).symm)
    let s' := SingularSimplex.ofMap (E'.comp (SingularSimplex.toMap s))
    have hs' : IsAffineSimplex ψ p s' := fun w hw => by
      refine Eq.trans ?_ (congrArg e.symm (hs w hw))
      exact DFunLike.congr_fun (SingularSimplex.toMap_ofMap _) w
    have hu' : (cocycleTransport ℂ E (2 * d) u).1 ∈ relativeCochains ℂ X ℂ
        {ψ ⟨0, mem_ball_self one_pos⟩}ᶜ (2 * d) :=
      mem_relativeCochains_iff_forall.2 fun τ hτ =>
        mem_relativeCochains_iff_forall.1 hu _ fun t => by
          rw [SingularSimplex.toMap_ofMap]
          exact fun ht => hτ t (e.injective (ht.trans (e.apply_symm_apply _).symm))
    have hcount := h.countsPoint_integral hψ isOpen_ball (mem_ball_self one_pos) Subset.rfl hf
      hfs' heq' p hp s' hs' (cocycleTransport ℂ E (2 * d) u) hu'
    have hT : cohomologyRingTransport ℂ E (ComplexCohomology.of (2 * d) (Submodule.Quotient.mk u)) =
        ComplexCohomology.of (2 * d) (Submodule.Quotient.mk (cocycleTransport ℂ E (2 * d) u)) :=
      cohomologyRingTransport_of E (2 * d) _
    have hval : (cocycleTransport ℂ E (2 * d) u).1 s' = u.1 s := by
      refine congrArg u.1 ?_
      beta_reduce
      rw [SingularSimplex.toMap_ofMap, ← ContinuousMap.comp_assoc,
        show E.comp E' = ContinuousMap.id Y from ContinuousMap.ext e.apply_symm_apply,
        ContinuousMap.id_comp, SingularSimplex.ofMap_toMap]
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hT, ← hval]
    exact hcount

/-- **Cycles with the classes of the charts compute the integral** of a compact orbifold in `Type`,
up to their multiplicity. -/
theorem integral_eq_evalCycle {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {weight : X → ℕ} {chart : X → OrbifoldChart d X} (h : IsOrbifoldAtlas weight chart)
    (hd : d ≠ 0) {z : singularChain X (2 * d)} {L : ℤ} (hL : L ≠ 0)
    (hz : singularChainBoundary X (2 * d) z = 0) (hc : ∀ x, (chart x).IsChartClass z L) :
    h.integral = (L : ℂ)⁻¹ • evalCycle z hz := by
  refine (h.eq_integral_of_forall_countsPoint hd (fun k a hk => ?_)
    fun φ hφ f hf hfs heq p hp s hs u hu => ?_).symm
  · rw [LinearMap.smul_apply, evalCycle_of_ne _ _ hk, smul_zero]
  set x := φ ⟨0, mem_ball_self one_pos⟩ with hx
  obtain ⟨σ, hσ, hor⟩ := exists_ballSimplex hφ hp
  obtain ⟨N, hN, hrel⟩ := OrbifoldChart.exists_homologousRel_of_lift (ballChart φ hφ) (chart x)
    (fun a b hab =>
      hφ.injective (((ballChart_map hφ a).symm.trans hab).trans (ballChart_map hφ b)))
    hz (hc x) isOpen_ball (mem_ball_self one_pos) Subset.rfl hf hfs
    (fun b hb => (heq b hb).trans (ballChart_map hφ ⟨b, hb⟩).symm)
    ((h.apply_zero x).trans (ballChart_map hφ ⟨0, mem_ball_self one_pos⟩).symm) hor
  rw [h.natCard_group x] at hrel
  have h1 := mul_linearCombination_eq_of_homologousRel (ContinuousMap.id X) Function.injective_id
    (ballChart φ hφ).map hN hrel u.2
    (by rwa [show (ballChart φ hφ).map ⟨0, (ballChart φ hφ).zero_mem⟩ = x from ballChart_map hφ _])
    (fun t => (toMap_eq_of_isAffineSimplex hs (fun t => σ t) hσ t).trans
      (ballChart_map hφ (σ t)).symm)
  rw [show singularChainTransport (ContinuousMap.id X) (2 * d) z = z by
    simp only [singularChainTransport, ContinuousMap.id_comp, SingularSimplex.ofMap_toMap]
    exact Finsupp.mapDomain_id] at h1
  rw [LinearMap.smul_apply, evalCycle_of_mk, smul_eq_mul, mul_comm _ (weight x : ℂ),
    mul_left_comm, h1, ← mul_assoc, inv_mul_cancel₀ (Int.cast_ne_zero.2 hL), one_mul]

/-- **The integral of a compact orbifold in `Type` is evaluation on a cycle with duality on every
open set**, divided by a multiplicity. -/
theorem exists_integral_eq_evalCycle {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {weight : X → ℕ} {chart : X → OrbifoldChart d X} (h : IsOrbifoldAtlas weight chart)
    (hd : d ≠ 0) :
    ∃ (z : singularChain X (2 * d)) (L : ℤ) (hz : singularChainBoundary X (2 * d) z = 0),
      L ≠ 0 ∧ (∀ W : Set X, IsOpen W → IsCycleDualityOn z W) ∧
        h.integral = (L : ℂ)⁻¹ • evalCycle z hz := by
  obtain ⟨z, L, hL, hz, hc⟩ := h.exists_fundamentalCycle
  exact ⟨z, L, hz, hL, fun W hW => h.isCycleDualityOn hd hL hz hc hW,
    h.integral_eq_evalCycle hd hL hz hc⟩

end IsOrbifoldAtlas

end StableMappingClass.Moduli
