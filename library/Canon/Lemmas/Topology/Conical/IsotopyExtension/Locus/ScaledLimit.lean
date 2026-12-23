/-
Maps with a scaled limit along a fixed cone-locus.
-/
import Canon.Lemmas.Topology.Conical.Radial

/-!
# Scaled limits along a fixed cone-locus

Let `g` be a map of basics which takes the cone-locus to itself by a linear map `A`.  Its scaled
map at time `t` sends `(p, c)` to `g (p, t c)`, moved back by `A p` and divided by `t`.  If the
scaled maps tend, jointly in all variables, to a continuous limit as `t → 0`, then `g` is `C^k`
along the cone-locus for every `k`: the limit is homogeneous in the cone coordinate, so that all
further derivatives are read off from it and need no smoothness.  Conversely a map which is `C^1`
along the cone-locus and fixes it has such a limit.

## Main definitions

* `Topology.Conical.HasScaledLimit A U g D`: `D` is the limit of the scaled maps of `g`.

## Main results

* `Topology.Conical.HasScaledLimit.along`: `C^k` along the cone-locus for every `k`.
* `Topology.Conical.hasScaledLimit_of_along`: the limit of a map which is `C^1` along it.
* `Topology.Conical.HasScaledLimit.map_scale`: the limit is homogeneous.
-/

open Set Filter
open scoped NNReal Topology

noncomputable section

namespace Topology.Conical

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {P F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The scaled map at the time `q.1`. -/
def scaled (A : P →L[ℝ] F) (g : P × OpenCone Y → F × OpenCone Z)
    (q : ℝ≥0 × (P × OpenCone Y)) : F × OpenCone Z :=
  ((q.1 : ℝ)⁻¹ • ((g (q.2.1, OpenCone.scale q.1 q.2.2)).1 - A q.2.1),
    OpenCone.scale q.1⁻¹ (g (q.2.1, OpenCone.scale q.1 q.2.2)).2)

/-- Where the scaled maps of a map defined on `U` are defined. -/
abbrev scaledDomain (U : Set (P × OpenCone Y)) : Set (ℝ≥0 × (P × OpenCone Y)) :=
  {q | 0 < q.1 ∧ (q.2.1, OpenCone.scale q.1 q.2.2) ∈ U}

/-- The scaled maps of `g`, which takes the cone-locus to itself by `A`, tend to `D`. -/
structure HasScaledLimit (A : P →L[ℝ] F) (U : Set (P × OpenCone Y))
    (g : P × OpenCone Y → F × OpenCone Z) (D : P × OpenCone Y → F × OpenCone Z) : Prop where
  apex : ∀ p, (p, OpenCone.apex) ∈ U → g (p, OpenCone.apex) = (A p, OpenCone.apex)
  continuousOn_limit : ContinuousOn D {x | (x.1, OpenCone.apex) ∈ U}
  tendsto : ∀ x : P × OpenCone Y, (x.1, OpenCone.apex) ∈ U →
    Tendsto (scaled A g) (𝓝[scaledDomain U] ((0 : ℝ≥0), x)) (𝓝 (D x))

variable {A : P →L[ℝ] F} {U : Set (P × OpenCone Y)} {g D : P × OpenCone Y → F × OpenCone Z}

omit [NormedSpace ℝ P] in
/-- Near the cone-locus in an open set the scaled maps are defined at small times. -/
theorem eventually_mem_scaledDomain [CompactSpace Y] (hU : IsOpen U) {x : P × OpenCone Y}
    (hx : (x.1, OpenCone.apex) ∈ U) :
    ∀ᶠ q : ℝ≥0 × (P × OpenCone Y) in 𝓝 ((0 : ℝ≥0), x),
      (q.2.1, OpenCone.scale q.1 q.2.2) ∈ U := by
  have h : Tendsto (fun q : ℝ≥0 × (P × OpenCone Y) => (q.2.1, OpenCone.scale q.1 q.2.2))
      (𝓝 ((0 : ℝ≥0), x)) (𝓝 (x.1, OpenCone.apex)) :=
    (continuous_snd.fst.prodMk (continuous_scale₂.comp
      (continuous_fst.prodMk continuous_snd.snd))).tendsto' _ _ (by simp)
  exact h.eventually_mem (hU.mem_nhds hx)

omit [NormedSpace ℝ P] in
theorem tendsto_time_scaledDomain [CompactSpace Y] (hU : IsOpen U) {x : P × OpenCone Y}
    (hx : (x.1, OpenCone.apex) ∈ U) :
    Tendsto (fun t : ℝ≥0 => (t, x)) (𝓝[>] 0) (𝓝[scaledDomain U] ((0 : ℝ≥0), x)) := by
  have h : Tendsto (fun t : ℝ≥0 => (t, x)) (𝓝[>] 0) (𝓝 ((0 : ℝ≥0), x)) :=
    ((continuous_id.prodMk continuous_const).tendsto' _ _ rfl).mono_left inf_le_left
  refine tendsto_nhdsWithin_iff.2 ⟨h, ?_⟩
  filter_upwards [self_mem_nhdsWithin, h.eventually (eventually_mem_scaledDomain hU hx)]
    with t ht ht'
  exact ⟨ht, ht'⟩

/-- The limit vanishes on the cone-locus. -/
theorem HasScaledLimit.limit_apex [CompactSpace Y] [T2Space Z] (h : HasScaledLimit A U g D)
    (hU : IsOpen U) {p : P} (hp : (p, OpenCone.apex) ∈ U) :
    D (p, OpenCone.apex) = (0, OpenCone.apex) := by
  refine tendsto_nhds_unique ((h.tendsto (p, OpenCone.apex) hp).comp
    (tendsto_time_scaledDomain hU hp)) (tendsto_const_nhds.congr fun t => ?_)
  simp [scaled, h.apex p hp]

/-- The limit is homogeneous in the cone coordinate. -/
theorem HasScaledLimit.map_scale [CompactSpace Y] [T2Space Z] (h : HasScaledLimit A U g D)
    (hU : IsOpen U) {x : P × OpenCone Y} (hx : (x.1, OpenCone.apex) ∈ U) (r : ℝ≥0) :
    D (x.1, OpenCone.scale r x.2) = ((r : ℝ) • (D x).1, OpenCone.scale r (D x).2) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [h.limit_apex hU hx]
  refine tendsto_nhds_unique ((h.tendsto (x.1, OpenCone.scale r x.2) hx).comp
    (tendsto_time_scaledDomain hU hx)) ?_
  have hr' : Tendsto (fun t : ℝ≥0 => r * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto' _ _
      (mul_zero r)).mono_left inf_le_left, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos (pos_of_ne_zero hr) ht
  have hlim := ((h.tendsto x hx).comp (tendsto_time_scaledDomain hU hx)).comp hr'
  refine (((continuous_fst.const_smul (r : ℝ)).prodMk
    ((OpenCone.continuous_scale r).comp continuous_snd)).tendsto (D x)).comp hlim
      |>.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (t : ℝ) ≠ 0 := (NNReal.coe_pos.2 ht).ne'
  have hr0 : (r : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hr
  refine Prod.ext ?_ ?_
  · simp only [Function.comp_apply, Pi.smul_apply, scaled, NNReal.coe_mul, OpenCone.scale_scale,
      mul_comm t r]
    rw [smul_smul, mul_inv, ← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
  · simp only [Function.comp_apply, scaled, OpenCone.scale_scale, mul_comm t r]
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hr, one_mul]

/-- The map with a given homogeneous part, linear in the Euclidean coordinate, is `C^k` along the
cone-locus for every `k`. -/
theorem along_homogeneous [CompactSpace Y] {V : Set P} (hV : IsOpen V)
    (hD : ContinuousOn D (Prod.fst ⁻¹' V))
    (h0 : ∀ p ∈ V, D (p, OpenCone.apex) = (0, OpenCone.apex))
    (hhom : ∀ x : P × OpenCone Y, x.1 ∈ V → ∀ r : ℝ≥0,
      D (x.1, OpenCone.scale r x.2) = ((r : ℝ) • (D x).1, OpenCone.scale r (D x).2)) {k : ℕ} :
    ∀ {P' F' : Type} [NormedAddCommGroup P'] [NormedSpace ℝ P'] [NormedAddCommGroup F']
      [NormedSpace ℝ F'] (π : P' →L[ℝ] P) (B : P' →L[ℝ] F') (ι : F →L[ℝ] F')
      {U : Set (P' × OpenCone Y)}, MapsTo (fun x => π x.1) U V →
        ConicallyContDiffAlong k P' F' U
          fun x => (B x.1 + ι (D (π x.1, x.2)).1, (D (π x.1, x.2)).2) := by
  have hcont : ∀ {P' F' : Type} [NormedAddCommGroup P'] [NormedSpace ℝ P'] [NormedAddCommGroup F']
      [NormedSpace ℝ F'] (π : P' →L[ℝ] P) (B : P' →L[ℝ] F') (ι : F →L[ℝ] F')
      {U : Set (P' × OpenCone Y)}, MapsTo (fun x => π x.1) U V →
        ContinuousOn (fun x => (B x.1 + ι (D (π x.1, x.2)).1, (D (π x.1, x.2)).2)) U := by
    intro P' F' _ _ _ _ π B ι U hU
    have h := hD.comp ((π.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn hU
    exact ((B.continuous.comp continuous_fst).continuousOn.add
      (ι.continuous.comp_continuousOn (continuous_fst.comp_continuousOn h))).prodMk
        (continuous_snd.comp_continuousOn h)
  induction k with
  | zero => exact fun π B ι _ hU => hcont π B ι hU
  | succ k ih =>
    intro P' F' _ _ _ _ π B ι U hU
    refine ⟨hcont π B ι hU, fun p hp => by simp [h0 _ (hU hp)],
      fun x => ((B.prodMap B) x.1 + (ContinuousLinearMap.inr ℝ F' F').comp ι
        (D (π.comp (ContinuousLinearMap.fst ℝ P' P') x.1, x.2)).1,
        (D (π.comp (ContinuousLinearMap.fst ℝ P' P') x.1, x.2)).2),
      ih _ (B.prodMap B) _ fun x hx => hU hx, fun x hx => ?_⟩
    have hx' : π x.1.1 ∈ V := hU hx
    refine ⟨?_, ?_⟩
    · show B x.1.1 + 0 = B x.1.1 + ι (D (π x.1.1, OpenCone.apex)).1
      simp [h0 _ hx']
    show Tendsto _ _ (𝓝 (B x.1.2 + ι (D (π x.1.1, x.2)).1, (D (π x.1.1, x.2)).2))
    let a : ℝ≥0 × ((P' × P') × OpenCone Y) → P × OpenCone Y := fun q =>
      (π (q.2.1.1 + (q.1 : ℝ) • q.2.1.2), q.2.2)
    have hac : Continuous a := by fun_prop
    have hlim : Tendsto (fun q => (B q.2.1.2 + ι (D (a q)).1, (D (a q)).2))
        (𝓝[quotientDomain U] ((0 : ℝ≥0), x))
        (𝓝 (B x.1.2 + ι (D (π x.1.1, x.2)).1, (D (π x.1.1, x.2)).2)) := by
      have hat : Tendsto a (𝓝[quotientDomain U] ((0 : ℝ≥0), x)) (𝓝 (π x.1.1, x.2)) :=
        (hac.tendsto' _ _ (by simp [a])).mono_left inf_le_left
      have hDx := (hD.continuousAt ((hV.preimage continuous_fst).mem_nhds
        (show (π x.1.1, x.2) ∈ Prod.fst ⁻¹' V from hx'))).tendsto.comp hat
      have hB : Tendsto (fun q : ℝ≥0 × ((P' × P') × OpenCone Y) => B q.2.1.2)
          (𝓝[quotientDomain U] ((0 : ℝ≥0), x)) (𝓝 (B x.1.2)) :=
        ((B.continuous.comp continuous_snd.fst.snd).tendsto' _ _ rfl).mono_left inf_le_left
      exact (hB.add ((ι.continuous.tendsto _).comp
        ((continuous_fst.tendsto _).comp hDx))).prodMk_nhds
        ((continuous_snd.tendsto _).comp hDx)
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun q hq => ?_)
    have ht : (q.1 : ℝ) ≠ 0 := (NNReal.coe_pos.2 hq.1).ne'
    have hq' : π (coneRay q).1 ∈ V := hU hq.2.2
    simp only [coneQuotient, coneRay] at hq' ⊢
    rw [hhom (π (q.2.1.1 + (q.1 : ℝ) • q.2.1.2), q.2.2) hq', h0 _ (hU hq.2.1)]
    refine Prod.ext ?_ ?_
    · simp [a, map_add, map_smul, smul_add, inv_smul_smul₀ ht, add_assoc]
    · simp [a, OpenCone.scale_scale, inv_mul_cancel₀ hq.1.ne']

/-- A map with a scaled limit is `C^k` along the cone-locus for every `k`. -/
theorem HasScaledLimit.along [CompactSpace Y] [T2Space Z] (h : HasScaledLimit A U g D)
    (hU : IsOpen U) (hg : ContinuousOn g U) : ∀ k, ConicallyContDiffAlong k P F U g
  | 0 => hg
  | k + 1 => by
    let V : Set P := {p | (p, OpenCone.apex) ∈ U}
    have hV : IsOpen V := hU.preimage (continuous_id.prodMk continuous_const)
    refine ⟨hg, fun p hp => by rw [h.apex p hp],
      fun x => ((A.prodMap A) x.1 + ContinuousLinearMap.inr ℝ F F
        (D (ContinuousLinearMap.fst ℝ P P x.1, x.2)).1,
        (D (ContinuousLinearMap.fst ℝ P P x.1, x.2)).2),
      along_homogeneous hV h.continuousOn_limit (fun p hp => h.limit_apex hU hp)
        (fun x hx r => h.map_scale hU hx r) (ContinuousLinearMap.fst ℝ P P) (A.prodMap A)
        (ContinuousLinearMap.inr ℝ F F) fun x hx => hx, fun x hx => ⟨?_, ?_⟩⟩
    · show A x.1.1 + 0 = _
      rw [h.apex _ hx, add_zero]
    show Tendsto _ _ (𝓝 (A x.1.2 + (D (x.1.1, x.2)).1, (D (x.1.1, x.2)).2))
    let a : ℝ≥0 × ((P × P) × OpenCone Y) → ℝ≥0 × (P × OpenCone Y) := fun q =>
      (q.1, (q.2.1.1 + (q.1 : ℝ) • q.2.1.2, q.2.2))
    have hac : Continuous a := by fun_prop
    have hat : Tendsto a (𝓝[quotientDomain U] ((0 : ℝ≥0), x))
        (𝓝[scaledDomain U] ((0 : ℝ≥0), (x.1.1, x.2))) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨(hac.tendsto' _ _ (by simp [a])).mono_left inf_le_left, ?_⟩
      exact eventually_nhdsWithin_of_forall fun q hq => ⟨hq.1, hq.2.2⟩
    have hA : Tendsto (fun q : ℝ≥0 × ((P × P) × OpenCone Y) => A q.2.1.2)
        (𝓝[quotientDomain U] ((0 : ℝ≥0), x)) (𝓝 (A x.1.2)) :=
      ((A.continuous.comp continuous_snd.fst.snd).tendsto' _ _ rfl).mono_left inf_le_left
    have hs := (h.tendsto (x.1.1, x.2) hx).comp hat
    refine ((hA.add ((continuous_fst.tendsto _).comp hs)).prodMk_nhds
      ((continuous_snd.tendsto _).comp hs)).congr'
        (eventually_nhdsWithin_of_forall fun q hq => ?_)
    have ht : (q.1 : ℝ) ≠ 0 := (NNReal.coe_pos.2 hq.1).ne'
    simp only [coneQuotient, coneRay, scaled, Function.comp_apply, a, h.apex _ hq.2.1]
    refine Prod.ext ?_ rfl
    rw [map_add, map_smul, sub_add_eq_sub_sub, smul_sub, inv_smul_smul₀ ht, add_sub_cancel]

/-- A map which fixes the cone-locus and is `C^1` along it has a scaled limit. -/
theorem hasScaledLimit_of_along (hU : IsOpen U) (h : ConicallyContDiffAlong 1 P F U g)
    (hap : ∀ p, (p, OpenCone.apex) ∈ U → g (p, OpenCone.apex) = (A p, OpenCone.apex)) :
    ∃ D, HasScaledLimit A U g D := by
  obtain ⟨-, -, Dg, hDc, hD⟩ := h
  refine ⟨fun x => ((Dg ((x.1, 0), x.2)).1.2, (Dg ((x.1, 0), x.2)).2), hap, ?_, fun x hx => ?_⟩
  · have hc : Continuous fun x : P × OpenCone Y => (((x.1, (0 : P)), x.2) : (P × P) × OpenCone Y) :=
      by fun_prop
    have h' := (show ContinuousOn Dg _ from hDc).comp hc.continuousOn fun x hx => hx
    exact (h'.fst.snd).prodMk h'.snd
  let a : ℝ≥0 × (P × OpenCone Y) → ℝ≥0 × ((P × P) × OpenCone Y) := fun q =>
    (q.1, ((q.2.1, 0), q.2.2))
  have hat : Tendsto a (𝓝[scaledDomain U] ((0 : ℝ≥0), x))
      (𝓝[quotientDomain U] ((0 : ℝ≥0), ((x.1, 0), x.2))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous a).tendsto' _ _ rfl).mono_left
      inf_le_left, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((hU.preimage
        (continuous_snd.fst.prodMk continuous_const)).mem_nhds
        (show ((0 : ℝ≥0), x) ∈ (fun q : ℝ≥0 × (P × OpenCone Y) => (q.2.1, OpenCone.apex)) ⁻¹' U
          from hx))] with q h1 h2
    exact ⟨h1.1, h2, by simpa [a, coneRay] using h1.2⟩
  refine ((hD ((x.1, 0), x.2) hx).2.comp hat).congr'
    ?_
  filter_upwards [hat.eventually self_mem_nhdsWithin] with q hq
  simp [a, coneQuotient, coneRay, scaled, hap _ hq.2.1]

end Topology.Conical
