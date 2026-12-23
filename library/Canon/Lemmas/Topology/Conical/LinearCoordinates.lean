import Canon.Lemmas.Topology.Conical.Calculus
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Conical smoothness in linear coordinates of the cones

A cone in a normed space gives linear coordinates on an open cone.  A map between basics which is
smooth in such coordinates, and takes the cone-locus into the cone-locus, is `C^k` along the
cone-locus for every `k`.

## Main definitions

* `Topology.OpenCone.IsLinear θ`: `θ` gives linear coordinates on an open cone.

## Main results

* `Topology.ConicallyContDiffAlong.of_isLinear`
-/

open Set Filter
open scoped NNReal

noncomputable section

namespace Topology

variable {Y Z V V' : Type} [TopologicalSpace Y] [TopologicalSpace Z] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- The map `θ` gives linear coordinates on the open cone `C(Y)`: it is a closed embedding in a
normed space and takes the scaling to the multiplication by numbers. -/
structure OpenCone.IsLinear (θ : OpenCone Y → V) : Prop where
  isClosedEmbedding : IsClosedEmbedding θ
  map_scale (t : ℝ≥0) (c : OpenCone Y) : θ (OpenCone.scale t c) = (t : ℝ) • θ c

/-- The map of the open cone `C(Y)` that extends the map `σ` of `Y` linearly. -/
def OpenCone.extend (σ : Y → V) : OpenCone Y → V :=
  Quotient.lift (Sum.elim (fun _ => 0) fun p => (p.1 : ℝ) • σ p.2) fun a b h => by
    rcases h with rfl | ⟨ha, hb⟩
    · rfl
    · rcases a with _ | a <;> rcases b with _ | b <;> simp_all

/-- Embeddings of compact spaces in unit spheres give linear coordinates of their cones. -/
theorem OpenCone.isLinear_extend [CompactSpace Y] {σ : Y → V} (hσ : Continuous σ)
    (hi : Function.Injective σ) (h : ∀ y, ‖σ y‖ = 1) : OpenCone.IsLinear (OpenCone.extend σ) := by
  have hn (c : OpenCone Y) : ‖OpenCone.extend σ c‖ = OpenCone.radius c := by
    rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, y, -, rfl⟩
    · exact norm_zero
    · exact (norm_smul _ _).trans (by simp [h])
  have hc : Continuous (OpenCone.extend σ) := OpenCone.continuous_iff.2 <|
    (NNReal.continuous_coe.comp continuous_fst).smul (hσ.comp continuous_snd)
  refine ⟨.of_continuous_injective_isClosedMap hc (fun c d hcd => ?_) ?_, fun t c => ?_⟩
  · have hr := congrArg norm hcd
    rw [hn, hn, NNReal.coe_inj] at hr
    rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, y, ht, rfl⟩
    · exact (OpenCone.radius_eq_zero_iff.1 hr.symm).symm
    rcases OpenCone.eq_apex_or_eq_mk d with rfl | ⟨s, z, hs, rfl⟩
    · exact OpenCone.radius_eq_zero_iff.1 hr
    obtain rfl : t = s := hr
    exact congrArg (OpenCone.mk t) (hi (smul_right_injective V (NNReal.coe_pos.2 ht).ne' hcd))
  · refine (isProperMap_iff_isCompact_preimage.2 ⟨hc, fun s hs => ?_⟩).isClosedMap
    obtain ⟨r, hr⟩ := hs.isBounded.exists_norm_le
    refine (OpenCone.isCompact_radius_le r.toNNReal).of_isClosed_subset (hs.isClosed.preimage hc)
      fun c hc => ?_
    exact NNReal.coe_le_coe.1 ((hn c).symm.trans_le ((hr _ hc).trans (Real.le_coe_toNNReal r)))
  · rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨s, y, -, rfl⟩
    · exact (smul_zero _).symm
    · exact (congrArg (· • σ y) (NNReal.coe_mul t s)).trans (mul_smul _ _ _)

theorem OpenCone.IsLinear.map_apex {θ : OpenCone Y → V} (hθ : OpenCone.IsLinear θ) :
    θ OpenCone.apex = 0 := by
  simpa using hθ.map_scale 0 OpenCone.apex

variable {θ : OpenCone Y → V} {θ' : OpenCone Z → V'}

/-- The difference quotients of a map that is smooth in linear coordinates tend to the value of its
derivative. -/
theorem tendsto_coneQuotient_of_isLinear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set (E × OpenCone Y)}
    {g : E × OpenCone Y → F × OpenCone Z} {f : E × V → F × V'} (hθ : OpenCone.IsLinear θ)
    (hθ' : OpenCone.IsLinear θ') (hf : ∀ x ∈ U, f (x.1, θ x.2) = ((g x).1, θ' (g x).2))
    (hg : ∀ p, (p, OpenCone.apex) ∈ U → (g (p, OpenCone.apex)).2 = OpenCone.apex)
    {L : E × V →L[ℝ] F × V'} (x : (E × E) × OpenCone Y) (hx : HasStrictFDerivAt f L (x.1.1, 0)) :
    Tendsto (fun q => ((coneQuotient g q).1, θ' (coneQuotient g q).2)) (𝓝[quotientDomain U] (0, x))
      (𝓝 (L (x.1.2, θ x.2))) := by
  let m (q : ℝ≥0 × ((E × E) × OpenCone Y)) : ℝ≥0 × (((E × V) × E × V) × OpenCone PEmpty.{1}) :=
    (q.1, ((q.2.1.1, 0), q.2.1.2, θ q.2.2), OpenCone.apex)
  have hm : Tendsto m (𝓝[quotientDomain U] (0, x)) (𝓝[quotientDomain univ]
      (0, ((x.1.1, 0), x.1.2, θ x.2), OpenCone.apex)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun q hq =>
      ⟨hq.1, trivial, trivial⟩⟩
    have hc : Continuous m := by
      have := hθ.isClosedEmbedding.continuous
      fun_prop
    exact (hc.tendsto _).mono_left inf_le_left
  refine ((tendsto_smul_sub_smul hx univ (x.1.2, θ x.2) OpenCone.apex).comp hm).congr' ?_
  refine eventually_nhdsWithin_of_forall fun q ⟨hq, hp, hr⟩ => ?_
  have h₁ := hf _ hp
  have h₂ := hf _ hr
  rw [hg _ hp, hθ.map_apex, hθ'.map_apex] at h₁
  simp only [coneRay, hθ.map_scale] at h₂
  simp only [Function.comp_apply, m, coneQuotient, coneRay, hθ'.map_scale, Prod.smul_mk,
    Prod.mk_add_mk, zero_add, h₁, h₂, Prod.mk_sub_mk, sub_zero, NNReal.coe_inv]

/-- **A map which is smooth in linear coordinates of the cones**, and takes the cone-locus into the
cone-locus, is `C^k` along the cone-locus for every `k`. -/
theorem ConicallyContDiffAlong.of_isLinear [CompactSpace Y] (hθ : OpenCone.IsLinear θ)
    (hθ' : OpenCone.IsLinear θ') {k : ℕ} :
    ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
      {U : Set (E × OpenCone Y)} {g : E × OpenCone Y → F × OpenCone Z} {O : Set (E × V)}
      {f : E × V → F × V'}, IsOpen U → IsOpen O → ContDiffOn ℝ (⊤ : ℕ∞) f O →
      (∀ x ∈ U, (x.1, θ x.2) ∈ O ∧ f (x.1, θ x.2) = ((g x).1, θ' (g x).2)) →
      (∀ p, (p, OpenCone.apex) ∈ U → (g (p, OpenCone.apex)).2 = OpenCone.apex) →
        ConicallyContDiffAlong k E F U g := by
  have hcont : ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
      [NormedSpace ℝ F] {U : Set (E × OpenCone Y)} {g : E × OpenCone Y → F × OpenCone Z}
      {O : Set (E × V)} {f : E × V → F × V'}, ContDiffOn ℝ (⊤ : ℕ∞) f O →
      (∀ x ∈ U, (x.1, θ x.2) ∈ O ∧ f (x.1, θ x.2) = ((g x).1, θ' (g x).2)) →
        ContinuousOn g U := by
    intro E F _ _ _ _ U g O f hf h
    refine (IsEmbedding.id.prodMap hθ'.isClosedEmbedding.isEmbedding).continuousOn_iff.2 ?_
    refine ContinuousOn.congr (hf.continuousOn.comp (f := fun x : E × OpenCone Y => (x.1, θ x.2))
      ?_ fun x hx => (h x hx).1) fun x hx => (h x hx).2.symm
    exact (continuous_fst.prodMk (hθ.isClosedEmbedding.continuous.comp continuous_snd)).continuousOn
  induction k with
  | zero => exact fun _ _ hf h _ => hcont hf h
  | succ k ih =>
    intro E F _ _ _ _ U g O f hU hO hf h hg
    have : Nonempty (OpenCone Z) := ⟨OpenCone.apex⟩
    have hO' (p : E) (hp : (p, OpenCone.apex) ∈ U) : (p, 0) ∈ O := hθ.map_apex ▸ (h _ hp).1
    have ht (x : (E × E) × OpenCone Y) (hx : (x.1.1, OpenCone.apex) ∈ U) :=
      tendsto_coneQuotient_of_isLinear hθ hθ' (fun x hx => (h x hx).2) hg x
        ((hf.contDiffAt (hO.mem_nhds (hO' _ hx))).hasStrictFDerivAt (by simp))
    have hr (x : (E × E) × OpenCone Y) (hx : (x.1.1, OpenCone.apex) ∈ U) :
        (fderiv ℝ f (x.1.1, 0) (x.1.2, θ x.2)).2 ∈ range θ' := by
      have := neBot_quotientDomain hU hx
      exact hθ'.isClosedEmbedding.isClosed_range.mem_of_tendsto ((continuous_snd.tendsto _).comp
        (ht x hx)) (Eventually.of_forall fun q => mem_range_self _)
    choose! c hc using hr
    refine ⟨hcont hf h, hg, fun x => (((g (x.1.1, OpenCone.apex)).1,
      (fderiv ℝ f (x.1.1, 0) (x.1.2, θ x.2)).1), c x), ?_, fun x hx => ⟨rfl, ?_⟩⟩
    · refine ih (O := {y | (y.1.1, 0) ∈ O}) (f := fun y => (((f (y.1.1, 0)).1,
        (fderiv ℝ f (y.1.1, 0) (y.1.2, y.2)).1), (fderiv ℝ f (y.1.1, 0) (y.1.2, y.2)).2))
        (hU.preimage (by fun_prop)) (hO.preimage (by fun_prop)) ?_ (fun x hx => ?_) fun p hp => ?_
      · have h₁ : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : (E × E) × V => f (y.1.1, 0))
            {y | (y.1.1, 0) ∈ O} := hf.comp (by fun_prop) fun y hy => hy
        have h₂ : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : (E × E) × V =>
            fderiv ℝ f (y.1.1, 0) (y.1.2, y.2)) {y | (y.1.1, 0) ∈ O} :=
          ((hf.fderiv_of_isOpen hO (by simp)).comp (f := fun y : (E × E) × V => (y.1.1, (0 : V)))
            (by fun_prop) fun y hy => hy).clm_apply (by fun_prop)
        exact (h₁.fst.prodMk h₂.fst).prodMk h₂.snd
      · have h₁ := (h _ hx).2
        rw [hθ.map_apex] at h₁
        exact ⟨hO' _ hx, Prod.ext (Prod.ext (congrArg Prod.fst h₁ :) rfl) (hc x hx).symm⟩
      · refine hθ'.isClosedEmbedding.injective ((hc _ hp).trans ?_)
        have h₁ : HasFDerivAt (fun e : E => (f (e, 0)).2) ((ContinuousLinearMap.snd ℝ F V').comp
            ((fderiv ℝ f (p.1, 0)).comp (ContinuousLinearMap.inl ℝ E V))) p.1 :=
          hasFDerivAt_snd.comp p.1 (HasFDerivAt.comp (g := f) p.1 ((hf.contDiffAt (hO.mem_nhds
            (hO' _ hp))).differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_left p.1 0))
        have h₂ := h₁.unique ((hasFDerivAt_const (0 : V') p.1).congr_of_eventuallyEq ?_)
        · rw [hθ.map_apex, hθ'.map_apex]
          exact DFunLike.congr_fun h₂ p.2
        · filter_upwards [(hU.preimage (f := fun e : E => (e, (OpenCone.apex : OpenCone Y)))
            (by fun_prop)).mem_nhds hp] with e he
          have h₃ := (h _ he).2
          rw [hθ.map_apex, hg _ he, hθ'.map_apex] at h₃
          exact congrArg Prod.snd h₃
    · refine ((IsInducing.id.prodMap hθ'.isClosedEmbedding.isInducing).tendsto_nhds_iff).2 ?_
      exact (ht x hx).trans_eq (congrArg 𝓝 (Prod.ext rfl (hc x hx).symm))

end Topology
