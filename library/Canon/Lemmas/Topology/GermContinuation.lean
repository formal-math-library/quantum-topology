/-
Continuation of germs over a simply connected space.
-/
import Mathlib.Topology.Germ
import Mathlib.Topology.Homotopy.Lifting

/-!
# Continuation of germs over a simply connected space

Let `P x f` be a property of a map `f : X → Y` near the point `x` such that every germ with this
property extends, in exactly one way, to each member of an open cover of `X`. The germs with the
property then form a covering space of `X`. If `X` is simply connected, every such germ is
therefore the germ of a map with the property everywhere.

* `GermContinuation.exists_continuation`: the global map.
-/

open Filter Set Function Topology

namespace GermContinuation

variable {X Y : Type*} [TopologicalSpace X] {P : X → (X → Y) → Prop}

/-- The space of the germs with the property `P`. -/
@[ext]
structure Germs (P : X → (X → Y) → Prop) where
  /-- The point. -/
  base : X
  /-- The germ at the point. -/
  germ : (𝓝 base).Germ Y
  /-- The germ is that of a map with the property. -/
  admissible : ∃ f : X → Y, P base f ∧ (f : (𝓝 base).Germ Y) = germ

namespace Germs

/-- The germs of one map with the property on an open set form a basic open set. -/
instance : TopologicalSpace (Germs P) :=
  .generateFrom {s | ∃ (U : Set X) (f : X → Y), IsOpen U ∧ (∀ z ∈ U, P z f) ∧
    s = {p | p.base ∈ U ∧ (f : (𝓝 p.base).Germ Y) = p.germ}}

end Germs

/-- Near a germ of a map with the property on an open set are only germs of this map. -/
theorem isOpen_germsOn {U : Set X} {f : X → Y} (hU : IsOpen U) (hf : ∀ z ∈ U, P z f) :
    IsOpen {p : Germs P | p.base ∈ U ∧ (f : (𝓝 p.base).Germ Y) = p.germ} :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, f, hU, hf, rfl⟩

/-- **Continuation of germs.** A germ with a property that extends uniquely to each member of an
open cover of a simply connected space is the germ of a map with the property everywhere.

The hypothesis `hext` says that near every point there is an open set `U` on which each germ at
a point of `U` is that of a map with the property on `U`, and two such maps with one germ at a
point of `U` agree on `U`. -/
theorem exists_continuation [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hcongr : ∀ x f g, f =ᶠ[𝓝 x] g → P x f → P x g)
    (hext : ∀ x₀, ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧
      (∀ y ∈ U, ∀ f, P y f → ∃ g : X → Y, g =ᶠ[𝓝 y] f ∧ ∀ z ∈ U, P z g) ∧
      ∀ f g : X → Y, (∀ z ∈ U, P z f) → (∀ z ∈ U, P z g) →
        ∀ y ∈ U, f =ᶠ[𝓝 y] g → EqOn f g U)
    {x₀ : X} {f₀ : X → Y} (h₀ : P x₀ f₀) :
    ∃ F : X → Y, (∀ x, P x F) ∧ F =ᶠ[𝓝 x₀] f₀ := by
  have hbase : Continuous (Germs.base (P := P)) := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    rw [ContinuousAt, (nhds_basis_opens _).tendsto_right_iff]
    rintro V ⟨hpV, hV⟩
    obtain ⟨f, hf, hfp⟩ := p.admissible
    obtain ⟨U, hU, hpU, he, -⟩ := hext p.base
    obtain ⟨g, hg, hgP⟩ := he p.base hpU f hf
    refine Filter.mem_of_superset
      ((isOpen_germsOn (hU.inter hV) fun z hz => hgP z hz.1).mem_nhds
        ⟨⟨hpU, hpV⟩, (Germ.coe_eq.2 hg).trans hfp⟩) fun q hq => hq.1.2
  have hcov : IsCoveringMap (Germs.base (P := P)) := by
    intro x
    obtain ⟨U, hU, hxU, he, hu⟩ := hext x
    have hsec : ∀ p : Germs P, p.base ∈ U →
        ∃ g : X → Y, (∀ z ∈ U, P z g) ∧ (g : (𝓝 p.base).Germ Y) = p.germ := fun p hp => by
      obtain ⟨f, hf, hfp⟩ := p.admissible
      obtain ⟨g, hg, hgP⟩ := he p.base hp f hf
      exact ⟨g, hgP, (Germ.coe_eq.2 hg).trans hfp⟩
    choose σ hσ hσp using hsec
    -- the sheets are indexed by the germs over the centre
    let I := WithDiscreteTopology {p : Germs P // p.base = x}
    let lab : (Germs.base (P := P)) ⁻¹' U → I := fun p =>
      .toTopology ⊥ ⟨⟨x, ↑(σ p.1 p.2), σ p.1 p.2, hσ p.1 p.2 x hxU, rfl⟩, rfl⟩
    let sheet : U × I → (Germs.base (P := P)) ⁻¹' U := fun q =>
      ⟨⟨q.1, ↑(σ q.2.ofTopology.1 (q.2.ofTopology.2.symm ▸ hxU)), _,
        hσ _ _ q.1 q.1.2, rfl⟩, q.1.2⟩
    have hlab : ∀ (p : (Germs.base (P := P)) ⁻¹' U) (h : x ∈ U),
        EqOn (σ (lab p).ofTopology.1 h) (σ p.1 p.2) U := fun p h =>
      hu _ _ (hσ _ _) (hσ _ _) x hxU (Germ.coe_eq.1 (hσp _ h))
    refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := I)
      ⟨inferInstance, U, hxU, hU, hU.preimage hbase,
        { toFun := fun p => (⟨p.1.base, p.2⟩, lab p)
          invFun := sheet
          left_inv := ?_
          right_inv := ?_
          continuous_toFun := ?_
          continuous_invFun := ?_ }, fun _ => rfl⟩
    · rintro ⟨p, hp⟩
      refine Subtype.ext (Germs.ext rfl (heq_of_eq ?_))
      refine (Germ.coe_eq.2 ?_).trans (hσp p hp)
      exact Filter.eventuallyEq_of_mem (hU.mem_nhds hp) (hlab ⟨p, hp⟩ _)
    · rintro ⟨⟨y, hy⟩, ⟨⟨q, hq⟩⟩⟩
      refine Prod.ext rfl ?_
      subst hq
      refine congrArg (WithTopology.toTopology ⊥) (Subtype.ext (Germs.ext rfl (heq_of_eq ?_)))
      refine (Germ.coe_eq.2 ?_).trans (hσp q hxU)
      exact Filter.eventuallyEq_of_mem (hU.mem_nhds hxU)
        (hu _ _ (hσ _ _) (hσ _ _) y hy (Germ.coe_eq.1 (hσp _ hy)))
    · refine .prodMk (by fun_prop) ((IsLocallyConstant.iff_eventually_eq _).2 fun p => ?_).continuous
      have hmem := (isOpen_germsOn hU (hσ p.1 p.2)).mem_nhds (x := p.1) ⟨p.2, hσp p.1 p.2⟩
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hmem] with q hq
      refine congrArg (WithTopology.toTopology ⊥) (Subtype.ext (Germs.ext rfl (heq_of_eq ?_)))
      refine Germ.coe_eq.2 (Filter.eventuallyEq_of_mem (hU.mem_nhds hxU) ?_)
      exact hu _ _ (hσ _ _) (hσ _ _) q.1.base q.2 (Germ.coe_eq.1 ((hσp q.1 q.2).trans hq.2.symm))
    · refine continuous_prod_of_discrete_right.2 fun i => ?_
      refine Continuous.subtype_mk (continuous_generateFrom_iff.2 ?_) _
      rintro _ ⟨V, f, hV, -, rfl⟩
      refine isOpen_iff_mem_nhds.2 fun y hy => ?_
      filter_upwards [(hV.preimage continuous_subtype_val).mem_nhds hy.1,
        continuous_subtype_val.continuousAt.preimage_mem_nhds
          (Germ.coe_eq.1 hy.2).eventually_nhds] with z hzV hz
      exact ⟨hzV, Germ.coe_eq.2 hz⟩
  obtain ⟨F, ⟨hF₀, hF⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id X) x₀
    ⟨x₀, ↑f₀, f₀, h₀, rfl⟩ rfl
  -- a continuous section is locally the family of germs of one map
  have hloc : ∀ x, ∃ g : X → Y, P x g ∧ ∀ᶠ z in 𝓝 x, (g : (𝓝 (F z).base).Germ Y) = (F z).germ := by
    intro x
    obtain ⟨f, hf, hfp⟩ := (F x).admissible
    obtain ⟨U, hU, hxU, he, -⟩ := hext (F x).base
    obtain ⟨g, hg, hgP⟩ := he _ hxU f hf
    have hb : (F x).base = x := congrFun hF x
    refine ⟨g, hb ▸ hgP _ hxU, ?_⟩
    filter_upwards [F.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_germsOn hU hgP).mem_nhds ⟨hxU, (Germ.coe_eq.2 hg).trans hfp⟩)] with z hz
    exact hz.2
  have hval : ∀ (x) (g : X → Y), (g : (𝓝 (F x).base).Germ Y) = (F x).germ →
      Germ.value (F x).germ = g x := fun x g h => by
    rw [← h]
    exact congrArg g (congrFun hF x)
  refine ⟨fun x => Germ.value (F x).germ, fun x => ?_, ?_⟩
  · obtain ⟨g, hg, hev⟩ := hloc x
    exact hcongr x g _ (hev.mono fun z hz => (hval z g hz).symm) hg
  · obtain ⟨g, -, hev⟩ := hloc x₀
    have h0 : (g : (𝓝 x₀).Germ Y) = ↑f₀ := by
      have := hev.self_of_nhds
      have hb := hF₀
      rw [hb] at this
      exact this
    exact Filter.EventuallyEq.trans (hev.mono fun z hz => hval z g hz) (Germ.coe_eq.1 h0)

end GermContinuation
