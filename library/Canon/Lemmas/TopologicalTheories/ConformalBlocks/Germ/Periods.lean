/-
The periods of a closed form pulled back along the collapse of a glueing.
-/
import Canon.Bordism.MarkedGlueing
import Canon.Lemmas.AlgebraicTopology.CapLeibniz
import Canon.Lemmas.Bordism.GlueingComparison
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.PinchCycle
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.Loops

/-!
# Periods on a glued surface

A closed form on a marked surface which vanishes near the two points of a glueing pulls back
along the collapse to a closed form on the glued surface.  Both have the periods of one transport
on the space in which the two points are one, so their periods agree on the classes pulled back
from that space.

## Main results

* `FarTopology.ConformalBlocks.periodMap_of_collapse`: the equality of periods.
-/

open AlgebraicTopology BordismB Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

section Transport

variable {S : BordismB.ClosedOrientedManifold 2} {Y : Type} [TopologicalSpace Y]

/-- The cochain of a transport with values in `ℂ` on the edges of the one-simplices. -/
def transportCochain (τ : PathTransport Y (Multiplicative ℂ)) : singularCochain Y ℂ 1 :=
  fun σ => (τ.edgeValue σ 0 1).toAdd

/-- The cochain of a transport is a cocycle. -/
theorem singularCoboundary_transportCochain (τ : PathTransport Y (Multiplicative ℂ)) :
    singularCoboundary ℤ Y ℂ 1 (transportCochain τ) = 0 := funext fun σ => by
  rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_three]
  simp only [transportCochain, PathTransport.edgeValue_δ, Pi.zero_apply]
  simp [Fin.succAbove, ← τ.edgeValue_mul σ 0 1 2]

/-- The periods of a closed form which are pulled back from a transport have, on a class pulled
back from a cocycle `α`, the value of the transport on the cap product of `α` and the image of
the fundamental cycle. -/
theorem IsClosedField.periodMap_map {θ : CovectorField S.carrier} (h : IsClosedField θ)
    (n : C(S.carrier, Y)) {τ : PathTransport Y (Multiplicative ℂ)} (hτ : h.periods = τ.comap n)
    (α : singularCocyclesB ℤ Y ℤ 1) {μ : singularChain S.carrier 2}
    (hμ : Manifold.IsFundamentalCycle S.orientation μ) :
    h.periodMap (singularCohomologyB.map ℤ ℤ 1 n (Submodule.Quotient.mk α)) =
      Finsupp.linearCombination ℤ (transportCochain τ)
        (capChain 1 1 2 (α : singularCochain Y ℤ 1) (singularChainPush 2 n μ)) := by
  rw [singularCohomologyB.map_mk, IsClosedField.periodMap_apply h
    (ClosedOrientedManifold.singularChainBoundary_capChain_cocycle (q := 1)
      (singularCocycleMap ℤ ℤ 1 n α) hμ)
    ((ClosedOrientedManifold.isPoincareDual_mk_iff (singularCocycleMap ℤ ℤ 1 n α) hμ).2 rfl),
    capChain_singularChainPush, linearCombination_singularChainPush]
  refine congrArg (fun φ => Finsupp.linearCombination ℤ φ _) (funext fun σ => ?_)
  change (h.periods.edgeValue σ 0 1).toAdd = _
  rw [hτ]
  refine congrArg Multiplicative.toAdd (τ.toFun_congr _ _ fun t => ?_)
  exact (DFunLike.congr_fun (toMap_singularSimplexMap 1 n σ) _).symm

/-- A transport with a constant potential on an open set has zero cochain on its chains. -/
theorem linearCombination_transportCochain_eq_zero {τ : PathTransport Y (Multiplicative ℂ)}
    {N : Set Y} (hτ : τ.IsPotentialOn N fun _ => 1) {c : singularChain Y 1}
    (hc : c ∈ singularChainsIn Y N 1) :
    Finsupp.linearCombination ℤ (transportCochain τ) c = 0 := by
  rw [Finsupp.linearCombination_apply]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  have e : τ.edgeValue σ 0 1 = 1 :=
    (hτ _ fun t => (mem_singularChainsIn_iff c).1 hc σ hσ _).trans (by simp)
  simp [transportCochain, e]

end Transport

section Glueing

variable {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- A set which holds both points or neither has open image in the pinched space when it is
open. -/
theorem isOpen_image_pinchMap {X : Type} [TopologicalSpace X] {a b : X} {W : Set X}
    (hW : IsOpen W) (hab : a ∈ W ↔ b ∈ W) : IsOpen (pinchMap a b '' W) := by
  refine isOpen_coinduced.2 ?_
  convert hW using 1
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    rcases (pinchMap_eq_iff a b y x).1 he with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hy, hab.1 hy, hab.2 hy]
  · exact fun hx => ⟨x, hx, rfl⟩

/-- A closed form that vanishes near the two points has a transport on the pinched space: its
periods are the pull-back, and it is trivial near the double point. -/
theorem IsClosedField.exists_pinch_transport {θ : CovectorField S.surface.carrier}
    (h : IsClosedField θ) {D : Set S.surface.carrier} (hD : IsOpen D)
    (hp : (p : S.surface.carrier) ∈ D) (hq : (q : S.surface.carrier) ∈ D)
    (hD0 : ∀ y ∈ D, θ y = 0) :
    ∃ τ : PathTransport (Pinch (p : S.surface.carrier) (q : S.surface.carrier))
        (Multiplicative ℂ),
      τ.IsPotentialOn (pinchMap (p : S.surface.carrier) q '' D) (fun _ => 1) ∧
        ∀ (U : Set S.surface.carrier) (f : S.surface.carrier → ℂ), IsPrimitiveOn θ U f →
          ∃ u, τ.IsPotentialOn
              (pinchMap (p : S.surface.carrier) q ''
                (U \ {(p : S.surface.carrier), (q : S.surface.carrier)})) u ∧
            ∀ y ∈ U \ {(p : S.surface.carrier), (q : S.surface.carrier)},
              u (pinchMap (p : S.surface.carrier) q y) = Multiplicative.ofAdd (f y) := by
  set n := pinchMap (p : S.surface.carrier) (q : S.surface.carrier) with hn
  have hsep : ∀ {U : Set S.surface.carrier} {y z},
      y ∈ U \ {(p : S.surface.carrier), (q : S.surface.carrier)} → n z = n y → z = y := by
    intro U y z hy he
    rcases (pinchMap_eq_iff _ _ z y).1 he with rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [rfl, absurd (mem_insert_of_mem _ rfl) hy.2, absurd (mem_insert _ _) hy.2]
  let ι := Option {Uf : Set S.surface.carrier × (S.surface.carrier → ℂ) //
    IsPrimitiveOn θ Uf.1 Uf.2}
  let V : ι → Set (Pinch (p : S.surface.carrier) (q : S.surface.carrier)) := fun i =>
    i.elim (n '' D) fun a => n '' (a.1.1 \ {(p : S.surface.carrier), (q : S.surface.carrier)})
  let u : ι → Pinch (p : S.surface.carrier) (q : S.surface.carrier) → Multiplicative ℂ := fun i z =>
    i.elim 1 fun a => Multiplicative.ofAdd (a.1.2 (Quotient.out z))
  have hVopen : ∀ i, IsOpen (V i) := by
    rintro (_ | a)
    · exact isOpen_image_pinchMap hD (iff_of_true hp hq)
    · exact isOpen_image_pinchMap (a.2.isOpen.sdiff (Set.toFinite _).isClosed)
        (iff_of_false (fun hm => hm.2 (mem_insert _ _))
          fun hm => hm.2 (mem_insert_of_mem _ rfl))
  have hcov : ∀ z, ∃ i, z ∈ V i := by
    intro z
    obtain ⟨x, rfl⟩ : ∃ x, n x = z := Quotient.exists_rep z
    by_cases hx : x ∈ D
    · exact ⟨none, x, hx, rfl⟩
    · obtain ⟨U, f, hxU, hf⟩ := h x
      refine ⟨some ⟨(U, f), hf⟩, x, ⟨hxU, fun hm => hx ?_⟩, rfl⟩
      rcases hm with rfl | hm
      · exact hp
      · exact mem_singleton_iff.1 hm ▸ hq
  have hout : ∀ {U : Set S.surface.carrier} {y},
      y ∈ U \ {(p : S.surface.carrier), (q : S.surface.carrier)} → Quotient.out (n y) = y :=
    fun hy =>
    hsep hy (Quotient.out_eq _)
  have hzero : IsPrimitiveOn θ D fun _ => 0 :=
    ⟨hD, contMDiffOn_const, fun y hy => (hD0 y hy).trans mfderiv_const.symm⟩
  obtain ⟨τ, hτ⟩ := PathTransport.exists_forall_isPotentialOn V hVopen hcov u (by
    -- on an overlap off the double point two potentials differ by a locally constant factor
    have key : ∀ {U U' : Set S.surface.carrier} {f f' : S.surface.carrier → ℂ},
        IsPrimitiveOn θ U f → IsPrimitiveOn θ U' f' →
        ∀ y ∈ (U ∩ U') \ {(p : S.surface.carrier), (q : S.surface.carrier)}, ∀ᶠ z in 𝓝 (n y),
          Multiplicative.ofAdd (f' (Quotient.out z)) *
              (Multiplicative.ofAdd (f (Quotient.out z)))⁻¹ =
            Multiplicative.ofAdd (f' y) * (Multiplicative.ofAdd (f y))⁻¹ := by
      intro U U' f f' hf hf' y hy
      obtain ⟨W, hW, hWo, hyW⟩ := eventually_nhds_iff.1 (hf.eventually_sub hf' hy.1)
      have ho : IsOpen (n '' (W \ {(p : S.surface.carrier), (q : S.surface.carrier)})) :=
        isOpen_image_pinchMap (hWo.sdiff (Set.toFinite _).isClosed)
          (iff_of_false (fun hm => hm.2 (mem_insert _ _))
            fun hm => hm.2 (mem_insert_of_mem _ rfl))
      filter_upwards [ho.mem_nhds ⟨y, ⟨hyW, hy.2⟩, rfl⟩] with z hz
      obtain ⟨x, hx, rfl⟩ := hz
      rw [hout hx, ← ofAdd_neg, ← ofAdd_neg, ← ofAdd_add, ← ofAdd_add]
      exact congrArg _ (by simpa only [← sub_eq_add_neg] using hW x hx.1)
    rintro (_ | a) (_ | b) z ⟨⟨x, hx, rfl⟩, hz'⟩
    · exact Eventually.of_forall fun _ => rfl
    · obtain ⟨y, hy, he⟩ := hz'
      obtain rfl : x = y := hsep hy he.symm
      simp only [u, Option.elim_none, Option.elim_some, hout hy]
      simpa only [ofAdd_zero, inv_one, mul_one] using key hzero b.2 x ⟨⟨hx, hy.1⟩, hy.2⟩
    · obtain ⟨y, hy, he⟩ := hz'
      obtain rfl : y = x := hsep hx he
      simp only [u, Option.elim_none, Option.elim_some, hout hx]
      simpa only [ofAdd_zero, one_mul] using key a.2 hzero y ⟨⟨hx.1, hy⟩, hx.2⟩
    · obtain ⟨y, hy, he⟩ := hz'
      obtain rfl : y = x := hsep hx he
      simp only [u, Option.elim_some, hout hx]
      exact key a.2 b.2 y ⟨⟨hx.1, hy.1⟩, hx.2⟩)
  refine ⟨τ, hτ none, fun U f hf => ⟨_, hτ (some ⟨(U, f), hf⟩), fun y hy => ?_⟩⟩
  exact congrArg (fun x => Multiplicative.ofAdd (f x)) (hout hy)

/-- **Periods along the collapse.**  For a closed form which vanishes near the two points and its
pull-back to the glued surface, extended by zero over the seam, the periods on the classes
pulled back from the pinched space agree. -/
theorem periodMap_of_collapse (G : S.Glueing p q g S') {θ : CovectorField S.surface.carrier}
    {θ' : CovectorField S'.surface.carrier} (h : IsClosedField θ) (h' : IsClosedField θ')
    (hp : ∀ᶠ y in 𝓝 (p : S.surface.carrier), θ y = 0)
    (hq : ∀ᶠ y in 𝓝 (q : S.surface.carrier), θ y = 0)
    (hθ' : ∀ y ∉ range G.seam, θ' y = (θ (G.collapse y)).comp (mfderiv (𝓡 2) (𝓡 2) G.collapse y))
    (hseam : ∀ y ∈ range G.seam, θ' y = 0)
    (b : singularCohomologyB ℤ (Pinch (p : S.surface.carrier) (q : S.surface.carrier)) ℤ 1) :
    h'.periodMap (singularCohomologyB.map ℤ ℤ 1
        (⟨fun y => pinchMap (p : S.surface.carrier) q (G.collapse y), G.continuous_pinch⟩ :
          C(S'.surface.carrier, Pinch (p : S.surface.carrier) q)) b) =
      h.periodMap (singularCohomologyB.map ℤ ℤ 1 (pinchMap (p : S.surface.carrier) q) b) := by
  set n := pinchMap (p : S.surface.carrier) (q : S.surface.carrier) with hn
  set k : C(S'.surface.carrier, Pinch (p : S.surface.carrier) (q : S.surface.carrier)) :=
    ⟨fun y => n (G.collapse y), G.continuous_pinch⟩ with hk
  obtain ⟨α, rfl⟩ := singularCohomologyB.exists_mk_eq b
  obtain ⟨Dp, hDp, hDpo, hpD⟩ := eventually_nhds_iff.1 hp
  obtain ⟨Dq, hDq, hDqo, hqD⟩ := eventually_nhds_iff.1 hq
  have hD0 : ∀ y ∈ Dp ∪ Dq, θ y = 0 := fun y hy => hy.elim (hDp y) (hDq y)
  obtain ⟨τ, hτ0, hτ⟩ := h.exists_pinch_transport (hDpo.union hDqo) (Or.inl hpD) (Or.inr hqD) hD0
  set N := n '' (Dp ∪ Dq) with hN
  have hNo : IsOpen N :=
    isOpen_image_pinchMap (hDpo.union hDqo) (iff_of_true (Or.inl hpD) (Or.inr hqD))
  have hnN : ∀ x, n x ∈ N → x ∈ Dp ∪ Dq := by
    rintro x ⟨y, hy, he⟩
    rcases (pinchMap_eq_iff _ _ y x).1 he with rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [hy, Or.inr hqD, Or.inl hpD]
  let O : Opens S'.surface.carrier := ⟨(range G.seam)ᶜ, G.isClosed_range_seam.isOpen_compl⟩
  have hperS : h.periods = τ.comap n := h.periods_eq fun x => by
    by_cases hx : x ∈ Dp ∪ Dq
    · exact ⟨Dp ∪ Dq, fun _ => 0, hx,
        ⟨hDpo.union hDqo, contMDiffOn_const, fun y hy => (hD0 y hy).trans mfderiv_const.symm⟩,
        fun a c γ hγ => (hτ0 (γ.map n.continuous) fun t => mem_image_of_mem n (hγ t)).trans
          (by simp)⟩
    · obtain ⟨U, f, hxU, hf⟩ := h x
      obtain ⟨u, hu, huf⟩ := hτ U f hf
      have hUo : IsOpen (U \ {(p : S.surface.carrier), (q : S.surface.carrier)}) :=
        hf.isOpen.sdiff (Set.toFinite _).isClosed
      refine ⟨U \ {(p : S.surface.carrier), (q : S.surface.carrier)}, f,
        ⟨hxU, fun hm => hx ?_⟩, hf.mono hUo sdiff_subset, fun a c γ hγ => ?_⟩
      · rcases hm with rfl | hm
        · exact Or.inl hpD
        · exact Or.inr (mem_singleton_iff.1 hm ▸ hqD)
      · refine (hu (γ.map n.continuous) fun t => mem_image_of_mem n (hγ t)).trans ?_
        rw [huf a (γ.source ▸ hγ 0), huf c (γ.target ▸ hγ 1)]
  have hperS' : h'.periods = τ.comap k := h'.periods_eq fun y => by
    by_cases hy : k y ∈ N
    · refine ⟨k ⁻¹' N, fun _ => 0, hy, ⟨hNo.preimage k.continuous, contMDiffOn_const,
        fun z hz => ?_⟩, fun a c γ hγ => (hτ0 (γ.map k.continuous) hγ).trans (by simp)⟩
      refine Eq.trans ?_ mfderiv_const.symm
      by_cases hzs : z ∈ range G.seam
      · exact hseam z hzs
      · rw [hθ' z hzs, hD0 _ (hnN _ hz)]
        rfl
    · have hys : y ∉ range G.seam := fun hs => hy <| by
        show n (G.collapse y) ∈ N
        rw [(G.mem_range_seam_iff y).1 hs]
        exact mem_image_of_mem n (Or.inl hpD)
      obtain ⟨U, f, hxU, hf⟩ := h (G.collapse y)
      obtain ⟨u, hu, huf⟩ := hτ U f hf
      have hWo : IsOpen ((O : Set S'.surface.carrier) ∩ G.collapse ⁻¹' U) :=
        G.contMDiffOn_collapse.continuousOn.isOpen_inter_preimage O.isOpen hf.isOpen
      have hW : ∀ z ∈ (O : Set S'.surface.carrier) ∩ G.collapse ⁻¹' U,
          G.collapse z ∈ U \ {(p : S.surface.carrier), (q : S.surface.carrier)} :=
        fun z hz => ⟨hz.2, G.bijOn_collapse.mapsTo hz.1⟩
      refine ⟨(O : Set S'.surface.carrier) ∩ G.collapse ⁻¹' U, f ∘ G.collapse, ⟨hys, hxU⟩,
        ⟨hWo, hf.smooth.comp
        (G.contMDiffOn_collapse.mono inter_subset_left) fun z hz => hz.2, fun z hz => ?_⟩,
        fun a c γ hγ => ?_⟩
      · rw [hθ' z hz.1, hf.eq_differential _ hz.2]
        exact (mfderiv_comp z (hf.mdifferentiableAt hz.2)
          ((G.contMDiffAt_collapse hz.1).mdifferentiableAt (by simp))).symm
      · refine (hu (γ.map k.continuous) fun t => mem_image_of_mem n (hW _ (hγ t))).trans ?_
        rw [show k a = n (G.collapse a) from rfl, show k c = n (G.collapse c) from rfl,
          huf _ (hW a (γ.source ▸ hγ 0)), huf _ (hW c (γ.target ▸ hγ 1))]
        rfl
  obtain ⟨μ⟩ := FundamentalCycle.nonempty S.surface
  obtain ⟨μ'⟩ := FundamentalCycle.nonempty S'.surface
  obtain ⟨w, v, hv, hw⟩ := exists_boundary_eq_push_sub n k G.collapse O G.contMDiffOn_collapse
    (fun z hz => G.preservesAt_collapse z hz) (fun _ _ => rfl) hNo
    (fun z hz => by
      show n (G.collapse z) ∈ N
      rw [(G.mem_range_seam_iff z).1 (not_not.1 hz)]
      exact mem_image_of_mem n (Or.inl hpD))
    (fun x hx => by
      have hxpq : x ∉ ({(p : S.surface.carrier), (q : S.surface.carrier)} :
          Set S.surface.carrier) := fun hm => by
        rcases hm with rfl | hm
        · exact hx (mem_image_of_mem n (Or.inl hpD))
        · exact hx (mem_image_of_mem n (Or.inr (mem_singleton_iff.1 hm ▸ hqD)))
      obtain ⟨z, hz, rfl⟩ := G.bijOn_collapse.surjOn hxpq
      exact ⟨z, ⟨hz, rfl⟩, fun z' hz' => G.bijOn_collapse.injOn hz'.1 hz hz'.2⟩)
    μ.isFundamentalCycle μ'.isFundamentalCycle
  rw [h'.periodMap_map k hperS' α μ'.isFundamentalCycle,
    h.periodMap_map n hperS α μ.isFundamentalCycle, ← sub_eq_zero, ← map_sub, ← map_sub]
  have hsub : singularChainPush 2 k μ'.chain - singularChainPush 2 n μ.chain =
      singularChainBoundary _ 3 w + v := by
    rw [hw]
    abel
  rw [hsub, map_add, map_add]
  have hv' : capChain 1 1 2 (α : singularCochain _ ℤ 1) v ∈ singularChainsIn _ N 1 := by
    rw [singularChainsIn_eq_range_singularChainPush] at hv ⊢
    obtain ⟨v', rfl⟩ := hv
    exact ⟨_, (capChain_singularChainPush 1 1 2 _ _ v').symm⟩
  rw [linearCombination_transportCochain_eq_zero hτ0 hv', add_zero]
  have e := capChain_singularChainBoundary 1 1 3 rfl (α : singularCochain _ ℤ 1)
    (mem_singularCocycles.1 α.2) w
  refine (congrArg (Finsupp.linearCombination ℤ (transportCochain τ)) e).trans ?_
  rw [← linearCombination_singularCoboundary_eq (R := ℤ), singularCoboundary_transportCochain]
  simp

end Glueing

end FarTopology.ConformalBlocks

end
