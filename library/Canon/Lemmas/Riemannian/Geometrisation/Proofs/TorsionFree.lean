/-
Aspherical 3-manifolds have torsion-free fundamental groups.
-/
import Canon.Lemmas.Manifold3.Retract
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.Aspherical
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.CyclicDeck
import Canon.Manifold3.TopologicalHaken.Proofs.TorsionFree.Involution
import Canon.Other.Proofs.Lemmas.Topology.DeckGroup
import Mathlib.Topology.Homotopy.Lifting

/-!
# Torsion in the fundamental group of a 3-manifold without second homotopy

Let a connected 3-manifold without boundary have infinite fundamental group and trivial second
homotopy.  An element of finite order gives a free cyclic deck group of the universal cover, whose
orbit space is an open 3-manifold: its cycles of degree three bound, but one of them does not.
So the fundamental group has no torsion.

## Main results

* `Geometrisation.eq_one_of_isOfFinOrder_of_free`: no free finite action on an open one.
* `Geometrisation.eq_one_of_isOfFinOrder_of_piTwo`: only the identity has finite order.
* `Geometrisation.eq_one_of_isOfFinOrder`: so it is for a closed orientable irreducible manifold.
-/

noncomputable section

open Set Function Topology Canon
open scoped Manifold ContDiff Topology Topology.Homotopy

namespace Geometrisation

/-- The orbit space of a finite free action on a covering with an infinite fibre is not compact, if
the covering map goes through it. -/
theorem noncompactSpace_of_finite_orbits {E Q N : Type*} [TopologicalSpace E] [TopologicalSpace Q]
    [TopologicalSpace N] [T1Space N] {p : E → N} (hp : IsCoveringMap p) {π : E → Q}
    (hπo : IsOpenMap π) (hπs : Surjective π) (hfin : ∀ y, {y' | π y' = π y}.Finite) {q : Q → N}
    (hq : Continuous q) (hqπ : ∀ y, q (π y) = p y) {x : N} [Infinite (p ⁻¹' {x})] :
    NoncompactSpace Q := by
  refine ⟨fun hc => ?_⟩
  have hK : IsCompact (π '' (p ⁻¹' {x})) := hc.of_isClosed_subset (by
    rw [show π '' (p ⁻¹' {x}) = q ⁻¹' {x} from ext fun y => ⟨by
        rintro ⟨a, ha, rfl⟩
        exact (hqπ a).trans ha,
      fun hy => by obtain ⟨a, rfl⟩ := hπs y; exact ⟨a, (hqπ a).symm.trans hy, rfl⟩⟩]
    exact isClosed_singleton.preimage hq) (subset_univ _)
  have : DiscreteTopology ↥(π '' (p ⁻¹' {x})) := by
    refine discreteTopology_iff_isOpen_singleton.2 ?_
    rintro ⟨_, a, ha, rfl⟩
    obtain ⟨U, haU, hinj⟩ := hp.isLocalHomeomorph.isLocallyInjective a
    refine isOpen_induced_iff.2 ⟨π '' U, hπo U haU, ?_⟩
    ext ⟨_, b, hb, rfl⟩
    simp only [mem_preimage, mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨c, hc, hcb⟩
      have hpc : p c = x := ((hqπ c).symm.trans (congrArg q hcb)).trans ((hqπ b).trans hb)
      exact Subtype.ext (show π b = π a by rw [← hcb, hinj.2 hc hinj.1 (hpc.trans ha.symm)])
    · intro h
      exact ⟨a, hinj.1, (congrArg Subtype.val h).symm⟩
  have hfin' : (π '' (p ⁻¹' {x})).Finite := hK.finite ⟨this⟩
  have : (p ⁻¹' {x}).Finite :=
    ((hfin'.biUnion (t := fun y => {y' | π y' = y}) fun y _ => by
      obtain ⟨b, rfl⟩ := hπs y
      exact hfin b).subset fun a ha => mem_biUnion (mem_image_of_mem π ha) (by exact rfl))
  exact Set.infinite_coe_iff.1 ‹Infinite (p ⁻¹' {x})› this

/-- An element of finite order of the fundamental group gives a deck transformation of the same
order. -/
theorem exists_deck_of_orderOf {E N : Type*} [TopologicalSpace E] [TopologicalSpace N]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → N} (hp : IsCoveringMap p)
    (hs : Surjective p) {x : N} (g : FundamentalGroup N x) :
    ∃ D : deckTransformations p, orderOf D = orderOf g := by
  have hD := isQuotientCoveringMap_deckTransformations hp hs
  obtain ⟨e₀, he₀⟩ := hs x
  let e : p ⁻¹' {x} := ⟨e₀, he₀⟩
  refine ⟨(hD.fundamentalGroupToMulOpposite e g).unop,
    orderOf_eq_orderOf_iff.2 fun n => ?_⟩
  rw [← MulOpposite.op_inj, MulOpposite.op_pow, MulOpposite.op_unop, MulOpposite.op_one, ← map_pow,
    map_eq_one_iff _ (hD.fundamentalGroupToMulOpposite_injective e)]

/-- A homeomorphism of finite order of a simply connected open 3-manifold without second
homotopy, whose powers fix a point only when they are the identity, is the identity. -/
theorem eq_one_of_isOfFinOrder_of_free {E : Type} [TopologicalSpace E] [T2Space E]
    [SimplyConnectedSpace E] [NoncompactSpace E]
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 + 1))) E] {e : E} (hπ : Subsingleton (π_ 2 E e))
    {f : E ≃ₜ E} (hf : IsOfFinOrder f) (hfree : ∀ (k : ℕ) (y : E), (f ^ k) y = y → f ^ k = 1) :
    f = 1 := by
  by_contra hne
  have : LocallyCompactSpace E :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (2 + 1))) E
  let D : deckTransformations fun _ : E => () := ⟨f, fun _ => rfl⟩
  have hfo : IsOfFinOrder D := Submonoid.isOfFinOrder_coe.1 hf
  obtain ⟨hfill₁, hfill₂⟩ := NormalSurfaces.Haken.exists_boundary_eq_of_piTwo (x₀ := e) hπ
  let G := Subgroup.zpowers D
  have : Finite G := hfo.finite_zpowers
  let σ : C(E, E) := ⟨fun y => D • y, D.1.continuous⟩
  have hiter : ∀ (k : ℕ) (y : E), σ^[k] y = D ^ k • y := fun k y =>
    congrFun (smul_iterate D k) y
  have : ContinuousConstSMul G E := ⟨fun t => t.1.1.continuous⟩
  have hfix : ∀ (k : ℕ) (y : E), D ^ k • y = y → D ^ k = 1 := fun k y h => by
    have h' : (f ^ k) y = y := by
      rw [show f ^ k = (D ^ k).1 from (SubmonoidClass.coe_pow D k).symm]
      exact h
    exact Subtype.ext ((SubmonoidClass.coe_pow D k).trans (hfree k y h'))
  have : IsCancelSMul G E :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 fun ⟨t, ht⟩ y h => by
      obtain ⟨k, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1
        ((hfo.mem_powers_iff_mem_zpowers).2 ht)
      exact Subtype.ext (hfix k y h)
  let Q := Quotient (MulAction.orbitRel G E)
  let π : C(E, Q) := ⟨Quotient.mk _, continuous_quotient_mk'⟩
  have hcov : IsQuotientCoveringMap π G :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  have : T2Space Q := t2Space_of_properlyDiscontinuousSMul_of_t2Space
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (2 + 1))) Q :=
    hcov.isCoveringMap.isLocalHomeomorph.chartedSpace hcov.surjective
  have hdeck : IsCyclicDeck π σ (orderOf D) := by
    refine ⟨hcov.isCoveringMap, hcov.surjective, fun a => ?_, fun a b hab => ?_, fun a => ?_,
      fun k hk hk' a h => ?_⟩
    · exact hcov.apply_eq_iff_mem_orbit.2 ⟨⟨D, Subgroup.mem_zpowers D⟩, rfl⟩
    · obtain ⟨⟨t, ht⟩, htb⟩ := hcov.apply_eq_iff_mem_orbit.1 hab.symm
      obtain ⟨k, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1
        ((hfo.mem_powers_iff_mem_zpowers).2 ht)
      refine ⟨k % orderOf D, Nat.mod_lt _ (orderOf_pos_iff.2 hfo), ?_⟩
      rw [hiter, pow_mod_orderOf]
      exact htb.symm
    · rw [hiter, pow_orderOf_eq_one, one_smul]
    · rw [hiter] at h
      exact pow_ne_one_of_lt_orderOf hk.ne' hk' (hfix _ _ h)
  have : PreconnectedSpace Q :=
    (hcov.surjective.connectedSpace π.continuous).toPreconnectedSpace
  -- finitely many translates of a compact set cannot be the whole space
  have : NoncompactSpace Q := ⟨fun hc => noncompact_univ E (by
    choose K hKc hK using fun a : E => exists_compact_mem_nhds a
    obtain ⟨S, hS⟩ := hc.elim_finite_subcover (fun a => π '' interior (K a))
      (fun a => hcov.isCoveringMap.isOpenMap _ isOpen_interior) fun q _ => by
        obtain ⟨a, rfl⟩ := hcov.surjective q
        exact mem_iUnion.2 ⟨a, mem_image_of_mem π (mem_interior_iff_mem_nhds.2 (hK a))⟩
    refine ((isCompact_iUnion fun t : G => S.isCompact_biUnion fun a _ =>
      (hKc a).image (continuous_const_smul t))).of_isClosed_subset isClosed_univ fun y _ => ?_
    obtain ⟨a, haS, x, hx, hxy⟩ := mem_iUnion₂.1 (hS (mem_univ (π y)))
    obtain ⟨t, ht⟩ := hcov.apply_eq_iff_mem_orbit.1 hxy.symm
    exact mem_iUnion.2 ⟨t, mem_iUnion₂.2 ⟨a, haS, x, interior_subset hx, ht⟩⟩)⟩
  have hp2 : 2 ≤ orderOf D := by
    have h0 := orderOf_pos_iff.2 hfo
    have h1 : orderOf D ≠ 1 := fun h => hne (congrArg Subtype.val (orderOf_eq_one_iff.1 h))
    omega
  obtain ⟨z, hz, hnb⟩ := hdeck.exists_cycle_not_boundary hp2 hfill₁ hfill₂
  obtain ⟨a, ha⟩ := Canon.exists_boundary_eq_of_noncompact (m := 2) le_rfl hz
  exact hnb a ha

/-- The fundamental group of a 3-manifold without boundary or second homotopy has no torsion when
it is infinite. -/
theorem eq_one_of_isOfFinOrder_of_piTwo {N : Type} [TopologicalSpace N] [T2Space N]
    [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (2 + 1))) N]
    (hπ : ∀ y : N, Subsingleton (π_ 2 N y)) {x : N} [Infinite (FundamentalGroup N x)]
    {g : FundamentalGroup N x} (hg : IsOfFinOrder g) : g = 1 := by
  by_contra hne
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (2 + 1))) N
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨E, _, p, hp, hs, _, _⟩ := Canon.exists_simplyConnected_covering
    (Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡 (2 + 1)) (M := N))
  obtain ⟨D, hord⟩ := exists_deck_of_orderOf hp hs g
  obtain ⟨e, he⟩ := hs x
  have := NormalSurfaces.Haken.infinite_fibre hp (x := x) ⟨e, he⟩
  have : T2Space E := NormalSurfaces.Haken.t2Space_of_isCoveringMap hp
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (2 + 1))) E :=
    hp.isLocalHomeomorph.pullbackChartedSpace_o
  have : NoncompactSpace E := noncompactSpace_of_finite_orbits hp (π := (id : E → E)) IsOpenMap.id
    surjective_id (fun y => by simp) hp.continuous (fun _ => rfl) (x := x)
  have hD : D.1 = 1 := eq_one_of_isOfFinOrder_of_free (e := e) (by
      have := hπ (p e)
      exact hp.subsingleton_homotopyGroup_total one_le_two e)
    (Submonoid.isOfFinOrder_coe.2 (orderOf_pos_iff.1 (hord ▸ orderOf_pos_iff.2 hg)))
    fun k y h => Homeomorph.ext (congrFun (hp.eq_of_comp_eq (D.1 ^ k).continuous continuous_id
      (funext fun z => by
        rw [← SubmonoidClass.coe_pow]
        exact (D ^ k).2 z) y h))
  have : orderOf g = 1 := hord.symm.trans (orderOf_eq_one_iff.2 (Subtype.ext hD))
  exact hne (orderOf_eq_one_iff.1 this)

/-- The fundamental group of a closed orientable irreducible smooth 3-manifold has no torsion when
it is infinite. -/
theorem eq_one_of_isOfFinOrder {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hor : Manifold.IsOrientableB (𝓡 3) M) (hirr : Manifold3.IsIrreducible M) {x : M}
    [Infinite (FundamentalGroup M x)] {g : FundamentalGroup M x} (hg : IsOfFinOrder g) : g = 1 := by
  obtain ⟨X, _, ⟨η⟩⟩ := (TopManifold.IsTopologicalManifold.of_chartedSpace_euclideanSpace
    (n := 3) (X := M)).toOther.exists_homeomorph_type
  have : T2Space X := η.t2Space
  have : ConnectedSpace X := η.surjective.connectedSpace η.continuous
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (2 + 1))) X :=
    η.symm.isLocalHomeomorph.pullbackChartedSpace_o
  have hπ : ∀ y : X, Subsingleton (π_ 2 X y) := fun y =>
    Canon.subsingleton_piTwo_of_homeomorph η (subsingleton_piTwo hor hirr _)
  have hinj := FundamentalGroup.map_injective_of_leftInverse (η : C(M, X)) (η.symm : C(X, M))
    η.symm_apply_apply x
  have : Infinite (FundamentalGroup X ((η : C(M, X)) x)) := Infinite.of_injective _ hinj
  exact hinj ((eq_one_of_isOfFinOrder_of_piTwo hπ
    ((FundamentalGroup.map _ x).isOfFinOrder hg)).trans (map_one _).symm)

end Geometrisation
