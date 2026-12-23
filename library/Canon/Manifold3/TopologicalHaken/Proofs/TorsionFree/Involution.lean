/-
Fundamental groups of irreducible manifolds have no involutions.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.TorsionFree.DeckChains
import Canon.Manifold3.TopologicalHaken.Proofs.TorsionFree.Fillers
import Canon.Manifold3.TopologicalHaken.Proofs.Orientable
import Canon.Manifold3.TorusDecomposition.Proofs.InteriorEnds
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.PiTwo
import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ProductPiece
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Connected
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree
import Canon.Other.Proofs.Lemmas.Manifold.PullbackManifold
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.BoundaryCohomology
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.SmoothModel
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.HakenBoundary
import Canon.Other.Proofs.Lemmas.Topology.DeckGroup
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.OpenManifoldTop
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover

/-!
# Irreducible manifolds with infinite group have no involutions

Let the fundamental group of a 3-manifold without second homotopy be infinite.  An involution in it
moves the universal cover without fixed points; the quotient is an open 3-manifold, so its cycles
of degree three bound, but one of them does not.  So a compact orientable irreducible 3-manifold
with infinite fundamental group, in particular one with a boundary without spheres, has no
involutions in its fundamental group.

## Main results

* `NormalSurfaces.Haken.eq_one_of_mul_self_of_piTwo`
* `NormalSurfaces.Haken.eq_one_of_mul_self`
* `NormalSurfaces.Haken.infinite_fundamentalGroup_of_boundary`
-/

open Set Function Topology
open scoped Manifold ContDiff Topology.Homotopy

namespace NormalSurfaces.Haken

/-- An involution in the fundamental group of a space gives, on a simply connected covering, a
deck transformation of order two or is trivial. -/
theorem exists_deck_involution {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → X} (hp : IsCoveringMap p)
    (hs : Surjective p) {x : X} {g : FundamentalGroup X x} (hg : g * g = 1) (hne : g ≠ 1) :
    ∃ σ : C(E, E), (∀ e, σ (σ e) = e) ∧ (∀ e, σ e ≠ e) ∧ ∀ e, p (σ e) = p e := by
  obtain ⟨e₀, rfl⟩ := hs x
  obtain ⟨γ, rfl⟩ : ∃ γ, Path.Homotopic.Quotient.mk γ = g := Quotient.exists_rep g
  set Γ := hp.liftPath γ e₀ γ.source with hΓ
  have hΓp : ∀ t, p (Γ t) = γ t := fun t => congrFun (hp.liftPath_lifts _ _ γ.source) t
  obtain ⟨⟨h, hh⟩, he⟩ := Canon.exists_deckTransformation_apply_eq hp
    (show p (Γ 1) = p e₀ from (hΓp 1).trans γ.target)
  replace he : h e₀ = Γ 1 := he
  have hσ : Continuous h := h.continuous
  have hne₀ : h e₀ ≠ e₀ := fun hfix => hne <| by
    have h1 : Γ 1 = e₀ := he.symm.trans hfix
    let δ : Path e₀ e₀ := ⟨Γ, hp.liftPath_zero .., h1⟩
    have hδ : γ = δ.map hp.continuous := Path.ext (funext fun t => (hΓp t).symm)
    rw [hδ]
    exact Quotient.sound ((SimplyConnectedSpace.paths_homotopic δ (Path.refl e₀)).map
      ⟨p, hp.continuous⟩)
  have hmove : (⟨h, hσ⟩ : C(E, E)).comp Γ =
      hp.liftPath γ (h e₀) (γ.source.trans (hh e₀).symm) :=
    (hp.eq_liftPath_iff' _).2 ⟨funext fun t => (hh (Γ t)).trans (hΓp t), by
      show h (Γ 0) = h e₀
      rw [hΓ, hp.liftPath_zero]⟩
  have hgg : (Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk γ) =
      Path.Homotopic.Quotient.refl _ := hg
  have h2 : h (h e₀) = e₀ := by
    have h3 := congrArg (fun q => (hp.monodromy q ⟨e₀, rfl⟩).1) hgg
    simp only [hp.monodromy_trans_apply, hp.monodromy_refl, id_eq] at h3
    refine Eq.trans ?_ h3
    have h4 : h (Γ 1) = hp.liftPath γ (h e₀) (γ.source.trans (hh e₀).symm) 1 :=
      congr($hmove 1)
    rw [← he] at h4
    refine h4.trans ?_
    congr 1
    congr 1
  refine ⟨⟨h, hσ⟩, congrFun (hp.eq_of_comp_eq (hσ.comp hσ) continuous_id
    (funext fun e => (hh (h e)).trans (hh e)) e₀ h2), fun e hfix => hne₀ (congrFun
      (hp.eq_of_comp_eq hσ continuous_id (funext hh) e hfix) e₀), hh⟩

/-- The total space of a covering of a Hausdorff space is Hausdorff. -/
theorem t2Space_of_isCoveringMap {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [T2Space X] {p : E → X} (hp : IsCoveringMap p) : T2Space E := ⟨fun a b hab => by
  by_cases h : p a = p b
  · exact hp.isSeparatedMap a b h hab
  · exact separated_by_continuous hp.continuous h⟩

/-- A simply connected covering of a space with infinite group has infinite fibres. -/
theorem infinite_fibre {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [SimplyConnectedSpace E] {p : E → X} (hp : IsCoveringMap p) {x : X}
    [Infinite (FundamentalGroup X x)] (e : p ⁻¹' {x}) : Infinite (p ⁻¹' {x}) := by
  refine Infinite.of_injective (fun g : FundamentalGroup X x => hp.monodromy g e) fun g g' h => ?_
  have h1 := hp.map_liftPathQuotient g e
  have h2 := hp.map_liftPathQuotient g' e
  generalize hp.liftPathQuotient g e = L at h1
  generalize hp.liftPathQuotient g' e = L' at h2
  revert L h1
  simp only at h
  generalize hp.monodromy g e = a at h
  subst h
  intro L h1
  rw [Subsingleton.elim L L', h2] at h1
  exact eq_of_heq ((Path.Homotopic.Quotient.cast_heq _ _).symm.trans
    ((heq_of_eq h1.symm).trans (Path.Homotopic.Quotient.cast_heq _ _)))

/-- A quotient of two-point orbits of a cover with an infinite fibre is not compact, if the
covering map goes through it. -/
theorem noncompactSpace_of_infinite_fibre {E Q N : Type*} [TopologicalSpace E] [TopologicalSpace Q]
    [TopologicalSpace N] [T1Space N] {p : E → N} (hp : IsCoveringMap p) {π : E → Q}
    (hπo : IsOpenMap π) (hπs : Surjective π) {σ : E → E}
    (horb : ∀ y y', π y = π y' ↔ y' = y ∨ y' = σ y) {q : Q → N} (hq : Continuous q)
    (hqπ : ∀ y, q (π y) = p y) {x : N} [Infinite (p ⁻¹' {x})] : NoncompactSpace Q := by
  refine ⟨fun hc => ?_⟩
  -- the fibre over a point would be discrete and compact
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
  have hfin : (π '' (p ⁻¹' {x})).Finite := hK.finite ⟨this⟩
  have : (p ⁻¹' {x}).Finite :=
    ((hfin.biUnion (t := fun y => {y' | π y' = y}) fun y _ => by
      obtain ⟨b, rfl⟩ := hπs y
      exact (Set.toFinite {b, σ b}).subset fun c hc => (horb b c).1 hc.symm).subset fun a ha =>
      mem_biUnion (mem_image_of_mem π ha) (by exact rfl))
  exact Set.infinite_coe_iff.1 ‹Infinite (p ⁻¹' {x})› this

/-- The fundamental group of a 3-manifold without boundary or second homotopy has no involutions
when it is infinite. -/
theorem eq_one_of_mul_self_of_piTwo {N : Type} [TopologicalSpace N] [T2Space N] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 + 1))) N] (hπ : ∀ y : N, Subsingleton (π_ 2 N y))
    {x : N} [Infinite (FundamentalGroup N x)] {g : FundamentalGroup N x} (hg : g * g = 1) :
    g = 1 := by
  by_contra hne
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (2 + 1))) N
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨E, _, p, hp, hs, _, _⟩ := Canon.exists_simplyConnected_covering
    (Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡 (2 + 1)) (M := N))
  obtain ⟨σ, hσ, hfree, hσp⟩ := exists_deck_involution hp hs hg hne
  obtain ⟨e, he⟩ := hs x
  have := infinite_fibre hp (x := x) ⟨e, he⟩
  have : T2Space E := t2Space_of_isCoveringMap hp
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (2 + 1))) E :=
    hp.isLocalHomeomorph.pullbackChartedSpace_o
  have : LocallyCompactSpace E :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (2 + 1))) E
  obtain ⟨hfill₁, hfill₂⟩ := exists_boundary_eq_of_piTwo (x₀ := e) (by
    have := hπ (p e)
    exact hp.subsingleton_homotopyGroup_total one_le_two e)
  -- the quotient by the involution
  let act : MulAction (Multiplicative (ZMod 2)) E :=
    { smul := fun t y => if t = 1 then y else σ y
      one_smul := fun _ => if_pos rfl
      mul_smul := fun s t y => by
        have hcases : ∀ t : Multiplicative (ZMod 2), t = 1 ∨ t = Multiplicative.ofAdd 1 := by
          decide
        have hne : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide
        show (if s * t = 1 then y else σ y) = if s = 1 then
          (if t = 1 then y else σ y) else σ (if t = 1 then y else σ y)
        rcases hcases s with rfl | rfl <;> rcases hcases t with rfl | rfl <;> simp [hne]
        rw [if_pos (by decide)]
        exact (hσ y).symm }
  have hsmul : ∀ (t : Multiplicative (ZMod 2)) (y : E), t • y = if t = 1 then y else σ y :=
    fun _ _ => rfl
  have : ContinuousConstSMul (Multiplicative (ZMod 2)) E := ⟨fun t => by
    by_cases ht : t = 1
    · subst ht
      simpa [hsmul] using continuous_id'
    · simpa [hsmul, ht] using σ.continuous⟩
  have : IsCancelSMul (Multiplicative (ZMod 2)) E :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 fun t y h => by
      by_contra ht
      rw [hsmul, if_neg ht] at h
      exact hfree y h
  let Q := Quotient (MulAction.orbitRel (Multiplicative (ZMod 2)) E)
  let π : C(E, Q) := ⟨Quotient.mk _, continuous_quotient_mk'⟩
  have hcov : IsQuotientCoveringMap π (Multiplicative (ZMod 2)) :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  have : T2Space Q := t2Space_of_properlyDiscontinuousSMul_of_t2Space
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (2 + 1))) Q :=
    hcov.isCoveringMap.isLocalHomeomorph.chartedSpace hcov.surjective
  have horb : ∀ y y', π y = π y' ↔ y' = y ∨ y' = σ y := fun y y' => by
    rw [hcov.apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨t, ht⟩
      replace ht : t • y' = y := ht
      rw [hsmul] at ht
      split_ifs at ht with h1
      · exact .inl ht
      · exact .inr (by rw [← ht, hσ])
    · rintro (rfl | rfl)
      · exact MulAction.mem_orbit_self _
      · exact ⟨Multiplicative.ofAdd 1, by
          show Multiplicative.ofAdd 1 • σ y = y
          rw [hsmul, if_neg (by decide), hσ]⟩
  have : PreconnectedSpace Q :=
    (hcov.surjective.connectedSpace π.continuous).toPreconnectedSpace
  let q : Q → N := Quotient.lift p fun a b hab => by
    rcases (horb a b).1 (Quotient.sound hab) with rfl | rfl
    · rfl
    · exact (hσp a).symm
  have : NoncompactSpace Q := noncompactSpace_of_infinite_fibre hp hcov.isCoveringMap.isOpenMap
    hcov.surjective horb (q := q) (hp.continuous.quotient_lift _) (fun _ => rfl) (x := x)
  obtain ⟨z, hz, hnb⟩ := exists_cycle_not_boundary_of_deckInvolution
    (π := π) (σ := σ) ⟨hcov.isCoveringMap, hcov.surjective, horb, hfree⟩ hfill₁ hfill₂
  obtain ⟨a, ha⟩ := Canon.exists_boundary_eq_of_noncompact (m := 2) le_rfl hz
  exact hnb a ha

/-- A compact orientable 3-manifold with a boundary without spheres has infinite fundamental
group. -/
theorem infinite_fundamentalGroup_of_boundary {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] (hor : Canon.IsOrientableManifold 3 M)
    (hb : (Canon.manifoldBoundary 3 M).Nonempty)
    (hsphere : ∀ x ∈ Canon.manifoldBoundary 3 M,
      IsEmpty (connectedComponentIn (Canon.manifoldBoundary 3 M) x ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (x : M) :
    Infinite (FundamentalGroup M x) := by
  have := Canon.IsTopologicalManifoldWithBoundary.locallyPathConnectedSpace hor.1
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨cs, hsm⟩ := Manifold3.exists_smoothStructure_halfSpace
    (TopManifold.IsTopologicalManifold.ofOther hor.1)
  let := cs
  have := hor.1.1
  have : Nontrivial (Canon.FirstCohomology M) :=
    Canon.nontrivial_firstCohomology_of_boundary hor hb hsphere
  refine not_finite_iff_infinite.1 fun hfin => ?_
  have : Finite (Canon.AbelianizedFundamentalGroup M x) := Finite.of_surjective _
    (QuotientGroup.mk_surjective.comp Additive.toMul.surjective)
  have : Finite (Canon.singularHomology 1 M) :=
    Finite.of_equiv _ (Canon.Hurewicz.hurewiczIso x).toLinearEquiv.toEquiv
  obtain ⟨φ, hφ⟩ := exists_ne (0 : Canon.FirstCohomology M)
  exact hφ (AddMonoidHom.ext fun a => by
    obtain ⟨n, hn, ha⟩ := (isOfFinAddOrder_of_finite a).exists_nsmul_eq_zero
    have h := congrArg φ ha
    rw [map_nsmul, map_zero] at h
    exact (smul_eq_zero.1 h).resolve_left hn.ne')

/-- The fundamental group of a compact orientable irreducible 3-manifold has no involutions when it
is infinite. -/
theorem eq_one_of_mul_self {M : Type} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    (hor : Canon.IsOrientableManifold 3 M) (hirr : Canon.IsIrreducible M) {x : M}
    [Infinite (FundamentalGroup M x)] {g : FundamentalGroup M x} (hg : g * g = 1) : g = 1 := by
  have := hor.1.1
  have hπ : ∀ y : M, Subsingleton (π_ 2 M y) := fun y => by
    rcases (Canon.manifoldBoundary 3 M).eq_empty_or_nonempty with hb | hb
    · obtain ⟨X, _, _, _, ⟨e⟩⟩ := hirr.exists_halfSpaceModel hor
      have := e.compactSpace
      have := (hor.of_homeomorph e).1.1
      exact Canon.subsingleton_piTwo_of_homeomorph e.symm
        ((hirr.of_homeomorph e).subsingleton_piTwo (hor.of_homeomorph e) _)
    · exact hirr.subsingleton_piTwo_of_manifoldBoundary_nonempty hor hb y
  obtain ⟨C⟩ := hor.1.nonempty_collarPush
  obtain ⟨ψ, -, -, hψ⟩ := NormalSurfaces.TorusFamily.exists_pushIn C
    (show (0 : ℝ) < 1 / 2 by norm_num) le_rfl
  have hinj : Injective (FundamentalGroup.map ψ x) := (injective_iff_map_eq_one _).2 fun a ha => by
    have h := Canon.fundamentalGroup_map_eq_one_of_homotopic hψ (a := a) (by
      induction a using Path.Homotopic.Quotient.ind with | mk γ =>
      have h' := congrArg (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldInterior 3 M, M)) (ψ x)) ha
      rw [map_one] at h'
      exact h')
    induction a using Path.Homotopic.Quotient.ind with | mk γ =>
    exact h
  obtain ⟨cs⟩ := NormalSurfaces.TorusFamily.nonempty_chartedSpace_manifoldInterior (P := M)
  let _ := cs
  have : ConnectedSpace (Canon.manifoldInterior 3 M) :=
    isConnected_iff_connectedSpace.1 ⟨⟨_, (ψ x).2⟩, hor.1.isPreconnected_manifoldInterior⟩
  have : Infinite (FundamentalGroup (Canon.manifoldInterior 3 M) (ψ x)) :=
    Infinite.of_injective _ hinj
  exact hinj <| (map_one (FundamentalGroup.map ψ x)).symm ▸ eq_one_of_mul_self_of_piTwo
    (fun y => NormalSurfaces.TorusFamily.subsingleton_piTwo_manifoldInterior hπ C y)
    (show FundamentalGroup.map ψ x g * FundamentalGroup.map ψ x g = 1 by
      rw [← map_mul, hg, map_one])

end NormalSurfaces.Haken
