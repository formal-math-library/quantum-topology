/-
A free basis of a punctured non-orientable surface adapted to the punctures and the crosscaps.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.FundamentalGroup.FreeLoopReparam
import Canon.Lemmas.Manifold.ClosedCurveVelocity
import Canon.Lemmas.NormalSurfaces.SeifertClass.CrosscapLoops
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.PuncturedBasis.Basic
import Canon.Surface.Nonorientable

/-!
# Punctured non-orientable surfaces

The group of a closed non-orientable surface of genus `g` less `m + 1` points is free on `aᵢ` and
`pⱼ`, so that the circles round the first `m` points represent the `pⱼ` and the one round the
last represents `∏ⱼ pⱼ ∏ᵢ aᵢ²`, up to inversion.  Each `aᵢ` is the middle circle of a strip that
comes back reflected.  The discs round the points are moved onto the discs of the band model.

## Main statements

* `NormalSurfaces.SeifertClass.Crosscap.exists_strips`: the strips, where the model is mapped.
* `NormalSurfaces.SeifertClass.Crosscap.exists_mulEquiv_crosscap_punctured`: the basis.

This file contains lemmas and auxiliary definitions only.
-/

open Real Set Metric Function Topology
open FundamentalGroup (RepresentsLoop)

noncomputable section

namespace NormalSurfaces.SeifertClass.Crosscap

variable {g m : ℕ} {B S : Type*} [TopologicalSpace B] [TopologicalSpace S]

omit [TopologicalSpace S] in
/-- A continuous locally injective map of the plane to a surface is open. -/
theorem isOpenMap_of_isLocallyInjective (hplanar : ∀ x : B, Surface.IsPlanarAt x)
    {G : ℝ × ℝ → B} (hG : Continuous G) (hinj : IsLocallyInjective G) : IsOpenMap G := by
  intro W hW
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨U, hU, hpU, hUinj⟩ := hinj p
  have hV : IsOpen (W ∩ U) := hW.inter hU
  have h := Brouwer.isOpenMap_of_continuous_of_injective (E := ℝ × ℝ)
    (F := EuclideanSpace ℝ (Fin 2)) (H := EuclideanSpace ℝ (Fin 2)) (ι := id) (by simp)
    continuous_id injective_id
    (fun q : ↥(W ∩ U) =>
      have : Nonempty ↥(W ∩ U) := ⟨q⟩
      ⟨hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph, by simp⟩)
    hplanar (g := fun u : ↥(W ∩ U) => G u) (hG.comp continuous_subtype_val)
    fun u v e => Subtype.ext (hUinj u.2.2 v.2.2 e)
  refine Filter.mem_of_superset (h.isOpen_range.mem_nhds ⟨⟨p, hp, hpU⟩, rfl⟩) ?_
  rintro _ ⟨u, rfl⟩
  exact ⟨u, u.2.1, rfl⟩

/-- A periodic curve is a circle. -/
theorem exists_circle_of_periodic {G : ℝ → S} (hG : Continuous G)
    (hper : Function.Periodic G 1) :
    ∃ c : C(Circle, S), ∀ t : ℝ, c (Circle.exp (2 * π * t)) = G t := by
  let Γ : C(ℝ, S) := ⟨fun θ => G (θ / (2 * π)), hG.comp (continuous_id.div_const _)⟩
  have hfac : Function.FactorsThrough Γ Circle.exp := fun a b hab => by
    obtain ⟨k, rfl⟩ := Circle.exp_eq_exp.1 hab
    show G ((b + k * (2 * π)) / (2 * π)) = G (b / (2 * π))
    rw [add_div, mul_div_assoc, div_self (by positivity)]
    exact hper.int_mul k _
  refine ⟨Manifold.isQuotientMap_circleExp.lift Γ hfac, fun t => ?_⟩
  rw [show G t = Γ (2 * π * t) by simp [Γ, pi_ne_zero]]
  exact congrArg (fun k : C(ℝ, S) => k _) (Manifold.isQuotientMap_circleExp.lift_comp Γ hfac)

/-- **The strips.**  A continuous injection of the model into a punctured surface carries the
strip across a letter to a reflected strip whose middle circle represents that letter. -/
theorem exists_strips (hg : 0 < g) {f : closedBall (0 : ℂ) 1 → B}
    (hfib : ∀ z w, f z = f w ↔ Relation.EqvGen (Surface.CrosscapRel g) z w) (hf : Continuous f)
    (hplanar : ∀ x : B, Surface.IsPlanarAt x) {ι : S → B} (hι : IsEmbedding ι) (Φ : B ≃ₜ B)
    (κ : C(↥(⋃ k, (fun v => f (holeDisc g m k v)) '' ball 0 1)ᶜ, S))
    (hκ : ∀ y, ι (κ y) = Φ y) (j : Fin g) :
    ∃ G : ℝ × ℝ → S, Continuous G ∧ IsOpenMap G ∧ IsLocallyInjective G ∧
      (∀ t v, G (t + 1, v) = G (t, -v)) ∧
      ∃ c : C(Circle, ↥(⋃ k, (fun v => f (holeDisc g m k v)) '' ball 0 1)ᶜ),
        (∀ t : ℝ, κ (c (Circle.exp (2 * π * t))) = G (t, 0)) ∧
        ∀ t : ℝ, (c (Circle.exp (2 * π * t)) : B) = stripFun f g j.rev (t, 0) := by
  let G₀ : ℝ × ℝ → ↥(⋃ k, (fun v => f (holeDisc g m k v)) '' ball 0 1)ᶜ := fun p =>
    ⟨stripFun f g j.rev p, stripFun_mem hg hfib j.rev p⟩
  have hG₀ : Continuous G₀ := (continuous_stripFun hg hfib hf j.rev).subtype_mk _
  have hG : Continuous (κ ∘ G₀) := κ.continuous.comp hG₀
  have hcomp : ι ∘ κ ∘ G₀ = Φ ∘ stripFun f g j.rev := funext fun p => hκ (G₀ p)
  have hinj : IsLocallyInjective (κ ∘ G₀) := fun p => by
    obtain ⟨U, hU, hpU, h⟩ := isLocallyInjective_stripFun hg hfib j.rev p
    exact ⟨U, hU, hpU, fun u hu v hv e => h hu hv (Φ.injective (by
      rw [← comp_apply (f := Φ), ← hcomp, comp_apply (f := ι), e]
      exact congrFun hcomp v))⟩
  have hadd : ∀ t v, G₀ (t + 1, v) = G₀ (t, -v) := fun t v =>
    Subtype.ext (stripFun_add_one hg hfib j.rev t v)
  have hopen : IsOpenMap (ι ∘ κ ∘ G₀) := by
    rw [hcomp]
    exact Φ.isOpenMap.comp (isOpenMap_of_isLocallyInjective hplanar
      (continuous_stripFun hg hfib hf j.rev) (isLocallyInjective_stripFun hg hfib j.rev))
  obtain ⟨c, hc⟩ := exists_circle_of_periodic (G := fun t => G₀ (t, 0))
    (hG₀.comp (continuous_id.prodMk continuous_const)) fun t => by
      simpa using hadd t 0
  refine ⟨κ ∘ G₀, hG, fun W hW => ?_, hinj, fun t v => congrArg κ (hadd t v), c,
    fun t => congrArg κ (hc t), fun t => congrArg Subtype.val (hc t)⟩
  have h : (κ ∘ G₀) '' W = ι ⁻¹' ((ι ∘ κ ∘ G₀) '' W) := by
    rw [image_comp ι, preimage_image_eq _ hι.injective]
  exact h ▸ (hopen W hW).preimage hι.continuous

/-- An injective circle with the image of a round circle represents the class of the round circle
or its inverse. -/
theorem exists_sign [T2Space S] {x : S} {G : Type*} [Group G] {ψ : FundamentalGroup S x ≃* G}
    {ι : S → B} (hι : IsEmbedding ι) {d : EuclideanSpace ℝ (Fin 2) → B} (hd : Injective d)
    {γ : C(Circle, S)} (hγi : Injective γ)
    (hr : ι '' range γ = range (d ∘ Surface.circlePlane)) {w : G} {ε : ℤˣ}
    (hγ : RepresentsLoop (ψ.symm (w ^ (ε : ℤ))) γ) :
    ∃ ε' : ℤˣ, ∀ c : C(Circle, S), (∀ z, ι (c z) = d (Surface.circlePlane z)) →
      RepresentsLoop (ψ.symm (w ^ (ε' : ℤ))) c := by
  by_cases hex : ∃ c : C(Circle, S), ∀ z, ι (c z) = d (Surface.circlePlane z)
  · obtain ⟨c₀, hc₀⟩ := hex
    have huniq : ∀ c : C(Circle, S), (∀ z, ι (c z) = d (Surface.circlePlane z)) → c = c₀ :=
      fun c hc => ContinuousMap.ext fun z => hι.injective ((hc z).trans (hc₀ z).symm)
    rcases hγ.of_range_eq hγi (γ' := c₀)
      (fun z w e => Surface.injective_circlePlane (hd (by rw [← hc₀, ← hc₀, e])))
      (hι.injective.image_injective (by
        rw [hr, ← range_comp, show ι ∘ c₀ = d ∘ Surface.circlePlane from funext hc₀])) with h | h
    · exact ⟨ε, fun c hc => huniq c hc ▸ h⟩
    · refine ⟨-ε, fun c hc => huniq c hc ▸ ?_⟩
      rwa [Units.val_neg, zpow_neg, map_inv]
  · exact ⟨ε, fun c hc => absurd ⟨c, hc⟩ hex⟩

/-- **The basis.**  Generators of a free fundamental group of a punctured non-orientable surface
adapted to the punctures, with a reflected strip round each crosscap generator. -/
theorem exists_mulEquiv_crosscap_punctured [T2Space B] (hB : Surface.IsNonorientableOfGenus B g)
    (hplanar : ∀ x : B, Surface.IsPlanarAt x) {ι : S → B} (hι : IsEmbedding ι)
    {D : Fin (m + 1) → EuclideanSpace ℝ (Fin 2) → B} (hD : ∀ k, IsOpenEmbedding (D k))
    (hdisj : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1))
    (hιr : range ι = (range fun k => D k 0)ᶜ) (x : S) :
    ∃ ψ : FundamentalGroup S x ≃* FreeGroup (Fin g ⊕ Fin m),
      (∀ k, ∃ ε : ℤˣ, ∀ c : C(Circle, S), (∀ z, ι (c z) = D k (Surface.circlePlane z)) →
        RepresentsLoop (ψ.symm (boundaryWord g m k ^ (ε : ℤ))) c) ∧
      ∀ j : Fin g, ∃ G : ℝ × ℝ → S, Continuous G ∧ IsOpenMap G ∧ IsLocallyInjective G ∧
        (∀ t v, G (t + 1, v) = G (t, -v)) ∧ ∃ c : C(Circle, S),
          (∀ t : ℝ, c (Circle.exp (2 * π * t)) = G (t, 0)) ∧
          RepresentsLoop (ψ.symm (FreeGroup.of (Sum.inl j))) c := by
  obtain ⟨hg, f, hq, hfib⟩ := hB
  have : PathConnectedSpace (closedBall (0 : ℂ) 1) := isPathConnected_iff_pathConnectedSpace.1
    ((convex_closedBall 0 1).isPathConnected ⟨0, by simp⟩)
  have : PathConnectedSpace B := hq.surjective.pathConnectedSpace hq.continuous
  have : T2Space S := hι.t2Space
  let E : Fin (m + 1) → EuclideanSpace ℝ (Fin 2) → B := fun k v => f (holeDisc g m k v)
  have hE : ∀ k, IsOpenEmbedding (E k) :=
    isOpenEmbedding_holeDisc hg hfib hplanar hq.continuous
  have hEd : Pairwise fun i j => Disjoint (E i '' closedBall 0 1) (E j '' closedBall 0 1) :=
    disjoint_holeDisc hg hfib
  obtain ⟨Φ, hΦ, -⟩ := Surface.exists_homeomorph_discs hplanar hE hD hEd hdisj
    (P := ∅) (P' := ∅) (by simp) (by simp) rfl
  have hclosed : ∀ (F : EuclideanSpace ℝ (Fin 2) → B), IsOpenEmbedding F →
      F '' closedBall 0 1 = closure (F '' ball 0 1) := fun F hF => by
    rw [← closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
    exact image_closure_of_isCompact
      (by rw [closure_ball _ one_ne_zero]; exact isCompact_closedBall 0 1)
      hF.continuous.continuousOn
  have hΦs : ∀ k, Φ '' (E k '' sphere 0 1) = D k '' sphere 0 1 := fun k => by
    rw [← closedBall_sdiff_ball, image_sdiff (hE k).injective, image_sdiff Φ.injective,
      image_sdiff (hD k).injective, hclosed _ (hE k), hclosed _ (hD k), Φ.image_closure, hΦ]
  have hΦO : Φ '' (⋃ k, E k '' ball 0 1)ᶜ = (⋃ k, D k '' ball 0 1)ᶜ := by
    rw [image_compl_eq Φ.bijective, image_iUnion, iUnion_congr hΦ]
  -- the model in the punctured surface
  obtain ⟨hOpc, y, ψ, hψc, hψl⟩ := exists_model (m := m) hg hfib hq
  have hmem : ∀ z : ↥(⋃ k, E k '' ball 0 1)ᶜ, Φ z ∈ range ι := fun z => by
    rw [hιr]
    rintro ⟨k, hk⟩
    exact (hΦO ▸ mem_image_of_mem Φ z.2 : Φ z ∈ (⋃ k, D k '' ball 0 1)ᶜ)
      (mem_iUnion.2 ⟨k, 0, mem_ball_self one_pos, hk⟩)
  let κ : C(↥(⋃ k, E k '' ball 0 1)ᶜ, S) :=
    ⟨fun z => hι.toHomeomorph.symm ⟨Φ z, hmem z⟩, by fun_prop⟩
  have hικ : ∀ z, ι (κ z) = Φ z := fun z =>
    congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply _)
  obtain ⟨he, hhe⟩ := Surface.exists_homotopyEquiv_compl_balls hD hdisj hι hιr κ
    (by rw [funext hικ]; exact Φ.isEmbedding.comp IsEmbedding.subtypeVal)
    (by rw [funext hικ, range_comp' Φ, Subtype.range_coe]; exact hΦO)
  have : PathConnectedSpace ↥(⋃ k, E k '' ball 0 1)ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 hOpc
  have : PathConnectedSpace S := by
    obtain ⟨H⟩ := he.right_inv
    have hj : ∀ s : S, Joined (he.toFun (he.invFun s)) s := fun s => ⟨H.evalAt s⟩
    exact ⟨⟨x⟩, fun a b => (hj a).symm.trans
      (((PathConnectedSpace.joined (he.invFun a) (he.invFun b)).map he.toFun.continuous).trans
        (hj b))⟩
  obtain ⟨q⟩ := PathConnectedSpace.joined (he.toFun y) x
  let ψS := ((MulEquiv.ofBijective (FundamentalGroup.map he.toFun y)
    (FundamentalGroup.mulEquivOfHomotopyEquiv he y).bijective).trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPath q)).symm.trans ψ
  have hval : ∀ w c, RepresentsLoop (ψ.symm w) c → RepresentsLoop (ψS.symm w) (κ.comp c) := by
    intro w c h
    have h' := (FundamentalGroup.representsLoop_mulEquivOfPath_iff q).2 (h.map he.toFun)
    rw [← hhe]
    exact h'
  refine ⟨ψS, fun k => ?_, fun j => ?_⟩
  · obtain ⟨ε, hε⟩ := hψc k
    have hsph : ∀ z, Surface.circlePlane z ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun z =>
      mem_sphere_zero_iff_norm.2 (Surface.norm_circlePlane z)
    have hEmem : ∀ z, E k (Surface.circlePlane z) ∈ (⋃ k, E k '' ball 0 1)ᶜ := fun z hz => by
      obtain ⟨l, v, hv, hvz⟩ := mem_iUnion.1 hz
      rcases eq_or_ne l k with rfl | hlk
      · rw [(hE l).injective hvz, mem_ball_zero_iff, Surface.norm_circlePlane] at hv
        exact lt_irrefl _ hv
      · exact disjoint_left.1 (hEd hlk) ⟨v, ball_subset_closedBall hv, rfl⟩
          ⟨_, sphere_subset_closedBall (hsph z), hvz.symm⟩
    let γ : C(Circle, ↥(⋃ k, E k '' ball 0 1)ᶜ) := ⟨fun z => ⟨_, hEmem z⟩,
      ((hE k).continuous.comp Surface.continuous_circlePlane).subtype_mk _⟩
    have hγ := hval _ _ (hε γ fun z => rfl)
    exact exists_sign hι (hD k).injective (fun z w e => Surface.injective_circlePlane
      ((hE k).injective (Φ.injective (by
        have := congrArg ι e
        simpa [hικ, γ] using this))))
      (by rw [← range_comp, show ι ∘ κ.comp γ = Φ ∘ E k ∘ Surface.circlePlane from
        funext fun z => hικ (γ z), range_comp Φ, range_comp (E k), range_comp (D k),
        Surface.range_circlePlane, hΦs]) hγ
  · obtain ⟨G, hGc, hGo, hGi, hGadd, c, hcG, hcs⟩ :=
      exists_strips hg hfib hq.continuous hplanar hι Φ κ hικ j
    exact ⟨G, hGc, hGo, hGi, hGadd, κ.comp c, hcG, hval _ _ (hψl j c hcs)⟩

end NormalSurfaces.SeifertClass.Crosscap
