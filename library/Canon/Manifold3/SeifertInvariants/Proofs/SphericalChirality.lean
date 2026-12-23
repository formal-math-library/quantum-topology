/-
Chirality of closed 3-manifolds whose subgroups of order three are conjugate.
-/
import Canon.Bridge.Proofs.Manifold.OrientedHomeomorph
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.Covering.LiftConjugation
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.FundamentalGroup.SeparatedComplement
import Canon.Manifold3.SeifertInvariants.Proofs.SphericalLinking
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.TetrahedronDisc
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.TopologicalGluing
import Canon.Other.Proofs.Lemmas.Manifold.DoubleSwap
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.Smoothing
import Canon.Other.Proofs.Lemmas.Manifold.LocalHomeomorphPullback

/-!
# Chirality by the threefold cover

Let the fundamental group of a closed oriented 3-manifold be finite, with an element of order
three to a power of which every element of order three is conjugate. A self-homeomorphism lifts
to the covering space with that cyclic group, and this has first homology of order three, so the
self-homeomorphism preserves orientation.

## Main results

* `NormalSurfaces.SeifertClass.preserving_or_neg`: homeomorphisms onto smooth manifolds preserve
  or reverse orientation.
* `NormalSurfaces.SeifertClass.not_homeomorphPreserves_neg_of_conjugate`: the chirality.
-/

open Set Function Topology
open scoped Manifold ContDiff
open CategoryTheory AlgebraicTopology

noncomputable section

namespace NormalSurfaces.SeifertClass

open Canon

universe u


/-- About every point of a once differentiable manifold there is an open embedding of space with
bijective differential at the centre. -/
theorem exists_isOpenEmbedding_bijective {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] (x : M) :
    ∃ c : EuclideanSpace ℝ (Fin 3) → M, IsOpenEmbedding c ∧ MDifferentiableAt (𝓡 3) (𝓡 3) c 0 ∧
      Bijective (differential (𝓡 3) (𝓡 3) c 0) := by
  set φ := chartAt (EuclideanSpace ℝ (Fin 3)) x
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 φ.open_target (φ x)
    (φ.map_source (mem_chart_source (EuclideanSpace ℝ (Fin 3)) x))
  let u := OpenPartialHomeomorph.univBall (φ x) r
  have hut : u.target = Metric.ball (φ x) r := OpenPartialHomeomorph.univBall_target _ hr
  have hsrc : (u.trans φ.symm).source = univ := by
    ext y
    have : u y ∈ u.target := u.map_source (by simp [u])
    simp [u, hrt (hut ▸ this)]
  have hu : u.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨(OpenPartialHomeomorph.contDiff_univBall (n := 1)).contMDiff.mdifferentiable
        one_ne_zero |>.mdifferentiableOn,
      (hut ▸ (OpenPartialHomeomorph.contDiffOn_univBall_symm
          (n := 1)).contMDiffOn).mdifferentiableOn
        one_ne_zero⟩
  have h := hu.trans (mdifferentiable_chart (I := 𝓡 3) x).symm
  have h0 : (0 : (EuclideanSpace ℝ (Fin 3))) ∈ (u.trans φ.symm).source := hsrc ▸ mem_univ _
  exact ⟨u.trans φ.symm, (u.trans φ.symm).isOpenEmbedding hsrc, h.mdifferentiableAt h0,
    h.mfderiv_bijective h0⟩

/-- A homeomorphism of a connected oriented manifold onto a smooth one preserves or reverses
orientation. -/
theorem preserving_or_neg {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] {N : Type*} [TopologicalSpace N] [T2Space N] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (o : ManifoldOrientation (𝓡 3) M)
    (o' : ManifoldOrientation (𝓡 3) N) (e : M ≃ₜ N) :
    IsTopologicallyOrientationPreserving o o' e ∨
      IsTopologicallyOrientationPreserving o (-o') e := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨c, hc, hcd, hcb⟩ := exists_isOpenEmbedding_bijective x
  obtain ⟨s, hs', hs⟩ : ∃ s, (s = standardOrientation 3 ∨ s = -standardOrientation 3) ∧
      IsTopologicallyOrientationPreservingAt s o c 0 := by
    rcases preservesOrientationAt_or_neg (o := standardOrientation 3) (o' := o) hcb with h | h
    · exact ⟨_, .inl rfl, h.isTopologicallyOrientationPreservingAt hc.continuous hcd hcb⟩
    · refine ⟨_, .inr rfl, ?_⟩
      simpa using (h.isTopologicallyOrientationPreservingAt hc.continuous hcd hcb).neg
  have hp : IsOpenEmbedding (e ∘ c) := e.isOpenEmbedding.comp hc
  have key : ∀ o'' : ManifoldOrientation (𝓡 3) N,
      IsTopologicallyOrientationPreservingAt s o'' (e ∘ c) 0 →
      IsTopologicallyOrientationPreserving o o'' e := fun o'' h =>
    isTopologicallyOrientationPreserving_of_at e.continuous e.injective
      ((isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ 0)
        hc.continuous.continuousOn hc.injective.injOn isOpen_univ (mem_univ _)
        e.continuous.continuousOn e.injective.injOn hs).1 h)
  rcases isTopologicallyOrientationPreserving_or_neg o' hp with h | h <;>
    rcases hs' with rfl | rfl
  · exact .inl (key _ (h.at 0))
  · exact .inr (key _ (h.neg_neg_orientations.at 0))
  · refine .inr (key _ ?_)
    simpa using h.neg_neg_orientations.at 0
  · exact .inl (key _ (h.at 0))

/-- A lift of a homeomorphism to a simply connected cover that normalises the cyclic subgroup
of order three to which all elements of order three are conjugate. -/
theorem exists_lift_normalising {N : Type} [TopologicalSpace N] {E : Type} [TopologicalSpace E]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {G : Type} [Group G]
    [MulAction G E] [ContinuousConstSMul G E] [IsCancelSMul G E] {p : E → N}
    (hp : IsQuotientCoveringMap p G) (e : E) {g : G} (hg : orderOf g = 3)
    (hconj : ∀ g', orderOf g' = 3 → ∃ c, c * g' * c⁻¹ ∈ Subgroup.zpowers g) (f : N ≃ₜ N) :
    ∃ F' : E ≃ₜ E, (∀ z, p (F' z) = f (p z)) ∧
      ∀ k ∈ Subgroup.zpowers g, ∀ z, ∃ k' ∈ Subgroup.zpowers g, F' (k • z) = k' • F' z := by
  have hfp : IsCoveringMap (f ∘ p) := hp.isCoveringMap.homeomorph_comp f
  obtain ⟨y, hy⟩ := hp.surjective (f (p e))
  obtain ⟨F, hF, -⟩ := hfp.exists_homeomorph_of_simplyConnected hp.isCoveringMap e y hy.symm
  have hFp : ∀ z, p (F z) = f (p z) := fun z => congrFun hF z
  have hδ : ∀ (k : G) z, ∃ k', F (k • z) = k' • F z := fun k z => by
    obtain ⟨k', hk'⟩ := hp.apply_eq_iff_mem_orbit.1 (show p (F (k • z)) = p (F z) by
      rw [hFp, hFp, hp.apply_eq_iff_mem_orbit.2 ⟨k, rfl⟩])
    exact ⟨k', hk'.symm⟩
  choose θ hθ using fun k => hδ k e
  have hθ' : ∀ (k : G) z, F (k • z) = θ k • F z := fun k => congrFun (hp.isCoveringMap.eq_of_comp_eq
    (F.continuous.comp (continuous_const_smul k)) ((continuous_const_smul _).comp F.continuous)
    (funext fun z => by
      show p (F (k • z)) = p (θ k • F z)
      rw [hFp, hp.apply_eq_iff_mem_orbit.2 ⟨k, rfl⟩, hp.apply_eq_iff_mem_orbit.2 ⟨θ k, rfl⟩, hFp])
    e (hθ k))
  have hθm : ∀ k l, θ (k * l) = θ k * θ l := fun k l =>
    IsCancelSMul.right_cancel _ _ (F e) (by rw [← hθ', mul_smul, mul_smul, hθ', hθ'])
  let θh : G →* G := MonoidHom.mk' θ hθm
  have hθi : Injective θh := (injective_iff_map_eq_one θh).2 fun k hk => by
    have h := hθ' k e
    rw [show θ k = 1 from hk, one_smul] at h
    exact IsCancelSMul.right_cancel _ _ e ((F.injective h).trans (one_smul G e).symm)
  obtain ⟨c, hc⟩ := hconj (θh g) (by rw [orderOf_injective θh hθi, hg])
  let F' : E ≃ₜ E := F.trans (Homeomorph.smul c)
  have hF'p : ∀ z, p (F' z) = f (p z) := fun z => by
    show p (c • F z) = _
    rw [hp.apply_eq_iff_mem_orbit.2 ⟨c, rfl⟩, hFp]
  set K := Subgroup.zpowers g
  have hK : ∀ k ∈ K, ∀ z, ∃ k' ∈ K, F' (k • z) = k' • F' z := fun k hk z => by
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hk
    refine ⟨(c * θh g * c⁻¹) ^ j, K.zpow_mem hc j, ?_⟩
    show c • F (g ^ j • z) = (c * θh g * c⁻¹) ^ j • c • F z
    rw [hθ', ← mul_smul, ← mul_smul, conj_zpow, ← map_zpow]
    simp [mul_assoc, θh]
  exact ⟨F', hF'p, hK⟩

/-- A homeomorphism over an orientation reversing one, along a local homeomorphism that
preserves orientation, reverses orientation. -/
theorem reversing_of_semiconj {N Y : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : ManifoldOrientation (𝓡 3) N} {oY : ManifoldOrientation (𝓡 3) Y} {r : Y → N}
    (hr : IsLocalHomeomorph r) (hrT : IsTopologicallyOrientationPreserving oY o r) {f : N ≃ₜ N}
    (hf : IsTopologicallyOrientationPreserving o (-o) f) {F₁ : Y ≃ₜ Y}
    (hF₁ : ∀ w, r (F₁ w) = f (r w)) : IsTopologicallyOrientationPreserving oY (-oY) F₁ := by
  refine isTopologicallyOrientationPreserving_iff_forall_at.2 ⟨F₁.continuous, fun w => ?_⟩
  obtain ⟨a, ha, hae⟩ := hr w
  obtain ⟨b, hb, hbe⟩ := hr (F₁ w)
  have hai : InjOn r a.source := hae ▸ a.injOn
  have hbi : InjOn r b.source := hbe ▸ b.injOn
  have h1 : IsTopologicallyOrientationPreservingAt oY (-o) (f ∘ r) w :=
    (isTopologicallyOrientationPreservingAt_comp_iff a.open_source ha hr.continuous.continuousOn
      hai isOpen_univ (mem_univ _) f.continuous.continuousOn f.injective.injOn (hrT.at w)).2
      (hf.at _)
  have h2 : IsTopologicallyOrientationPreservingAt oY (-oY) F₁ w ∨
      IsTopologicallyOrientationPreservingAt oY oY F₁ w := by
    rcases preserving_or_neg oY oY F₁ with h | h
    exacts [.inr (h.at w), .inl (h.at w)]
  rcases h2 with h | h
  · exact h
  · exfalso
    have h3 : IsTopologicallyOrientationPreservingAt oY o (r ∘ F₁) w :=
      (isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ w)
        F₁.continuous.continuousOn F₁.injective.injOn b.open_source hb
        hr.continuous.continuousOn hbi h).2 (hrT.at _)
    rw [funext hF₁ (f := r ∘ F₁) (g := f ∘ r)] at h3
    refine h3.not_neg_left (f.continuous.comp hr.continuous).continuousAt ?_
    simpa using h1.neg

/-- A self-homeomorphism of the quotient of a simply connected space by a finite group
preserves orientation when every element of order three is conjugate to a power of one. -/
theorem not_reversing_of_deck {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (o : ManifoldOrientation (𝓡 3) N) {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
    {G : Type} [Group G] [Finite G] [MulAction G E] {p : E → N} (hp : IsQuotientCoveringMap p G)
    {x₀ : N} (e₀ : p ⁻¹' {x₀}) {g : G} (hg : orderOf g = 3)
    (hconj : ∀ g', orderOf g' = 3 → ∃ c, c * g' * c⁻¹ ∈ Subgroup.zpowers g) (f : N ≃ₜ N) :
    ¬IsTopologicallyOrientationPreserving o (-o) f := by
  intro hf
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have := hp.isCoveringMap.t2Space
  have := hp.compactSpace_of_finite
  have := hp.isCancelSMul
  have := hp.toContinuousConstSMul
  have := hp.isCoveringMap.isLocalHomeomorph.locallyPathConnectedSpace
  obtain ⟨F', hF'p, hK⟩ := exists_lift_normalising hp e₀.1 hg hconj f
  -- the quotient by the cyclic group of order three
  set K := Subgroup.zpowers g
  let Y := Quotient (MulAction.orbitRel K E)
  let q : E → Y := Quotient.mk _
  have : ContinuousConstSMul K E := ⟨fun k => continuous_const_smul (k : G)⟩
  have : ProperlyDiscontinuousSMul K E := Finite.to_properlyDiscontinuousSMul
  have hqf : IsQuotientMap q := isQuotientMap_quotient_mk'
  have hq : IsQuotientCoveringMap q K := by
    refine hqf.isQuotientCoveringMap_of_properlyDiscontinuousSMul (G := K) ?_
    exact fun {a b} => Quotient.eq
  let r : Y → N := Quotient.lift p fun a b ⟨k, hk⟩ =>
    (hp.apply_eq_iff_mem_orbit.2 ⟨(k : G), hk⟩)
  have hr : IsLocalHomeomorph r := by
    refine IsLocalHomeomorph.mk r fun y'' => ?_
    obtain ⟨z, rfl⟩ := hq.surjective y''
    obtain ⟨a, ha, hae⟩ := hq.isCoveringMap.isLocalHomeomorph z
    obtain ⟨b, hb, hbe⟩ := hp.isCoveringMap.isLocalHomeomorph z
    refine ⟨a.symm.trans b, ⟨hae ▸ a.map_source ha, by
      show a.symm (q z) ∈ b.source
      rw [hae, a.left_inv ha]; exact hb⟩, fun w hw => ?_⟩
    show r w = b (a.symm w)
    rw [← hbe]
    show r w = r (q (a.symm w))
    rw [hae, a.right_inv hw.1]
  have : T2Space Y := inferInstance
  have : CompactSpace Y := hq.surjective.compactSpace hq.continuous
  have : ConnectedSpace Y := hq.surjective.connectedSpace hq.continuous
  -- the descent
  have hK' : ∀ k ∈ K, ∀ z, ∃ k' ∈ K, F'.symm (k • z) = k' • F'.symm z := by
    intro k hk z
    let φ : K → K := fun l => ⟨(hK l l.2 (F'.symm z)).choose,
      (hK l l.2 (F'.symm z)).choose_spec.1⟩
    have hφ : ∀ l : K, F' ((l : G) • F'.symm z) = (φ l : G) • z := fun l => by
      exact (hK l l.2 (F'.symm z)).choose_spec.2.trans
        (congrArg (_ • ·) (F'.apply_symm_apply z))
    have hφi : Injective φ := fun l l' h => Subtype.ext (IsCancelSMul.right_cancel _ _
      (F'.symm z) (F'.injective (by rw [hφ, hφ, h])))
    obtain ⟨l, hl⟩ := (Finite.injective_iff_surjective.1 hφi) ⟨k, hk⟩
    refine ⟨l, l.2, F'.injective ?_⟩
    rw [F'.apply_symm_apply, hφ, hl]
  let F₁ : Y ≃ₜ Y := {
    toFun := Quotient.map' F' fun a b ⟨k, hk⟩ => by
      obtain ⟨k', hk', h⟩ := hK k k.2 b
      exact ⟨⟨k', hk'⟩, by rw [← hk]; exact h.symm⟩
    invFun := Quotient.map' F'.symm fun a b ⟨k, hk⟩ => by
      obtain ⟨k', hk', h⟩ := hK' k k.2 b
      exact ⟨⟨k', hk'⟩, by rw [← hk]; exact h.symm⟩
    left_inv := fun w => Quotient.inductionOn w fun a => by
      exact congrArg q (F'.symm_apply_apply a)
    right_inv := fun w => Quotient.inductionOn w fun a => by
      exact congrArg q (F'.apply_symm_apply a)
    continuous_toFun := F'.continuous.quotient_map' _
    continuous_invFun := F'.symm.continuous.quotient_map' _ }
  have hF₁ : ∀ w, r (F₁ w) = f (r w) := fun w => Quotient.inductionOn w hF'p
  -- the smooth structure and orientation
  obtain ⟨cs, hY, hrd⟩ := hr.exists_isManifold_pullback (I := 𝓡 3) (H := EuclideanSpace ℝ (Fin 3))
      (f := r)
  have hrb : ∀ w, Bijective (differential (𝓡 3) (𝓡 3) r w) := fun w =>
    (hrd w).bijective_mfderiv (by simp)
  let oY := o.comap r (hrd.contMDiff.of_le (by simp)) hrb
  have hrT : IsTopologicallyOrientationPreserving oY o r :=
    isTopologicallyOrientationPreserving_of_mdifferentiable
      (hrd.contMDiff.mdifferentiable (by simp))
      (o.isOrientationPreserving_comap r _ hrb)
  have hrev := reversing_of_semiconj hr hrT hf hF₁
  -- its homology
  refine not_reversing_of_card_homology_eq_three oY ?_ F₁ hrev
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  let y₀ : Y := q e₀.1
  let eY : FundamentalGroup Y y₀ ≃* K := hq.deckEquiv ⟨e₀.1, rfl⟩
  let _ : CommGroup K := { (inferInstance : Group K) with mul_comm := mul_comm' }
  refine (Nat.card_congr (abelianizedHomologyEquiv y₀).toEquiv).symm.trans ?_
  rw [Nat.card_congr Additive.toMul, Nat.card_congr (eY.abelianizationCongr.trans
    (Abelianization.equivOfComm (H := K)).symm).toEquiv, Nat.card_zpowers, hg]

/-- **Chirality.**  A self-homeomorphism of a closed connected oriented 3-manifold with finite
fundamental group preserves orientation when all elements of order three are conjugate to powers
of one of them. -/
theorem not_homeomorphPreserves_neg_of_conjugate {M : Type u} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold
        (𝓡 3) 1 M]
    (o : Manifold.Orientation (𝓡 3) M) (x : M) [Finite (FundamentalGroup M x)]
    (hconj : ∃ g : FundamentalGroup M x, orderOf g = 3 ∧
      ∀ g', orderOf g' = 3 → ∃ c, c * g' * c⁻¹ ∈ Subgroup.zpowers g)
    (f : M ≃ₜ M) : ¬o.HomeomorphPreserves (-o) f := by
  intro hf
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact
      (EuclideanSpace ℝ (Fin 3)) M
  have hor : IsOrientableManifold 3 M :=
    isOrientableManifold_of_manifoldOrientation o.toOther
  obtain ⟨X, _, ⟨e₁⟩⟩ := hor.1.exists_homeomorph_type
  have := e₁.compactSpace
  let j : (⊥ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) → X := fun z => absurd z.2
      (notMem_empty _)
  have : IsEmpty (⊥ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) :=
    ⟨fun z => absurd z.2 (notMem_empty _)⟩
  obtain ⟨N, h, -⟩ := exists_closedOrientedManifold_extending (hor.of_homeomorph e₁)
    (manifoldBoundary_eq_empty_iff.2 (by
      rw [← image_manifoldInterior e₁, manifoldInterior_eq_univ_of_chartedSpace,
        image_univ_of_surjective e₁.surjective])) (j := j)
    (.of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 isEmptyElim) isEmptyElim
      fun s _ => by rw [eq_empty_of_isEmpty s]; simp) isCompact_empty
  let e : M ≃ₜ N.carrier := e₁.trans h
  have : ConnectedSpace N.carrier := e.surjective.connectedSpace e.continuous
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N.carrier
  have : PathConnectedSpace N.carrier := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  -- the reversed homeomorphism of the smooth model
  have hrev : IsTopologicallyOrientationPreserving N.orientation (-N.orientation)
      (e.symm.trans (f.trans e)) := by
    have hfo : IsTopologicallyOrientationPreserving o.toOther (-o.toOther) f :=
      (o.homeomorphPreserves_toOther_iff (-o) f).2 hf
    rcases preserving_or_neg o.toOther N.orientation e with he | he
    · exact (he.neg_neg_orientations.homeomorph_trans hfo).homeomorph_trans he.homeomorph_symm
    · have h1 := he.neg_neg_orientations
      have h2 := (h1.homeomorph_trans hfo).homeomorph_trans he.homeomorph_symm
      simpa using h2.neg_neg_orientations
  -- the covering
  obtain ⟨ψ⟩ := FundamentalGroup.nonempty_mulEquiv_apply_homeomorph e x
  obtain ⟨g, hg, hc⟩ := hconj
  have : Finite (FundamentalGroup N.carrier (e x)) := Finite.of_equiv _ ψ.toEquiv
  obtain ⟨E, tE, act, p, hp, e₀, he₀⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq
      (G := FundamentalGroup N.carrier (e x)) (MulEquiv.inv' _).toMonoidHom
      (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 3)) N.carrier)
  have : SimplyConnectedSpace E := hp.simplyConnectedSpace_of_bijective e₀ (by
    rw [he₀]; exact (MulEquiv.inv' _).bijective)
  refine not_reversing_of_deck N.orientation hp e₀ (g := ψ g) (by rw [ψ.orderOf_eq, hg])
    (fun g' hg' => ?_) _ hrev
  obtain ⟨c, hc'⟩ := hc (ψ.symm g') (by rw [ψ.symm.orderOf_eq, hg'])
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 hc'
  refine ⟨ψ c, Subgroup.mem_zpowers_iff.2 ⟨i, ?_⟩⟩
  rw [← map_zpow, hi, map_mul, map_mul, map_inv, ψ.apply_symm_apply]

end NormalSurfaces.SeifertClass
