/-
Properties of compact sides that pass back along cuts by witnesses.
-/
import Canon.Manifold3.Hierarchy.Proofs.Bounded.ComponentCut
import Canon.Manifold3.Hierarchy.Proofs.Bounded.DiscFrame
import Canon.Manifold3.Hierarchy.Proofs.Bounded.Witness
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.ComponentSteps
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Termination
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability

/-!
# Properties that pass back along witness cuts

A property of compact sides that is invariant under homeomorphisms, holds of balls, follows from
that of the components and passes back along cuts by connected witnesses holds of every proper
side with sphere condition into which discs retreat, in an oriented manifold whose spheres bound
balls: discs are cut only along essential rims, and stages along one component of a surface.
The witnesses may be asked to be discs least for a given function among the discs with essential
rims of their level, or least cut surfaces for a given function.

## Main definitions

* `NormalSurfaces.Haken.Hierarchy.IsEssentialRim`

## Main results

* `NormalSurfaces.Haken.Hierarchy.property_of_minimal_witness_cuts`
* `NormalSurfaces.Haken.Hierarchy.property_of_witness_cuts`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace NormalSurfaces.Haken.Hierarchy

open Canon Canon.Chartwise

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- An essential rim of a side: the circle of a meridian chart that bounds no disc in the edge. -/
def IsEssentialRim (k : N → ℝ) (J : Set N) : Prop :=
  ∃ e : OpenPartialHomeomorph (ℂ × ℝ) N, IsMeridianChart k e ∧
    J = (fun z : ℂ => e (z, (0 : ℝ))) '' sphere 0 1 ∧ ¬ BoundsDiscIn {x | k x = 0} J

omit [ConnectedSpace N] in
/-- A connected side with sphere condition, retreating discs and injective edge is a ball or a
stage, so a property of balls and of the stages inside holds of it. -/
private theorem of_connected_side {R : (N → ℝ) → Prop}
    (hball : ∀ k, IsCompactSide k →
      Nonempty ({x // 0 ≤ k x} ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) → R k)
    {O : Set N} (hst : ∀ k, IsStage univ k → {x | 0 ≤ k x} ⊆ O → R k) {k : N → ℝ}
    (hk : IsCompactSide k) (hkc : IsConnected {x | 0 ≤ k x})
    (hb : SpheresBoundBalls {x | 0 < k x}) (hr : DiscsRetreat univ {x | 0 ≤ k x})
    (hi : HasInjectiveEdge k) (hne : {x | k x = 0}.Nonempty) (hkO : {x | 0 ≤ k x} ⊆ O) : R k := by
  by_cases hsph : ∃ x₀, k x₀ = 0 ∧ Nonempty (connectedComponentIn {y | k y = 0} x₀ ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  · obtain ⟨x₀, hx₀, hs⟩ := hsph
    obtain ⟨φ⟩ := hk.nonempty_homeomorph_closedBall hb hx₀ hs
    exact hball k hk ⟨(Homeomorph.setCongr ((hkc.isPreconnected.subset_connectedComponentIn
      (x := x₀) hx₀.ge subset_rfl).antisymm (connectedComponentIn_subset _ _))).trans φ⟩
  · exact hst k ⟨hk, hkc, subset_univ _, hb, hr, hi, hne,
      fun z hz => ⟨fun q => hsph ⟨z, hz, ⟨q⟩⟩⟩⟩ hkO

/-- A property of sides that passes along homeomorphisms and from components, holds of balls and
passes back along cuts by connected witnesses that are discs of meridian charts least for `ν` among
those with essential rims, or cut surfaces of stages least for `μ`, holds of every proper side
into which discs retreat. -/
theorem property_of_minimal_witness_cuts {α β : Type*} [LinearOrder α] [WellFoundedLT α]
    [LinearOrder β] [WellFoundedLT β] (ν : (N → ℝ) → Set N → β)
    (μ : ∀ k : N → ℝ, Set {x // 0 ≤ k x} → α) (oN : ManifoldOrientation (𝓡 3) N)
    (hN : SpheresBoundBalls (univ : Set N)) {R : (N → ℝ) → Prop}
    (hR : ∀ h k : N → ℝ, IsCompactSide h → IsCompactSide k → R k →
      ({x // 0 ≤ h x} ≃ₜ {x // 0 ≤ k x}) → R h)
    (hcomp : ∀ h, IsCompactSide h → (∀ x, 0 ≤ h x → ∃ k, IsCompactSide k ∧
      {y | 0 ≤ k y} = connectedComponentIn {y | 0 ≤ h y} x ∧ R k) → R h)
    (hball : ∀ k, IsCompactSide k →
      Nonempty ({x // 0 ≤ k x} ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) → R k)
    (hcut : ∀ (k k' : N → ℝ) [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ k x}]
      [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ k x}] (S : Set {x // 0 ≤ k x}) (D : CutFrame S),
      IsCompactSide k → SpheresBoundBalls {x | 0 < k x} → IsSmoothTwoSidedSurface S →
      IsConnected S → Manifold3.IsTopologicalHaken.IsWitness S →
      ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ k x} → N) →
      manifoldBoundary 3 {x // 0 ≤ k x} = {x : {x // 0 ≤ k x} | k x = 0} →
      (∀ r : N → {x // 0 ≤ k x}, (∀ x : {x // 0 ≤ k x}, r x = x) →
        ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ k x}) →
      (Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) ∧
          IsEssentialRim k (Subtype.val '' (S ∩ manifoldBoundary 3 {x // 0 ≤ k x})) ∧
          (∀ e : OpenPartialHomeomorph (ℂ × ℝ) N, IsMeridianChart k e →
            ¬ BoundsDiscIn {x | k x = 0} ((fun z : ℂ => e (z, (0 : ℝ))) '' sphere 0 1) →
              ν k (Subtype.val '' S) ≤ ν k ((fun z : ℂ => e (z, (0 : ℝ))) '' closedBall 0 1)) ∨
        IsStage univ k ∧ IsCutSurface S ∧ ∀ T, IsCutSurface T → μ k S ≤ μ k T) →
      IsCompactSide k' → Nonempty (D.cutCore ≃ₜ {x // 0 ≤ k' x}) → R k' → R k)
    {h : N → ℝ} (hh : IsCompactSide h) (hb : SpheresBoundBalls {x | 0 < h x})
    (hr : DiscsRetreat univ {x | 0 ≤ h x}) (hne : {x | 0 ≤ h x} ≠ univ) : R h := by
  classical
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hor : IsOrientableManifold 3 N := isOrientableManifold_of_manifoldOrientation oN
  -- inside a side the property fails only if it fails at a stage
  have hside : ∀ h, IsCompactSide h → SpheresBoundBalls {x | 0 < h x} →
      DiscsRetreat univ {x | 0 ≤ h x} → {x | 0 ≤ h x} ≠ univ →
      (∀ k, IsStage univ k → {x | 0 ≤ k x} ⊆ {x | 0 ≤ h x} → R k) → R h := by
    suffices H : ∀ (n : ℕ) (h : N → ℝ), IsCompactSide h → SpheresBoundBalls {x | 0 < h x} →
        surfaceWeight {x // h x = 0} = n → DiscsRetreat univ {x | 0 ≤ h x} →
        {x | 0 ≤ h x} ≠ univ → (∀ k, IsStage univ k → {x | 0 ≤ k x} ⊆ {x | 0 ≤ h x} → R k) → R h
      from fun h hh hb => H _ h hh hb rfl
    intro n
    induction n using Nat.strong_induction_on with | _ n ihn => ?_
    intro h hh hb
    refine IsCompactSide.induction_disc (Q := fun h => surfaceWeight {x // h x = 0} = n →
        DiscsRetreat univ {x | 0 ≤ h x} → {x | 0 ≤ h x} ≠ univ →
        (∀ k, IsStage univ k → {x | 0 ≤ k x} ⊆ {x | 0 ≤ h x} → R k) → R h)
      (R := fun h ε => IsShrinkHeight h ε ∧
        surfaceWeight {x // h x - ε = 0} = surfaceWeight {x // h x = 0})
      (fun h hh => by
        obtain ⟨δ₁, hδ₁, h₁⟩ := hh.exists_shrink
        obtain ⟨δ₂, hδ₂, h₂⟩ := hh.exists_nearby_levels
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε h0 hε => ⟨h₁ ε h0 (hε.trans (min_le_left _ _)),
          (surfaceWeight_congr (h₂ ε h0 (hε.trans (min_le_right _ _))).2.1.some).symm⟩⟩) ?_ ?_ hh hb
    · intro h hh hb hi _ hr hne hst
      refine hcomp h hh fun x hx => ?_
      have := hh.locallyPathConnectedSpace
      obtain ⟨k, hk, hk0, hkp, hke⟩ := hh.exists_component hx
      refine ⟨k, hk, hk0, ?_⟩
      have hP : ∃ y, connectedComponentIn {y | 0 ≤ h y} x =
          connectedComponentIn {y | 0 ≤ h y} y := ⟨x, rfl⟩
      have hkh : {y | 0 ≤ k y} ⊆ {y | 0 ≤ h y} := hk0.le.trans (connectedComponentIn_subset _ _)
      have hkc : IsConnected {y | 0 ≤ k y} := hk0 ▸
        (⟨⟨x, mem_connectedComponentIn (show x ∈ {y | 0 ≤ h y} from hx)⟩,
          isPreconnected_connectedComponentIn⟩ : IsConnected _)
      exact of_connected_side hball hst hk hkc (hkp ▸ hb.component hP) (hk0 ▸ hr.component hP)
        (hi.component hP hk0 hke)
        (hk.nonempty_edge hkc.nonempty fun hu => hne (univ_subset_iff.1 (hu ▸ hkh))) hkh
    · intro h ε e₀ _ _ hh _ hε ⟨hs, hw⟩ hhε hbε he₀ hno₀ _ _ _ hn hr hne hst
      -- a chart with least disc at this level, and the cut along it
      obtain ⟨_, ⟨e, ⟨he, hno⟩, rfl⟩, hmin⟩ := wellFounded_lt.has_min
        ((fun e : OpenPartialHomeomorph (ℂ × ℝ) N =>
            ν (fun x => h x - ε) ((fun z : ℂ => e (z, (0 : ℝ))) '' closedBall 0 1)) ''
          {e | IsMeridianChart (fun x => h x - ε) e ∧ ¬ BoundsDiscIn {x | h x - ε = 0}
            ((fun z : ℂ => e (z, (0 : ℝ))) '' sphere 0 1)})
        (Nonempty.image _ ⟨e₀, he₀, hno₀⟩)
      obtain ⟨τ, hτ, hslab⟩ := exists_slab_subset e.open_source he.disc_subset
      obtain ⟨h₁, hc⟩ := he.exists_isHandleCut hhε.contMDiff hhε.regular hτ (hslab τ le_rfl)
      have hh₁ : IsCompactSide h₁ := hc.isCompactSide he hhε
      have hb₁ := hc.spheresBoundBalls he hbε
      obtain ⟨hsub₁, hr₁⟩ := hc.discsRetreat he hh hh₁ hε hs
      have hsub : {x | 0 ≤ h₁ x} ⊆ {x | 0 ≤ h x} := hsub₁.trans fun x (hx : 0 < h x) => hx.le
      have hR₁ : R h₁ := ihn _ ((hc.surfaceWeight_zeros_lt he hhε hno).trans_eq (hw.trans hn)) h₁
        hh₁ hb₁ rfl (hr.trans hr₁ hsub)
        (fun hu => hne (univ_subset_iff.1 (hu ▸ hsub))) fun k hk hks => hst k hk (hks.trans hsub)
      obtain ⟨cs, hM, hval, hbd, hinv⟩ := hhε.exists_sideManifold
      obtain ⟨S, D, hS, hinj, hconn, hSb, hball', hrim, himage, hcore⟩ :=
        exists_discFrame hc he hhε hval hbd hinv
      have : CompactSpace {x // 0 ≤ h x - ε} := isCompact_iff_compactSpace.1 hhε.isCompact
      have hdisc : ¬ BoundsDiscIn (manifoldBoundary 3 {x // 0 ≤ h x - ε})
          (S ∩ manifoldBoundary 3 {x // 0 ≤ h x - ε}) := fun ⟨d, hd, hdB, hdrim⟩ => by
        refine hno ⟨Subtype.val ∘ d, IsEmbedding.subtypeVal.comp hd, ?_, ?_⟩
        · rintro _ ⟨p, rfl⟩
          exact hbd.le (hdB ⟨p, rfl⟩)
        · rw [image_comp, hdrim, hrim]
      obtain ⟨Φ⟩ := hs.nonempty_homeomorph
      exact hR h _ hh hhε (hcut _ h₁ S D hhε hbε hS hconn
        (isWitness_of_smooth (hhε.isOrientableManifold hor) hS hconn hinj hSb fun _ => hdisc)
        hval hbd hinv (.inl ⟨hball', ⟨e, he, hrim, hrim.symm ▸ hno⟩, fun e' he' hno' =>
          (congrArg (ν _) himage).trans_le (not_lt.1 (hmin _ ⟨e', ⟨he', hno'⟩, rfl⟩))⟩) hh₁ hcore hR₁) Φ.symm
  by_contra hbad
  -- a bad stage has a bad stage inside
  have hnext : ∀ s : {k // IsStage univ k ∧ ¬ R k}, ∃ (g : N → Circle)
      (k : {k // IsStage univ k ∧ ¬ R k}), {x | 0 ≤ k.1 x} ⊆ {x | 0 < s.1 x} ∧
      ContinuousOn g {x | 0 ≤ s.1 x} ∧ (∃ θ : N → ℝ,
        ContinuousOn θ {x | 0 ≤ k.1 x} ∧ ∀ x, 0 ≤ k.1 x → Circle.exp (θ x) = g x) ∧
      ¬ ∃ θ : N → ℝ,
        ContinuousOn θ {x | s.1 x = 0} ∧ ∀ x, s.1 x = 0 → Circle.exp (θ x) = g x := by
    rintro ⟨s, hs, hsR⟩
    have hk := hs.isCompactSide
    obtain ⟨g₀, hg₀, hno₀⟩ :=
      hk.exists_circleMap_no_lift_edge oN hs.isConnected hs.nonempty_edge hs.not_sphere
    obtain ⟨g, hg, hno, cs, hM, hval, hbd, hinv, S, D, h', hS, hinj, hconn, hSb, hdisc, hcutS, hmin, hh',
        hb', hsub', ⟨θ, hθ, hθg⟩, hset⟩ :=
      exists_componentCut hk hs.isConnected hs.spheresBoundBalls hg₀ hno₀ (μ s)
    have : CompactSpace {x // 0 ≤ s x} := isCompact_iff_compactSpace.1 hk.isCompact
    have : ConnectedSpace {x // 0 ≤ s x} := isConnected_iff_connectedSpace.1 hs.isConnected
    have hne' : {x | 0 ≤ h' x} ≠ univ := fun hu => by
      obtain ⟨x, hx⟩ := hs.nonempty_edge
      exact (show 0 < s x from hsub' (hu ▸ mem_univ x)).ne' hx
    have hmeet : ∀ x ∈ S, (connectedComponentIn S x ∩
        manifoldBoundary 3 {x // 0 ≤ s x}).Nonempty := fun x hx => by
      rw [hconn.isPreconnected.connectedComponentIn hx]
      exact hSb
    have hretreat : DiscsRetreat univ {x | 0 ≤ h' x} :=
      hs.discsRetreat.trans (discsRetreat_of_isPi1Injective
        (G := {x | 1 / 2 ≤ D.cutFunction x}) hset (isPi1Injective_of_homotopic_refl fun y a γ =>
          D.homotopic_refl_of_component hS hinj (fun x hx => .inl (hmeet x hx)) a γ))
        (hsub'.trans fun x (hx : 0 < s x) => hx.le)
    obtain ⟨k, hkst, hksub, hkR⟩ :
        ∃ k, IsStage univ k ∧ {x | 0 ≤ k x} ⊆ {x | 0 ≤ h' x} ∧ ¬ R k := by
      by_contra! hall
      obtain ⟨Φ, -⟩ := D.exists_homeomorph_core hS.1
      exact hsR (hcut s h' S D hk hs.spheresBoundBalls hS hconn
        (isWitness_of_smooth (hk.isOrientableManifold hor) hS hconn hinj hSb fun _ => hdisc)
        hval hbd hinv (.inr ⟨hs, hcutS, hmin⟩) hh'
        ⟨(Φ.trans (IsEmbedding.subtypeVal.homeomorphImage _)).trans
          (Homeomorph.setCongr hset.symm)⟩ (hside h' hh' hb' hretreat hne' hall))
    exact ⟨g, ⟨k, hkst, hkR⟩, hksub.trans hsub', hg,
      ⟨θ, hθ.mono hksub, fun x hx => hθg x (hksub hx)⟩, hno⟩
  obtain ⟨k₀, hk₀, -, hbad₀⟩ :
      ∃ k, IsStage univ k ∧ {x | 0 ≤ k x} ⊆ {x | 0 ≤ h x} ∧ ¬ R k := by
    by_contra! hall
    exact hbad (hside h hh hb hr hne hall)
  choose G K hK using hnext
  let s : ℕ → {k : N → ℝ // IsStage univ k ∧ ¬ R k} := fun n =>
    Nat.rec ⟨k₀, hk₀, hbad₀⟩ (fun _ a => K a) n
  refine not_forall_isStageChain_univ hN (fun j => (s j).1) (fun j => G (s j)) fun n => ?_
  exact
    { isCompactSide := fun j _ => (s j).2.1.isCompactSide
      isConnected := fun j _ => (s j).2.1.isConnected
      zero_subset := subset_univ _
      nested := fun j _ => (hK (s j)).1
      exists_disc_in_edge := fun j _ f hf hfO hfz =>
        (s j).2.1.discsRetreat.trans (s j).2.1.hasInjectiveEdge.discsRetreat
          (fun x hx => Eq.ge hx) f hf hfO hfz
      not_sphere := fun j _ => (s j).2.1.not_sphere
      continuousOn := fun j _ => (hK (s j)).2.1
      exists_lift_rim := fun j _ f hf hfO hfS =>
        (s j).2.1.discsRetreat.exists_lift_rim (hK (s j)).2.1 hf hfO hfS
      exists_lift_succ := fun j _ => (hK (s j)).2.2.1
      not_exists_lift_edge := fun j _ => (hK (s j)).2.2.2 }

/-- A property of sides that passes along homeomorphisms and from components, holds of balls and
passes back along cuts by connected witnesses holds of every proper side into which discs
retreat. -/
theorem property_of_witness_cuts (oN : ManifoldOrientation (𝓡 3) N)
    (hN : SpheresBoundBalls (univ : Set N)) {R : (N → ℝ) → Prop}
    (hR : ∀ h k : N → ℝ, IsCompactSide h → IsCompactSide k → R k →
      ({x // 0 ≤ h x} ≃ₜ {x // 0 ≤ k x}) → R h)
    (hcomp : ∀ h, IsCompactSide h → (∀ x, 0 ≤ h x → ∃ k, IsCompactSide k ∧
      {y | 0 ≤ k y} = connectedComponentIn {y | 0 ≤ h y} x ∧ R k) → R h)
    (hball : ∀ k, IsCompactSide k →
      Nonempty ({x // 0 ≤ k x} ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) → R k)
    (hcut : ∀ (k k' : N → ℝ) [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ k x}]
      [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ k x}] (S : Set {x // 0 ≤ k x}) (D : CutFrame S),
      IsCompactSide k → SpheresBoundBalls {x | 0 < k x} → IsSmoothTwoSidedSurface S →
      IsConnected S → Manifold3.IsTopologicalHaken.IsWitness S →
      IsCompactSide k' → Nonempty (D.cutCore ≃ₜ {x // 0 ≤ k' x}) → R k' → R k)
    {h : N → ℝ} (hh : IsCompactSide h) (hb : SpheresBoundBalls {x | 0 < h x})
    (hr : DiscsRetreat univ {x | 0 ≤ h x}) (hne : {x | 0 ≤ h x} ≠ univ) : R h :=
  property_of_minimal_witness_cuts (fun _ _ => (0 : ℕ))
    (fun _ _ => 0 : ∀ k : N → ℝ, Set {x // 0 ≤ k x} → ℕ) oN hN hR
    hcomp hball (fun k k' _ _ S D hk hb hS hc hw _ _ _ _ => hcut k k' S D hk hb hS hc hw) hh hb hr hne

end NormalSurfaces.Haken.Hierarchy

end
