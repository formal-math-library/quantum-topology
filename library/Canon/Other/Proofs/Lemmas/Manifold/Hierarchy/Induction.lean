import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.BallPiece
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSideTopology
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CutRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.HandleStep
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideComponent
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageChain

/-!
# The hierarchy

A stage in an open set of a connected 3-manifold is a connected compact side from which discs
retreat into its edge, without sphere components in the edge. If a property of sides holds for
balls, follows from that of the components, and passes back along disc cuts and along a cut of every
stage, and chains of stages are finite, then it holds for every side into which discs retreat from
the open set. This gives that the universal covers of such sides are exhausted by balls.

## Main definitions

* `Canon.Chartwise.HasBallCovers`
* `Canon.Chartwise.IsStage`
* `Canon.Chartwise.HasCut`: a cut of a stage along which a property passes back.

## Main results

* `Canon.Chartwise.exists_next_stage`: from a stage without the property to the next one.
* `Canon.Chartwise.hierarchy_induction`
* `Canon.Chartwise.hasBallCovers_of_cut_of_chains`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

section

variable {X : Type} [TopologicalSpace X]

/-- The universal covers of the components of the side are exhausted by balls. -/
def HasBallCovers (h : X → ℝ) : Prop :=
  ∀ x, 0 ≤ h x → ∀ (V : Type) [TopologicalSpace V]
    (g : V → connectedComponentIn {y | 0 ≤ h y} x),
      IsUniversalCover g → IsBallExhausted 3 (univ : Set V)

/-- A universal cover followed by a homeomorphism is a universal cover. -/
theorem isUniversalCover_homeomorph_comp {V A B : Type} [TopologicalSpace V] [TopologicalSpace A]
    [TopologicalSpace B] {g : V → A} (hg : IsUniversalCover g) (k : A ≃ₜ B) :
    IsUniversalCover (k ∘ g) :=
  ⟨hg.isCoveringMap.homeomorph_comp k, k.surjective.comp hg.surjective, hg.simplyConnectedSpace⟩

/-- Homeomorphic sides have covers exhausted by balls together. -/
theorem HasBallCovers.of_homeomorph {h h' : X → ℝ} (hb : HasBallCovers h')
    [LocallyPathConnectedSpace {y | 0 ≤ h' y}] (Φ : {y | 0 ≤ h y} ≃ₜ {y | 0 ≤ h' y}) :
    HasBallCovers h := fun _ hx =>
  (isBallExhausted_components_of_homeomorph Φ hb hx).2

/-- Sides whose components are components of sides with covers exhausted by balls have such
covers. -/
theorem HasBallCovers.of_components {h : X → ℝ}
    (hc : ∀ x, 0 ≤ h x → ∃ h' : X → ℝ, {y | 0 ≤ h' y} = connectedComponentIn {y | 0 ≤ h y} x ∧
      HasBallCovers h') : HasBallCovers h := by
  intro x hx V _ g hg
  obtain ⟨h', heq, hb⟩ := hc x hx
  have hx' : x ∈ {y | 0 ≤ h' y} := heq ▸ mem_connectedComponentIn (show x ∈ {y | 0 ≤ h y} from hx)
  have hwhole : connectedComponentIn {y | 0 ≤ h' y} x = connectedComponentIn {y | 0 ≤ h y} x := by
    refine (connectedComponentIn_subset _ _).trans heq.le |>.antisymm ?_
    rw [heq]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (show x ∈ {y | 0 ≤ h y} from hx)) subset_rfl
  exact hb x hx' V _ (isUniversalCover_homeomorph_comp hg (Homeomorph.setCongr hwhole.symm))

end

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {O : Set N} {h : N → ℝ}

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- A side that is not the whole connected manifold has an edge, if it is not empty. -/
theorem IsCompactSide.nonempty_edge (hh : IsCompactSide h) (h0 : {x | 0 ≤ h x}.Nonempty)
    (hne : {x | 0 ≤ h x} ≠ univ) : {x | h x = 0}.Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  have heq : {x | 0 ≤ h x} = {x | 0 < h x} := ext fun x => ⟨fun hx => lt_of_le_of_ne hx fun e =>
    hemp.subset (show x ∈ {x | h x = 0} from e.symm), fun hx => le_of_lt (show 0 < h x from hx)⟩
  rcases isClopen_iff.1 (⟨isClosed_le continuous_const hh.contMDiff.continuous,
      heq ▸ hh.isOpen_pos⟩ : IsClopen {x | 0 ≤ h x}) with he | he
  exacts [h0.ne_empty he, hne he]

omit [ConnectedSpace N] in
/-- A connected side with a sphere in its edge has covers exhausted by balls: it is a ball. -/
theorem IsCompactSide.hasBallCovers_of_sphere_mem_edge (hh : IsCompactSide h)
    (hb : SpheresBoundBalls {x | 0 < h x}) (hc : IsConnected {x | 0 ≤ h x}) {x₀ : N}
    (hx₀ : h x₀ = 0)
    (hsph : Nonempty (connectedComponentIn {y | h y = 0} x₀ ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : HasBallCovers h := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  intro y hy V _ g hg
  have hwhole : ∀ {z}, 0 ≤ h z → connectedComponentIn {y | 0 ≤ h y} z = {y | 0 ≤ h y} :=
    fun hz => (connectedComponentIn_subset _ _).antisymm
      (hc.isPreconnected.subset_connectedComponentIn hz subset_rfl)
  exact hh.isBallExhausted_of_sphere_mem_edge hb hx₀ hsph (isUniversalCover_homeomorph_comp hg
    (Homeomorph.setCongr ((hwhole hy).trans (hwhole hx₀.ge).symm)))

/-- A stage of the hierarchy in `O`: a connected compact side in `O` with spheres bounding balls
in it, into which discs retreat from `O` and further into the edge, which is not empty and has no
sphere. -/
structure IsStage (O : Set N) (h : N → ℝ) :
    Prop where
  isCompactSide : IsCompactSide h
  isConnected : IsConnected {x | 0 ≤ h x}
  subset : {x | 0 ≤ h x} ⊆ O
  spheresBoundBalls : SpheresBoundBalls {x | 0 < h x}
  discsRetreat : DiscsRetreat O {x | 0 ≤ h x}
  hasInjectiveEdge : HasInjectiveEdge h
  nonempty_edge : {x | h x = 0}.Nonempty
  not_sphere : ∀ x, h x = 0 →
    IsEmpty (connectedComponentIn {y | h y = 0} x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- A surface cut of a stage along which the property `P` passes back: a map to the circle without
lift on the edge, and a side in the open stage on which it has a lift and into which discs retreat
from the stage, from which `P` passes to the stage. -/
def HasCut (P : (N → ℝ) → Prop) (h : N → ℝ) :
    Prop :=
  ∃ (g : N → Circle) (h' : N → ℝ),
    ContinuousOn g {x | 0 ≤ h x} ∧
    (¬ ∃ θ : N → ℝ,
      ContinuousOn θ {x | h x = 0} ∧ ∀ x, h x = 0 → Circle.exp (θ x) = g x) ∧
    IsCompactSide h' ∧ SpheresBoundBalls {x | 0 < h' x} ∧ {x | 0 ≤ h' x} ⊆ {x | 0 < h x} ∧
    (∃ θ : N → ℝ,
      ContinuousOn θ {x | 0 ≤ h' x} ∧ ∀ x, 0 ≤ h' x → Circle.exp (θ x) = g x) ∧
    DiscsRetreat {x | 0 ≤ h x} {x | 0 ≤ h' x} ∧ (P h' → P h)

/-- A surface cut of a stage along which covers exhausted by balls pass back. -/
def HasSurfaceCut (h : N → ℝ) : Prop :=
  HasCut HasBallCovers h

section Principle

variable {P : (N → ℝ) → Prop}
  (hcomp : ∀ h, IsCompactSide h → (∀ x, 0 ≤ h x → ∃ k, IsCompactSide k ∧
    {y | 0 ≤ k y} = connectedComponentIn {y | 0 ≤ h y} x ∧
    {y | k y = 0} = connectedComponentIn {y | 0 ≤ h y} x ∩ {y | h y = 0} ∧ P k) → P h)
  (hball : ∀ k x₀, IsCompactSide k → SpheresBoundBalls {x | 0 < k x} →
    IsConnected {x | 0 ≤ k x} → k x₀ = 0 →
    Nonempty (connectedComponentIn {y | k y = 0} x₀ ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → P k)
  (hdisc : ∀ (h : N → ℝ) (ε : ℝ)
    (e : OpenPartialHomeomorph (ℂ × ℝ) N) (τ : ℝ)
    (h₁ : N → ℝ),
    IsCompactSide h → SpheresBoundBalls {x | 0 < h x} → 0 < ε → IsShrinkHeight h ε →
    IsCompactSide (fun x => h x - ε) → SpheresBoundBalls {x | 0 < h x - ε} →
    IsMeridianChart (fun x => h x - ε) e → IsHandleCut (fun x => h x - ε) e τ h₁ →
    SpheresBoundBalls {x | 0 < h₁ x} → P h₁ → P h)

include hcomp hball hdisc in
/-- In a side into which discs retreat from `O`, either the property holds or some stage lies in
it where it fails. -/
theorem property_or_exists_stage (hh : IsCompactSide h)
    (hb : SpheresBoundBalls {x | 0 < h x}) (hsub : {x | 0 ≤ h x} ⊆ O)
    (hr : DiscsRetreat O {x | 0 ≤ h x}) (hne : {x | 0 ≤ h x} ≠ univ) :
    P h ∨ ∃ k, IsStage O k ∧ {x | 0 ≤ k x} ⊆ {x | 0 ≤ h x} ∧ ¬ P k := by
  refine IsCompactSide.induction_disc (Q := fun h => {x | 0 ≤ h x} ⊆ O →
      DiscsRetreat O {x | 0 ≤ h x} → {x | 0 ≤ h x} ≠ univ →
      P h ∨ ∃ k, IsStage O k ∧ {x | 0 ≤ k x} ⊆ {x | 0 ≤ h x} ∧ ¬ P k)
    (R := IsShrinkHeight) (fun h hh => hh.exists_shrink) ?_ ?_ hh hb hsub hr hne
  · intro h hh hb hi hsub hr hne
    by_cases hno : ∃ k, IsStage O k ∧ {x | 0 ≤ k x} ⊆ {x | 0 ≤ h x} ∧ ¬ P k
    · exact .inr hno
    refine .inl (hcomp h hh fun x hx => ?_)
    have := hh.locallyPathConnectedSpace
    obtain ⟨k, hk, hk0, hkp, hke⟩ := hh.exists_component hx
    refine ⟨k, hk, hk0, hke, ?_⟩
    have hP : ∃ y, connectedComponentIn {y | 0 ≤ h y} x = connectedComponentIn {y | 0 ≤ h y} y :=
      ⟨x, rfl⟩
    have hkh : {y | 0 ≤ k y} ⊆ {y | 0 ≤ h y} := hk0.le.trans (connectedComponentIn_subset _ _)
    have hkb : SpheresBoundBalls {y | 0 < k y} := hkp ▸ hb.component hP
    have hkc : IsConnected {y | 0 ≤ k y} := hk0 ▸
      (⟨⟨x, mem_connectedComponentIn (show x ∈ {y | 0 ≤ h y} from hx)⟩,
        isPreconnected_connectedComponentIn⟩ : IsConnected _)
    by_cases hsph : ∃ x₀, k x₀ = 0 ∧ Nonempty (connectedComponentIn {y | k y = 0} x₀ ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    · obtain ⟨x₀, hx₀, hs⟩ := hsph
      exact hball k x₀ hk hkb hkc hx₀ hs
    · by_contra hbad
      refine hno ⟨k, ⟨hk, hkc, hkh.trans hsub, hkb, ?_, hi.component hP hk0 hke,
        hk.nonempty_edge hkc.nonempty fun hu => hne (univ_subset_iff.1 (hu ▸ hkh)),
        fun z hz => ⟨fun q => hsph ⟨z, hz, ⟨q⟩⟩⟩⟩, hkh, hbad⟩
      rw [hk0]
      exact hr.component hP
  · intro h ε e τ h₁ hh hb hε hs hhε hbε he _ hc hb₁ ih hsub hr hne
    have hh₁ : IsCompactSide h₁ := hc.isCompactSide he hhε
    obtain ⟨hsub₁, hr₁⟩ := hc.discsRetreat he hh hh₁ hε hs
    have hsub₁' : {x | 0 ≤ h₁ x} ⊆ {x | 0 ≤ h x} := hsub₁.trans fun x (hx : 0 < h x) => hx.le
    exact (ih (hsub₁'.trans hsub) (hr.trans hr₁ hsub₁')
      fun hu => hne (univ_subset_iff.1 (hu ▸ hsub₁'))).imp
      (hdisc h ε e τ h₁ hh hb hε hs hhε hbε he hc hb₁)
      fun ⟨k, hk, hk', hbad⟩ => ⟨k, hk, hk'.trans hsub₁', hbad⟩

include hcomp hball hdisc in
/-- A stage where the property fails has a next one. -/
theorem exists_next_stage (hs : IsStage O h) (hbad : ¬ P h) (hcut : HasCut P h) :
    ∃ (g : N → Circle) (k : N → ℝ),
      IsStage O k ∧ ¬ P k ∧
      {x | 0 ≤ k x} ⊆ {x | 0 < h x} ∧ ContinuousOn g {x | 0 ≤ h x} ∧
      (∃ θ : N → ℝ,
        ContinuousOn θ {x | 0 ≤ k x} ∧ ∀ x, 0 ≤ k x → Circle.exp (θ x) = g x) ∧
      ¬ ∃ θ : N → ℝ,
        ContinuousOn θ {x | h x = 0} ∧ ∀ x, h x = 0 → Circle.exp (θ x) = g x := by
  obtain ⟨g, h', hg, hno, hh', hb', hsub', ⟨θ, hθ, hθg⟩, hr', hback⟩ := hcut
  have hle : {x | 0 ≤ h' x} ⊆ {x | 0 ≤ h x} := hsub'.trans fun x (hx : 0 < h x) => hx.le
  obtain hball' | ⟨k, hk, hk', hkbad⟩ := property_or_exists_stage hcomp hball hdisc hh' hb'
    (hle.trans hs.subset) (hs.discsRetreat.trans hr' hle) fun hu => by
      obtain ⟨x, hx⟩ := hs.nonempty_edge
      exact (show 0 < h x from hsub' (hu ▸ mem_univ x)).ne' hx
  · exact absurd (hback hball') hbad
  · exact ⟨g, k, hk, hkbad, hk'.trans hsub', hg,
      ⟨θ, hθ.mono hk', fun x hx => hθg x (hk' hx)⟩, hno⟩

include hcomp hball hdisc in
/-- A property that holds for balls and passes back from components, along disc cuts and along a
cut of every stage holds, when chains of stages are finite, for every side into which discs retreat
from `O`. -/
theorem hierarchy_induction (hcut : ∀ k, IsStage O k → HasCut P k)
    (hchain : ∀ (s : ℕ → N → ℝ) (g : ℕ → N → Circle),
      ¬ ∀ n, IsStageChain O s g n)
    (hh : IsCompactSide h) (hb : SpheresBoundBalls {x | 0 < h x}) (hsub : {x | 0 ≤ h x} ⊆ O)
    (hr : DiscsRetreat O {x | 0 ≤ h x}) (hne : {x | 0 ≤ h x} ≠ univ) : P h := by
  obtain hP | ⟨k₀, hk₀, -, hbad₀⟩ := property_or_exists_stage hcomp hball hdisc hh hb hsub hr hne
  · exact hP
  choose G K hK using fun s : {k : N → ℝ // IsStage O k ∧ ¬ P k} =>
    exists_next_stage hcomp hball hdisc s.2.1 s.2.2 (hcut s s.2.1)
  let s : ℕ → {k : N → ℝ // IsStage O k ∧ ¬ P k} := fun n =>
    Nat.rec ⟨k₀, hk₀, hbad₀⟩ (fun _ a => ⟨K a, (hK a).1, (hK a).2.1⟩) n
  refine absurd (fun n => ?_) (hchain (fun j => (s j).1) fun j => G (s j))
  exact
    { isCompactSide := fun j _ => (s j).2.1.isCompactSide
      isConnected := fun j _ => (s j).2.1.isConnected
      zero_subset := (s 0).2.1.subset
      nested := fun j _ => (hK (s j)).2.2.1
      exists_disc_in_edge := fun j _ f hf hfO hfz =>
        (s j).2.1.discsRetreat.trans (s j).2.1.hasInjectiveEdge.discsRetreat
          (fun x hx => Eq.ge hx) f hf hfO hfz
      not_sphere := fun j _ => (s j).2.1.not_sphere
      continuousOn := fun j _ => (hK (s j)).2.2.2.1
      exists_lift_rim := fun j _ f hf hfO hfS =>
        (s j).2.1.discsRetreat.exists_lift_rim (hK (s j)).2.2.2.1 hf hfO hfS
      exists_lift_succ := fun j _ => (hK (s j)).2.2.2.2.1
      not_exists_lift_edge := fun j _ => (hK (s j)).2.2.2.2.2 }

end Principle

/-- If every stage has a surface cut and chains of stages are finite, the covers of a side into
which discs retreat from `O` are exhausted by balls. -/
theorem hasBallCovers_of_cut_of_chains (hcut : ∀ k, IsStage O k → HasSurfaceCut k)
    (hchain : ∀ (s : ℕ → N → ℝ) (g : ℕ → N → Circle),
      ¬ ∀ n, IsStageChain O s g n)
    (hh : IsCompactSide h) (hb : SpheresBoundBalls {x | 0 < h x}) (hsub : {x | 0 ≤ h x} ⊆ O)
    (hr : DiscsRetreat O {x | 0 ≤ h x}) (hne : {x | 0 ≤ h x} ≠ univ) : HasBallCovers h := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  refine hierarchy_induction (fun h _ hc => .of_components fun x hx => ?_) ?_ ?_ hcut hchain
    hh hb hsub hr hne
  · obtain ⟨k, -, hk0, -, hk⟩ := hc x hx
    exact ⟨k, hk0, hk⟩
  · exact fun k x₀ hk hkb hkc hx₀ hs => hk.hasBallCovers_of_sphere_mem_edge hkb hkc hx₀ hs
  · intro h ε e τ h₁ hh hb hε hs hhε _ he hc hb₁ hball
    have hh₁ : IsCompactSide h₁ := hc.isCompactSide he hhε
    obtain ⟨Φ⟩ := hs.nonempty_homeomorph
    have := hhε.locallyPathConnectedSpace
    refine HasBallCovers.of_homeomorph (h' := fun x => h x - ε) ?_ Φ.symm
    exact fun x hx V _ g hg => hc.isBallExhausted_universalCover he hhε
      hhε.locallyPathConnectedSpace hh₁.locallyPathConnectedSpace hball hx V g hg

end Canon.Chartwise

end
