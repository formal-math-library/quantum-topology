import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.OfSlabs
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.SlabTransport
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.HeightMap
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Unique
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.SurgeredSide
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Computes
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Reglue.Orientation

/-!
# The diagram of a surgered manifold

A surface cuts the sphere into two sides, each cut into a ball by slabs, and the cores of bands of
the surface each cross the rim of one slab of the second side once. Surgery along the cores pushed
into that side leaves the first side as it is and cuts the second into a ball by slabs over the
cores and the rims not crossed. So two families of circles of the surface which contain these two
systems and read a code give a diagram of the surgered manifold with that code.

## Main results

* `Canon.SurgeryDiagram.exists_codeDiagram_of_surgeredSide`.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Canon.SurgeryDiagram

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev Slab : Type := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

/-- Slabs in a body that cut it into balls give a cutting map and a disc system over their middle
rims, if the surface is connected off these rims. -/
theorem nonempty_cuttingMap_and_boundsDiscSystem {M : Type*} [TopologicalSpace M] [T2Space M]
    {g : ℕ} {e : Fin g → Slab → M} {U F : Set M} {r : Fin g → Set M} (he : SlabsInBody e U F)
    (hne : U.Nonempty)
    (hball : ∀ z ∈ slabComplement e U,
      Nonempty (connectedComponentIn (slabComplement e U) z ≃ₜ closedBall (0 : E3) 1))
    (hconn : IsPreconnected (F \ ⋃ i, r i))
    (hr : ∀ i, e i '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} = r i) :
    Nonempty (CuttingMap U F r) ∧ Floer.Heegaard.BoundsDiscSystem U F r :=
  ⟨he.nonempty_cuttingMap hne hball hconn hr,
    e, fun i => ⟨he.isEmbedding i, he.range_subset i, he.mem_iff i, hr i⟩, he.disjoint, hball⟩

variable {F : ClosedOrientedManifold 2} {N : ClosedOrientedManifold 3} {c : LayerCollar F.carrier}
  {m : ℕ} {b : Fin m → SignedBand F.carrier}
  {hb : Pairwise (Disjoint on fun i => range (b i).band)} {ψ : SphereThree → N.carrier}
  {τ : Fin m → ℝ × ℂ → N.carrier}

/-- The squeezed collar is positive at the surface. -/
theorem preservesOrientationAt_surgeredCollar
    (hc : IsOrientationPreserving (F.orientation.prod ManifoldOrientation.real)
      (standardOrientation 3) c.toFun)
    (G : (surfaceLink c b hb).toLink.IsSurgeryGluing N.orientation (surfaceTube c b) ψ τ)
    (a : F.carrier × ℝ) :
    MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (surgeredCollar ψ c) a ∧
      PreservesOrientationAt (F.orientation.prod ManifoldOrientation.real) N.orientation
        (surgeredCollar ψ c) a := by
  set S : F.carrier × ℝ → F.carrier × ℝ := Prod.map id fun t => Real.arctan t / Real.pi
  have hσ : ContDiff ℝ ∞ fun t : ℝ => Real.arctan t / Real.pi :=
    Real.contDiff_arctan.div_const _
  have hσ' : ∀ t, 0 < deriv (fun t : ℝ => Real.arctan t / Real.pi) t := fun t => by
    rw [deriv_div_const, Real.deriv_arctan]
    positivity
  have hσd : MDifferentiable 𝓘(ℝ) 𝓘(ℝ) fun t : ℝ => Real.arctan t / Real.pi :=
    hσ.contMDiff.mdifferentiable (by simp)
  have hSo : IsOrientationPreserving (F.orientation.prod ManifoldOrientation.real)
      (F.orientation.prod ManifoldOrientation.real) S :=
    (isOrientationPreserving_id F.orientation).prodMap
      (isOrientationPreserving_real_of_deriv_pos hσ') mdifferentiable_id hσd
  have hSd : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) S a :=
    mdifferentiableAt_id.prodMap (hσd a.2)
  have hcd : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c.toFun (S a) :=
    c.isLocalDiffeomorph.mdifferentiable (by simp) _
  have hq : toSphereThree (c.toFun (S a)) ∉ (surfaceLink c b hb).toLink.sphereImage :=
    sphereCollar_arctan_notMem (hb := hb) a
  have hψd : MDifferentiableAt (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (c.toFun (S a)) :=
    ((G.exterior_localDiffeomorph _ hq).mdifferentiableAt (by simp)).comp _
      ((contMDiff_toSphereThree _).mdifferentiableAt (by simp))
  refine ⟨MDifferentiableAt.comp (g := ψ ∘ toSphereThree) (f := c.toFun ∘ S) a hψd
    (hcd.comp a hSd), ?_⟩
  exact PreservesOrientationAt.comp (g := ψ ∘ toSphereThree) (f := c.toFun ∘ S)
    (G.preservesOrientationAt fun h => hq (mem_image_of_mem toSphereThree h))
    (PreservesOrientationAt.comp (g := c.toFun) (f := S) (hc (S a)) (hSo a) hcd hSd) hψd
    (hcd.comp a hSd)

/-- A homeomorphism from the manifold of a node which carries its middle surface to the surgered
surface and its sides to the surgered sides preserves orientation. -/
theorem areOrientedHomeomorphic_of_surgeredCollar [ConnectedSpace F.carrier]
    [ConnectedSpace N.carrier]
    (hc : IsOrientationPreserving (F.orientation.prod ManifoldOrientation.real)
      (standardOrientation 3) c.toFun)
    (G : (surfaceLink c b hb).toLink.IsSurgeryGluing N.orientation (surfaceTube c b) ψ τ)
    {W : Set SphereThree} (hside : ∀ p t, toSphereThree (c.toFun (p, t)) ∈ W ↔ 0 ≤ t)
    {M' : ClosedOrientedManifold 3} {K : SplittingNode M'}
    {φ : F.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ K.middle.surface.carrier} {Ψ : M'.carrier ≃ₜ N.carrier}
    (hφ : IsOrientationPreserving F.orientation K.middle.surface.orientation φ)
    (hι : ∀ p, Ψ (K.middle.collar (φ p, 0)) = ψ (toSphereThree (c.toFun (p, 0))))
    (hU : Ψ '' closure K.middle.lowSide = ψ '' (Wᶜ ∪ middle c))
    (hV : Ψ '' K.middle.lowSideᶜ = (ψ '' Wᶜ)ᶜ) :
    AreOrientedHomeomorphic M'.orientation N.orientation := by
  obtain ⟨p⟩ : Nonempty F.carrier := inferInstance
  obtain ⟨h, hp, hhp, hd, hd', ho⟩ := exists_positiveChartAt F.orientation p
  have hds := hd'.mdifferentiableAt (by simp)
  have hC := isOpenEmbedding_surgeredCollar G
  refine SplittingNode.areOrientedHomeomorphic_of_collar hφ hι hU hV hp hhp hd hds ho hC
    (surgeredCollar_zero (ψ := ψ) (c := c))
    (fun q t hm => (surgeredCollar_mem_image_iff G hside (q, t)).1 hm)
    (fun q t hm => (surgeredCollar_mem_iff G hside (q, t)).1 hm) ?_
  exact isTopologicallyOrientationPreservingAt_collarRead (X := N) (g := h.symm)
    (fun a => (preservesOrientationAt_surgeredCollar hc G a).1) hC.injective h.open_target
    (hhp ▸ h.map_source hp) h.continuousOn_symm h.symm.injOn hds
    (show PreservesOrientation _ _ (F.orientation.orient (h.symm 0)) by
      rw [show h.symm 0 = p by rw [← hhp, h.left_inv hp]]
      exact preservesOrientation_differential_symm hp hhp hd hds ho)
    (preservesOrientationAt_surgeredCollar hc G (h.symm 0, 0)).2

/-- Two sides of a surface in the sphere cut into balls by slabs, bands crossing rims of the
second side once, and two families of circles reading a code and containing the systems give a
diagram of the manifold presented by the cores pushed into the second side. -/
theorem exists_codeDiagram_of_surgeredSide [ConnectedSpace F.carrier] [ConnectedSpace N.carrier]
    (hc : IsOrientationPreserving (F.orientation.prod ManifoldOrientation.real)
      (standardOrientation 3) c.toFun)
    (hN : (surfaceLink c b hb).IsSurgeryPresentation N.orientation)
    {W : Set SphereThree} (hside : ∀ p t, toSphereThree (c.toFun (p, t)) ∈ W ↔ 0 ≤ t)
    (hopen : IsOpen (W \ middle c)) {g : ℕ} (x : CutVertex g F.carrier)
    {e₀ : Fin g → Slab → SphereThree} (he₀ : SlabsInBody e₀ (Wᶜ ∪ middle c) (middle c))
    (hball₀ : ∀ z ∈ slabComplement e₀ (Wᶜ ∪ middle c),
      Nonempty (connectedComponentIn (slabComplement e₀ (Wᶜ ∪ middle c)) z ≃ₜ
        closedBall (0 : E3) 1))
    (hrim₀ : ∀ i, e₀ i '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} =
      (fun p => sphereCollar c (p, 0)) '' (x.curve i).range)
    {e : Fin g → Slab → SphereThree} (he : SlabsInBody e W (middle c))
    (hball : Nonempty (slabComplement e W ≃ₜ closedBall (0 : E3) 1))
    {σ : Fin m → Fin g} (hσ : Injective σ) (hr : CrossesRims c b e σ) (y : CutVertex g F.carrier)
    (hyσ : ∀ i, (y.curve (σ i)).range = (b i).core.range)
    (hyo : ∀ j ∉ range σ, e j '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} =
      (fun p => sphereCollar c (p, 0)) '' (y.curve j).range)
    {g₁ g' n : ℕ} {code : CrossingCode g₁ g' n}
    {A : Fin g' → SimpleClosedCurve (𝓡 2) F.carrier}
    {B : Fin g₁ → SimpleClosedCurve (𝓡 2) F.carrier}
    (hA : Pairwise fun i j => Disjoint (A i).range (A j).range)
    (hB : Pairwise fun i j => Disjoint (B i).range (B j).range)
    (hAB : ∀ i j, (A j).IsTransverse (B i)) {tA tB : Fin n → ℝ}
    (hcode : Kuperberg.IsCrossingCode F.orientation A B code.upper code.lower code.isPositive
      tA tB)
    {lowerIndex : Fin g → Fin g'} (hlower : ∀ i, A (lowerIndex i) = x.curve i)
    {upperIndex : Fin g → Fin g₁} (hupper : ∀ i, B (upperIndex i) = y.curve i) :
    Nonempty (CodeDiagram N code g) := by
  obtain ⟨ψ, τ, e', G, he', hball', hrimσ, hrimo⟩ :=
    exists_surgeredSide hb hN hside hopen he hball hσ hr
  obtain ⟨p₀⟩ : Nonempty F.carrier := inferInstance
  set ι : F.carrier → N.carrier := fun p => ψ (toSphereThree (c.toFun (p, 0)))
  set low := ψ '' (Wᶜ ∪ middle c)
  set high := (ψ '' Wᶜ)ᶜ
  have hιe : IsEmbedding ι := by
    rw [show ι = surgeredCollar ψ c ∘ fun p => (p, 0) from
      funext fun p => (surgeredCollar_zero p).symm]
    exact (isOpenEmbedding_surgeredCollar G).isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hmid : ψ '' middle c = range ι := (range_comp ψ _).symm
  have himage : ∀ S : Set F.carrier, ψ '' ((fun p => sphereCollar c (p, 0)) '' S) = ι '' S :=
    fun S => image_image _ _ _
  have hmem : ∀ p, ι p ∈ high := fun p => by
    rw [show ι p = surgeredCollar ψ c (p, 0) from (surgeredCollar_zero p).symm]
    exact (surgeredCollar_mem_iff G hside _).2 le_rfl
  have hinter : low ∩ high = ψ '' middle c := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨q, hq | hq, rfl⟩, hn⟩
      exacts [(hn (mem_image_of_mem ψ hq)).elim, mem_image_of_mem ψ hq]
    · rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨mem_image_of_mem ψ (.inr ⟨p, rfl⟩), hmem p⟩
  have hoff : Wᶜ ∪ middle c ⊆ (surfaceLink c b hb).toLink.sphereImageᶜ := fun q hq =>
    disjoint_left.1 (disjoint_sphereImage_surfaceLink c b hb hside) hq
  have hψc : ContinuousOn ψ (Wᶜ ∪ middle c) := fun q hq =>
    (G.exterior_localDiffeomorph q (hoff hq)).contMDiffAt.continuousAt.continuousWithinAt
  have hψi : InjOn ψ (Wᶜ ∪ middle c) := G.exterior_injective.mono hoff
  have hconn : ∀ z : CutVertex g F.carrier,
      IsPreconnected (ψ '' middle c \ ⋃ i, ι '' (z.curve i).range) := fun z => by
    rw [hmid, ← image_univ, ← image_iUnion, ← image_sdiff hιe.injective, ← compl_eq_univ_sdiff]
    exact z.isCutSystem.2.isPreconnected.image _ hιe.continuous.continuousOn
  have hs₀ := he₀.transport hψc hψi
  obtain ⟨hcutL, hdiscL⟩ := nonempty_cuttingMap_and_boundsDiscSystem
    (r := fun i => ι '' (x.curve i).range) hs₀
    ⟨_, mem_image_of_mem ψ (.inr ⟨p₀, rfl⟩)⟩
    (fun _ hz => he₀.nonempty_homeomorph_component_transport hψc hψi hball₀ hz) (hconn x)
    fun i => by rw [image_comp, hrim₀, himage]
  obtain ⟨hcutH, hdiscH⟩ := nonempty_cuttingMap_and_boundsDiscSystem
    (r := fun i => ι '' (y.curve i).range) he' ⟨_, hmem p₀⟩
    (fun z hz => by
      obtain ⟨h⟩ := hball'
      have : PreconnectedSpace (closedBall (0 : E3) 1) :=
        Subtype.preconnectedSpace (convex_closedBall (0 : E3) 1).isPreconnected
      have hpre : IsPreconnected (slabComplement e' high) := by
        simpa [h.symm.surjective.range_comp] using
          isPreconnected_range (continuous_subtype_val.comp h.symm.continuous)
      exact ⟨(Homeomorph.setCongr (hpre.connectedComponentIn hz)).trans h⟩)
    (hconn y) fun j => by
      by_cases hj : j ∈ range σ
      · obtain ⟨i, rfl⟩ := hj
        rw [hrimσ, hyσ]
        exact himage _
      · rw [hrimo j hj, hyo j hj, himage]
  exact ⟨{
    surface := F
    connectedSpace := inferInstance
    lowerCurve := A
    upperCurve := B
    pairwise_disjoint_lower := hA
    pairwise_disjoint_upper := hB
    isTransverse := hAB
    lowerTime := tA
    upperTime := tB
    isCrossingCode := hcode
    lowerSystem := x
    upperSystem := y
    lowerIndex := lowerIndex
    upperIndex := upperIndex
    lowerCurve_lowerIndex := hlower
    upperCurve_upperIndex := hupper
    incl := ι
    low := low
    high := high
    isEmbedding_incl := hιe
    isClosed_low := (he₀.isCompact.image_of_continuousOn hψc).isClosed
    isClosed_high := he'.isCompact.isClosed
    union_eq_univ := eq_univ_of_forall fun z => (em (z ∈ ψ '' Wᶜ)).imp
      (fun h => image_mono subset_union_left h) id
    range_incl := hmid.symm.trans hinter.symm
    cuttingMap_low := hinter.symm ▸ hcutL
    cuttingMap_high := hinter.symm ▸ hcutH
    boundsDiscSystem_low := hinter.symm ▸ hdiscL
    boundsDiscSystem_high := hinter.symm ▸ hdiscH
    areOrientedHomeomorphic := fun _ _ _ _ hφ hι' hU hV =>
      areOrientedHomeomorphic_of_surgeredCollar hc G hside hφ hι' hU hV }⟩

end Canon.SurgeryDiagram

end
