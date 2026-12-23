import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.TetrahedronDisc
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.DoubleSwap
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.MiddleSurface
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Isotopy
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.DiffeomorphImage
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.RelativeDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Reglue.Node

/-!
# A topological Heegaard splitting is the splitting of a node

Both handlebodies are homeomorphic to the lower side of one middle surface on the three-sphere.
The homeomorphism between the two copies of that surface is isotopic to a diffeomorphism, and an
isotopy of the boundary extends over a handlebody, so both sides are cut into balls along smooth
cut systems of one smooth surface. The node of the two systems is carried to the manifold by a
diffeomorphism, the surface reversed where the homeomorphism reverses orientation.

## Main results

* `isTopologicallyOrientationPreserving_or_neg_of_homeomorph`: a homeomorphism of connected
  three-manifolds preserves or reverses orientation;
* `IsHeegaardSplitting.exists_node`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- A homeomorphism of connected oriented three-manifolds preserves or reverses orientation. -/
theorem isTopologicallyOrientationPreserving_or_neg_of_homeomorph {M N : ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] [ConnectedSpace N.carrier] (Ψ : M.carrier ≃ₜ N.carrier) :
    IsTopologicallyOrientationPreserving M.orientation N.orientation Ψ ∨
      IsTopologicallyOrientationPreserving M.orientation (-N.orientation) Ψ := by
  obtain ⟨p, hp, -, -⟩ :=
    Smoothing.exists_isOpenEmbedding_apply_zero (Classical.arbitrary M.carrier)
  have hq : IsOpenEmbedding (Ψ ∘ p) := Ψ.isOpenEmbedding.comp hp
  have key : ∀ {s : ManifoldOrientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
      {oM : ManifoldOrientation (𝓡 3) M.carrier} {oN : ManifoldOrientation (𝓡 3) N.carrier},
      IsTopologicallyOrientationPreserving s oM p →
      IsTopologicallyOrientationPreserving s oN (Ψ ∘ p) →
      IsTopologicallyOrientationPreserving oM oN Ψ := fun h h' =>
    isTopologicallyOrientationPreserving_of_at Ψ.continuous Ψ.injective
      (h.at_of_comp hp h' hq.injective (fun _ => rfl) (x := 0)
        BoundarylessManifold.isInteriorPoint)
  rcases isTopologicallyOrientationPreserving_or_neg M.orientation hp with h | h <;>
    rcases isTopologicallyOrientationPreserving_or_neg N.orientation hq with h' | h'
  · exact .inl (key h h')
  · refine .inr (key h ?_)
    simpa using h'.neg_neg_orientations
  · refine .inr (key h ?_)
    simpa using h'.neg_neg_orientations
  · exact .inl (key h h')

/-- The image of a middle surface under an orientation-reversing diffeomorphism, the surface
reversed. -/
def HeegaardFlow.MiddleSurface.mapReversing {M M' : ClosedOrientedManifold 3} {H : HeegaardFlow M}
    (m : H.MiddleSurface) (φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M'.carrier)
    (hφ : IsOrientationPreserving M.orientation (-M'.orientation) φ) :
    (H.map φ).MiddleSurface where
  surface := m.surface.reverse
  collar := φ ∘ m.collar
  connectedSpace := m.connectedSpace
  isLocalDiffeomorph z := (m.isLocalDiffeomorph z).comp _ _ (φ.isLocalDiffeomorph _)
  injective := φ.injective.comp m.injective
  range_eq := by
    change range (φ ∘ m.collar) =
      ((H.toLinearZeroFlow.map φ).lowGraph ∪ (H.toLinearZeroFlow.map φ).highGraph)ᶜ
    rw [LinearZeroFlow.lowGraph_map, LinearZeroFlow.highGraph_map, ← image_union,
      ← image_compl_eq (f := ⇑φ) φ.bijective, range_comp, m.range_eq]
  flow_collar p s t := by
    change φ (H.flow t (φ.symm (φ (m.collar (p, s))))) = _
    rw [φ.symm_apply_apply, m.flow_collar]
    rfl
  preservesOrientation z := by
    rw [show differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (φ ∘ m.collar) z =
      (differential (𝓡 3) (𝓡 3) φ (m.collar z)).comp
        (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) m.collar z) from
      mfderiv_comp z (φ.mdifferentiable (by simp) _)
        ((m.isLocalDiffeomorph z).mdifferentiableAt (by simp))]
    have h := preservesOrientation_neg_iff.2 ((m.preservesOrientation z).comp (hφ _))
    change PreservesOrientation _ (prodOrientation (-(m.surface.orientation.orient z.1))
      (ManifoldOrientation.real.orient z.2)) _
    rw [prodOrientation_neg_left]
    rw [show -(-M'.orientation).orient (φ (m.collar z)) = M'.orientation.orient (φ (m.collar z))
      from neg_neg (M'.orientation.orient (φ (m.collar z)))] at h
    exact h

/-- A node is carried by a diffeomorphism to a node of the same genus. -/
theorem SplittingNode.exists_image {M M' : ClosedOrientedManifold 3} (N : SplittingNode M)
    (D : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M'.carrier)
    (hD : IsOrientationPreserving M.orientation M'.orientation D ∨
      IsOrientationPreserving M.orientation (-M'.orientation) D) :
    ∃ N' : SplittingNode M', N'.genus = N.genus ∧
      N'.middle.lowSide = D '' N.middle.lowSide := by
  rcases hD with hD | hD
  · exact ⟨N.map D hD, N.genus_map hD, N.lowSide_map hD⟩
  refine ⟨⟨N.flow.map D, N.middle.mapReversing D hD⟩, Finset.card_map _, ?_⟩
  change (N.flow.toLinearZeroFlow.map D).lowGraph ∪ (D ∘ N.middle.collar) '' _ = _
  rw [LinearZeroFlow.lowGraph_map, HeegaardFlow.MiddleSurface.lowSide, image_union]
  exact congrArg (D '' _ ∪ ·) (image_comp D N.middle.collar _)

/-- A homeomorphism of sides as a map of the whole space. -/
private theorem exists_sideMap {g : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty Y] {L H : Set X} (hs : IsHeegaardSplitting g L H) {U F : Set Y}
    (hF : Subtype.val '' manifoldBoundary 3 U = F) (χ : L ≃ₜ U) :
    ∃ f : X → Y, ContinuousOn f L ∧ InjOn f L ∧ f '' L = U ∧ f '' (L ∩ H) = F ∧
      ∀ x : L, f x = χ x := by
  classical
  refine ⟨extend Subtype.val (fun x : L => (χ x : Y)) fun _ => Classical.arbitrary Y, ?_⟩
  set f := extend Subtype.val (fun x : L => (χ x : Y)) fun _ => Classical.arbitrary Y
  have hf : ∀ x : L, f x = χ x := fun x => Subtype.val_injective.extend_apply _ _ x
  refine ⟨?_, fun x hx y hy e => ?_, ?_, ?_, hf⟩
  · rw [continuousOn_iff_continuous_domRestrict,
      show L.domRestrict f = fun x => (χ x : Y) from funext hf]
    exact continuous_subtype_val.comp χ.continuous
  · rw [hf ⟨x, hx⟩, hf ⟨y, hy⟩] at e
    exact congrArg Subtype.val (χ.injective (Subtype.ext e))
  · refine subset_antisymm ?_ fun y hy => ⟨χ.symm ⟨y, hy⟩, (χ.symm _).2, by simp [hf]⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hf ⟨x, hx⟩ ▸ (χ ⟨x, hx⟩).2
  · rw [← hs.inter_eq_boundary_left, ← hF, ← image_manifoldBoundary χ, image_image, image_image]
    exact image_congr fun x _ => hf x

/-- A topological Heegaard splitting of a closed oriented three-manifold is carried to the sides
of a node of its genus by a positive homeomorphism. -/
theorem IsHeegaardSplitting.exists_node {M : ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    {g : ℕ} {U V : Set M.carrier} (h : IsHeegaardSplitting g U V) :
    ∃ (N : SplittingNode M) (φ : M.carrier ≃ₜ M.carrier),
      IsTopologicallyOrientationPreserving M.orientation M.orientation φ ∧ N.genus = g ∧
        φ '' closure N.middle.lowSide = U ∧ φ '' N.middle.lowSideᶜ = V := by
  classical
  have : ConnectedSpace orientedSphereThree.carrier :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
  obtain ⟨H₀, hH₀⟩ := exists_heegaardFlow_sphere g
  obtain ⟨m⟩ := H₀.nonempty_middleSurface
  have hg : (H₀.zeros 1).card = g := by
    have := H₀.card_zeros_zero
    simp only [LinearZeroFlow.genus] at hH₀
    omega
  let e : Fin g ≃ H₀.zeros 1 :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hg)).symm
  obtain ⟨B⟩ := m.nonempty_saddleBands
  obtain ⟨P⟩ := B.nonempty_cuttingMap e
  have := m.connectedSpace
  have hs₀ : IsHeegaardSplitting g (closure m.lowSide) m.lowSideᶜ := by
    have := SplittingNode.isHeegaardSplitting_lowSide ⟨H₀, m⟩
    rwa [show (⟨H₀, m⟩ : SplittingNode orientedSphereThree).genus = g from hg] at this
  have hlevel : closure m.lowSide ∩ m.lowSideᶜ = m.collar '' (univ ×ˢ {0}) := by
    rw [← m.closure_lowSide.1, m.isOpen_lowSide.frontier_eq, sdiff_eq]
  -- the side below onto both handlebodies
  obtain ⟨χ⟩ := h.isHandlebody_left.map fun r => hs₀.isHandlebody_left.some.trans r.symm
  obtain ⟨f, hf, hfi, hfU, hfF, -⟩ := exists_sideMap hs₀ h.inter_eq_boundary_left χ
  obtain ⟨χ'⟩ := h.isHandlebody_right.map fun r => hs₀.isHandlebody_left.some.trans r.symm
  obtain ⟨f', hf', hfi', -, hfF', hfχ'⟩ := exists_sideMap hs₀ h.inter_eq_boundary_right χ'
  have hmem : ∀ p, m.collar (p, 0) ∈ closure m.lowSide ∩ m.lowSideᶜ := fun p =>
    hlevel ▸ ⟨(p, 0), ⟨mem_univ p, rfl⟩, rfl⟩
  have hc : Continuous fun p => m.collar (p, 0) :=
    m.isLocalDiffeomorph.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  have hσ : ∀ f : orientedSphereThree.carrier → M.carrier,
      ContinuousOn f (closure m.lowSide) → InjOn f (closure m.lowSide) →
      f '' (closure m.lowSide ∩ m.lowSideᶜ) = U ∩ V →
      ∃ σ : m.surface.carrier ≃ₜ ↥(U ∩ V), ∀ p, (σ p : M.carrier) = f (m.collar (p, 0)) := by
    intro f hf hfi hfF
    let τ : m.surface.carrier → ↥(U ∩ V) := fun p =>
      ⟨f (m.collar (p, 0)), hfF ▸ mem_image_of_mem f (hmem p)⟩
    have hτ : Bijective τ := by
      refine ⟨fun p q e' => congrArg Prod.fst (m.injective
        (hfi (hmem p).1 (hmem q).1 (congrArg Subtype.val e'))), fun x => ?_⟩
      obtain ⟨y, hy, hyx⟩ := hfF.ge x.2
      obtain ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩ := hlevel ▸ hy
      obtain rfl : t = 0 := ht
      exact ⟨p, Subtype.ext hyx⟩
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective τ hτ)
      ((hf.comp_continuous hc fun p => (hmem p).1).subtype_mk _), fun p => rfl⟩
  obtain ⟨σ, hσf⟩ := hσ f hf hfi hfF
  obtain ⟨σ', hσf'⟩ := hσ f' hf' hfi' hfF'
  -- the change between the two copies of the surface, made smooth
  obtain ⟨Φ, G, hG, hG0, hG1⟩ := exists_diffeomorph_areIsotopic (σ'.trans σ.symm)
  let θ : ℝ → ↥(U ∩ V) → ↥(U ∩ V) := fun t x =>
    σ (G (projIcc 0 1 zero_le_one t, σ'.symm x)).2
  have hθ : Continuous fun q : ℝ × ↥(U ∩ V) => θ q.1 q.2 :=
    σ.continuous.comp (continuous_snd.comp (G.continuous.comp
      ((continuous_projIcc.comp continuous_fst).prodMk (σ'.symm.continuous.comp continuous_snd))))
  have hθb : ∀ t, Bijective (θ t) := by
    intro t
    refine σ.bijective.comp (Bijective.comp (g := fun y => (G (projIcc 0 1 zero_le_one t, y)).2)
      ⟨fun y z e' => ?_, fun y => ?_⟩ σ'.symm.bijective)
    · exact congrArg Prod.snd (G.injective (a₁ := (projIcc 0 1 zero_le_one t, y))
        (a₂ := (projIcc 0 1 zero_le_one t, z)) (Prod.ext (by rw [hG, hG]) e'))
    · obtain ⟨⟨s, z⟩, hz⟩ := G.surjective (projIcc 0 1 zero_le_one t, y)
      obtain rfl : s = projIcc 0 1 zero_le_one t := ((hG _).symm.trans (congrArg Prod.fst hz))
      exact ⟨z, congrArg Prod.snd hz⟩
  have hθ0 : θ 0 = id := funext fun x => by simp [θ, hG0]
  obtain ⟨r, -, hr⟩ :=
    h.isHandlebody_right.exists_homeomorph_eq_of_isotopy h.inter_eq_boundary_right hθ hθb hθ0
  obtain ⟨f₂, hf₂, hfi₂, hf₂V, hf₂F, hf₂χ⟩ :=
    exists_sideMap hs₀ h.inter_eq_boundary_right (χ'.trans r)
  have hbd : ∀ p, f₂ (m.collar (p, 0)) = σ (Φ p) := fun p => by
    have hv : (χ' ⟨m.collar (p, 0), (hmem p).1⟩ : M.carrier) = σ' p :=
      ((hfχ' _).symm.trans (hσf' p).symm)
    have hx : (χ' ⟨m.collar (p, 0), (hmem p).1⟩ : M.carrier) ∈ U ∩ V := by
      rw [hv]; exact (σ' p).2
    rw [hf₂χ ⟨m.collar (p, 0), (hmem p).1⟩, Homeomorph.trans_apply, hr _ hx,
      show (⟨_, hx⟩ : ↥(U ∩ V)) = σ' p from Subtype.ext hv]
    simp [θ, hG1]
  set a := B.cutVertex e
  set b := a.map Φ
  let ι : m.surface.carrier → M.carrier := fun p => σ p
  have hι : IsEmbedding ι := IsEmbedding.subtypeVal.comp σ.isEmbedding
  have hrange : range ι = U ∩ V := by
    rw [show ι = Subtype.val ∘ σ from rfl, range_comp, σ.surjective.range_eq, image_univ,
      Subtype.range_coe]
  have PU : CuttingMap U (U ∩ V) fun i => ι '' (a.curve i).range := by
    have P' := P.transport hf hfi
    rw [hfU, ← hlevel, hfF] at P'
    convert P' using 1
    funext i
    rw [image_image]
    exact image_congr fun p _ => hσf p
  have PV : CuttingMap V (U ∩ V) fun i => ι '' (b.curve i).range := by
    have P' := P.transport hf₂ hfi₂
    rw [hf₂V, ← hlevel, hf₂F] at P'
    convert P' using 1
    funext i
    rw [CutVertex.range_map_curve, image_image, image_image]
    exact image_congr fun p _ => (hbd p).symm
  obtain ⟨M', N, _, Ψ, -, hgN, -, -, -, hlow, hhigh⟩ := a.exists_node_homeomorph b hι
    h.isClosed_left h.isClosed_right h.union_eq_univ hrange PU PV
  have : ConnectedSpace M'.carrier := Ψ.symm.surjective.connectedSpace Ψ.symm.continuous
  -- the node moved to the manifold
  obtain ⟨D, hD, hpos⟩ : ∃ D : M'.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier,
      (IsOrientationPreserving M'.orientation M.orientation D ∨
        IsOrientationPreserving M'.orientation (-M.orientation) D) ∧
      IsTopologicallyOrientationPreserving M.orientation M.orientation
        (D.toHomeomorph.symm.trans Ψ) := by
    rcases isTopologicallyOrientationPreserving_or_neg_of_homeomorph Ψ with hΨ | hΨ <;>
      obtain ⟨D, hD⟩ := exists_diffeomorph_of_homeomorph _ _ Ψ hΨ
    · exact ⟨D, .inl hD, hΨ.homeomorph_trans (isTopologicallyOrientationPreserving_of_mdifferentiable
        (f := D.toHomeomorph) (D.mdifferentiable (by simp)) hD).homeomorph_symm⟩
    · refine ⟨D, .inr hD, ?_⟩
      simpa using (hΨ.homeomorph_trans (isTopologicallyOrientationPreserving_of_mdifferentiable
        (f := D.toHomeomorph) (D.mdifferentiable (by simp)) hD).homeomorph_symm).neg_neg_orientations
  obtain ⟨N', hg', hside⟩ := N.exists_image D hD
  have himg : ∀ s : Set M'.carrier, D.toHomeomorph.symm.trans Ψ '' (D '' s) = Ψ '' s := fun s => by
    rw [image_image]
    exact image_congr fun x _ => congrArg Ψ (D.toHomeomorph.symm_apply_apply x)
  refine ⟨N', _, hpos, hg'.trans hgN, ?_, ?_⟩
  · rw [hside, show ⇑D = ⇑D.toHomeomorph from rfl, ← D.toHomeomorph.image_closure]
    exact (himg _).trans hlow
  · rw [hside, show ⇑D = ⇑D.toHomeomorph from rfl,
      ← image_compl_eq D.toHomeomorph.bijective]
    exact (himg _).trans hhigh

end Canon

end
