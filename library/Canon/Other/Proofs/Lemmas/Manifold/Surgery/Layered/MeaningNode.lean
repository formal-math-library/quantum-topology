import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.DiffeomorphImage
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Assembly
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGenus
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.GluedSides
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.MiddleSide
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SideDiscs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SidesFlow
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SphereSideExtension

/-!
# The manifold of a layered link has a middle surface presented by the word

The manifold presented by the layered link of a word is the sphere cut along the setting and glued
again. The two sides are identified with those of the standard flow of the same genus, so the flow
carries over, and the side of the manifold lies below its middle surface.

## Main results

* `LayeredSetting.exists_splittingNode_isPresentedBy`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

/-- A manifold presented by the layered link of a good word has a middle surface of that genus
presented by the word. -/
theorem LayeredSetting.exists_splittingNode_isPresentedBy
    (g : ℕ) (s : LayeredSetting g) (w : List (SignedBand s.surface.carrier))
    (M : ClosedOrientedManifold 3) (hw : s.IsGoodWord w)
    (hM : (s.collar.layeredLink w).IsSurgeryPresentation M.orientation) :
    ∃ N : SplittingNode M, N.IsPresentedBy s w := by
  have := s.connectedSpace
  obtain ⟨V, hV, N, jA, jB, hlow, hhigh, g', hN, hU⟩ := s.exists_isGlueData_presents w
  set φ := (TwistWord.toDiffeomorph w).symm
  obtain ⟨P₁, P₂, hs₁, hi₁, hs₂, hi₂, hg₁, hg₂⟩ :=
    hV.exists_partialDiffeomorph_of_isGlueData (φ := φ) g'
  obtain ⟨hside, -⟩ := hV.exists_isSideCollar_of_isGlueData (φ := φ) g'
  obtain ⟨T⟩ := exists_standardSetting g
  have := T.middle.connectedSpace
  have : ConnectedSpace T.middle.reverse.surface.carrier := T.middle.reverse.connectedSpace
  obtain ⟨α, hα, hαx⟩ := CutVertex.exists_diffeomorph_image_eq s.low T.lowVertex
  obtain ⟨β, -, hβx⟩ :=
    CutVertex.exists_diffeomorph_image_eq (S' := T.middle.reverse.surface) s.high T.highVertex
  have hd : ∀ {U : Set (EuclideanSpace ℝ (Fin 3))} {S : Set (EuclideanSpace ℝ (Fin 3))}
      {W : Set SphereThree}, BoundsSmoothDiscIn U S → toSphereThree '' U ⊆ W →
      BoundsSmoothDiscIn W (toSphereThree '' S) := fun h hUW =>
    h.image isOpen_univ (subset_univ _)
      (fun q _ => CircleSurgery.isLocalDiffeomorphAt_toSphereThree q)
      toSphereThree_injective.injOn fun q hq => hUW (mem_image_of_mem _ hq)
  have hmap : ∀ {S₁ S₂ : ClosedOrientedManifold 2} {C' : S₂.carrier × ℝ → SphereThree}
      {V' : Set SphereThree} (_ : IsSideCollar C' V') (e : S₁.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S₂.carrier)
      (γ : SimpleClosedCurve (𝓡 2) S₁.carrier) {T' : Set SphereThree}
      (δ : SimpleClosedCurve (𝓡 2) S₂.carrier),
      BoundsSmoothDiscIn T' ((fun p => C' (p, 0)) '' δ.range) → T' ⊆ V' → e '' γ.range = δ.range →
      ∃ D : ℂ → SphereThree, ContinuousOn D (Metric.closedBall 0 1) ∧
        (∀ z ∈ Metric.closedBall 0 1, D z ∈ closure V') ∧
        ∀ t : ℝ, D (Complex.exp (2 * Real.pi * Complex.I * t)) = C' (e (γ t), 0) := by
    intro S₁ S₂ C' V' h' e γ T' δ hd hT he
    obtain ⟨d, hd1, hd2, hd3, hd4, hd5⟩ := hd
    exact h'.exists_coreDisc S₂.orientation (γ.mapDiffeomorph e) ⟨d, hd1, hd2, hd3,
      by rw [hd4, SimpleClosedCurve.range_mapDiffeomorph, he], hd5.trans hT⟩
  obtain ⟨Ψa, δa, hδa, hsa, hia, hga⟩ :=
    hV.exists_extension_sphere (S' := T.middle.surface) T.middle.isSideCollar α s.low
      (fun i => IsSideCollar.exists_coreDisc hV s.surface.orientation _ (by
        have h := hd (s.boundsDiscIn_low i) hlow
        rwa [← image_comp] at h))
      (fun i => hmap T.middle.isSideCollar α _ _
        (T.lowBands.boundsSmoothDiscIn_unstable (T.lowIndex i)) inter_subset_left (hαx i))
  obtain ⟨Ψb, δb, hδb, hsb, hib, hgb⟩ :=
    hV.turn.exists_extension_sphere (S' := T.middle.reverse.surface)
      T.middle.reverse.isSideCollar β s.high
      (fun i => IsSideCollar.exists_coreDisc hV.turn s.surface.orientation _ (by
        have h := hd (s.boundsDiscIn_high i) hhigh
        rw [← image_comp] at h
        refine (congrArg (BoundsSmoothDiscIn _) (image_congr fun p _ => ?_)).mpr h
        simp only [neg_zero]
        rfl))
      (fun i => hmap T.middle.reverse.isSideCollar β _ _
        (T.highBands.boundsSmoothDiscIn_unstable (T.highIndex i)) inter_subset_left (hβx i))
  have hcc : closure (closure V)ᶜ = Vᶜ := hV.closure_compl_closure
  replace hsb := hcc.symm.subset.trans hsb
  replace hib := (congrArg (Ψb '' ·) hcc).symm.trans hib
  have hφ : IsOrientationPreserving s.surface.orientation s.surface.orientation φ :=
    (TwistWord.isOrientationPreserving_toDiffeomorph _ w).symm_diffeomorph
  have himg : ∀ (P : PartialDiffeomorph (𝓡 3) (𝓡 3) N.carrier SphereThree ∞)
      (Ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) SphereThree SphereThree ∞) (K : Set N.carrier)
      (L : Set SphereThree), K ⊆ P.source → P '' K = L → L ⊆ Ψ.source →
      K ⊆ (P.trans Ψ).source ∧ (P.trans Ψ) '' K = Ψ '' L := fun P Ψ K L hK hP hL =>
    ⟨fun x hx => ⟨hK hx, hL (hP ▸ mem_image_of_mem P hx)⟩, by
      rw [← hP, ← image_comp]; rfl⟩
  obtain ⟨hS₁, hI₁⟩ := himg P₁ Ψa _ _ hs₁ hi₁ hsa
  obtain ⟨hS₂, hI₂⟩ := himg P₂ Ψb _ _ hs₂ hi₂ hsb
  obtain ⟨H, m, -, hcard, hmU, -⟩ := hside.exists_middleSurface s.surface.orientation
    (s.isOrientationPreserving_gluedCollar w hV g') T.middle T.middle.reverse (φ.trans α)
    (IsOrientationPreserving.comp (g := ⇑α) (f := ⇑φ) hα hφ (α.mdifferentiable (by simp))
      (φ.mdifferentiable (by simp)))
    β (M₁ := orientedSphereThree) (M₂ := orientedSphereThree.reverse)
    (Ψ₁ := P₁.trans Ψa) (Ψ₂ := P₂.trans Ψb) hS₁ (hI₁.trans hia) hS₂ (hI₂.trans hib)
    (δ := min δa δb) (lt_min hδa hδb)
    (fun p t ht => by
      obtain ⟨h1, h2⟩ := hg₁ p t
      obtain ⟨h3, h4⟩ := hga (φ p) t (ht.trans_le (min_le_left _ _))
      exact ⟨⟨h1, show P₁ (jA (hV.lowEnd (φ p, t))) ∈ Ψa.source from h2.symm ▸ h3⟩,
        (congrArg Ψa h2).trans h4⟩)
    (fun p t ht => by
      obtain ⟨h1, h2⟩ := hg₂ p t
      obtain ⟨h3, h4⟩ := hgb p (-t) (by simpa using ht.trans_le (min_le_right _ _))
      simp only [neg_neg] at h3 h4
      exact ⟨⟨h1, show P₂ (jA (hV.lowEnd (φ p, t))) ∈ Ψb.source from h2.symm ▸ h3⟩,
        (congrArg Ψb h2).trans h4⟩)
  obtain ⟨L', hiso, hL'⟩ := SpatialFramedLink.isSurgeryPresentation_iff_exists_isIsotopic.1 hM
  obtain ⟨f, hf⟩ := SpatialFramedLink.exists_diffeomorph_of_isIntegralSurgery hiso hN hL'
  refine ⟨SplittingNode.map ⟨H, m⟩ f hf, ?_, hw, ?_⟩
  · rw [SplittingNode.genus_map]
    exact hcard.trans ((Fintype.card_coe _).symm.trans
      ((Fintype.card_congr T.lowIndex.symm).trans (Fintype.card_fin g)))
  · rw [SplittingNode.lowSide_map, show (SplittingNode.mk H m).middle.lowSide = _ from hmU]
    exact LayeredSetting.Presents.map_diffeomorph hU f hf

end Canon
