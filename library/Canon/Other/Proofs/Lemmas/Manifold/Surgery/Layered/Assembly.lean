import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.SplittingNode
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.LayeredSetting
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Meaning
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Setting
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationUnique
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation

/-!
# Kirby equivalence from splittings presented by words

How the pieces of the only-if direction of Kirby's theorem combine: links are isotopic to layered
links, layered links present middle surfaces of flows, any two middle surfaces of one manifold are
joined by moves and stabilisations, and along each of these the layered links of presenting words
are Kirby equivalent.

## Main definitions

* `LayeredSetting.IsGoodWord s w`: positive bands with non-separating cores;
* `SplittingNode.IsPresentedBy N s w`: a setting and a word presenting a node.

## Main results

* `isKirbyEquivalent_of_diffeomorph`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

/-- The word has positive bands with non-separating cores. -/
def LayeredSetting.IsGoodWord {g : ℕ} (s : LayeredSetting g)
    (w : List (SignedBand s.surface.carrier)) : Prop :=
  ∀ b ∈ w, b.IsPositive s.surface.orientation ∧ IsPreconnected (b.core.range)ᶜ

namespace SplittingNode

variable {M : ClosedOrientedManifold 3} (N : SplittingNode M)

/-- A setting and a word presenting the node. -/
def IsPresentedBy {g : ℕ} (s : LayeredSetting g) (w : List (SignedBand s.surface.carrier)) : Prop :=
  N.genus = g ∧ s.IsGoodWord w ∧ s.Presents w M.orientation N.middle.lowSide

/-- Layered links presenting the two nodes are Kirby equivalent. -/
def SameClass (N N' : SplittingNode M) : Prop :=
  ∀ (g g' : ℕ) (s : LayeredSetting g) (w : List (SignedBand s.surface.carrier))
    (s' : LayeredSetting g') (w' : List (SignedBand s'.surface.carrier)),
    N.IsPresentedBy s w → N'.IsPresentedBy s' w' →
      (s.collar.layeredLink w).IsKirbyEquivalent (s'.collar.layeredLink w')

end SplittingNode

/-- A movable set is carried by an orientation-preserving diffeomorphism. -/
theorem IsFlowMovable.exists_diffeomorph {M : ClosedOrientedManifold 3} {U V : Set M.carrier}
    (h : IsFlowMovable 3 U V) : ∃ f : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier,
      IsOrientationPreserving M.orientation M.orientation f ∧ f '' U = V := by
  induction h with
  | refl => exact ⟨Diffeomorph.refl _ _ _, isOrientationPreserving_id M.orientation, image_id U⟩
  | tail _ hs ih =>
    obtain ⟨f, hf, hfU⟩ := ih
    obtain ⟨ψ, Y, -, hψ, rfl⟩ := hs
    have hc : ∀ t, ContMDiff (𝓡 3) (𝓡 3) ∞ (ψ t) := fun t =>
      hψ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
    let e : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier :=
      { toFun := ψ 1
        invFun := ψ (-1)
        left_inv := fun x => by rw [← hψ.map_add]; simp [hψ.map_zero]
        right_inv := fun x => by rw [← hψ.map_add]; simp [hψ.map_zero]
        contMDiff_toFun := hc 1
        contMDiff_invFun := hc (-1) }
    have : IsManifold (𝓡 3) 1 M.carrier := IsManifold.of_le (n := ∞) (by simp)
    have he : IsOrientationPreserving M.orientation M.orientation e := fun x => by
      refine preservesOrientation_family (f := fun z : ℝ × M.carrier => ψ z.1 z.2)
        (fun t => (hψ.contMDiff.of_le (by simp)).contMDiffAt) (fun t => ?_) _ M.orientation ?_
      · exact bijective_differential_of_leftInverse ((hc t).mdifferentiableAt (by simp))
          ((hc (-t)).mdifferentiableAt (by simp))
          (fun x => by rw [← hψ.map_add]; simp [hψ.map_zero])
      · rw [show (fun v => ψ ((0, x) : ℝ × M.carrier).1 v) = id from funext hψ.map_zero,
          show ψ ((0, x) : ℝ × M.carrier).1 ((0, x) : ℝ × M.carrier).2 = id x from hψ.map_zero x]
        exact isOrientationPreserving_id M.orientation x
    exact ⟨f.trans e, IsOrientationPreserving.comp (g := ⇑e) (f := ⇑f) he hf
      (e.mdifferentiable (by simp))
      (f.mdifferentiable (by simp)), by rw [← hfU, ← image_comp]; rfl⟩

/-- An orientation-preserving diffeomorphism of the presented manifold keeps a presentation. -/
theorem SpatialFramedLink.IsSurgeryPresentation.map_diffeomorph {L : SpatialFramedLink}
    {M M' : ClosedOrientedManifold 3} (h : L.IsSurgeryPresentation M'.orientation)
    (f : M'.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier)
    (hf : IsOrientationPreserving M'.orientation M.orientation f) :
    L.IsSurgeryPresentation M.orientation := by
  obtain ⟨K, hK, τ, ψ, σ, hτ, g⟩ := h
  refine ⟨K, hK, τ, f ∘ ψ, fun i => f ∘ σ i, hτ,
    { tubes := g.tubes
      exterior_localDiffeomorph := fun q hq =>
        (g.exterior_localDiffeomorph q hq).comp _ _ (f.isLocalDiffeomorph _)
      exterior_injective := f.injective.comp_injOn g.exterior_injective
      exterior_oriented := fun x hx => ?_
      solid_localDiffeomorph := fun i p =>
        (g.solid_localDiffeomorph i p).comp _ _ (f.isLocalDiffeomorph _)
      solid_periodic := fun i t z => congrArg f (g.solid_periodic i t z)
      gluing := fun i t u r hr => congrArg f (g.gluing i t u r hr)
      core_eq_imp := fun i j s t e => g.core_eq_imp i j s t (f.injective e)
      core_notMem := fun i t ⟨q, hq, e⟩ => g.core_notMem i t ⟨q, hq, f.injective e⟩
      cover := fun y => ?_ }⟩
  · obtain ⟨h3, hpos⟩ := hf (ψ (toSphereThree x))
    have hq : toSphereThree x ∉ K.toLink.sphereImage := by
      rintro ⟨y, hy, e⟩
      exact hx (toSphereThree_injective e ▸ hy)
    have hd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (ψ ∘ toSphereThree) x :=
      ((g.exterior_localDiffeomorph _ hq).mdifferentiableAt (by simp)).comp x
        (contMDiff_toSphereThree.mdifferentiableAt (by simp))
    have hcomp : ∀ v, differential 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3)
        ((f ∘ ψ) ∘ toSphereThree) x v = differential (𝓡 3) (𝓡 3) f (ψ (toSphereThree x))
          (differential 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (ψ ∘ toSphereThree) x v) := fun v =>
      DFunLike.congr_fun (mfderiv_comp x (f.mdifferentiable (by simp) _) hd) v
    simp only [hcomp]
    exact (hpos _).1 (g.exterior_oriented x hx)
  · obtain ⟨z, rfl⟩ := f.surjective y
    rcases g.cover z with ⟨q, hq, rfl⟩ | ⟨i, t, rfl⟩
    exacts [.inl ⟨q, hq, rfl⟩, .inr ⟨i, t, rfl⟩]

/-- An orientation-preserving diffeomorphism carries a presented side to a presented side. -/
theorem LayeredSetting.Presents.map_diffeomorph {g : ℕ} {s : LayeredSetting g}
    {w : List (SignedBand s.surface.carrier)} {M M' : ClosedOrientedManifold 3}
    {U : Set M.carrier} (h : s.Presents w M.orientation U)
    (f : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M'.carrier)
    (hf : IsOrientationPreserving M.orientation M'.orientation f) :
    s.Presents w M'.orientation (f '' U) :=
  PresentsSplitting.image h f hf

/-- The only-if direction of Kirby's theorem for diffeomorphic manifolds, from its pieces. -/
theorem isKirbyEquivalent_of_diffeomorph
    (layer : ∀ L : SpatialFramedLink, ∃ (g : ℕ) (s : LayeredSetting g)
      (w : List (SignedBand s.surface.carrier)),
      s.IsGoodWord w ∧ L.IsIsotopicUnoriented (s.collar.layeredLink w))
    (meaning : ∀ (g : ℕ) (s : LayeredSetting g) (w : List (SignedBand s.surface.carrier))
      (M : ClosedOrientedManifold 3), s.IsGoodWord w →
      (s.collar.layeredLink w).IsSurgeryPresentation M.orientation →
      ∃ N : SplittingNode M, N.IsPresentedBy s w)
    (converse : ∀ (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier] (N : SplittingNode M),
      ∃ (s : LayeredSetting N.genus) (w : List (SignedBand s.surface.carrier)),
        N.IsPresentedBy s w)
    (chain : ∀ (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier] (N N' : SplittingNode M),
      Relation.EqvGen SplittingNode.IsEdge N N')
    (compare : ∀ (M : ClosedOrientedManifold 3) (g : ℕ) (s s' : LayeredSetting g)
      (w : List (SignedBand s.surface.carrier)) (w' : List (SignedBand s'.surface.carrier))
      (N : SplittingNode M), N.IsPresentedBy s w → N.IsPresentedBy s' w' →
      (s.collar.layeredLink w).IsKirbyEquivalent (s'.collar.layeredLink w'))
    (stabilise : ∀ (M : ClosedOrientedManifold 3) (g : ℕ) (s : LayeredSetting g)
      (w : List (SignedBand s.surface.carrier)) (N N' : SplittingNode M) (V : Set M.carrier),
      N.IsPresentedBy s w → N'.genus = g + 1 → IsStabilisationSet N.middle.lowSide V →
      IsFlowMovable 3 V N'.middle.lowSide →
      ∃ (s' : LayeredSetting (g + 1)) (w' : List (SignedBand s'.surface.carrier)),
        N'.IsPresentedBy s' w' ∧
        (s.collar.layeredLink w).IsKirbyEquivalent (s'.collar.layeredLink w'))
    {L L' : SpatialFramedLink} {M M' : ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    (hM : L.IsSurgeryPresentation M.orientation) (hM' : L'.IsSurgeryPresentation M'.orientation)
    (f : M'.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier)
    (hf : IsOrientationPreserving M'.orientation M.orientation f) : L.IsKirbyEquivalent L' := by
  obtain ⟨g, s, w, hw, hL⟩ := layer L
  obtain ⟨g', s', w', hw', hL'⟩ := layer L'
  obtain ⟨N, hN⟩ := meaning g s w M hw (hM.of_isIsotopicUnoriented hL.symm)
  obtain ⟨N', hN'⟩ := meaning g' s' w' M hw'
    ((hM'.map_diffeomorph f hf).of_isIsotopicUnoriented hL'.symm)
  suffices key : ∀ A B : SplittingNode M, Relation.EqvGen SplittingNode.IsEdge A B →
      A.SameClass B from
    .trans _ _ _ (.rel _ _ (.inl hL)) (.trans _ _ _ (key N N' (chain M N N') g g' s w s' w' hN hN')
      (.symm _ _ (.rel _ _ (.inl hL'))))
  intro A B h
  induction h with
  | refl A =>
    intro a b sa wa sb wb hA hB
    obtain rfl : a = b := hA.1.symm.trans hB.1
    exact compare M a sa sb wa wb A hA hB
  | symm A B _ ih => exact fun a b sa wa sb wb hA hB => .symm _ _ (ih b a sb wb sa wa hB hA)
  | trans A B C _ _ ih₁ ih₂ =>
    intro a c sa wa sc wc hA hC
    obtain ⟨sb, wb, hB⟩ := converse M B
    exact .trans _ _ _ (ih₁ a _ sa wa sb wb hA hB) (ih₂ _ c sb wb sc wc hB hC)
  | rel A B h =>
    intro a b sa wa sb wb hA hB
    rcases h with ⟨hgen, hmove⟩ | ⟨hgen, V, hV, hmove⟩
    · obtain ⟨e, he, heU⟩ := hmove.exists_diffeomorph
      obtain ⟨hga, hwa, hpa⟩ := hA
      obtain rfl : a = b := by have := hB.1; omega
      exact compare M a sa sb wa wb B ⟨by omega, hwa, heU ▸ hpa.map_diffeomorph e he⟩ hB
    · have hga := hA.1
      obtain ⟨s₁, w₁, ⟨h₁g, h₁w, h₁p⟩, h₁⟩ :=
        stabilise M a sa wa A B V hA (by omega) hV hmove
      obtain rfl : a + 1 = b := by have := hB.1; omega
      exact .trans _ _ _ h₁ (compare M _ s₁ sb w₁ wb B ⟨h₁g, h₁w, h₁p⟩ hB)

end Canon
