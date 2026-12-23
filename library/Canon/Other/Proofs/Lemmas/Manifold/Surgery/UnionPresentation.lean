import Canon.Other.Proofs.Lemmas.Manifold.Casson.SplitTubes
import Canon.Other.Proofs.Lemmas.Manifold.Casson.SpatialTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgeryCombine
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.Ringed
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationTubes

/-!
# Surgery in a surgered manifold is presented by the union of the links

Tubes in space that keep away from a link are carried by a surgery gluing on the link into the
surgered manifold. Surgery there is presented by the link together with the cores of the tubes,
each framed by the linking number of its longitude with its core.

## Main results

* `Canon.Link.IsSurgeryGluing.isSurgeryPresentation_union`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

open Link (tubeCover onSolidTorus onSolidTorus_tubeCover surjective_tubeCover)
open Link.IsOpenTubeFamily (sphereTube)

private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The core of a tube, read on the universal cover. -/
theorem range_tubeCover_zero {X : Type*} (τ : Circle × ℂ → X) :
    (range fun t : ℝ => τ (tubeCover (t, 0))) = coreCircle τ := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨(tubeCover (t, 0)).1, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, congrArg τ (Link.tubeCover_arg z 0)⟩

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace V N] [IsManifold (𝓡 3) ∞ N]
  {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}
  {K : Link} {T : Fin K.numComponents → ℝ × ℂ → V} {f : Fin K.numComponents → ℤ}
  {ψ : SphereThree → M} {σ : Fin K.numComponents → ℝ × ℂ → M}
  {ι : Type*} {τ : ι → Circle × ℂ → V}

/-- Surgery on tubes carried into a surgered manifold is presented by every framed link with the
components of both links and with their numbers. -/
theorem Link.IsSurgeryGluing.isSurgeryPresentation_union (g : K.IsSurgeryGluing o T ψ σ)
    (hT : K.HasTubeFramings T f) (hτ : IsFramedLinkTubes (standardOrientation 3) τ)
    {C : Set V} (hC : IsCompact C) (hCK : Disjoint C K.image) (hτC : ∀ i, range (τ i) ⊆ C)
    (hN : IsFramedSurgery o o' fun i => ψ ∘ toSphereThree ∘ τ i) {G : SpatialFramedLink}
    (e : Fin K.numComponents ⊕ ι ≃ Fin G.numComponents)
    (hK : ∀ k, range (G.curve (e (.inl k))) = range (K.curve k) ∧
      G.framingNumber (e (.inl k)) = f k)
    (hG : ∀ i, range (G.curve (e (.inr i))) = coreCircle (τ i) ∧
      ∀ h : AreDisjointLoops (fun t => τ i (tubeCover (t, 0))) (fun t => τ i (tubeCover (t, 1))),
        G.framingNumber (e (.inr i)) = Canon.linkingNumber h) :
    G.IsSurgeryPresentation o' := by
  classical
  have := hτ.finite
  have hclosed : IsClosed (toSphereThree '' C) :=
    (hC.image continuous_toSphereThree).isClosed
  -- thin oriented tubes about the link, off `C`
  obtain ⟨T₂, σ₁, hT₂, g₂, hl₂, hT₂C⟩ := g.exists_oriented_avoiding hT hclosed
    ((disjoint_image_iff toSphereThree_injective).2 hCK)
  have gF := g₂.isFramedSurgeryGluing hl₂
  -- all the tubes, in space and in the sphere
  let P : Fin K.numComponents ⊕ ι → Circle × ℂ → V :=
    Sum.elim (fun k => onSolidTorus (T₂ k)) τ
  have hsum : (fun x => toSphereThree ∘ P x) =
      Sum.elim (sphereTube T₂) fun i => toSphereThree ∘ τ i :=
    funext (by rintro (k | i) <;> rfl)
  have hlink : IsFramedLinkTubes (ManifoldOrientation.sphere 3)
      (Sum.elim (sphereTube T₂) fun i => toSphereThree ∘ τ i) := by
    have hd : ∀ k i, Disjoint (range (sphereTube T₂ k)) (range (toSphereThree ∘ τ i)) := fun k i =>
      disjoint_left.2 fun x hx hx' => by
        obtain ⟨q, rfl⟩ := hx'
        exact disjoint_left.1 (hT₂C k) hx ⟨_, hτC i (mem_range_self q), rfl⟩
    refine
      { tube := ?_
        disjoint := ?_
        finite := inferInstance }
    · rintro (k | i)
      · exact hl₂.tube k
      · exact (hτ.tube i).comp_of_subset (subset_univ _) toSphereThree_injective.injOn
          (fun p _ => CircleSurgery.isLocalDiffeomorphAt_toSphereThree p)
          fun p _ => preservesOrientationAt_toSphereThree p
    · rintro (k | i) (l | j) hne
      · exact hl₂.disjoint fun h => hne (congrArg _ h)
      · exact hd k j
      · exact (hd l i).symm
      · show Disjoint (range (toSphereThree ∘ τ i)) (range (toSphereThree ∘ τ j))
        rw [range_comp, range_comp, disjoint_image_iff toSphereThree_injective]
        exact hτ.disjoint fun h => hne (congrArg _ h)
  obtain ⟨σ₂, φ, h₂⟩ := hN
  have hall := (gF.combine hlink h₂).reindex e.symm
  -- the link of their cores
  have hsys : IsTubeSystem fun j => P (e.symm j) ∘ tubeCover :=
    isTubeSystem_comp_tubeCover (fun j => by
        rcases e.symm j with k | i
        · exact Link.isLocalDiffeomorph_onSolidTorus (hT₂.1.periodic k)
            (hT₂.1.isLocalDiffeomorphAt_apply k)
        · exact (hτ.tube i).isLocalDiffeomorph)
      (fun j => fun p q h => (hlink.tube (e.symm j)).isOpenEmbedding.injective (by
        rw [← congrFun hsum]
        exact congrArg toSphereThree h))
      fun i j p q h => e.symm.injective (by
        by_contra hne
        exact disjoint_left.1 (hlink.disjoint hne) ⟨p, (congrFun (congrFun hsum _) p).symm⟩
          ⟨q, (congrFun (congrFun hsum _) q).symm.trans (congrArg toSphereThree h.symm)⟩)
  have hO := hsys.isOpenTubeFamily
  let T₃ : Fin G.numComponents → ℝ × ℂ → V := fun j => P (e.symm j) ∘ tubeCover
  have hsph₃ : ∀ j, sphereTube (L := hsys.coreLink) T₃ j =
      Sum.elim (sphereTube T₂) (fun i => toSphereThree ∘ τ i) (e.symm j) := fun j =>
        funext fun q => by
    obtain ⟨p, rfl⟩ := surjective_tubeCover q
    rw [← congrFun hsum]
    exact congrArg toSphereThree (onSolidTorus_tubeCover (hsys.periodic j) p)
  have gL := hO.isSurgeryGluing_of_isFramedSurgeryGluing
    (σ := fun j => Sum.elim (fun k => φ ∘ onSolidTorus (σ₁ k)) σ₂ (e.symm j)) (ψ := φ ∘ ψ)
    (by rw [show sphereTube (L := hsys.coreLink) T₃ = _ from funext hsph₃]; exact hall)
  obtain ⟨v, hv, hn⟩ :=
    SpatialFramedLink.exists_framingNumber_eq_apply hsys.coreLink G.framingNumber
  have hfr : hsys.coreLink.HasTubeFramings T₃ G.framingNumber := by
    refine ⟨hO, fun j => ?_⟩
    obtain ⟨x, rfl⟩ := e.surjective j
    rcases x with k | i
    · obtain ⟨hd, hlk⟩ := hT₂.2 k
      have e₁ : T₃ (e (.inl k)) = T₂ k := funext fun p => by
        simp [T₃, P, onSolidTorus_tubeCover (hT₂.1.periodic k)]
      have ec : hsys.coreLink.curve (e (.inl k)) = K.curve k := funext fun t =>
        (congrFun e₁ (t, 0)).trans (hT₂.1.core k t)
      rw [e₁, ec, (hK k).2]
      exact ⟨hd, hlk⟩
    · have hd := hO.areDisjointLoops (e (.inr i)) one_ne_zero
      have e₁ : T₃ (e (.inr i)) = τ i ∘ tubeCover := by simp [T₃, P]
      have ec : hsys.coreLink.curve (e (.inr i)) = fun t => τ i (tubeCover (t, 0)) :=
        funext fun t => congrFun e₁ (t, 0)
      simp only [Complex.ofReal_one, ec] at hd
      change AreDisjointLoops _ (fun t => T₃ (e (.inr i)) (t, 1)) at hd
      rw [e₁] at hd
      rw [e₁, ec]
      exact ⟨hd, ((hG i).2 hd).symm⟩
  refine ⟨⟨hsys.coreLink, v, hv⟩, SpatialFramedLink.isIsotopicUnoriented_of_image (Equiv.refl _)
    .refl (fun j => ?_) hn, ?_⟩
  · show id '' _ = _
    rw [image_id]
    obtain ⟨x, rfl⟩ := e.surjective j
    show _ = range fun t => P (e.symm (e x)) (tubeCover (t, 0))
    rw [Equiv.symm_apply_apply]
    rcases x with k | i
    · rw [(hK k).1]
      exact congrArg range (funext fun t =>
        ((onSolidTorus_tubeCover (hT₂.1.periodic k) (t, 0)).trans (hT₂.1.core k t)).symm)
    · rw [(hG i).1]
      exact (range_tubeCover_zero (τ i)).symm
  · rw [show (⟨hsys.coreLink, v, hv⟩ : SpatialFramedLink).framingNumber = G.framingNumber from
      funext hn]
    exact ⟨T₃, _, _, hfr, gL⟩

end Canon

end
