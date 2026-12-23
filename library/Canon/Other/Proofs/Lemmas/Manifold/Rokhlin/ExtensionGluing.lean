import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Defs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnionPresentation
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PresentationComparison

/-!
# Surgery in a surgered manifold extends the framed link

Surgery on tubes carried from space into the surgery of a framed link is surgery on an extension
of that link: the further components are the cores of the tubes framed by their longitudes, and
the gluing map is the composite.

## Main results

* `Canon.SpatialFramedLink.exists_extension_gluing`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

open Link (tubeCover onSolidTorus onSolidTorus_tubeCover surjective_tubeCover)
open Link.IsOpenTubeFamily (sphereTube)

private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace V N] [IsManifold (𝓡 3) ∞ N]
  {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}

/-- Surgery in the result of surgery on `F`, along tubes carried there by the gluing, is surgery
on an extension of `F` by their cores, with the composite gluing. -/
theorem SpatialFramedLink.exists_extension_gluing {F : SpatialFramedLink}
    {T : Fin F.numComponents → ℝ × ℂ → V} {ψ : SphereThree → M}
    {σ : Fin F.numComponents → ℝ × ℂ → M} (g : F.toLink.IsSurgeryGluing o T ψ σ)
    (hT : F.toLink.HasTubeFramings T F.framingNumber) {n : ℕ} {τ : Fin n → Circle × ℂ → V}
    (hτ : IsFramedLinkTubes (standardOrientation 3) τ) {C : Set V} (hC : IsCompact C)
    (hCF : Disjoint C F.toLink.image) (hτC : ∀ i, range (τ i) ⊆ C)
    {σ₂ : Fin n → Circle × ℂ → N} {φ : M → N}
    (h₂ : IsFramedSurgeryGluing o o' (fun i => ψ ∘ toSphereThree ∘ τ i) σ₂ φ) :
    ∃ (G : SpatialFramedLink) (x : Fin F.numComponents ⊕ Fin n ≃ Fin G.numComponents),
      F.IsExtension G (Embedding.inl.trans x.toEmbedding) ∧
      (∀ k, G.framingNumber (x (.inl k)) = F.framingNumber k) ∧
      (∀ i, G.curve (x (.inr i)) = fun t => τ i (tubeCover (t, 0))) ∧
      (∀ i (h : AreDisjointLoops (fun t => τ i (tubeCover (t, 0))) fun t => τ i (tubeCover (t, 1))),
        G.framingNumber (x (.inr i)) = Canon.linkingNumber h) ∧
      ∃ T' σ', G.toLink.HasTubeFramings T' G.framingNumber ∧
        G.toLink.IsSurgeryGluing o' T' (φ ∘ ψ) σ' := by
  classical
  have hclosed : IsClosed (toSphereThree '' C) :=
    (hC.image continuous_toSphereThree).isClosed
  obtain ⟨T₂, σ₁, hT₂, g₂, hl₂, hT₂C⟩ := g.exists_oriented_avoiding hT hclosed
    ((disjoint_image_iff toSphereThree_injective).2 hCF)
  have gF := g₂.isFramedSurgeryGluing hl₂
  let P : Fin F.numComponents ⊕ Fin n → Circle × ℂ → V :=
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
  let e : Fin F.numComponents ⊕ Fin n ≃ Fin (F.numComponents + n) := finSumFinEquiv
  have hall := (gF.combine hlink h₂).reindex e.symm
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
  let T₃ : Fin (F.numComponents + n) → ℝ × ℂ → V := fun j => P (e.symm j) ∘ tubeCover
  have hsph₃ : ∀ j, sphereTube (L := hsys.coreLink) T₃ j =
      Sum.elim (sphereTube T₂) (fun i => toSphereThree ∘ τ i) (e.symm j) :=
    fun j => funext fun q => by
    obtain ⟨p, rfl⟩ := surjective_tubeCover q
    rw [← congrFun hsum]
    exact congrArg toSphereThree (onSolidTorus_tubeCover (hsys.periodic j) p)
  have gL := hO.isSurgeryGluing_of_isFramedSurgeryGluing
    (σ := fun j => Sum.elim (fun k => φ ∘ onSolidTorus (σ₁ k)) σ₂ (e.symm j)) (ψ := φ ∘ ψ)
    (by rw [show sphereTube (L := hsys.coreLink) T₃ = _ from funext hsph₃]; exact hall)
  -- the framings: the old ones, and the velocities of the new tubes across their cores
  have eT : ∀ k, T₃ (e (.inl k)) = T₂ k := fun k => funext fun p => by
    simp [T₃, P, onSolidTorus_tubeCover (hT₂.1.periodic k)]
  have eτ : ∀ i, T₃ (e (.inr i)) = τ i ∘ tubeCover := fun i => by simp [T₃, P]
  have ec : ∀ k, hsys.coreLink.curve (e (.inl k)) = F.curve k := fun k => funext fun t =>
    (congrFun (eT k) (t, 0)).trans (hT₂.1.core k t)
  have ecτ : ∀ i, hsys.coreLink.curve (e (.inr i)) = fun t => τ i (tubeCover (t, 0)) :=
    fun i => funext fun t => congrFun (eτ i) (t, 0)
  let v : Fin (F.numComponents + n) → ℝ → V :=
    Fin.append F.framing fun i => Link.tubeVector (L := hsys.coreLink) T₃ (e (.inr i))
  have hv : ∀ j, IsFraming (hsys.coreLink.curve j) (v j) := fun j => by
    obtain ⟨k | i, rfl⟩ := e.surjective j
    · rw [ec k]
      simpa [v, e] using F.isFraming k
    · simpa [v, e] using hO.isFraming_tubeVector (e (.inr i))
  let G : SpatialFramedLink := ⟨hsys.coreLink, v, hv⟩
  have hold : ∀ k, G.framingNumber (e (.inl k)) = F.framingNumber k := fun k => by
    have hvk : v (e (.inl k)) = F.framing k := by simp [v, e]
    have hp : G.pushOff (e (.inl k)) = F.pushOff k := by
      funext ε t
      show hsys.coreLink.curve (e (.inl k)) t + ε • v (e (.inl k)) t = _
      rw [ec k, hvk]
      rfl
    simp only [SpatialFramedLink.framingNumber]
    rw [show G.curve (e (.inl k)) = F.curve k from ec k, hp]
  have hnew : ∀ i (h : AreDisjointLoops (fun t => τ i (tubeCover (t, 0)))
      fun t => τ i (tubeCover (t, 1))),
      G.framingNumber (e (.inr i)) = Canon.linkingNumber h := fun i h => by
    refine SpatialFramedLink.framingNumber_eq_of_hasPushOffLinking G _ ?_
    let f : Fin (F.numComponents + n) → ℤ := fun j =>
      Canon.linkingNumber (hO.areDisjointLoops j one_ne_zero)
    have hf : hsys.coreLink.HasTubeFramings T₃ f := ⟨hO, fun j => by
      refine ⟨by simpa [T₃] using hO.areDisjointLoops j one_ne_zero, ?_⟩
      simp [f, T₃]⟩
    have hp := hf.hasPushOffLinking (e (.inr i))
    have hfi : f (e (.inr i)) = Canon.linkingNumber h := by
      simp only [f]
      congr 1
      · exact ecτ i
      · exact funext fun t => by rw [Complex.ofReal_one]; exact congrFun (eτ i) (t, 1)
    rw [hfi] at hp
    simpa [G, v, e] using hp
  have hfr : G.toLink.HasTubeFramings T₃ G.framingNumber := by
    refine ⟨hO, fun j => ?_⟩
    obtain ⟨k | i, rfl⟩ := e.surjective j
    · obtain ⟨hd, hlk⟩ := hT₂.2 k
      show ∃ h : AreDisjointLoops (hsys.coreLink.curve _) fun t => T₃ (e (.inl k)) (t, 1), _
      rw [eT k, ec k, hold k]
      exact ⟨hd, hlk⟩
    · have hd := hO.areDisjointLoops (e (.inr i)) one_ne_zero
      simp only [Complex.ofReal_one, ecτ i] at hd
      show ∃ h : AreDisjointLoops (hsys.coreLink.curve _) fun t => T₃ (e (.inr i)) (t, 1), _
      rw [eτ i, ecτ i]
      change AreDisjointLoops _ (fun t => T₃ (e (.inr i)) (t, 1)) at hd
      rw [eτ i] at hd
      exact ⟨hd, (hnew i hd).symm⟩
  exact ⟨G, e, fun k => ⟨ec k, show v (e (.inl k)) = F.framing k by simp [v, e]⟩, hold, ecτ, hnew,
    T₃, _, hfr, gL⟩

end Canon

end
