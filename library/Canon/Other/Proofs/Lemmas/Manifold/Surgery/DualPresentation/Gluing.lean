import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation.Position
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CoreLink

/-!
# The dual of a presentation inside another one

If the cores of a first surgery gluing of a manifold come from space off the link of a second one,
then the second link together with those cores is a surgery on the sphere with result the sphere:
the second gluing followed by the first one read backwards.

## Main results

* `Canon.Link.IsSurgeryGluing.exists_combinedGluing`
* `Canon.Link.IsSurgeryGluing.exists_dualGluing`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

open SphereThree

namespace Link.IsSurgeryGluing

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : ManifoldOrientation (𝓡 3) M} {F F₂ : Link}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M}
  {τ₂ : Fin F₂.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ₂ : SphereThree → M}
  {σ₂ : Fin F₂.numComponents → ℝ × ℂ → M}

/-- A gluing followed by an exchange along tubes whose cores come from space off its link is a
surgery on the link together with those cores, read in space with thinned tubes. -/
theorem exists_combinedGluing {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o' : ManifoldOrientation (𝓡 3) N} {n : ℕ} {θ : Fin n → ℝ × ℂ → M} {ρ : Fin n → ℝ × ℂ → N}
    {φ : M → N} (g₂ : F₂.IsSurgeryGluing o τ₂ ψ₂ σ₂) (H : IsSurgeryExchange o o' θ ρ φ)
    (hd : ∀ i t, ∃ x ∉ F₂.image, ψ₂ (toSphereThree x) = θ i (t, 0)) :
    ∃ (δ δ₂ : ℝ) (T : Fin (F₂.numComponents + n) → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (σT : Fin (F₂.numComponents + n) → ℝ × ℂ → N), 0 < δ ∧ 0 < δ₂ ∧ IsTubeSystem T ∧
      IsSurgeryExchange (ManifoldOrientation.sphere 3) o'
        (fun a p => toSphereThree (T a p)) σT (φ ∘ ψ₂) ∧
      (∀ i p, T (Fin.castAdd _ i) p = τ₂ i (p.1, squeeze δ₂ p.2)) ∧
      (∀ j p, ψ₂ (toSphereThree (T (Fin.natAdd _ j) p)) = θ j (p.1, squeeze δ p.2)) ∧
      (∀ i p, σ₂ i (p.1, squeeze δ₂ p.2) ∉ tubeCores θ ∧
        σT (Fin.castAdd _ i) p = φ (σ₂ i (p.1, squeeze δ₂ p.2))) ∧
      (∀ j p, σT (Fin.natAdd _ j) p = ρ j (p.1, squeeze δ p.2)) ∧
      ∀ q ∉ tubeCores (fun a p => toSphereThree (T a p)),
        q ∉ F₂.sphereImage ∧ ψ₂ q ∉ tubeCores θ := by
  have : Nonempty SphereThree := ⟨northPole⟩
  have h := g₂.isSurgeryExchange
  have hc₂ := g₂.tubes.tubeCores_toSphereThree
  have hN : northPole ∉ tubeCores fun i p => toSphereThree (τ₂ i p) := fun hm => by
    obtain ⟨i, t, e⟩ := mem_iUnion.1 hm
    exact toSphereThree_ne_northPole _ e
  have hdis : Disjoint (tubeCores σ₂) (tubeCores θ) ∧ ψ₂ northPole ∉ tubeCores θ := by
    have hx : ∀ y ∈ tubeCores θ, ∃ x, toSphereThree x ∉
        (tubeCores fun i p => toSphereThree (τ₂ i p)) ∧ ψ₂ (toSphereThree x) = y := fun y hy => by
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨x, hx, e⟩ := hd i t
      exact ⟨x, hc₂ ▸ fun ⟨z, hz, e'⟩ => hx (toSphereThree_injective e' ▸ hz), e⟩
    refine ⟨disjoint_right.2 fun y hy hy₂ => ?_, fun hy => ?_⟩
    · obtain ⟨x, h2, rfl⟩ := hx y hy
      exact h.notMem_tubeCores h2 hy₂
    · obtain ⟨x, h2, e⟩ := hx _ hy
      exact toSphereThree_ne_northPole x (h.injOn h2 hN e)
  obtain ⟨U, V, hU, hV, hcU, hcV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    h.target_tubes.isCompact_tubeCores H.source_tubes.isCompact_tubeCores hdis.1
  obtain ⟨δ₂, hδ₂, hinU⟩ := h.target_tubes.exists_shrink_subset hU hcU
  obtain ⟨δ, hδ, hinV⟩ := H.source_tubes.exists_shrink_subset
    (hV.sdiff (isClosed_singleton (x := ψ₂ northPole)))
    (subset_sdiff.2 ⟨hcV, disjoint_singleton_right.2 hdis.2⟩)
  have hd' : ∀ i j (p q : ℝ × ℂ), σ₂ i (p.1, squeeze δ₂ p.2) ≠ θ j (q.1, squeeze δ q.2) :=
    fun i j p q e => disjoint_left.1 hUV (hinU i p) (e ▸ (hinV j q).1)
  have hs := h.shrink hδ₂
  have G := hs.trans_of_disjoint (H.shrink hδ) hd'
  set S := Fin.append (fun i (p : ℝ × ℂ) => toSphereThree (τ₂ i (p.1, squeeze δ₂ p.2))) fun j =>
    invFunOn ψ₂ (tubeCores fun i (p : ℝ × ℂ) => toSphereThree (τ₂ i (p.1, squeeze δ₂ p.2)))ᶜ ∘
      fun p : ℝ × ℂ => θ j (p.1, squeeze δ p.2) with hS
  have hθ : ∀ j (p : ℝ × ℂ), θ j (p.1, squeeze δ p.2) ∉
      tubeCores fun i (p : ℝ × ℂ) => σ₂ i (p.1, squeeze δ₂ p.2) := fun j p hm => by
    rw [tubeCores_squeeze] at hm
    exact disjoint_left.1 hUV (hcU hm) (hinV j p).1
  have hav : ∀ a p, S a p ≠ northPole := Fin.addCases
    (fun i p => by rw [hS, Fin.append_left]; exact toSphereThree_ne_northPole _)
    fun j p e => by
      rw [hS, Fin.append_right] at e
      refine (hinV j p).2 ?_
      rw [← (hs.invFunOn_spec (hθ j p)).2]
      exact mem_singleton_of_eq (congrArg ψ₂ e)
  have hT : (fun a p => toSphereThree (ofSphereThree (S a p))) = S :=
    funext₂ fun a p => toSphereThree_ofSphereThree (hav a p)
  refine ⟨δ, δ₂, fun a p => ofSphereThree (S a p), _, hδ, hδ₂, G.source_tubes.ofSphereThree hav,
    hT.symm ▸ G, fun i p => ?_, fun j p => ?_, fun i p => ?_, fun j p => ?_, fun q hq => ?_⟩
  · simp only [hS, Fin.append_left, ofSphereThree_toSphereThree]
  · rw [congrFun₂ hT (Fin.natAdd _ j) p]
    simp only [hS, Fin.append_right]
    exact (hs.invFunOn_spec (hθ j p)).2
  · refine ⟨fun hm => disjoint_left.1 hUV (hinU i p) (hcV hm), ?_⟩
    simp only [Fin.append_left, comp_apply]
  · simp only [Fin.append_right]
  · have e₂ := tubeCores_squeeze (τ := fun i p => toSphereThree (τ₂ i p)) δ₂
    rw [hT, hS, tubeCores_append, mem_union, not_or, e₂] at hq
    refine ⟨hc₂ ▸ hq.1, fun hm => hq.2 ?_⟩
    obtain ⟨j, t, e⟩ := mem_iUnion.1 hm
    refine mem_iUnion.2 ⟨j, t, ?_⟩
    simp only [comp_apply, squeeze_zero]
    rw [show θ j (t, 0) = ψ₂ q from e]
    exact h.injOn.leftInvOn_invFunOn hq.1

/-- The shrunk tubes of the second link and the tubes of the first cores, read in space, have a
surgery exchange with result the sphere whose map is the second gluing followed by the first one
read backwards. -/
theorem exists_dualGluing (g : F.IsSurgeryGluing o τ ψ σ) (g₂ : F₂.IsSurgeryGluing o τ₂ ψ₂ σ₂)
    (hd : ∀ i t, ∃ x ∉ F₂.image, ψ₂ (toSphereThree x) = σ i (t, 0)) :
    ∃ (δ δ₂ : ℝ) (T : Fin (F₂.numComponents + F.numComponents) → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (σT : Fin (F₂.numComponents + F.numComponents) → ℝ × ℂ → SphereThree)
      (χ : SphereThree → SphereThree), 0 < δ ∧ 0 < δ₂ ∧ IsTubeSystem T ∧
      IsSurgeryExchange (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3)
        (fun a p => toSphereThree (T a p)) σT χ ∧
      (∀ i p, T (Fin.castAdd _ i) p = τ₂ i (p.1, squeeze δ₂ p.2)) ∧
      (∀ j p, ψ₂ (toSphereThree (T (Fin.natAdd _ j) p)) = σ j (p.1, squeeze δ p.2)) ∧
      (∀ i p, σT (Fin.castAdd _ i) p ∉ F.sphereImage) ∧
      (∀ j p, σT (Fin.natAdd _ j) p = toSphereThree (τ j (p.1, squeeze δ p.2))) ∧
      ∀ q ∉ tubeCores (fun a p => toSphereThree (T a p)),
        q ∉ F₂.sphereImage ∧ χ q ∉ F.sphereImage ∧ ψ (χ q) = ψ₂ q := by
  have : Nonempty SphereThree := ⟨northPole⟩
  have h₁ := g.isSurgeryExchange
  have hc₁ := g.tubes.tubeCores_toSphereThree
  obtain ⟨δ, δ₂, T, σT, hδ, hδ₂, hT, G, hl, hr, houtl, hσr, hq⟩ :=
    g₂.exists_combinedGluing h₁.symm hd
  refine ⟨δ, δ₂, T, σT, _, hδ, hδ₂, hT, G, hl, hr, fun i p => ?_, hσr, fun q hm => ?_⟩
  · rw [(houtl i p).2, ← hc₁]
    exact (h₁.invFunOn_spec (houtl i p).1).1
  · exact ⟨(hq q hm).1, hc₁ ▸ (h₁.invFunOn_spec (hq q hm).2).1, (h₁.invFunOn_spec (hq q hm).2).2⟩

end Link.IsSurgeryGluing

end Canon
