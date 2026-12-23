/-
Twisted words along the bands of the handles.
-/
import Canon.Lemmas.Walker.Assembly.HasWords
import Canon.Lemmas.Walker.Assembly.TwistedWords
import Canon.Lemmas.Walker.Proofs.Filling.BasedMarking
import Canon.Lemmas.Walker.Proofs.Filling.MarkedBand

/-!
# Words of a splitting twisted along a band

Let the second handlebody of a marked Heegaard splitting be given by slopes.  For every handle and
every primitive class `d` on it there is a band of the Heegaard surface such that the words read
after `k` turns are those of the slopes moved by `k` transvections along `d`.

## Main results

* `ComparisonTheorems.Walker.MovesSlopes.hasTwistedWords`: the twisted words.
* `ComparisonTheorems.Walker.exists_isMarking_band`: the band together with the marking.
-/

open Set Function Topology FundamentalGroup
open Casson Casson.IsCassonOrientation
open Casson.IsWalkerInvariant (bracket)
open FiniteTypeFoundations.Regluing (bandTwist)
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {H₁ H₂ : Set M} {o : Manifold.Orientation (𝓡 3) M}
  {ψ : EuclideanSpace ℝ (Fin 3) → M} {x₀ : M} {hx₀ : x₀ ∈ H₁ ∩ H₂}
  {hψ : x₀ ∈ puncturedSurface H₁ H₂ ψ} {ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ))}
  {c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩)}
  {x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩)}
  {x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)}
  {u : Fin (2 * g) → FreeGroup (Fin g)} {s : Fin g → ℤ × ℤ}

/-- A map that moves the slopes gives the words of the new slopes. -/
theorem MovesSlopes.hasTwistedWords (hm : IsMarking o H₁ H₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂)
    (hu : ∀ k, x₁.repr (FundamentalGroup.map
      ⟨Set.inclusion fun _ hy => hy.1.1, continuous_inclusion fun _ hy => hy.1.1⟩ ⟨x₀, hψ⟩
      (c k)) = u k)
    (hv : ∀ k, x₂.repr (FundamentalGroup.map
      ⟨Set.inclusion fun _ hy => hy.1.2, continuous_inclusion fun _ hy => hy.1.2⟩ ⟨x₀, hψ⟩
      (c k)) = slopeWord s k)
    {f : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)} {φ : (Fin g → ℤ × ℤ) → Fin g → ℤ × ℤ} (h : MovesSlopes c f φ)
    (hf : ∀ y : ↥(H₁ ∩ H₂), (y : M) ∉ puncturedSurface H₁ H₂ ψ → f y = y) :
    HasTwistedWords o H₁ H₂ f u (slopeWord (φ s)) := by
  obtain ⟨r, hr, hrf, ha⟩ := h
  have hc : ∀ (t : Fin g → ℤ × ℤ) k, c.lift (slopeWord t) (c k) = slopeWord t k := fun t k => by
    rw [FreeGroupBasis.lift_apply_apply, FreeGroupBasis.repr_apply_coe, FreeGroup.lift_apply_of]
  have hl : ∀ a, x₂.repr (FundamentalGroup.map
      ⟨Set.inclusion fun _ hy => hy.1.2, continuous_inclusion fun _ hy => hy.1.2⟩ ⟨x₀, hψ⟩ a) =
      c.lift (slopeWord s) a := fun a =>
    DFunLike.congr_fun (c.ext_hom (x₂.repr.toMonoidHom.comp (FundamentalGroup.map
      ⟨Set.inclusion fun _ hy => hy.1.2, continuous_inclusion fun _ hy => hy.1.2⟩ ⟨x₀, hψ⟩))
      (c.lift (slopeWord s)) fun k => (hv k).trans (hc s k).symm) a
  refine ⟨x₀, hx₀, ψ, hψ, ℓ, c, x₁, x₂, hm, Subtype.ext ?_, hf, hu, fun k => ?_⟩
  · rw [← hrf ⟨x₀, hψ⟩, hr]
  · obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (c k)
    let R : C(↥(puncturedSurface H₁ H₂ ψ), ↥(puncturedSurface H₁ H₂ ψ)) := r
    let γ' : Path (⟨x₀, hψ⟩ : ↥(puncturedSurface H₁ H₂ ψ)) ⟨x₀, hψ⟩ :=
      (γ.map R.continuous).cast hr.symm hr.symm
    refine ⟨γ, γ'.map (continuous_inclusion fun _ hy => hy.1.2), hγ, fun t => hrf (γ t), ?_⟩
    have h1 : mapOfEq R hr (c k) = fromPath (.mk γ') := by
      rw [← hγ, mapOfEq_apply]
      rfl
    have h2 := ha s (c k)
    rw [hc, ← hl] at h2
    let i : C(↥(puncturedSurface H₁ H₂ ψ), ↥H₂) :=
      ⟨Set.inclusion fun _ hy => hy.1.2, continuous_inclusion fun _ hy => hy.1.2⟩
    have h3 : fromPath (.mk (γ'.map i.continuous)) =
        FundamentalGroup.map i ⟨x₀, hψ⟩ (mapOfEq R hr (c k)) :=
      congrArg (FundamentalGroup.map i ⟨x₀, hψ⟩) h1.symm
    exact (congrArg x₂.repr h3).trans h2

/-- **The band of a handle of a marking.**  A splitting with given words has a marking with these
words and, for every handle and every primitive class on it, a band in the punctured surface whose
twist moves the slopes by the transvection. -/
theorem exists_isMarking_band [T2Space M] (hs : Manifold3.IsHeegaardSplitting g H₁ H₂)
    {v : Fin (2 * g) → FreeGroup (Fin g)} (hw : HasWords o H₁ H₂ u v) (j : Fin g) {d : ℤ × ℤ}
    (hd : IsCoprime d.1 d.2) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 3) → M) (ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ)))
      (c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) (ℓ 1)))
      (x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨ℓ 1, (ℓ 1).2.1.1⟩))
      (x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨ℓ 1, (ℓ 1).2.1.2⟩))
      (b : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂)),
      IsMarking o H₁ H₂ (ℓ 1) (ℓ 1).2.1 ψ (ℓ 1).2 ℓ c x₁ x₂ ∧
        (∀ k, x₁.repr (FundamentalGroup.map
          ⟨Set.inclusion fun _ hy => hy.1.1, continuous_inclusion fun _ hy => hy.1.1⟩ (ℓ 1)
          (c k)) = u k) ∧
        (∀ k, x₂.repr (FundamentalGroup.map
          ⟨Set.inclusion fun _ hy => hy.1.2, continuous_inclusion fun _ hy => hy.1.2⟩ (ℓ 1)
          (c k)) = v k) ∧
        IsEmbedding b ∧ (∀ p, (b p : M) ∈ puncturedSurface H₁ H₂ ψ) ∧
          MovesSlopes c (bandTwist b 1) (transvect j d 1) := by
  obtain ⟨x₀, hx₀, ψ, hψ, ℓ, c, x₁, x₂, hm, hu, hv⟩ := hw
  obtain ⟨c', x₁', x₂', hm', hc', h₁, h₂⟩ := exists_isMarking_based hm
  obtain ⟨b, hb, hbP, hmove⟩ := exists_band_puncturedSurface hs hm.1 hm.2.1 hc' j hd
  exact ⟨ψ, ℓ, c', x₁', x₂', b, hm', fun i => (h₁ i).trans (hu i), fun i => (h₂ i).trans (hv i),
    hb, hbP, hmove⟩

end ComparisonTheorems.Walker
