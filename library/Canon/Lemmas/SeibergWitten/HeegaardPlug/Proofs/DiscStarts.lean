/-
The exact lines near the surfaces of holomorphic discs, for all fine fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineSizes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NarrowStart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SurfaceEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StartReferences

/-!
# The lines near the surfaces of discs

There are exact lines near the surface of a holomorphic disc of a Heegaard diagram, with or without
a page outside the plug. They lead from a monopole near a generator to another one, and their zeros
follow the disc. This holds for all fine fields.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_exists_isDiscStart`
-/

open Filter FloerAnalysis HeegaardFloer Manifold Metric MonopoleFloer Set SymmetricProductSpace
open FurtherProofs.MonopoleKnot Topology
open SeibergWitten.MovingPath (scaledPath)
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [ConnectedSpace S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)}
  {T L w δ₀ : ℝ} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **Lines near the surfaces of discs**: for all fine fields they follow the disc, and they lead
from a reference to another one. The degrees of these differ by the number of the clocks. -/
theorem exists_holds_exists_isDiscStart (hg : 0 < g) (hD : IsPlugDiagram a b c T)
    (hF : IsThinning F) (ht : (F 0).HasTime)
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) (hw : 0 < w)
    (hA : IsAligning F w A P ν ε δ δ₀) {m : M → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) {ε₁ : ℝ}
    (hε₁ : (F 0).IsFine ε₁) {J : Type*} {q : J → SymmetricProductSpace S g}
    (hq : ∀ j, q j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) :
    ∃ δ₁ η₁ : ℝ, 0 < δ₁ ∧ 0 < η₁ ∧
      ∀ {x y : J} {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)},
      IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) (q x) (q y) f →
      IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) f →
      HasExponentialEnds 𝓘(ℝ, Fin g → ℂ) f (q x) (q y) →
      ∀ {κ ℓ : ℝ}, 0 < κ → 0 < ℓ → ∀ {x' y' : Fin g ⊕ Fin g → ℝ},
      (∀ j, P j (x' j) ∈ points (q x)) → (∀ j, P j (y' j) ∈ points (q y)) → ∀ C : ℕ → ℝ,
      HoldsForFineFields F w A P ν ε δ fun {n _ _ μ _} η N =>
        ∀ {K : ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k l i : ℕ}
          {σ₀ : Option ℂ}, N.RigidSurface K κ ℓ C η (fun ζ => stripForm f (ζ.re, ζ.im)) u G₁ G₂
            (q x) k l i δ₁ η₁ σ₀ → k < T → l < T →
          ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M)) →
          (∀ y, u y ≠ 0) → direction N.isFrame u = m → N.IsStill η x' G₁ → N.IsStill η y' G₂ →
          ∀ {Q : DataPath M} {G₀ : ExactField o}, IsFieldPath Q G₀ → G₀.frame = N.frame →
          Q.direction = m → ∀ {v v' : J → M → Fin 3 → ℝ}, v x = G₁.field → v' y = G₂.field →
          ∃ z : ℝ → ℝ → MonopoleFloer.Field M,
            IsDiscStart (F n) m (q x) (q y) (squeezedDisc (ε n - μ) f) z ∧
            ∀ᶠ r in atTop, ∃ z₀ z₁ p, TendstoUniformly (fun t => (z r t).2) z₀.2 atBot ∧
              TendstoUniformly (fun t => (z r t).2) z₁.2 atTop ∧
              (F n).IsReference Q q v ε₁ r (q x, k) z₀ p ∧
              (F n).IsReference Q q v' ε₁ r (q y, l) z₁ (p - i) := by
  obtain ⟨δ₁, η₁, hδ₁, hη₁, hlines⟩ := exists_areLines (o := o) (ι := ι) (L := L) hD hg
  refine ⟨δ₁, η₁, hδ₁, hη₁, fun {x y f} hf hf' hfe {κ ℓ} hκ hℓ {x' y'} hx' hy' C =>
    ((hA.holds_sizes hF hD hwind one_pos).and ((hA.holds_hasEnds hF hD ht hv hw hf hfe hκ hℓ hx' hy'
      hm hm1).and (holds_isDiscStart hD hF hwind hA hm hm1 hf hf' hε₁ hκ hℓ C))).mono
        fun {n d H μ B} η N _ h => ?_⟩
  obtain ⟨⟨hd, hB, hμ, -⟩, hends, hstart⟩ := h
  intro K u G₁ G₂ k l i σ₀ R hk hl hus hu0 hdir hG₁ hG₂ Q G₀ hQ hG₀ hQm v v' hv₁ hv₂
  have hcore : H.core < B := by
    linarith [H.le_radius 0 le_rfl, H.strictMono_radius.monotone (by linarith : 0 ≤ d + 1)]
  obtain ⟨E₁, h1, h2, h3, h4⟩ := hends R hdir hG₁ hG₂ 0
  obtain ⟨E₂, h5, h6, h7, h8⟩ := hends R hdir hG₁ hG₂ 1
  obtain ⟨x₁, x₂, z, hz⟩ := hlines R le_rfl le_rfl hw hμ.1 hcore hu0 hus ((hF.isFine_iff n).2 hε₁)
    (G₁' := E₁) (G₂' := E₂) ⟨h1, h2⟩ ⟨h5, h6⟩ (by
      rintro p (rfl | rfl)
      exacts [⟨h3, hq x, h4⟩, ⟨h7, hq y, h8⟩])
  exact ⟨_, hstart _ _ _ _ _ _ _ _ _ _ R hdir hl _ _ _ hz, hz.eventually_isReference hQ hG₀
    (hdir.trans hQm.symm) (fun y => by rw [hQm, hm1]) hk hl hv₁ hv₂⟩

end SeibergWitten.HeegaardPlug
