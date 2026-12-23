/-
The currents of moved solutions near the ends of a disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CurrentOffDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FollowedSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearbyLimits
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceLines

/-!
# Currents at the ends of a disc

Solutions follow a holomorphic disc. If they are moved to early or late times, the zeros of their
limits lie on the lines of a generator and on the short orbit.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_vanishesOn_end`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold MeasureTheory
open Metric MonopoleFloer Set SymmetricProductSpace Topology Uniformity
open FurtherProofs.MonopoleKnot SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff ENNReal Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {w δ₀ : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- Fine fields have large numbers `n`, large handles, and thin strips. -/
theorem holdsInBalls_of_eventually {r δ₁ : ℝ} {Q : ℕ → Prop} (hQ : ∀ᶠ n in atTop, Q n) {f : ℕ → ℝ}
    (hf : ∀ n, 0 < f n) : HoldsInBalls F w A P ν ε δ r δ₁ fun {n d H μ B} _ _ =>
      Q n ∧ 0 ≤ d ∧ H.radius 0 < B ∧ μ ∈ Ioo 0 (f n) := by
  refine ⟨0, 0, 1, one_pos, fun _ d _ _ _ _ _ hd _ _ _ => ?_⟩
  filter_upwards [hQ] with n hn
  refine .of_forall fun _ H _ _ => ?_
  filter_upwards [eventually_gt_atTop (H.radius 0)] with B hB ℓ _ κ _ k _
  refine .of_forall fun η => .of_forall fun C => ?_
  filter_upwards [Ioo_mem_nhdsGT (hf n)] with μ hμ N _ using ⟨hn, hd, hB, hμ⟩

end

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {w δ₀ : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] {J : Type*} {q : J → SymmetricProductSpace S g}
  [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]
  (hD : IsPlugDiagram a b c T) (hF : IsThinning F) (hw : 0 < w)
  (hA : IsAligning F w A P ν ε δ δ₀) {d : M → Fin 3 → ℝ}
  (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
  (hqT : ∀ j, q j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
  (ht : (F 0).HasTime)
  (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
include hD hF hw hA hd hd1 hqT ht hshort

/-- **Lines moved to the ends** of a disc: their limit currents vanish off the surfaces of the
ends. -/
theorem exists_forall_vanishesOn_end {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y : J}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) (q x) (q y) u)
    (hu' : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u) (i : Fin 2)
    (D : RegularDisc p a b (c.symm 0) (q (![x, y] i)) (q (![x, y] i)) (.const _ (q (![x, y] i))) 0)
    {κ ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 < ℓ) (C₁ : ℕ → ℝ) (C₀ : PageFunction c → ℝ) :
    ∃ ε₁ > 0, ∀ ε₀ < ε₁, (F 0).IsFine ε₀ → ∀ c₀ D₀ : ℝ,
      (∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) →
    ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ δ₁ in 𝓝[>] 0, ∃ V ∈ 𝓤 (Weight × PageFunction c → ℝ),
      HoldsInBalls F w A P ν ε δ ρ δ₁ fun {n _ _ _ _} η N =>
        ∀ (K : ℝ) (v : (y : M) → TangentSpace (𝓡 3) y) (G : Fin 2 → ExactField o) (k : Fin 2 → ℕ)
          (m : ℕ) (δ' η' : ℝ) (R : N.RigidSurface K κ ℓ C₁ η (fun ζ => stripForm u (ζ.re, ζ.im)) v
            (G 0) (G 1) (q x) (k 0) (k 1) m δ' η'), direction N.isFrame v = d →
          HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
            (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) ((k 1 : ℤ) - k 0) →
          ∀ (r : ℕ → ℝ) (z : ℕ → ℝ → MonopoleFloer.Field M),
          R.IsFollowedBy ε₀ c₀ D₀ q C₀ V u (x, k 0) (y, k 1) r z →
          ∀ (s : ℕ → ℝ) (φ : ℕ → ℕ) (x' : Fin g ⊕ Fin g → ℝ), StrictMono φ →
          Tendsto s atTop (![atBot, atTop] i) →
          (∀ j, Tendsto (fun s => R.edge j (s, 0)) (![atBot, atTop] i) (𝓝 (x' j : ℂ))) →
          ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ (U : Ultrafilter ℕ)
            (τ : ℕ → ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ)
            (Λ : PathForm M →ₗ[ℝ] ℝ), (U : Filter ℕ) ≤ atTop →
            (∀ i, IsZeroForm N.isFrame v (fun t => R.perturbation (r (φ (ψ i))) (t + s (ψ i)))
              (fun t => z (φ (ψ i)) (t + s (ψ i))) (τ i)) →
            TendsToCurrent N.frame (fun _ => (G i).field) U τ Λ →
            IsPositiveCurrent N.frame (fun _ => (G i).field) Λ →
              VanishesOn (fun _ => (G i).field) Λ (N.surface (fun _ => q (![x, y] i))
                (fun j => (N.guide j fun _ => x' j).curve) ∪
                  {p | k i ≠ 0 ∧ ∃ t, (F n).short (t, 0) = p.2})ᶜ := by
  obtain ⟨ε₁, hε₁, hlim⟩ := exists_forall_exists_limit hD hF hA hd hd1 hqT hshort hu hu' C₀
  refine ⟨ε₁, hε₁, fun ε₀ hε₀ hfine c₀ D₀ hc₀ => ?_⟩
  filter_upwards [exists_forall_vanishesOn_compl_still hD hF ht hw hA D (C₁ 0) hu] with ρ hS
  filter_upwards [hS] with δ₁ ⟨O, hO, ε', hε', s₁, hs₁, Z, hZ, hZF, hZu, hS⟩
  have hδ₀ := hA.pos
  obtain ⟨s₂, hs₂, hlim⟩ := hlim O hO (min ε' δ₀) ⟨lt_min hε' hδ₀, min_le_right _ _⟩
  obtain ⟨s₀, hs₀, hs₀1, hs₀2⟩ : ∃ s₀ > 0, s₀ < s₁ ∧ s₀ < s₂ :=
    ⟨min s₁ s₂ / 2, half_pos (lt_min hs₁ hs₂), (half_lt_self (lt_min hs₁ hs₂)).trans_le
      (min_le_left _ _), (half_lt_self (lt_min hs₁ hs₂)).trans_le (min_le_right _ _)⟩
  obtain ⟨V, hV, hlim⟩ := hlim s₀ ⟨hs₀, hs₀2⟩ Z hZ hZF hZu ε₀ hε₀ hfine c₀ D₀ hc₀
  have hprod : ∀ᶠ n in atTop, ∀ q ∈ (F 0).page.source, q.2 ∈ Ioo (1 + ε n) (2 - ε n) →
      (F 0).page q ∉ A n := hA.eventually_isProductAt.mono fun n h q hq hq2 => (h q hq hq2).1
  refine ⟨V, hV, ((hS s₀ ⟨hs₀, hs₀1⟩).and (holdsInBalls_of_eventually (hlim.and
    ((hA.toIsShrinking.eventually_disjoint_inner hF hD hshort hprod).and
      (hA.tendsto.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num))))
    (f := fun _ => min ℓ 1) fun _ => lt_min hℓ one_pos)).mono ?_⟩
  rintro n d' H μ B' η N - ⟨hS, ⟨hlim, hdis, hεn⟩, hd', hB', hμ⟩
  intro K v G k m δ' η' R hdir hk r z hz s φ x' hφ hs hx'
  have hμ1 := lt_min_iff.1 hμ.2
  obtain ⟨E, Q, hQ, rfl, hQp⟩ := hz.exists_followDisc
  obtain ⟨ψ, hψ, h⟩ := hlim k (fun _ => E) (fun _ => Q) hk (fun _ => hdir ▸ hQ) φ hφ s i _
    (.inr ⟨hs, rfl⟩)
  obtain ⟨h1, N', B₁, E', U', hL, hU, hZ', hp⟩ := h 0
  obtain ⟨hxP, hstill⟩ := R.isStill_of_tendsto (x := fun i => q (![x, y] i)) hu hA.pos
    (fun j => ⟨hA.isCollar j, hA.isSqueeze j⟩) hκ ⟨hμ.1, hμ1.1⟩ ⟨hA.pos_left n, hεn⟩
    (hA.pos_right n) hd' hx'
  have hε'' {z : ℂ} (hz : |z.im| < min ε' δ₀) : |z.im| < ε' := hz.trans_le (min_le_left _ _)
  refine ⟨ψ, hψ, fun U τ Λ hU' hτ hΛ hΛp => ?_⟩
  refine (hS x' (G i) hxP hstill _ _ _ N' B₁ E' U' hdis.subset_compl_right h1 hL
    (fun ζ hζ => ⟨(hU ζ hζ).1, (hU ζ hζ).2.1,
      fun h => image_mono (pi_mono fun j _ => image_mono fun _ => hε'') ((hU ζ hζ).2.2.1 h),
      fun h => image_mono (pi_mono fun j _ => image_mono fun _ => hε'') ((hU ζ hζ).2.2.2 h)⟩)
    U τ Λ inferInstance hU' ?_ hΛ hΛp hZ' {p | k i ≠ 0 ∧ ∃ t, (F n).short (t, 0) = p.2}
    (fun p ⟨_, t, ht⟩ ⟨h, t', _, hw⟩ => exp_ne_zero _
      (hw.symm.trans (((F n).winding_eq_zero_iff _).2 ⟨t, ht.symm⟩)))
    fun p hp' hpU hpZ => hp p hp' hpU fun h t ht => hpZ ⟨h, t, ht⟩).2
  exact R.eventually_eq_form (hA.isClosed n) hB' hμ.1 (hdir ▸ hd) (hdir ▸ hd1)
    (Q := (Q.comp (hφ.comp hψ)).shift (s ∘ ψ)) hQ.direction_eq h1
    (z := fun i t => z (φ (ψ i)) (t + s (ψ i)))
    (fun i => funext fun t => congrFun (hQp (φ (ψ i))) (t + s (ψ i))) (s := s ∘ ψ) hτ hU'

end SeibergWitten.HeegaardPlug
