/-
The energy of lines that follow a disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearbyLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SequenceEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceLines

/-!
# The energy of lines that follow a disc

We consider solutions for larger and larger multiples of motions within a moving field. They follow
a disc, perhaps at other times than the field. Over some closed pages their masses are bounded, and
elsewhere a function grows along the field. So their energies in unit intervals of time are at most
a multiple of the strength of the field.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.IsFollowedBy.mono`: lines that follow a disc
  closely follow it less closely.
* `SeibergWitten.HeegaardPlug.exists_forall_integral_energyDensity_le`: their energy.
-/

open Filter HeegaardFloer Manifold MeasureTheory MonopoleFloer Metric FurtherProofs.MonopoleKnot
open Set Uniformity
open SeibergWitten.MovingPath (scaledPath)
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] {J : Type*} {q : J → SymmetricProductSpace S g}

section

variable {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set M} {ε c₀ D : ℝ}
  {C : PageFunction c → ℝ}
  {V V' : Set ((Weight × PageFunction c → ℝ) × (Weight × PageFunction c → ℝ))}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {x y : J × ℕ}

/-- Lines along a rigid surface that follow a disc closely follow it less closely. -/
theorem AlignedField.RigidSurface.IsFollowedBy.mono {w d : ℝ} {H : Handle w d}
    {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε' δ μ B : ℝ}
    {N : AlignedField F A H P ν ε' δ μ B} {K κ ℓ η δ₁ η₁ : ℝ} {C₁ : ℕ → ℝ}
    {f : ℂ → SymmetricProductSpace S g} {v : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o}
    {p : SymmetricProductSpace S g} {k m n : ℕ}
    {R : N.RigidSurface K κ ℓ C₁ η f v G₁ G₂ p k m n δ₁ η₁} {r : ℕ → ℝ}
    {z : ℕ → ℝ → MonopoleFloer.Field M} (h : R.IsFollowedBy ε c₀ D q C V u x y r z)
    (hV : V ⊆ V') : R.IsFollowedBy ε c₀ D q C V' u x y r z := by
  obtain ⟨E, Q, hQ, h1⟩ := h.exists_followDisc
  exact ⟨⟨E, Q, hQ.mono hV, h1⟩, h.isFlowOn, h.integral_le⟩

end

variable [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {w δ₀ : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **The energy of lines that follow a disc** in unit intervals of time is at most a multiple of
the strength. The lines may follow it after their times are moved. -/
theorem exists_forall_integral_energyDensity_le (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hw : 0 < w) (hA : IsAligning F w A P ν ε δ δ₀) {d : M → Fin 3 → ℝ}
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (hqT : ∀ j, q j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (ht : (F 0).HasTime) (hpos : ∀ x, (F 0).field x ≠ 0 → 0 < (F 0).density x)
    (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) {x y : J}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) (q x) (q y) u)
    (hu' : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u) (C₀ : PageFunction c → ℝ) :
    ∃ ε₁ > 0, ∀ ε₀ < ε₁, (F 0).IsFine ε₀ → ∀ c₀ D₀ : ℝ,
      (∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) →
    ∃ V ∈ 𝓤 (Weight × PageFunction c → ℝ),
      HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} _ N =>
        ∀ ⦃e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y⦄
          (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) ⦃K : Set M⦄
          ⦃G : ℝ → ExactField o⦄ ⦃v : (y : M) → TangentSpace (𝓡 3) y⦄,
          N.RunsForward e K G → direction he v = d →
          ∀ k₀ k₁ : ℕ, HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
            (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) ((k₁ : ℤ) - k₀) →
          ∀ E Q, (F n).FollowDisc (A n) d ε₀ c₀ D₀ E q C₀ V u (x, k₀) (y, k₁) Q →
          ∀ (z : ℕ → ℝ → MonopoleFloer.Field M) (s : ℕ → ℝ) (G' : ℕ → ℝ → M → Fin 3 → ℝ) (D : ℝ),
          (∀ i, IsMeanField e D G (G' i)) →
          (∀ i, Q.path i = scaledPath (Q.strength i) fun t => z i (t + s i)) →
          (∀ i, IsFlowOn he v (fun t _ => (Q.strength i • G' i t, 0)) univ (z i)) →
          (∀ i a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 (z i) t) ^ 2 ≤
            D₀ * Q.strength i) →
          ∃ C : ℝ, ∀ᶠ i in atTop, ∀ t, ∫ p in Icc t (t + 1) ×ˢ univ, MovingPath.energyDensity he v
            (fun t => Q.strength i • G' i t) (z i) p.1 p.2 ∂(volume.prod (frameVolume e)) ≤
              C * Q.strength i := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_followDisc hD hF hA.toIsShrinking hd hd1 hqT hu hu' C₀
    (δ := ε) (hA.eventually_isProductAt.mono fun n h => ⟨hA.pos_left n, fun q hq hq2 =>
      (h q hq hq2).1⟩)
  obtain ⟨s₁, hs₁, h1⟩ := h1 1 ⟨one_pos, le_rfl⟩ univ (fun _ => univ_mem) (fun _ => univ)
    fun _ => ⟨isOpen_univ, subset_univ _⟩
  refine ⟨ε₁, hε₁, fun ε₀ h0 hfine c₀ D₀ hc => ?_⟩
  obtain ⟨V, hV, R₀, h1⟩ := h1 (s₁ / 2) ⟨half_pos hs₁, half_lt_self hs₁⟩ ∅ isCompact_empty
    (empty_subset _) (empty_disjoint _) ε₀ h0 hfine c₀ D₀ hc
  have hp : HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} _ _ =>
      (∀ (k : Fin 2 → ℕ) E Q, HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
        (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) ((k 1 : ℤ) - k 0) →
        (F n).FollowDisc (A n) d ε₀ c₀ D₀ E q C₀ V u (x, k 0) (y, k 1) Q → ∀ᶠ i in atTop, ∀ t,
          (t < -R₀ → IsNearLabel Q (F 0) ε₀ (q x) (k 0) i t) ∧
          (R₀ < t → IsNearLabel Q (F 0) ε₀ (q y) (k 1) i t)) ∧
      Disjoint (A n) ((F n).inner (ε n)) := by
    refine .of_isFlat ⟨0, 0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ => ?_⟩
    filter_upwards [h1, hA.eventually_disjoint_inner hF hD hshort
      (hA.eventually_isProductAt.mono fun n h q hq hq2 => (h q hq hq2).1)] with n h1 h2
    exact .of_forall fun _ _ _ _ => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ _ _ =>
      ⟨fun k E Q hk hQ => (h1 k E Q hk hQ).2.2, h2⟩
  refine ⟨V, hV, (hp.and (hF.exists_eventually_integral_energyDensity_le_of_runsForward hD hw hA ht
    hpos hshort)).mono fun {n _ _ _ _} _ N _ ⟨⟨h2, hdis⟩, henergy⟩ => ?_⟩
  intro e he K G v hG hv k₀ k₁ hk E Q hQ z s G' D hG' hQz hz hzE
  have hQz' : ∀ i t, (Q.path i t).2 = (√(Q.strength i))⁻¹ • (z i (t + s i)).2 := fun i t =>
    (congrArg (fun p : ℝ → MonopoleFloer.Field M => (p t).2) (hQz i) :)
  exact henergy he hG (by rwa [hv]) (by rwa [hv]) hQ.field_eq (hQ.eventually_isPathOn_inner
    (hA.isClosed n) ((hA.handles_subset n).trans interior_subset) hdis) ((hF.isFine_iff n).2 hfine)
      (hqT x) (hqT y) ((h2 ![k₀, k₁] E Q hk hQ).mono fun i hi t => ⟨fun h =>
        (hF.isNearLabel_iff n).2 ((hi t).1 h), fun h => (hF.isNearLabel_iff n).2 ((hi t).2 h)⟩)
          hG' hQz' hz hzE

end SeibergWitten.HeegaardPlug
