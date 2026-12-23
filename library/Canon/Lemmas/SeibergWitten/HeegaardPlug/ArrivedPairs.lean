/-
Pairs near a line of the plug over a part of the manifold.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugLines
import Canon.Lemmas.SeibergWitten.VortexSurface.EndPairs
import Canon.Lemmas.SeibergWitten.VortexSurface.InsidePairs

/-!
# Pairs near a line over a part of the manifold

A monopole that has moved with an exact field can be near the explicit pairs of a line of the plug
over a part of the manifold only, where the field did not move. We change the explicit pair off this
part. Then the monopole is near it everywhere, and the pair is the same near the curve of the line
and where two copies of the plug exchange their fields.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.PlugLine.pair_eq`: the pairs in the exchange.
* `SeibergWitten.HeegaardPlug.AlignedField.PlugLine.exists_isNearbyMean`: the changed pair.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField.PlugLine

variable {M : Type} {S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} {Z : StripSize g}
  {f : ℂ → ℝ} {m : M → Fin 3 → ℝ} {G G' : ExactField o} (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  (Λ : N.PlugLine s Z f G.isFrame fun y => G.vector (m y) y)
include hm1

/-- **The explicit pairs** of a line where two copies exchange their fields. -/
theorem pair_eq (j : Fin g ⊕ Fin g) {p : EuclideanSpace ℝ (Fin 3)} (hp : s.roomPart p = 1)
    (ρ t : ℝ) : (Λ.start.A ρ t (N.handle j p), Λ.start.φ ρ t (N.handle j p)) =
      N.exchangePair s f j.isLeft (m (N.handle j 0)) ρ p := by
  have h := hm1 (N.handle j 0)
  simp only [dotProduct, ← sq] at h
  rw [Λ.agreesInExchange j p hp, G.direction_vector, h, Real.sqrt_one, inv_one, one_smul]

/-- **Pairs near a line over the part `K₀`** of the manifold are near a pair that is the one of the
line over `U`, near its curve and where two copies exchange their fields. The frame may change off
the part. -/
theorem exists_isNearbyMean (hΛ : Λ.IsStill) {K₀ U : Set M}
    (hG : ∀ᶠ y in 𝓝ˢ K₀, ∀ i, G'.frame i y = G.frame i y) (hU : closure U ⊆ interior K₀)
    (hE : ∀ (j : Fin g ⊕ Fin g) (p : EuclideanSpace ℝ (Fin 3)), s.roomPart p = 1 →
      N.handle j p ∈ U) {τ τ' δ : ℝ} (hτ : τ ≤ τ') (hδ : 0 < δ) :
    ∃ K, IsClosed K ∧ K ⊆ interior K₀ ∧ ∀ᶠ ρ in atTop, ∀ {n n' : M → Fin 3 → ℝ}
      {V : M → SpinorPair} {z : MonopoleFloer.Field M},
      IsNearbyOver G.isFrame (fun y => G.vector (m y) y) n n' τ ρ (Λ.start.A ρ 0) (Λ.start.φ ρ 0)
        K₀ V z → IsSmoothField z → (∀ y ∈ K, ‖(V y).snd‖ ≤ δ * ρ) →
      ∃ (A' φ' : M → ℍ[ℝ]) (V' : M → SpinorPair), IsNearbyMean G'.frame τ' δ ρ A' φ' V' z ∧
        (∀ X : WideCurve M g, X.v = Λ.curve.v → X.σ = Λ.curve.σ → X.P = Λ.curve.P →
          X.B = Λ.curve.B → X.μ = Λ.curve.μ → X.Ω ⊆ Λ.curve.Ω ∩ univ ×ˢ U →
            X.IsNear G'.isFrame (fun y => G'.vector (m y) y) (1 / 2) f δ ρ (fun _ => A')
              fun _ => φ') ∧
        ∀ (j : Fin g ⊕ Fin g) (p : EuclideanSpace ℝ (Fin 3)), s.roomPart p = 1 →
          (A' (N.handle j p), φ' (N.handle j p)) =
            N.exchangePair s f j.isLeft (m (N.handle j 0)) ρ p := by
  obtain ⟨O, hO, hUO, hOK⟩ := normal_exists_closure_subset isClosed_closure isOpen_interior hU
  obtain ⟨χ, hχ, hχr, hχ0, hχ1⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed (𝓡 3) (n := ⊤)
    hO.isClosed_compl isClosed_closure (disjoint_compl_left_iff_subset.2 hUO)
  obtain ⟨W, hW, hKW, hWG⟩ := eventually_nhdsSet_iff_exists.1 hG
  have hS : IsSameOn G.isFrame G'.isFrame (fun y => G.vector (m y) y) (fun y => G'.vector (m y) y)
      0 0 W := ⟨hW, fun y hy k => (hWG y hy k).symm, fun y _ => by
        rw [G.direction_vector, G'.direction_vector], fun _ _ => rfl⟩
  have h0 {y : M} (hy : y ∈ O) : y ∈ W ∧ y ∈ K₀ :=
    have h := interior_subset (hOK (subset_closure hy))
    ⟨hKW h, h⟩
  have h1 {y : M} (hy : y ∈ U) : χ y = 1 := (hχ1 y).1 (subset_closure hy)
  have h2 {y : M} (hy : y ∈ U) : y ∈ O := hUO (subset_closure hy)
  refine ⟨closure O, isClosed_closure, hOK, ?_⟩
  filter_upwards [Λ.hasLine.eventually_isNear hδ, eventually_ge_atTop 1] with ρ h3 hρ n n' V z h hz
    hV
  obtain ⟨A', φ', V', h4, h5, h6, h7⟩ := h.exists_isNearbyMean hz hS hχ
    (fun y => hχr (mem_range_self y)) (fun y hy => (hχ0 y).1 fun hy' => hy (h0 hy').1) hρ hτ hδ.le
    fun y hy => hV y (subset_closure (not_not.1 fun hy' => hy ((hχ0 y).1 hy')))
  refine ⟨A', φ', V', h4, fun X e1 e2 e3 e4 e5 hX => ?_, fun j p hp => ?_⟩
  · refine h3.of_isSameOn hS ⟨e1, e2, e3, e4, e5⟩ (h5.comp contMDiff_snd) (h6.comp contMDiff_snd)
      fun p hp => ?_
    obtain ⟨h8, -, h9⟩ := hX hp
    obtain ⟨h10, h11⟩ := h7 p.2 (h0 (h2 h9)).2 (h1 h9)
    obtain ⟨h12, h13⟩ := hΛ.pair_eq ρ p.1
    exact ⟨h8, (h0 (h2 h9)).1, by rw [h10, h12], by rw [h11, h13]⟩
  · have h8 := hE j p hp
    obtain ⟨h9, h10⟩ := h7 _ (h0 (h2 h8)).2 (h1 h8)
    rw [h9, h10, Λ.pair_eq hm1 j hp]

end SeibergWitten.HeegaardPlug.AlignedField.PlugLine
