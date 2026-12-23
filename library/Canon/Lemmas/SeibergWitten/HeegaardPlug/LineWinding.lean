/-
The spinors of the lines of a generator and a page turn once about this page.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.AtlasFunctions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineSequences
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineSizes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PassedWinding
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceEnd
import Canon.Lemmas.SeibergWitten.VortexSurface.PassageLine
import Canon.Lemmas.SeibergWitten.VortexSurface.ReversedLine

/-!
# The lines of a generator and a page turn once

A still field leads the lines of a generator of a Heegaard diagram to the handles of a plug. For
large multiples of it there are solutions near these lines and a page outside the plug. Each
component of their spinors turns once along small circles about the page. This holds for all fine
fields, and for the solutions read backwards, too.

## Main results

* `SeibergWitten.HeegaardPlug.IsAligning.holds_isPassed`: the solutions pass the page.
* `SeibergWitten.HeegaardPlug.IsAligning.holds_hasWinding`: the components turn once.
* `FurtherProofs.MonopoleKnot.SliceDatum.hasWinding_component_gaugeField`: gauge transformations.
* `SeibergWitten.VortexSurface.hasWinding_component_reverseField`: paths read backwards.
-/

open Complex Filter HeegaardFloer Manifold Set SymmetricProductSpace Topology
open EmbeddedContact.Ends (HasWinding)
open SeibergWitten.LargeField (alphaPart)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

/-- **Gauge transformations** do not change how often a component of a spinor turns along a curve
that bounds a disc. -/
theorem FurtherProofs.MonopoleKnot.SliceDatum.hasWinding_component_gaugeField (D : SliceDatum)
    {γ : D.Slice → ℂ} (hγ : γ ∈ MonopoleFloer.gaugeGroup D.Slice) {y : ℂ → D.Slice}
    (hy : Continuous y) {ρ : ℝ} (hρ : 0 ≤ ρ) {φ : MonopoleFloer.Field D.Slice} {ψ : ℍ[ℝ]} {k : ℤ}
    (h : HasWinding (fun t => D.component ψ φ (y (ρ * exp (2 * Real.pi * t * I)))) 1 k) :
    HasWinding (fun t => D.component ψ (MonopoleFloer.gaugeField D.isLocalFrameOn D.field γ φ)
      (y (ρ * exp (2 * Real.pi * t * I)))) 1 k := by
  have h1 := (EmbeddedContact.Ends.hasWinding_circle hρ (hγ.1.continuous.comp hy).continuousOn
    fun z _ => norm_ne_zero_iff.1 ((hγ.2 (y z)).trans_ne one_ne_zero)).mul h
  rw [zero_add] at h1
  convert h1 using 2 with t
  exact spinorInner_spinorSMul (SeibergWitten.direction_sq_add_sq_add_sq D.isLocalFrameOn D.field
    (D.field_ne_zero _)) _ _ _

namespace SeibergWitten.VortexSurface

open MonopoleFloer FurtherProofs.MonopoleKnot

/-- **Components of paths read backwards** turn as often as those of the paths, in all gauges. -/
theorem hasWinding_component_reverseField {D : SliceDatum}
    {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : D.Slice) → TangentSpace (𝓡 3) y} (ho : AreOpposite e D.frame u D.field 0 0)
    {γ : D.Slice → ℂ} (hγ : γ ∈ gaugeGroup D.Slice) {y : ℂ → D.Slice} (hy : Continuous y) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {z : ℝ → MonopoleFloer.Field D.Slice} {ψ : ℍ[ℝ]} {k : ℤ}
    (h : HasWinding (fun t => spinorInner (direction he u (y (ρ * exp (2 * Real.pi * t * I))))
      ((z 0).2 (y (ρ * exp (2 * Real.pi * t * I)))) ψ) 1 k) :
    HasWinding (fun t => D.component ψ (gaugeField D.isLocalFrameOn D.field γ (reverseField z 0))
      (y (ρ * exp (2 * Real.pi * t * I)))) 1 k := by
  refine D.hasWinding_component_gaugeField hγ hy hρ ?_
  convert h using 2 with t
  rw [SliceDatum.component, ho.direction he D.isLocalFrameOn, reverseField, neg_zero]
  rfl

end SeibergWitten.VortexSurface

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L w δ₀ : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- A disc across the pages belongs to all members of a thinning sequence. -/
theorem IsThinning.exists_pageDisc (hF : IsThinning F) (X : (F 0).PageDisc) (n : ℕ) :
    ∃ X' : (F n).PageDisc, X'.time = X.time ∧ X'.point = X.point ∧ X'.radius = X.radius := by
  have h (σ : ℂ) : (F n).planeMap σ = (F 0).planeMap σ := funext fun q => by
    rw [PlugField.planeMap_eq, PlugField.planeMap_eq, hF.back_eq, hF.backHeight_eq]
  exact ⟨{ X with
    fderiv_ne_zero := hF.backHeight_eq n ▸ X.fderiv_ne_zero
    planeMap_eq := fun hz => h X.time ▸ X.planeMap_eq hz }, rfl, rfl, rfl⟩

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S]
  [CompactSpace S]

section

variable (hA : IsAligning F w A P ν ε δ δ₀) (hF : IsThinning F) (hD : IsPlugDiagram a b c T)
  (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  {x : SymmetricProductSpace S g} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {k : ℕ}
  (hk : (k + 1 : ℕ) < T) {κ ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 < ℓ) {m : M → Fin 3 → ℝ}
  (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) {ε₀ : ℝ}
  (hε₀ : (F 0).IsFine ε₀) (D₀ R₀ : ℝ) {X : (F 0).PageDisc} {O : Set (ℝ × M)} (Z : X.Clocks O)
include hA hF hD hshort hx hk hκ hℓ hm hm1 hε₀

/-- **The lines of a generator and a page** pass this page, when they lead from the generator to the
same one with one point more of the short orbit. -/
theorem IsAligning.holds_isPassed : HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N =>
    ∀ {K : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G : ExactField o} {δ₁ η₁ : ℝ}
      {R : N.RigidSurface K κ ℓ C η (fun _ => x) u G G x k (k + 1) 2 δ₁ η₁ (some X.time)}
      {x' : Fin g ⊕ Fin g → ℝ},
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M)) → direction N.isFrame u = m →
      δ₁ ≤ 1 / 10 → R.IsPage x' Z → R.HasEnds x → N.IsStill η x' G →
      ∀ {x₁ x₂ z}, R.AreLines x ε₀ x₁ x₂ z →
        (F n).IsPassed N.isFrame u G.field (ε n) ε₀ D₀ R₀ x k X.time z := by
  have hT := hD.lt
  have hthin : HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} _ _ => (F n).IsThin :=
    .of_eventually ((hF.eventually_isThin hT).mono fun n hn _ => hn)
  refine ((hA.holds_sizes hF hD hshort (show (0 : ℝ) < 1 / 4 by norm_num)).and hthin).mono ?_
  rintro n d H μ B η N - ⟨⟨hd, hB, hμ, hε, hH, hFA, hAt, hAi⟩, hFn⟩ K C u G δ₁ η₁ R x' hu rfl hδ₁ hR
    hends hG x₁ x₂ z hz
  have hB0 : H.radius 0 < B := by
    linarith [H.strictMono_radius.monotone (show (0 : ℝ) ≤ d + 1 by linarith)]
  have hGF (y : M) (hy : y ∉ A n) : G.field y = (F n).field y ∧
      ∀ k, N.frame k y = (F n).frame k y := by
    refine ⟨?_, N.frame_eq y hy⟩
    rw [← (N.field_eq_of_notMem (hA.isClosed n) hB0 hy).1,
      ← (R.isGuided.eventually_field_eq_of_notMem hμ.1 hy).self_of_nhds 0, hR.field_eq]
  have hu0 (y : M) : u y ≠ 0 := fun h => by
    simpa [direction, h] using hm1 y
  have hfine := (hF.isFine_iff n).2 hε₀
  have hFA' : (F n).handles ⊆ A n := (hA.handles_subset n).trans interior_subset
  have hshort' : ∀ y ∈ (F n).short.image (F n).short.radius, ‖(F n).winding y‖ < 1 / 2 := by
    rwa [(hF.short_eq n).1, show (F n).short.image (F 0).short.radius = _ from
      image_congr fun p _ => (hF.short_eq n).2 p, hF.winding_eq n]
  -- the middle of the disc
  obtain ⟨X', hX't, hX'p, -⟩ := hF.exists_pageDisc X n
  have hXt : X'.time.im ∈ Ioo (5 / 2) (T + 1 / 2) := by
    rw [X'.im_time]
    constructor <;> linarith
  have hp : ((0 : ℝ), X'.point 0) ∈ (F n).plane X'.time := by
    rw [PlugField.plane_eq_range hT hXt, ← X'.planeMap_eq (by simpa using X'.radius_pos.le)]
    exact ⟨_, ((F n).planeMap_zero _).symm⟩
  have hpA : X'.point 0 ∉ A n := (F n).notMem_of_mem_slice (by linarith) hAt hXt
    (PlugField.mem_slice_of_mem_plane hp)
  -- there are zeros near it
  have hxy : ∃ R : ℝ, ∀ ζ : ℂ, ζ.re ∈ Icc (ε n) (1 - ε n) →
      ∀ p ∈ points (narrowDisc (ε n) μ (fun _ => x) ζ),
        p ∈ c.symm '' Metric.closedBall 0 1 → |ζ.im| ≤ R :=
    ⟨0, fun ζ _ p hp hpc => absurd (image_mono (Metric.closedBall_subset_closedBall one_le_two) hpc)
      (hD.notMem_image_closedBall hx.1 hp)⟩
  have halpha (v n : Fin 3 → ℝ) (r : ℝ) (φ : ℍ[ℝ]) :
      alphaPart v n (r • φ) = r • alphaPart v n φ := by
    simp [alphaPart, smul_sub, smul_comm r]
  obtain ⟨G₁, -, -, ⟨_, _, hG₁⟩, hs₁⟩ := hends 0
  obtain ⟨G₂, -, -, ⟨_, _, hG₂⟩, hs₂⟩ := hends 1
  have hzero {U : Set (ℝ × M)} (hU : U ∈ 𝓝 ((0 : ℝ), X'.point 0)) :=
    hz.eventually_exists_alphaPart_eq_zero hδ₁ hu hu0 hD (hA.isClosed n) hFA hκ hℓ hμ.1 hd
      ⟨hA.pos_left n, by linarith⟩ hB hH hshort' hxy (by rintro y (rfl | rfl) <;> exact hx)
      hG₁ hG₂ hfine hR.isRigidSurface hs₁ hs₂ (hX't ▸ hp) hpA hU
  exact PlugField.isPassed hFn hD hfine hx hk (hA.isClosed n) hFA' ⟨hA.pos_left n, by linarith⟩ hAi
    (fun q hq hq' => (hFA q hq hq').2) N.isFrame hG.frame_eq.symm hGF hm hm1 (hX't ▸ hXt)
    (hX't ▸ hp) fun U hU => (hzero hU).mono fun r ⟨q, hq, h⟩ => ⟨q, hq, by simp [halpha, h]⟩

/-- **The lines of a generator and a page** turn once about this page, when they lead from the
generator to the same one with one point more of the short orbit. -/
theorem IsAligning.holds_hasWinding :
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N =>
      ∀ {K : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G : ExactField o} {δ₁ η₁ : ℝ}
        {R : N.RigidSurface K κ ℓ C η (fun _ => x) u G G x k (k + 1) 2 δ₁ η₁ (some X.time)}
        {x' : Fin g ⊕ Fin g → ℝ},
        ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
          (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M)) → direction N.isFrame u = m →
        δ₁ ≤ 1 / 10 → R.IsPage x' Z → R.HasEnds x → N.IsStill η x' G →
        ∀ {x₁ x₂ z}, R.AreLines x ε₀ x₁ x₂ z → ∀ {ρ : ℝ}, ρ ∈ Ioo 0 (1 / 2) → ρ ≤ X.radius →
        ∀ {ψ : ℍ[ℝ]}, (∀ c, ‖c‖ ≤ ρ → alphaPart ((F n).field (X.point c)) (m (X.point c)) ψ ≠ 0) →
        ∀ᶠ r in atTop, (F n).IsPageLine N.isFrame u G.field ε₀ D₀ R₀ r x k (z r) →
          HasWinding (fun t => spinorInner (m (X.point (ρ * exp (2 * Real.pi * t * I))))
            ((z r 0).2 (X.point (ρ * exp (2 * Real.pi * t * I)))) ψ) 1 1 := by
  refine (hA.holds_isPassed hF hD hshort hx hk hκ hℓ hm hm1 hε₀ D₀ R₀ Z).mono ?_
  rintro n d H μ B η N - h K C u G δ₁ η₁ R x' hu rfl hδ₁ hR hends hG x₁ x₂ z hz ρ hρ hρX ψ hψ
  obtain ⟨X', hX't, hX'p, hX'r⟩ := hF.exists_pageDisc X n
  have h1 := (hX't ▸ h hu rfl hδ₁ hR hends hG hz :
    (F n).IsPassed N.isFrame u G.field (ε n) ε₀ D₀ R₀ x k X'.time z).eventually_hasWinding hD.lt hρ
      (hX'r ▸ hρX) (hX'p ▸ hψ)
  rwa [hX'p] at h1

end

end SeibergWitten.HeegaardPlug
