/-
The lines of a generator and a page outside the plug, for all fine fields.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.TurnedDisc
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorUnique
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageSolutions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.LabelClass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.RegularDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SurfaceEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniformPage

/-!
# Rigid pages of a generic diagram

The constant discs of a generic Heegaard diagram are regular. So for all fine fields the lines of a
generator and a page outside the plug are a rigid surface, and near it there are solutions of the
Seiberg-Witten equations.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_exists_isPage`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold Metric Set
open FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface SymmetricProductSpace Topology
open scoped ContDiff ENNReal Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}

/-- **The lines of a generator and a page** outside the plug are a rigid surface for all fine
fields, and near it there are solutions. The field does not move. -/
theorem exists_holds_exists_isPage (hE : IsGenericDiagram E)
    (hD : IsPlugDiagram E.upper E.lower c T) (hz : c.symm 0 = E.basepoint)
    {thin : ℕ → Set (E.Surface × ℝ)}
    {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
    (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody) (ht : (F 0).HasTime)
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    {w : ℝ} (hw : 0 < w) {A : ℕ → Set Y}
    {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
    {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
    (hA : IsAligning F w A P ν ε δ δ₀) {x : E.spinGenerators s}
    {x' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ} (hx' : ∀ j, P j (x' j) ∈ points x.1.1)
    (X : (F 0).PageDisc) {δ₂ : ℝ} (hδ₂ : 0 < δ₂) :
    ∃ O ∈ 𝓝 ((0 : ℝ), X.point 0), ∀ Z : X.Clocks O, ∃ (δ₁ η₁ κ ℓ : ℝ) (C : ℕ → ℝ)
      (K : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ), δ₁ ≤ δ₂ ∧ η₁ ≤ δ₂ ∧ 0 < κ ∧ 0 < ℓ ∧
      HoldsForFineFields F w A P ν ε δ fun {n d H _ _} η N => ∀ (G G₀ : ExactField (-o)) Q,
        N.IsStill η x' G → G₀.frame = N.frame → IsFieldPath Q G₀ → N.IsFitting Q.direction →
        Q.direction = m → (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
        ∀ k : ℕ, (k + 1 : ℕ) < T →
          ∃ R : N.RigidSurface (K d H.stretch H.radius) κ ℓ C η (fun _ => x.1.1)
            (fun y => N.vector (m y) y) G G x.1.1 k (k + 1) 2 δ₁ η₁ (some X.time),
              R.IsPage x' Z ∧ R.HasEnds x.1.1 ∧
                ∀ ε₁, (F n).IsFine ε₁ → ∃ x₁ x₂ z, R.AreLines x.1.1 ε₁ x₁ x₂ z := by
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have hT := hD.lt
  have hx : x.1.1 ∈ torus (range ∘ E.upper) ∩ torus (range ∘ E.lower) := ⟨x.1.2.2, x.1.2.1⟩
  obtain ⟨δ₁, η₁, hδ₁, hη₁, hlines⟩ := exists_areLines (o := -o) (ι := E.inclusion) (L := L) hD
    (by simpa using hE.genus_pos)
  -- the surface of the generator and the page
  have hp : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨D⟩ := hE.nonempty_regularDisc_const (p := 3) (by norm_num) (by norm_num) x.1.2
  obtain ⟨D⟩ := D.nonempty_halfTurn
  rw [show Duality.halfTurn (.const (closedBall (0 : ℂ) 1) x.1.1) = .const _ x.1.1 from rfl,
    ← hz] at D
  obtain ⟨O, hO, h⟩ := exists_uniformPage hD hF hcl hv hwind hA hw D hx' (δ₁ := min δ₁ δ₂)
    (η₁ := min η₁ δ₂) (lt_min hδ₁ hδ₂) (lt_min hη₁ hδ₂) (σ₀ := X.time)
    (by rw [X.im_time]; constructor <;> linarith) (X.place 0)
  have h0 : ((0 : ℝ), X.point 0) = (F 0).backMap (2 + I * X.time, X.place 0) := by
    rw [← (F 0).planeMap_zero, ← X.planeMap_eq (z := 0) (by simpa using X.radius_pos.le), zero_re]
  refine ⟨O, h0 ▸ hO, fun Z => ?_⟩
  obtain ⟨κ, ℓ, C, K, hκ, hℓ, hsurf⟩ := h (b₀ := fun i => (Z.weight i.castSucc).1)
    (f := fun i => Z.factor i.castSucc) (fun i => ⟨(Z.weight i.castSucc).2.1,
      (Z.weight i.castSucc).2.2, Z.contMDiff_factor _, Z.prod_subset _, Z.isPlaneTest _⟩)
    Z.contMDiff_primitive Z.linearIndependent
  have hends :=
    hA.holds_hasEnds hF hD ht hv hw D.isWhitneyDisk D.hasExponentialEnds hκ hℓ hx' hx' hm hm1
  rw [show (fun ζ : ℂ => stripForm (.const (closedBall (0 : ℂ) 1) x.1.1) (ζ.re, ζ.im)) =
    fun _ => x.1.1 from funext fun ζ => by simp [stripForm, diskExtension]] at hends
  refine ⟨min δ₁ δ₂, min η₁ δ₂, κ, ℓ, C, K, min_le_right _ _, min_le_right _ _, hκ, hℓ, ?_⟩
  refine ((hsurf.exists_scale.and hends).and (hA.holds_exists_page_eq hF hD hw hx hx')).mono
    fun {n d H μ B} η N _ h G G₀ Q hG hG₀ hQ hfit hQm hs => ?_
  obtain ⟨⟨⟨_, hsurf⟩, hends⟩, hd, hμ, hB, -⟩ := h
  -- the spin-c structure
  let u (y : Y) : TangentSpace (𝓡 3) y := N.vector (m y) y
  have hus := N.contMDiff_vector_comp hm
  have hu0 := N.vector_ne_zero hm1
  have hdir : direction N.isFrame u = m := ExactField.direction_eq hm1
  intro k hk
  obtain ⟨R, h1, h2, h3, h4, h5, -⟩ := hsurf hus hu0 (by rwa [hdir, ← hQm])
    (hz ▸ hQ.isGeneratorSpinClass hs x.2 _ (by simp only [ExactField.vector, hQm, hG₀])) G hG k hk
  have hR := hends R hdir hG hG
  refine ⟨R, ⟨h1, h2, h3, h4, h5⟩, hR, fun ε₁ hε₁ => ?_⟩
  obtain ⟨G₁, h6, h7, hG₁⟩ := hR 0
  obtain ⟨G₂, h8, h9, hG₂⟩ := hR 1
  have hcore : H.core < B := by
    linarith [H.le_radius 0 le_rfl, H.strictMono_radius.monotone (by linarith : 0 ≤ d + 1)]
  refine hlines R (min_le_left _ _) (min_le_left _ _) hw hμ hcore hu0 hus hε₁ ⟨h6, h7⟩ ⟨h8, h9⟩ ?_
  rintro p (rfl | rfl)
  exacts [⟨hG₁.1, hx, hG₁.2⟩, ⟨hG₂.1, hx, hG₂.2⟩]

end SeibergWitten.HeegaardPlug
