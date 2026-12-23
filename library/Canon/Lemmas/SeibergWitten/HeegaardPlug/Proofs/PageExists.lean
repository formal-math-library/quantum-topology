/-
Exact solutions of the Seiberg-Witten equations that follow a page outside a plug.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.TurnedDisc
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.FloerAnalysis.SpinClass.GeneratorClass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineSequences
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorUnique
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageSolutions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.LabelClass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.RegularDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SurfaceEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniformPage
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Exact lines that pass a page exist

A still field leads the lines of a generator of a Heegaard diagram to the handles of a plug. For
large multiples of it the Seiberg-Witten equations have solutions near the surface of the generator
and a page outside the plug. This holds for all fine fields.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_areLines_page`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold MeasureTheory
open Metric MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open SeibergWitten.VortexSurface SymmetricProductSpace Topology
open scoped ContDiff ENNReal Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The lines of a generator and a page** exist for all fine fields. -/
theorem exists_holds_areLines_page {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
    (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
    (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
    {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
    (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
    {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
    {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
    (hA : IsAligning F w A P ν ε δ δ₀)
    {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1)
    {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    (x : E.spinGenerators s) (X : (F 0).PageDisc) :
    ∃ O ∈ 𝓝 ((0 : ℝ), X.point 0), ∀ {O' : Set (ℝ × Y)} (Z : X.Clocks O'), O' ⊆ O →
      ∃ (κ ℓ : ℝ) (C : ℕ → ℝ) (K : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ), 0 < κ ∧ 0 < ℓ ∧
        ∀ ε₁, (F 0).IsFine ε₁ → HoldsForFineFields F w A P ν ε δ fun {_ h H _ _} η N =>
          letI : MeasurableSpace Y := borel Y
          haveI : BorelSpace Y := ⟨rfl⟩
          ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m →
            (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∀ k : ℕ, (k + 1 : ℕ) < T →
            ∃ (v : (y : Y) → TangentSpace (𝓡 3) y) (δ₁ η₁ : ℝ)
              (R : N.RigidSurface (K h H.stretch H.radius) κ ℓ C η (fun _ => x.1.1) v (G x) (G x)
                x.1.1 k (k + 1) 2 δ₁ η₁ (some X.time)), δ₁ ≤ 1 / 10 ∧ η₁ ≤ 1 / 4 ∧
              direction N.isFrame v = m ∧
              ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) Y)) ∧
              R.IsPage (x' x) Z ∧ R.HasEnds x.1.1 ∧ ∃ x₁ x₂ z, R.AreLines x.1.1 ε₁ x₁ x₂ z := by
  borelize Y
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : ConnectedSpace E.Surface := connectedSpace_iff_univ.2
    ((dense_compl_iUnion_range hD.isCurveFamily_lower).closure_eq ▸ hD.isConnected_lower.closure)
  by_contra hgoal
  obtain ⟨δ₁, η₁, hδ₁, hη₁, hlines⟩ := exists_areLines (o := -o) (ι := E.inclusion) (L := L) hD
    (by simpa using hE.genus_pos)
  have hx : x.1.1 ∈ torus (range ∘ E.upper) ∩ torus (range ∘ E.lower) := ⟨x.1.2.2, x.1.2.1⟩
  have hX : X.time.im ∈ Ioo (5 / 2) (T + 1 / 2) := by
    rw [X.im_time]
    constructor <;> linarith [hD.lt]
  -- the surface of the generator and the page
  have hp : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨D⟩ := hE.nonempty_regularDisc_const (p := 3) (by norm_num) (by norm_num) x.1.2
  obtain ⟨D⟩ := D.nonempty_halfTurn
  rw [show Duality.halfTurn (.const (closedBall (0 : ℂ) 1) x.1.1) = .const _ x.1.1 from rfl,
    ← hz] at D
  obtain ⟨O, hO, hsurf⟩ := exists_uniformPage hD hF hcl hv hwind hA hw D (hx' x)
    (δ₁ := min δ₁ (1 / 10)) (η₁ := min η₁ (1 / 4)) (by positivity) (by positivity) hX (X.place 0)
  have h0 : ((0 : ℝ), X.point 0) = (F 0).backMap (2 + I * X.time, X.place 0) := by
    rw [← (F 0).planeMap_zero, ← X.planeMap_eq (z := 0) (by simpa using X.radius_pos.le), zero_re]
  refine hgoal ⟨O, h0 ▸ hO, fun {O'} Z hO' => ?_⟩
  by_contra hgoal
  obtain ⟨κ, ℓ, C, K, hκ, hℓ, hsurf⟩ := hsurf (b₀ := fun i => (Z.weight i.castSucc).1)
    (f := fun i => Z.factor i.castSucc) (f₀ := Z.primitive)
    (fun i => ⟨(Z.weight i.castSucc).2.1, (Z.weight i.castSucc).2.2, Z.contMDiff_factor _,
      (Z.prod_subset _).trans hO', Z.isPlaneTest _⟩) Z.contMDiff_primitive Z.linearIndependent
  refine hgoal ⟨κ, ℓ, C, K, hκ, hℓ, fun ε₁ hfine => ?_⟩
  have hends := hA.holds_hasEnds hF hD ht hv hw D.isWhitneyDisk D.hasExponentialEnds hκ hℓ (hx' x)
    (hx' x) hm hm1
  rw [show (fun ζ : ℂ => stripForm (.const (closedBall (0 : ℂ) 1) x.1.1) (ζ.re, ζ.im)) =
    fun _ => x.1.1 from funext fun ζ => by simp [stripForm, diskExtension]] at hends
  refine ((hsurf.exists_scale.and hends).and (hA.holds_exists_page_eq hF hD hw hx (hx' x))).mono
    fun {n d H μ B} η N _ h G G₀ Q hG hQm hs k hk => ?_
  by_contra hgoal
  obtain ⟨⟨⟨_, hsurf⟩, hends⟩, hd, hμ, hB, -⟩ := h
  -- the spin-c structure
  let u (y : Y) : TangentSpace (𝓡 3) y := G₀.vector (m y) y
  have hus := G₀.contMDiff_vector_comp hm
  have hu0 := G₀.vector_ne_zero hm1
  have hdir : direction N.isFrame u = m := ExactField.direction_eq_of_frame_eq _ hG.frame_eq hm1
  have hclass (t) (ht : SymmetricProductSpace.mk t = x.1.1) :
      IsGeneratorSpinClass E.upperBody E.lowerBody (fun i => E.inclusion ∘ E.upper i)
        (fun i => E.inclusion ∘ E.lower i) (E.inclusion (c.symm 0)) (E.inclusion ∘ t)
          (VectorFieldClass.mk u (isRelativeVectorField_of_contMDiff hus hu0)) := by
    obtain ⟨t₀, hu, h1, h2⟩ := hG.isFieldPath.exists_isGeneratorSpinClass hs x.2
    have h3 : (fun z => G₀.vector (Q.direction z) z) = u := funext fun z => by rw [hQm]
    obtain ⟨τ, rfl⟩ := (mk_eq_mk_iff t₀ t).1 (h1.trans ht.symm)
    simp only [h3] at h2
    rw [hz]
    exact SpinClass.isGeneratorSpinClass_comp_perm τ h2
  obtain ⟨R, hRG, hRc, hRb, hRt, hR, -⟩ :=
    hsurf hus hu0 (by rw [hdir, ← hQm]; exact hG.isFitting) hclass (G x) (hG.isStill x) k hk
  -- the lines
  have hcore : H.core < B := by
    linarith [H.le_radius 0 le_rfl, H.strictMono_radius.monotone
        (add_nonneg hd zero_le_one : 0 ≤ d + 1)]
  have hRe : R.HasEnds x.1.1 := hends R hdir (hG.isStill x) (hG.isStill x)
  obtain ⟨G₁, h1, h2, h3, h4⟩ := hRe 0
  obtain ⟨G₂, h1', h2', h3', h4'⟩ := hRe 1
  refine hgoal ?_
  refine ⟨u, _, _, R, min_le_right _ _, min_le_right _ _, hdir, hus, ⟨hRG, hRc, hRb, hRt, hR⟩, hRe,
    hlines R (min_le_left _ _) (min_le_left _ _) hw hμ hcore hu0 hus
      ((hF.isFine_iff n).2 hfine) ⟨h1, h2⟩ ⟨h1', h2'⟩ ?_⟩
  rintro p (rfl | rfl)
  exacts [⟨h3, hx, h4⟩, ⟨h3', hx, h4'⟩]

end SeibergWitten.HeegaardPlug
