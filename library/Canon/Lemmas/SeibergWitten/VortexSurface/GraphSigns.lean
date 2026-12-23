/-
Relative signs of operators that lift the linearised equations of surfaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LiftedSigns
import Canon.Lemmas.SeibergWitten.VortexSurface.FunctionVectors
import Canon.Lemmas.SeibergWitten.VortexSurface.TestBorders

/-!
# Relative signs of lifted equations of surfaces

The linearised equations of surfaces become invertible with further unknowns and equations that are
given by functions on the product. If operators between other spaces are invertible with the same
functions as soon as those of the surfaces are, then they have the same relative signs.

## Main results

* `SeibergWitten.VortexSurface.functionVector_add_smul`: the unknowns and equations depend linearly
  on the functions.
* `SeibergWitten.VortexSurface.exists_forall_sign_lift_eq`: the relative signs.
-/

open EmbeddedContact FarFloer.Taubes Manifold MeasureTheory FurtherProofs.InstantonKnot
open FurtherProofs.PropertyP SeibergWitten.LargeField Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

universe u w

namespace SeibergWitten.VortexSurface

/-- Maps that are linear on test fields. -/
private theorem exists_linearMap_test {Y V : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {Ω : Set (ℝ × Y)} [AddCommGroup V] [Module ℝ V]
    {F : (ℝ → Y → ℍ[ℝ]) → V} (h : ∀ H H' (c : ℝ), IsTestField univ H → IsTestField univ H' →
      F (H + c • H') = F H + c • F H') : ∃ L : borderFunctions Ω →ₗ[ℝ] V, ∀ H, L H = F H := by
  have h0 : IsTestField univ (0 : ℝ → Y → ℍ[ℝ]) := (borderFunctions univ).zero_mem
  have h1 : F 0 = 0 := by simpa using h 0 0 1 h0 h0
  have h2 (H : borderFunctions Ω) : IsTestField univ (H : ℝ → Y → ℍ[ℝ]) :=
    have h3 : IsTestField Ω (H : ℝ → Y → ℍ[ℝ]) := H.2
    ⟨h3.1, h3.2.1, subset_univ _⟩
  exact ⟨⟨⟨fun H => F H, fun H H' => by simpa using h H H' 1 (h2 H) (h2 H')⟩, fun c H => by
    simpa [h1] using h 0 H c h0 (h2 H)⟩, fun H => rfl⟩

open Classical in
private theorem toLp_add_smul {S : Type*} [MeasurableSpace S] {μ : Measure S} {f g h : S → ℂ}
    {c : ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : ∀ z, h z = f z + c • g z) :
    (if h0 : MemLp h 2 μ then h0.toLp h else 0 : Lp ℂ 2 μ) =
      (if h0 : MemLp f 2 μ then h0.toLp f else 0) +
        c • if h0 : MemLp g 2 μ then h0.toLp g else 0 := by
  obtain rfl : h = f + c • g := funext hh
  rw [dif_pos hf, dif_pos hg, dif_pos (hf.add (hg.const_smul c))]
  rfl

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y}
  {E : TangentBundle (𝓡 3) Y → Y} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
  (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {n : ℕ} (G : Fin n → NormalGraph α J (leftMul he v) E)

include hv hv1

/-- The vectors and linear forms of test fields depend linearly on them. -/
theorem functionVector_add_smul {H H' : ℝ → Y → ℍ[ℝ]} (hH : IsTestField univ H)
    (hH' : IsTestField univ H') (c : ℝ) :
    functionVector G (H + c • H') = functionVector G H + c • functionVector G H' ∧
      functionForm G (H + c • H') = functionForm G H + c • functionForm G H' := by
  have h1 {H : ℝ → Y → ℍ[ℝ]} (hH : IsTestField univ H) :
      let μ := (surfaceMetric (isSurfaceField_graphs G)).volume
      MemLp (fun z : surface (graphsCurve G) =>
        (onSum (.refl _) (fun k => graphUnknown (G k) H) z.1 : ℂ)) 2 μ ∧
      MemLp (fun z : surface (graphsCurve G) =>
        (onSum (.refl _) (fun k => graphEquation (G k) H) z.1 : ℂ)) 2 μ := by
    obtain ⟨⟨Q, hQ, hQc, hQ0⟩, hf, hg, -⟩ := exists_memLp_graphUnknown hv hv1 G hH
    have h2 {F : (graphsCurve G).Domain → ℂ} (hF : ContinuousOn F (graphsCurve G).interior)
        (h0 : ∀ z ∈ (graphsCurve G).interior, z ∉ Q → F z = 0) :
        MemLp (fun z : surface (graphsCurve G) => F z) 2
          (surfaceMetric (isSurfaceField_graphs G)).volume :=
      Continuous.memLp_of_hasCompactSupport (f := fun z : surface (graphsCurve G) => F z)
        (hF.comp_continuous continuous_subtype_val fun z => z.2)
        (.intro (K := Subtype.val ⁻¹' Q) (Subtype.isCompact_iff.2 (by
          rwa [image_preimage_eq_of_subset fun z hz => ⟨⟨z, hQ hz⟩, rfl⟩]))
          fun z hz => h0 z z.2 hz)
    exact ⟨h2 hf fun z hz h => (hQ0 z hz h).1, h2 hg fun z hz h => (hQ0 z hz h).2⟩
  obtain ⟨h2, h3⟩ := h1 hH
  obtain ⟨h4, h5⟩ := h1 hH'
  have h6 (z : surface (graphsCurve G)) :
      (onSum (.refl _) (fun k => graphUnknown (G k) (H + c • H')) z.1 : ℂ) =
        onSum (.refl _) (fun k => graphUnknown (G k) H) z.1 +
          c • onSum (.refl _) (fun k => graphUnknown (G k) H') z.1 := by
    obtain ⟨⟨k, z⟩, hz⟩ := z
    obtain ⟨A, -, hA⟩ := exists_graphUnknown_eq (G k)
    have h6 := (hA z (toSum_mem_interior.1 hz)).1
    refine (h6 _).trans (Eq.trans ?_ (congrArg₂ (· + c • ·) (h6 H) (h6 H')).symm)
    rw [← map_smul, ← map_add]
    rfl
  have h7 (z : surface (graphsCurve G)) :
      (onSum (.refl _) (fun k => graphEquation (G k) (H + c • H')) z.1 : ℂ) =
        onSum (.refl _) (fun k => graphEquation (G k) H) z.1 +
          c • onSum (.refl _) (fun k => graphEquation (G k) H') z.1 := by
    obtain ⟨⟨k, z⟩, hz⟩ := z
    obtain ⟨A, -, hA⟩ := exists_graphEquation_eq (G k) hv hv1
    have h6 := (hA z (toSum_mem_interior.1 hz)).1
    refine (h6 _).trans (Eq.trans ?_ (congrArg₂ (· + c • ·) (h6 H) (h6 H')).symm)
    rw [← map_smul, ← map_add]
    rfl
  refine ⟨toLp_add_smul h2 h4 h6, ?_⟩
  have h8 := congrArg (fun x => (innerSL ℝ x).comp
    (MetricBundle.trivial (surfaceMetric (isSurfaceField_graphs G)) ℂ).jetValue)
    (toLp_add_smul h3 h5 h7)
  refine h8.trans ?_
  rw [map_add, map_smul]
  rfl

variable [CompactSpace Y] (hG : Pairwise fun i j => Disjoint ((G i).map '' (G i).curve.interior)
  ((G j).map '' (G j).curve.interior)) {δ : ℝ} (hB : ∀ k, ∃ K, ∀ z ∈ (G k).curve.interior,
  ‖graphPart α J (leftMul he v) E (G k).curve (G k).frame (G k).field (G k).function δ z‖ ≤ K)
  {Ω : Set (ℝ × Y)} (hΩ : IsOpen Ω) (hGΩ : ∀ k, ∀ z ∈ (G k).curve.interior, (G k).map z ∈ Ω)
  {θ₀ θ₁ : ℝ → ℝ} (hθ₀ : Continuous θ₀) (hθ₁ : Continuous θ₁) (hθ₀c : HasCompactSupport θ₀)
  (hθ₁c : HasCompactSupport θ₁) {b₀ b₁ : FunctionBorder Y}
  (hb₀ : (∀ i, IsTestField Ω (b₀.unknown i)) ∧ ∀ i, IsTestField Ω (b₀.equation i))
  (hb₁ : (∀ i, IsTestField Ω (b₁.unknown i)) ∧ ∀ i, IsTestField Ω (b₁.equation i))

include hG hB hΩ hGΩ hθ₀ hθ₁ hθ₀c hθ₁c hb₀ hb₁

/-- **Relative signs of lifted operators** are those of the curve. -/
theorem exists_forall_sign_lift_eq (h₀ : IsBoundedTerm (graphsCurve G) (graphsTerm G δ θ₀))
    (h₁ : IsBoundedTerm (graphsCurve G) (graphsTerm G δ θ₁)) :
    let S₀ := b₀.lift (graphsOperator h₀) (functionVector G) (functionForm G) 0
    let S₁ := b₁.lift (graphsOperator h₁) (functionVector G) (functionForm G) 0
    S₀.IsInvertible → S₁.IsInvertible → ∃ (N : ℕ) (K c : ℝ) (Q : Set (ℝ × Y)), 0 < c ∧
      IsCompact Q ∧ Q ⊆ Ω ∧ ∀ (E H : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E]
        [CompleteSpace E] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
        (D : ℝ → E →L[ℝ] H) (κ : (ℝ → Y → ℍ[ℝ]) → H) (π : (ℝ → Y → ℍ[ℝ]) → E →L[ℝ] ℝ),
        ContinuousOn D (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, D t - D 0 ∈ approximable E H) →
        (∀ h h' (t : ℝ), IsTestField univ h → IsTestField univ h' →
          κ (h + t • h') = κ h + t • κ h' ∧ π (h + t • h') = π h + t • π h') →
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ (b : FunctionBorder Y) X (h : IsBoundedTerm (graphsCurve G)
          (graphsTerm G δ fun s => (1 - t) * θ₀ s + t * θ₁ s)), b.m ≤ N →
          b.n + b₀.m = b₀.n + b.m → b.IsBounded e Q K → (∀ i j, |X i j| ≤ K) →
          let S := b.lift (graphsOperator h) (functionVector G) (functionForm G) X
          S.IsInvertible → (∀ x, c * ‖x‖ ≤ ‖S x‖) → (b.lift (D t) κ π X).IsInvertible) →
        sign (b₀.lift (D 0) κ π 0) (b₁.lift (D 1) κ π 0) = sign S₀ S₁ := by
  intro S₀ S₁ hS₀ hS₁
  -- the path of equations
  let θ (t s : ℝ) : ℝ := (1 - t) * θ₀ s + t * θ₁ s
  obtain ⟨C₀, hC₀⟩ := hθ₀.bounded_above_of_compact_support hθ₀c
  obtain ⟨C₁, hC₁⟩ := hθ₁.bounded_above_of_compact_support hθ₁c
  have hb (t : ℝ) : IsBoundedTerm (graphsCurve G) (graphsTerm G δ (θ t)) := by
    refine isBoundedTerm_graphsTerm G hB hv ((continuous_const.mul hθ₀).add
      (continuous_const.mul hθ₁)) ⟨|1 - t| * C₀ + |t| * C₁, fun s => (abs_add_le _ _).trans ?_⟩
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hC₀ s) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hC₁ s) (abs_nonneg _))
  have hop {θ θ' : ℝ → ℝ} (h : θ = θ') (a : IsBoundedTerm (graphsCurve G) (graphsTerm G δ θ))
      (b : IsBoundedTerm (graphsCurve G) (graphsTerm G δ θ')) :
      graphsOperator a = graphsOperator b := by
    subst h
    rfl
  have hsub (t t' s : ℝ) : θ t s - θ t' s = (t' - t) * θ₀ s + (t - t') * θ₁ s := by
    simp only [θ]
    ring
  have hD : Continuous fun t => graphsOperator (hb t) := by
    obtain ⟨K, hK⟩ := exists_norm_graphsOperator_sub_le G hB
    refine (LipschitzWith.of_dist_le' (K := K * (C₀ + C₁)) fun t t' => ?_).continuous
    rw [dist_eq_norm]
    refine (hK _ _ (dist t t' * (C₀ + C₁)) (hb t) (hb t') fun s => ?_).trans_eq (by ring)
    rw [hsub, mul_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_sub_comm, ← Real.dist_eq]
      exact mul_le_mul_of_nonneg_left (hC₀ s) dist_nonneg
    · rw [abs_mul, ← Real.dist_eq]
      exact mul_le_mul_of_nonneg_left (hC₁ s) dist_nonneg
  have hD' (t t' : ℝ) : graphsOperator (hb t) - graphsOperator (hb t') ∈
      approximable (GraphsSobolev G) (GraphsSquare G) := by
    refine graphsOperator_sub_mem_approximable G hv (hb t) (hb t') ?_
    simp only [hsub]
    exact hθ₀c.mul_left.add hθ₁c.mul_left
  -- test fields as vectors and linear forms
  obtain ⟨f, hf⟩ := exists_linearMap_test (Ω := Ω) fun H H' c hH hH' =>
    (functionVector_add_smul hv hv1 G hH hH' c).1
  obtain ⟨g, hg⟩ := exists_linearMap_test (Ω := Ω) fun H H' c hH hH' =>
    (functionVector_add_smul hv hv1 G hH hH' c).2
  obtain ⟨hdense, hsep⟩ := exists_norm_functionVector_sub_le hv hv1 G hG hΩ hGΩ
  have hfd : DenseRange f := fun x => Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨H, hH, hx⟩ := hdense x (ε / 2) (half_pos hε)
    exact ⟨_, ⟨⟨H, hH⟩, rfl⟩, by
      rw [dist_comm, dist_eq_norm, hf]
      exact hx.trans_lt (half_lt_self hε)⟩
  have hgs (x : GraphsSobolev G) (hx : ∀ w, g w x = 0) : x = 0 :=
    hsep x fun H hH => (congrArg (· x) (hg ⟨H, hH⟩)).symm.trans (hx _)
  have hD0 : graphsOperator (hb 0) = graphsOperator h₀ := hop (funext fun s => by simp [θ]) _ _
  have hD1 : graphsOperator (hb 1) = graphsOperator h₁ := hop (funext fun s => by simp [θ]) _ _
  have hS₀' : (borderedBy (graphsOperator (hb 0)) (fun i => f ⟨b₀.unknown i, hb₀.1 i⟩)
      (fun i => g ⟨b₀.equation i, hb₀.2 i⟩) 0) = S₀ := by
    simp only [hf, hg, hD0]
    rfl
  have hS₁' : (borderedBy (graphsOperator (hb 1)) (fun i => f ⟨b₁.unknown i, hb₁.1 i⟩)
      (fun i => g ⟨b₁.equation i, hb₁.2 i⟩) 0) = S₁ := by
    simp only [hf, hg, hD1]
    rfl
  obtain ⟨N, V, W, c, C, hc, key⟩ := exists_forall_sign_eq.{w} (D := fun t => graphsOperator (hb t))
    hD.continuousOn (fun t _ => hD' t 0) hfd hgs (hS₀'.symm ▸ hS₀) (hS₁'.symm ▸ hS₁)
  obtain ⟨K, Q, hQ, hQΩ, hK⟩ := FunctionBorder.exists_forall_isBounded he V W C
  refine ⟨N, max K C, c, Q, hc, hQ, hQΩ, fun E H _ _ _ _ _ _ D κ π hDc hDa hκπ hinv => ?_⟩
  obtain ⟨κ', hκ'⟩ := exists_linearMap_test (Ω := Ω) fun H H' c h h' => (hκπ H H' c h h').1
  obtain ⟨π', hπ'⟩ := exists_linearMap_test (Ω := Ω) fun H H' c h h' => (hκπ H H' c h h').2
  have h1 := key E H D κ' π' hDc hDa fun t ht r s A B X hr hs hA hB hX => by
    intro a b T hT hTc
    have h4 := add_eq_add (hS₀'.symm ▸ hS₀) hT (by
      rw [corner_borderedBy, corner_borderedBy]
      exact hD' t 0)
    have h5 : T = (⟨r, s, fun i => a i, fun i => b i⟩ : FunctionBorder Y).lift
        (graphsOperator (hb t)) (functionVector G) (functionForm G) X := by
      simp only [T, hf, hg]
      rfl
    have h6 := hinv t ht ⟨r, s, fun i => a i, fun i => b i⟩ X (hb t) hr h4.symm
      ((hK r s A B hA hB).mono subset_rfl (le_max_left _ _))
      (fun i j => (hX i j).trans (le_max_right _ _)) (h5 ▸ hT) (h5 ▸ hTc)
    simp only [hκ', hπ']
    exact h6
  rw [hS₀', hS₁'] at h1
  simp only [hκ', hπ'] at h1
  exact h1

end SeibergWitten.VortexSurface
