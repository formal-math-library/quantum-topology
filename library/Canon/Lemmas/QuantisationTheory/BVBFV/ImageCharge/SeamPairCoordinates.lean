/-
Forms on pairs of points near two seam points in seam coordinates and heights.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.PairCoordinates
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SeamPairQuadrants

/-!
# Pairs near two seam points in coordinates

The seam coordinates and the heights of two points give coordinates of pairs in which a form pulled
back by two signed points is evaluated at the points and on their vectors; the points near a seam
point on either side are polar points over their feet.

## Main definitions

* `QuantisationTheory.BVBFV.seamPairCoordinates`: the coordinates.

## Main results

* `QuantisationTheory.BVBFV.pullback_seamPairCoordinates_apply`: the evaluation.
* `QuantisationTheory.BVBFV.SeamPointData.fst_point`, `snd_point`: the points on the sides.

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The seam coordinates of two points with the two heights. -/
def seamPairCoordinates (e : X ≃L[ℝ] SeamVector n × SeamVector n) (p : P.M → G.S) (t : P.M → ℝ)
    (s s' : G.S) (y : P.M × P.M) : X × (Fin 2 → ℝ) :=
  pairHeightMap e ((extChartAt (𝓡 n) s (p y.1), t y.1), (extChartAt (𝓡 n) s' (p y.2), t y.2))

/-- Vectors of linear coordinates of pairs under a linear map. -/
theorem apply_mfderiv_clm_comp_prodMap
    (A : (SeamVector n × ℝ) × (SeamVector n × ℝ) →L[ℝ] X × (Fin 2 → ℝ))
    (L : X × (Fin 2 → ℝ) →L[ℝ] PointVector n × PointVector n)
    {f g : P.M → SeamVector n × ℝ} {y : P.M × P.M}
    (hf : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n × ℝ) f y.1)
    (hg : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n × ℝ) g y.2)
    (v : PointVector n × PointVector n) {a b : SeamVector n × ℝ}
    (ha : mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n × ℝ) f y.1 v.1 = a)
    (hb : mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n × ℝ) g y.2 v.2 = b) :
    L (mfderiv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, X × (Fin 2 → ℝ))
        (fun z : P.M × P.M => A (f z.1, g z.2)) y v) = L (A (a, b)) := by
  subst ha hb
  exact congrArg L (mfderiv_clm_comp_prodMap A hf hg v)

variable {V : Set P.M} {B : G.S × ℝ → P.M} {p : P.M → G.S} {t : P.M → ℝ} {δ : ℝ} {s s' : G.S}
  {e : X ≃L[ℝ] SeamVector n × SeamVector n}

/-- The signed points of the coordinates. -/
theorem signedPairMap_seamPairCoordinates (σ σ' : ℝ) (y : P.M × P.M) :
    signedPairMap e σ σ' (seamPairCoordinates e p t s s' y) =
      (polarPoint (σ * t y.1) (extChartAt (𝓡 n) s (p y.1)),
        polarPoint (σ' * t y.2) (extChartAt (𝓡 n) s' (p y.2))) := by
  rw [signedPairMap_apply]
  simp [seamPairCoordinates]

variable (hC : IsSeamCollar (k := n) G.seam V B p t δ)
include hC

/-- The vectors of the foot and the height. -/
theorem mfderiv_footHeight {x : P.M} (hx : x ∈ V) (hs : p x ∈ (extChartAt (𝓡 n) s).source) :
    MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n × ℝ)
        (fun z => (extChartAt (𝓡 n) s (p z), t z)) x ∧
      ∀ w : PointVector n, mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n × ℝ)
        (fun z => (extChartAt (𝓡 n) s (p z), t z)) x w =
      (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n) (fun z => extChartAt (𝓡 n) s (p z)) x w,
        mvfderiv (𝓡∂ (n + 1)) t x w) := by
  have h1 : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n)
      (fun z => extChartAt (𝓡 n) s (p z)) x :=
    (mdifferentiableAt_extChartAt (by simpa using hs)).comp x
      ((hC.contMDiffOn_retraction.contMDiffAt (hC.isOpen.mem_nhds hx)).mdifferentiableAt (by simp))
  have h2 : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) t x :=
    (hC.contMDiff_height x).mdifferentiableAt (by simp)
  exact ⟨h1.prodMk_space h2, fun w => mfderiv_prodMk_space_apply h1 h2 w⟩

/-- **Vectors in the coordinates of pairs.** -/
theorem signedPairMap_mfderiv_seamPairCoordinates (σ σ' : ℝ) {y : P.M × P.M} (h₁ : y.1 ∈ V)
    (hs₁ : p y.1 ∈ (extChartAt (𝓡 n) s).source) (h₂ : y.2 ∈ V)
    (hs₂ : p y.2 ∈ (extChartAt (𝓡 n) s').source) (v : PointVector n × PointVector n) :
    signedPairMap e σ σ' (mfderiv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, X × (Fin 2 → ℝ))
        (seamPairCoordinates e p t s s') y v) =
      (polarPoint (σ * mvfderiv (𝓡∂ (n + 1)) t y.1 v.1)
          (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n) (fun x => extChartAt (𝓡 n) s (p x)) y.1 v.1),
        polarPoint (σ' * mvfderiv (𝓡∂ (n + 1)) t y.2 v.2)
          (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n) (fun x => extChartAt (𝓡 n) s' (p x))
            y.2 v.2)) := by
  obtain ⟨hd₁, he₁⟩ := mfderiv_footHeight (s := s) hC h₁ hs₁
  obtain ⟨hd₂, he₂⟩ := mfderiv_footHeight (s := s') hC h₂ hs₂
  let A : (SeamVector n × ℝ) × (SeamVector n × ℝ) →L[ℝ] X × (Fin 2 → ℝ) := pairHeightMap e
  refine (apply_mfderiv_clm_comp_prodMap A (signedPairMap e σ σ') hd₁ hd₂ v (he₁ v.1)
    (he₂ v.2)).trans ?_
  simp [A]

/-- **A pulled back form on pairs** is evaluated at the signed points and on their vectors. -/
theorem pullback_seamPairCoordinates_apply {k : ℕ}
    (K : PointVector n × PointVector n → (PointVector n × PointVector n) [⋀^Fin k]→L[ℝ] ℝ)
    {A : X × (Fin 2 → ℝ) → (X × (Fin 2 → ℝ)) [⋀^Fin k]→L[ℝ] ℝ} (σ σ' : ℝ) {y : P.M × P.M}
    (h₁ : y.1 ∈ V) (hs₁ : p y.1 ∈ (extChartAt (𝓡 n) s).source) (h₂ : y.2 ∈ V)
    (hs₂ : p y.2 ∈ (extChartAt (𝓡 n) s').source)
    (hA : A (seamPairCoordinates e p t s s' y) =
      linearPullback (signedPairMap e σ σ') K (seamPairCoordinates e p t s s' y))
    (v : Fin k → PointVector n × PointVector n) :
    Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, X × (Fin 2 → ℝ))
        (seamPairCoordinates e p t s s') A y v =
      K (polarPoint (σ * t y.1) (extChartAt (𝓡 n) s (p y.1)),
          polarPoint (σ' * t y.2) (extChartAt (𝓡 n) s' (p y.2)))
        (fun i => (polarPoint (σ * mvfderiv (𝓡∂ (n + 1)) t y.1 (v i).1)
            (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n) (fun x => extChartAt (𝓡 n) s (p x))
              y.1 (v i).1),
          polarPoint (σ' * mvfderiv (𝓡∂ (n + 1)) t y.2 (v i).2)
            (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n) (fun x => extChartAt (𝓡 n) s' (p x))
              y.2 (v i).2))) := by
  refine (Manifold.pullback_apply _ _ _ _).trans ((congrArg
    (fun T : (X × (Fin 2 → ℝ)) [⋀^Fin k]→L[ℝ] ℝ => T fun i =>
      mfderiv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, X × (Fin 2 → ℝ))
        (seamPairCoordinates e p t s s') y (v i)) hA).trans ?_)
  show K (signedPairMap e σ σ' (seamPairCoordinates e p t s s' y)) _ = _
  rw [signedPairMap_seamPairCoordinates]
  exact congrArg _ (funext fun i =>
    signedPairMap_mfderiv_seamPairCoordinates hC σ σ' h₁ hs₁ h₂ hs₂ (v i))

omit hC in
/-- A form which is zero at the coordinates pulls back to zero there. -/
theorem pullback_seamPairCoordinates_eq_zero {k : ℕ}
    {A : X × (Fin 2 → ℝ) → (X × (Fin 2 → ℝ)) [⋀^Fin k]→L[ℝ] ℝ} {y : P.M × P.M}
    (hA : A (seamPairCoordinates e p t s s' y) = 0) :
    Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, X × (Fin 2 → ℝ))
      (seamPairCoordinates e p t s s') A y = 0 :=
  ContinuousAlternatingMap.ext fun v => (Manifold.pullback_apply _ _ _ _).trans
    (congrArg (fun T : (X × (Fin 2 → ℝ)) [⋀^Fin k]→L[ℝ] ℝ => T fun i =>
      mfderiv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, X × (Fin 2 → ℝ))
        (seamPairCoordinates e p t s s') y (v i)) hA)

/-- **A pulled back form of a piece** on pairs, read on the vectors of the pieces. -/
theorem pullback_seamPairCoordinates_eq_piece {k : ℕ} {Q₁ Q₂ : PolarisedManifold n}
    (η : (z : Q₁.M × Q₂.M) →
      TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z [⋀^Fin k]→L[ℝ] ℝ)
    {x₀ : Q₁.M} {Φ : PointVector n → PointVector n} {y₀ : Q₂.M}
    {Ψ : PointVector n → PointVector n}
    {K : PointVector n × PointVector n → (PointVector n × PointVector n) [⋀^Fin k]→L[ℝ] ℝ}
    {A : X × (Fin 2 → ℝ) → (X × (Fin 2 → ℝ)) [⋀^Fin k]→L[ℝ] ℝ} (σ σ' : ℝ) {x x' : P.M}
    (h₁ : x ∈ V) (hs₁ : p x ∈ (extChartAt (𝓡 n) s).source) (h₂ : x' ∈ V)
    (hs₂ : p x' ∈ (extChartAt (𝓡 n) s').source)
    (hA : A (seamPairCoordinates e p t s s' (x, x')) =
      linearPullback (signedPairMap e σ σ') K (seamPairCoordinates e p t s s' (x, x')))
    (hK : K (polarPoint (σ * t x) (extChartAt (𝓡 n) s (p x)),
        polarPoint (σ' * t x') (extChartAt (𝓡 n) s' (p x'))) =
      piecePairForm η x₀ Φ y₀ Ψ (polarPoint (σ * t x) (extChartAt (𝓡 n) s (p x)),
        polarPoint (σ' * t x') (extChartAt (𝓡 n) s' (p x'))))
    {z : Q₁.M} {w : Q₂.M}
    (hz : (extChartAt (𝓡∂ (n + 1)) x₀).symm
      (Φ (polarPoint (σ * t x) (extChartAt (𝓡 n) s (p x)))) = z)
    (hw : (extChartAt (𝓡∂ (n + 1)) y₀).symm
      (Ψ (polarPoint (σ' * t x') (extChartAt (𝓡 n) s' (p x')))) = w)
    (L L' : PointVector n →L[ℝ] PointVector n)
    (hL : ∀ v : PointVector n,
      collarTangent x₀ Φ (polarPoint (σ * t x) (extChartAt (𝓡 n) s (p x)))
        (polarPoint (σ * mvfderiv (𝓡∂ (n + 1)) t x v)
          (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n) (fun y => extChartAt (𝓡 n) s (p y)) x v)) =
        L v)
    (hL' : ∀ v : PointVector n,
      collarTangent y₀ Ψ (polarPoint (σ' * t x') (extChartAt (𝓡 n) s' (p x')))
        (polarPoint (σ' * mvfderiv (𝓡∂ (n + 1)) t x' v)
          (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n) (fun y => extChartAt (𝓡 n) s' (p y)) x' v)) =
        L' v) :
    Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, X × (Fin 2 → ℝ))
        (seamPairCoordinates e p t s s') A (x, x') =
      (show (PointVector n × PointVector n) [⋀^Fin k]→L[ℝ] ℝ from η (z, w)).compContinuousLinearMap
        (L.prodMap L') := by
  refine ContinuousAlternatingMap.ext fun v =>
    (pullback_seamPairCoordinates_apply hC K σ σ' (y := (x, x')) h₁ hs₁ h₂ hs₂ hA v).trans ?_
  rw [hK]
  exact piecePairForm_apply_eq η hz hw L L' v hL hL'

variable {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {N : Set P.M}

/-- **A point of the first side** is a polar point over its foot. -/
theorem SeamPointData.fst_point (D : SeamPointData G gf₁ gf₂ B s N) {x : P.M}
    (hx : x ∈ D.domain V p t) (ht : 0 < t x) :
    ∃ x' : P₁.M, x' ∉ range (seamPointFst G) ∧ G.fold (Sum.inl x') = x ∧
      D.cut (polarPoint (1 * t x) (extChartAt (𝓡 n) s (p x))) = 1 ∧
      (extChartAt (𝓡∂ (n + 1)) (seamPointFst G s)).symm
        (D.Φ₁ (polarPoint (1 * t x) (extChartAt (𝓡 n) s (p x)))) = x' ∧
      ∀ v : PointVector n, collarTangent (seamPointFst G s) D.Φ₁
        (polarPoint (1 * t x) (extChartAt (𝓡 n) s (p x)))
        (polarPoint (1 * mvfderiv (𝓡∂ (n + 1)) t x v)
          (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n) (fun y => extChartAt (𝓡 n) s (p y)) x v)) =
            (foldTangentFst G x').inverse v := by
  have hu : collarPointMap (sideCoordinates s p t 1 x) =
      polarPoint (1 * t x) (extChartAt (𝓡 n) s (p x)) := collarPointMap_apply _
  obtain ⟨x', h1, h2, h3, h4, h5⟩ := D.exists_fst hC hx ht
  rw [hu] at h3 h4
  refine ⟨x', h1, h2, h3, h4, fun v => ?_⟩
  refine Eq.trans ?_ (h5 v)
  rw [hu]
  exact congrArg _ (mfderiv_collarPointMap_sideCoordinates hC 1 hx.1.1 hx.1.2.1 v).symm

/-- **A point of the second side** is a polar point over its foot. -/
theorem SeamPointData.snd_point (D : SeamPointData G gf₁ gf₂ B s N) {x : P.M}
    (hx : x ∈ D.domain V p t) (ht : t x < 0) :
    ∃ x' : P₂.M, x' ∉ range (seamPointSnd G) ∧ G.fold (Sum.inr x') = x ∧
      D.cut (polarPoint (-1 * t x) (extChartAt (𝓡 n) s (p x))) = 1 ∧
      (extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s)).symm
        (D.Φ₂ (polarPoint (-1 * t x) (extChartAt (𝓡 n) s (p x)))) = x' ∧
      ∀ v : PointVector n, collarTangent (seamPointSnd G s) D.Φ₂
        (polarPoint (-1 * t x) (extChartAt (𝓡 n) s (p x)))
        (polarPoint (-1 * mvfderiv (𝓡∂ (n + 1)) t x v)
          (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n) (fun y => extChartAt (𝓡 n) s (p y)) x v)) =
            (foldTangentSnd G x').inverse v := by
  have hu : collarPointMap (sideCoordinates s p t (-1) x) =
      polarPoint (-1 * t x) (extChartAt (𝓡 n) s (p x)) := collarPointMap_apply _
  obtain ⟨x', h1, h2, h3, h4, h5⟩ := D.exists_snd hC hx ht
  rw [hu] at h3 h4
  refine ⟨x', h1, h2, h3, h4, fun v => ?_⟩
  refine Eq.trans ?_ (h5 v)
  rw [hu]
  exact congrArg _ (mfderiv_collarPointMap_sideCoordinates hC (-1) hx.1.1 hx.1.2.1 v).symm

/-- **A point of the seam** is a polar point of height zero over its foot. -/
theorem SeamPointData.seam_polarPoint (D : SeamPointData G gf₁ gf₂ B s N) {x : P.M}
    (hx : x ∈ D.domain V p t) :
    (D.cut (polarPoint (0 * t x) (extChartAt (𝓡 n) s (p x))) = 1 ∧
      (extChartAt (𝓡∂ (n + 1)) (seamPointFst G s)).symm
        (D.Φ₁ (polarPoint (0 * t x) (extChartAt (𝓡 n) s (p x)))) = seamPointFst G (p x) ∧
      (extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s)).symm
        (D.Φ₂ (polarPoint (0 * t x) (extChartAt (𝓡 n) s (p x)))) = seamPointSnd G (p x)) ∧
    (∀ v : PointVector n, collarTangent (seamPointFst G s) D.Φ₁
        (polarPoint (0 * t x) (extChartAt (𝓡 n) s (p x)))
        (polarPoint (0 * mvfderiv (𝓡∂ (n + 1)) t x v)
          (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n) (fun y => extChartAt (𝓡 n) s (p y)) x v)) =
      ((seamTangentFst G (p x)).comp (footTangent G p x)) v) ∧
    ∀ v : PointVector n, collarTangent (seamPointSnd G s) D.Φ₂
        (polarPoint (0 * t x) (extChartAt (𝓡 n) s (p x)))
        (polarPoint (0 * mvfderiv (𝓡∂ (n + 1)) t x v)
          (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n) (fun y => extChartAt (𝓡 n) s (p y)) x v)) =
      ((seamTangentSnd G (p x)).comp (footTangent G p x)) v := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := D.seam_point hC hx
  simp only [zero_mul, polarPoint_zero_eq]
  exact ⟨⟨D.cut_seamInclusion hx.1.2.2, h1, h2⟩,
    fun v => (congrArg _ (polarPoint_zero_eq _)).trans (h3 v),
    fun v => (congrArg _ (polarPoint_zero_eq _)).trans (h4 v)⟩

omit hC in
/-- Near the seam point both cut-offs are one. -/
theorem SeamPointData.eventually_domain (D : SeamPointData G gf₁ gf₂ B s N) {x : P.M}
    (hx : x ∈ D.domain V p t) {σ : ℝ} (hσ : |σ| ≤ 1) :
    ∀ᶠ r in 𝓝[{r : PointVector n | 0 ≤ r 0}]
      (polarPoint (σ * t x) (extChartAt (𝓡 n) s (p x))), D.cut r = 1 :=
  D.eventually_cut_eq_one (by simpa using hx.1.2.2)
    (by simpa [abs_mul] using (mul_le_of_le_one_left (abs_nonneg (t x)) hσ).trans_lt hx.2)

end QuantisationTheory.BVBFV

end
