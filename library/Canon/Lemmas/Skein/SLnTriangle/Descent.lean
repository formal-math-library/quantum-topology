/-
The images of the webs of the triangle are an algebra map.
-/
import Canon.Lemmas.Skein.SLnTriangle.InteriorImage
import Canon.Lemmas.Skein.SLnTriangle.TriangleStack
import Canon.Lemmas.Skein.SLnTriangle.WallImage

/-!
# The algebra map of the images

The images of webs of a surface with a band model are constant on isotopy classes, carry stacking to
the product and satisfy the interior relations and, for values at two corners that exchange with
each other, the relations at a wall, so they are the values of an algebra map on the stated skein
algebra.

## Main results

* `Skein.SLnTriangle.IsBandModel.sum_triangleImage_eq_zero_of_wall`: the relations at a wall.
* `Skein.SLnTriangle.IsBandModel.exists_algHom_triangleImage`: the algebra map.
-/

open scoped Manifold ContDiff
open Set SLnSkein Skein.WebPicture

noncomputable section

universe w

namespace Skein.SLnTriangle.IsBandModel

variable {n : ℕ} {R : Type*} [CommRing R] {v : Rˣ} {B : Type w} [Ring B] [Algebra R B]
  {ε : StatedSLnSkein n halfPlaneOrientation R v →ₗ[R] R} {T T' : Bool → Fin n → Fin n → B}
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {ι : S → EuclideanHalfSpace 2}

/-- **The images of a relator at a wall sum to zero.** -/
theorem sum_triangleImage_eq_zero_of_wall (hι : IsBandModel o ι) (hn : 0 < n)
    (hε : IsEvaluation ε) (hT : IsCorner v T) (hT' : IsCorner v T')
    (hq : ∀ x, QuantumGroup.IsQMatrix (qParam n v)⁻¹ (T x) ∧
      QuantumGroup.qdet (qParam n v)⁻¹ (T x) = 1)
    (hq' : ∀ x, QuantumGroup.IsQMatrix (qParam n v)⁻¹ (T' x) ∧
      QuantumGroup.qdet (qParam n v)⁻¹ (T' x) = 1)
    {x : FramedWeb (𝓡∂ 2) S n →₀ R} (hx : x ∈ FramedWeb.wallRelators n o v) :
    (x.sum fun W r => r • hι.triangleImage ε T T' W) = 0 := by
  have hc := hT.not (hq false).1
  have hc' := hT'.not (hq' false).1
  rw [← Finsupp.linearCombination_apply]
  rcases hx with ((⟨b, W₀, W, hW, rfl⟩ | ⟨b, i, j, W, hW, rfl⟩) | ⟨b, W₀, W, hW, rfl⟩) |
    ⟨b, i, j, W, hW, rfl⟩
  · obtain ⟨g, hg, hm⟩ := hι.exists_isBandedWallMove_pushWeb hW
    have h := eq_sum_vertexNearWall hε (hq (!b)) (hq' (!b))
      (W₀ := (hι.isPushMap hg).pushWeb W₀) (W := fun σ => (hι.isPushMap hg).pushWeb (W σ))
      (by
        convert hm using 1
        funext k
        cases k <;> rfl)
      (hι.isBanded_pushWeb hg W₀) (fun σ => hι.isBanded_pushWeb hg (W σ))
      (hι.isTriangleImage_triangleImage (T := T) (T' := T') hε hg W₀)
      fun σ => hι.isTriangleImage_triangleImage hε hg (W σ)
    simp only [map_sub, map_sum, Finsupp.linearCombination_single, one_smul]
    exact sub_eq_zero.2 h
  · obtain ⟨g, hg, hm⟩ := hι.exists_isBandedWallMove_pushWeb hW
    have h := eq_smul_capAtWall hε hc hc' hm (fun k => hι.isBanded_pushWeb hg (W k))
      fun k => hι.isTriangleImage_triangleImage hε hg (W k)
    simp only [map_sub, Finsupp.linearCombination_single, one_smul]
    exact sub_eq_zero.2 h
  · obtain ⟨g, hg, hm⟩ := hι.exists_isBandedWallMove_pushWeb hW
    have h := eq_sum_capNearWall hε hn hc hc'
      (W₀ := (hι.isPushMap hg).pushWeb W₀) (W := fun k => (hι.isPushMap hg).pushWeb (W k))
      (by
        convert hm using 1
        funext k
        cases k <;> rfl)
      (hι.isBanded_pushWeb hg W₀) (fun k => hι.isBanded_pushWeb hg (W k))
      (hι.isTriangleImage_triangleImage (T := T) (T' := T') hε hg W₀)
      fun k => hι.isTriangleImage_triangleImage hε hg (W k)
    simp only [map_sub, map_sum, Finsupp.linearCombination_single, one_smul]
    exact sub_eq_zero.2 h
  · obtain ⟨g, hg, hm⟩ := hι.exists_isBandedWallMove_pushWeb hW
    have h := eq_add_crossingAtWall hε hc hc' hm (fun k => hι.isBanded_pushWeb hg (W k))
      fun k => hι.isTriangleImage_triangleImage hε hg (W k)
    simp only [map_sub, Finsupp.linearCombination_single, one_smul]
    have h₁ : posStay v i j = if j < i then ((v ^ 2)⁻¹ : Rˣ) *
        (((v ^ (2 * n) : Rˣ) : R) - (((v ^ (2 * n))⁻¹ : Rˣ) : R)) else 0 := by
      simp [posStay, qParam, inv_pow, mul_ite]
    have h₂ : posSwap v i j = if i = j then (((v ^ 2)⁻¹ * v ^ (2 * n) : Rˣ) : R)
        else (((v ^ 2)⁻¹ : Rˣ) : R) := by
      simp [posSwap, qParam, inv_pow, mul_ite]
    rw [← h₁, ← h₂, sub_sub, sub_eq_zero]
    exact h

/-- **The images are the values of an algebra map.** -/
theorem exists_algHom_triangleImage (hι : IsBandModel o ι) (hn : 2 ≤ n) (hε : IsEvaluation ε)
    (hT : IsCorner v T) (hT' : IsCorner v T')
    (hq : ∀ x, QuantumGroup.IsQMatrix (qParam n v)⁻¹ (T x) ∧
      QuantumGroup.qdet (qParam n v)⁻¹ (T x) = 1)
    (hq' : ∀ x, QuantumGroup.IsQMatrix (qParam n v)⁻¹ (T' x) ∧
      QuantumGroup.qdet (qParam n v)⁻¹ (T' x) = 1)
    (hex : ∀ u u', IsExchange v T T' u u') :
    ∃ φ : StatedSLnSkein n o R v →ₐ[R] B,
      ∀ W, φ (StatedSLnSkein.mk o R v W) = hι.triangleImage ε T T' W := by
  let θ := FreeAlgebra.lift R (hι.triangleImage ε T T')
  have hθ : ∀ W, θ (FreeAlgebra.ι R W) = hι.triangleImage ε T T' W :=
    FreeAlgebra.lift_ι_apply _
  have rel : ∀ ⦃x y⦄, statedSLnSkeinRel n o R v x y → θ x = θ y := by
    rintro _ _ (⟨W, W', h, rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨W₁, W₂, W, hW, rfl, rfl⟩)
    · rw [hθ, hθ, hι.triangleImage_eq_of_isotopic hn hε h]
    · rw [map_zero, ← AlgHom.toLinearMap_apply, Finsupp.apply_linearCombination,
        Finsupp.linearCombination_apply]
      simp only [Function.comp_def, AlgHom.toLinearMap_apply, hθ]
      rcases hc with hc | hc
      exacts [hι.sum_triangleImage_eq_zero_of_interior hε hc,
        hι.sum_triangleImage_eq_zero_of_wall (by omega) hε hT hT' hq hq' hc]
    · rw [hθ, map_one, hι.triangleImage_empty hε]
    · rw [map_mul, hθ, hθ, hθ, hι.triangleImage_eq_mul hn hε hex hW]
  exact ⟨RingQuot.liftAlgHom R ⟨θ, rel⟩,
    fun W => (RingQuot.liftAlgHom_mkAlgHom_apply R θ rel _).trans (hθ W)⟩

end Skein.SLnTriangle.IsBandModel
