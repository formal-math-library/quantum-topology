/-
Integrals over products of regions of the density of a graph contracted with another graph.
-/
import Canon.Lemmas.Jacobi.Vacuum.Contraction
import Canon.Lemmas.Manifold3.KKT.Universality.Region
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Integrals of contracted graphs over products of regions

The integral over a product of regions of a product of functions of the point and frame at each
vertex is the product of the integrals with one vertex. So if at the pairs of points in two
regions the two-form is the sum over the edges of a graph `E` between them of the products of
forms of degree one, three in each region, the integrals of `Γ` over the arrangements of the
regions add up to the signed number of identifications of `Γ` with `E`, times the product over
the regions of the integrals of the products of the three forms.

## Main results

* `Jacobi.Diagram.regionSum_vertexProduct`;
* `Jacobi.Diagram.sum_regionSum_slotSum`.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Jacobi.Diagram

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [CompactSpace M]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M]
  [CompactSpace M] in
/-- The product over the vertices of functions of the point and the frame at each. -/
def vertexProduct (f : Fin m → M → (Fin 3 → (EuclideanSpace ℝ (Fin 3))) → ℝ) (x : Fin m → M)
    (u : Fin m × Fin 3 → (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  ∏ v, f v (x v) fun i => u (v, i)

/-- The integrand in a chart of a function of a point and a frame. -/
def vertexIntegrand (o : Manifold.Orientation (𝓡 3) M)
    (ρ : SmoothPartitionOfUnity M (𝓡 3) M Set.univ) (f : M → (Fin 3 → (EuclideanSpace ℝ (Fin 3))) →
        ℝ) (c : M) (z : (EuclideanSpace ℝ (Fin 3))) :
    ℝ :=
  ρ c ((extChartAt (𝓡 3) c).symm z) *
    Manifold.frameSign (o.toFun ((extChartAt (𝓡 3) c).symm z))
      (fun i => (tangentCoordChange (𝓡 3) c ((extChartAt (𝓡 3) c).symm z)
        ((extChartAt (𝓡 3) c).symm z)
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ)) :
          TangentSpace (𝓡 3) ((extChartAt (𝓡 3) c).symm z))) *
      f ((extChartAt (𝓡 3) c).symm z)
        (fun i => tangentCoordChange (𝓡 3) c ((extChartAt (𝓡 3) c).symm z)
          ((extChartAt (𝓡 3) c).symm z) (EuclideanSpace.single i (1 : ℝ)))

variable {o : Manifold.Orientation (𝓡 3) M} {ρ : SmoothPartitionOfUnity M (𝓡 3) M Set.univ}

omit [T2Space M] in
/-- The integral of a product over the vertices, factor by factor. -/
theorem regionSum_vertexProduct_eq (f : Fin m → M → (Fin 3 → (EuclideanSpace ℝ (Fin 3))) → ℝ) (A :
    Fin m → Set M) :
    regionSum o (vertexProduct f) ρ A =
      ∏ v, ∑ c ∈ activeIndices ρ, ∫ z in chartPiece c (A v), vertexIntegrand o ρ (f v) c z := by
  rw [regionSum_eq_sum, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [regionBox, volume_pi, Measure.restrict_pi_pi,
    ← integral_fintype_prod_eq_prod (fun v => vertexIntegrand o ρ (f v) (c v))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [weightedIntegrand, configurationSign, vertexProduct, vertexIntegrand,
    Finset.prod_mul_distrib]
  rfl

omit [T2Space M] in
/-- The integral of a product over the vertices is the product of the integrals with one
vertex. -/
theorem regionSum_vertexProduct (f : Fin m → M → (Fin 3 → (EuclideanSpace ℝ (Fin 3))) → ℝ) (A : Fin
    m → Set M) :
    regionSum o (vertexProduct f) ρ A =
      ∏ v, regionSum o (vertexProduct fun _ : Fin 1 => f v) ρ fun _ => A v := by
  simp only [regionSum_vertexProduct_eq, Fin.prod_univ_one]

omit [T2Space M] in
theorem regionSum_const_mul (F : (Fin m → M) → (Fin m × Fin 3 → (EuclideanSpace ℝ (Fin 3))) → ℝ) (k
    : ℝ)
    (A : Fin m → Set M) :
    regionSum o (fun x u => k * F x u) ρ A = k * regionSum o F ρ A := by
  simp only [regionSum_eq_sum, Finset.mul_sum, ← integral_const_mul]
  refine Finset.sum_congr rfl fun c _ => integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [weightedIntegrand]
  ring

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M]
  [CompactSpace M] in
/-- The value on a frame of the product of three forms of degree one. -/
def tripleForm (α : M → Fin 3 → (EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] ℝ) (z : M) (w : Fin 3 →
    (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  (Matrix.of fun i j => α z i (w j)).det

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
theorem slotPair_relabel (E : Diagram (Fin m) Empty) (σ : Equiv.Perm (Fin m))
    (h : Fin m × Fin 3) :
    (E.relabel σ).slotPair (σ h.1, h.2) = (σ (E.slotPair h).1, (E.slotPair h).2) := by
  apply Sum.inl_injective (β := Empty)
  rw [← Vacuum.pair_inl, relabel_pair_inl, Vacuum.pair_inl]
  rfl

omit [T2Space M] in
/-- If at the pairs of points in two regions the two-form is the sum over the edges of `E`
between them of the products of the forms of degree one of the regions, the integrals of `Γ` over
the arrangements of the regions add up to the signed number of identifications of `Γ` with the
renamings of `E` times the product of the integrals over the regions of the three forms. -/
theorem sum_regionSum_slotSum [MeasurableSpace M] [BorelSpace M] (Γ E : Diagram (Fin m) Empty)
    (hΓ : Γ.IsLoopFree)
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (A : Fin m → Set M) (hA : ∀ v, MeasurableSet (A v)) (α : Fin m → M → Fin 3 → (EuclideanSpace ℝ
        (Fin 3)) →ₗ[ℝ] ℝ)
    (lam : ℝ)
    (hη : ∀ i j, i ≠ j → ∀ z ∈ A i, ∀ w ∈ A j, z ≠ w → ∀ a b : (EuclideanSpace ℝ (Fin 3)) ×
        (EuclideanSpace ℝ (Fin 3)), η (z, w) ![a, b] =
      lam * ∑ k, ∑ l, if E.slotPair (i, k) = (j, l) then
        α i z k a.1 * α j w l b.2 - α i z k b.1 * α j w l a.2 else 0) :
    ∑ σ : Equiv.Perm (Fin m), regionSum o (Γ.configurationDensity η) ρ (fun v => A (σ v)) =
      (lam ^ Γ.tailSlots.card *
          ∏ i, regionSum o (vertexProduct fun _ : Fin 1 => tripleForm (α i)) ρ fun _ => A i) *
        ∑ σ : Equiv.Perm (Fin m), Vacuum.slotSum Γ (E.relabel σ) := by
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Equiv.inv_apply]
  rw [regionSum_congr (fun v => hA (σ⁻¹ v)) (G := fun x u =>
    (lam ^ Γ.tailSlots.card * Vacuum.slotSum Γ (E.relabel σ)) *
      vertexProduct (fun v => tripleForm (α (σ⁻¹ v))) x u)]
  · rw [regionSum_const_mul, regionSum_vertexProduct,
      Equiv.prod_comp σ⁻¹ fun i =>
        regionSum o (vertexProduct fun _ : Fin 1 => tripleForm (α i)) ρ fun _ => A i]
    ring
  · intro x u hx hinj
    refine Vacuum.configurationDensity_eq_slotSum Γ (E.relabel σ) hΓ η x u
      (fun v => α (σ⁻¹ v) (x v)) lam fun p q hpq a b => ?_
    refine (hη _ _ (σ⁻¹.injective.ne hpq) _ (hx p) _ (hx q) (hinj.ne hpq) a b).trans ?_
    refine congrArg (lam * ·) (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl)
    have h := slotPair_relabel E σ (σ⁻¹ p, k)
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h ⊢
    rw [h]
    simp only [Prod.ext_iff]
    exact and_congr_left fun _ => Equiv.eq_symm_apply σ

end Jacobi.Diagram

end
