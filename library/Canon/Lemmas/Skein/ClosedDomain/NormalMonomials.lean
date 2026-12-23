/-
Greatest monomials of normal curves, and normal curves bound no disc.
-/
import Canon.Lemmas.QuantumTrace.FaceTraceExists
import Canon.Lemmas.Skein.ClosedDomain.CurveLeading
import Canon.Lemmas.Skein.ClosedDomain.TrivialComponents
import Canon.Lemmas.Skein.OrderlyGeneration.NormalGenerators

/-!
# Normal curves and their greatest monomials

## Main results

* `Skein.exists_linearMap_isUnit_repr_curveClass`: the greatest monomials of the normal curves,
  through one map.
* `Surface.IdealTriangulation.isNormalCurve_empty`: the empty set is in normal position, with the
  edge numbers `0`.
* `Surface.IdealTriangulation.IsNormalSystem.not_boundsSmoothDisk_range`: a normal curve bounds no
  disc.
-/

open scoped Manifold ContDiff
open MulOpposite Set Surface

universe u v t

noncomputable section

namespace Skein

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S] {F : Type v} {E : Type t} [Fintype F]

/-- **The greatest monomials of the normal curves, through one map.**  For a smooth ideal
triangulation `lam` of a surface without boundary there is a linear map from the Kauffman
bracket skein algebra at `A = w⁻²` to the quantum torus of `lam` which reverses products and
sends the class of every subset in normal position to an element with an invertible coefficient
at the monomial of its edge numbers and all other monomials below it. -/
theorem exists_linearMap_isUnit_repr_curveClass {R : Type*} [CommRing R] (w : Rˣ) [T2Space S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (lam : Surface.IdealTriangulation S F E)
    (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃ T : SkeinModule (thickenedOrientation o) R (w⁻¹ ^ 2) →ₗ[R]
        QuantumTorus R w (Surface.edgeForm lam.side),
      (∀ x y, T (x * y) = T y * T x) ∧
      ∀ (C : Set S) (k : E → ℤ), lam.IsNormalCurve C k →
        IsUnit ((QuantumTorus.basis w (Surface.edgeForm lam.side)).repr
          (T (curveClass o R (w⁻¹ ^ 2) C)) k) ∧
        ∀ l, (QuantumTorus.basis w (Surface.edgeForm lam.side)).repr
          (T (curveClass o R (w⁻¹ ^ 2) C)) l ≠ 0 → l ≤ k := by
  obtain ⟨Tr, hTr⟩ := IsQuantumTrace.exists_forall_isFaceTrace.{u, v, t} w
  set T₀ := Tr S o F E lam h with hT₀
  have hT : IsFaceTrace w o lam T₀ := hTr S o F E lam h
  obtain ⟨B, -, hB⟩ := exists_algHom_skeinModule_coarseStatedSkein o R (w⁻¹ ^ 2)
  let T : SkeinModule (thickenedOrientation o) R (w⁻¹ ^ 2) →ₗ[R]
      QuantumTorus R w (Surface.edgeForm lam.side) :=
    (ChekhovFock.balanced w lam.side).val.toLinearMap ∘ₗ T₀.toLinearMap ∘ₗ
      (MulOpposite.opLinearEquiv R).toLinearMap ∘ₗ B.toLinearMap
  have hTapply : ∀ x, T x = (T₀ (op (B x)) : ChekhovFock R w lam.side) := fun _ => rfl
  refine ⟨T, fun x y => ?_, fun C k hC => hT.repr_curveClass_of_isNormalCurve h B hB hC⟩
  rw [hTapply, hTapply, hTapply, map_mul, op_mul, map_mul]
  rfl

end Skein

namespace Surface

namespace IdealTriangulation

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {F : Type v} {E : Type t} {lam : IdealTriangulation S F E}

/-- The empty set is in normal position, with the edge numbers `0`. -/
theorem isNormalCurve_empty : lam.IsNormalCurve (∅ : Set S) 0 :=
  ⟨0, fun a => a.elim0,
    { contMDiff := fun a => a.elim0
      periodic := fun a => a.elim0
      mfderiv_ne_zero := fun a => a.elim0
      eq_imp := fun a => a.elim0
      isInteriorPoint := fun a => a.elim0
      exists_mem_edgeSet := fun a => a.elim0
      isEdgeTransverse := fun a => a.elim0
      hasNoReturn := fun a => a.elim0 },
    (iUnion_of_empty _).symm, fun e => by simp⟩

variable [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S] [T2Space S] [Fintype F]

/-- **A normal curve bounds no disc.**  No curve of a normal curve system of a smooth ideal
triangulation of a surface without boundary bounds a smooth disc of the surface. -/
theorem IsNormalSystem.not_boundsSmoothDisk_range {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) {n : ℕ} {γ : Fin n → ℝ → S} (hγ : lam.IsNormalSystem γ)
    (i : Fin n) : ¬ BoundsSmoothDisk (range (γ i)) := by
  intro hd
  obtain ⟨T, -, hT⟩ := Skein.exists_linearMap_isUnit_repr_curveClass (R := ℤ) 1 o lam h
  -- the curve alone, in normal position
  have hC : lam.IsNormalCurve (range (γ i))
      fun e => ((range (γ i) ∩ lam.edgeSet e).ncard : ℤ) :=
    ⟨1, fun _ => γ i, hγ.single i, (iUnion_const _).symm, fun e => rfl⟩
  obtain ⟨hu, -⟩ := hT _ _ hC
  -- its class is a multiple of the unit, whose monomials are below `0`
  have hone : Skein.curveClass o ℤ ((1 : ℤˣ)⁻¹ ^ 2) (∅ : Set S) = 1 := by
    rw [Skein.curveClass_of_forall_isInteriorPoint o ℤ _ (C := (∅ : Set S)) (fun _ h => h.elim),
      Set.empty_prod, Skein.FramedLink.ofSet_empty]
    rfl
  obtain ⟨-, h0⟩ := hT _ _ (isNormalCurve_empty (lam := lam))
  rw [hone] at h0
  rw [Skein.curveClass_of_boundsSmoothDisk o ℤ _ hd, map_neg, map_smul, map_neg, map_smul,
    Finsupp.neg_apply, Finsupp.smul_apply] at hu
  have hne : (Skein.QuantumTorus.basis (1 : ℤˣ) (Surface.edgeForm lam.side)).repr (T 1)
      (fun e => ((range (γ i) ∩ lam.edgeSet e).ncard : ℤ)) ≠ 0 := by
    intro h0'
    rw [h0', smul_zero, neg_zero] at hu
    exact not_isUnit_zero hu
  have hle := h0 _ hne
  -- but the curve meets an edge
  obtain ⟨t, e, hte⟩ := hγ.exists_mem_edgeSet i
  have hfin : (range (γ i) ∩ lam.edgeSet e).Finite :=
    (finite_iUnion_range_inter_iUnion_edgeSet hγ.toIsCurveSystem hγ.isEdgeTransverse).subset
      fun x hx => ⟨mem_iUnion.2 ⟨i, hx.1⟩, mem_iUnion.2 ⟨e, hx.2⟩⟩
  have hpos : 0 < (range (γ i) ∩ lam.edgeSet e).ncard :=
    (Set.ncard_pos hfin).2 ⟨γ i t, mem_range_self t, hte⟩
  have := hle e
  simp only [Pi.zero_apply] at this
  omega

end IdealTriangulation

end Surface
