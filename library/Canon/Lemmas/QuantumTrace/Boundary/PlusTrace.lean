/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Boundary.Degree

/-!
# The quantum trace on plus normal tangles without states `-`

Let `TrS` be the quantum trace of the stated skein algebra of a triangulated surface, with the
faces read on the model triangle.  Split over the faces, `TrS [K]` is the sum over the lifts of
`K` to the faces of the tensor products of the triangle traces of the pieces, and the triangle
trace of a stated tangle of the triangle is a multiple of the monomial whose exponents are its
sums of states on the three sides.

For a plus normal tangle `K` none of whose ends has the state `-`, the lift with all states `+`
is the only one whose pieces have the largest sums of states, the numbers of points of `K` on
the edges.  So `TrS [K]` has an invertible coefficient at the monomial of these numbers and its
other monomials have smaller exponents; and `TrS` is injective on the span of the classes of
such tangles of pairwise different types.

## Main statements

* `Skein.IsStatedQuantumTrace.exists_faceSplit_eq`: the quantum trace, split over the faces, is
  the tensor power of the triangle trace after the triangular decomposition.
* `Skein.IsStatedQuantumTrace.isUnit_repr_and_le_of_isPlusNormal`: the leading monomial of the
  quantum trace of a plus normal tangle without states `-`.
* `Skein.IsStatedQuantumTrace.eq_zero_of_mem_span_isPlusNormal`: the quantum trace is injective
  on the span of the classes of plus normal tangles without states `-` of pairwise different
  types.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite Set Surface

noncomputable section

universe u v t

namespace Skein

variable {R : Type*} [CommRing R] {S : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {F : Type v} {E : Type t} [Fintype F] {w : Rˣ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : IdealTriangulation S F E}
  {TrS : (StatedSkein o R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side)}

/-- **The quantum trace through a presentation of the triangle.**  Let `TrS` be the quantum
trace of the stated skein algebra of a triangulated surface, the faces being read on the model
triangle, and `ψ` the presentation of the stated skein algebra of the model triangle by the
corner arcs.  There is a triangular decomposition `ρ` such that the splitting of `TrS x` over
the faces is the tensor power of the triangle trace read through `ψ`, applied to `ρ x`. -/
theorem IsStatedQuantumTrace.exists_faceSplit_eq
    (hTr : IsStatedQuantumTrace w ModelTriangle.orientation.{u} lam
      ModelTriangle.triangulation.{u} TrS)
    {ψ : TriangleAlgebra R w⁻¹ ≃ₐ[R] StatedSkein ModelTriangle.orientation.{u} R w⁻¹}
    (hψ : IsCornerArcPresentation w⁻¹ ψ) :
    ∃ ρ : StatedSkein o R w⁻¹ →ₐ[R] ⨂[R] _ : F, StatedSkein ModelTriangle.orientation.{u} R w⁻¹,
      IsTriangularDecomposition lam ModelTriangle.triangulation.{u} ρ ∧
      ∀ x : StatedSkein o R w⁻¹,
        ChekhovFock.faceSplit w lam.side
            (IdealTriangulation.side_unit_injective ModelTriangle.triangulation.{u})
            (TrS (op x) : ChekhovFock R w lam.side) =
          PiTensorProduct.map (fun _ : F => triangleTrace w ψ) (ρ x) := by
  obtain ⟨ρ, trT, hρ, hval, hcomm⟩ := hTr
  obtain rfl := hval.eq_cornerHom_comp ModelTriangle.isSmooth_triangulation.{u} ψ hψ
  refine ⟨ρ, hρ, fun x => ?_⟩
  rw [← IsStatedQuantumTrace.map_val_faceHom w lam ModelTriangle.triangulation.{u}, hcomm x,
    ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  rfl

/-- **The leading monomial of the quantum trace of a plus normal tangle without states `-`.**
Let `TrS` be the quantum trace of the stated skein algebra of a triangulated surface, the faces
being read on the model triangle, and `K` a plus normal stated tangle of type `ν` with no end of
state `-`, so that the second components of `ν` vanish.  Then `TrS [K]` has an invertible
coefficient at the monomial whose exponents are the numbers of points of `K` on the edges, the
first components of `ν`, and every monomial of `TrS [K]` has exponents at most these numbers. -/
theorem IsStatedQuantumTrace.isUnit_repr_and_le_of_isPlusNormal
    (hTr : IsStatedQuantumTrace w ModelTriangle.orientation.{u} lam
      ModelTriangle.triangulation.{u} TrS)
    {χ : F → ModelTriangle.{u} → S}
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    {K : StatedSurfaceTangle (𝓡∂ 2) S} {ν : E → ℕ × ℕ} (hK : IsPlusNormal lam χ K ν)
    (hplus : ∀ e, (ν e).2 = 0) :
    IsUnit ((QuantumTorus.basis w (Surface.edgeForm lam.side)).repr
        (TrS (op (StatedSkein.mk o R w⁻¹ K)) : ChekhovFock R w lam.side)
        fun e => ((ν e).1 : ℤ)) ∧
      ∀ l, (QuantumTorus.basis w (Surface.edgeForm lam.side)).repr
        (TrS (op (StatedSkein.mk o R w⁻¹ K)) : ChekhovFock R w lam.side) l ≠ 0 →
        l ≤ fun e => ((ν e).1 : ℤ) := by
  classical
  have := lam.t2Space
  have := ModelTriangle.triangulation.{u}.t2Space
  set τ := ModelTriangle.triangulation.{u} with hτdef
  have hs : Function.Injective (τ.side ()) := IdealTriangulation.side_unit_injective τ
  have hbij : Function.Bijective (τ.side ()) := ⟨hs, Finite.injective_iff_surjective.1 hs⟩
  obtain ⟨ψ, hψ⟩ := exists_isCornerArcPresentation.{u} R w⁻¹
  obtain ⟨ρ, ⟨-, -, χ', hχ', -, hsum⟩, hsplit⟩ := hTr.exists_faceSplit_eq hψ
  obtain rfl : χ = χ' := hχ.eq hχ'
  obtain ⟨hKt, K₀, P, m, α, η, hK₀, hPB, hpiece, hsides, htr, hcount, -⟩ := hK
  replace hcount : ∀ f i, (P f).stateSum (τ.edgeSet (τ.side () i)) =
        ((ν (lam.side f i)).1 : ℤ) + (ν (lam.side f i)).2 ∧
      (K₀ f).stateSum (τ.edgeSet (τ.side () i)) =
        ((ν (lam.side f i)).1 : ℤ) - (ν (lam.side f i)).2 := hcount
  have hKt' := (StatedTangle.isJointlyVerticallyTransverse_congr hχ.range_cut).2 hKt
  -- the lift of the definition has all states `+`
  have hP : ∀ f, (P f).1.2 (-1) = ∅ := fun f => (hpiece f).ends_neg_eq_empty
  have hcover : (𝓡∂ 2).boundary ModelTriangle.{u} ⊆ ⋃ i : Fin 3, τ.edgeSet (τ.side () i) :=
    fun d hd => by
      obtain ⟨i, x, hx, rfl⟩ := (IdealTriangulation.mem_boundary_unit_iff τ).1 hd
      exact mem_iUnion.2 ⟨i, τ.faceMap_mem_edgeSet (f := ()) hx⟩
  obtain rfl : K₀ = P := funext fun f =>
    StatedTangle.eq_of_stateSum_eq (hPB f).symm (hP f)
      (fun i : Fin 3 => τ.edgeSet (τ.side () i)) hcover fun i => by
        rw [(hcount f i).1, (hcount f i).2, hplus]
        simp
  have hk : ∀ f i, (K₀ f).stateSum (τ.edgeSet (τ.side () i)) = ((ν (lam.side f i)).1 : ℤ) :=
    fun f i => by
      rw [(hcount f i).1, hplus]
      simp
  have hB : ∀ L ∈ IsTriangularDecomposition.lifts χ K, ∀ f, (L f).1.1 = (K₀ f).1.1 :=
    fun L hL f => (hL.1 f).trans (hK₀.1 f).symm
  have hfin : (IsTriangularDecomposition.lifts χ K).Finite :=
    (Finite.pi' fun f =>
      StatedTangle.finite_setOf_fst_eq (Prod.map (χ f) id ⁻¹' K.1.1)).subset fun Q hQ f => hQ.1 f
  -- the value of the triangle trace on every stated tangle of the triangle
  have hφ : ∀ T₀ : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}, ∃ c : R,
      triangleTrace w ψ (StatedSkein.mk ModelTriangle.orientation.{u} R w⁻¹ T₀) =
        c • ChekhovFock.monomial w τ.side fun e => T₀.stateSum (τ.edgeSet e) := fun T₀ =>
    StatedSkein.exists_cornerHom_op_symm_mk_of_isVerticalArc w hs ψ hψ
      (fun k ε ε' => exists_isVerticalArc_mem_edgeSet ModelTriangle.isSmooth_triangulation k ε ε')
      T₀
  choose c hc using hφ
  -- the weight of a lift
  have hwt : ∀ L ∈ IsTriangularDecomposition.lifts χ K, ∃ kL : E → ℤ,
      ∀ f, facePullback lam.side τ.side f kL = fun e => (L f).stateSum (τ.edgeSet e) :=
    fun L hL => exists_facePullback_eq lam.side hbij
      (fun f e => (L f).stateSum (τ.edgeSet e))
      (fun f g i j hij => StatedTangle.IsFaceLift.stateSum_eq hχ hL hij)
  choose! kL hkL using hwt
  have hkLside : ∀ L ∈ IsTriangularDecomposition.lifts χ K, ∀ f i,
      kL L (lam.side f i) = (L f).stateSum (τ.edgeSet (τ.side () i)) := fun L hL f i => by
    rw [← facePullback_side lam.side hs f (kL L) i, hkL L hL f]
  have hval : (TrS (op (StatedSkein.mk o R w⁻¹ K)) : ChekhovFock R w lam.side) =
      ∑ L ∈ hfin.toFinset, (∏ f, c (L f)) • ChekhovFock.monomial w lam.side (kL L) := by
    apply ChekhovFock.faceSplit_injective w lam.side hs lam.side_surjective
    rw [hsplit, hsum K hKt', finsum_mem_eq_finite_toFinset_sum _ hfin, map_sum, map_sum]
    refine Finset.sum_congr rfl fun L hL => ?_
    have hL' := hfin.mem_toFinset.1 hL
    rw [PiTensorProduct.map_tprod, map_smul, ChekhovFock.faceSplit_monomial]
    simp only [hc, hkL L hL']
    rw [MultilinearMap.map_smul_univ]
  have hrepr : ∀ l, (QuantumTorus.basis w (Surface.edgeForm lam.side)).repr
      (TrS (op (StatedSkein.mk o R w⁻¹ K)) : ChekhovFock R w lam.side) l =
        ∑ L ∈ hfin.toFinset, if kL L = l then ∏ f, c (L f) else 0 := by
    intro l
    rw [hval, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [map_smul, Finsupp.smul_apply, ChekhovFock.monomial_eq_e, QuantumTorus.repr_e,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hkK₀ : kL K₀ = fun e => ((ν e).1 : ℤ) := by
    funext e
    obtain ⟨f, i, rfl⟩ := lam.side_surjective e
    rw [hkLside K₀ hK₀, hk]
  refine ⟨?_, fun l hl => ?_⟩
  · rw [hrepr, Finset.sum_eq_single_of_mem K₀ (hfin.mem_toFinset.2 hK₀), if_pos hkK₀]
    · rw [IsUnit.prod_univ_iff]
      intro f
      obtain ⟨u, hu⟩ := (hpiece f).exists_unit_smul_monomial w hψ (hsides f) (htr f)
      change _ = (u : R) • ChekhovFock.monomial w τ.side fun e =>
        (K₀ f).stateSum (τ.edgeSet e) at hu
      have h1 := congrArg (fun x => (QuantumTorus.basis w (Surface.edgeForm τ.side)).repr x
        fun e => (K₀ f).stateSum (τ.edgeSet e)) ((hc (K₀ f)).symm.trans hu)
      simp only [map_smul, Finsupp.smul_apply, ChekhovFock.monomial_eq_e, smul_eq_mul] at h1
      rw [QuantumTorus.repr_e, Finsupp.single_eq_same, mul_one, mul_one] at h1
      rw [h1]
      exact u.isUnit
    · intro L hL hne
      rw [if_neg]
      intro hkLk
      have hL' := hfin.mem_toFinset.1 hL
      refine hne (funext fun f => StatedTangle.eq_of_stateSum_eq (hB L hL' f) (hP f)
        (fun i : Fin 3 => τ.edgeSet (τ.side () i)) hcover fun i => ?_)
      rw [← hkLside L hL', hkLk, hk]
  · rw [hrepr l] at hl
    obtain ⟨L, hL, hLne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
    have hL' := hfin.mem_toFinset.1 hL
    have hkLl : kL L = l := by
      by_contra h
      exact hLne (if_neg h)
    intro e
    obtain ⟨f, i, rfl⟩ := lam.side_surjective e
    rw [← hkLl, hkLside L hL']
    exact (StatedTangle.stateSum_le_of_fst_eq (hB L hL' f) (hP f) _).trans_eq (hk f i)

/-- **The traces of the plus normal tangles without states `-` are linearly independent.**  Let
`TrS` be the quantum trace of the stated skein algebra of a triangulated surface, the faces being
read on the model triangle, and `x i` plus normal stated tangles of pairwise different types
`ν i` with no end of state `-`.  A combination of the classes of the `x i` on which `TrS`
vanishes has all its coefficients zero: the leading monomials are pairwise different. -/
theorem IsStatedQuantumTrace.eq_zero_of_apply_sum_isPlusNormal_eq_zero
    (hTr : IsStatedQuantumTrace w ModelTriangle.orientation.{u} lam
      ModelTriangle.triangulation.{u} TrS)
    {χ : F → ModelTriangle.{u} → S}
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    {ι : Type*} (x : ι → StatedSurfaceTangle (𝓡∂ 2) S) (ν : ι → E → ℕ × ℕ)
    (hν : Function.Injective ν) (hx : ∀ i, IsPlusNormal lam χ (x i) (ν i))
    (hplus : ∀ i e, (ν i e).2 = 0) (c : ι →₀ R)
    (h0 : TrS (op (c.sum fun i a => a • StatedSkein.mk o R w⁻¹ (x i))) = 0) : c = 0 := by
  classical
  by_contra hc
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hc
  obtain ⟨i₀, -, -, hne⟩ := LinearMap.exists_apply_ne_zero_of_leading_of_mem
    (fun l : E → ℤ => (QuantumTorus.basis w (Surface.edgeForm lam.side)).coord l)
    id Set.univ
    ((Subalgebra.val _).toLinearMap ∘ₗ TrS.toLinearMap ∘ₗ (opLinearEquiv R).toLinearMap)
    (fun i => StatedSkein.mk o R w⁻¹ (x i)) (fun i e => ((ν i e).1 : ℤ))
    (fun i i' h => hν (funext fun e => Prod.ext (Nat.cast_injective (R := ℤ) (congrFun h e))
      ((hplus i e).trans (hplus i' e).symm)))
    (fun _ => Set.mem_univ _)
    (fun i => (hTr.isUnit_repr_and_le_of_isPlusNormal hχ (hx i) (hplus i)).1)
    (fun i l _ hl => (hTr.isUnit_repr_and_le_of_isPlusNormal hχ (hx i) (hplus i)).2 l hl
      |>.eq_or_lt)
    c (Finsupp.mem_support_iff.1 hi)
  refine hne ?_
  change (QuantumTorus.basis w (Surface.edgeForm lam.side)).coord _
    ((TrS (op (c.sum fun i a => a • StatedSkein.mk o R w⁻¹ (x i))) :
      ChekhovFock R w lam.side)) = 0
  rw [h0]
  simp

/-- **The quantum trace is injective on the plus normal tangles without states `-`.**  Let
`TrS` be the quantum trace of the stated skein algebra of a triangulated surface, the faces
being read on the model triangle, and `x i` plus normal stated tangles of pairwise different
types `ν i` with no end of state `-`.  An element of the span of the classes of the `x i` on
which `TrS` vanishes is zero: the leading monomials of the `TrS [x i]` are pairwise
different. -/
theorem IsStatedQuantumTrace.eq_zero_of_mem_span_isPlusNormal
    (hTr : IsStatedQuantumTrace w ModelTriangle.orientation.{u} lam
      ModelTriangle.triangulation.{u} TrS)
    {χ : F → ModelTriangle.{u} → S}
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    {ι : Type*} (x : ι → StatedSurfaceTangle (𝓡∂ 2) S) (ν : ι → E → ℕ × ℕ)
    (hν : Function.Injective ν) (hx : ∀ i, IsPlusNormal lam χ (x i) (ν i))
    (hplus : ∀ i e, (ν i e).2 = 0) {y : StatedSkein o R w⁻¹}
    (hy : y ∈ Submodule.span R (Set.range fun i => StatedSkein.mk o R w⁻¹ (x i)))
    (h0 : TrS (op y) = 0) : y = 0 := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
  rw [hTr.eq_zero_of_apply_sum_isPlusNormal_eq_zero hχ x ν hν hx hplus c h0]
  simp

end Skein
