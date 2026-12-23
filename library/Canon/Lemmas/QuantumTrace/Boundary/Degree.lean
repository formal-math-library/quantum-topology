/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Boundary.Leading

/-!
# The numbers of points of the plus normal tangles of an expansion

Let `ρ` be the triangular decomposition of the stated skein algebra of a triangulated surface,
with the faces read on the model triangle.  The leading terms of the plus normal tangles
(`Skein.IsTriangularDecomposition.exists_leadingCoord`) bound the plus normal tangles which can
occur in an expansion of an element `y` of the stated skein algebra in plus normal tangles of
pairwise different types: a product of coordinate functionals whose exponents of `Z` are at
least the numbers of points of such a tangle does not vanish on `ρ y`.

When `ρ` is the triangular decomposition `ρ₁` of a cut surface after a linear map `θ` (a cut
map), and `θ y` is a sum of classes of stated tangles of the cut surface which are vertically
transverse to its inner edges, this says: every plus normal tangle of the expansion has, on
every side of every face, at most as many points as one of these stated tangles, the same one
for all the faces.

## Main statements

* `LinearMap.exists_apply_ne_zero_of_leading_of_mem`: the leading term of a linear combination
  of a family with pairwise different leading terms.
* `Skein.IsTriangularDecomposition.exists_tprodForm_apply_sum_ne_zero`: a product of coordinate
  functionals which does not vanish on the image of a combination of plus normal tangles.
* `Skein.IsTriangularDecomposition.tot_le_of_apply_eq_sum_mk`: the bound of the numbers of
  points through a cut.
-/

open scoped Manifold ContDiff TensorProduct
open Set Surface

universe u v t

/-- **The leading terms of a linear combination.**  Let a linear map `T` have pairwise different
leading terms on a family `x`, read through linear functionals `φ l` of the target: `φ (k i)` is
invertible on `T (x i)`, `k` is injective with values in a set `V`, and every `φ l` with `l` in
`V` which does not vanish on `T (x i)` has `l = k i` or a degree `D l` below `D (k i)`.  Then
for every linear combination `y` of the family and every index `i` with a nonzero coefficient
there is an index `i₀` with a nonzero coefficient whose degree `D (k i₀)` is at least `D (k i)`
and such that `φ (k i₀)` does not vanish on `T y`. -/
theorem LinearMap.exists_apply_ne_zero_of_leading_of_mem {R M N Λ ι Γ : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N] [PartialOrder Γ]
    (φ : Λ → N →ₗ[R] R) (D : Λ → Γ) (V : Set Λ) (T : M →ₗ[R] N) (x : ι → M) (k : ι → Λ)
    (hk : Function.Injective k) (hV : ∀ i, k i ∈ V)
    (hlead : ∀ i, IsUnit (φ (k i) (T (x i))))
    (hlow : ∀ i, ∀ l ∈ V, φ l (T (x i)) ≠ 0 → l = k i ∨ D l < D (k i))
    (c : ι →₀ R) {i : ι} (hi : c i ≠ 0) :
    ∃ i₀, c i₀ ≠ 0 ∧ D (k i) ≤ D (k i₀) ∧ φ (k i₀) (T (c.sum fun j a => a • x j)) ≠ 0 := by
  classical
  have hs : ((c.support.image fun j => D (k j)).filter fun d => D (k i) ≤ d).Nonempty :=
    ⟨D (k i), Finset.mem_filter.2
      ⟨Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 hi), le_rfl⟩⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_maximal hs
  obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm
  obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.1 hm1
  refine ⟨i₀, Finsupp.mem_support_iff.1 hi₀, hm2, ?_⟩
  have hsum : φ (k i₀) (T (c.sum fun j a => a • x j)) =
      ∑ j ∈ c.support, c j * φ (k i₀) (T (x j)) := by
    rw [Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, smul_eq_mul]
  have hzero : ∀ j ∈ c.support, j ≠ i₀ → c j * φ (k i₀) (T (x j)) = 0 := by
    intro j hj hne
    by_contra h
    have h' : φ (k i₀) (T (x j)) ≠ 0 := fun h0 => h (by rw [h0, mul_zero])
    rcases hlow j _ (hV i₀) h' with heq | hlt
    · exact hne (hk heq).symm
    · have hmem : D (k j) ∈ (c.support.image fun j => D (k j)).filter fun d => D (k i) ≤ d :=
        Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hj, hm2.trans hlt.le⟩
      exact absurd (hmax hmem hlt.le) (not_le_of_gt hlt)
  rw [hsum, Finset.sum_eq_single_of_mem i₀ hi₀ hzero]
  obtain ⟨u, hu⟩ := hlead i₀
  rw [← hu]
  exact fun h0 => (Finsupp.mem_support_iff.1 hi₀) ((Units.mul_left_eq_zero u).1 h0)

namespace Skein

variable {R : Type*} [CommRing R] {S : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {F : Type v} {E : Type t} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : IdealTriangulation S F E}

/-- **The leading coordinate of a combination of plus normal tangles.**  Let `ρ` be the
triangular decomposition of the stated skein algebra of a triangulated surface, with the faces
read on the model triangle, and `x i` plus normal stated tangles of pairwise different types
`ν i`.  There are linear functionals `φ j` on the stated skein algebra of the triangle, indexed
by the indices `j` of the basis of `((CF ⊗ O) ⊗ O) ⊗ O`, such that:

* for a stated tangle `T` of the triangle, and the stated tangle `P` with the bands of `T` all
  of whose states are `+`, a functional `φ j` does not vanish on the class of `T` only if its
  exponent of `Z` on every side is at most the number of the ends of `P` on this side;
* for every linear combination `y` of the classes of the `x i` and every `i` with a nonzero
  coefficient there is a family `l` of indices, one for each face, whose exponents of `Z` are
  at least the numbers of points of `x i` on the sides of the faces (the sums of the two
  components of `ν i`), such that the product of the functionals `φ (l f)` over the faces does
  not vanish on `ρ y`. -/
theorem IsTriangularDecomposition.exists_tprodForm_apply_sum_ne_zero [Fintype F] {w : Rˣ}
    {ρ : StatedSkein o R w⁻¹ →ₐ[R] ⨂[R] _ : F, StatedSkein ModelTriangle.orientation.{u} R w⁻¹}
    (hρ : IsTriangularDecomposition lam ModelTriangle.triangulation.{u} ρ)
    {χ : F → ModelTriangle.{u} → S}
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    {ι : Type*} (x : ι → StatedSurfaceTangle (𝓡∂ 2) S) (ν : ι → E → ℕ × ℕ)
    (hν : Function.Injective ν) (hx : ∀ i, IsPlusNormal lam χ (x i) (ν i)) :
    ∃ φ : (((Fin 3 → ℤ) × ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))) × ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))) ×
        ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) →
        StatedSkein ModelTriangle.orientation.{u} R w⁻¹ →ₗ[R] R,
      (∀ T P : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}, P.1.1 = T.1.1 → P.1.2 (-1) = ∅ →
        ∀ j, φ j (StatedSkein.mk ModelTriangle.orientation.{u} R w⁻¹ T) ≠ 0 →
          ∀ e, j.1.1.1 e ≤ P.stateSum (ModelTriangle.triangulation.{u}.edgeSet e)) ∧
      ∀ (c : ι →₀ R) (i : ι), c i ≠ 0 →
        ∃ l : F → (((Fin 3 → ℤ) × ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))) × ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))) ×
            ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)),
          (∀ f e, ((ν i (lam.side f e)).1 : ℤ) + (ν i (lam.side f e)).2 ≤ (l f).1.1.1 e) ∧
          tprodForm (fun f => φ (l f))
            (ρ (c.sum fun i a => a • StatedSkein.mk o R w⁻¹ (x i))) ≠ 0 := by
  obtain ⟨φ, hbound, hmem⟩ := hρ.exists_leadingCoord hχ
  refine ⟨φ, hbound, fun c i hi => ?_⟩
  obtain ⟨i₀, -, hle, hne⟩ := LinearMap.exists_apply_ne_zero_of_leading_of_mem
    (fun l : F → (((Fin 3 → ℤ) × ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))) ×
      ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))) × ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) =>
        tprodForm fun f => φ (l f))
    (fun l f => (l f).1.1.1)
    {l | ∀ f i, ¬ lam.IsBoundaryEdge (lam.side f i) →
      ∃ p : ℕ, sideIndex (l f) i = Sum.inl (0, p, 0)}
    ρ.toLinearMap (fun i => StatedSkein.mk o R w⁻¹ (x i)) (fun i => leadIndex lam (ν i))
    (fun i i' h => hν (leadIndex_injective h))
    (fun i f e hb => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hinner⟩ := hx i
      exact ⟨(ν i (lam.side f e)).1, by rw [sideIndex_leadIndex, hinner _ hb]⟩)
    (fun i => (hmem _ _ (hx i)).1) (fun i => (hmem _ _ (hx i)).2) c hi
  exact ⟨leadIndex lam (ν i₀), fun f e => hle f e, hne⟩

/-- **The numbers of points of the plus normal tangles of an expansion, through a cut.**  Let
`ρ` and `ρ₁` be the triangular decompositions of the stated skein algebras of two triangulated
surfaces with the same faces, read on the model triangle, and `θ` a linear map between the
stated skein modules with `ρ = ρ₁ ∘ θ` (the cut map, when the second surface is the first one
cut along some of its edges).  Let `x i` be plus normal stated tangles of the first surface of
pairwise different types `ν i`, and let `θ` send a linear combination of their classes to the
sum of the classes of finitely many stated tangles `W j` of the second surface, each vertically
transverse to all the inner edges at once.  Then for every `x i` with a nonzero coefficient
there is a `j` such that `W j` has a lift to the faces and `x i` has at most as many points on
every side of every face as `W j`:
the sum of the two components of `ν i` at the edge of the side `e` of the face `f` is at most
the number of the ends on this side of every stated tangle `Q` of the triangle with the bands
of the lifts of `W j` to the face `f` all of whose states are `+`. -/
theorem IsTriangularDecomposition.tot_le_of_apply_eq_sum_mk [Fintype F] {w : Rˣ}
    {ρ : StatedSkein o R w⁻¹ →ₐ[R] ⨂[R] _ : F, StatedSkein ModelTriangle.orientation.{u} R w⁻¹}
    (hρ : IsTriangularDecomposition lam ModelTriangle.triangulation.{u} ρ)
    {χ : F → ModelTriangle.{u} → S}
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    {S₁ : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
    [IsManifold (𝓡∂ 2) ∞ S₁] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {E₁ : Type*}
    {lam₁ : IdealTriangulation S₁ F E₁}
    {ρ₁ : StatedSkein o₁ R w⁻¹ →ₐ[R]
      ⨂[R] _ : F, StatedSkein ModelTriangle.orientation.{u} R w⁻¹}
    (hρ₁ : IsTriangularDecomposition lam₁ ModelTriangle.triangulation.{u} ρ₁)
    {χ₁ : F → ModelTriangle.{u} → S₁}
    (hχ₁ : lam₁.IsFaceMapFamily ModelTriangle.triangulation.{u} χ₁)
    (θ : StatedSkein o R w⁻¹ →ₗ[R] StatedSkein o₁ R w⁻¹) (hfac : ∀ z, ρ z = ρ₁ (θ z))
    {ι : Type*} (x : ι → StatedSurfaceTangle (𝓡∂ 2) S) (ν : ι → E → ℕ × ℕ)
    (hν : Function.Injective ν) (hx : ∀ i, IsPlusNormal lam χ (x i) (ν i))
    (a : ι →₀ R) {J : Type*} [Fintype J] (W : J → StatedSurfaceTangle (𝓡∂ 2) S₁)
    (hW : ∀ j, (W j).IsJointlyVerticallyTransverse
      fun e : {e : E₁ // ¬ lam₁.IsBoundaryEdge e} => lam₁.edgeSet e.1)
    (hsum : θ (a.sum fun i r => r • StatedSkein.mk o R w⁻¹ (x i)) =
      ∑ j, StatedSkein.mk o₁ R w⁻¹ (W j))
    {i : ι} (hi : a i ≠ 0) :
    ∃ j, (IsTriangularDecomposition.lifts χ₁ (W j)).Nonempty ∧
      ∀ (f : F) (Q : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}),
        Q.1.1 = Prod.map (χ₁ f) id ⁻¹' (W j).1.1 → Q.1.2 (-1) = ∅ →
        ∀ e, ((ν i (lam.side f e)).1 : ℤ) + (ν i (lam.side f e)).2 ≤
          Q.stateSum (ModelTriangle.triangulation.{u}.edgeSet e) := by
  classical
  obtain ⟨φ, hbound, hex⟩ := hρ.exists_tprodForm_apply_sum_ne_zero hχ x ν hν hx
  obtain ⟨l, hle, hne⟩ := hex a i hi
  rw [hfac, hsum, map_sum, map_sum] at hne
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨-, -, χ₁', hχ₁', -, hsum₁⟩ := hρ₁
  obtain rfl : χ₁ = χ₁' := hχ₁.eq hχ₁'
  have hK' := (StatedTangle.isJointlyVerticallyTransverse_congr hχ₁.range_cut).2 (hW j)
  have hfin : (IsTriangularDecomposition.lifts χ₁ (W j)).Finite :=
    (Finite.pi' fun f =>
      StatedTangle.finite_setOf_fst_eq (Prod.map (χ₁ f) id ⁻¹' (W j).1.1)).subset
        fun Q hQ f => hQ.1 f
  rw [hsum₁ _ hK', finsum_mem_eq_finite_toFinset_sum _ hfin, map_sum] at hj
  obtain ⟨L, hL, hLne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  refine ⟨j, ⟨L, hfin.mem_toFinset.1 hL⟩, fun f Q hQ hplus e => ?_⟩
  rw [tprodForm_tprod] at hLne
  have hf : φ (l f) (StatedSkein.mk ModelTriangle.orientation.{u} R w⁻¹ (L f)) ≠ 0 := fun h0 =>
    hLne (Finset.prod_eq_zero (Finset.mem_univ f) h0)
  exact (hle f e).trans
    (hbound (L f) Q (hQ.trans ((hfin.mem_toFinset.1 hL).1 f).symm) hplus _ hf e)

end Skein
