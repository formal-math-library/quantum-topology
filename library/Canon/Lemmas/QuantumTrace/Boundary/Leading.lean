/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Boundary.EdgeTrace
import Canon.Lemmas.QuantumTrace.Lead.LeadingTerm
import Canon.Lemmas.QuantumTrace.TriangleIso
import Canon.Lemmas.QuantumTrace.StatedTraceExists

/-!
# Leading terms of the triangular decomposition of a surface with boundary

Let `ρ` be the triangular decomposition of the stated skein algebra of a triangulated surface,
with the faces read on the model triangle, and `Ξ` the triangle trace after the coactions at the
three sides (`Skein.exists_edgeTrace`).  The composite `Φ = (⨂ Ξ) ∘ ρ` has values in a tensor
power of `((CF ⊗ O) ⊗ O) ⊗ O`, which has a basis.

A stated tangle `K` is *plus normal of type `ν`* (`Skein.IsPlusNormal`) when it crosses the
inner edges vertically at different heights and has a lift to the faces whose pieces become
families of corner arcs with all states `+` when their states are replaced by `+`; `ν e` is the
pair of the numbers of points of `K` on the edge `e` counted with the states `+` and `-` (the
second number is `0` on an inner edge).  For such a tangle the coefficient of `Φ [K]` at the
tensor of the basis vectors `Z ^ (p + m) ⊗ a ^ p b ^ m` (one factor `a ^ p b ^ m` for each side)
is invertible, and every other nonzero coefficient has smaller exponents of `Z` or a power of
`b` at an inner side.  Hence `ρ` is injective as soon as the classes of plus normal tangles of
pairwise different types span the stated skein module.

## Main definitions

* `Skein.IsPlusNormal lam χ K ν`: the stated tangle `K` is plus normal of type `ν`.
* `Skein.tprodForm φ`: the product of the functionals `φ f` of the factors of a tensor power.

## Main statements

* `LinearMap.injective_of_leading_of_mem`: the criterion of the leading terms, for coordinate
  functionals.
* `Skein.IsFaceLift.eq_of_stateSum_eq`: a lift to the faces is determined by its state sums on
  the inner sides, if these are the largest possible for one lift.
* `Skein.IsTriangularDecomposition.exists_leadingCoord`: the coordinate functionals of the
  triangle, their bound on the stated tangles of the triangle and their leading terms on the
  plus normal tangles.
* `Skein.IsTriangularDecomposition.injective_of_span_isPlusNormal`: the injectivity criterion.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite Set Surface QuantumGroup

noncomputable section

universe u v t

/-- A linear map is injective as soon as it has pairwise different leading terms on a spanning
family, read through a family of linear functionals `φ l` of the target: the functional `φ (k i)`
is invertible on the image of the `i`-th vector of the family, `k` is injective with values in a
set `V` of indices, and every functional `φ l` with `l` in `V` which does not vanish on the image
of the `i`-th vector has `l = k i` or a degree `D l` below `D (k i)`. -/
theorem LinearMap.injective_of_leading_of_mem {R M N Λ ι Γ : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N] [PartialOrder Γ]
    (φ : Λ → N →ₗ[R] R) (D : Λ → Γ) (V : Set Λ) (T : M →ₗ[R] N) (x : ι → M) (k : ι → Λ)
    (hk : Function.Injective k) (hV : ∀ i, k i ∈ V)
    (hspan : Submodule.span R (Set.range x) = ⊤)
    (hlead : ∀ i, IsUnit (φ (k i) (T (x i))))
    (hlow : ∀ i, ∀ l ∈ V, φ l (T (x i)) ≠ 0 → l = k i ∨ D l < D (k i)) :
    Function.Injective T := by
  classical
  rw [injective_iff_map_eq_zero]
  intro y hy
  have hy' : y ∈ Submodule.span R (Set.range x) := hspan ▸ Submodule.mem_top
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy'
  suffices hc : c = 0 by simp [hc]
  by_contra hc
  have hs : c.support.Nonempty := Finsupp.support_nonempty_iff.2 hc
  obtain ⟨m, hm, hmax⟩ := (c.support.image fun i => D (k i)).exists_maximal (hs.image _)
  obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.1 hm
  have hsum : φ (k i₀) (T (c.sum fun i a => a • x i)) =
      ∑ i ∈ c.support, c i * φ (k i₀) (T (x i)) := by
    rw [Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_eq_mul]
  have hzero : ∀ i ∈ c.support, i ≠ i₀ → c i * φ (k i₀) (T (x i)) = 0 := by
    intro i hi hne
    by_contra h
    have h' : φ (k i₀) (T (x i)) ≠ 0 := fun h0 => h (by rw [h0, mul_zero])
    rcases hlow i _ (hV i₀) h' with heq | hlt
    · exact hne (hk heq).symm
    · exact absurd (hmax (Finset.mem_image_of_mem _ hi) hlt.le) (not_le_of_gt hlt)
  rw [hy, map_zero] at hsum
  rw [Finset.sum_eq_single_of_mem i₀ hi₀ hzero] at hsum
  have : c i₀ = 0 := by
    obtain ⟨u, hu⟩ := hlead i₀
    rw [← hu] at hsum
    exact (Units.mul_left_eq_zero u).1 hsum.symm
  exact (Finsupp.mem_support_iff.1 hi₀) this

namespace Skein

/-! ### Products of coordinates on a tensor power -/

section Coord

variable {R : Type*} [CommRing R] {ι M N : Type*} [Fintype ι] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- The linear functional on a tensor power of a module which sends a pure tensor to the
product of the values of the functionals `φ i` on its factors. -/
def tprodForm (φ : ι → M →ₗ[R] R) : (⨂[R] _ : ι, M) →ₗ[R] R :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra R ι R).compLinearMap φ)

/-- The value of the product of functionals on a pure tensor. -/
theorem tprodForm_tprod (φ : ι → M →ₗ[R] R) (x : ι → M) :
    tprodForm φ (PiTensorProduct.tprod R x) = ∏ i, φ i (x i) := by
  unfold tprodForm
  rw [PiTensorProduct.lift.tprod]
  simp [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]

/-- The product of the functionals `φ i ∘ g` is the product of the functionals `φ i` after the
tensor power of `g`. -/
theorem tprodForm_comp (φ : ι → N →ₗ[R] R) (g : M →ₗ[R] N) (z : ⨂[R] _ : ι, M) :
    tprodForm (fun i => φ i ∘ₗ g) z = tprodForm φ (PiTensorProduct.map (fun _ : ι => g) z) := by
  have h : tprodForm (fun i => φ i ∘ₗ g) =
      tprodForm φ ∘ₗ PiTensorProduct.map (fun _ : ι => g) :=
    PiTensorProduct.ext (MultilinearMap.ext fun x => by
      simp [tprodForm_tprod, PiTensorProduct.map_tprod])
  rw [h, LinearMap.comp_apply]

end Coord

/-! ### Lifts to the faces and their state sums -/

section Lift

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F : Type v} {E : Type t} {lam : IdealTriangulation S F E}
  {χ : F → ModelTriangle.{u} → S}

/-- **A lift to the faces is determined by its state sums on the inner sides**, if these are
the largest possible for one lift.  Let `L` and `K₀` be two lifts of a stated tangle to the
faces of a triangulation, and `P f` the stated tangle of the triangle with the bands of `K₀ f`
all of whose states are `+`.  If on every side of a face that lies on an inner edge the state
sums of `L f` and of `K₀ f` are those of `P f`, then `L = K₀`: the states on such a side are
all `+`, and the states on the other sides are those of the tangle. -/
theorem IsTriangularDecomposition.eq_of_mem_lifts_of_stateSum_eq
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    {K : StatedSurfaceTangle (𝓡∂ 2) S} {L K₀ P : F → StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}}
    (hL : L ∈ IsTriangularDecomposition.lifts χ K)
    (hK₀ : K₀ ∈ IsTriangularDecomposition.lifts χ K) (hP : ∀ f, (P f).1.1 = (K₀ f).1.1)
    (hplus : ∀ f, (P f).1.2 (-1) = ∅)
    (hLP : ∀ f i, ¬ lam.IsBoundaryEdge (lam.side f i) →
      (L f).stateSum (ModelTriangle.triangulation.{u}.edgeSet i) =
        (P f).stateSum (ModelTriangle.triangulation.{u}.edgeSet i))
    (hKP : ∀ f i, ¬ lam.IsBoundaryEdge (lam.side f i) →
      (K₀ f).stateSum (ModelTriangle.triangulation.{u}.edgeSet i) =
        (P f).stateSum (ModelTriangle.triangulation.{u}.edgeSet i)) : L = K₀ := by
  classical
  have := ModelTriangle.triangulation.{u}.t2Space
  set τ := ModelTriangle.triangulation.{u} with hτdef
  funext f
  obtain ⟨n, m, c, a, σP, h, hBP, heP⟩ := (P f).2
  have hBK : (K₀ f).1.1 = bandSystemSet c a := (hP f).symm.trans hBP
  have hBL : (L f).1.1 = bandSystemSet c a := ((hL.1 f).trans (hK₀.1 f).symm).trans hBK
  obtain ⟨σL, hσL⟩ := (L f).exists_labels_of_bandSystemSet_eq h hBL
  obtain ⟨σK, hσK⟩ := (K₀ f).exists_labels_of_bandSystemSet_eq h hBK
  have hσP : σP = fun _ _ => 1 := by
    funext j b
    rcases Int.units_eq_one_or (σP j b) with h1 | h1
    · exact h1
    · have hmem : a j (endParam b, 0) ∈ (P f).1.2 (-1) := by
        rw [heP]
        exact mem_bandEnds_iff.2 ⟨(j, b), h1, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
      rw [hplus] at hmem
      exact absurd hmem (notMem_empty _)
  -- a tangle with the state sum of `P f` on a side has the states `+` there
  have hinner : ∀ (T : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}) (σ : Fin m → Bool → ℤˣ),
      T.1.2 = bandEnds a σ → ∀ i : Fin 3, T.stateSum (τ.edgeSet i) = (P f).stateSum (τ.edgeSet i) →
      ∀ j b, (a j (endParam b, 0)).1 ∈ τ.edgeSet i → σ j b = 1 := by
    intro T σ hσ i hsum j b hmem
    rw [T.stateSum_eq h hσ, (P f).stateSum_eq h (hσP ▸ heP)] at hsum
    unfold paramStateSum at hsum
    have hle : ∀ e ∈ (Finset.univ : Finset (Fin m × Bool)),
        (if (a e.1 (endParam e.2, 0)).1 ∈ τ.edgeSet i then ((σ e.1 e.2 : ℤˣ) : ℤ) else 0) ≤
          if (a e.1 (endParam e.2, 0)).1 ∈ τ.edgeSet i then (((1 : ℤˣ) : ℤˣ) : ℤ) else 0 := by
      intro e _
      split_ifs
      · rcases Int.units_eq_one_or (σ e.1 e.2) with h2 | h2 <;> simp [h2]
      · exact le_rfl
    have h2 := (Finset.sum_eq_sum_iff_of_le hle).1 hsum (j, b) (Finset.mem_univ _)
    rw [if_pos hmem, if_pos hmem] at h2
    exact Units.ext h2
  have hσ : σL = σK := by
    funext j b
    obtain ⟨i, -, hi⟩ := (IdealTriangulation.mem_boundary_iff (T := τ)).1 (h.end_mem (j, b))
    by_cases hb : lam.IsBoundaryEdge (lam.side f i)
    · -- on a side that lies on the boundary the states are those of `K`
      have hχb : χ f (a j (endParam b, 0)).1 ∈ (𝓡∂ 2).boundary S := by
        have h1 : χ f (a j (endParam b, 0)).1 ∈ lam.edgeSet (lam.side f i) := by
          rw [← hχ.image_edgeSet f i]
          exact mem_image_of_mem _ hi
        exact IdealTriangulation.edgeSet_subset_boundary hb h1
      have hmemL : a j (endParam b, 0) ∈ (L f).1.2 (σL j b) := by
        rw [hσL]
        exact mem_bandEnds_iff.2 ⟨(j, b), rfl, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
      have hmemK : a j (endParam b, 0) ∈ (K₀ f).1.2 (σL j b) :=
        (hK₀.2.1 f _ _ hχb).2 ((hL.2.1 f _ _ hχb).1 hmemL)
      rw [hσK] at hmemK
      obtain ⟨e', hl', s, hs, hp'⟩ := mem_bandEnds_iff.1 hmemK
      obtain rfl : e' = (j, b) := h.eq_of_mem_endSegment ⟨s, hs, hp'⟩ (endMid_mem a (j, b))
      exact hl'.symm
    · rw [hinner (L f) σL hσL i (hLP f i hb) j b hi, hinner (K₀ f) σK hσK i (hKP f i hb) j b hi]
  exact Subtype.ext (Prod.ext (hBL.trans hBK.symm) (hσL.trans (hσ ▸ hσK.symm)))

end Lift

/-! ### Plus normal tangles and their leading terms -/

section Leading

variable {R : Type*} [CommRing R] {S : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {F : Type v} {E : Type t} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : IdealTriangulation S F E}

/-- The stated tangle `K` of the triangulated surface is *plus normal of type `ν`*, for the
characteristic maps `χ` of the faces: it is vertically transverse to all the inner edges at
once, and it has a lift `K₀` to the faces such that the stated tangles `P f` with the bands of
the pieces `K₀ f` and all states `+` are families of vertical arcs over arcs which join two
different sides of the model triangle and leave the boundary transversally.  The type `ν`
counts the ends of the pieces: on the side `i` of the face `f`, which lies on the edge
`e = lam.side f i`, the piece `K₀ f` has `(ν e).1` ends with the state `+` and `(ν e).2` ends
with the state `-`, and `(ν e).2 = 0` if `e` is an inner edge. -/
def IsPlusNormal (lam : IdealTriangulation S F E) (χ : F → ModelTriangle.{u} → S)
    (K : StatedSurfaceTangle (𝓡∂ 2) S) (ν : E → ℕ × ℕ) : Prop :=
  (K.IsJointlyVerticallyTransverse
    fun e : {e : E // ¬ lam.IsBoundaryEdge e} => lam.edgeSet e.1) ∧
  ∃ (K₀ P : F → StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}) (m : F → ℕ)
    (α : ∀ f, Fin (m f) → ℝ → ModelTriangle.{u}) (η : ∀ f, Fin (m f) → ℝ → ℝ),
    K₀ ∈ IsTriangularDecomposition.lifts χ K ∧
    (∀ f, (P f).1.1 = (K₀ f).1.1) ∧
    (∀ f, IsPlusArcFamily (P f) (α f) (η f) 1) ∧
    (∀ f j, ∃ a b : Fin 3, a ≠ b ∧ α f j 0 ∈ ModelTriangle.triangulation.{u}.edgeSet a ∧
      α f j 1 ∈ ModelTriangle.triangulation.{u}.edgeSet b) ∧
    (∀ f j, ∀ t ∈ ({0, 1} : Set ℝ), IsTransverseEnd (α f j) t) ∧
    (∀ f i, (P f).stateSum (ModelTriangle.triangulation.{u}.edgeSet i) =
        ((ν (lam.side f i)).1 : ℤ) + (ν (lam.side f i)).2 ∧
      (K₀ f).stateSum (ModelTriangle.triangulation.{u}.edgeSet i) =
        ((ν (lam.side f i)).1 : ℤ) - (ν (lam.side f i)).2) ∧
    ∀ e, ¬ lam.IsBoundaryEdge e → (ν e).2 = 0

/-- The index of the leading term of a plus normal tangle of type `ν`: in the face `f`, the
exponents `p + m` of `Z` and the monomials `a ^ p b ^ m` on the three sides, for
`(p, m) = ν (lam.side f i)`. -/
def leadIndex (lam : IdealTriangulation S F E) (ν : E → ℕ × ℕ) (f : F) :
    (((Fin 3 → ℤ) × ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))) × ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))) ×
      ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) :=
  (((fun i => ((ν (lam.side f i)).1 : ℤ) + (ν (lam.side f i)).2,
    Sum.inl (0, (ν (lam.side f 0)).1, (ν (lam.side f 0)).2)),
    Sum.inl (0, (ν (lam.side f 1)).1, (ν (lam.side f 1)).2)),
    Sum.inl (0, (ν (lam.side f 2)).1, (ν (lam.side f 2)).2))

/-- The index of the monomial of `O_{q²}(SL(2))` on the side `i` in an index of the tensor
product basis of `((CF ⊗ O) ⊗ O) ⊗ O`. -/
def sideIndex (q : (((Fin 3 → ℤ) × ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))) × ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))) ×
    ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))) : Fin 3 → (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) :=
  ![q.1.1.2, q.1.2, q.2]

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The index of the leading term has the monomial `a ^ p b ^ m` on the side `i`. -/
theorem sideIndex_leadIndex (ν : E → ℕ × ℕ) (f : F) (i : Fin 3) :
    sideIndex (leadIndex lam ν f) i =
      Sum.inl (0, (ν (lam.side f i)).1, (ν (lam.side f i)).2) := by
  fin_cases i <;> rfl

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The type of a plus normal tangle is determined by the index of its leading term. -/
theorem leadIndex_injective : Function.Injective (leadIndex lam) := by
  intro ν ν' h
  funext e
  obtain ⟨f, i, rfl⟩ := lam.side_surjective e
  have h1 := congrArg (fun q => sideIndex q i) (congrFun h f)
  simp only [sideIndex_leadIndex, Sum.inl.injEq, Prod.mk.injEq, true_and] at h1
  exact Prod.ext h1.1 h1.2

/-- **Coordinates with leading terms on the triangular decomposition.**  Let `ρ` be the
triangular decomposition of the stated skein algebra of a surface for a triangulation, with the
faces read on the model triangle.  There are linear functionals `φ j` on the stated skein
algebra of the triangle, indexed by the indices `j` of the basis of `((CF ⊗ O) ⊗ O) ⊗ O`, whose
first component is the family of the exponents of `Z` on the three sides, such that:

* for a stated tangle `T` of the triangle, and the stated tangle `P` with the bands of `T` all
  of whose states are `+`, a functional `φ j` does not vanish on the class of `T` only if its
  exponent of `Z` on every side is at most the number of the ends of `P` on this side;
* for a plus normal tangle `K` of type `ν` the product of the functionals `φ (l f)` over the
  faces `f` is invertible on `ρ [K]` for `l = leadIndex lam ν`, and every such product without a
  power of `b` on an inner side which does not vanish on `ρ [K]` has `l = leadIndex lam ν` or
  smaller exponents of `Z`. -/
theorem IsTriangularDecomposition.exists_leadingCoord [Fintype F] {w : Rˣ}
    {ρ : StatedSkein o R w⁻¹ →ₐ[R] ⨂[R] _ : F, StatedSkein ModelTriangle.orientation.{u} R w⁻¹}
    (hρ : IsTriangularDecomposition lam ModelTriangle.triangulation.{u} ρ)
    {χ : F → ModelTriangle.{u} → S}
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ) :
    ∃ φ : (((Fin 3 → ℤ) × ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))) × ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))) ×
        ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) →
        StatedSkein ModelTriangle.orientation.{u} R w⁻¹ →ₗ[R] R,
      (∀ T P : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}, P.1.1 = T.1.1 → P.1.2 (-1) = ∅ →
        ∀ j, φ j (StatedSkein.mk ModelTriangle.orientation.{u} R w⁻¹ T) ≠ 0 →
          ∀ e, j.1.1.1 e ≤ P.stateSum (ModelTriangle.triangulation.{u}.edgeSet e)) ∧
      ∀ (K : StatedSurfaceTangle (𝓡∂ 2) S) (ν : E → ℕ × ℕ), IsPlusNormal lam χ K ν →
        IsUnit (tprodForm (fun f => φ (leadIndex lam ν f)) (ρ (StatedSkein.mk o R w⁻¹ K))) ∧
        ∀ l, (∀ f i, ¬ lam.IsBoundaryEdge (lam.side f i) →
            ∃ p : ℕ, sideIndex (l f) i = Sum.inl (0, p, 0)) →
          tprodForm (fun f => φ (l f)) (ρ (StatedSkein.mk o R w⁻¹ K)) ≠ 0 →
          l = leadIndex lam ν ∨
            (fun f => (l f).1.1.1) < fun f => (leadIndex lam ν f).1.1.1 := by
  classical
  have := lam.t2Space
  have := ModelTriangle.triangulation.{u}.t2Space
  set τ := ModelTriangle.triangulation.{u} with hτdef
  obtain ⟨ψ, hψ⟩ := exists_isCornerArcPresentation.{u} R w⁻¹
  obtain ⟨Ξ, hΞ⟩ := exists_edgeTrace.{u} w hψ
  obtain ⟨-, -, χ', hχ', -, hsum⟩ := hρ
  obtain rfl : χ = χ' := hχ.eq hχ'
  set B := edgeTraceBasis.{u} (R := R) w with hB
  set Φ : StatedSkein o R w⁻¹ →ₗ[R] ⨂[R] _ : F,
      ((ChekhovFock R w τ.side ⊗[R] OqSL2 R (w⁻¹ ^ 4)) ⊗[R] OqSL2 R (w⁻¹ ^ 4)) ⊗[R]
        OqSL2 R (w⁻¹ ^ 4) :=
    (PiTensorProduct.map fun _ : F => Ξ) ∘ₗ ρ.toLinearMap with hΦ
  -- the coordinates of the image of a stated tangle transverse to the inner edges
  have hval : ∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
      (K.IsJointlyVerticallyTransverse
        fun e : {e : E // ¬ lam.IsBoundaryEdge e} => lam.edgeSet e.1) →
      ∃ hfin : (IsTriangularDecomposition.lifts χ K).Finite,
        ∀ l : F → (((Fin 3 → ℤ) × ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))) × ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))) ×
          ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)),
        tprodForm (fun f => B.coord (l f)) (Φ (StatedSkein.mk o R w⁻¹ K)) =
          ∑ L ∈ hfin.toFinset, ∏ f, B.repr
            (Ξ (StatedSkein.mk ModelTriangle.orientation.{u} R w⁻¹ (L f))) (l f) := by
    intro K hK
    have hK' := (StatedTangle.isJointlyVerticallyTransverse_congr hχ.range_cut).2 hK
    have hfin : (IsTriangularDecomposition.lifts χ K).Finite :=
      (Finite.pi' fun f =>
        StatedTangle.finite_setOf_fst_eq (Prod.map (χ f) id ⁻¹' K.1.1)).subset
          fun Q hQ f => hQ.1 f
    refine ⟨hfin, fun l => ?_⟩
    rw [hΦ, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hsum K hK',
      finsum_mem_eq_finite_toFinset_sum _ hfin, map_sum, map_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [PiTensorProduct.map_tprod, tprodForm_tprod]
    rfl
  have hconv : ∀ (l : F → (((Fin 3 → ℤ) × ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))) ×
      ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))) × ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))) (y : StatedSkein o R w⁻¹),
      tprodForm (fun f => B.coord (l f) ∘ₗ Ξ) (ρ y) = tprodForm (fun f => B.coord (l f)) (Φ y) := fun l y =>
    tprodForm_comp (fun f => B.coord (l f)) Ξ (ρ y)
  refine ⟨fun j => B.coord j ∘ₗ Ξ, fun T P hPT hplus j hne e => ?_, fun K ν hx => ?_⟩
  · obtain ⟨p, m', h1, -, h3, -⟩ := hΞ T P hPT hplus
    rw [h1 e]
    exact (h3 j.1.1.1 j.1.1.2 j.1.2 j.2 hne).1 e
  · simp only [hconv]
    obtain ⟨hK, K₀, P, m, α, η, hK₀, hPB, hpiece, hsides, htr, hcount, hinner⟩ := hx
    replace hcount : ∀ f e, (P f).stateSum (τ.edgeSet e) =
          ((ν (lam.side f e)).1 : ℤ) + (ν (lam.side f e)).2 ∧
        (K₀ f).stateSum (τ.edgeSet e) =
          ((ν (lam.side f e)).1 : ℤ) - (ν (lam.side f e)).2 := hcount
    obtain ⟨hfin, hv⟩ := hval K hK
    have hplus : ∀ f, (P f).1.2 (-1) = ∅ := fun f => (hpiece f).ends_neg_eq_empty
    have key : ∀ L ∈ IsTriangularDecomposition.lifts χ K, ∀ f, ∃ p m' : Fin 3 → ℕ,
        (∀ e, (P f).stateSum (τ.edgeSet e) = (p e : ℤ) + m' e) ∧
        (∀ e, (L f).stateSum (τ.edgeSet e) = (p e : ℤ) - m' e) ∧
        (∀ z j₀ j₁ j₂, B.repr (Ξ (StatedSkein.mk ModelTriangle.orientation.{u} R w⁻¹ (L f)))
            (((z, j₀), j₁), j₂) ≠ 0 →
          (∀ e, z e ≤ (p e : ℤ) + m' e) ∧
          ((∀ e, z e = (p e : ℤ) + m' e) → j₀ = Sum.inl (0, p 0, m' 0) ∧
            j₁ = Sum.inl (0, p 1, m' 1) ∧ j₂ = Sum.inl (0, p 2, m' 2))) ∧
        ∀ v : Rˣ, triangleTrace w ψ (StatedSkein.mk ModelTriangle.orientation.{u} R w⁻¹ (P f)) =
            (v : R) • ChekhovFock.monomial w τ.side (fun e => (P f).stateSum (τ.edgeSet e)) →
          IsUnit (B.repr (Ξ (StatedSkein.mk ModelTriangle.orientation.{u} R w⁻¹ (L f)))
            (((fun e => (p e : ℤ) + m' e, Sum.inl (0, p 0, m' 0)), Sum.inl (0, p 1, m' 1)),
              Sum.inl (0, p 2, m' 2))) := fun L hL f =>
      hΞ (L f) (P f) ((hPB f).trans ((hK₀.1 f).trans (hL.1 f).symm)) (hplus f)
    choose! pL mL h1 h2 h3 h4 using key
    -- the numbers of the lift `K₀`
    have hp1 : ∀ f e, pL K₀ f e = (ν (lam.side f e)).1 := fun f e => by
      have a1 := h1 K₀ hK₀ f e
      have a2 := h2 K₀ hK₀ f e
      have b := hcount f e
      omega
    have hp2 : ∀ f e, mL K₀ f e = (ν (lam.side f e)).2 := fun f e => by
      have a1 := h1 K₀ hK₀ f e
      have a2 := h2 K₀ hK₀ f e
      have b := hcount f e
      omega
    have hKP : ∀ f e, ¬ lam.IsBoundaryEdge (lam.side f e) →
        (K₀ f).stateSum (τ.edgeSet e) = (P f).stateSum (τ.edgeSet e) := fun f e hb => by
      rw [(hcount f e).2, (hcount f e).1, hinner _ hb]
      simp
    refine ⟨?_, fun l hlV hne => ?_⟩
    · rw [hv, Finset.sum_eq_single_of_mem K₀ (hfin.mem_toFinset.2 hK₀)]
      · rw [IsUnit.prod_univ_iff]
        intro f
        obtain ⟨v, hv'⟩ := (hpiece f).exists_unit_smul_monomial w hψ (hsides f) (htr f)
        have hu := h4 K₀ hK₀ f v hv'
        simp only [hp1, hp2] at hu
        exact hu
      · intro L hL hne
        by_contra hprod
        have hL' := hfin.mem_toFinset.1 hL
        have hfac : ∀ f, B.repr (Ξ (StatedSkein.mk ModelTriangle.orientation.{u} R w⁻¹ (L f)))
            (leadIndex lam (ν) f) ≠ 0 := fun f h0 =>
          hprod (Finset.prod_eq_zero (Finset.mem_univ f) h0)
        refine hne (IsTriangularDecomposition.eq_of_mem_lifts_of_stateSum_eq hχ hL' hK₀ hPB hplus
          (fun f e hb => ?_) hKP)
        obtain ⟨-, heq⟩ := h3 L hL' f _ _ _ _ (hfac f)
        have hall : ∀ e, ((ν (lam.side f e)).1 : ℤ) + (ν (lam.side f e)).2 =
            (pL L f e : ℤ) + mL L f e := fun e => by
          rw [← h1 L hL' f e]
          exact ((hcount f e).1).symm
        obtain ⟨e0, e1, e2⟩ := heq hall
        simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at e0 e1 e2
        have hm : mL L f e = (ν (lam.side f e)).2 := by
          fin_cases e
          · exact e0.2.symm
          · exact e1.2.symm
          · exact e2.2.symm
        rw [h2 L hL' f e, h1 L hL' f e, hm, hinner _ hb]
        simp
    · rw [hv] at hne
      obtain ⟨L, hL, hLne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hL' := hfin.mem_toFinset.1 hL
      have hfac : ∀ f, B.repr (Ξ (StatedSkein.mk ModelTriangle.orientation.{u} R w⁻¹ (L f)))
          ((((l f).1.1.1, (l f).1.1.2), (l f).1.2), (l f).2) ≠ 0 := fun f h0 =>
        hLne (Finset.prod_eq_zero (Finset.mem_univ f) h0)
      have hle : ∀ f e, (l f).1.1.1 e ≤ (leadIndex lam (ν) f).1.1.1 e := fun f e => by
        have h5 := (h3 L hL' f _ _ _ _ (hfac f)).1 e
        rw [← h1 L hL' f e, (hcount f e).1] at h5
        exact h5
      by_cases hZ : (fun f => (l f).1.1.1) = fun f => (leadIndex lam (ν) f).1.1.1
      · left
        have hj : ∀ f, (l f).1.1.2 = Sum.inl (0, pL L f 0, mL L f 0) ∧
            (l f).1.2 = Sum.inl (0, pL L f 1, mL L f 1) ∧
            (l f).2 = Sum.inl (0, pL L f 2, mL L f 2) := fun f =>
          (h3 L hL' f _ _ _ _ (hfac f)).2 fun e => by
            rw [← h1 L hL' f e, (hcount f e).1]
            exact congrFun (congrFun hZ f) e
        have hm0 : ∀ f e, ¬ lam.IsBoundaryEdge (lam.side f e) → mL L f e = 0 := by
          intro f e hb
          obtain ⟨p', hp'⟩ := hlV f e hb
          fin_cases e
          · have h6 : (l f).1.1.2 = Sum.inl (0, p', 0) := hp'
            rw [(hj f).1] at h6
            simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at h6
            exact h6.2
          · have h6 : (l f).1.2 = Sum.inl (0, p', 0) := hp'
            rw [(hj f).2.1] at h6
            simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at h6
            exact h6.2
          · have h6 : (l f).2 = Sum.inl (0, p', 0) := hp'
            rw [(hj f).2.2] at h6
            simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at h6
            exact h6.2
        have hLK : L = K₀ :=
          IsTriangularDecomposition.eq_of_mem_lifts_of_stateSum_eq hχ hL' hK₀ hPB hplus
            (fun f e hb => by
              rw [h2 L hL' f e, h1 L hL' f e, hm0 f e hb]
              simp) hKP
        subst hLK
        funext f
        refine Prod.ext (Prod.ext (Prod.ext (congrFun hZ f) ?_) ?_) ?_
        · rw [(hj f).1, hp1, hp2]
          rfl
        · rw [(hj f).2.1, hp1, hp2]
          rfl
        · rw [(hj f).2.2, hp1, hp2]
          rfl
      · right
        exact lt_of_le_of_ne (fun f e => hle f e) hZ

/-- **Injectivity of the triangular decomposition from a spanning family of plus normal
tangles.**  Let `ρ` be the triangular decomposition of the stated skein algebra of a surface for
a triangulation, with the faces read on the model triangle.  If the classes of a family of plus
normal stated tangles of pairwise different types span the stated skein module, then `ρ` is
injective: after the triangle trace and the coactions at the sides of every face, the image of
a plus normal tangle of type `ν` has an invertible coefficient at the tensor product of the
vectors `Z ^ (p + m) ⊗ a ^ p b ^ m` of the faces, which determines `ν`, and its other
coefficients have smaller exponents of `Z` or a power of `b` on an inner side. -/
theorem IsTriangularDecomposition.injective_of_span_isPlusNormal [Fintype F] {w : Rˣ}
    {ρ : StatedSkein o R w⁻¹ →ₐ[R] ⨂[R] _ : F, StatedSkein ModelTriangle.orientation.{u} R w⁻¹}
    (hρ : IsTriangularDecomposition lam ModelTriangle.triangulation.{u} ρ)
    {χ : F → ModelTriangle.{u} → S} (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    {ι : Type*} (x : ι → StatedSurfaceTangle (𝓡∂ 2) S) (ν : ι → E → ℕ × ℕ)
    (hν : Function.Injective ν) (hx : ∀ i, IsPlusNormal lam χ (x i) (ν i))
    (hspan : Submodule.span R (Set.range fun i => StatedSkein.mk o R w⁻¹ (x i)) = ⊤) :
    Function.Injective ρ := by
  obtain ⟨φ, -, hmem⟩ := hρ.exists_leadingCoord hχ
  exact LinearMap.injective_of_leading_of_mem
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
    hspan (fun i => (hmem _ _ (hx i)).1) fun i => (hmem _ _ (hx i)).2

end Leading

end Skein
