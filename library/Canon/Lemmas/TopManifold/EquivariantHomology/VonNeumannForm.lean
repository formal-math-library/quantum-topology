/-
The L²-signature of a four-manifold by the intersection form over a von Neumann algebra.
-/
import Canon.Lemmas.TopManifold.EquivariantHomology.Coefficients.IntersectionForm
import Canon.Lemmas.TopManifold.EquivariantHomology.Rank
import Canon.Lemmas.TopologicalFour.LTwoSignature.VonNeumann.LinearEquations
import Canon.Lemmas.TopologicalFour.LTwoSignature.VonNeumann.Spanning

/-!
# The intersection form over the von Neumann algebra of a group

Let `V` be a compact oriented 4-manifold with a cocycle in a PTFA group `Γ`, and let `𝒩` be the von
Neumann algebra of `Γ`.  Linear equations over the group algebra have no further solutions over `𝒩`,
up to factors that are no divisors of zero.  So the intersection form on `H₂(V; 𝒩)` has the same
signature as that on `H₂(V; ℤ[Γ])`, and this is the `L²`-signature of `V`.

## Main results

* `TopManifold.EquivariantHomology.IsGenerating.vonNeumann`,
  `TopManifold.EquivariantHomology.exists_isExtendGenerating`: generating families over `𝒩`.
* `TopManifold.EquivariantHomology.isEquivariantL2Signature_iff_isTraceSignature`,
  `TopManifold.isEquivariantL2Signature_iff_vonNeumannForm`: the signature.
-/

open CategoryTheory Simplicial AlgebraicTopology GroupRing
open TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open TopologicalFour TopologicalFour.InfiniteRank TopologicalFour.LTwo
open GroupVonNeumann Published2.GroupVonNeumann Bicommutant
open scoped nonZeroDivisors

noncomputable section

namespace TopManifold.EquivariantHomology

variable {V : Type} [TopologicalSpace V] {Γ : Type} [Group Γ] {a : singularCochain V Γ 1} {n k : ℕ}

/-- Cycles that generate the homology over the fractions of the group algebra also generate the
homology over the von Neumann algebra, up to factors that are no divisors of zero. -/
theorem IsGenerating.vonNeumann (hΓ : HasFolnerSets Γ) [NoZeroDivisors (MonoidAlgebra ℂ Γ)]
    {x : Fin k → CoverChain ℂ V Γ (n + 1)} (hx : IsGenerating ℂ a x) :
    IsExtendGenerating (groupInclusion Γ).toRingHom a
      fun i => extendChain (groupInclusion Γ).toRingHom (x i) := by
  classical
  set ι := (groupInclusion Γ).toRingHom with hι
  refine ⟨fun i => by rw [extendBoundary_extendChain, hx.1, map_zero], fun c hc => ?_⟩
  let K := c.support.biUnion fun σ => (simplexBoundary ℂ a σ).support
  obtain ⟨u, hu, m, b, hb, hub⟩ := exists_mul_eq_sum_of_sum_mul_eq_zero hΓ
    (Matrix.of fun (σ : c.support) (τ : K) => simplexBoundary ℂ a σ.1 τ.1) (v := fun σ => c σ.1)
    fun τ => by
      have h := DFunLike.congr_fun hc τ.1
      rw [extendBoundary, Finsupp.linearCombination_apply, Finsupp.sum,
        Finsupp.finsetSum_apply] at h
      exact (Finset.sum_coe_sort c.support fun σ =>
        c σ * groupInclusion Γ (simplexBoundary ℂ a σ τ.1)).trans h
  let β : c.support → CoverChain ℂ V Γ (n + 1) := fun j => ∑ σ, Finsupp.single σ.1 (b j σ)
  have hβ : ∀ j, coverBoundary ℂ a n (β j) = 0 := fun j => Finsupp.ext fun τ => by
    have h0 : coverBoundary ℂ a n (β j) τ = ∑ σ, b j σ * simplexBoundary ℂ a σ.1 τ := by
      simp [β, coverBoundary, Finsupp.finsetSum_apply]
    rw [h0]
    by_cases hτ : τ ∈ K
    · exact congrFun (hb j) ⟨τ, hτ⟩
    · refine Finset.sum_eq_zero fun σ _ => ?_
      rw [Finsupp.notMem_support_iff.1 fun h => hτ (Finset.mem_biUnion.2 ⟨σ.1, σ.2, h⟩), mul_zero]
  have hc' : u • c = ∑ j, m j • extendChain ι (β j) := by
    have h0 : c = ∑ σ : c.support, Finsupp.single σ.1 (c σ.1) :=
      c.sum_single.symm.trans (Finset.sum_coe_sort c.support fun σ => Finsupp.single σ (c σ)).symm
    conv_lhs => rw [h0]
    simp only [β, Finset.smul_sum, Finsupp.smul_single, smul_eq_mul, hub, map_sum,
      extendChain_single, Finsupp.single_finsetSum]
    exact Finset.sum_comm
  choose r hr d w hw using fun j => hx.2 (β j) (hβ j)
  obtain ⟨v, hv, q, hq⟩ := (isTracialVector_delta Γ).exists_mul_eq_mul m (fun j => ι (r j))
    fun j => groupInclusion_mem_nonZeroDivisors hΓ (hr j)
  refine ⟨v * u, mul_mem hv hu, fun i => ∑ j, q j * ι (d j i), ∑ j, q j • extendChain ι (w j), ?_⟩
  simp only [map_sum, map_smul, extendBoundary_extendChain, ← hw, map_sub, extendChain_smul]
  rw [mul_smul, hc']
  simp only [Finset.smul_sum, smul_sub, smul_smul, hq, Finset.sum_sub_distrib, Finset.sum_smul]
  rw [Finset.sum_comm]

variable [CompactSpace V] (hV : IsTopologicalManifold 4 V) (hΓ : Group.IsPolyTorsionFreeAbelian Γ)
  (ha : IsGroupCocycle a)
include hV hΓ ha

/-- Finitely many cycles with coefficients in the von Neumann algebra generate the homology, up to
factors that are no divisors of zero. -/
theorem exists_isExtendGenerating (n : ℕ) :
    ∃ (k : ℕ) (x : Fin k → ((TopCat.toSSet.obj (TopCat.of V)) _⦋n + 1⦌ →₀
      (algebra Γ).toStarSubalgebra)), IsExtendGenerating (groupInclusion Γ).toRingHom a x := by
  have := uniqueProds_of_isPolyTorsionFreeAbelian hΓ
  have hF := hasFolnerSets_of_isPolyTorsionFreeAbelian hΓ
  obtain ⟨k, x, hx⟩ := exists_isGenerating hV hF ha n
  exact ⟨k, _, (hx.complex hF).vonNeumann hF⟩

/-- **The `L²`-signature** of a compact oriented 4-manifold over a PTFA group is the signature of
the intersection form on the homology with coefficients in the von Neumann algebra: the matrix of
the form on cycles that generate the homology is hermitian, and its signature for the trace is that
of the manifold. -/
theorem isEquivariantL2Signature_iff_isTraceSignature {z : singularChain V 4}
    (hz : IsRelativeFundamentalCycle z)
    {x : Fin k → ((TopCat.toSSet.obj (TopCat.of V)) _⦋2⦌ →₀ (algebra Γ).toStarSubalgebra)}
    (hx : IsExtendGenerating (groupInclusion Γ).toRingHom a x)
    {h : Matrix (Fin k) (Fin k) (algebra Γ).toStarSubalgebra}
    (hh : ∀ i j, IsExtendIntersectionNumber (groupInclusion Γ).toRingHom a z (x i) (x j) (h i j))
    {s : ℝ} :
    h.IsHermitian ∧ (IsEquivariantL2Signature a z s ↔ IsTraceSignature (groupTrace Γ) h s) := by
  have := uniqueProds_of_isPolyTorsionFreeAbelian hΓ
  have hF := hasFolnerSets_of_isPolyTorsionFreeAbelian hΓ
  obtain ⟨Λ, hΛ, hΛ0, hΛr⟩ := exists_extendForm (ι := (groupInclusion Γ).toRingHom)
    groupInclusion_adjointElement hV ha hz
  let x' : Fin k → (extendBoundary (groupInclusion Γ).toRingHom a 1).ker := fun i => ⟨x i, hx.1 i⟩
  have hx' : h = Matrix.of fun i j => Λ (x' j) (x' i) :=
    Matrix.ext fun i j => (hΛr (x' i) (x' j) _).1 (hh i j)
  obtain ⟨m, y, hy⟩ := exists_isGenerating hV hF ha 1
  have hY := (hy.complex hF).vonNeumann hF
  let y' : Fin m → (extendBoundary (groupInclusion Γ).toRingHom a 1).ker := fun i => ⟨_, hY.1 i⟩
  choose r hr using fun i j => (existsUnique_isIntersectionNumber hV ha hz (hy.1 i) (hy.1 j)).exists
  have hy' : (Matrix.of r).map (groupInclusion Γ) = Matrix.of fun i j => Λ (y' j) (y' i) :=
    Matrix.ext fun i j => (hΛr (y' i) (y' j) _).1 ((hr i j).extend groupInclusion_adjointElement)
  have h1 : groupTrace Γ 1 = 1 := by
    rw [← map_one (groupInclusion Γ), groupTrace_groupInclusion]
    simp
  refine ⟨hx' ▸ Matrix.IsHermitian.ext fun i j => (hΛ _ _).symm, ?_⟩
  rw [(isEquivariantL2Signature_iff_isL2Signature hV ha hz hΓ hy (h := Matrix.of r) hr).2,
    isL2Signature_iff_isTraceSignature, hx', hy']
  have hxy := fun i => IsExtendGenerating.exists_smul hΛ0 (x := y') hY (x' i)
  have hyx := fun i => IsExtendGenerating.exists_smul hΛ0 (x := x') hx (y' i)
  have h2 := IsTraceSignature.gram (τ := groupTrace Γ) (Λ := Λ) (x := x') (y := y') (s := s)
    (isTracialVector_delta Γ) (fun _ => rfl) h1 hΛ hyx hxy
  have h3 := IsTraceSignature.gram (τ := groupTrace Γ) (Λ := Λ) (x := y') (y := x') (s := s)
    (isTracialVector_delta Γ) (fun _ => rfl) h1 hΛ hxy hyx
  exact ⟨h3, h2⟩

end TopManifold.EquivariantHomology

namespace TopManifold

open EquivariantHomology

/-- **The `L²`-signature is that of the intersection form on `H₂(V; 𝒩)`**, for the von Neumann
algebra `𝒩` of a PTFA group `Γ`.  Let `V` be a compact 4-manifold with a cocycle `a` in `Γ` and a
relative fundamental cycle `z`.  The number `s` is `tr_Γ (p₊(h)) - tr_Γ (p₋(h))` for the matrix `h`
of the equivariant intersection form on cycles `x i` with coefficients in `𝒩` that generate
`H₂(V; 𝒩)` up to factors that are no divisors of zero. -/
theorem isEquivariantL2Signature_iff_vonNeumannForm {V : Type} [TopologicalSpace V] [CompactSpace V]
    {Γ : Type} [Group Γ] {a : singularCochain V Γ 1} {z : singularChain V 4} {s : ℝ}
    (hV : IsTopologicalManifold 4 V) (hΓ : Group.IsPolyTorsionFreeAbelian Γ) (ha : IsGroupCocycle a)
    (hz : IsRelativeFundamentalCycle z) :
    IsEquivariantL2Signature a z s ↔ ∃ (k : ℕ)
      (x : Fin k → ((TopCat.toSSet.obj (TopCat.of V)) _⦋2⦌ →₀ (algebra Γ).toStarSubalgebra))
      (h : Matrix (Fin k) (Fin k) (algebra Γ).toStarSubalgebra),
        IsExtendGenerating (groupInclusion Γ).toRingHom a x ∧
        (∀ i j, IsExtendIntersectionNumber (groupInclusion Γ).toRingHom a z (x i) (x j) (h i j)) ∧
        s = ∑ i, ‖(positiveSubspace (matrixOperator h)).starProjection (inj _ i (delta 1))‖ ^ 2 -
          ∑ i, ‖(positiveSubspace (-matrixOperator h)).starProjection (inj _ i (delta 1))‖ ^ 2 := by
  constructor
  · intro hs
    obtain ⟨k, x, hx⟩ := exists_isExtendGenerating hV hΓ ha 1
    obtain ⟨Λ, -, -, hΛ⟩ := exists_extendForm (ι := (groupInclusion Γ).toRingHom)
      groupInclusion_adjointElement hV ha hz
    have hh := fun i j => (hΛ ⟨x i, hx.1 i⟩ ⟨x j, hx.1 j⟩ _).2 rfl
    obtain ⟨-, he⟩ := isEquivariantL2Signature_iff_isTraceSignature hV hΓ ha hz hx (s := s)
      (h := Matrix.of fun i j => Λ ⟨x j, hx.1 j⟩ ⟨x i, hx.1 i⟩) hh
    exact ⟨k, x, _, hx, hh, ((isTraceSignature_iff_positiveSubspace fun _ => rfl).1 (he.1 hs)).2⟩
  · rintro ⟨k, x, h, hx, hh, hs⟩
    obtain ⟨hherm, he⟩ := isEquivariantL2Signature_iff_isTraceSignature hV hΓ ha hz hx (s := s) hh
    exact he.2 ((isTraceSignature_iff_positiveSubspace fun _ => rfl).2 ⟨hherm, hs⟩)

end TopManifold

end
