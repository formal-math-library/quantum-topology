/-
Injectivity of the face trace of a surface without boundary.
-/
import Canon.Lemmas.QuantumTrace.Lead.LeadingTerm
import Canon.Lemmas.Skein.Bridge.Algebra
import Canon.Lemmas.Skein.MulticurveBasis
import Canon.Lemmas.Skein.QuantumTorus
import Canon.Lemmas.Surface.IdealRealization.Hausdorff
import Canon.Lemmas.Surface.NormalCurve.Exists
import Canon.Lemmas.Surface.NormalCurve.Unique

/-!
# Injectivity of the face trace

A face trace of a surface without boundary with a smooth ideal triangulation, the homomorphism
which a quantum trace assigns to the surface, is injective (Bonahon–Wong, *Quantum traces*,
Proposition 29).

The proof is the one of the source, read on the Kauffman bracket skein algebra of framed links
through the bridge map `Skein.exists_algHom_skeinModule_coarseStatedSkein`.  The classes of the
multicurves are a basis of that algebra (`Skein.exists_basis_curveClass_smoothMulticurveClass`).
Every class of multicurves has a member in normal position with respect to the triangulation
(`Surface.IdealTriangulation.IsNormalCurve.exists_mem`); the face trace of its vertical band
has an invertible coefficient at the monomial whose exponents are the numbers of its points on
the edges, and all its other monomials have smaller exponents
(`Skein.IsFaceTrace.repr_apply_mk_of_isNormalCurve`); and these numbers determine the class
(`Surface.IdealTriangulation.IsNormalCurve.mk_eq_mk`).  A linear map with pairwise different
leading terms on a spanning family is injective (`LinearMap.injective_of_leading`).

## Main statements

* `LinearMap.injective_of_leading`: the criterion of the leading terms.
* `Skein.IsFaceTrace.injective_comp_bridge`: a face trace composed with a bridge map is
  injective on the Kauffman bracket skein algebra of the thickened surface.
* `Skein.IsFaceTrace.injective`: a face trace is injective on the skein algebra of stated
  tangles of a surface without boundary.
-/

open scoped Manifold ContDiff
open MulOpposite

/-- A linear map is injective as soon as it has pairwise different leading terms on a spanning
family: with respect to a basis `b` of the target indexed by a partially ordered set, the image
of the `i`-th vector of the family has an invertible coefficient at `k i`, all its other
nonzero coefficients are at indices below `k i`, and `k` is injective. -/
theorem LinearMap.injective_of_leading {R M N Λ ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [PartialOrder Λ] (b : Module.Basis Λ R N)
    (T : M →ₗ[R] N) (x : ι → M) (k : ι → Λ) (hk : Function.Injective k)
    (hspan : Submodule.span R (Set.range x) = ⊤)
    (hlead : ∀ i, IsUnit (b.repr (T (x i)) (k i)))
    (hlow : ∀ i l, b.repr (T (x i)) l ≠ 0 → l ≤ k i) : Function.Injective T := by
  classical
  rw [injective_iff_map_eq_zero]
  intro y hy
  have hy' : y ∈ Submodule.span R (Set.range x) := hspan ▸ Submodule.mem_top
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy'
  suffices hc : c = 0 by simp [hc]
  by_contra hc
  have hs : c.support.Nonempty := Finsupp.support_nonempty_iff.2 hc
  obtain ⟨m, hm, hmax⟩ := (c.support.image k).exists_maximal (hs.image k)
  obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.1 hm
  have hsum : b.repr (T (c.sum fun i a => a • x i)) (k i₀) =
      ∑ i ∈ c.support, c i * b.repr (T (x i)) (k i₀) := by
    rw [Finsupp.sum, map_sum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hzero : ∀ i ∈ c.support, i ≠ i₀ → c i * b.repr (T (x i)) (k i₀) = 0 := by
    intro i hi hne
    by_contra h
    have h' : b.repr (T (x i)) (k i₀) ≠ 0 := fun h0 => h (by rw [h0, mul_zero])
    have hle := hlow i _ h'
    have hge := hmax (Finset.mem_image_of_mem k hi) hle
    exact hne (hk (le_antisymm hge hle))
  rw [hy, map_zero, Finsupp.zero_apply] at hsum
  rw [Finset.sum_eq_single_of_mem i₀ hi₀ hzero] at hsum
  have : c i₀ = 0 := by
    obtain ⟨u, hu⟩ := hlead i₀
    rw [← hu] at hsum
    exact (Units.mul_left_eq_zero u).1 hsum.symm
  exact (Finsupp.mem_support_iff.1 hi₀) this

namespace Skein

namespace IsFaceTrace

variable {R : Type*} [CommRing R] {w : Rˣ} {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  [BoundarylessManifold (𝓡∂ 2) S] {o : Manifold.Orientation (𝓡∂ 2) S} {F E : Type*}
  [Fintype F] {lam : Surface.IdealTriangulation S F E}
  {T : (CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side)}

/-- **The face trace on the multicurve basis.**  For a surface without boundary with a smooth
ideal triangulation a face trace composed with a bridge map, an algebra map from the Kauffman
bracket skein algebra of the thickened surface to the skein algebra of stated tangles which
sends the class of a framed link to the class of the stated tangle with the same points, is
injective.  The classes of the multicurves are a basis of the skein algebra; each class of
multicurves has a member in normal position, the face trace of its vertical band has its
leading monomial at the numbers of its points on the edges, and these numbers determine the
class. -/
theorem injective_comp_bridge [T2Space S] (hT : IsFaceTrace w o lam T) (h : lam.IsSmooth (𝓡∂ 2) o)
    (B : SkeinModule (thickenedOrientation o) R (w⁻¹ ^ 2) →ₐ[R] CoarseStatedSkein o R (w⁻¹ ^ 2))
    (hB : ∀ (L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (K : StatedSurfaceTangle (𝓡∂ 2) S),
      K.1.1 = (L : Set (S × ℝ)) →
        B (SkeinModule.mk (thickenedOrientation o) R (w⁻¹ ^ 2) L) =
          CoarseStatedSkein.mk o R (w⁻¹ ^ 2) K) :
    Function.Injective fun x : SkeinModule (thickenedOrientation o) R (w⁻¹ ^ 2) =>
      (T (op (B x)) : ChekhovFock R w lam.side) := by
  classical
  have := lam.t2Space
  obtain ⟨b, hb⟩ := exists_basis_curveClass_smoothMulticurveClass o R (w⁻¹ ^ 2)
  -- a normal member of every class, its framed link and its stated tangle
  have hex : ∀ c : Surface.SmoothMulticurveClass S, ∃ (C : Set S) (k : E → ℤ)
      (K : StatedSurfaceTangle (𝓡∂ 2) S), C ∈ c ∧ lam.IsNormalCurve C k ∧
      K.1.1 = C ×ˢ Set.Icc (-1 : ℝ) 1 ∧ B (b c) = CoarseStatedSkein.mk o R (w⁻¹ ^ 2) K := by
    intro c
    obtain ⟨C, hCc, k, hk⟩ := Surface.IdealTriangulation.IsNormalCurve.exists_mem h c
    obtain ⟨n, γ, hγ, hd, rfl⟩ := Surface.SmoothMulticurveClass.isSmoothMulticurve_of_mem hCc
    obtain ⟨L, hL, -⟩ := exists_framedLink_isFramingOf_prod_Icc (fun i => (hγ i).1) hd
    obtain ⟨K, hK⟩ := L.exists_statedSurfaceTangle
    refine ⟨_, k, K, hCc, hk, hK.trans hL, ?_⟩
    rw [hb c _ hCc, curveClass_eq_mk_of_coe_eq o R _ hL]
    exact hB L K hK
  choose C k K hCc hk hK hBb using hex
  let T' : SkeinModule (thickenedOrientation o) R (w⁻¹ ^ 2) →ₗ[R] ChekhovFock R w lam.side :=
    (ChekhovFock.balanced w lam.side).val.toLinearMap ∘ₗ T.toLinearMap ∘ₗ
      (MulOpposite.opLinearEquiv R).toLinearMap ∘ₗ B.toLinearMap
  have hTb : ∀ c, T' (b c) =
      (T (op (CoarseStatedSkein.mk o R (w⁻¹ ^ 2) (K c))) : ChekhovFock R w lam.side) :=
    fun c => by
      show ((T (op (B (b c))) : ChekhovFock R w lam.side)) = _
      rw [hBb c]
  have hinj : Function.Injective k := fun c c' hcc' => by
    obtain ⟨h₁, e₁⟩ := hCc c
    obtain ⟨h₂, e₂⟩ := hCc c'
    rw [← e₁, ← e₂]
    exact Surface.IdealTriangulation.IsNormalCurve.mk_eq_mk h h₁ h₂ (hk c) (hcc' ▸ hk c')
  exact LinearMap.injective_of_leading (QuantumTorus.basis w (Surface.edgeForm lam.side)) T'
    (fun c => b c) k hinj b.span_eq
    (fun c => by
      rw [hTb c]
      exact (hT.repr_apply_mk_of_isNormalCurve h (hk c) (hK c)).1)
    (fun c => by
      rw [hTb c]
      exact (hT.repr_apply_mk_of_isNormalCurve h (hk c) (hK c)).2)

/-- **Injectivity of the face trace.**  A face trace of a surface without boundary with a smooth
ideal triangulation is injective: every element of the skein algebra of stated tangles comes
from the Kauffman bracket skein algebra of the thickened surface, on which the face trace is
injective. -/
theorem injective (hT : IsFaceTrace w o lam T) (h : lam.IsSmooth (𝓡∂ 2) o) :
    Function.Injective T := by
  have := lam.t2Space
  obtain ⟨B, hBs, hB⟩ := exists_algHom_skeinModule_coarseStatedSkein o R (w⁻¹ ^ 2)
  have hinj := hT.injective_comp_bridge h B hB
  intro x y hxy
  obtain ⟨x', hx'⟩ := hBs (unop x)
  obtain ⟨y', hy'⟩ := hBs (unop y)
  have h1 : x' = y' := hinj (by
    show ((T (op (B x')) : ChekhovFock R w lam.side)) = (T (op (B y')) : ChekhovFock R w lam.side)
    rw [hx', hy', op_unop, op_unop, hxy])
  have h2 : unop x = unop y := by rw [← hx', ← hy', h1]
  exact unop_injective h2

end IsFaceTrace

end Skein
