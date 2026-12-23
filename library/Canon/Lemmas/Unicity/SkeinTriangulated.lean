/-
The skein algebra of a smoothly triangulated surface at a root of unity: prime, finite over its
centre, with the PI-degree of the balanced Chekhov–Fock algebra.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CentralityGeneral
import Canon.Lemmas.Skein.OrderlyGeneration.NormalGenerators
import Canon.Lemmas.Skein.OrderlyGeneration.Triangulated
import Canon.Lemmas.Surface.NormalRealisation.CornerNumbers
import Canon.Lemmas.Unicity.BalancedGeneration

/-!
# The skein algebra of a smoothly triangulated surface at a root of unity

Let `lam` be a smooth ideal triangulation of a surface `S` without boundary, and `ξ` a complex
root of unity.  The quantum trace of `lam` embeds the Kauffman bracket skein algebra `K` of the
thickened surface at `A = ξ⁻²`, reversing products, in the balanced Chekhov–Fock algebra of `lam`
with parameter `ξ`, and the classes of the multicurves have pairwise different leading monomials
there, given by the numbers of points of a multicurve in normal position on the edges.

Suppose that every family of corner numbers which gives one number to every edge is realised by
a curve system in normal position.  Then:

* `K` is a prime ring, being embedded in a domain;
* `K` is a finitely generated module over its centre: finitely many simple closed curves in
  normal position generate the edge numbers, and the square of the Chebyshev polynomial `T_N` of
  a simple closed curve is central, for `N` the order of `A⁴`;
* every irreducible representation of the balanced Chekhov–Fock algebra has dimension the
  PI-degree of `K`: both algebras have the same rank over their centres.

## Main results

* `Skein.exists_linearMap_basis_hasLeading`: the quantum trace with its leading terms.
* `Skein.SkeinAlgebra.isPrimeRing_and_finite_center_and_dim_eq_piDegree`: the three properties.
-/

open scoped Manifold ContDiff
open MulOpposite Set Surface Polynomial

universe u v t

noncomputable section

namespace Skein

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S] {F : Type v} {E : Type t} [Fintype F]

/-- **The quantum trace with its leading terms.**  Let `lam` be a smooth ideal triangulation of a
surface without boundary, with finitely many edges, `R` a nontrivial commutative ring and `w` a
unit of `R`.  There are a linear map `T` from the Kauffman bracket skein algebra of the thickened
surface at `A = w⁻²` to the quantum torus of the edge form of `lam` with parameter `w`, a basis
`b` of the skein algebra indexed by the isotopy classes of multicurves, and exponents `κ c`,
such that: `T` sends `1` to `1`, carries a product to the product of the images in the opposite
order and takes its values in the balanced subalgebra; the `κ c` are pairwise different, and `T (b c)` has the
leading term `e (κ c)` for the total degree; and the vector of the numbers of points on the edges
of every curve system in normal position is one of the `κ c`. -/
theorem exists_linearMap_basis_hasLeading {R : Type*} [CommRing R] [Nontrivial R] (w : Rˣ)
    [Fintype E] [T2Space S] (o : Manifold.Orientation (𝓡∂ 2) S) (lam : Surface.IdealTriangulation S F E)
    (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃ (T : SkeinModule (thickenedOrientation o) R (w⁻¹ ^ 2) →ₗ[R]
        QuantumTorus R w (Surface.edgeForm lam.side))
      (b : Module.Basis (Surface.SmoothMulticurveClass S) R
        (SkeinModule (thickenedOrientation o) R (w⁻¹ ^ 2)))
      (κ : Surface.SmoothMulticurveClass S → E → ℤ),
      T 1 = 1 ∧ (∀ x y, T (x * y) = T y * T x) ∧ (∀ x, T x ∈ ChekhovFock.balanced w lam.side) ∧
      Function.Injective κ ∧ (∀ c, QuantumTorus.HasLeading (totalDegree E) (T (b c)) (κ c)) ∧
      ∀ (C : Set S) (k : E → ℤ), lam.IsNormalCurve C k → k ∈ Set.range κ := by
  obtain ⟨Tr, hTr⟩ := IsQuantumTrace.exists_forall_isFaceTrace.{u, v, t} w
  set T₀ := Tr S o F E lam h with hT₀
  have hT : IsFaceTrace w o lam T₀ := hTr S o F E lam h
  obtain ⟨B, -, hB⟩ := exists_algHom_skeinModule_coarseStatedSkein o R (w⁻¹ ^ 2)
  obtain ⟨b, hb⟩ := exists_basis_curveClass_smoothMulticurveClass o R (w⁻¹ ^ 2)
  let T : SkeinModule (thickenedOrientation o) R (w⁻¹ ^ 2) →ₗ[R]
      QuantumTorus R w (Surface.edgeForm lam.side) :=
    (ChekhovFock.balanced w lam.side).val.toLinearMap ∘ₗ T₀.toLinearMap ∘ₗ
      (MulOpposite.opLinearEquiv R).toLinearMap ∘ₗ B.toLinearMap
  have hTapply : ∀ x, T x = (T₀ (op (B x)) : ChekhovFock R w lam.side) := fun _ => rfl
  have hex : ∀ c : Surface.SmoothMulticurveClass S, ∃ (C : Set S) (k : E → ℤ),
      C ∈ c ∧ lam.IsNormalCurve C k := fun c => by
    obtain ⟨C, hCc, k, hk⟩ := Surface.IdealTriangulation.IsNormalCurve.exists_mem h c
    exact ⟨C, k, hCc, hk⟩
  choose C κ hCc hκ using hex
  have hinj : Function.Injective κ := fun c c' hcc' => by
    obtain ⟨h₁, e₁⟩ := hCc c
    obtain ⟨h₂, e₂⟩ := hCc c'
    rw [← e₁, ← e₂]
    exact Surface.IdealTriangulation.IsNormalCurve.mk_eq_mk h h₁ h₂ (hκ c) (hcc' ▸ hκ c')
  have hlead : ∀ c, QuantumTorus.HasLeading (totalDegree E) (T (b c)) (κ c) := fun c => by
    rw [hb c _ (hCc c)]
    exact hT.hasLeading_curveClass h B hB (hκ c)
  refine ⟨T, b, κ, ?_, fun x y => ?_, fun x => ?_, hinj, hlead, fun C k hC => ?_⟩
  · rw [hTapply, map_one, op_one, map_one]
    rfl
  · rw [hTapply, hTapply, hTapply, map_mul, op_mul, map_mul]
    rfl
  · rw [hTapply]
    exact (T₀ (op (B x))).2
  · exact QuantumTorus.exists_eq_of_hasLeading hinj hlead
      (x := curveClass o R (w⁻¹ ^ 2) C) (hT.hasLeading_curveClass h B hB hC)

/-- **The skein algebra of a smoothly triangulated surface at a root of unity.**  Let `lam` be a
smooth ideal triangulation of a surface without boundary, such that every family of corner
numbers `x` which gives one number `k e` to every edge, by `k (side f j) = x f j + x f (j + 1)`,
is realised by a curve system in normal position which meets every edge `e` in `k e` points.
Let `ξ` be a complex root of unity.  Then the Kauffman bracket skein algebra of the thickened
surface at `A = ξ⁻²` is a prime ring and a finitely generated module over its centre, and every
irreducible representation of the balanced Chekhov–Fock algebra of `lam` with parameter `ξ` has
dimension the PI-degree of the skein algebra. -/
theorem SkeinAlgebra.isPrimeRing_and_finite_center_and_dim_eq_piDegree [T2Space S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (lam : Surface.IdealTriangulation S F E)
    (h : lam.IsSmooth (𝓡∂ 2) o)
    (hreal : ∀ (k : E → ℤ) (x : F → Fin 3 → ℕ),
      (∀ f j, k (lam.side f j) = x f j + x f (j + 1)) → ∃ C, lam.IsNormalCurve C k)
    (ξ : ℂˣ) (hξ : IsOfFinOrder ξ) :
    IsPrimeRingB (SkeinModule (thickenedOrientation o) ℂ (ξ⁻¹ ^ 2)) ∧
      Module.Finite (Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ (ξ⁻¹ ^ 2)))
        (SkeinModule (thickenedOrientation o) ℂ (ξ⁻¹ ^ 2)) ∧
      ∀ x : MatrixRep.Irrep ℂ (ChekhovFock.balanced ξ lam.side),
        x.dim = Ring.piDegreeB (SkeinModule (thickenedOrientation o) ℂ (ξ⁻¹ ^ 2)) := by
  classical
  have := lam.t2Space
  have := lam.finite_edges
  have := Fintype.ofFinite E
  obtain ⟨T, b, κ, hT1, hTmul, hTL, hκ, hlead, hnormal⟩ :=
    exists_linearMap_basis_hasLeading ξ o lam h
  have hTinj : Function.Injective T := QuantumTorus.injective_of_hasLeading hκ hlead
  -- the skein algebra is prime
  have hprime : IsPrimeRingB (SkeinModule (thickenedOrientation o) ℂ (ξ⁻¹ ^ 2)) := by
    refine ⟨⟨⟨1, 0, fun h10 => ?_⟩⟩, fun x y hxy => ?_⟩
    · have h1 : T 1 = 0 := by rw [h10, map_zero]
      rw [hT1, ← QuantumTorus.e_zero] at h1
      exact QuantumTorus.e_ne_zero 0 h1
    have h1 : T y * T x = 0 := by
      rw [← hTmul, ← mul_one x, hxy 1, map_zero]
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inr (hTinj (h2.trans (map_zero T).symm))
    · exact Or.inl (hTinj (h2.trans (map_zero T).symm))
  -- the skein algebra is finite over its centre
  have hfin : Module.Finite (Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ (ξ⁻¹ ^ 2)))
      (SkeinModule (thickenedOrientation o) ℂ (ξ⁻¹ ^ 2)) := by
    obtain ⟨m, γ, hγ, hgen⟩ :=
      Surface.IdealTriangulation.exists_isNormalSystem_closure_of_cornerNumbers
        (fun C k hC => hC.exists_cornerNumbers h) hreal
    have hA : IsOfFinOrder (((ξ⁻¹ ^ 2 : ℂˣ) : ℂ) ^ 4) := by
      have h1 : IsOfFinOrder ((ξ⁻¹ ^ 2) ^ 4 : ℂˣ) := (hξ.inv.pow).pow
      have h2 := (Units.coeHom ℂ).isOfFinOrder h1
      rwa [Units.coeHom_apply, Units.val_pow_eq_pow_val] at h2
    have hN : 0 < orderOf (((ξ⁻¹ ^ 2 : ℂˣ) : ℂ) ^ 4) := hA.orderOf_pos
    refine finite_of_isNormalSystem_of_forall_aeval_chebyshev_mem o lam h ξ γ hγ hgen
      (N := 2 * orderOf (((ξ⁻¹ ^ 2 : ℂˣ) : ℂ) ^ 4)) (Nat.mul_pos two_pos hN) _ fun j => ?_
    obtain ⟨c, hinj, hsm, himm, hrange⟩ := exists_circle_of_periodic
      ((hγ j).contMDiff 0) ((hγ j).periodic 0) ((hγ j).mfderiv_ne_zero 0)
      fun t t' htt' => ((hγ j).eq_imp 0 0 t t' htt').2
    rw [← hrange]
    have hcen := KCF.aeval_chebyshev_sq_curveClass_mem_center
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) o (ξ⁻¹ ^ 2) hN (IsPrimitiveRoot.orderOf _)
      c hinj hsm himm
    have hC : Chebyshev.C ℂ ((2 * orderOf (((ξ⁻¹ ^ 2 : ℂˣ) : ℂ) ^ 4) : ℕ) : ℤ) =
        Chebyshev.C ℂ (orderOf (((ξ⁻¹ ^ 2 : ℂˣ) : ℂ) ^ 4) : ℤ) ^ 2 - 2 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Chebyshev.C_mul, Chebyshev.C_two]
      simp
    rw [hC, map_sub]
    exact Subalgebra.sub_mem _ hcen (by
      rw [show (2 : ℂ[X]) = Polynomial.C 2 from rfl, aeval_C]
      exact Subalgebra.algebraMap_mem _ _)
  refine ⟨hprime, hfin, fun x => ?_⟩
  rw [ChekhovFock.irrep_balanced_dim_eq_piDegree ξ hξ lam.side x]
  exact (ChekhovFock.piDegree_eq_piDegree_balanced_of_cornerNumbers hξ hprime
    (fun x y => Or.inr (hTmul x y)) hκ hlead hTL fun k x hk =>
      let ⟨C, hC⟩ := hreal k x hk
      hnormal C k hC).symm

end Skein
