/-
The leading term of the quantum trace of the image of a Chebyshev–Frobenius homomorphism.
-/
import Canon.Lemmas.Unicity.SkeinTriangulated

/-!
# Leading terms of a Chebyshev–Frobenius homomorphism on a triangulated surface

Let `lam` be a smooth ideal triangulation of a surface without boundary and `T` a quantum trace
for it: a linear map from the skein algebra to the quantum torus of the edges which reverses
products and under which the class of a curve system in normal position with the edge numbers
`k` has the leading term `e k`.  A Chebyshev–Frobenius homomorphism of degree `N` threads the
Chebyshev polynomial `T_N` along each curve of the system, and `T_N` is monic of degree `N`, so
under `T` the image of that class has the leading exponent `N • k`.

## Main results

* `Skein.QuantumTorus.hasLeading_map_prod_ofFn`: leading terms of the image of an ordered
  product under a map which reverses products.
* `Skein.IsFaceTrace.hasLeading_map_curveClass`: the leading term of the quantum trace of the
  image under a Chebyshev–Frobenius homomorphism of the class of a normal curve system.
-/

open scoped Manifold ContDiff
open MulOpposite Set Surface Polynomial

universe u v t

noncomputable section

namespace Skein

namespace QuantumTorus

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {σ : Λ →+ Λ →+ ℤ}
  {ℓ : Λ →+ ℤ}

/-- **Leading terms of a reversed product.**  Let `τ` be a map from a monoid to a quantum torus
which sends `1` to `1` and reverses products.  If the images of the `x i` have the leading terms
`e (a i)`, the image of their ordered product has the leading term `e (∑ i, a i)`. -/
theorem hasLeading_map_prod_ofFn {A : Type*} [Monoid A] (τ : A → QuantumTorus R q σ)
    (h1 : τ 1 = 1) (hmul : ∀ x y, τ (x * y) = τ y * τ x) :
    ∀ {n : ℕ} (x : Fin n → A) (a : Fin n → Λ), (∀ i, HasLeading ℓ (τ (x i)) (a i)) →
      HasLeading ℓ (τ (List.ofFn x).prod) (∑ i, a i) := by
  intro n
  induction n with
  | zero =>
    intro x a _
    rw [List.ofFn_zero, List.prod_nil, h1, Finset.univ_eq_empty, Finset.sum_empty]
    exact hasLeading_one
  | succ n ih =>
    intro x a h
    rw [List.ofFn_succ, List.prod_cons, hmul, Fin.sum_univ_succ]
    rw [show a 0 + ∑ i : Fin n, a i.succ = ∑ i : Fin n, a i.succ + a 0 from add_comm _ _]
    exact (ih (fun i => x i.succ) (fun i => a i.succ) fun i => h i.succ).mul (h 0)

end QuantumTorus

variable {R : Type*} [CommRing R] {w : Rˣ} {S : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  [BoundarylessManifold (𝓡∂ 2) S] [T2Space S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v}
  {E : Type t} [Fintype F] {lam : Surface.IdealTriangulation S F E}
  {T : (CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side)}

/-- **The leading term of the trace of the image of a Chebyshev–Frobenius homomorphism.**  Let
`T` be a face trace of a smooth ideal triangulation `lam` of a surface without boundary, `B` a
bridge map, and `Ch` a Chebyshev–Frobenius homomorphism of positive degree `N` to the skein
algebra at `A = w⁻²`.  If `C` is a curve system in normal position which meets the edge `e` in
`k e` points, the image under `Ch` of the class of `C` has the leading term `e (N • k)` in the
Chekhov–Fock algebra, for the total degree. -/
theorem IsFaceTrace.hasLeading_map_curveClass [Fintype E] [Nontrivial R]
    (hT : IsFaceTrace w o lam T) (h : lam.IsSmooth (𝓡∂ 2) o)
    (B : SkeinModule (thickenedOrientation o) R (w⁻¹ ^ 2) →ₐ[R] CoarseStatedSkein o R (w⁻¹ ^ 2))
    (hB : ∀ (L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (K : StatedSurfaceTangle (𝓡∂ 2) S),
      K.1.1 = (L : Set (S × ℝ)) →
        B (SkeinModule.mk (thickenedOrientation o) R (w⁻¹ ^ 2) L) =
          CoarseStatedSkein.mk o R (w⁻¹ ^ 2) K)
    {ε : Rˣ} {N : ℕ} (hN : 0 < N)
    {Ch : SkeinModule (thickenedOrientation o) R ε →ₐ[R]
      SkeinModule (thickenedOrientation o) R (w⁻¹ ^ 2)}
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap) {C : Set S} {k : E → ℤ}
    (hC : lam.IsNormalCurve C k) :
    QuantumTorus.HasLeading (totalDegree E)
      (T (op (B (Ch (curveClass o R ε C)))) : ChekhovFock R w lam.side) (N • k) := by
  classical
  have := lam.t2Space
  obtain ⟨n, γ, hγ, rfl, hkC⟩ := hC
  -- the trace as a linear map which reverses products
  let τ : SkeinModule (thickenedOrientation o) R (w⁻¹ ^ 2) →ₗ[R]
      QuantumTorus R w (Surface.edgeForm lam.side) :=
    (ChekhovFock.balanced w lam.side).val.toLinearMap ∘ₗ T.toLinearMap ∘ₗ
      (MulOpposite.opLinearEquiv R).toLinearMap ∘ₗ B.toLinearMap
  have hτ : ∀ x, τ x = (T (op (B x)) : ChekhovFock R w lam.side) := fun _ => rfl
  have hτ1 : τ 1 = 1 := by
    rw [hτ, map_one, op_one, map_one]
    rfl
  have hτmul : ∀ x y, τ (x * y) = τ y * τ x := fun x y => by
    rw [hτ, hτ, hτ, map_mul, op_mul, map_mul]
    rfl
  -- the edge numbers of the curves
  set κ : Fin n → E → ℤ := fun a e => ((range (γ a) ∩ lam.edgeSet e).ncard : ℤ) with hκ
  have hksum : k = ∑ a, κ a := funext fun e => by
    rw [hkC e, hγ.ncard_iUnion_inter_edgeSet e, Finset.sum_apply]
    push_cast
    rfl
  -- the image of the class of the union
  have hprod : Ch (curveClass o R ε (⋃ a, range (γ a))) =
      (List.ofFn fun a => aeval (curveClass o R (w⁻¹ ^ 2) (range (γ a)))
        (Chebyshev.C R (N : ℤ))).prod := by
    rw [curveClass_iUnion_range o R ε hγ.contMDiff hγ.periodic hγ.mfderiv_ne_zero hγ.eq_imp
      hγ.isInteriorPoint, map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun a => ?_))
    obtain ⟨c, hinj, hsm, himm, hrange⟩ := exists_circle_of_periodic
      (hγ.contMDiff a) (hγ.periodic a) (hγ.mfderiv_ne_zero a)
      fun t t' htt' => (hγ.eq_imp a a t t' htt').2
    rw [Function.comp_apply, ← hrange]
    exact hCh.map_curveClass c hinj hsm himm fun _ => BoundarylessManifold.isInteriorPoint
  rw [← hτ, hprod, hksum, Finset.smul_sum]
  refine QuantumTorus.hasLeading_map_prod_ofFn τ hτ1 hτmul _ _ fun a => ?_
  have hCa : lam.IsNormalCurve (range (γ a)) (κ a) :=
    ⟨1, fun _ => γ a, hγ.single a, (iUnion_const _).symm, fun e => rfl⟩
  have hlead := hT.hasLeading_curveClass h B hB hCa
  rw [τ.map_aeval_of_map_mul_rev hτ1 hτmul]
  have := (hlead.aeval_of_monic (totalDegree_ncard_pos (hγ.single a))
    (Chebyshev.monic_C_natCast R hN.ne'))
  rwa [Chebyshev.natDegree_C_natCast R N] at this

end Skein
