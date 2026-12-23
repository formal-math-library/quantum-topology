/-
The operator that adds a meridian of a knot and the orientation of the knot complement.
-/
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Skein.MeridianBand
import Canon.Lemmas.Skein.MirrorSemilinear
import Canon.Skein.LocalizedSkein

/-!
# The meridian operator and the orientation of the knot complement

The skein module of the complement of a knot depends on an orientation of the complement, and so
does the operator that adds a meridian.  The complement is connected, so that it has at most two
orientations, and the skein modules over `ℂ[t^{±1}]` at `t` for an orientation and for the
opposite one are identified by an equivalence which fixes the classes of framed links and is
semilinear for the automorphism `t ↦ t⁻¹` (`Skein.SkeinModule.mirrorEquiv`).  A map which fixes
the classes of framed links intertwines the operators that add a meridian, and the automorphism
`t ↦ t⁻¹` does not change the value of a Laurent polynomial at `t = -1`.  Hence the criterion
for the finite generation of the localized skein module, that finitely many elements span the
module up to polynomials in the operator not vanishing identically at `t = -1`, holds for one
orientation if and only if it holds for the other.

## Main results

* `LinearMap.map_aeval_apply_of_semiconj`: a semilinear map which intertwines two endomorphisms
  intertwines their polynomials.
* `Skein.IsMeridianOperator.map_apply`: a semilinear map of skein modules of a knot complement
  which fixes the classes of framed links intertwines the operators that add a meridian.
* `Skein.exists_isMeridianOperator_neg`: an operator that adds a meridian at `A⁻¹` gives one at
  `A` for the opposite orientation.
* `Skein.evalNegOne_invert`: `t ↦ t⁻¹` preserves the value at `t = -1`.
* `Skein.IsMeridianOperator.exists_finset_aeval_of_orientation`: the finiteness criterion for
  one orientation of the complement implies the criterion for any other.
-/

open scoped Manifold
open Metric LaurentPolynomial

/-- A semilinear map `Φ` which intertwines the endomorphisms `μ` and `μ'` intertwines the
polynomials in them: `Φ (p(μ) y) = p^σ(μ') (Φ y)`, where `p^σ` is the polynomial `p` with the ring
homomorphism `σ` applied to its coefficients. -/
theorem LinearMap.map_aeval_apply_of_semiconj {R R' : Type*} [CommRing R] [CommRing R']
    {σ : R →+* R'} {N N' : Type*} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R' N']
    (Φ : N →ₛₗ[σ] N') {μ : Module.End R N} {μ' : Module.End R' N'}
    (h : ∀ x, Φ (μ x) = μ' (Φ x)) (p : Polynomial R) (y : N) :
    Φ (Polynomial.aeval μ p y) = Polynomial.aeval μ' (p.map σ) (Φ y) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, map_add, Polynomial.map_add, map_add, LinearMap.add_apply,
      hp, hq]
  | monomial n a =>
    have hn : Φ ((μ ^ n) y) = (μ' ^ n) (Φ y) := by
      rw [Module.End.pow_apply, Module.End.pow_apply]
      exact (Function.Semiconj.iterate_right (f := Φ) h n).eq y
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Module.End.mul_apply, Module.End.mul_apply, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, map_smulₛₗ, hn]

noncomputable section

namespace Skein

/-- The automorphism `t ↦ t⁻¹` of the Laurent polynomials does not change the value at
`t = -1`. -/
theorem evalNegOne_invert (a : ℂ[T;T⁻¹]) : evalNegOne (invert a) = evalNegOne a := by
  induction a using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [map_mul, map_mul, map_mul, invert_C, invert_T]
    congr 1
    have hpow : ((-1 : ℂ) ^ n)⁻¹ = (-1) ^ n := by rw [← inv_zpow, inv_neg_one]
    simpa [evalNegOne, eval₂_T] using hpow

/-- A finiteness criterion for a module with an operator is transported by a semilinear
equivalence.  Let `τ` be an automorphism of `ℂ[t^{±1}]` which preserves the values at `t = -1`,
and let `Φ` be a `τ`-semilinear equivalence which intertwines the endomorphisms `μ` and `μ'`.
If finitely many elements span the source up to polynomials in `μ` which do not vanish
identically at `t = -1`, then their images span the target up to such polynomials in `μ'`. -/
theorem exists_finset_aeval_of_semilinearEquiv {τ τ' : ℂ[T;T⁻¹] →+* ℂ[T;T⁻¹]}
    [RingHomInvPair τ τ'] [RingHomInvPair τ' τ] (hτ : ∀ a, evalNegOne (τ a) = evalNegOne a)
    {N N' : Type*} [AddCommGroup N] [Module ℂ[T;T⁻¹] N] [AddCommGroup N'] [Module ℂ[T;T⁻¹] N']
    (Φ : N ≃ₛₗ[τ] N') {μ : Module.End ℂ[T;T⁻¹] N} {μ' : Module.End ℂ[T;T⁻¹] N'}
    (h : ∀ x, Φ (μ x) = μ' (Φ x))
    (hfin : ∃ s : Finset N, ∀ y : N, ∃ p : Polynomial ℂ[T;T⁻¹], p.map evalNegOne ≠ 0 ∧
      ∃ c : N → Polynomial ℂ[T;T⁻¹],
        Polynomial.aeval μ p y = ∑ x ∈ s, Polynomial.aeval μ (c x) x) :
    ∃ s : Finset N', ∀ y : N', ∃ p : Polynomial ℂ[T;T⁻¹], p.map evalNegOne ≠ 0 ∧
      ∃ c : N' → Polynomial ℂ[T;T⁻¹],
        Polynomial.aeval μ' p y = ∑ x ∈ s, Polynomial.aeval μ' (c x) x := by
  classical
  obtain ⟨s, hs⟩ := hfin
  have hcomp : evalNegOne.comp τ = evalNegOne := RingHom.ext hτ
  have key : ∀ (p : Polynomial ℂ[T;T⁻¹]) (y : N),
      Φ (Polynomial.aeval μ p y) = Polynomial.aeval μ' (p.map τ) (Φ y) :=
    Φ.toLinearMap.map_aeval_apply_of_semiconj h
  refine ⟨s.image Φ, fun y' => ?_⟩
  obtain ⟨p, hp, c, hc⟩ := hs (Φ.symm y')
  refine ⟨p.map τ, ?_, fun x' => (c (Φ.symm x')).map τ, ?_⟩
  · rwa [Polynomial.map_map, hcomp]
  · rw [Finset.sum_image fun x _ x' _ hxx' => Φ.injective hxx']
    have h1 : Polynomial.aeval μ' (p.map τ) y' = Φ (Polynomial.aeval μ p (Φ.symm y')) := by
      rw [key, Φ.apply_symm_apply]
    rw [h1, hc, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [key, LinearEquiv.symm_apply_apply]

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A semilinear map between skein modules of the complement of a knot which fixes the classes
of framed links intertwines the operators that add a meridian.  The two skein modules may be
taken for different orientations of the complement, over different rings. -/
theorem IsMeridianOperator.map_apply {o o' : Manifold.Orientation (𝓡 3) K.complement}
    {R R' : Type*} [CommRing R] [CommRing R'] {σ : R →+* R'} {A : Rˣ} {A' : R'ˣ}
    {μ : Module.End R (SkeinModule o R A)} {μ' : Module.End R' (SkeinModule o' R' A')}
    (h : IsMeridianOperator K o A μ) (h' : IsMeridianOperator K o' A' μ')
    (Ψ : SkeinModule o R A →ₛₗ[σ] SkeinModule o' R' A')
    (hΨ : ∀ L, Ψ (SkeinModule.mk o R A L) = SkeinModule.mk o' R' A' L) (x : SkeinModule o R A) :
    Ψ (μ x) = μ' (Ψ x) := by
  induction x using SkeinModule.induction_on with
  | hmk L =>
    obtain ⟨T, hT⟩ := FramedLink.exists_tube_disjoint L
    have hπ : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
    obtain ⟨L', hL', -⟩ := FramedLink.exists_union_meridianBand T 0 one_pos hπ L hT
    rw [h T 1 L L' one_pos hπ hT hL', hΨ, hΨ, h' T 1 L L' one_pos hπ hT hL']
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | hsmul r x hx => rw [map_smul, map_smulₛₗ, hx, map_smulₛₗ, map_smul]

/-- A linear equivalence between skein modules of the complement of a knot which fixes the
classes of framed links carries an operator that adds a meridian to an operator that adds a
meridian. -/
theorem IsMeridianOperator.conj {o o' : Manifold.Orientation (𝓡 3) K.complement} {R : Type*}
    [CommRing R] {A A' : Rˣ} {μ : Module.End R (SkeinModule o R A)}
    (h : IsMeridianOperator K o A μ) (Φ : SkeinModule o R A ≃ₗ[R] SkeinModule o' R A')
    (hΦ : ∀ L, Φ (SkeinModule.mk o R A L) = SkeinModule.mk o' R A' L) :
    IsMeridianOperator K o' A' (Φ.conj μ) := by
  intro T δ L L' hδ hδπ hT hL'
  rw [LinearEquiv.conj_apply_apply, ← hΦ L, Φ.symm_apply_apply, h T δ L L' hδ hδπ hT hL', hΦ]

variable (K) in
/-- An operator that adds a meridian on the skein module of the complement of a knot at `A⁻¹`
gives an operator that adds a meridian on the skein module at `A` for the opposite orientation
of the complement: the two skein modules are the same quotient of the free module on framed
links. -/
theorem exists_isMeridianOperator_neg {o : Manifold.Orientation (𝓡 3) K.complement} {R : Type*}
    [CommRing R] {A : Rˣ} (h : ∃ μ, IsMeridianOperator K o A⁻¹ μ) :
    ∃ μ, IsMeridianOperator K (-o) A μ := by
  obtain ⟨μ, hμ⟩ := h
  exact ⟨_, hμ.conj (SkeinModule.negEquiv o R A).symm fun L =>
    SkeinModule.negEquiv_symm_mk o R A L⟩

/-- **The finiteness criterion does not depend on the orientation.**  Let `μ` and `μ'` be the
operators that add a meridian on the skein modules over `ℂ[t^{±1}]`, at `t`, of the complement
of a knot for two orientations of the complement.  If finitely many elements span the first
skein module up to polynomials in `μ` which do not vanish identically at `t = -1`, then finitely
many elements span the second one up to such polynomials in `μ'`. -/
theorem IsMeridianOperator.exists_finset_aeval_of_orientation
    {o o' : Manifold.Orientation (𝓡 3) K.complement}
    {μ : Module.End ℂ[T;T⁻¹] (SkeinModule o ℂ[T;T⁻¹] (isUnit_T (R := ℂ) 1).unit)}
    {μ' : Module.End ℂ[T;T⁻¹] (SkeinModule o' ℂ[T;T⁻¹] (isUnit_T (R := ℂ) 1).unit)}
    (h : IsMeridianOperator K o (isUnit_T (R := ℂ) 1).unit μ)
    (h' : IsMeridianOperator K o' (isUnit_T (R := ℂ) 1).unit μ')
    (hfin : ∃ s : Finset (SkeinModule o ℂ[T;T⁻¹] (isUnit_T (R := ℂ) 1).unit),
      ∀ y, ∃ p : Polynomial ℂ[T;T⁻¹], p.map evalNegOne ≠ 0 ∧
        ∃ c : SkeinModule o ℂ[T;T⁻¹] (isUnit_T (R := ℂ) 1).unit → Polynomial ℂ[T;T⁻¹],
          Polynomial.aeval μ p y = ∑ x ∈ s, Polynomial.aeval μ (c x) x) :
    ∃ s : Finset (SkeinModule o' ℂ[T;T⁻¹] (isUnit_T (R := ℂ) 1).unit),
      ∀ y, ∃ p : Polynomial ℂ[T;T⁻¹], p.map evalNegOne ≠ 0 ∧
        ∃ c : SkeinModule o' ℂ[T;T⁻¹] (isUnit_T (R := ℂ) 1).unit → Polynomial ℂ[T;T⁻¹],
          Polynomial.aeval μ' p y = ∑ x ∈ s, Polynomial.aeval μ' (c x) x := by
  have := K.pathConnectedSpace_complement_knot
  rcases Manifold.Orientation.eq_or_eq_neg o o' with rfl | rfl
  · obtain rfl : μ = μ' := LinearMap.ext fun x => h.map_apply h' LinearMap.id (fun _ => rfl) x
    exact hfin
  · let e : ℂ[T;T⁻¹] ≃+* ℂ[T;T⁻¹] := (invert : ℂ[T;T⁻¹] ≃ₐ[ℂ] ℂ[T;T⁻¹]).toRingEquiv
    have : RingHomInvPair (e : ℂ[T;T⁻¹] →+* ℂ[T;T⁻¹]) (e.symm : ℂ[T;T⁻¹] →+* ℂ[T;T⁻¹]) :=
      RingHomInvPair.of_ringEquiv e
    have : RingHomInvPair (e.symm : ℂ[T;T⁻¹] →+* ℂ[T;T⁻¹]) (e : ℂ[T;T⁻¹] →+* ℂ[T;T⁻¹]) :=
      RingHomInvPair.symm _ _
    have hinv : (((isUnit_T (R := ℂ) 1).unit⁻¹ : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) = T (-1) := by
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [IsUnit.unit_spec, ← T_add]
      exact T_zero
    have hA : (e : ℂ[T;T⁻¹] →+* ℂ[T;T⁻¹]) (((isUnit_T (R := ℂ) 1).unit⁻¹ : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) =
        (((isUnit_T (R := ℂ) 1).unit : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) := by
      rw [hinv, IsUnit.unit_spec]
      exact (invert_T (-1)).trans (by rw [neg_neg])
    exact exists_finset_aeval_of_semilinearEquiv (τ := (e : ℂ[T;T⁻¹] →+* ℂ[T;T⁻¹]))
      (τ' := (e.symm : ℂ[T;T⁻¹] →+* ℂ[T;T⁻¹])) evalNegOne_invert
      (SkeinModule.mirrorEquiv o' (e : ℂ[T;T⁻¹] →+* ℂ[T;T⁻¹]) hA)
      (h.map_apply h' (SkeinModule.mirrorEquiv o' (e : ℂ[T;T⁻¹] →+* ℂ[T;T⁻¹]) hA).toLinearMap
        fun L => SkeinModule.mirrorEquiv_mk o' hA L)
      hfin

end Skein
