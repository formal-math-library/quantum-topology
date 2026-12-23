/-
The centre of the skein algebra of the torus at a root of unity.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.Existence
import Canon.Lemmas.Skein.OrderlyGeneration.ChebyshevNatural
import Canon.Lemmas.Skein.QuantumTorusFrobenius
import Canon.Lemmas.Skein.Shadow.Span
import Canon.Lemmas.Skein.TorusGenerators
import Canon.Lemmas.Skein.TorusSlopeBand
import Canon.Lemmas.Skein.TorusThreadedBasis
import Canon.Lemmas.Surface.PuncturedClassification
import Canon.Lemmas.Surface.TorusType

/-!
# The centre of the skein algebra of the torus at a root of unity

Let `ζ` be a root of unity whose order is not divisible by `4`, `N` the order of `ζ ^ 4`, which is
then also the order of `ζ ^ 2`, and `ε = ζ ^ (N ^ 2)`.  A Chebyshev-Frobenius homomorphism
`Ch : K_ε(T) → K_ζ(T)` of the skein algebras of the torus `T` threads the Chebyshev polynomial
`T_N` along every framed link.  This file shows that it is injective and that its image is the
centre of `K_ζ(T)`: the case of genus one of the theorem of Frohman, Kania-Bartoszyńska and Lê on
the centre of the skein algebra of a closed surface at a root of unity.

The proof goes through the theorem of Frohman and Gelca, which identifies the skein algebra of the
torus with the symmetric part of the quantum torus of `ℤ × ℤ` with the determinant form, the
threaded element `(p, q)_T` going to `e (p, q) + e (-p, -q)`.

* A Chebyshev-Frobenius map sends the class of the curve of a coprime slope `u` to `T_N` of this
  class, which is the threaded element of `N • u`
  (`Skein.IsChebyshevFrobenius.map_torusThreaded_of_isCoprime`).
* The curves of the slopes `(0, 1)`, `(1, 0)` and `(1, 1)` generate the skein algebra, so a
  Chebyshev-Frobenius homomorphism becomes the Frobenius homomorphism `e a ↦ e (N • a)` of the
  symmetric parts of the quantum tori
  (`Skein.IsChebyshevFrobenius.algEquiv_apply_eq_frobeniusSymmetric`), which is injective and
  whose image is the centre (`Skein.QuantumTorus.range_frobeniusSymmetric_detForm`).
* A torus over any model and with any orientation is diffeomorphic to `Circle × Circle` with its
  standard orientation by an orientation-preserving diffeomorphism, and the induced isomorphisms
  of skein algebras at the two parameters commute with Chebyshev-Frobenius homomorphisms.

## Main results

* `Skein.SkeinAlgebra.injective_and_range_eq_center_torusOrientation`: the standard torus, over
  any domain, for a unit `ζ` whose square has finite order `N`.
* `Skein.SkeinAlgebra.injective_and_range_eq_center_of_isOfType_torus`: every oriented surface of
  type `(1, 0, 0)`, over the complex numbers, for `ζ` of order not divisible by `4`.
-/

open scoped Manifold ContDiff
open Polynomial Set

noncomputable section

/-- An isomorphism of algebras carries the centre onto the centre. -/
theorem AlgEquiv.apply_mem_center_iff {R S S' : Type*} [CommSemiring R] [Semiring S]
    [Semiring S'] [Algebra R S] [Algebra R S'] (e : S ≃ₐ[R] S') {x : S} :
    e x ∈ Subalgebra.center R S' ↔ x ∈ Subalgebra.center R S :=
  MulEquivClass.apply_mem_center_iff e

namespace Skein

open TorusProductToSum QuantumTorus

section Ring

variable {R : Type*} [CommRing R]

/-- **A Chebyshev-Frobenius map on a curve of the torus.**  A Chebyshev-Frobenius map of degree
`N` between the skein algebras of the torus sends the class of the curve of coprime slope
`(p, q)` to the Chebyshev polynomial `T_N` evaluated at the class of the curve. -/
theorem IsChebyshevFrobenius.map_curveClass_torusCurve {ε ζ : Rˣ} {N : ℕ}
    {Ch : SkeinModule (thickenedOrientation Surface.torusOrientation) R ε →ₗ[R]
      SkeinModule (thickenedOrientation Surface.torusOrientation) R ζ}
    (h : IsChebyshevFrobenius N Ch) {p q : ℤ} (hpq : IsCoprime p q) :
    Ch (curveClass Surface.torusOrientation R ε (torusCurve p q)) =
      aeval (curveClass Surface.torusOrientation R ζ (torusCurve p q)) (Chebyshev.C R N) := by
  have hne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    rw [hcon.1, hcon.2] at hpq
    exact not_isCoprime_zero_zero hpq
  have hc := Torus.contMDiff_slopeParam p q
  have hper := Torus.periodic_slopeParam p q
  have hcimm := Torus.mfderiv_slopeParam_ne_zero hne
  have hcinj : ∀ t t', Torus.slopeParam p q t = Torus.slopeParam p q t' → ∃ k : ℤ, t' = t + k :=
    fun t t' e => (Torus.slopeParam_eq_iff hpq).1 e
  have hcint : ∀ t, ((𝓡 1).prod (𝓡 1)).IsInteriorPoint (Torus.slopeParam p q t) :=
    fun t => BoundarylessManifold.isInteriorPoint
  obtain ⟨hb, hK⟩ := isBandFamily_verticalBand_standard hc hper hcimm hcinj hcint
  rw [← range_slopeParam_eq_torusCurve,
    curveClass_of_forall_isInteriorPoint Surface.torusOrientation R ε
      (by rintro _ ⟨t, rfl⟩; exact hcint t),
    h 1 _ _ hb hK, thread, thread_eq_threadSum]
  exact threadSum_mk_cable_verticalBand Surface.torusOrientation R ζ hc hper hcimm hcinj hcint _

/-- A Chebyshev-Frobenius map of degree `N` between the skein algebras of the torus sends the
threaded element of a coprime pair `u` to the threaded element of `N • u`. -/
theorem IsChebyshevFrobenius.map_torusThreaded_of_isCoprime {ε ζ : Rˣ} {N : ℕ}
    {Ch : SkeinModule (thickenedOrientation Surface.torusOrientation) R ε →ₗ[R]
      SkeinModule (thickenedOrientation Surface.torusOrientation) R ζ}
    (h : IsChebyshevFrobenius N Ch) {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) :
    Ch (torusThreaded R ε u) = torusThreaded R ζ (N • u) := by
  rw [← natCast_zsmul, torusThreaded_zsmul R ζ hu N, ← h.map_curveClass_torusCurve hu]
  exact congrArg Ch (torusThreaded_of_isCoprime R ε hu)

/-- **A Chebyshev-Frobenius homomorphism of the torus is the Frobenius homomorphism of the
quantum torus.**  Under the isomorphisms of Frohman and Gelca between the skein algebras of the
torus at the parameters `ζ ^ N ^ 2` and `ζ` and the symmetric parts of the quantum tori, a
Chebyshev-Frobenius homomorphism of degree `N` becomes the Frobenius homomorphism, which sends
`e a + e (-a)` to `e (N • a) + e (-(N • a))`. -/
theorem IsChebyshevFrobenius.algEquiv_apply_eq_frobeniusSymmetric (ζ : Rˣ) (N : ℕ)
    {Ch : SkeinModule (thickenedOrientation Surface.torusOrientation) R (ζ ^ N ^ 2) →ₐ[R]
      SkeinModule (thickenedOrientation Surface.torusOrientation) R ζ}
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap)
    {Υ : SkeinModule (thickenedOrientation Surface.torusOrientation) R (ζ ^ N ^ 2) ≃ₐ[R]
      symmetricSubalgebra (ζ ^ N ^ 2) detForm}
    {Υ' : SkeinModule (thickenedOrientation Surface.torusOrientation) R ζ ≃ₐ[R]
      symmetricSubalgebra ζ detForm}
    (hΥ : ∀ p q : ℤ, Υ (torusThreaded R (ζ ^ N ^ 2) (p, q)) = threaded (ζ ^ N ^ 2) detForm (p, q))
    (hΥ' : ∀ p q : ℤ, Υ' (torusThreaded R ζ (p, q)) = threaded ζ detForm (p, q))
    (x : SkeinModule (thickenedOrientation Surface.torusOrientation) R (ζ ^ N ^ 2)) :
    Υ' (Ch x) = frobeniusSymmetric detForm ζ N (Υ x) := by
  have hu : ∀ u : ℤ × ℤ, IsCoprime u.1 u.2 →
      Υ' (Ch (torusThreaded R (ζ ^ N ^ 2) u)) =
        frobeniusSymmetric detForm ζ N (Υ (torusThreaded R (ζ ^ N ^ 2) u)) := fun u hu => by
    have h1 : Ch (torusThreaded R (ζ ^ N ^ 2) u) = torusThreaded R ζ (N • u) :=
      hCh.map_torusThreaded_of_isCoprime hu
    rw [h1, hΥ u.1 u.2, frobeniusSymmetric_threaded]
    exact hΥ' (N • u).1 (N • u).2
  have key : (Υ' : _ →ₐ[R] symmetricSubalgebra (R := R) ζ detForm).comp Ch =
      (frobeniusSymmetric detForm ζ N).comp
        (Υ : _ →ₐ[R] symmetricSubalgebra (R := R) (ζ ^ N ^ 2) detForm) := by
    apply AlgHom.ext_of_adjoin_eq_top (adjoin_torusThreaded_eq_top R (ζ ^ N ^ 2))
    rintro _ (rfl | rfl | rfl)
    · exact hu (0, 1) isCoprime_one_right
    · exact hu (1, 0) isCoprime_one_left
    · exact hu (1, 1) isCoprime_one_left
  exact congrArg (fun f => f x) key

/-- **The centre of the skein algebra of the torus at a root of unity, standard orientation.**
Over a domain, let `ζ` be a unit whose square has finite order `N`.  A homomorphism of algebras
from the skein algebra of the torus at the parameter `ζ ^ N ^ 2` to the skein algebra at `ζ`
which is a Chebyshev-Frobenius map of degree `N` is injective, and its image is the centre of the
skein algebra at `ζ`. -/
theorem SkeinAlgebra.injective_and_range_eq_center_torusOrientation [IsDomain R] (ζ : Rˣ)
    {N : ℕ} (hN : N = orderOf (ζ ^ 2)) (hN0 : N ≠ 0)
    (Ch : SkeinModule (thickenedOrientation Surface.torusOrientation) R (ζ ^ N ^ 2) →ₐ[R]
      SkeinModule (thickenedOrientation Surface.torusOrientation) R ζ)
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap) :
    Function.Injective Ch ∧ Ch.range =
      Subalgebra.center R (SkeinModule (thickenedOrientation Surface.torusOrientation) R ζ) := by
  obtain ⟨⟨Υ, ⟨-, hΥ⟩, -⟩, -⟩ := exists_algEquiv_symmetricSubalgebra_detForm_of_span
    (span_repFamily_torusThreaded_eq_top _ _ (span_curveClass_torus_eq_top _ _)) R (ζ ^ N ^ 2)
  obtain ⟨⟨Υ', ⟨-, hΥ'⟩, -⟩, -⟩ := exists_algEquiv_symmetricSubalgebra_detForm_of_span
    (span_repFamily_torusThreaded_eq_top _ _ (span_curveClass_torus_eq_top _ _)) R ζ
  have key := fun x => hCh.algEquiv_apply_eq_frobeniusSymmetric ζ N hΥ hΥ' x
  have hinj := frobeniusSymmetric_injective (R := R) detForm ζ (nsmul_injective_int_prod hN0)
  have hrange := range_frobeniusSymmetric_detForm (R := R) ζ hN hN0
  refine ⟨fun x y hxy => Υ.injective (hinj (by rw [← key, ← key, hxy])), ?_⟩
  ext z
  rw [← Υ'.apply_mem_center_iff, ← hrange, AlgHom.mem_range, AlgHom.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Υ x, (key x).symm⟩
  · rintro ⟨y, hy⟩
    exact ⟨Υ.symm y, Υ'.injective (by rw [key, Υ.apply_symm_apply, hy])⟩

end Ring

/-- **The centre of the skein algebra of a torus at a root of unity.**  Let `F` be an oriented
smooth surface of type `(1, 0, 0)`, a torus, charted over any model, `ζ` a complex root of unity
whose order is not divisible by `4`, `N` the order of `ζ ^ 4` and `ε = ζ ^ (N ^ 2)`.  Every
homomorphism of algebras `Ch : K_ε(F) → K_ζ(F)` which is a Chebyshev-Frobenius map of degree `N`
is injective, and its image is the centre of the skein algebra `K_ζ(F)`. -/
theorem SkeinAlgebra.injective_and_range_eq_center_of_isOfType_torus {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
    [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F] (o : Manifold.Orientation I F)
    (hF : Surface.IsOfType F 1 0 0) (ζ : ℂˣ) (h4 : ¬ 4 ∣ orderOf ζ) {N : ℕ}
    (hN : N = orderOf (ζ ^ 4)) {ε : ℂˣ} (hε : ε = ζ ^ (N ^ 2))
    (Ch : SkeinModule (thickenedOrientation o) ℂ ε →ₐ[ℂ] SkeinModule (thickenedOrientation o) ℂ ζ)
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap) :
    Function.Injective Ch ∧
      Ch.range = Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ ζ) := by
  subst hε
  obtain ⟨Φ, hΦ⟩ := Surface.exists_diffeomorph_of_isOfType_punctured o Surface.torusOrientation hF
    Surface.isOfType_torus
  have hn0 : orderOf ζ ≠ 0 := fun h0 => h4 (h0 ▸ dvd_zero 4)
  have hfin : IsOfFinOrder ζ := orderOf_pos_iff.1 (Nat.pos_of_ne_zero hn0)
  have hN0 : N ≠ 0 := hN ▸ (orderOf_pos_iff.2 (hfin.pow (n := 4))).ne'
  have hodd : ¬ 2 ∣ orderOf (ζ ^ 2) := by
    rw [orderOf_pow' ζ two_ne_zero]
    rcases Nat.even_or_odd (orderOf ζ) with he | ho
    · obtain ⟨k, hk⟩ := he
      have hg : Nat.gcd (orderOf ζ) 2 = 2 := Nat.gcd_eq_right ⟨k, by omega⟩
      rw [hg]
      omega
    · have hg : Nat.gcd (orderOf ζ) 2 = 1 := Nat.coprime_two_right.2 ho
      rw [hg, Nat.div_one]
      exact ho.not_two_dvd_nat
  have hN2 : N = orderOf (ζ ^ 2) := by
    have h42 : ζ ^ 4 = (ζ ^ 2) ^ 2 := by rw [← pow_mul]
    rw [hN, h42]
    exact (Nat.coprime_two_right.2 (Nat.odd_iff.2 (by omega))).orderOf_pow
  have hprim : IsPrimitiveRoot ((ζ : ℂ) ^ 4) N := by
    have h := IsPrimitiveRoot.orderOf (ζ ^ 4)
    rw [← hN] at h
    have h' := IsPrimitiveRoot.coe_units_iff.2 h
    rwa [Units.val_pow_eq_pow_val] at h'
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]
  obtain ⟨Ch', hCh'⟩ := KCF.exists_algHom_isChebyshevFrobenius hE Surface.torusOrientation ζ
    (Nat.pos_of_ne_zero hN0) hprim
  obtain ⟨hinj', hrange'⟩ :=
    SkeinAlgebra.injective_and_range_eq_center_torusOrientation ζ hN2 hN0 Ch' hCh'
  have key : ∀ x, SkeinAlgebra.mapAlgEquiv (R := ℂ) (A := ζ) Φ hΦ (Ch x) =
      Ch' (SkeinAlgebra.mapAlgEquiv (R := ℂ) (A := ζ ^ N ^ 2) Φ hΦ x) := fun x =>
    SkeinAlgebra.mapAlgHom_chebyshevFrobenius Φ.contMDiff Φ.injective hΦ hCh hCh' x
  refine ⟨fun x y hxy => (SkeinAlgebra.mapAlgEquiv (R := ℂ) (A := ζ ^ N ^ 2) Φ hΦ).injective
    (hinj' (by rw [← key, ← key, hxy])), ?_⟩
  ext z
  rw [← (SkeinAlgebra.mapAlgEquiv (R := ℂ) (A := ζ) Φ hΦ).apply_mem_center_iff, ← hrange',
    AlgHom.mem_range, AlgHom.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, (key x).symm⟩
  · rintro ⟨y, hy⟩
    refine ⟨(SkeinAlgebra.mapAlgEquiv (R := ℂ) (A := ζ ^ N ^ 2) Φ hΦ).symm y,
      (SkeinAlgebra.mapAlgEquiv (R := ℂ) (A := ζ) Φ hΦ).injective ?_⟩
    rw [key, AlgEquiv.apply_symm_apply]
    exact hy

end Skein
