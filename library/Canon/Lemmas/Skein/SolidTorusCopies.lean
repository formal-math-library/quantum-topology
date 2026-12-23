/-
Parallel copies of the core of the solid torus at rescaled heights.
-/
import Canon.Lemmas.Skein.AnnulusPowerBasis
import Canon.Lemmas.Skein.Chebyshev
import Canon.Lemmas.Skein.StackIsotopy
import Canon.Lemmas.Skein.ThreadedBasis
import Mathlib.Algebra.Polynomial.Basis

/-!
# Parallel copies of the core of the solid torus at rescaled heights

The solid torus is the thickened annulus `(S¹ × ℝ) × ℝ`.  A change of heights with positive
derivative moves a framed link of a thickened surface to a framed link with the same class, so
the parallel copies of the vertical band over the core circle `S¹ × 0` may be taken in any
interval of heights: their class is the corresponding power of the class of the core.

## Main results

* `Skein.FramedLink.exists_bandIsotopic_heightChange`: a framed link moved by a change of
  heights.
* `Skein.exists_bands_annulus_core_heightChange`: the parallel copies of the core at changed
  heights are swept out by a family of bands.
* `Skein.mk_eq_annulus_core_pow_of_coe_eq`: the class of `k` parallel copies of the core at
  changed heights is the `k`-th power of the class of the core.
* `Skein.existsUnique_linearEquiv_mk_solidTorus_copies`: exactly one linear equivalence onto the
  polynomials takes the class of `i` parallel copies of the core to `Xⁱ` for every `i`.
* `Polynomial.Chebyshev.exists_basis_S`: the Chebyshev polynomials `S_0, S_1, …` are another
  basis of the polynomials, over any commutative ring.
-/

open Set Function
open scoped Manifold ContDiff

namespace Skein

section HeightChange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- A change of heights `(x, t) ↦ (x, h t)` by a smooth function with positive derivative moves
a framed link of `F × ℝ` to a framed link, which is joined to the link by an isotopy of bands. -/
theorem FramedLink.exists_bandIsotopic_heightChange (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hd : ∀ t, 0 < deriv h t) :
    ∃ S : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (S : Set (F × ℝ)) = Prod.map id h '' (L : Set (F × ℝ)) ∧ S.BandIsotopic L := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have hL' : (L : Set (F × ℝ)) = bandSet b := hL
  have hS : bandSet (fun i p => ((b i p).1, h (b i p).2)) = Prod.map id h '' (L : Set (F × ℝ)) := by
    rw [hL']
    exact bandSet_comp (Prod.map id h) b
  have := L.isManifold
  have := L.t2Space
  refine ⟨⟨_, n, _, hb.prodMap_id hh hd, rfl⟩, hS, ?_⟩
  exact FramedLink.bandIsotopic_heightChange (L := L) hh hd contDiff_id Height.deriv_id_pos hS
    (by simp)

end HeightChange

/-- The rescaling of heights `t ↦ ε (t + 1) / 2`, which carries `[-1, 1]` to `[0, ε]`, is
smooth. -/
theorem contDiff_heightScale (ε : ℝ) : ContDiff ℝ ∞ fun t : ℝ => ε * (t + 1) / 2 := by
  fun_prop

/-- The rescaling of heights `t ↦ ε (t + 1) / 2` has positive derivative for `ε > 0`. -/
theorem deriv_heightScale_pos {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 < deriv (fun t : ℝ => ε * (t + 1) / 2) t := by
  have h : HasDerivAt (fun t : ℝ => ε * (t + 1) / 2) (ε * 1 / 2) t :=
    (((hasDerivAt_id t).add_const 1).const_mul ε).div_const 2
  rw [h.deriv]
  positivity

/-- The rescaling of heights `t ↦ ε (t + 1) / 2` carries an interval to an interval, for
`ε > 0`. -/
theorem image_heightScale_Icc {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    (fun t : ℝ => ε * (t + 1) / 2) '' Icc a b = Icc (ε * (a + 1) / 2) (ε * (b + 1) / 2) := by
  ext y
  simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    constructor
    · have := mul_le_mul_of_nonneg_left (by linarith : a + 1 ≤ t + 1) hε.le
      linarith
    · have := mul_le_mul_of_nonneg_left (by linarith : t + 1 ≤ b + 1) hε.le
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨2 * y / ε - 1, ⟨?_, ?_⟩, ?_⟩
    · rw [le_sub_iff_add_le, le_div_iff₀ hε]
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hε]
      linarith
    · field_simp
      ring

/-- The rescaling of heights `t ↦ ε (t + 1) / 2` carries the one parallel strip `[-1, 1]` to
`[0, ε]`, for `ε > 0`. -/
theorem image_heightScale_parallelStrip_one {ε : ℝ} (hε : 0 < ε) :
    (fun t : ℝ => ε * (t + 1) / 2) '' parallelStrip 1 = Icc 0 ε := by
  have h : parallelStrip 1 = Icc (-1) 1 := by
    rw [parallelStrip_one]
    ext t
    simp only [mem_ofPred_eq, mem_Icc, abs_le]
  rw [h, image_heightScale_Icc hε]
  norm_num

/-- The rescaling of heights `t ↦ ε (t + 1) / 2` carries the two parallel strips to the outer
thirds `[0, ε / 3]` and `[2 ε / 3, ε]` of `[0, ε]`, for `ε > 0`. -/
theorem image_heightScale_parallelStrip_two {ε : ℝ} (hε : 0 < ε) :
    (fun t : ℝ => ε * (t + 1) / 2) '' parallelStrip 2 = Icc 0 (ε / 3) ∪ Icc (2 * ε / 3) ε := by
  rw [parallelStrip_two, image_union, image_heightScale_Icc hε, image_heightScale_Icc hε]
  congr 1
  · congr 1 <;> ring
  · congr 1 <;> ring

/-- The rescaling of heights `t ↦ ε (t + 1) / 2` carries the `k` parallel strips to `k` segments
of `[0, ε]`: this segment is cut into `2 k - 1` segments of the same length, and the `j`-th of
the `k` segments, for `j = 0, …, k - 1`, is `[2 j ε / (2 k - 1), (2 j + 1) ε / (2 k - 1)]`. -/
theorem image_heightScale_parallelStrip {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    (fun t : ℝ => ε * (t + 1) / 2) '' parallelStrip k =
      ⋃ j : Fin k, Icc (2 * ((j : ℕ) : ℝ) * ε / (2 * (k : ℝ) - 1))
        ((2 * ((j : ℕ) : ℝ) + 1) * ε / (2 * (k : ℝ) - 1)) := by
  have h : parallelStrip k = ⋃ j : Fin k, Icc (-1 + 4 * ((j : ℕ) : ℝ) / (2 * (k : ℝ) - 1))
      (-1 + (4 * ((j : ℕ) : ℝ) + 2) / (2 * (k : ℝ) - 1)) := by
    ext t
    rw [mem_parallelStrip_iff_Icc, mem_iUnion]
    exact ⟨fun ⟨j, hj, ht⟩ => ⟨⟨j, hj⟩, ht⟩, fun ⟨j, ht⟩ => ⟨j, j.2, ht⟩⟩
  rw [h, image_iUnion]
  refine iUnion_congr fun j => ?_
  rw [image_heightScale_Icc hε]
  congr 1 <;> ring

section Annulus

/-- The `k` parallel copies of the vertical band over the core circle of the annulus, with their
heights changed by a smooth function with positive derivative, form a framed link of the
thickened annulus, joined by an isotopy of bands to the `k` parallel copies at the standard
heights. -/
theorem exists_framedLink_annulus_core_heightChange {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hd : ∀ t, 0 < deriv h t) (k : ℕ) :
    ∃ S : FramedLink (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ),
      (S : Set ((Circle × ℝ) × ℝ)) =
          (range fun a : Circle => (a, (0 : ℝ))) ×ˢ (h '' parallelStrip k) ∧
        ∃ L : FramedLink (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ),
          (L : Set ((Circle × ℝ) × ℝ)) = range annulusCoreParam ×ˢ parallelStrip k ∧
            S.BandIsotopic L := by
  obtain ⟨L, hL⟩ := exists_framedLink_prod_parallelStrip contMDiff_annulusCoreParam
    periodic_annulusCoreParam mfderiv_annulusCoreParam_ne_zero
    (fun t t' e => annulusCoreParam_eq e) (fun _ => BoundarylessManifold.isInteriorPoint) k
  obtain ⟨S, hS, hiso⟩ := L.exists_bandIsotopic_heightChange hh hd
  refine ⟨S, ?_, L, hL, hiso⟩
  rw [hS, hL, prodMap_image_prod, image_id, range_annulusCoreParam]

/-- The `k` parallel copies of the vertical band over the core circle of the annulus, with their
heights changed by a smooth function with positive derivative, are swept out by a family of
bands of the thickened annulus. -/
theorem exists_bands_annulus_core_heightChange {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hd : ∀ t, 0 < deriv h t) (k : ℕ) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ),
      IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b ∧
        (range fun a : Circle => (a, (0 : ℝ))) ×ˢ (h '' parallelStrip k) = bandSet b := by
  obtain ⟨S, hS, -⟩ := exists_framedLink_annulus_core_heightChange hh hd k
  obtain ⟨n, b, hb, hSb⟩ := S.exists_bands
  exact ⟨n, b, hb, hS.symm.trans hSb⟩

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The class of `k` parallel copies of the vertical band over the core circle of the annulus,
with their heights changed by a smooth function with positive derivative, is the `k`-th power
of the class of the core circle: this holds for every framed link of the thickened annulus whose
underlying set is the product of the core circle with the changed parallel strips. -/
theorem mk_eq_annulus_core_pow_of_coe_eq {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hd : ∀ t, 0 < deriv h t) (k : ℕ)
    {S : FramedLink (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ)}
    (hS : (S : Set ((Circle × ℝ) × ℝ)) =
      (range fun a : Circle => (a, (0 : ℝ))) ×ˢ (h '' parallelStrip k)) :
    SkeinModule.mk (thickenedOrientation annulusOrientation) R A S =
      curveClass annulusOrientation R A (range fun a : Circle => (a, (0 : ℝ))) ^ k := by
  obtain ⟨S', hS', L, hL, hiso⟩ := exists_framedLink_annulus_core_heightChange hh hd k
  have h : S = S' := FramedLink.ext (hS.trans hS'.symm)
  rw [h, SkeinModule.mk_eq_of_isotopic (thickenedOrientation annulusOrientation) R A hiso.isotopic,
    curveClass_annulus_core_pow R A k hL]

open Polynomial in
/-- **Exactly one linear equivalence has given values on the parallel copies of the core.**  Let
`h` be a smooth change of heights with positive derivative, let `L i` be, for every `i`, a
framed link of the thickened annulus whose underlying set is the `i` parallel copies of the
vertical band over the core circle at the heights `h '' parallelStrip i`, and let `b` be a basis
of the polynomials indexed by the natural numbers.  Then exactly one linear equivalence from the
skein module of the thickened annulus onto the polynomials takes the class of `L i` to `b i` for
every `i`: the classes of the parallel copies are a basis. -/
theorem existsUnique_linearEquiv_mk_copies {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hd : ∀ t, 0 < deriv h t)
    {L : ℕ → FramedLink (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ)}
    (hL : ∀ i, (L i : Set ((Circle × ℝ) × ℝ)) =
      (range fun a : Circle => (a, (0 : ℝ))) ×ˢ (h '' parallelStrip i))
    (b : Module.Basis ℕ R R[X]) :
    ∃! Φ : SkeinModule (thickenedOrientation annulusOrientation) R A ≃ₗ[R] R[X],
      ∀ i : ℕ, Φ (SkeinModule.mk (thickenedOrientation annulusOrientation) R A (L i)) = b i := by
  obtain ⟨b', hb'⟩ := exists_basis_annulus_core_pow R A
  have hc : ∀ i : ℕ, SkeinModule.mk (thickenedOrientation annulusOrientation) R A (L i) = b' i :=
    fun i => by rw [hb', mk_eq_annulus_core_pow_of_coe_eq R A hh hd i (hL i)]
  refine ⟨b'.equiv b (Equiv.refl ℕ), fun i => ?_, fun Ψ hΨ => ?_⟩
  · rw [hc i, Module.Basis.equiv_apply, Equiv.refl_apply]
  · apply LinearEquiv.toLinearMap_injective
    refine b'.ext fun i => ?_
    rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply,
      ← hc i, hΨ i]

open Polynomial in
/-- **The identification of the skein module of the solid torus with the polynomials exists and
is unique.**  Let `ε > 0` and let `L i` be, for every `i`, a framed link of the thickened
annulus whose underlying set is the `i` parallel copies of the band `(S¹ × 0) × [0, ε]` over the
core circle, at the heights of the parallel strips carried to `[0, ε]` by `t ↦ ε (t + 1) / 2`.
Then exactly one linear equivalence from the skein module of the thickened annulus onto the
polynomials takes the class of `L i` to `Xⁱ` for every `i`. -/
theorem existsUnique_linearEquiv_mk_solidTorus_copies {ε : ℝ} (hε : 0 < ε)
    {L : ℕ → FramedLink (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ)}
    (hL : ∀ i, (L i : Set ((Circle × ℝ) × ℝ)) =
      (range fun a : Circle => (a, (0 : ℝ))) ×ˢ
        ((fun t : ℝ => ε * (t + 1) / 2) '' parallelStrip i)) :
    ∃! Φ : SkeinModule (thickenedOrientation annulusOrientation) R A ≃ₗ[R] R[X],
      ∀ i : ℕ, Φ (SkeinModule.mk (thickenedOrientation annulusOrientation) R A (L i)) =
        X ^ i := by
  have h := existsUnique_linearEquiv_mk_copies R A (contDiff_heightScale ε)
    (deriv_heightScale_pos hε) hL (basisMonomials R)
  have hb : ∀ i : ℕ, basisMonomials R i = X ^ i := fun i => by
    rw [coe_basisMonomials, X_pow_eq_monomial]
  simpa only [hb] using h

end Annulus

end Skein

namespace Polynomial.Chebyshev

variable (R : Type*) [CommRing R]

/-- The Chebyshev polynomials `S_0 = 1`, `S_1 = X`, `S_2 = X ^ 2 - 1`, … form a basis of `R[X]`
over any commutative ring `R`: `S_n` is `X ^ n` plus terms of lower degree. -/
theorem exists_basis_S : ∃ b : Module.Basis ℕ R R[X], ∀ n : ℕ, b n = S R n := by
  classical
  obtain ⟨b, hb⟩ := (Polynomial.basisMonomials R).exists_coe_eq_of_sub_mem_span_lt id
    (fun n => S R n) (by
      intro n
      rcases subsingleton_or_nontrivial R with hR | hR
      · rw [Subsingleton.elim (S R n - basisMonomials R n) 0]
        exact Submodule.zero_mem _
      · have h : S R n - X ^ n ∈ degreeLT R n := by
          rw [mem_degreeLT]
          have h1 := natDegree_S_natCast R n
          have h2 := monic_S_natCast R n
          calc (S R n - X ^ n).degree < (S R n).degree :=
                degree_sub_lt_left (by rw [degree_X_pow, degree_eq_natDegree h2.ne_zero, h1])
                  h2.ne_zero (by rw [h2.leadingCoeff, leadingCoeff_X_pow])
            _ = n := by rw [degree_eq_natDegree h2.ne_zero, h1]
        rw [degreeLT_eq_span_X_pow] at h
        simp only [Polynomial.coe_basisMonomials, id, ← X_pow_eq_monomial]
        refine Submodule.span_mono ?_ h
        rintro y hy
        simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hy
        obtain ⟨m, hm, rfl⟩ := hy
        exact ⟨m, hm, rfl⟩)
  exact ⟨b, fun n => by rw [hb]⟩

end Polynomial.Chebyshev
