/-
The presentation of an algebra with a threaded basis by three generators and four relations.
-/
import Canon.Lemmas.Skein.TorusGenerators
import Canon.Lemmas.Skein.TorusPresentationIndep
import Canon.Lemmas.Algebra.TwoSidedIdealQuotient
import Mathlib.Algebra.FreeAlgebra
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Mathlib.RingTheory.Congruence.Basic

/-!
# The presentation of an algebra with a threaded basis

Let `K` be an algebra over a commutative ring `R` with a threaded family `T : ℤ × ℤ → K`
(`Skein.TorusProductToSum.IsThreadedFamily`) such that `1` and the `T v`, `v` in the half-plane
of representatives, form a basis of `K`.  Let `u`, `v` be a basis of the lattice `ℤ × ℤ` and `z`
a unit with `T u * T v = z T (u + v) + z⁻¹ T (u - v)`.  Then `K` is presented by the three
generators `x = T u`, `y = T v`, `w = T (u + v)` and the four relations

* `z x y - z⁻¹ y x = (z² - z⁻²) w`, `z y w - z⁻¹ w y = (z² - z⁻²) x`,
  `z w x - z⁻¹ x w = (z² - z⁻²) y`,
* `z² x² + z⁻² y² + z² w² - z x y w = 2 (z² + z⁻²)`.

This is the presentation of the skein algebra of the torus of Bullock and Przytycki.

## Main definitions and results

* `Skein.TorusProductToSum.presentationRelations`: the four relations, in the free algebra.
* `Skein.TorusProductToSum.IsThreadedFamily.torusRelations`: the relations hold for
  `t (1, 0)`, `t (0, 1)`, `t (1, 1)` in a threaded family `t`.
* `Skein.TorusProductToSum.IsThreadedFamily.presentation_of_basis`: the presentation.
* `Skein.TorusProductToSum.exists_algEquiv_quotient_of_presentation`: the presentation as an
  isomorphism from the quotient of the free algebra.

The proof: the relations hold by the product-to-sum formula.  In any algebra with three elements
obeying the relations, every polynomial in the three is a combination of the monomials
`x ^ a * y ^ b * w ^ c` with `a b c = 0` (`Skein.TorusProductToSum.TorusRelations.adjoin_le_span`).
In `K` these monomials are linearly independent
(`Skein.TorusProductToSum.IsThreadedFamily.linearIndependent_normalMonomial`).
-/

open Set

namespace Skein
namespace TorusProductToSum

variable {R K : Type*} [CommRing R] [Ring K] [Algebra R K]

/-! ### The relations in an algebra with a threaded family -/

/-- The product-to-sum formula with the determinant, the sum and the difference given. -/
theorem IsThreadedFamily.mul_eq {z : Rˣ} {t : ℤ × ℤ → K} (ht : IsThreadedFamily z t)
    (v w : ℤ × ℤ) {d : ℤ} {s u : ℤ × ℤ} (hd : det v w = d) (hs : v + w = s) (hu : v - w = u) :
    t v * t w = zp z d • t s + zp z (-d) • t u := by
  subst hd hs hu
  exact ht.2.2 v w

/-- The first commutator relation of a threaded family. -/
theorem IsThreadedFamily.commutator₀ {z : Rˣ} {t : ℤ × ℤ → K} (ht : IsThreadedFamily z t) :
    zp z 1 • (t (1, 0) * t (0, 1)) - zp z (-1) • (t (0, 1) * t (1, 0)) =
      (zp z 2 - zp z (-2)) • t (1, 1) := by
  have h1 := ht.mul_eq (1, 0) (0, 1) (d := 1) (s := (1, 1)) (u := (1, -1)) rfl rfl rfl
  have h2 := ht.mul_eq (0, 1) (1, 0) (d := -1) (s := (1, 1)) (u := (-1, 1)) rfl rfl rfl
  have h3 : t (-1, 1) = t (1, -1) := by simpa using ht.2.1 (1, -1)
  rw [h1, h2, h3]
  simp only [smul_add, zp_smul_smul]
  norm_num
  module

/-- The second commutator relation of a threaded family. -/
theorem IsThreadedFamily.commutator₁ {z : Rˣ} {t : ℤ × ℤ → K} (ht : IsThreadedFamily z t) :
    zp z 1 • (t (0, 1) * t (1, 1)) - zp z (-1) • (t (1, 1) * t (0, 1)) =
      (zp z 2 - zp z (-2)) • t (1, 0) := by
  have h1 := ht.mul_eq (0, 1) (1, 1) (d := -1) (s := (1, 2)) (u := (-1, 0)) rfl rfl rfl
  have h2 := ht.mul_eq (1, 1) (0, 1) (d := 1) (s := (1, 2)) (u := (1, 0)) rfl rfl rfl
  have h3 : t (-1, 0) = t (1, 0) := by simpa using ht.2.1 (1, 0)
  rw [h1, h2, h3]
  simp only [smul_add, zp_smul_smul]
  norm_num
  module

/-- The third commutator relation of a threaded family. -/
theorem IsThreadedFamily.commutator₂ {z : Rˣ} {t : ℤ × ℤ → K} (ht : IsThreadedFamily z t) :
    zp z 1 • (t (1, 1) * t (1, 0)) - zp z (-1) • (t (1, 0) * t (1, 1)) =
      (zp z 2 - zp z (-2)) • t (0, 1) := by
  have h1 := ht.mul_eq (1, 1) (1, 0) (d := -1) (s := (2, 1)) (u := (0, 1)) rfl rfl rfl
  have h2 := ht.mul_eq (1, 0) (1, 1) (d := 1) (s := (2, 1)) (u := (0, -1)) rfl rfl rfl
  have h3 : t (0, -1) = t (0, 1) := by simpa using ht.2.1 (0, 1)
  rw [h1, h2, h3]
  simp only [smul_add, zp_smul_smul]
  norm_num
  module

/-- The long relation of a threaded family. -/
theorem IsThreadedFamily.longRelation {z : Rˣ} {t : ℤ × ℤ → K} (ht : IsThreadedFamily z t) :
    zp z 2 • t (1, 0) ^ 2 + zp z (-2) • t (0, 1) ^ 2 + zp z 2 • t (1, 1) ^ 2 -
        zp z 1 • (t (1, 0) * t (0, 1) * t (1, 1)) =
      algebraMap R K (2 * (zp z 2 + zp z (-2))) := by
  have hx := ht.mul_eq (1, 0) (1, 0) (d := 0) (s := (2, 0)) (u := (0, 0)) rfl rfl rfl
  have hy := ht.mul_eq (0, 1) (0, 1) (d := 0) (s := (0, 2)) (u := (0, 0)) rfl rfl rfl
  have hw := ht.mul_eq (1, 1) (1, 1) (d := 0) (s := (2, 2)) (u := (0, 0)) rfl rfl rfl
  have hxy := ht.mul_eq (1, 0) (0, 1) (d := 1) (s := (1, 1)) (u := (1, -1)) rfl rfl rfl
  have hvw := ht.mul_eq (1, -1) (1, 1) (d := 2) (s := (2, 0)) (u := (0, -2)) rfl rfl rfl
  have h3 : t (0, -2) = t (0, 2) := by simpa using ht.2.1 (0, 2)
  have h0 : t (0, 0) = 2 := ht.1
  rw [pow_two, pow_two, pow_two, hx, hy, hxy, add_mul, smul_mul_assoc, smul_mul_assoc, hw, hvw, h3,
    h0, Algebra.algebraMap_eq_smul_one]
  have h2 : (2 : K) = (2 : R) • (1 : K) := by
    rw [ofNat_smul_eq_nsmul, two_nsmul, one_add_one_eq_two]
  simp only [smul_add, zp_smul_smul]
  norm_num
  rw [h2]
  module

/-- The members `t (1, 0)`, `t (0, 1)`, `t (1, 1)` of a threaded family obey the relations of
Bullock and Przytycki. -/
theorem IsThreadedFamily.torusRelations {z : Rˣ} {t : ℤ × ℤ → K} (ht : IsThreadedFamily z t) :
    TorusRelations z (t (1, 0)) (t (0, 1)) (t (1, 1)) :=
  ⟨ht.commutator₀, ht.commutator₁, ht.commutator₂, ht.longRelation⟩

/-! ### The relations in the free algebra -/

/-- The relations of Bullock and Przytycki, in the free algebra on three generators `X₀`, `X₁`,
`X₂`: the three deformed commutators `z Xᵢ Xᵢ₊₁ - z⁻¹ Xᵢ₊₁ Xᵢ - (z² - z⁻²) Xᵢ₊₂` and the element
`z² X₀² + z⁻² X₁² + z² X₂² - z X₀ X₁ X₂ - 2 (z² + z⁻²)`. -/
def presentationRelations (z : Rˣ) : Set (FreeAlgebra R (Fin 3)) :=
  {zp z 1 • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1) -
      zp z (-1) • (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0) -
      (zp z 2 - zp z (-2)) • FreeAlgebra.ι R 2,
    zp z 1 • (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2) -
      zp z (-1) • (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 1) -
      (zp z 2 - zp z (-2)) • FreeAlgebra.ι R 0,
    zp z 1 • (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 0) -
      zp z (-1) • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 2) -
      (zp z 2 - zp z (-2)) • FreeAlgebra.ι R 1,
    zp z 2 • FreeAlgebra.ι R 0 ^ 2 + zp z (-2) • FreeAlgebra.ι R 1 ^ 2 +
        zp z 2 • FreeAlgebra.ι R 2 ^ 2 -
      zp z 1 • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2) -
      algebraMap R (FreeAlgebra R (Fin 3)) (2 * (zp z 2 + zp z (-2)))}

/-- The relations of Bullock and Przytycki, with the powers of the parameter written out. -/
theorem presentationRelations_eq (z : Rˣ) :
    presentationRelations (R := R) z =
      {(z : R) • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1) -
          ((z⁻¹ : Rˣ) : R) • (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0) -
          ((z : R) ^ 2 - ((z⁻¹ : Rˣ) : R) ^ 2) • FreeAlgebra.ι R 2,
        (z : R) • (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2) -
          ((z⁻¹ : Rˣ) : R) • (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 1) -
          ((z : R) ^ 2 - ((z⁻¹ : Rˣ) : R) ^ 2) • FreeAlgebra.ι R 0,
        (z : R) • (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 0) -
          ((z⁻¹ : Rˣ) : R) • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 2) -
          ((z : R) ^ 2 - ((z⁻¹ : Rˣ) : R) ^ 2) • FreeAlgebra.ι R 1,
        (z : R) ^ 2 • FreeAlgebra.ι R 0 ^ 2 + ((z⁻¹ : Rˣ) : R) ^ 2 • FreeAlgebra.ι R 1 ^ 2 +
            (z : R) ^ 2 • FreeAlgebra.ι R 2 ^ 2 -
          (z : R) • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2) -
          algebraMap R (FreeAlgebra R (Fin 3)) (2 * (z : R) ^ 2 + 2 * ((z⁻¹ : Rˣ) : R) ^ 2)} := by
  have e2 : zp z 2 = (z : R) ^ 2 := by
    rw [zp, zpow_ofNat, Units.val_pow_eq_pow_val]
  have em2 : zp z (-2) = ((z⁻¹ : Rˣ) : R) ^ 2 := by
    rw [zp, zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val]
  rw [presentationRelations, zp_one, zp_neg_one, e2, em2, mul_add]

/-- A homomorphism from the free algebra on three generators kills the relations of Bullock and
Przytycki exactly when the images of the generators obey them. -/
theorem map_presentationRelations_iff {Q : Type*} [Ring Q] [Algebra R Q] (z : Rˣ)
    (φ : FreeAlgebra R (Fin 3) →ₐ[R] Q) :
    (∀ r ∈ presentationRelations z, φ r = 0) ↔
      TorusRelations z (φ (FreeAlgebra.ι R 0)) (φ (FreeAlgebra.ι R 1)) (φ (FreeAlgebra.ι R 2)) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := h _ (Or.inl rfl)
      simpa only [map_sub, map_smul, map_mul, sub_eq_zero] using h1
    · have h1 := h _ (Or.inr (Or.inl rfl))
      simpa only [map_sub, map_smul, map_mul, sub_eq_zero] using h1
    · have h1 := h _ (Or.inr (Or.inr (Or.inl rfl)))
      simpa only [map_sub, map_smul, map_mul, sub_eq_zero] using h1
    · have h1 := h _ (Or.inr (Or.inr (Or.inr rfl)))
      simpa only [map_sub, map_add, map_smul, map_mul, map_pow, AlgHom.commutes, sub_eq_zero]
        using h1
  · rintro ⟨h0, h1, h2, h3⟩ r hr
    rcases hr with rfl | rfl | rfl | rfl
    · simpa only [map_sub, map_smul, map_mul, sub_eq_zero] using h0
    · simpa only [map_sub, map_smul, map_mul, sub_eq_zero] using h1
    · simpa only [map_sub, map_smul, map_mul, sub_eq_zero] using h2
    · simpa only [map_sub, map_add, map_smul, map_mul, map_pow, AlgHom.commutes, sub_eq_zero]
        using h3

/-- A homomorphism of algebras sends normal monomials to normal monomials. -/
theorem map_normalMonomial {Q Q' : Type*} [Ring Q] [Algebra R Q] [Ring Q'] [Algebra R Q']
    (φ : Q →ₐ[R] Q') (x y w : Q) (n : NormalIndex) :
    φ (normalMonomial x y w n) = normalMonomial (φ x) (φ y) (φ w) n := by
  simp only [normalMonomial, map_mul, map_pow]

/-! ### Coordinates and bases of the lattice -/

/-- The members of a threaded family which forms a basis together with the unit are separated by
the coordinate functionals of the basis. -/
theorem IsThreadedFamily.hasCoordinates_of_basis {ζ : Rˣ} {T : ℤ × ℤ → K}
    (hT : IsThreadedFamily ζ T) (b : Module.Basis (Option {v : ℤ × ℤ // IsRep v}) R K)
    (hb : ∀ o, b o = repFamily T o) : HasCoordinates R T := by
  have h1 : (1 : K) = b none := (hb none).symm
  have hrep : ∀ v : ℤ × ℤ, v ≠ 0 → ∃ r : {v : ℤ × ℤ // IsRep v},
      T v = b (some r) ∧ (r.1 = v ∨ r.1 = -v) := by
    intro v hv
    rcases eq_zero_or_isRep_or_isRep_neg v with h0 | h | h
    · exact absurd h0 hv
    · exact ⟨⟨v, h⟩, (hb (some ⟨v, h⟩)).symm, Or.inl rfl⟩
    · exact ⟨⟨-v, h⟩, (hT.2.1 v).symm.trans (hb (some ⟨-v, h⟩)).symm, Or.inr rfl⟩
  refine ⟨⟨b.coord none, ?_, fun v hv => ?_⟩, fun v₀ hv₀ => ?_⟩
  · rw [h1, Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_same]
  · obtain ⟨r, hr, -⟩ := hrep v hv
    rw [hr, Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_of_ne (by simp)]
  · obtain ⟨r₀, hr₀, hr₀'⟩ := hrep v₀ hv₀
    have hc1 : b.coord (some r₀) 1 = 0 := by
      rw [h1, Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_of_ne (by simp)]
    refine ⟨b.coord (some r₀), hc1, ?_, fun v hv hv' => ?_⟩
    · rw [hr₀, Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_same]
    · rcases eq_or_ne v 0 with rfl | hv0
      · rw [hT.1, ← one_add_one_eq_two, map_add, hc1, add_zero]
      · obtain ⟨r, hr, hr'⟩ := hrep v hv0
        have hne : r ≠ r₀ := by
          rintro rfl
          rcases hr' with e | e <;> rcases hr₀' with e' | e'
          · exact hv (e.symm.trans e')
          · exact hv' (e.symm.trans e')
          · exact hv' (by rw [← e', e, neg_neg])
          · exact hv (neg_injective (e.symm.trans e'))
        rw [hr, Module.Basis.coord_apply, b.repr_self,
          Finsupp.single_eq_of_ne (fun h => hne (Option.some_injective _ h).symm)]

/-- The determinants of a combination of two vectors with the two vectors. -/
theorem det_comb (u v : ℤ × ℤ) (a b : ℤ) :
    det (a • u + b • v) v = a * det u v ∧ det u (a • u + b • v) = b * det u v := by
  simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor <;> ring

/-- A basis `u`, `v` of the lattice of pairs of integers gives an injective parametrisation
`(a, b) ↦ a u + b v`. -/
theorem comb_injective {u v : ℤ × ℤ} (hdet : det u v = 1 ∨ det u v = -1) :
    Function.Injective fun p : ℤ × ℤ => p.1 • u + p.2 • v := by
  intro p q h
  have h' : p.1 • u + p.2 • v = q.1 • u + q.2 • v := h
  have h1 : p.1 * det u v = q.1 * det u v := by
    rw [← (det_comb u v p.1 p.2).1, ← (det_comb u v q.1 q.2).1, h']
  have h2 : p.2 * det u v = q.2 * det u v := by
    rw [← (det_comb u v p.1 p.2).2, ← (det_comb u v q.1 q.2).2, h']
  rcases hdet with hd | hd <;> rw [hd] at h1 h2
  · exact Prod.ext (by linarith) (by linarith)
  · exact Prod.ext (by linarith) (by linarith)

/-- A basis `u`, `v` of the lattice of pairs of integers gives a surjective parametrisation
`(a, b) ↦ a u + b v`. -/
theorem comb_surjective {u v : ℤ × ℤ} (hdet : det u v = 1 ∨ det u v = -1) :
    Function.Surjective fun p : ℤ × ℤ => p.1 • u + p.2 • v := by
  intro r
  have hdd : (u.1 * v.2 - u.2 * v.1) * (u.1 * v.2 - u.2 * v.1) = 1 := by
    have e : u.1 * v.2 - u.2 * v.1 = det u v := rfl
    rw [e]
    rcases hdet with hd | hd <;> rw [hd] <;> norm_num
  refine ⟨(det u v * det r v, det u v * det u r), Prod.ext ?_ ?_⟩
  · simp only [det, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination r.1 * hdd
  · simp only [det, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination r.2 * hdd

/-- A threaded family read along a basis `u`, `v` of the lattice is a threaded family, for the
parameter raised to the determinant of the basis. -/
theorem IsThreadedFamily.comp_comb {ζ z : Rˣ} {T : ℤ × ℤ → K} (hT : IsThreadedFamily ζ T)
    (u v : ℤ × ℤ) (hz : z = ζ ^ det u v) :
    IsThreadedFamily z fun p : ℤ × ℤ => T (p.1 • u + p.2 • v) := by
  refine ⟨?_, fun p => ?_, fun p q => ?_⟩
  · simpa using hT.1
  · have e : (-p).1 • u + (-p).2 • v = -(p.1 • u + p.2 • v) := by
      simp only [Prod.fst_neg, Prod.snd_neg, neg_smul]
      abel
    show T ((-p).1 • u + (-p).2 • v) = T (p.1 • u + p.2 • v)
    rw [e, hT.2.1]
  · have e1 : (p + q).1 • u + (p + q).2 • v = (p.1 • u + p.2 • v) + (q.1 • u + q.2 • v) := by
      simp only [Prod.fst_add, Prod.snd_add, add_smul]
      abel
    have e2 : (p - q).1 • u + (p - q).2 • v = (p.1 • u + p.2 • v) - (q.1 • u + q.2 • v) := by
      simp only [Prod.fst_sub, Prod.snd_sub, sub_smul]
      abel
    have e3 : det (p.1 • u + p.2 • v) (q.1 • u + q.2 • v) = det u v * det p q := by
      simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have e4 : ∀ k : ℤ, zp z k = zp ζ (det u v * k) := by
      intro k
      rw [hz]
      simp only [zp, zpow_mul]
    show T (p.1 • u + p.2 • v) * T (q.1 • u + q.2 • v) =
      zp z (det p q) • T ((p + q).1 • u + (p + q).2 • v) +
        zp z (-det p q) • T ((p - q).1 • u + (p - q).2 • v)
    rw [hT.2.2, e1, e2, e3, e4, e4, mul_neg]

/-! ### The presentation -/

/-- **The presentation of an algebra with a threaded basis.**  Let `T` be a threaded family of an
algebra `K` which, with the unit, forms a basis of `K` along the half-plane of representatives.
Let `u`, `v` be a basis of the lattice of pairs of integers and `z` a unit with
`T u * T v = z T (u + v) + z⁻¹ T (u - v)`.  Then the homomorphism from the free algebra on three
generators which sends them to `T u`, `T v`, `T (u + v)` is surjective, and its kernel is the
two-sided ideal generated by the relations of Bullock and Przytycki for `z`. -/
theorem IsThreadedFamily.presentation_of_basis {ζ z : Rˣ} {T : ℤ × ℤ → K}
    (hT : IsThreadedFamily ζ T) (b : Module.Basis (Option {v : ℤ × ℤ // IsRep v}) R K)
    (hb : ∀ o, b o = repFamily T o) {u v : ℤ × ℤ} (hdet : det u v = 1 ∨ det u v = -1)
    (h : T u * T v = zp z 1 • T (u + v) + zp z (-1) • T (u - v)) :
    Function.Surjective (FreeAlgebra.lift R ![T u, T v, T (u + v)]) ∧
      TwoSidedIdeal.ker (FreeAlgebra.lift R ![T u, T v, T (u + v)]) =
        TwoSidedIdeal.span (presentationRelations z) := by
  have hcT := hT.hasCoordinates_of_basis b hb
  -- the vectors `u + v` and `u - v` are different up to sign
  have hv0 : v ≠ 0 := by
    rintro rfl
    rcases hdet with hd | hd <;> simp [det] at hd
  have hu0 : u ≠ 0 := by
    rintro rfl
    rcases hdet with hd | hd <;> simp [det] at hd
  have hs0 : u + v ≠ 0 := by
    intro h0
    have e : v = -u := (neg_eq_of_add_eq_zero_right h0).symm
    rw [e, det_neg_right, det_self] at hdet
    rcases hdet with hd | hd <;> simp at hd
  have hd1 : u - v ≠ u + v := by
    intro h0
    refine hv0 (Prod.ext ?_ ?_)
    · have := congrArg Prod.fst h0
      simp only [Prod.fst_sub, Prod.fst_add] at this
      show v.1 = 0
      omega
    · have := congrArg Prod.snd h0
      simp only [Prod.snd_sub, Prod.snd_add] at this
      show v.2 = 0
      omega
  have hd2 : u - v ≠ -(u + v) := by
    intro h0
    refine hu0 (Prod.ext ?_ ?_)
    · have := congrArg Prod.fst h0
      simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_neg] at this
      show u.1 = 0
      omega
    · have := congrArg Prod.snd h0
      simp only [Prod.snd_sub, Prod.snd_add, Prod.snd_neg] at this
      show u.2 = 0
      omega
  -- the parameter
  have hz : z = ζ ^ det u v := by
    obtain ⟨c, -, c1, c0⟩ := hcT.2 (u + v) hs0
    have h1 := congrArg c (h.symm.trans (hT.2.2 u v))
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, c1, c0 _ hd1 hd2] at h1
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at h1
    apply Units.ext
    rw [← zp_one z, h1]
    rfl
  -- the family along the basis
  set t : ℤ × ℤ → K := fun p => T (p.1 • u + p.2 • v) with ht_def
  have ht : IsThreadedFamily z t := hT.comp_comb u v hz
  have hinj := comb_injective hdet
  have hsurj := comb_surjective hdet
  have ht10 : t (1, 0) = T u := by simp [ht_def]
  have ht01 : t (0, 1) = T v := by simp [ht_def]
  have ht11 : t (1, 1) = T (u + v) := by simp [ht_def]
  have hct : HasCoordinates R t := by
    refine ⟨?_, fun p₀ hp₀ => ?_⟩
    · obtain ⟨c, c1, c0⟩ := hcT.1
      refine ⟨c, c1, fun p hp => c0 _ fun h0 => hp (hinj ?_)⟩
      simpa using h0
    · have hne : p₀.1 • u + p₀.2 • v ≠ 0 := fun h0 => hp₀ (hinj (by simpa using h0))
      obtain ⟨c, c1, cv, c0⟩ := hcT.2 _ hne
      refine ⟨c, c1, cv, fun p hp hp' => c0 _ (fun h0 => hp (hinj h0)) fun h0 => hp' (hinj ?_)⟩
      show p.1 • u + p.2 • v = (-p₀).1 • u + (-p₀).2 • v
      rw [h0]
      simp only [Prod.fst_neg, Prod.snd_neg, neg_smul]
      abel
  have hrel : TorusRelations z (T u) (T v) (T (u + v)) := by
    have := ht.torusRelations
    rwa [ht10, ht01, ht11] at this
  have hli : LinearIndependent R (normalMonomial (T u) (T v) (T (u + v))) := by
    have := ht.linearIndependent_normalMonomial hct
    rwa [ht10, ht01, ht11] at this
  set φ := FreeAlgebra.lift R ![T u, T v, T (u + v)] with hφ
  have hφ0 : φ (FreeAlgebra.ι R 0) = T u := FreeAlgebra.lift_ι_apply _ _
  have hφ1 : φ (FreeAlgebra.ι R 1) = T v := FreeAlgebra.lift_ι_apply _ _
  have hφ2 : φ (FreeAlgebra.ι R 2) = T (u + v) := FreeAlgebra.lift_ι_apply _ _
  refine ⟨?_, ?_⟩
  · -- surjectivity
    have hT_mem : ∀ r : ℤ × ℤ, T r ∈ φ.range := by
      intro r
      obtain ⟨p, rfl⟩ := hsurj r
      have h1 := ht.mem_adjoin (R := R) p
      have hle : Algebra.adjoin R ({t (0, 1), t (1, 0), t (1, 1)} : Set K) ≤ φ.range := by
        refine Algebra.adjoin_le ?_
        rintro _ (rfl | rfl | rfl)
        · exact ⟨_, hφ1.trans ht01.symm⟩
        · exact ⟨_, hφ0.trans ht10.symm⟩
        · exact ⟨_, hφ2.trans ht11.symm⟩
      exact hle h1
    have hb_mem : ∀ o, b o ∈ Subalgebra.toSubmodule φ.range := by
      intro o
      rw [hb]
      rcases o with _ | r
      · exact Subalgebra.one_mem _
      · exact hT_mem r.1
    have hle : Submodule.span R (range b) ≤ Subalgebra.toSubmodule φ.range :=
      Submodule.span_le.2 (range_subset_iff.2 hb_mem)
    rw [b.span_eq] at hle
    intro y
    exact hle Submodule.mem_top
  · -- the kernel
    have hle : TwoSidedIdeal.span (presentationRelations z) ≤ TwoSidedIdeal.ker φ := by
      refine TwoSidedIdeal.span_le.2 fun r hr => ?_
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
      refine (map_presentationRelations_iff z φ).2 ?_ r hr
      rwa [hφ0, hφ1, hφ2]
    refine le_antisymm (fun f hf => ?_) hle
    set I := TwoSidedIdeal.span (presentationRelations (R := R) z) with hI
    set π : FreeAlgebra R (Fin 3) →ₐ[R] I.ringCon.Quotient := I.ringCon.mkₐ R with hπ
    have hπ_eq : ∀ a a' : FreeAlgebra R (Fin 3), π a = π a' → a - a' ∈ I := by
      intro a a' haa
      have h1 : I.ringCon a a' := (RingCon.eq _).1 haa
      exact (TwoSidedIdeal.rel_iff I a a').1 h1
    have hπrel : TorusRelations z (π (FreeAlgebra.ι R 0)) (π (FreeAlgebra.ι R 1))
        (π (FreeAlgebra.ι R 2)) := by
      refine (map_presentationRelations_iff z π).1 fun r hr => ?_
      have h1 : I.ringCon r 0 := (TwoSidedIdeal.mem_iff I r).1 (TwoSidedIdeal.subset_span hr)
      exact ((RingCon.eq _).2 h1).trans (map_zero π)
    have hmem : ∀ a : FreeAlgebra R (Fin 3), π a ∈ Algebra.adjoin R
        ({π (FreeAlgebra.ι R 0), π (FreeAlgebra.ι R 1), π (FreeAlgebra.ι R 2)} :
          Set I.ringCon.Quotient) := by
      intro a
      induction a using FreeAlgebra.induction with
      | grade0 r =>
        rw [AlgHom.commutes]
        exact Subalgebra.algebraMap_mem _ r
      | grade1 i =>
        refine Algebra.subset_adjoin ?_
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      | mul a a' ha ha' =>
        rw [map_mul]
        exact Subalgebra.mul_mem _ ha ha'
      | add a a' ha ha' =>
        rw [map_add]
        exact Subalgebra.add_mem _ ha ha'
    have hspan := hπrel.adjoin_le_span (hmem f)
    obtain ⟨l, hl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hspan
    set g : FreeAlgebra R (Fin 3) := l.sum fun n a =>
      a • normalMonomial (FreeAlgebra.ι R 0) (FreeAlgebra.ι R 1) (FreeAlgebra.ι R 2) n with hg
    have hπg : π g = π f := by
      rw [hg, map_finsuppSum, ← hl]
      simp only [map_smul, map_normalMonomial]
    have hfg : f - g ∈ I := hπ_eq f g hπg.symm
    have hφg : φ g = 0 := by
      have h1 := (TwoSidedIdeal.mem_ker φ).1 (hle hfg)
      rw [map_sub, (TwoSidedIdeal.mem_ker φ).1 hf, zero_sub, neg_eq_zero] at h1
      exact h1
    have hl0 : l = 0 := by
      refine linearIndependent_iff.1 hli l ?_
      rw [Finsupp.linearCombination_apply]
      rw [hg, map_finsuppSum] at hφg
      simpa only [map_smul, map_normalMonomial, hφ0, hφ1, hφ2] using hφg
    have hg0 : g = 0 := by rw [hg, hl0, Finsupp.sum_zero_index]
    rw [hg0, sub_zero] at hfg
    exact hfg

/-- A presentation is carried back along an isomorphism of algebras: if the homomorphism from a
free algebra given by the images of a family under an isomorphism is surjective with kernel `I`,
so is the homomorphism given by the family. -/
theorem surjective_lift_and_ker_of_algEquiv {X B B' : Type*} [Ring B] [Ring B'] [Algebra R B]
    [Algebra R B'] (σ : B ≃ₐ[R] B') (g : X → B) {I : TwoSidedIdeal (FreeAlgebra R X)}
    (h : Function.Surjective (FreeAlgebra.lift R (σ ∘ g)) ∧
      TwoSidedIdeal.ker (FreeAlgebra.lift R (σ ∘ g)) = I) :
    Function.Surjective (FreeAlgebra.lift R g) ∧ TwoSidedIdeal.ker (FreeAlgebra.lift R g) = I := by
  have hcomp : ∀ a, σ (FreeAlgebra.lift R g a) = FreeAlgebra.lift R (σ ∘ g) a := by
    have e : (σ : B →ₐ[R] B').comp (FreeAlgebra.lift R g) = FreeAlgebra.lift R (σ ∘ g) := by
      apply FreeAlgebra.hom_ext
      funext i
      simp only [Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply,
        AlgEquiv.coe_toAlgHom]
    intro a
    exact congrArg (fun f => f a) e
  refine ⟨fun y => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := h.1 (σ y)
    exact ⟨a, σ.injective ((hcomp a).trans ha)⟩
  · rw [← h.2]
    refine le_antisymm (fun a ha => ?_) fun a ha => ?_
    · refine (TwoSidedIdeal.mem_ker _).2 ?_
      rw [← hcomp a, (TwoSidedIdeal.mem_ker _).1 ha, map_zero]
    · refine (TwoSidedIdeal.mem_ker _).2 ?_
      have h0 := (TwoSidedIdeal.mem_ker _).1 ha
      rw [← hcomp a] at h0
      exact (map_eq_zero_iff σ σ.injective).1 h0

/-- **A presentation as an isomorphism from the quotient of the free algebra.**  If the
homomorphism from the free algebra on three generators which sends them to `a`, `b`, `c` is
surjective with kernel the two-sided ideal generated by the relations of Bullock and Przytycki,
then the quotient of the free algebra by the two-sided ideal generated by the relations, with
the powers of the parameter written out, is isomorphic to the algebra, by an isomorphism sending
the classes of the three generators to `a`, `b`, `c`. -/
theorem exists_algEquiv_quotient_of_presentation {B : Type*} [Ring B] [Algebra R B] (z : Rˣ)
    {a b c : B} (hs : Function.Surjective (FreeAlgebra.lift R ![a, b, c]))
    (hk : TwoSidedIdeal.ker (FreeAlgebra.lift R ![a, b, c]) =
      TwoSidedIdeal.span (presentationRelations z)) :
    ∃ I : TwoSidedIdeal (FreeAlgebra R (Fin 3)),
      I = TwoSidedIdeal.span
        {(z : R) • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1) -
            ((z⁻¹ : Rˣ) : R) • (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0) -
            ((z : R) ^ 2 - ((z⁻¹ : Rˣ) : R) ^ 2) • FreeAlgebra.ι R 2,
          (z : R) • (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2) -
            ((z⁻¹ : Rˣ) : R) • (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 1) -
            ((z : R) ^ 2 - ((z⁻¹ : Rˣ) : R) ^ 2) • FreeAlgebra.ι R 0,
          (z : R) • (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 0) -
            ((z⁻¹ : Rˣ) : R) • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 2) -
            ((z : R) ^ 2 - ((z⁻¹ : Rˣ) : R) ^ 2) • FreeAlgebra.ι R 1,
          (z : R) ^ 2 • FreeAlgebra.ι R 0 ^ 2 + ((z⁻¹ : Rˣ) : R) ^ 2 • FreeAlgebra.ι R 1 ^ 2 +
              (z : R) ^ 2 • FreeAlgebra.ι R 2 ^ 2 -
            (z : R) • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2) -
            algebraMap R (FreeAlgebra R (Fin 3)) (2 * (z : R) ^ 2 + 2 * ((z⁻¹ : Rˣ) : R) ^ 2)} ∧
      ∃ e : I.ringCon.Quotient ≃ₐ[R] B,
        e (I.ringCon.mk' (FreeAlgebra.ι R 0)) = a ∧ e (I.ringCon.mk' (FreeAlgebra.ι R 1)) = b ∧
          e (I.ringCon.mk' (FreeAlgebra.ι R 2)) = c := by
  obtain ⟨e, he⟩ := TwoSidedIdeal.exists_algEquiv_quotient_of_ker_eq _ hs
    (hk.trans (congrArg TwoSidedIdeal.span (presentationRelations_eq z)))
  exact ⟨_, rfl, e, (he _).trans (FreeAlgebra.lift_ι_apply _ _),
    (he _).trans (FreeAlgebra.lift_ι_apply _ _), (he _).trans (FreeAlgebra.lift_ι_apply _ _)⟩

end TorusProductToSum
end Skein
