/-
The gluing map of a lens space on the skein algebra of the torus.
-/
import Canon.Lemmas.Skein.LensSpace.Swap
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.TorusCrossing
import Canon.Lemmas.Skein.TorusThreaded
import Canon.Skein.TorusThreaded

/-!
# The gluing map of a lens space on the skein algebra of the torus

The gluing map `((l, m), t) ↦ ((l^{-a} m^{-p}, l^{-b} m^{-q}), -t)` of the two tubes of the lens
space `L(p, q)` (`Skein.Lens.gluing`, with `a q - b p = -1`) induces a linear map of the skein
algebra of the torus.  It turns the heights upside down, so the induced map reverses products
(`Skein.Lens.map_gluing_mul`) and fixes the scalars; it sends the curve of slope `(m, n)` to the
curve of slope `(a m + p n, b m + q n)`, and therefore the threaded element `(m, n)_T` to
`(a m + p n, b m + q n)_T` for all pairs of integers (`Skein.Lens.map_gluing_torusThreaded`).

## Main results

* `Skein.Lens.map_gluing_mul`, `Skein.Lens.map_gluing_algebraMap`,
  `Skein.Lens.map_gluing_aeval`.
* `Skein.Lens.image_gluing_torusCurve_prod`, `Skein.Lens.map_gluing_torusThreaded`.
-/

open Set Function Polynomial
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Lens

variable {a b : ℤ} {p : ℕ} {q : ℤ}

/-- The gluing map after the push to positive heights is the push to negative heights after the
gluing map. -/
theorem gluing_prodMap_up (a b : ℤ) (p : ℕ) (q : ℤ) (x : (Circle × Circle) × ℝ) :
    gluing a b p q (Prod.map id Height.up x) = Prod.map id Height.down (gluing a b p q x) := by
  simp [gluing, Height.up, Height.down]

/-- The gluing map after the push to negative heights is the push to positive heights after the
gluing map. -/
theorem gluing_prodMap_down (a b : ℤ) (p : ℕ) (q : ℤ) (x : (Circle × Circle) × ℝ) :
    gluing a b p q (Prod.map id Height.down x) = Prod.map id Height.up (gluing a b p q x) := by
  simp [gluing, Height.up, Height.down]

/-- The gluing map turns a stack upside down. -/
theorem map_gluing_stack (hdet : a * q - b * p = -1)
    (L₁ L₂ : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)) :
    ((L₁.stack L₂).map (gluing a b p q) :
        FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)) =
      (L₂.map (gluing a b p q)).stack (L₁.map (gluing a b p q)) := by
  have hc := contMDiff_gluing a b p q
  have hi := injective_gluing hdet
  have hs := preserves_gluing hdet
  refine FramedLink.ext ?_
  rw [FramedLink.coe_map hc hi hs, FramedLink.coe_stack, FramedLink.coe_stack,
    FramedLink.coe_map hc hi hs, FramedLink.coe_map hc hi hs, image_union, image_image,
    image_image, image_image, image_image, union_comm]
  congr 1
  · exact image_congr fun x _ => gluing_prodMap_down a b p q x
  · exact image_congr fun x _ => gluing_prodMap_up a b p q x

/-- The gluing map carries the band over the curve of slope `(m, n)` onto the band over the
curve of slope `(a m + p n, b m + q n)`. -/
theorem image_gluing_torusCurve_prod (a b : ℤ) (p : ℕ) (q : ℤ) (m n : ℤ) :
    gluing a b p q '' (torusCurve m n ×ˢ Icc (-1 : ℝ) 1) =
      torusCurve (a * m + p * n) (b * m + q * n) ×ˢ Icc (-1 : ℝ) 1 := by
  have h1 : gluing a b p q = Prod.map (Torus.linMap (-a) (-p) (-b) (-q)) Neg.neg := rfl
  have h2 : Torus.linMap (-a) (-p) (-b) (-q) '' torusCurve m n =
      torusCurve (-(a * m + p * n)) (-(b * m + q * n)) := by
    have h3 := Torus.linMap_image_range_slopeMap (-a) (-p) (-b) (-q) m n
    have e1 : -a * m + -(p : ℤ) * n = -(a * m + p * n) := by ring
    have e2 : -b * m + -q * n = -(b * m + q * n) := by ring
    rw [e1, e2] at h3
    exact h3
  rw [h1, prodMap_image_prod, h2, torusCurve_neg_neg, image_neg_Icc, neg_neg]

section Algebra

variable (R : Type*) [CommRing R] (A : Rˣ)

set_option maxSynthPendingDepth 3 in
/-- The linear map induced by the gluing map reverses products. -/
theorem map_gluing_mul (hdet : a * q - b * p = -1)
    (x y : SkeinModule (thickenedOrientation Surface.torusOrientation) R A) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation)
        (thickenedOrientation Surface.torusOrientation) R A (gluing a b p q) (x * y) =
      SkeinModule.map (thickenedOrientation Surface.torusOrientation)
          (thickenedOrientation Surface.torusOrientation) R A (gluing a b p q) y *
        SkeinModule.map (thickenedOrientation Surface.torusOrientation)
          (thickenedOrientation Surface.torusOrientation) R A (gluing a b p q) x := by
  have hc := contMDiff_gluing a b p q
  have hi := injective_gluing hdet
  have hs := preserves_gluing hdet
  induction x using SkeinModule.induction_on with
  | hmk L₁ =>
    induction y using SkeinModule.induction_on with
    | hmk L₂ =>
      rw [SkeinAlgebra.mk_mul_mk, SkeinModule.map_mk hc hi hs, SkeinModule.map_mk hc hi hs,
        SkeinModule.map_mk hc hi hs, SkeinAlgebra.mk_mul_mk, map_gluing_stack hdet]
    | hadd y₁ y₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, add_mul]
    | hsmul r y h => rw [mul_smul_comm, map_smul, h, map_smul, smul_mul_assoc]
  | hadd x₁ x₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, mul_add]
  | hsmul r x h => rw [smul_mul_assoc, map_smul, h, map_smul, mul_smul_comm]

/-- The linear map induced by the gluing map fixes the scalars. -/
theorem map_gluing_algebraMap (hdet : a * q - b * p = -1) (r : R) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation)
        (thickenedOrientation Surface.torusOrientation) R A (gluing a b p q)
      (algebraMap R (SkeinModule (thickenedOrientation Surface.torusOrientation) R A) r) =
      algebraMap R (SkeinModule (thickenedOrientation Surface.torusOrientation) R A) r := by
  rw [SkeinAlgebra.algebraMap_apply, map_smul,
    SkeinModule.map_mk (contMDiff_gluing a b p q) (injective_gluing hdet) (preserves_gluing hdet),
    FramedLink.map_empty]

/-- The linear map induced by the gluing map commutes with powers. -/
theorem map_gluing_pow (hdet : a * q - b * p = -1)
    (x : SkeinModule (thickenedOrientation Surface.torusOrientation) R A) (k : ℕ) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation)
        (thickenedOrientation Surface.torusOrientation) R A (gluing a b p q) (x ^ k) =
      SkeinModule.map (thickenedOrientation Surface.torusOrientation)
        (thickenedOrientation Surface.torusOrientation) R A (gluing a b p q) x ^ k := by
  induction k with
  | zero =>
    have h := map_gluing_algebraMap R A hdet (1 : R)
    rwa [map_one] at h
  | succ k ih => rw [pow_succ, map_gluing_mul R A hdet, ih, pow_succ']

/-- The linear map induced by the gluing map commutes with the evaluation of polynomials at an
element of the skein algebra. -/
theorem map_gluing_aeval (hdet : a * q - b * p = -1)
    (x : SkeinModule (thickenedOrientation Surface.torusOrientation) R A) (P : R[X]) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation)
        (thickenedOrientation Surface.torusOrientation) R A (gluing a b p q) (aeval x P) =
      aeval (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
        (thickenedOrientation Surface.torusOrientation) R A (gluing a b p q) x) P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add]
  | monomial k r =>
    rw [aeval_monomial, aeval_monomial, map_gluing_mul R A hdet, map_gluing_algebraMap R A hdet,
      map_gluing_pow R A hdet, Algebra.commutes]

/-- The linear map induced by the gluing map sends the curve of a coprime slope `(m, n)` to the
curve of slope `(a m + p n, b m + q n)`. -/
theorem map_gluing_curveClass (hdet : a * q - b * p = -1) {m n : ℤ} (h : IsCoprime m n) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation)
        (thickenedOrientation Surface.torusOrientation) R A (gluing a b p q)
        (curveClass Surface.torusOrientation R A (torusCurve m n)) =
      curveClass Surface.torusOrientation R A (torusCurve (a * m + p * n) (b * m + q * n)) := by
  have h' : IsCoprime (a * m + p * n) (b * m + q * n) := by
    obtain ⟨u, v, huv⟩ := h
    exact ⟨-u * q + v * b, u * p - v * a, by linear_combination huv - (u * m + v * n) * hdet⟩
  rw [curveClass_of_boundaryless, curveClass_of_boundaryless]
  refine SkeinModule.map_mk_of_coe_eq (contMDiff_gluing a b p q) (injective_gluing hdet)
    (preserves_gluing hdet) ?_
  rw [coe_ofSet_torusCurve_prod_Icc h' (by norm_num), coe_ofSet_torusCurve_prod_Icc h (by norm_num),
    image_gluing_torusCurve_prod]

/-- **The gluing map on the threaded elements.**  The linear map induced by the gluing map of
the lens space `L(p, q)` sends `(m, n)_T` to `(a m + p n, b m + q n)_T`, for all integers `m`,
`n`. -/
theorem map_gluing_torusThreaded (hdet : a * q - b * p = -1) (m n : ℤ) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation)
        (thickenedOrientation Surface.torusOrientation) R A (gluing a b p q)
        (torusThreaded R A (m, n)) =
      torusThreaded R A (a * m + p * n, b * m + q * n) := by
  obtain ⟨k, u, hu, huv⟩ := TorusProductToSum.exists_eq_smul_primitive (m, n)
  have hu' : IsCoprime (a * u.1 + p * u.2) (b * u.1 + q * u.2) := by
    obtain ⟨s, t, hst⟩ := hu
    exact ⟨-s * q + t * b, s * p - t * a,
      by linear_combination hst - (s * u.1 + t * u.2) * hdet⟩
  have hm : m = k * u.1 := congrArg Prod.fst huv
  have hn : n = k * u.2 := congrArg Prod.snd huv
  have e : ((a * m + p * n, b * m + q * n) : ℤ × ℤ) =
      (k : ℤ) • ((a * u.1 + p * u.2, b * u.1 + q * u.2) : ℤ × ℤ) := by
    rw [hm, hn]
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, smul_eq_mul]
      ring
    · simp only [Prod.smul_snd, smul_eq_mul]
      ring
  rw [huv, e, torusThreaded_zsmul R A hu, torusThreaded_zsmul R A (u := (_, _)) hu',
    map_gluing_aeval R A hdet, map_gluing_curveClass R A hdet hu]

end Algebra

end Skein.Lens
