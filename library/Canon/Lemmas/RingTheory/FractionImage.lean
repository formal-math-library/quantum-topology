import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Abel

/-!
# Images of left fractions under a homomorphism into a domain

Let `T` be a ring with common left multiples, embedded by `ι` in a division ring `D`, and let
`j : T → H` be an injective homomorphism into a ring without zero divisors, which need not be a
division ring. An element `y` of `D` has the *image* `h` when `ι a * y = ι b` and `j a * h = j b`
for some `a ≠ 0` and some `b`. Then the same holds for every such pair `a`, `b`, and the relation
respects sums, products, scalars, and inverses as far as they exist in `H`. In practice `H` is a
completion of a quantum torus and `D` its skew field of fractions.

## Main results

* `FractionImage.IsImage.mul_eq`: every representation `ι a * y = ι b` gives `j a * h = j b`.
* `FractionImage.IsImage.add`, `mul`, `smul`, `inv`: the relation is that of a partial algebra map.
-/

namespace FractionImage

variable {k T D H : Type*} [CommRing k] [Ring T] [DivisionRing D] [Ring H] [Algebra k T]
  [Algebra k D] [Algebra k H]

/-- The element `y` of `D` has the image `h` in `H`: some left fraction representing `y` is sent
to one representing `h`. -/
def IsImage (ι : T →ₐ[k] D) (j : T →ₐ[k] H) (y : D) (h : H) : Prop :=
  ∃ a b, a ≠ 0 ∧ ι a * y = ι b ∧ j a * h = j b

/-- The hypotheses on the two homomorphisms: `T` has common left multiples, `ι` and `j` are
injective and `H` has no zero divisors. -/
structure IsSetting (ι : T →ₐ[k] D) (j : T →ₐ[k] H) : Prop where
  injective_ι : Function.Injective ι
  injective_j : Function.Injective j
  noZeroDivisors : NoZeroDivisors H
  common_multiple : ∀ a b : T, a ≠ 0 → b ≠ 0 → ∃ u v, u ≠ 0 ∧ v ≠ 0 ∧ u * a = v * b

variable {ι : T →ₐ[k] D} {j : T →ₐ[k] H}

/-- An element of `T` has its own image. -/
theorem isImage_apply [Nontrivial T] (t : T) : IsImage ι j (ι t) (j t) :=
  ⟨1, t, one_ne_zero, by simp, by simp⟩

/-- A non-zero element of `T` is non-zero in `D`. -/
theorem IsSetting.ι_ne_zero (S : IsSetting ι j) {a : T} (ha : a ≠ 0) : ι a ≠ 0 :=
  fun h => ha ((map_eq_zero_iff ι S.injective_ι).1 h)

/-- A non-zero element of `T` can be cancelled in `H`. -/
theorem IsSetting.j_cancel (S : IsSetting ι j) {a : T} (ha : a ≠ 0) {x y : H}
    (h : j a * x = j a * y) : x = y := by
  have := S.noZeroDivisors
  have h0 : j a * (x - y) = 0 := by rw [mul_sub, h, sub_self]
  exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left
    fun h1 => ha ((map_eq_zero_iff j S.injective_j).1 h1))

/-- If `y` has the image `h`, every representation `ι a * y = ι b` gives `j a * h = j b`. -/
theorem IsImage.mul_eq (S : IsSetting ι j) {y : D} {h : H} (hy : IsImage ι j y h) {a b : T}
    (hab : ι a * y = ι b) : j a * h = j b := by
  obtain ⟨c, d, hc, hcy, hch⟩ := hy
  by_cases ha : a = 0
  · subst ha
    rw [map_zero, zero_mul] at hab
    rw [(map_eq_zero_iff ι S.injective_ι).1 hab.symm, map_zero, zero_mul]
  obtain ⟨u, v, hu, -, huv⟩ := S.common_multiple a c ha hc
  refine S.j_cancel hu ?_
  have hbd : u * b = v * d := S.injective_ι (by
    rw [map_mul, map_mul, ← hab, ← hcy, ← mul_assoc, ← mul_assoc, ← map_mul, huv, map_mul])
  rw [← mul_assoc, ← map_mul, huv, map_mul, mul_assoc, hch, ← map_mul, ← map_mul, hbd]

/-- An element has at most one image. -/
theorem IsImage.unique (S : IsSetting ι j) {y : D} {h h' : H} (hy : IsImage ι j y h)
    (hy' : IsImage ι j y h') : h = h' := by
  obtain ⟨a, b, ha, hab, hah⟩ := hy
  exact S.j_cancel ha (hah.trans (hy'.mul_eq S hab).symm)

/-- An element with a non-zero image is non-zero. -/
theorem IsImage.ne_zero [Nontrivial T] (S : IsSetting ι j) {y : D} {h : H} (hy : IsImage ι j y h)
    (hh : h ≠ 0) : y ≠ 0 := by
  rintro rfl
  have h0 : IsImage ι j (0 : D) 0 := by simpa using isImage_apply (ι := ι) (j := j) 0
  exact hh (hy.unique S h0)

/-- The image of a product is the product of the images. -/
theorem IsImage.mul [Nontrivial T] (S : IsSetting ι j) {x y : D} {g h : H} (hx : IsImage ι j x g)
    (hy : IsImage ι j y h) : IsImage ι j (x * y) (g * h) := by
  obtain ⟨a, b, ha, hab, hag⟩ := hx
  obtain ⟨c, d, hc, hcd, hch⟩ := hy
  by_cases hb : b = 0
  · refine ⟨a, 0, ha, ?_, ?_⟩
    · rw [← mul_assoc, hab, hb, map_zero, zero_mul]
    · rw [← mul_assoc, hag, hb, map_zero, zero_mul]
  obtain ⟨u, v, hu, -, huv⟩ := S.common_multiple b c hb hc
  have : NoZeroDivisors T := S.injective_ι.noZeroDivisors ι (map_zero _) (map_mul _)
  refine ⟨u * a, v * d, mul_ne_zero hu ha, ?_, ?_⟩
  · rw [map_mul, map_mul, ← mul_assoc, mul_assoc (ι u), hab, ← map_mul, huv, map_mul, mul_assoc,
      hcd]
  · rw [map_mul, map_mul, ← mul_assoc, mul_assoc (j u), hag, ← map_mul, huv, map_mul, mul_assoc,
      hch]

/-- The image of a sum is the sum of the images. -/
theorem IsImage.add (S : IsSetting ι j) {x y : D} {g h : H} (hx : IsImage ι j x g)
    (hy : IsImage ι j y h) : IsImage ι j (x + y) (g + h) := by
  obtain ⟨a, b, ha, hab, hag⟩ := hx
  obtain ⟨c, d, hc, hcd, hch⟩ := hy
  obtain ⟨u, v, hu, -, huv⟩ := S.common_multiple a c ha hc
  have : NoZeroDivisors T := S.injective_ι.noZeroDivisors ι (map_zero _) (map_mul _)
  refine ⟨u * a, u * b + v * d, mul_ne_zero hu ha, ?_, ?_⟩
  · rw [mul_add, map_add]
    congr 1
    · rw [map_mul, map_mul, mul_assoc, hab]
    · rw [huv, map_mul, map_mul, mul_assoc, hcd]
  · rw [mul_add, map_add]
    congr 1
    · rw [map_mul, map_mul, mul_assoc, hag]
    · rw [huv, map_mul, map_mul, mul_assoc, hch]

/-- The image of a scalar multiple is the scalar multiple of the image. -/
theorem IsImage.smul {x : D} {g : H} (hx : IsImage ι j x g) (r : k) :
    IsImage ι j (r • x) (r • g) := by
  obtain ⟨a, b, ha, hab, hag⟩ := hx
  exact ⟨a, r • b, ha, by rw [mul_smul_comm, hab, map_smul], by rw [mul_smul_comm, hag, map_smul]⟩

/-- Two elements with the same image are equal. -/
theorem IsImage.eq_of_eq (S : IsSetting ι j) {x y : D} {h : H} (hx : IsImage ι j x h)
    (hy : IsImage ι j y h) : x = y := by
  obtain ⟨a, b, ha, hab, hah⟩ := hx.add S (hy.smul (-1 : k))
  rw [neg_one_smul, ← sub_eq_add_neg] at hab
  rw [neg_one_smul, add_neg_cancel, mul_zero] at hah
  rw [(map_eq_zero_iff j S.injective_j).1 hah.symm, map_zero] at hab
  exact sub_eq_zero.1 ((mul_eq_zero.1 hab).resolve_left (S.ι_ne_zero ha))

/-- If `x ≠ 0` has an invertible image, the inverse of `x` has the inverse image. -/
theorem IsImage.inv (S : IsSetting ι j) {x : D} {g g' : H} (hx : IsImage ι j x g) (hx0 : x ≠ 0)
    (hg : g * g' = 1) : IsImage ι j x⁻¹ g' := by
  obtain ⟨a, b, ha, hab, hag⟩ := hx
  refine ⟨b, a, ?_, ?_, ?_⟩
  · rintro rfl
    rw [map_zero] at hab
    exact mul_ne_zero (S.ι_ne_zero ha) hx0 hab
  · rw [← hab, mul_assoc, mul_inv_cancel₀ hx0, mul_one]
  · rw [← hag, mul_assoc, hg, mul_one]

/-- If `x` has the image `g` and `g * p = p * g'`, then every representation `ι a * x = ι b`
gives `j a * (p * g') = j b * p`. -/
theorem IsImage.mul_conj_eq (S : IsSetting ι j) {x : D} {g g' p : H} (hx : IsImage ι j x g)
    (hp : g * p = p * g') {a b : T} (hab : ι a * x = ι b) : j a * (p * g') = j b * p := by
  rw [← hp, ← mul_assoc, hx.mul_eq S hab]

end FractionImage
