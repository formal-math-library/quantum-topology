import Canon.Lemmas.Manifold3.ComplexSphere
import Canon.Lemmas.Topology.CompactQuotient

/-!
# Homeomorphisms between cyclic quotients of the unit sphere of `ℂ²`

Let `ζ` be a point of the unit circle with `ζ ^ n = 1`. A quotient map `f` of the unit sphere of
`ℂ²` has *cyclic fibres with exponent `m`* when `f x = f y` exactly for
`y = (ζ ^ k x₀, ζ ^ (m k) x₁)`, `k` an integer; the lens space `L(n, m)` is the target of such a
map. This file compares two such quotients, with exponents `m` and `m'`:

* if `m ≡ m' (mod n)` they are homeomorphic, by the map induced by the identity of the sphere;
* if `m' ≡ -m (mod n)` they are homeomorphic, by the map induced by `(z, w) ↦ (z, conj w)`;
* if `m m' ≡ 1 (mod n)` they are homeomorphic, by the map induced by `(z, w) ↦ (w, z)`.

## Main definitions

* `Manifold3.ComplexSphere.swap`: the homeomorphism `(z, w) ↦ (w, z)` of the sphere.
* `Manifold3.ComplexSphere.conjSnd`: the homeomorphism `(z, w) ↦ (z, conj w)` of the sphere.
-/

open Topology
open scoped ComplexConjugate

namespace Manifold3.ComplexSphere

/-- The exchange `(z, w) ↦ (w, z)` of the two coordinates of `ℂ²`, as a homeomorphism of the unit
sphere. -/
noncomputable def swap :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℂ (Equiv.swap (0 : Fin 2) 1)).toHomeomorph.subtype
    fun x => by simp

/-- The first coordinate of the exchanged point is the second coordinate. -/
@[simp]
theorem swap_zero (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (swap x : EuclideanSpace ℂ (Fin 2)) 0 = (x : EuclideanSpace ℂ (Fin 2)) 1 :=
  rfl

/-- The second coordinate of the exchanged point is the first coordinate. -/
@[simp]
theorem swap_one (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (swap x : EuclideanSpace ℂ (Fin 2)) 1 = (x : EuclideanSpace ℂ (Fin 2)) 0 :=
  rfl

/-- Exchanging the coordinates twice gives the point back. -/
@[simp]
theorem swap_swap (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : swap (swap x) = x := by
  apply ext <;> simp

/-- The map `(z, w) ↦ (z, conj w)` of `ℂ²`, conjugating the second coordinate, as a homeomorphism
of the unit sphere. -/
noncomputable def conjSnd :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  (LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 2 =>
    (![LinearIsometryEquiv.refl ℝ ℂ, Complex.conjLIE] i)).toHomeomorph.subtype fun x => by
      rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, LinearIsometryEquiv.coe_toHomeomorph,
        LinearIsometryEquiv.norm_map]

/-- The map `conjSnd` does not change the first coordinate. -/
@[simp]
theorem conjSnd_zero (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (conjSnd x : EuclideanSpace ℂ (Fin 2)) 0 = (x : EuclideanSpace ℂ (Fin 2)) 0 :=
  rfl

/-- The map `conjSnd` conjugates the second coordinate. -/
@[simp]
theorem conjSnd_one (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (conjSnd x : EuclideanSpace ℂ (Fin 2)) 1 = conj ((x : EuclideanSpace ℂ (Fin 2)) 1) :=
  rfl

/-- Conjugating the second coordinate twice gives the point back. -/
@[simp]
theorem conjSnd_conjSnd (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    conjSnd (conjSnd x) = x := by
  apply ext <;> simp

/-- Powers of an `n`-th root of unity with exponents congruent modulo `n` are equal. -/
theorem zpow_eq_zpow_of_modEq {ζ : Circle} {n : ℕ} (hζ : ζ ^ n = 1) {a b : ℤ}
    (h : a ≡ b [ZMOD n]) : ζ ^ a = ζ ^ b := by
  rw [zpow_eq_zpow_iff_modEq]
  exact h.of_dvd (Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one hζ))

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → X}
  {g : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → Y} {ζ : Circle} {n : ℕ} {m m' : ℤ}

/-- Two quotients of the unit sphere of `ℂ²` whose fibres are the orbits of
`(z, w) ↦ (ζ z, ζ ^ m w)` and of `(z, w) ↦ (ζ z, ζ ^ m' w)`, where `ζ ^ n = 1` and
`m ≡ m' (mod n)`, are homeomorphic, compatibly with the two projections. -/
theorem exists_homeomorph_of_modEq (hf : IsQuotientMap f) (hg : IsQuotientMap g)
    (hζ : ζ ^ n = 1)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1)
    (gfib : ∀ x y, g x = g y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m' * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1)
    (h : m ≡ m' [ZMOD n]) : ∃ e : X ≃ₜ Y, ∀ x, e (f x) = g x := by
  have key : ∀ x y, f x = f y ↔ g x = g y := by
    intro x y
    rw [hfib, gfib]
    refine exists_congr fun k => ?_
    rw [zpow_eq_zpow_of_modEq hζ (h.mul_right k)]
  exact ⟨hf.homeomorphOfKerEq hg key, hf.homeomorphOfKerEq_apply hg key⟩

/-- Two quotients of the unit sphere of `ℂ²` whose fibres are the orbits of
`(z, w) ↦ (ζ z, ζ ^ m w)` and of `(z, w) ↦ (ζ z, ζ ^ m' w)`, where `ζ ^ n = 1` and
`m' ≡ -m (mod n)`, are homeomorphic: the map `(z, w) ↦ (z, conj w)` of the sphere passes to the
quotients. -/
theorem exists_homeomorph_of_modEq_neg (hf : IsQuotientMap f) (hg : IsQuotientMap g)
    (hζ : ζ ^ n = 1)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1)
    (gfib : ∀ x y, g x = g y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m' * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1)
    (h : m' ≡ -m [ZMOD n]) : ∃ e : X ≃ₜ Y, ∀ x, e (f x) = g (conjSnd x) := by
  have hpow : ∀ k : ℤ, conj ((ζ ^ (m * k) : Circle) : ℂ) = ((ζ ^ (m' * k) : Circle) : ℂ) := by
    intro k
    rw [← Circle.coe_inv_eq_conj, ← zpow_neg, zpow_eq_zpow_of_modEq hζ (a := -(m * k))
      (b := m' * k) (by simpa using (h.mul_right k).symm)]
  have key : ∀ x y, f x = f y ↔ (g ∘ conjSnd) x = (g ∘ conjSnd) y := by
    intro x y
    rw [hfib, Function.comp_apply, Function.comp_apply, gfib]
    refine exists_congr fun k => and_congr Iff.rfl ?_
    rw [conjSnd_one, conjSnd_one, ← hpow, ← map_mul]
    exact (starRingEnd ℂ).injective.eq_iff.symm
  have hq : IsQuotientMap (g ∘ conjSnd) := hg.comp conjSnd.isQuotientMap
  exact ⟨hf.homeomorphOfKerEq hq key, hf.homeomorphOfKerEq_apply hq key⟩

/-- Two quotients of the unit sphere of `ℂ²` whose fibres are the orbits of
`(z, w) ↦ (ζ z, ζ ^ m w)` and of `(z, w) ↦ (ζ z, ζ ^ m' w)`, where `ζ ^ n = 1` and
`m m' ≡ 1 (mod n)`, are homeomorphic: the exchange `(z, w) ↦ (w, z)` of the sphere passes to the
quotients. -/
theorem exists_homeomorph_of_mul_modEq_one (hf : IsQuotientMap f) (hg : IsQuotientMap g)
    (hζ : ζ ^ n = 1)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1)
    (gfib : ∀ x y, g x = g y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m' * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1)
    (h : m * m' ≡ 1 [ZMOD n]) : ∃ e : X ≃ₜ Y, ∀ x, e (f x) = g (swap x) := by
  have key : ∀ x y, f x = f y ↔ (g ∘ swap) x = (g ∘ swap) y := by
    intro x y
    rw [hfib, Function.comp_apply, Function.comp_apply, gfib]
    simp only [swap_zero, swap_one]
    constructor
    · rintro ⟨k, h₀, h₁⟩
      refine ⟨m * k, h₁, ?_⟩
      rw [h₀, zpow_eq_zpow_of_modEq hζ (a := m' * (m * k)) (b := k)
        (by simpa [mul_comm, mul_assoc, mul_left_comm] using h.mul_right k)]
    · rintro ⟨j, h₁, h₀⟩
      refine ⟨m' * j, h₀, ?_⟩
      rw [h₁, zpow_eq_zpow_of_modEq hζ (a := m * (m' * j)) (b := j)
        (by simpa [mul_assoc] using h.mul_right j)]
  have hq : IsQuotientMap (g ∘ swap) := hg.comp swap.isQuotientMap
  exact ⟨hf.homeomorphOfKerEq hq key, hf.homeomorphOfKerEq_apply hq key⟩

end Manifold3.ComplexSphere
