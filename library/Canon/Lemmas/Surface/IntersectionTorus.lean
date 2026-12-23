/-
Geometric intersection numbers of curves on the torus.
-/
import Canon.Lemmas.Surface.Intersection
import Canon.Lemmas.Torus.Crossing

/-!
# Intersection numbers on the torus

On the torus `Circle × Circle` the closed curve of slope `(p, q)` is the image of
`z ↦ (z ^ p, z ^ q)`; the meridian `{w = 1}` has slope `(1, 0)` and the longitude `{z = 1}` has
slope `(0, 1)`.  Two such curves of coprime slopes `(p, q)` and `(r, s)` meet in
`|p * s - q * r|` points, and no isotopies lower this number, so it is their geometric
intersection number.

The lower bound refines the argument of `Canon.Lemmas.Torus.Crossing`: the lift of
`(z, w) ↦ α z * (β w)⁻¹` to the universal covers is onto the plane, so it takes every value in
the lattice that covers the neutral element of the torus, and two of these values give the same
common point of the curves only if they differ by the lattice of periods, which has index
`|p * s - q * r|`.

## Main results

* `Torus.natAbs_le_encard_of_homotopy`, `Torus.natAbs_le_encard_isotopy_image_inter`: injective
  loops homotopic to the curves of slopes `(p, q)` and `(r, s)`, in particular the images of
  these curves under isotopies of the torus, have at least `|p * s - q * r|` common points.
* `Surface.geometricIntersection_torus_slope`: the geometric intersection number of the curves
  of coprime slopes `(p, q)` and `(r, s)` is `|p * s - q * r|`.
* `Surface.one_le_geometricIntersection_torus_slope`: curves of slopes `(p, q)` and `(r, s)` with
  `p * s - q * r ≠ 0` have geometric intersection number at least one.
* `Surface.geometricIntersection_torus_meridian_longitude`: the value `1`.
* `Surface.geometricIntersection_torus_two_meridians_slope`: two parallel meridians against the
  curve of coprime slope `(r, s)`, the value `2 * |s|`.
-/

open Set

namespace Torus

/-- A real function that is translated by `a` when its argument grows by one is translated by
`n * a` when its argument grows by an integer `n`. -/
theorem apply_add_intCast_of_apply_add_one {f : ℝ → ℝ} {a : ℝ} (h : ∀ x, f (x + 1) = f x + a)
    (n : ℤ) (x : ℝ) : f (x + n) = f x + n * a := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 := h (x + (n : ℝ))
    have e1 : x + ((n + 1 : ℤ) : ℝ) = x + (n : ℝ) + 1 := by push_cast; ring
    have ih' : f (x + (n : ℝ)) = f x + (n : ℝ) * a := by exact_mod_cast ih
    rw [e1, h1, ih']
    push_cast
    ring
  | pred n ih =>
    have h1 := h (x + ((-(n : ℤ) - 1 : ℤ) : ℝ))
    have e1 : x + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = x + ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [e1, ih] at h1
    have : f (x + ((-(n : ℤ) - 1 : ℤ) : ℝ)) = f x + ((-(n : ℤ) : ℤ) : ℝ) * a - a := by linarith
    rw [this]
    push_cast
    ring

/-- Two loops on the torus that are homotopic to the loops `z ↦ (z ^ p, z ^ q)` and
`z ↦ (z ^ r, z ^ s)`, with `p` and `q` coprime, and that are injective, have at least
`|p * s - q * r|` common points. -/
theorem natAbs_le_encard_of_homotopy {A B : unitInterval × Circle → Circle × Circle}
    (hA : Continuous A) (hB : Continuous B) {p q r s : ℤ}
    (hA0 : ∀ z, A (0, z) = (z ^ p, z ^ q)) (hB0 : ∀ z, B (0, z) = (z ^ r, z ^ s))
    (hpq : IsCoprime p q) (hA1 : Function.Injective fun z => A (1, z))
    (hB1 : Function.Injective fun w => B (1, w)) :
    ((p * s - q * r).natAbs : ℕ∞) ≤
      (range (fun z => A (1, z)) ∩ range fun w => B (1, w)).encard := by
  rcases eq_or_ne (p * s - q * r) 0 with hd | hd
  · simp [hd]
  let e : ℝ → Circle := fun x => Circle.exp (2 * Real.pi * x)
  have he : Continuous e := by fun_prop
  have he1 : ∀ x, e (x + 1) = e x := by
    intro x
    simp only [e, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have he_eq : ∀ x x' : ℝ, e x = e x' → ∃ n : ℤ, x = x' + n := by
    intro x x' hxx'
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hxx'
    refine ⟨n, ?_⟩
    have : 2 * Real.pi * x = 2 * Real.pi * (x' + n) := by rw [hn]; ring
    exact mul_left_cancel₀ hpi this
  let M : ℝ × ℝ × ℝ → Circle × Circle := fun u =>
    A (Set.projIcc 0 1 zero_le_one u.1, e u.2.1) * (B (Set.projIcc 0 1 zero_le_one u.1, e u.2.2))⁻¹
  have hM : Continuous M := by
    have hc := continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)
    have c1 : Continuous fun u : ℝ × ℝ × ℝ => A (Set.projIcc 0 1 zero_le_one u.1, e u.2.1) :=
      hA.comp ((hc.comp continuous_fst).prodMk (he.comp (continuous_fst.comp continuous_snd)))
    have c2 : Continuous fun u : ℝ × ℝ × ℝ => B (Set.projIcc 0 1 zero_le_one u.1, e u.2.2) :=
      hB.comp ((hc.comp continuous_fst).prodMk (he.comp (continuous_snd.comp continuous_snd)))
    exact c1.mul c2.inv
  have hzero : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := Set.projIcc_left _
  have hone : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := Set.projIcc_right _
  have hM0 : ∀ x y, M (0, x, y) =
      (Circle.exp (2 * Real.pi * p * x + -(2 * Real.pi * r) * y),
        Circle.exp (2 * Real.pi * q * x + -(2 * Real.pi * s) * y)) := by
    intro x y
    simp only [M, hzero, hA0, hB0, e]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_mul, Prod.fst_inv]
      rw [← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, ← Circle.exp_neg,
        ← Circle.exp_add]
      congr 1
      ring
    · simp only [Prod.snd_mul, Prod.snd_inv]
      rw [← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, ← Circle.exp_neg,
        ← Circle.exp_add]
      congr 1
      ring
  obtain ⟨φ₁, hφ₁, hl₁, hx₁, hy₁⟩ := exists_lift_slice_of_periodic (K := fun u => (M u).1)
    (by fun_prop) (fun u x y => by simp only [M, he1]) (fun u x y => by simp only [M, he1])
    (a := 2 * Real.pi * p) (b := -(2 * Real.pi * r)) (fun x y => by rw [hM0])
  obtain ⟨φ₂, hφ₂, hl₂, hx₂, hy₂⟩ := exists_lift_slice_of_periodic (K := fun u => (M u).2)
    (by fun_prop) (fun u x y => by simp only [M, he1]) (fun u x y => by simp only [M, he1])
    (a := 2 * Real.pi * q) (b := -(2 * Real.pi * s)) (fun x y => by rw [hM0])
  have hsurj := surjective_of_translation_equivariant
    (F := fun x : ℝ × ℝ => (φ₁ x : ℂ) + (φ₂ x : ℂ) * Complex.I)
    (v := ((2 * Real.pi * p : ℝ) : ℂ) + ((2 * Real.pi * q : ℝ) : ℂ) * Complex.I)
    (w := ((-(2 * Real.pi * r) : ℝ) : ℂ) + ((-(2 * Real.pi * s) : ℝ) : ℂ) * Complex.I)
    (by fun_prop)
    (fun s t => by simp only [hx₁, hx₂]; push_cast; ring)
    (fun s t => by simp only [hy₁, hy₂]; push_cast; ring)
    (by
      have h' : ((p : ℝ) * s - q * r) ≠ 0 := by exact_mod_cast hd
      have : 2 * Real.pi * p * -(2 * Real.pi * s) - 2 * Real.pi * q * -(2 * Real.pi * r)
          = -((2 * Real.pi) * (2 * Real.pi) * ((p : ℝ) * s - q * r)) := by ring
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, zero_add, add_zero]
      rw [this]
      exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hpi hpi) h'))
  -- the lifts under integer translations
  have hφ₁' : ∀ (n m : ℤ) (x y : ℝ), φ₁ (x + n, y + m) =
      φ₁ (x, y) + n * (2 * Real.pi * p) + m * (-(2 * Real.pi * r)) := by
    intro n m x y
    rw [apply_add_intCast_of_apply_add_one (f := fun x => φ₁ (x, y + m)) (fun x => hx₁ x _) n x,
      apply_add_intCast_of_apply_add_one (f := fun y => φ₁ (x, y)) (fun y => hy₁ x y) m y]
    ring
  have hφ₂' : ∀ (n m : ℤ) (x y : ℝ), φ₂ (x + n, y + m) =
      φ₂ (x, y) + n * (2 * Real.pi * q) + m * (-(2 * Real.pi * s)) := by
    intro n m x y
    rw [apply_add_intCast_of_apply_add_one (f := fun x => φ₂ (x, y + m)) (fun x => hx₂ x _) n x,
      apply_add_intCast_of_apply_add_one (f := fun y => φ₂ (x, y)) (fun y => hy₂ x y) m y]
    ring
  -- one common point for every integer `j`
  obtain ⟨u, v, huv⟩ := hpq
  have key : ∀ j : ℤ, ∃ x y : ℝ, φ₁ (x, y) = 2 * Real.pi * (-(v * j) : ℤ) ∧
      φ₂ (x, y) = 2 * Real.pi * (u * j : ℤ) := by
    intro j
    obtain ⟨⟨x, y⟩, hxy⟩ := hsurj (((2 * Real.pi * (-(v * j) : ℤ) : ℝ) : ℂ) +
      ((2 * Real.pi * (u * j : ℤ) : ℝ) : ℂ) * Complex.I)
    refine ⟨x, y, ?_, ?_⟩
    · have := congrArg Complex.re hxy
      simpa using this
    · have := congrArg Complex.im hxy
      simpa using this
  choose X Y hX hY using key
  have hmeet : ∀ j, A (1, e (X j)) = B (1, e (Y j)) := by
    intro j
    have h1 : M (1, X j, Y j) = 1 := by
      refine Prod.ext ?_ ?_
      · rw [← hl₁, hX, mul_comm, Circle.exp_int_mul_two_pi]
        rfl
      · rw [← hl₂, hY, mul_comm, Circle.exp_int_mul_two_pi]
        rfl
    simp only [M, hone] at h1
    exact mul_inv_eq_one.1 h1
  have hdvd : ∀ j k : ℤ, A (1, e (X j)) = A (1, e (X k)) → (p * s - q * r) ∣ (k - j) := by
    intro j k hjk
    obtain ⟨n, hn⟩ := he_eq _ _ (hA1 hjk)
    have hjk' : B (1, e (Y j)) = B (1, e (Y k)) := by rw [← hmeet, ← hmeet, hjk]
    obtain ⟨m, hm⟩ := he_eq _ _ (hB1 hjk')
    have e1 := hφ₁' n m (X k) (Y k)
    have e2 := hφ₂' n m (X k) (Y k)
    rw [← hn, ← hm, hX, hX] at e1
    rw [← hn, ← hm, hY, hY] at e2
    have e1' : ((-(v * j) : ℤ) : ℝ) = ((-(v * k) + n * p - m * r : ℤ) : ℝ) := by
      apply mul_left_cancel₀ hpi
      push_cast
      push_cast at e1
      linarith
    have e2' : ((u * j : ℤ) : ℝ) = ((u * k + n * q - m * s : ℤ) : ℝ) := by
      apply mul_left_cancel₀ hpi
      push_cast
      push_cast at e2
      linarith
    have e1'' : -(v * j) = -(v * k) + n * p - m * r := by exact_mod_cast e1'
    have e2'' : u * j = u * k + n * q - m * s := by exact_mod_cast e2'
    refine ⟨m, ?_⟩
    have hj : j = (u * p + v * q) * j := by rw [huv, one_mul]
    have hk : k = (u * p + v * q) * k := by rw [huv, one_mul]
    linear_combination hk - hj - p * e2'' + q * e1''
  -- the points with `0 ≤ j < |p * s - q * r|` are distinct
  let P : Fin (p * s - q * r).natAbs → Circle × Circle := fun i => A (1, e (X (i : ℤ)))
  have hP : Function.Injective P := by
    intro i i' hii'
    have h1 := hdvd i i' hii'
    have h2 : ((i' : ℤ) - (i : ℤ)) = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h1
      have := i.2
      have := i'.2
      omega
    exact Fin.ext (by omega)
  calc ((p * s - q * r).natAbs : ℕ∞) = (range P).encard := by
        rw [← image_univ, hP.encard_image, encard_univ, ENat.card_eq_coe_fintype_card,
          Fintype.card_fin]
    _ ≤ _ := encard_le_encard (by
        rintro _ ⟨i, rfl⟩
        exact ⟨⟨_, rfl⟩, ⟨e (Y i), (hmeet i).symm⟩⟩)

/-- Curves on the torus cannot be pulled apart below their crossing number: if `h` and `k` are
continuous families of self-homeomorphisms of the torus that start at the identity, then the
image under `h 1` of the curve of slope `(p, q)` and the image under `k 1` of the curve of
slope `(r, s)`, both slopes being coprime pairs, have at least `|p * s - q * r|` common
points. -/
theorem natAbs_le_encard_isotopy_image_inter
    {h k : unitInterval → (Circle × Circle) ≃ₜ (Circle × Circle)}
    (hh : Continuous fun x : unitInterval × (Circle × Circle) => h x.1 x.2)
    (hk : Continuous fun x : unitInterval × (Circle × Circle) => k x.1 x.2)
    (hh0 : h 0 = Homeomorph.refl _) (hk0 : k 0 = Homeomorph.refl _) {p q r s : ℤ}
    (hpq : IsCoprime p q) (hrs : IsCoprime r s) :
    ((p * s - q * r).natAbs : ℕ∞) ≤
      (h 1 '' range (fun z : Circle => (z ^ p, z ^ q)) ∩
        k 1 '' range (fun z : Circle => (z ^ r, z ^ s))).encard := by
  have key := natAbs_le_encard_of_homotopy (p := p) (q := q) (r := r) (s := s)
    (A := fun x : unitInterval × Circle => h x.1 (x.2 ^ p, x.2 ^ q))
    (B := fun x : unitInterval × Circle => k x.1 (x.2 ^ r, x.2 ^ s))
    (hh.comp (continuous_fst.prodMk (by fun_prop)))
    (hk.comp (continuous_fst.prodMk (by fun_prop)))
    (fun z => by simp [hh0]) (fun z => by simp [hk0]) hpq
    ((h 1).injective.comp (slopeMap_injective hpq))
    ((k 1).injective.comp (slopeMap_injective hrs))
  rw [← range_comp, ← range_comp]
  exact key

end Torus

namespace Surface

open Knot

/-- Curves of independent slopes on the torus have geometric intersection number at least
one: no isotopies pull them apart. -/
theorem one_le_geometricIntersection_torus_slope {p q r s : ℤ} (hdet : p * s - q * r ≠ 0) :
    1 ≤ geometricIntersection (range fun z : Circle => (z ^ p, z ^ q))
      (range fun z : Circle => (z ^ r, z ^ s)) :=
  le_geometricIntersection_of_ambientIsotopic fun _ _ hα hβ =>
    one_le_encard_iff_nonempty.2 (Torus.inter_nonempty_of_isotopic_slope hα hβ hdet)

/-- On the torus `Circle × Circle` the meridian `{w = 1}` and the longitude `{z = 1}` have
geometric intersection number `1`: they meet in the single point `(1, 1)`, and any two
isotopic copies of them still meet. -/
theorem geometricIntersection_torus_meridian_longitude :
    geometricIntersection {p : Circle × Circle | p.2 = 1} {p : Circle × Circle | p.1 = 1} = 1 := by
  apply le_antisymm
  · refine (geometricIntersection_le_encard_inter_self _ _).trans ?_
    have h : {p : Circle × Circle | p.2 = 1} ∩ {p : Circle × Circle | p.1 = 1} = {(1, 1)} := by
      ext p
      constructor
      · rintro ⟨h2, h1⟩
        exact Prod.ext h1 h2
      · rintro rfl
        exact ⟨rfl, rfl⟩
    rw [h, encard_singleton]
  · rw [← Torus.range_slopeMap_one_zero, ← Torus.range_slopeMap_zero_one]
    exact one_le_geometricIntersection_torus_slope (by norm_num)

/-- The longitude and the meridian of the torus have geometric intersection number `1`. -/
theorem geometricIntersection_torus_longitude_meridian :
    geometricIntersection {p : Circle × Circle | p.1 = 1} {p : Circle × Circle | p.2 = 1} = 1 := by
  rw [geometricIntersection_comm]
  exact geometricIntersection_torus_meridian_longitude

/-- A subset of the torus is ambient isotopic to each of its translates. -/
theorem ambientIsotopic_torus_translate (K : Set (Circle × Circle)) (θ₁ θ₂ : ℝ) :
    AmbientIsotopic K
      ((fun x : Circle × Circle => (x.1 * Circle.exp θ₁, x.2 * Circle.exp θ₂)) '' K) := by
  refine ⟨fun t => Homeomorph.mulRight
    (Circle.exp ((t : ℝ) * θ₁), Circle.exp ((t : ℝ) * θ₂)), ?_, ?_, ?_⟩
  · have : Continuous fun x : unitInterval × (Circle × Circle) =>
        x.2 * (Circle.exp ((x.1 : ℝ) * θ₁), Circle.exp ((x.1 : ℝ) * θ₂)) := by fun_prop
    exact this
  · ext x <;> simp
  · congr 1
    ext x <;> simp

/-- The geometric intersection number of the curves of coprime slopes `(p, q)` and `(r, s)` on
the torus is at least `|p * s - q * r|`. -/
theorem natAbs_le_geometricIntersection_torus_slope {p q r s : ℤ} (hpq : IsCoprime p q)
    (hrs : IsCoprime r s) :
    ((p * s - q * r).natAbs : ℕ∞) ≤
      geometricIntersection (range fun z : Circle => (z ^ p, z ^ q))
        (range fun z : Circle => (z ^ r, z ^ s)) :=
  le_geometricIntersection_of_ambientIsotopic fun _ _ hα hβ => by
    obtain ⟨h, hh, hh0, rfl⟩ := hα
    obtain ⟨k, hk, hk0, rfl⟩ := hβ
    exact Torus.natAbs_le_encard_isotopy_image_inter hh hk hh0 hk0 hpq hrs

/-- Curves of slopes `(p, q)` and `(r, s)` on the torus with `p * s - q * r = 0`, the second
slope being a coprime pair, have geometric intersection number zero: a translation moves the
first off the second. -/
theorem geometricIntersection_torus_slope_eq_zero {p q r s : ℤ} (hrs : IsCoprime r s)
    (hd : p * s - q * r = 0) :
    geometricIntersection (range fun z : Circle => (z ^ p, z ^ q))
      (range fun z : Circle => (z ^ r, z ^ s)) = 0 := by
  -- a translation vector `c` off the curve of slope `(r, s)`
  have hc : ∃ θ₁ θ₂ : ℝ, Circle.exp θ₁ ^ (-s) * Circle.exp θ₂ ^ r ≠ 1 := by
    have hneg : Circle.exp Real.pi ≠ 1 := by
      intro h
      have h1 : ((Circle.exp Real.pi : Circle) : ℂ) = 1 := by rw [h]; rfl
      rw [Circle.coe_exp, Complex.exp_pi_mul_I] at h1
      norm_num at h1
    rcases eq_or_ne r 0 with hr | hr
    · have hs : s ≠ 0 := by
        rintro rfl
        obtain ⟨a, b, hab⟩ := hrs
        simp [hr] at hab
      refine ⟨-(Real.pi / s), 0, ?_⟩
      rw [Circle.exp_zero, one_zpow, mul_one, ← Circle.exp_intCast_mul]
      have : ((-s : ℤ) : ℝ) * -(Real.pi / s) = Real.pi := by
        have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
        push_cast
        field_simp
      rwa [this]
    · refine ⟨0, Real.pi / r, ?_⟩
      rw [Circle.exp_zero, one_zpow, one_mul, ← Circle.exp_intCast_mul]
      have : (r : ℝ) * (Real.pi / r) = Real.pi := by
        have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr
        field_simp
      rwa [this]
  obtain ⟨θ₁, θ₂, hθ⟩ := hc
  refine geometricIntersection_eq_zero_of_disjoint
    (IsotopicWithCompactSupport.of_ambientIsotopic (ambientIsotopic_torus_translate _ θ₁ θ₂)) ?_
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩ hmem
  rw [Torus.range_slopeMap_eq_kernel hrs] at hmem
  apply hθ
  have h1 : (z ^ p * Circle.exp θ₁) ^ (-s) * (z ^ q * Circle.exp θ₂) ^ r = 1 := hmem
  have h2 : (z ^ p) ^ (-s) * (z ^ q) ^ r = 1 := by
    rw [← zpow_mul, ← zpow_mul, ← zpow_add]
    have : p * -s + q * r = 0 := by linarith
    rw [this, zpow_zero]
  rw [mul_zpow, mul_zpow] at h1
  calc Circle.exp θ₁ ^ (-s) * Circle.exp θ₂ ^ r
      = ((z ^ p) ^ (-s) * (z ^ q) ^ r) * (Circle.exp θ₁ ^ (-s) * Circle.exp θ₂ ^ r) := by
        rw [h2, one_mul]
    _ = (z ^ p) ^ (-s) * Circle.exp θ₁ ^ (-s) * ((z ^ q) ^ r * Circle.exp θ₂ ^ r) := by
        rw [mul_mul_mul_comm]
    _ = 1 := h1

/-- **Intersection numbers on the torus.**  The geometric intersection number of the curves of
coprime slopes `(p, q)` and `(r, s)` on the torus is `|p * s - q * r|`. -/
theorem geometricIntersection_torus_slope {p q r s : ℤ} (hpq : IsCoprime p q)
    (hrs : IsCoprime r s) :
    geometricIntersection (range fun z : Circle => (z ^ p, z ^ q))
      (range fun z : Circle => (z ^ r, z ^ s)) = (p * s - q * r).natAbs := by
  rcases eq_or_ne (p * s - q * r) 0 with hd | hd
  · rw [geometricIntersection_torus_slope_eq_zero hrs hd, hd]
    rfl
  apply le_antisymm
  · refine (geometricIntersection_le_encard_inter_self _ _).trans ?_
    have hn := Torus.ncard_range_slopeMap_inter hpq hrs hd
    have hfin : (range (fun z : Circle => (z ^ p, z ^ q)) ∩
        range (fun z : Circle => (z ^ r, z ^ s))).Finite :=
      Set.finite_of_ncard_ne_zero (by rw [hn]; exact Int.natAbs_ne_zero.2 hd)
    rw [← hfin.cast_ncard_eq, hn]
  · exact natAbs_le_geometricIntersection_torus_slope hpq hrs

/-- Two parallel meridians `{w = 1}` and `{w = -1}` of the torus have geometric intersection
number `2 * |s|` with the curve of coprime slope `(r, s)`: each meridian meets it in `|s|`
points, and no isotopies lower these numbers. -/
theorem geometricIntersection_torus_two_meridians_slope {r s : ℤ} (hrs : IsCoprime r s) :
    geometricIntersection ({p : Circle × Circle | p.2 = 1} ∪ {p : Circle × Circle | p.2 = -1})
      (range fun z : Circle => (z ^ r, z ^ s)) = ((2 * s.natAbs : ℕ) : ℕ∞) := by
  have hm₁ : {p : Circle × Circle | p.2 = 1} = range fun z : Circle => (z ^ (1 : ℤ), z ^ (0 : ℤ)) :=
    Torus.range_slopeMap_one_zero.symm
  have circle_exp_pi : Circle.exp Real.pi = -1 := by
    apply Circle.ext
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]
    simp
  have hdisj : Disjoint {p : Circle × Circle | p.2 = 1} {p : Circle × Circle | p.2 = -1} := by
    rw [Set.disjoint_left]
    intro p h1 h2
    rw [mem_ofPred_eq] at h1 h2
    rw [h1] at h2
    have h3 := congrArg (fun z : Circle => (z : ℂ)) h2
    norm_num at h3
  have hcast : ((2 * s.natAbs : ℕ) : ℕ∞) = (s.natAbs : ℕ∞) + (s.natAbs : ℕ∞) := by
    push_cast
    ring
  have hdet : ((1 : ℤ) * s - 0 * r).natAbs = s.natAbs := by simp
  apply le_antisymm
  · rcases eq_or_ne s 0 with hs | hs
    · -- the curve is the first meridian: translate it to `{w = i}`
      subst hs
      simp only [Int.natAbs_zero, mul_zero, Nat.cast_zero, nonpos_iff_eq_zero]
      rw [geometricIntersection_comm]
      refine geometricIntersection_eq_zero_of_disjoint
        (IsotopicWithCompactSupport.of_ambientIsotopic
          (ambientIsotopic_torus_translate _ 0 (Real.pi / 2))) ?_
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩ hmem
      have hi : ((Circle.exp (Real.pi / 2) : Circle) : ℂ) = Complex.I := by
        rw [Circle.coe_exp]
        have : ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) / 2 * Complex.I := by push_cast; ring
        rw [this, Complex.exp_pi_div_two_mul_I]
      rcases hmem with hmem | hmem
      · have h1 : z ^ (0 : ℤ) * Circle.exp (Real.pi / 2) = 1 := hmem
        rw [zpow_zero, one_mul] at h1
        have h2 := congrArg (fun z : Circle => (z : ℂ)) h1
        simp only [hi, Circle.coe_one] at h2
        have h3 := congrArg Complex.re h2
        norm_num at h3
      · have h1 : z ^ (0 : ℤ) * Circle.exp (Real.pi / 2) = -1 := hmem
        rw [zpow_zero, one_mul] at h1
        have h2 := congrArg (fun z : Circle => (z : ℂ)) h1
        simp only [hi, Circle.coe_neg, Circle.coe_one] at h2
        have h3 := congrArg Complex.im h2
        norm_num at h3
    · refine (geometricIntersection_le_encard_inter_self _ _).trans ?_
      rw [union_inter_distrib_right,
        encard_union_eq (hdisj.mono inter_subset_left inter_subset_left), hcast]
      have hs' : (1 : ℤ) * s - 0 * r ≠ 0 := by simpa using hs
      have c1 : ({p : Circle × Circle | p.2 = 1} ∩
          range fun z : Circle => (z ^ r, z ^ s)).encard = s.natAbs := by
        have hn := Torus.ncard_range_slopeMap_inter (p := 1) (q := 0) isCoprime_one_left hrs hs'
        rw [← hm₁, hdet] at hn
        have hfin : ({p : Circle × Circle | p.2 = 1} ∩
            range fun z : Circle => (z ^ r, z ^ s)).Finite :=
          Set.finite_of_ncard_ne_zero (by rw [hn]; exact Int.natAbs_ne_zero.2 hs)
        rw [← hfin.cast_ncard_eq, hn]
      -- a point of the curve on the second meridian
      set z₀ : Circle := Circle.exp (Real.pi / s) with hz₀
      have hz₀s : z₀ ^ s = -1 := by
        rw [hz₀, ← Circle.exp_intCast_mul]
        have : (s : ℝ) * (Real.pi / s) = Real.pi := by
          have hs'' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
          field_simp
        rw [this, circle_exp_pi]
      have c2 : {p : Circle × Circle | p.2 = -1} ∩ (range fun z : Circle => (z ^ r, z ^ s)) =
          (fun x : Circle × Circle => x * (z₀ ^ r, z₀ ^ s)) ''
            ({p : Circle × Circle | p.2 = 1} ∩ range fun z : Circle => (z ^ r, z ^ s)) := by
        ext x
        constructor
        · rintro ⟨hx, z, rfl⟩
          refine ⟨((z * z₀⁻¹) ^ r, (z * z₀⁻¹) ^ s), ⟨?_, z * z₀⁻¹, rfl⟩, ?_⟩
          · have h1 : z ^ s = -1 := hx
            show (z * z₀⁻¹) ^ s = 1
            rw [mul_zpow, inv_zpow, h1, hz₀s]
            simp
          · refine Prod.ext ?_ ?_
            · show (z * z₀⁻¹) ^ r * z₀ ^ r = z ^ r
              rw [← mul_zpow, inv_mul_cancel_right]
            · show (z * z₀⁻¹) ^ s * z₀ ^ s = z ^ s
              rw [← mul_zpow, inv_mul_cancel_right]
        · rintro ⟨_, ⟨hy, z, rfl⟩, rfl⟩
          have h1 : z ^ s = 1 := hy
          refine ⟨?_, z * z₀, ?_⟩
          · show z ^ s * z₀ ^ s = -1
            rw [h1, hz₀s, one_mul]
          · refine Prod.ext ?_ ?_
            · show (z * z₀) ^ r = z ^ r * z₀ ^ r
              rw [mul_zpow]
            · show (z * z₀) ^ s = z ^ s * z₀ ^ s
              rw [mul_zpow]
      rw [c2, (mul_left_injective _).encard_image, c1]
  · refine le_geometricIntersection_of_ambientIsotopic fun α' β' hα hβ => ?_
    obtain ⟨h, hh, hh0, rfl⟩ := hα
    obtain ⟨k, hk, hk0, rfl⟩ := hβ
    have hd' : Disjoint (h 1 '' {p : Circle × Circle | p.2 = 1} ∩
          k 1 '' range fun z : Circle => (z ^ r, z ^ s))
        (h 1 '' {p : Circle × Circle | p.2 = -1} ∩
          k 1 '' range fun z : Circle => (z ^ r, z ^ s)) :=
      ((Set.disjoint_image_iff (h 1).injective).2 hdisj).mono inter_subset_left inter_subset_left
    rw [image_union, union_inter_distrib_right, encard_union_eq hd', hcast]
    refine add_le_add ?_ ?_
    · have key := Torus.natAbs_le_encard_isotopy_image_inter hh hk hh0 hk0 (p := 1) (q := 0)
        isCoprime_one_left hrs
      rwa [hdet, ← hm₁] at key
    · -- the second meridian is the first one moved by a rotation, which is an isotopy
      let h' : unitInterval → (Circle × Circle) ≃ₜ (Circle × Circle) := fun t =>
        (Homeomorph.mulRight ((1 : Circle), Circle.exp ((t : ℝ) * Real.pi))).trans (h t)
      have hh' : Continuous fun x : unitInterval × (Circle × Circle) => h' x.1 x.2 := by
        have hc : Continuous fun x : unitInterval × (Circle × Circle) =>
            (x.1, x.2 * ((1 : Circle), Circle.exp ((x.1 : ℝ) * Real.pi))) := by fun_prop
        exact hh.comp hc
      have hh'0 : h' 0 = Homeomorph.refl _ := by
        ext x <;> simp [h', hh0]
      have key := Torus.natAbs_le_encard_isotopy_image_inter hh' hk hh'0 hk0 (p := 1) (q := 0)
        isCoprime_one_left hrs
      rw [hdet, ← hm₁] at key
      have him : h' 1 '' {p : Circle × Circle | p.2 = 1} =
          h 1 '' {p : Circle × Circle | p.2 = -1} := by
        ext x
        constructor
        · rintro ⟨p, hp, rfl⟩
          refine ⟨p * ((1 : Circle), Circle.exp Real.pi), ?_, by simp [h']⟩
          have hp1 : p.2 = 1 := hp
          show p.2 * Circle.exp Real.pi = -1
          rw [hp1, one_mul, circle_exp_pi]
        · rintro ⟨p, hp, rfl⟩
          have hp1 : p.2 = -1 := hp
          refine ⟨p * ((1 : Circle), Circle.exp Real.pi), ?_, ?_⟩
          · show p.2 * Circle.exp Real.pi = 1
            rw [hp1, circle_exp_pi]
            simp
          · have : p * ((1 : Circle), Circle.exp Real.pi) * ((1 : Circle), Circle.exp Real.pi) = p := by
              rw [mul_assoc]
              refine Prod.ext ?_ ?_
              · simp
              · show p.2 * (Circle.exp Real.pi * Circle.exp Real.pi) = p.2
                rw [circle_exp_pi]
                simp
            simp only [h', Homeomorph.trans_apply, Homeomorph.coe_mulRight, Set.Icc.coe_one, one_mul]
            rw [this]
      rwa [him] at key

end Surface
