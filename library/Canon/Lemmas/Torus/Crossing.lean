/-
Curves of independent slopes on the torus cannot be pulled apart.
-/
import Canon.Lemmas.Surface.Disc
import Canon.Lemmas.Torus.CircleCurve
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Order.ProjIcc

/-!
# Crossing of curves on the torus

On the torus `Circle × Circle` the closed curve of slope `(p, q)` is the image of
`z ↦ (z ^ p, z ^ q)`.  This file proves that two such curves of slopes `(p, q)` and `(r, s)` with
`p * s - q * r ≠ 0` cannot be made disjoint: neither by homotopies of the two loops
(`Torus.exists_eq_of_homotopy`) nor, in particular, by isotopies of the torus
(`Torus.isotopy_image_inter_nonempty`).  For the meridian `Circle × {1}` and the longitude
`{1} × Circle` this is `Torus.isotopy_image_meridian_inter_longitude_nonempty`.

The proof lifts the map `(z, w) ↦ α z * (β w)⁻¹` of the torus to the universal covers.  The lift
is a map of the plane that commutes with two independent translations, and such a map is onto
because it is a bounded perturbation of a linear isomorphism
(`Torus.surjective_self_add_of_bounded`, `Torus.surjective_of_translation_equivariant`); the
former rests on the fact that the identity of the circle is not null-homotopic.
-/

open Topology Metric

namespace Torus

/-- A continuous bounded perturbation of the identity of the plane is surjective. -/
theorem surjective_self_add_of_bounded {G : ℂ → ℂ} (hG : Continuous G) {M : ℝ}
    (hM : ∀ x, ‖G x‖ ≤ M) : Function.Surjective fun x : ℂ => x + G x := by
  intro y
  by_contra hy
  have hne : ∀ x : ℂ, x + G x ≠ y := fun x hx => hy ⟨x, hx⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set R : ℝ := M + ‖y‖ + 1 with hR
  have hRpos : 0 < R := by positivity
  -- the map of the closed unit disc `z ↦ R z + G (R z) - y` misses `0`
  let f : C(closedBall (0 : ℂ) 1, ℂ) :=
    ⟨fun z => (R : ℂ) * (z : ℂ) + G ((R : ℂ) * (z : ℂ)) - y, by fun_prop⟩
  have hf : ∀ z, f z ≠ 0 := fun z hz => hne ((R : ℂ) * (z : ℂ)) (sub_eq_zero.1 hz)
  have hnull := Surface.Disc.nullhomotopic_directionFrom_of_extends 0 f hf
  -- on the unit circle the map is homotopic, away from `0`, to `z ↦ R z`
  have hseg : ∀ (s : unitInterval) (z : Circle),
      (R : ℂ) * (z : ℂ) + (s : ℝ) * (G ((R : ℂ) * (z : ℂ)) - y) ≠ 0 := by
    intro s z h0
    have h1 : ‖(R : ℂ) * (z : ℂ)‖ = R := by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hRpos.le]
    have h2 : ‖((s : ℝ) : ℂ) * (G ((R : ℂ) * (z : ℂ)) - y)‖ ≤ M + ‖y‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg s.2.1]
      calc (s : ℝ) * ‖G ((R : ℂ) * (z : ℂ)) - y‖ ≤ 1 * (M + ‖y‖) := by
            apply mul_le_mul s.2.2 ((norm_sub_le _ _).trans (add_le_add (hM _) le_rfl))
              (norm_nonneg _) zero_le_one
        _ = M + ‖y‖ := one_mul _
    have h3 : (R : ℂ) * (z : ℂ) = -(((s : ℝ) : ℂ) * (G ((R : ℂ) * (z : ℂ)) - y)) :=
      eq_neg_of_add_eq_zero_left h0
    rw [h3, norm_neg] at h1
    linarith
  have hid : (ContinuousMap.id Circle).Homotopic
      (Surface.Disc.directionFrom 0 (f.comp Circle.toClosedBall) fun _ => hf _) := by
    refine ⟨⟨⟨fun sz => Surface.Disc.direction
      ⟨(R : ℂ) * (sz.2 : ℂ) + (sz.1 : ℝ) * (G ((R : ℂ) * (sz.2 : ℂ)) - y), hseg sz.1 sz.2⟩, ?_⟩,
      ?_, ?_⟩⟩
    · exact Surface.Disc.continuous_direction.comp (Continuous.subtype_mk (by fun_prop) _)
    · intro z
      apply Circle.ext
      have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hRpos.ne'
      simp [Surface.Disc.coe_direction, Real.norm_of_nonneg hRpos.le, Circle.norm_coe, hR']
    · intro z
      apply Circle.ext
      simp [Surface.Disc.coe_directionFrom, Surface.Disc.coe_direction, f, Circle.toClosedBall]
      ring_nf
  obtain ⟨c, hc⟩ := hnull
  exact Circle.not_nullhomotopic_id ⟨c, hid.trans hc⟩

/-- A continuous map of the plane that is doubly periodic is bounded. -/
theorem exists_norm_le_of_doubly_periodic {G : ℝ × ℝ → ℂ} (hG : Continuous G)
    (h1 : ∀ s t, G (s + 1, t) = G (s, t)) (h2 : ∀ s t, G (s, t + 1) = G (s, t)) :
    ∃ M : ℝ, ∀ x, ‖G x‖ ≤ M := by
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  refine ⟨M, fun x => ?_⟩
  obtain ⟨s, t⟩ := x
  have p1 : Function.Periodic (fun s => G (s, t)) 1 := fun s => h1 s t
  obtain ⟨s', hs', hss'⟩ := p1.exists_mem_Ico₀ zero_lt_one s
  have p2 : Function.Periodic (fun t => G (s', t)) 1 := fun t => h2 s' t
  obtain ⟨t', ht', htt'⟩ := p2.exists_mem_Ico₀ zero_lt_one t
  have : G (s, t) = G (s', t') := hss'.trans htt'
  rw [this]
  exact hM (s', t') ⟨⟨hs'.1, hs'.2.le⟩, ⟨ht'.1, ht'.2.le⟩⟩

/-- A continuous map `F` from the plane to the complex numbers that is equivariant for two
translations, `F (s + 1, t) = F (s, t) + v` and `F (s, t + 1) = F (s, t) + w`, where `v` and `w`
are linearly independent over the reals, is surjective. -/
theorem surjective_of_translation_equivariant {F : ℝ × ℝ → ℂ} (hF : Continuous F) {v w : ℂ}
    (h1 : ∀ s t, F (s + 1, t) = F (s, t) + v) (h2 : ∀ s t, F (s, t + 1) = F (s, t) + w)
    (hvw : v.re * w.im - v.im * w.re ≠ 0) : Function.Surjective F := by
  -- the periodic part of `F`
  let G : ℝ × ℝ → ℂ := fun x => F x - ((x.1 : ℂ) * v + (x.2 : ℂ) * w)
  have hG : Continuous G := by fun_prop
  obtain ⟨M, hM⟩ := exists_norm_le_of_doubly_periodic hG
    (fun s t => by simp only [G, h1]; push_cast; ring)
    (fun s t => by simp only [G, h2]; push_cast; ring)
  -- the inverse of the linear part
  let Linv : ℂ → ℝ × ℝ := fun x =>
    ((x.re * w.im - x.im * w.re) / (v.re * w.im - v.im * w.re),
      (v.re * x.im - v.im * x.re) / (v.re * w.im - v.im * w.re))
  have hLinv : Continuous Linv := by fun_prop
  have hL : ∀ x : ℂ, (((Linv x).1 : ℝ) : ℂ) * v + (((Linv x).2 : ℝ) : ℂ) * w = x := by
    intro x
    apply Complex.ext
    · simp only [Linv, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hvw]
      ring
    · simp only [Linv, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hvw]
      ring
  intro y
  obtain ⟨x, hx⟩ := surjective_self_add_of_bounded (G := G ∘ Linv) (hG.comp hLinv)
    (fun x => hM _) y
  refine ⟨Linv x, ?_⟩
  have : F (Linv x) = x + G (Linv x) := by
    simp only [G]
    rw [hL x]
    ring
  rw [this]
  exact hx

/-- Let `K` be a continuous map from `ℝ × ℝ × ℝ` to the circle which has period one in the
second and in the third variable, and which is `(x, y) ↦ Circle.exp (a * x + b * y)` on the
slice where the first variable is zero. Then the slice where the first variable is one has a
continuous lift through `Circle.exp` that is translated by `a` and by `b` under the two period
translations. -/
theorem exists_lift_slice_of_periodic {K : ℝ × ℝ × ℝ → Circle} (hK : Continuous K)
    (h1 : ∀ u x y, K (u, x + 1, y) = K (u, x, y)) (h2 : ∀ u x y, K (u, x, y + 1) = K (u, x, y))
    {a b : ℝ} (h0 : ∀ x y, K (0, x, y) = Circle.exp (a * x + b * y)) :
    ∃ φ : ℝ × ℝ → ℝ, Continuous φ ∧ (∀ x y, Circle.exp (φ (x, y)) = K (1, x, y)) ∧
      (∀ x y, φ (x + 1, y) = φ (x, y) + a) ∧ (∀ x y, φ (x, y + 1) = φ (x, y) + b) := by
  have hbase : Circle.exp 0 = (⟨K, hK⟩ : C(ℝ × ℝ × ℝ, Circle)) (0, 0, 0) := by
    simp [h0]
  obtain ⟨K', ⟨hK'0, hK'⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨K, hK⟩ : C(ℝ × ℝ × ℝ, Circle)) (0, 0, 0) 0 hbase
  have hlift : ∀ q, Circle.exp (K' q) = K q := fun q => congr_fun hK' q
  -- the lift on the slice `u = 0`
  have hA : ∀ x y, K' (0, x, y) = a * x + b * y := by
    intro x y
    have h := Circle.isCoveringMap_exp.eq_of_comp_eq
      (g₁ := fun p : ℝ × ℝ => K' (0, p.1, p.2)) (g₂ := fun p : ℝ × ℝ => a * p.1 + b * p.2)
      (by fun_prop) (by fun_prop)
      (by
        funext p
        simp only [Function.comp_apply, hlift, h0]) (0, 0) (by simp [hK'0])
    exact congr_fun h (x, y)
  have ha : Circle.exp a = 1 := by
    have := h1 0 0 0
    rw [h0, h0] at this
    simpa using this
  have hb : Circle.exp b = 1 := by
    have := h2 0 0 0
    rw [h0, h0] at this
    simpa using this
  have hC1 : ∀ u x y, K' (u, x + 1, y) = K' (u, x, y) + a := by
    intro u x y
    have h := Circle.isCoveringMap_exp.eq_of_comp_eq
      (g₁ := fun q : ℝ × ℝ × ℝ => K' (q.1, q.2.1 + 1, q.2.2))
      (g₂ := fun q : ℝ × ℝ × ℝ => K' q + a)
      (by fun_prop) (by fun_prop)
      (by
        funext q
        simp only [Function.comp_apply, hlift, h1, Circle.exp_add, ha, mul_one]) (0, 0, 0)
      (by simp [hA])
    exact congr_fun h (u, x, y)
  have hC2 : ∀ u x y, K' (u, x, y + 1) = K' (u, x, y) + b := by
    intro u x y
    have h := Circle.isCoveringMap_exp.eq_of_comp_eq
      (g₁ := fun q : ℝ × ℝ × ℝ => K' (q.1, q.2.1, q.2.2 + 1))
      (g₂ := fun q : ℝ × ℝ × ℝ => K' q + b)
      (by fun_prop) (by fun_prop)
      (by
        funext q
        simp only [Function.comp_apply, hlift, h2, Circle.exp_add, hb, mul_one]) (0, 0, 0)
      (by simp [hA])
    exact congr_fun h (u, x, y)
  exact ⟨fun p => K' (1, p.1, p.2), by fun_prop, fun x y => hlift _, fun x y => hC1 1 x y,
    fun x y => hC2 1 x y⟩

/-- Let `M` be a continuous map from `ℝ × ℝ × ℝ` to the torus which has period one in the second
and in the third variable, and which on the slice where the first variable is zero is the
linear map `(x, y) ↦ (Circle.exp (a₁ * x + b₁ * y), Circle.exp (a₂ * x + b₂ * y))` of nonzero
determinant. Then the slice where the first variable is one takes the value `1`. -/
theorem exists_eq_one_of_periodic {M : ℝ × ℝ × ℝ → Circle × Circle} (hM : Continuous M)
    (h1 : ∀ u x y, M (u, x + 1, y) = M (u, x, y)) (h2 : ∀ u x y, M (u, x, y + 1) = M (u, x, y))
    {a₁ b₁ a₂ b₂ : ℝ}
    (h0 : ∀ x y, M (0, x, y) = (Circle.exp (a₁ * x + b₁ * y), Circle.exp (a₂ * x + b₂ * y)))
    (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) : ∃ x y, M (1, x, y) = 1 := by
  obtain ⟨φ₁, hφ₁, hl₁, hx₁, hy₁⟩ := exists_lift_slice_of_periodic (K := fun q => (M q).1)
    (by fun_prop) (fun u x y => by rw [h1]) (fun u x y => by rw [h2]) (a := a₁) (b := b₁)
    (fun x y => by rw [h0])
  obtain ⟨φ₂, hφ₂, hl₂, hx₂, hy₂⟩ := exists_lift_slice_of_periodic (K := fun q => (M q).2)
    (by fun_prop) (fun u x y => by rw [h1]) (fun u x y => by rw [h2]) (a := a₂) (b := b₂)
    (fun x y => by rw [h0])
  have hsurj := surjective_of_translation_equivariant
    (F := fun p : ℝ × ℝ => (φ₁ p : ℂ) + (φ₂ p : ℂ) * Complex.I)
    (v := (a₁ : ℂ) + (a₂ : ℂ) * Complex.I) (w := (b₁ : ℂ) + (b₂ : ℂ) * Complex.I)
    (by fun_prop)
    (fun s t => by simp only [hx₁, hx₂]; push_cast; ring)
    (fun s t => by simp only [hy₁, hy₂]; push_cast; ring)
    (by simpa using hdet)
  obtain ⟨⟨x, y⟩, hxy⟩ := hsurj 0
  have e1 : φ₁ (x, y) = 0 := by
    have := congrArg Complex.re hxy
    simpa using this
  have e2 : φ₂ (x, y) = 0 := by
    have := congrArg Complex.im hxy
    simpa using this
  refine ⟨x, y, Prod.ext ?_ ?_⟩
  · rw [← hl₁, e1, Circle.exp_zero]
    rfl
  · rw [← hl₂, e2, Circle.exp_zero]
    rfl

/-- Two loops on the torus that are homotopic to the loops `z ↦ (z ^ p, z ^ q)` and
`z ↦ (z ^ r, z ^ s)` with `p * s - q * r ≠ 0` meet: if `A` and `B` are homotopies starting at
these two loops, then the loops at which they end take a common value. -/
theorem exists_eq_of_homotopy {A B : unitInterval × Circle → Circle × Circle}
    (hA : Continuous A) (hB : Continuous B) {p q r s : ℤ}
    (hA0 : ∀ z, A (0, z) = (z ^ p, z ^ q)) (hB0 : ∀ z, B (0, z) = (z ^ r, z ^ s))
    (h : p * s - q * r ≠ 0) : ∃ z w, A (1, z) = B (1, w) := by
  let e : ℝ → Circle := fun x => Circle.exp (2 * Real.pi * x)
  have he : Continuous e := by fun_prop
  have he1 : ∀ x, e (x + 1) = e x := by
    intro x
    simp only [e, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]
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
  obtain ⟨x, y, hxy⟩ := exists_eq_one_of_periodic (M := M) hM
    (fun u x y => by simp only [M, he1]) (fun u x y => by simp only [M, he1])
    (a₁ := 2 * Real.pi * p) (b₁ := -(2 * Real.pi * r)) (a₂ := 2 * Real.pi * q)
    (b₂ := -(2 * Real.pi * s))
    (fun x y => by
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
        ring)
    (by
      have hpi : (2 * Real.pi) ≠ 0 := by positivity
      have h' : ((p : ℝ) * s - q * r) ≠ 0 := by exact_mod_cast h
      have : 2 * Real.pi * p * -(2 * Real.pi * s) - 2 * Real.pi * q * -(2 * Real.pi * r)
          = -((2 * Real.pi) * (2 * Real.pi) * ((p : ℝ) * s - q * r)) := by ring
      rw [this]
      exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hpi hpi) h'))
  refine ⟨e x, e y, ?_⟩
  simp only [M, hone] at hxy
  exact mul_inv_eq_one.1 hxy

/-- Loops of independent slopes on the torus cannot be pulled apart by isotopies: if `h` and `k`
are continuous families of self-homeomorphisms of the torus that start at the identity, then
the image under `h 1` of the curve `z ↦ (z ^ p, z ^ q)` meets the image under `k 1` of the curve
`z ↦ (z ^ r, z ^ s)` as soon as `p * s - q * r ≠ 0`. -/
theorem isotopy_image_inter_nonempty {h k : unitInterval → (Circle × Circle) ≃ₜ (Circle × Circle)}
    (hh : Continuous fun x : unitInterval × (Circle × Circle) => h x.1 x.2)
    (hk : Continuous fun x : unitInterval × (Circle × Circle) => k x.1 x.2)
    (hh0 : h 0 = Homeomorph.refl _) (hk0 : k 0 = Homeomorph.refl _) {p q r s : ℤ}
    (hdet : p * s - q * r ≠ 0) :
    (h 1 '' Set.range (fun z : Circle => (z ^ p, z ^ q)) ∩
      k 1 '' Set.range (fun z : Circle => (z ^ r, z ^ s))).Nonempty := by
  obtain ⟨z, w, hzw⟩ := exists_eq_of_homotopy
    (A := fun x : unitInterval × Circle => h x.1 (x.2 ^ p, x.2 ^ q))
    (B := fun x : unitInterval × Circle => k x.1 (x.2 ^ r, x.2 ^ s))
    (hh.comp (continuous_fst.prodMk (by fun_prop)))
    (hk.comp (continuous_fst.prodMk (by fun_prop)))
    (fun z => by simp [hh0]) (fun z => by simp [hk0]) hdet
  exact ⟨h 1 (z ^ p, z ^ q), ⟨_, ⟨z, rfl⟩, rfl⟩, ⟨_, ⟨w, rfl⟩, hzw.symm⟩⟩

/-- The same statement for curves given as sets: a set obtained from the curve of slope
`(p, q)` and a set obtained from the curve of slope `(r, s)` by continuous families of
self-homeomorphisms of the torus starting at the identity meet when `p * s - q * r ≠ 0`. -/
theorem inter_nonempty_of_isotopic_slope {a b : Set (Circle × Circle)} {p q r s : ℤ}
    (ha : ∃ h : unitInterval → (Circle × Circle) ≃ₜ (Circle × Circle),
      Continuous (fun x : unitInterval × (Circle × Circle) => h x.1 x.2) ∧
        h 0 = Homeomorph.refl (Circle × Circle) ∧
        h 1 '' Set.range (fun z : Circle => (z ^ p, z ^ q)) = a)
    (hb : ∃ k : unitInterval → (Circle × Circle) ≃ₜ (Circle × Circle),
      Continuous (fun x : unitInterval × (Circle × Circle) => k x.1 x.2) ∧
        k 0 = Homeomorph.refl (Circle × Circle) ∧
        k 1 '' Set.range (fun z : Circle => (z ^ r, z ^ s)) = b)
    (hdet : p * s - q * r ≠ 0) : (a ∩ b).Nonempty := by
  obtain ⟨h, hh, hh0, rfl⟩ := ha
  obtain ⟨k, hk, hk0, rfl⟩ := hb
  exact isotopy_image_inter_nonempty hh hk hh0 hk0 hdet

/-- The meridian `Circle × {1}` and the longitude `{1} × Circle` of the torus cannot be pulled
apart: their images under the final maps of two continuous families of self-homeomorphisms of
the torus that start at the identity always meet. -/
theorem isotopy_image_meridian_inter_longitude_nonempty
    {h k : unitInterval → (Circle × Circle) ≃ₜ (Circle × Circle)}
    (hh : Continuous fun x : unitInterval × (Circle × Circle) => h x.1 x.2)
    (hk : Continuous fun x : unitInterval × (Circle × Circle) => k x.1 x.2)
    (hh0 : h 0 = Homeomorph.refl _) (hk0 : k 0 = Homeomorph.refl _) :
    (h 1 '' {x : Circle × Circle | x.2 = 1} ∩ k 1 '' {x : Circle × Circle | x.1 = 1}).Nonempty := by
  rw [← range_slopeMap_one_zero, ← range_slopeMap_zero_one]
  exact isotopy_image_inter_nonempty hh hk hh0 hk0 (by norm_num)

end Torus
