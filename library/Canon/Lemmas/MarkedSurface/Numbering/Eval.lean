/-
Values of the numbering homomorphism on arcs of the closed disc.
-/
import Canon.Lemmas.MarkedSurface.Numbering.Hom
import Canon.Lemmas.MarkedSurface.Numbering.TwoRegions

/-!
# The numbering homomorphism on arcs of the closed disc

The ring homomorphism of `MarkedSurface.SkeinAlgebra.exists_ringHom_numbering` counts, modulo
`2`, the numberings of a diagram by their values at points of the boundary circle.  For the
real diameter `d` of the closed unit disc, and for the circular arc `A` through `1`, `i / 3`
and `-1`, there are two numberings, with the values `1` and `2` on the upper side.  Read at one
point of the upper half-circle, the class of either arc is sent to `t + t²` in the group algebra
`(ZMod 2)[t] / (t³ - 1)` of `ZMod 3`, an idempotent other than `0`.  Hence the class of the lens
`d ∪ A`, which is the product of the classes of `d` and `A` and has two strands at each of the
two marked points `1` and `-1`, is not `0`, and no power of the class of `d` is `0`.

* `MarkedSurface.SkeinAlgebra.exists_ringHom_disc_lens`: the homomorphism and its three values.
* `MarkedSurface.SkeinAlgebra.mk_disc_lens_ne_zero`: the class of the lens is not `0`.
* `MarkedSurface.SkeinAlgebra.mk_disc_diameter_pow_ne_zero`: the powers of the class of the
  diameter are not `0`.
-/

open Topology Set Metric

namespace MarkedSurface

/-- A finite subset of the plane misses a point of the open upper half of the unit circle
(`σ = 1`) and a point of its open lower half (`σ = -1`). -/
theorem exists_norm_eq_one_notMem_of_finite {N : Set ℂ} (hN : N.Finite) {σ : ℝ}
    (hσ : σ ^ 2 = 1) : ∃ z : ℂ, ‖z‖ = 1 ∧ 0 < σ * z.im ∧ z ∉ N := by
  set f : ℝ → ℂ := fun t => (t : ℂ) + ((σ * √(1 - t ^ 2) : ℝ) : ℂ) * Complex.I with hf
  have hinj : InjOn f (Ioo (-1 : ℝ) 1) := by
    intro t _ t' _ h
    have := congrArg Complex.re h
    simpa [hf] using this
  obtain ⟨z, ⟨t, ht, rfl⟩, hz⟩ :=
    (((Ioo_infinite (show (-1 : ℝ) < 1 by norm_num)).image hinj).sdiff hN).nonempty
  have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  refine ⟨f t, ?_, ?_, hz⟩
  · rw [hf, Complex.norm_add_mul_I, mul_pow, hσ, one_mul, Real.sq_sqrt hpos.le]
    simp
  · have him : (f t).im = σ * √(1 - t ^ 2) := by simp [hf]
    rw [him, ← mul_assoc, ← sq, hσ, one_mul]
    exact Real.sqrt_pos.2 hpos

section algebra

open AddMonoidAlgebra

/-- In the group algebra of `ZMod 3` over `ZMod 2`, written on the functions on a one-point
type, the element `t + t²` is idempotent. -/
theorem single_one_add_single_two_mul_self :
    ((single (fun _ : Unit => (1 : ZMod 3)) 1 + single (fun _ : Unit => (2 : ZMod 3)) 1 :
        AddMonoidAlgebra (ZMod 2) (Unit → ZMod 3)) *
      (single (fun _ : Unit => (1 : ZMod 3)) 1 + single (fun _ : Unit => (2 : ZMod 3)) 1)) =
      single (fun _ : Unit => (1 : ZMod 3)) 1 + single (fun _ : Unit => (2 : ZMod 3)) 1 := by
  set a : AddMonoidAlgebra (ZMod 2) (Unit → ZMod 3) := single (fun _ : Unit => (1 : ZMod 3)) 1
    with ha
  have h2 : (single (fun _ : Unit => (2 : ZMod 3)) 1 : AddMonoidAlgebra (ZMod 2) (Unit → ZMod 3)) =
      a * a := by
    rw [ha, single_mul_single, mul_one]
    rfl
  have h3 : a * a * a = 1 := by
    rw [ha, single_mul_single, single_mul_single, mul_one, mul_one, one_def]
    rfl
  have h11 : (1 : AddMonoidAlgebra (ZMod 2) (Unit → ZMod 3)) + 1 = 0 := by
    have h : ((1 : ZMod 2) + 1) • (1 : AddMonoidAlgebra (ZMod 2) (Unit → ZMod 3)) = 0 := by
      rw [show (1 : ZMod 2) + 1 = 0 from by decide, zero_smul]
    rwa [add_smul, one_smul] at h
  rw [h2]
  calc (a + a * a) * (a + a * a) = a * a + a * a * a * (1 + 1 + a) := by ring
    _ = a + a * a := by rw [h3, h11]; ring

/-- In the group algebra of `ZMod 3` over `ZMod 2`, written on the functions on a one-point
type, the element `t + t²` is not `0`. -/
theorem single_one_add_single_two_ne_zero :
    (single (fun _ : Unit => (1 : ZMod 3)) 1 + single (fun _ : Unit => (2 : ZMod 3)) 1 :
      AddMonoidAlgebra (ZMod 2) (Unit → ZMod 3)) ≠ 0 := by
  intro h
  have hne : (fun _ : Unit => (2 : ZMod 3)) ≠ fun _ : Unit => (1 : ZMod 3) := fun h' =>
    absurd (congrFun h' ()) (by decide)
  have h1 := congrArg
    (fun f : AddMonoidAlgebra (ZMod 2) (Unit → ZMod 3) => f.coeff fun _ : Unit => (1 : ZMod 3)) h
  simp only [coeff_add, coeff_single, coeff_zero, Finsupp.coe_add, Pi.add_apply,
    Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at h1
  rw [Finsupp.single_apply, if_neg hne, add_zero] at h1
  exact _root_.one_ne_zero h1

end algebra

section disc

variable {M : Set (closedBall (0 : ℂ) 1)}

/-- A point of the unit circle satisfies `re² + im² = 1`. -/
theorem re_sq_add_im_sq_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  have h := Complex.sq_norm z
  rw [hz, Complex.normSq_apply] at h
  linarith

/-- The real diameter of the closed unit disc is a curve diagram, if all marked points lie on the
unit circle and `1` and `-1` are marked. -/
theorem isCurveDiagram_disc_real_diameter (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (h1 : ∀ x : closedBall (0 : ℂ) 1, (x : ℂ) = 1 ∨ (x : ℂ) = -1 → x ∈ M) :
    IsCurveDiagram M {x : closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} := by
  rw [← diameter_one]
  refine isCurveDiagram_diameter (by simp) fun x hx => ⟨fun hxM => ?_, h1 x⟩
  exact eq_one_or_eq_neg_one_of_im_eq_zero_of_norm_eq_one ((Set.ext_iff.1 diameter_one x).1 hx)
    (hM x hxM)

/-- **The numbering homomorphism on the lens.**  In the closed unit disc with marked points on
the unit circle, among them `1` and `-1`, let `b` be a point of the lower half-circle and `x` a
point of the upper half-circle that are not marked.  There is a ring homomorphism from the skein
algebra to the group algebra of `ZMod 3` over `ZMod 2` that maps the class of the real diameter,
the class of the circular arc through `1`, `i / 3` and `-1`, and the class of their union, the
lens, to the element `t + t²`. -/
theorem SkeinAlgebra.exists_ringHom_disc_lens (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (h1 : ∀ x : closedBall (0 : ℂ) 1, (x : ℂ) = 1 ∨ (x : ℂ) = -1 → x ∈ M)
    {b x : closedBall (0 : ℂ) 1} (hb : ‖(b : ℂ)‖ = 1) (hbM : b ∉ M) (hbi : (b : ℂ).im < 0)
    (hx : ‖(x : ℂ)‖ = 1) (hxM : x ∉ M) (hxi : 0 < (x : ℂ).im) :
    ∃ Φ : SkeinAlgebra M →+* AddMonoidAlgebra (ZMod 2) (Unit → ZMod 3),
      Φ (SkeinAlgebra.mk M {x : closedBall (0 : ℂ) 1 | (x : ℂ).im = 0}) =
          AddMonoidAlgebra.single (fun _ => 1) 1 + AddMonoidAlgebra.single (fun _ => 2) 1 ∧
        Φ (SkeinAlgebra.mk M {x : closedBall (0 : ℂ) 1 |
            3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im = 3}) =
          AddMonoidAlgebra.single (fun _ => 1) 1 + AddMonoidAlgebra.single (fun _ => 2) 1 ∧
        Φ (SkeinAlgebra.mk M ({x : closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} ∪
            {x : closedBall (0 : ℂ) 1 |
              3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im = 3})) =
          AddMonoidAlgebra.single (fun _ => 1) 1 + AddMonoidAlgebra.single (fun _ => 2) 1 := by
  obtain ⟨Φ, hΦ⟩ := SkeinAlgebra.exists_ringHom_numbering hM hb hbM (fun _ : Unit => x)
    fun _ => ⟨hx, hxM⟩
  have hd := isCurveDiagram_disc_real_diameter hM h1
  have hA := isCurveDiagram_disc_circleArc hM h1
  have hbn := re_sq_add_im_sq_of_norm_eq_one hb
  have hxn := re_sq_add_im_sq_of_norm_eq_one hx
  have hxV : x ∈ {x : closedBall (0 : ℂ) 1 | 0 < (x : ℂ).im} := hxi
  have hxV' : x ∈ {x : closedBall (0 : ℂ) 1 |
      3 < 3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im} := by
    change 3 < 3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im
    rw [hxn]
    linarith
  have h1d : Φ (SkeinAlgebra.mk M {x : closedBall (0 : ℂ) 1 | (x : ℂ).im = 0}) =
      AddMonoidAlgebra.single (fun _ => 1) 1 + AddMonoidAlgebra.single (fun _ => 2) 1 := by
    rw [hΦ _ hd, setOf_isNumbering_disc_diameter hM h1 hbi, finsum_mem_pair_indicator ⟨x, hxV⟩,
      indicator_of_mem hxV, indicator_of_mem hxV]
  have h1A : Φ (SkeinAlgebra.mk M {x : closedBall (0 : ℂ) 1 |
      3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im = 3}) =
      AddMonoidAlgebra.single (fun _ => 1) 1 + AddMonoidAlgebra.single (fun _ => 2) 1 := by
    rw [hΦ _ hA, setOf_isNumbering_disc_circleArc hM h1 (by rw [hbn]; linarith),
      finsum_mem_pair_indicator ⟨x, hxV'⟩, indicator_of_mem hxV', indicator_of_mem hxV']
  refine ⟨Φ, h1d, h1A, ?_⟩
  rw [SkeinAlgebra.mk_union_of_transverse hd hA (isCurveDiagram_disc_lens hM h1)
    (transverse_disc_lens h1), map_mul, h1d, h1A, single_one_add_single_two_mul_self]

/-- For a finite set of marked points on the unit circle there are points of the lower and of
the upper half-circle that are not marked. -/
theorem exists_unmarked_disc_half_circles (hfin : M.Finite) :
    ∃ b x : closedBall (0 : ℂ) 1, (‖(b : ℂ)‖ = 1 ∧ b ∉ M ∧ (b : ℂ).im < 0) ∧
      ‖(x : ℂ)‖ = 1 ∧ x ∉ M ∧ 0 < (x : ℂ).im := by
  have hN : (Subtype.val '' M : Set ℂ).Finite := hfin.image _
  obtain ⟨z, hz, hzi, hzN⟩ := exists_norm_eq_one_notMem_of_finite hN (σ := -1) (by norm_num)
  obtain ⟨w, hw, hwi, hwN⟩ := exists_norm_eq_one_notMem_of_finite hN (σ := 1) (by norm_num)
  refine ⟨⟨z, mem_closedBall_zero_iff.2 hz.le⟩, ⟨w, mem_closedBall_zero_iff.2 hw.le⟩,
    ⟨hz, fun h => hzN ⟨_, h, rfl⟩, by linarith⟩, hw, fun h => hwN ⟨_, h, rfl⟩, by linarith⟩

/-- **The lens is not zero.**  In the closed unit disc with finitely many marked points, all on
the unit circle and among them `1` and `-1`, the class of the lens between the real diameter and
the circular arc through `1`, `i / 3` and `-1`, a diagram with two strands at each of its two
marked points, is not `0` in the skein algebra. -/
theorem SkeinAlgebra.mk_disc_lens_ne_zero (hfin : M.Finite) (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (h1 : ∀ x : closedBall (0 : ℂ) 1, (x : ℂ) = 1 ∨ (x : ℂ) = -1 → x ∈ M) :
    SkeinAlgebra.mk M ({x : closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} ∪
      {x : closedBall (0 : ℂ) 1 |
        3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im = 3}) ≠ 0 := by
  obtain ⟨b, x, ⟨hb, hbM, hbi⟩, hx, hxM, hxi⟩ := exists_unmarked_disc_half_circles hfin
  obtain ⟨Φ, -, -, hΦ⟩ := SkeinAlgebra.exists_ringHom_disc_lens hM h1 hb hbM hbi hx hxM hxi
  intro h0
  rw [h0, map_zero] at hΦ
  exact single_one_add_single_two_ne_zero hΦ.symm

/-- **The powers of an arc are not zero.**  In the closed unit disc with finitely many marked
points, all on the unit circle and among them `1` and `-1`, no power of the class of the real
diameter is `0` in the skein algebra. -/
theorem SkeinAlgebra.mk_disc_diameter_pow_ne_zero (hfin : M.Finite)
    (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (h1 : ∀ x : closedBall (0 : ℂ) 1, (x : ℂ) = 1 ∨ (x : ℂ) = -1 → x ∈ M) (n : ℕ) :
    SkeinAlgebra.mk M {x : closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} ^ n ≠ 0 := by
  obtain ⟨b, x, ⟨hb, hbM, hbi⟩, hx, hxM, hxi⟩ := exists_unmarked_disc_half_circles hfin
  obtain ⟨Φ, hΦ, -, -⟩ := SkeinAlgebra.exists_ringHom_disc_lens hM h1 hb hbM hbi hx hxM hxi
  intro h0
  have h := congrArg Φ h0
  rw [map_pow, map_zero, hΦ] at h
  rcases n with _ | n
  · rw [pow_zero] at h
    exact _root_.one_ne_zero h
  · rw [IsIdempotentElem.pow_succ_eq n single_one_add_single_two_mul_self] at h
    exact single_one_add_single_two_ne_zero h

end disc

end MarkedSurface
