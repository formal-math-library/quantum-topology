/-
The fibred solid torus of type (1, 2) and disjoint unions of copies of it.
-/
import Canon.Lemmas.Topology.CircleTurns
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The fibred solid torus of type (1, 2)

The open solid torus `ℂ × S¹` is mapped onto the plane by `(z, u) ↦ z² u⁻¹`. The fibre over `0`
is the core circle, and every other fibre is a circle that winds twice around the core. This file
gives the local form of this map: over the whole plane it is itself, and over the ball
`B(w, ‖w‖)` about a point `w ≠ 0` it is a product with the circle. The same is done for the
disjoint union of copies of the solid torus indexed by a discrete space.

The charts are stated in the form in which a Seifert fibration asks for them: an open set `U` of
the base, a homeomorphism `φ` from the part of the total space over `U` onto `ℂ × S¹`, and a
homeomorphism `ψ` from `U` onto `ℂ` that sends the base point to `0`, such that `ψ ∘ p` is the
map `(z, u) ↦ z ^ q * u ^ (-k)` after `φ`.

## Main definitions and results

* `SeifertModel.sqDiv`: the map `(z, u) ↦ z² u⁻¹`.
* `SeifertModel.exists_chart_sqDiv`: its local form at every point of the plane.
* `SeifertModel.familyProj`: the disjoint union of copies of `sqDiv`.
* `SeifertModel.exists_chart_familyProj`: its local form at every point.
-/

open Set Metric

namespace SeifertModel

/-- The map `(z, u) ↦ z² u⁻¹` from the open solid torus `ℂ × S¹` onto the plane. -/
noncomputable def sqDiv : C(ℂ × Circle, ℂ) :=
  ⟨fun x => x.1 ^ 2 * ((x.2 ^ (-1 : ℤ) : Circle) : ℂ),
    (continuous_fst.pow 2).mul (continuous_subtype_val.comp
      ((continuous_snd : Continuous (Prod.snd : ℂ × Circle → Circle)).zpow (-1)))⟩

/-- The value of `sqDiv`. -/
theorem sqDiv_apply (x : ℂ × Circle) : sqDiv x = x.1 ^ 2 * ((x.2 ^ (-1 : ℤ) : Circle) : ℂ) :=
  rfl

/-- The map `sqDiv` is onto. -/
theorem sqDiv_surjective : Function.Surjective sqDiv := fun w => by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w two_pos
  exact ⟨(z, 1), by simp [sqDiv_apply, hz]⟩

/-- The absolute value of `sqDiv (z, u)` is `‖z‖²`. -/
theorem norm_sqDiv (x : ℂ × Circle) : ‖sqDiv x‖ = ‖x.1‖ ^ 2 := by
  rw [sqDiv_apply, norm_mul, norm_pow, Circle.norm_coe, mul_one]

/-- A point of the solid torus that is not mapped to `0` does not lie on the core. -/
theorem fst_ne_zero_of_sqDiv_ne_zero {x : ℂ × Circle} (h : sqDiv x ≠ 0) : x.1 ≠ 0 := fun h0 =>
  h (by rw [sqDiv_apply, h0]; simp)

/-- The ball `B(c, r)` of the plane is homeomorphic to the plane. -/
noncomputable def ballHomeomorph (c : ℂ) {r : ℝ} (hr : 0 < r) : ball c r ≃ₜ ℂ :=
  ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target (E := ℂ) c hr).symm).trans
    (OpenPartialHomeomorph.univBall (E := ℂ) c r).toHomeomorphSourceTarget.symm).trans
    ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source (E := ℂ) c r)).trans
      (Homeomorph.Set.univ ℂ))

/-- The homeomorphism from the ball onto the plane sends the centre to `0`. -/
theorem ballHomeomorph_center (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ballHomeomorph c hr ⟨c, mem_ball_self hr⟩ = 0 :=
  OpenPartialHomeomorph.univBall_symm_apply_center c r

/-- A point of the ball `B(w, ‖w‖)` is not `0`. -/
theorem ne_zero_of_mem_ball {w c : ℂ} (hc : c ∈ ball w ‖w‖) : c ≠ 0 := by
  rintro rfl
  rw [mem_ball, dist_zero_left] at hc
  exact lt_irrefl _ hc

/-- Over the ball `B(w, ‖w‖)`, `w ≠ 0`, the map `sqDiv` is a product: the point `(z, u)` is
given by its image `c = z² u⁻¹` and the direction `v` of `z`, as
`(z, u) = (√‖c‖ v, v² (c / ‖c‖)⁻¹)`. -/
noncomputable def trivialization (w : ℂ) : sqDiv ⁻¹' ball w ‖w‖ ≃ₜ ball w ‖w‖ × Circle where
  toFun x := (⟨sqDiv x, x.2⟩,
    Circle.direction (x : ℂ × Circle).1 (fst_ne_zero_of_sqDiv_ne_zero (ne_zero_of_mem_ball x.2)))
  invFun y := ⟨(((√‖(y.1 : ℂ)‖ : ℝ) : ℂ) * (y.2 : ℂ),
    y.2 ^ 2 * (Circle.direction (y.1 : ℂ) (ne_zero_of_mem_ball y.1.2))⁻¹), by
    have hc := ne_zero_of_mem_ball y.1.2
    have hn : (‖(y.1 : ℂ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc)
    have hy : sqDiv ((((√‖(y.1 : ℂ)‖ : ℝ) : ℂ) * (y.2 : ℂ),
        y.2 ^ 2 * (Circle.direction (y.1 : ℂ) hc)⁻¹) : ℂ × Circle) = y.1 := by
      rw [sqDiv_apply]
      have h1 : ((√‖(y.1 : ℂ)‖ : ℝ) : ℂ) ^ 2 = (‖(y.1 : ℂ)‖ : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _)]
      have h2 : (((y.2 ^ 2 * (Circle.direction (y.1 : ℂ) hc)⁻¹) ^ (-1 : ℤ) : Circle) : ℂ) =
          ((y.2 : ℂ) ^ 2)⁻¹ * ((y.1 : ℂ) / ‖(y.1 : ℂ)‖) := by
        rw [zpow_neg_one, mul_inv, inv_inv, Circle.coe_mul, Circle.coe_inv, Circle.coe_pow,
          Circle.coe_direction]
      show (((√‖(y.1 : ℂ)‖ : ℝ) : ℂ) * (y.2 : ℂ)) ^ 2 * _ = _
      rw [h2, mul_pow, h1]
      have h3 : (y.2 : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Circle.coe_ne_zero _)
      field_simp
    show sqDiv _ ∈ ball w ‖w‖
    rw [hy]
    exact y.1.2⟩
  left_inv x := by
    obtain ⟨⟨z, u⟩, hx⟩ := x
    have hc : sqDiv (z, u) ≠ 0 := ne_zero_of_mem_ball hx
    have hz : z ≠ 0 := fst_ne_zero_of_sqDiv_ne_zero hc
    have hzn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
    refine Subtype.ext (Prod.ext ?_ ?_)
    · show ((√‖sqDiv (z, u)‖ : ℝ) : ℂ) * (Circle.direction z hz : ℂ) = z
      rw [norm_sqDiv, Real.sqrt_sq (norm_nonneg _), Circle.coe_direction,
        mul_div_cancel₀ _ hzn]
    · show Circle.direction z hz ^ 2 * (Circle.direction (sqDiv (z, u)) hc)⁻¹ = u
      have h1 : Circle.direction (sqDiv (z, u)) hc = Circle.direction z hz ^ 2 * u⁻¹ := by
        apply Circle.ext
        rw [Circle.coe_direction, norm_sqDiv, sqDiv_apply, Circle.coe_mul, Circle.coe_pow,
          Circle.coe_direction, zpow_neg_one, div_pow, Complex.ofReal_pow]
        field_simp
      rw [h1, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  right_inv y := by
    obtain ⟨⟨c, hc'⟩, v⟩ := y
    have hc : c ≠ 0 := ne_zero_of_mem_ball hc'
    have hn : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc)
    have hs : 0 < √‖c‖ := Real.sqrt_pos.2 (norm_pos_iff.2 hc)
    have hy : sqDiv ((((√‖c‖ : ℝ) : ℂ) * (v : ℂ), v ^ 2 * (Circle.direction c hc)⁻¹) :
        ℂ × Circle) = c := by
      rw [sqDiv_apply]
      have h1 : ((√‖c‖ : ℝ) : ℂ) ^ 2 = (‖c‖ : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _)]
      have h2 : (((v ^ 2 * (Circle.direction c hc)⁻¹) ^ (-1 : ℤ) : Circle) : ℂ) =
          ((v : ℂ) ^ 2)⁻¹ * (c / ‖c‖) := by
        rw [zpow_neg_one, mul_inv, inv_inv, Circle.coe_mul, Circle.coe_inv, Circle.coe_pow,
          Circle.coe_direction]
      show (((√‖c‖ : ℝ) : ℂ) * (v : ℂ)) ^ 2 * _ = _
      rw [h2, mul_pow, h1]
      have h3 : (v : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Circle.coe_ne_zero _)
      field_simp
    refine Prod.ext (Subtype.ext hy) ?_
    apply Circle.ext
    change ((√‖c‖ : ℝ) : ℂ) * (v : ℂ) / ‖((√‖c‖ : ℝ) : ℂ) * (v : ℂ)‖ = v
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg hs.le, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hs.ne')]
  continuous_toFun := by
    have h1 : Continuous fun x : sqDiv ⁻¹' ball w ‖w‖ => (x : ℂ × Circle).1 :=
      continuous_fst.comp continuous_subtype_val
    exact ((sqDiv.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
      (Circle.continuous_direction h1 _)
  continuous_invFun := by
    have h1 : Continuous fun y : ball w ‖w‖ × Circle => (y.1 : ℂ) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun y : ball w ‖w‖ × Circle => (((√‖(y.1 : ℂ)‖ : ℝ) : ℂ) * (y.2 : ℂ)) :=
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp h1.norm)).mul
        (continuous_subtype_val.comp continuous_snd)
    have h3 : Continuous fun y : ball w ‖w‖ × Circle =>
        y.2 ^ 2 * (Circle.direction (y.1 : ℂ) (ne_zero_of_mem_ball y.1.2))⁻¹ :=
      (continuous_snd.pow 2).mul (Circle.continuous_direction h1 _).inv
    exact (h2.prodMk h3).subtype_mk _

/-- The local form of `sqDiv` at a point `b` of the plane. At `b = 0` the chart is the whole
solid torus, with the map `(z, u) ↦ z² u⁻¹` itself, of type `(1, 2)`; at `b ≠ 0` it is the part
over the ball `B(b, ‖b‖)`, where the map is a product, of type `(0, 1)`. -/
theorem exists_chart_sqDiv (b : ℂ) :
    ∃ U : Set ℂ, IsOpen U ∧ ∃ hb : b ∈ U, ∃ k : ℤ,
      IsCoprime k ((if b = 0 then 2 else 1 : ℕ) : ℤ) ∧
      ∃ (φ : sqDiv ⁻¹' U ≃ₜ ℂ × Circle) (ψ : U ≃ₜ ℂ), ψ ⟨b, hb⟩ = 0 ∧
        ∀ x : sqDiv ⁻¹' U, ψ ⟨sqDiv x, x.2⟩ =
          (φ x).1 ^ (if b = 0 then 2 else 1) * (((φ x).2 ^ (-k) : Circle) : ℂ) := by
  by_cases hb : b = 0
  · subst hb
    refine ⟨univ, isOpen_univ, mem_univ 0, 1, isCoprime_one_left,
      (Homeomorph.setCongr preimage_univ).trans (Homeomorph.Set.univ _),
      Homeomorph.Set.univ ℂ, rfl, fun x => ?_⟩
    rw [if_pos rfl]
    rfl
  · have hr : 0 < ‖b‖ := norm_pos_iff.2 hb
    refine ⟨ball b ‖b‖, isOpen_ball, mem_ball_self hr, 0,
      by rw [if_neg hb, Nat.cast_one]; exact isCoprime_one_right,
      (trivialization b).trans ((ballHomeomorph b hr).prodCongr (Homeomorph.refl _)),
      ballHomeomorph b hr, ballHomeomorph_center b hr, fun x => ?_⟩
    rw [if_neg hb, pow_one, neg_zero, zpow_zero, Circle.coe_one, mul_one]
    rfl

/-- The slice `{i} × V` of a product space is homeomorphic to `V`. -/
def sliceHomeomorph {ι X : Type*} [TopologicalSpace ι] [TopologicalSpace X] (i : ι)
    (V : Set X) : (({i} : Set ι) ×ˢ V : Set (ι × X)) ≃ₜ V where
  toFun x := ⟨x.1.2, x.2.2⟩
  invFun y := ⟨(i, y.1), ⟨rfl, y.2⟩⟩
  left_inv x := Subtype.ext (Prod.ext (x.2.1 : x.1.1 = i).symm rfl)
  right_inv _ := rfl
  continuous_toFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.prodMk continuous_subtype_val).subtype_mk _

/-- The disjoint union of copies of the map `sqDiv`, one for each point of the space `ι`: the
map `(i, (z, u)) ↦ (i, z² u⁻¹)` from `ι × (ℂ × S¹)` onto `ι × ℂ`. -/
noncomputable def familyProj (ι : Type*) [TopologicalSpace ι] : C(ι × (ℂ × Circle), ι × ℂ) :=
  ⟨fun x => (x.1, sqDiv x.2), continuous_fst.prodMk (sqDiv.continuous.comp continuous_snd)⟩

/-- The value of `familyProj`. -/
theorem familyProj_apply (ι : Type*) [TopologicalSpace ι] (x : ι × (ℂ × Circle)) :
    familyProj ι x = (x.1, sqDiv x.2) :=
  rfl

/-- The map `familyProj` is onto. -/
theorem familyProj_surjective (ι : Type*) [TopologicalSpace ι] :
    Function.Surjective (familyProj ι) := fun b => by
  obtain ⟨y, hy⟩ := sqDiv_surjective b.2
  exact ⟨(b.1, y), Prod.ext rfl hy⟩

/-- The local form of `familyProj` at a point `b` of `ι × ℂ`, for a discrete space `ι`: the chart
of `sqDiv` at `b.2`, in the copy of the solid torus with index `b.1`. It is of type `(1, 2)` at
the points `(i, 0)` and of type `(0, 1)` at the other points. -/
theorem exists_chart_familyProj {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    (b : ι × ℂ) :
    ∃ U : Set (ι × ℂ), IsOpen U ∧ ∃ hb : b ∈ U, ∃ k : ℤ,
      IsCoprime k ((if b.2 = 0 then 2 else 1 : ℕ) : ℤ) ∧
      ∃ (φ : familyProj ι ⁻¹' U ≃ₜ ℂ × Circle) (ψ : U ≃ₜ ℂ), ψ ⟨b, hb⟩ = 0 ∧
        ∀ x : familyProj ι ⁻¹' U, ψ ⟨familyProj ι x, x.2⟩ =
          (φ x).1 ^ (if b.2 = 0 then 2 else 1) * (((φ x).2 ^ (-k) : Circle) : ℂ) := by
  obtain ⟨U₀, hU₀, hb₀, k, hk, φ₀, ψ₀, h0, h⟩ := exists_chart_sqDiv b.2
  have hset : familyProj ι ⁻¹' (({b.1} : Set ι) ×ˢ U₀) = ({b.1} : Set ι) ×ˢ (sqDiv ⁻¹' U₀) :=
    Set.ext fun _ => Iff.rfl
  exact ⟨({b.1} : Set ι) ×ˢ U₀, (isOpen_discrete _).prod hU₀, ⟨rfl, hb₀⟩, k, hk,
    (Homeomorph.setCongr hset).trans ((sliceHomeomorph b.1 (sqDiv ⁻¹' U₀)).trans φ₀),
    (sliceHomeomorph b.1 U₀).trans ψ₀, h0, fun x => h ⟨x.1.2, x.2.2⟩⟩

/-- The homeomorphism `(z, u) ↦ ((z - b) u, u)` of the open solid torus `ℂ × S¹`: the translation
by `-b` of the plane, followed by the rotation of the disc over `u` through the angle of `u`. -/
noncomputable def shearHomeomorph (b : ℂ) : ℂ × Circle ≃ₜ ℂ × Circle where
  toFun x := ((x.1 - b) * (x.2 : ℂ), x.2)
  invFun y := (y.1 * ((y.2⁻¹ : Circle) : ℂ) + b, y.2)
  left_inv x := by
    refine Prod.ext ?_ rfl
    show (x.1 - b) * (x.2 : ℂ) * ((x.2⁻¹ : Circle) : ℂ) + b = x.1
    rw [mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, mul_one, sub_add_cancel]
  right_inv y := by
    refine Prod.ext ?_ rfl
    show (y.1 * ((y.2⁻¹ : Circle) : ℂ) + b - b) * (y.2 : ℂ) = y.1
    rw [add_sub_cancel_right, mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one,
      mul_one]
  continuous_toFun := ((continuous_fst.sub continuous_const).mul
    (continuous_subtype_val.comp continuous_snd)).prodMk continuous_snd
  continuous_invFun := ((continuous_fst.mul (continuous_subtype_val.comp
    (continuous_snd : Continuous (Prod.snd : ℂ × Circle → Circle)).inv)).add
    continuous_const).prodMk continuous_snd

/-- The value of `shearHomeomorph`. -/
theorem shearHomeomorph_apply (b : ℂ) (x : ℂ × Circle) :
    shearHomeomorph b x = ((x.1 - b) * (x.2 : ℂ), x.2) :=
  rfl

/-- The twist `(z, u) ↦ (z u^j, u)` of the open solid torus `ℂ × S¹`, a homeomorphism: the disc
over `u` is rotated through `j` times the angle of `u`. -/
noncomputable def twistHomeomorph (j : ℤ) : ℂ × Circle ≃ₜ ℂ × Circle where
  toFun x := (x.1 * ((x.2 ^ j : Circle) : ℂ), x.2)
  invFun y := (y.1 * ((y.2 ^ (-j) : Circle) : ℂ), y.2)
  left_inv x := by
    refine Prod.ext ?_ rfl
    show x.1 * ((x.2 ^ j : Circle) : ℂ) * ((x.2 ^ (-j) : Circle) : ℂ) = x.1
    rw [mul_assoc, ← Circle.coe_mul, ← zpow_add, add_neg_cancel, zpow_zero, Circle.coe_one,
      mul_one]
  right_inv y := by
    refine Prod.ext ?_ rfl
    show y.1 * ((y.2 ^ (-j) : Circle) : ℂ) * ((y.2 ^ j : Circle) : ℂ) = y.1
    rw [mul_assoc, ← Circle.coe_mul, ← zpow_add, neg_add_cancel, zpow_zero, Circle.coe_one,
      mul_one]
  continuous_toFun := (continuous_fst.mul (continuous_subtype_val.comp
    ((continuous_snd : Continuous (Prod.snd : ℂ × Circle → Circle)).zpow j))).prodMk
      continuous_snd
  continuous_invFun := (continuous_fst.mul (continuous_subtype_val.comp
    ((continuous_snd : Continuous (Prod.snd : ℂ × Circle → Circle)).zpow (-j)))).prodMk
      continuous_snd

/-- The value of `twistHomeomorph`. -/
theorem twistHomeomorph_apply (j : ℤ) (x : ℂ × Circle) :
    twistHomeomorph j x = (x.1 * ((x.2 ^ j : Circle) : ℂ), x.2) :=
  rfl

/-- The twist changes the type `(k, q)` of the model map `(z, u) ↦ z ^ q * u ^ (-k)` by a
multiple of `q` in the first entry: after the twist by `-j` the map of type `(m + q j, q)` has
type `(m, q)`. -/
theorem pow_mul_zpow_twistHomeomorph (m j : ℤ) (q : ℕ) (x : ℂ × Circle) :
    (twistHomeomorph (-j) x).1 ^ q * (((twistHomeomorph (-j) x).2 ^ (-m) : Circle) : ℂ) =
      x.1 ^ q * ((x.2 ^ (-(m + q * j)) : Circle) : ℂ) := by
  show (x.1 * ((x.2 ^ (-j) : Circle) : ℂ)) ^ q * ((x.2 ^ (-m) : Circle) : ℂ) =
    x.1 ^ q * ((x.2 ^ (-(m + q * j)) : Circle) : ℂ)
  have h : (x.2 ^ (-(m + q * j)) : Circle) = (x.2 ^ (-j)) ^ q * x.2 ^ (-m) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 1
    ring
  rw [h, Circle.coe_mul, Circle.coe_pow, mul_pow, mul_assoc]

end SeifertModel
