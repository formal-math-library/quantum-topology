/-
The conjugation of a lens space of odd order and a tube around its fixed circle.
-/
import Canon.Manifold3.LensSpace
import Canon.Lemmas.Manifold3.LensSpace.Covering
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Separation.Hausdorff

/-!
# The conjugation of a lens space

The conjugation `(z, w) ↦ (conj z, conj w)` of the unit sphere of `ℂ²` descends to an involution
of the lens space `L(n, m)`.  For odd `n` and `m` prime to `n` its fixed points form the image of
the great circle of real points, around which it is a half turn of a tube.

## Main definitions and results

* `Knot.TwoBridgeCover.lensConj`: the involution.
* `Knot.TwoBridgeCover.exists_lensTube`: the tube.
-/

open Metric Set Topology Function
open scoped ComplexConjugate Real
open Manifold3

noncomputable section

namespace Knot.TwoBridgeCover

/-- The conjugation of both coordinates of the unit sphere of `ℂ²`. -/
def conjBoth (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : sphere (0 : EuclideanSpace ℂ (Fin 2))
    1 :=
  ComplexSphere.mk (conj ((x : EuclideanSpace ℂ (Fin 2)) 0))
    (conj ((x : EuclideanSpace ℂ (Fin 2)) 1))
    (by rw [RCLike.norm_conj, RCLike.norm_conj]; exact ComplexSphere.norm_sq_add x)

@[simp] theorem conjBoth_zero (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (conjBoth x : EuclideanSpace ℂ (Fin 2)) 0 = conj ((x : EuclideanSpace ℂ (Fin 2)) 0) := rfl

@[simp] theorem conjBoth_one (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (conjBoth x : EuclideanSpace ℂ (Fin 2)) 1 = conj ((x : EuclideanSpace ℂ (Fin 2)) 1) := rfl

theorem conjBoth_conjBoth (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : conjBoth (conjBoth x) = x
    := by
  apply ComplexSphere.ext <;> simp

theorem continuous_sphere_mk {α : Type*} [TopologicalSpace α] {f g : α → ℂ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ t, ‖f t‖ ^ 2 + ‖g t‖ ^ 2 = 1) :
    Continuous fun t => ComplexSphere.mk (f t) (g t) (h t) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact hf
  · exact hg

theorem continuous_coord_apply (i : Fin 2) :
    Continuous fun x : (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) => (x : EuclideanSpace ℂ (Fin 2))
        i :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) i).comp continuous_subtype_val

theorem continuous_conjBoth : Continuous conjBoth :=
  continuous_sphere_mk (Complex.continuous_conj.comp (continuous_coord_apply 0))
    (Complex.continuous_conj.comp (continuous_coord_apply 1)) _

theorem conjBoth_rel {n : ℕ} {m : ℤ} {x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (h : (lensSetoid n m).r x y) :
    (lensSetoid n m).r (conjBoth x) (conjBoth y) := by
  obtain ⟨k, h₀, h₁⟩ := h
  exact ⟨-k, by rw [conjBoth_zero, h₀, map_mul, ← Circle.coe_inv_eq_conj, conjBoth_zero, zpow_neg],
    by rw [conjBoth_one, h₁, map_mul, ← Circle.coe_inv_eq_conj, conjBoth_one, mul_neg, zpow_neg]⟩

/-- The involution of the lens space induced by the conjugation. -/
def lensConj (n : ℕ) (m : ℤ) : LensSpace n m → LensSpace n m :=
  Quotient.lift (fun x => LensSpace.mk n m (conjBoth x)) fun _ _ h =>
    Quotient.sound (conjBoth_rel h)

theorem lensConj_mk (n : ℕ) (m : ℤ) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    lensConj n m (LensSpace.mk n m x) = LensSpace.mk n m (conjBoth x) := rfl

theorem continuous_lensConj (n : ℕ) (m : ℤ) : Continuous (lensConj n m) :=
  Continuous.quotient_lift (continuous_quot_mk.comp continuous_conjBoth) _

theorem lensConj_lensConj (n : ℕ) (m : ℤ) (e : LensSpace n m) :
    lensConj n m (lensConj n m e) = e := by
  obtain ⟨x, rfl⟩ : ∃ x, LensSpace.mk n m x = e := Quotient.exists_rep e
  rw [lensConj_mk, lensConj_mk, conjBoth_conjBoth]

/-- A fixed point of the conjugation of a lens space of odd order is the class of a point with
real coordinates. -/
theorem exists_real_of_lensConj_eq {n : ℕ} (hodd : Odd n) {m : ℤ} {e : LensSpace n m}
    (h : lensConj n m e = e) :
    ∃ x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, LensSpace.mk n m x = e ∧ conjBoth x = x := by
  obtain ⟨x, rfl⟩ : ∃ x, LensSpace.mk n m x = e := Quotient.exists_rep e
  obtain ⟨k, h₀, h₁⟩ : (lensSetoid n m).r x (conjBoth x) := Quotient.exact h.symm
  obtain ⟨l, hl⟩ := hodd
  set ζ : Circle := Circle.exp (2 * π / n)
  have hζ : ζ ^ (n : ℤ) = 1 := by
    rw [zpow_natCast]
    exact Circle.exp_two_pi_div_pow_self n
  -- a square root of the rotation
  set j : ℤ := k * (l + 1) with hj
  have hsqrt : ∀ i : ℤ, ζ ^ (i * j) = (ζ ^ (i * j))⁻¹ * ζ ^ (i * k) := by
    intro i
    rw [eq_inv_mul_iff_mul_eq, ← zpow_add,
      show i * j + i * j = i * k + (n : ℤ) * (i * k) by rw [hj, hl]; push_cast; ring,
      zpow_add, zpow_mul ζ (n : ℤ), hζ, one_zpow, mul_one]
  have hrel : (lensSetoid n m).r x (ComplexSphere.rot (ζ ^ j) (ζ ^ (m * j)) x) := ⟨j, rfl, rfl⟩
  refine ⟨ComplexSphere.rot (ζ ^ j) (ζ ^ (m * j)) x, (Quotient.sound hrel).symm, ?_⟩
  refine ComplexSphere.ext ?_ ?_
  · rw [conjBoth_zero, ComplexSphere.rot_zero, map_mul, ← Circle.coe_inv_eq_conj]
    rw [conjBoth_zero] at h₀
    rw [h₀, ← mul_assoc, ← Circle.coe_mul]
    have := hsqrt 1
    rw [one_mul, one_mul] at this
    rw [← this]
  · rw [conjBoth_one, ComplexSphere.rot_one, map_mul, ← Circle.coe_inv_eq_conj]
    rw [conjBoth_one] at h₁
    rw [h₁, ← mul_assoc, ← Circle.coe_mul, ← hsqrt]

/-- Real points of the sphere with the same class in a lens space of odd order are equal. -/
theorem eq_of_real_of_mk_eq {n : ℕ} (hn : 0 < n) (hodd : Odd n) {m : ℤ}
    (hm : IsCoprime (n : ℤ) m) {x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hx : conjBoth x = x) (hy : conjBoth y = y)
    (h : LensSpace.mk n m x = LensSpace.mk n m y) : x = y := by
  obtain ⟨k, h₀, h₁⟩ : (lensSetoid n m).r x y := Quotient.exact h
  have hζ := Circle.isPrimitiveRoot_exp_two_pi_div n hn.ne'
  set ζ : Circle := Circle.exp (2 * π / n)
  have h2 : IsCoprime (n : ℤ) 2 := by
    obtain ⟨l, hl⟩ := hodd
    exact ⟨1, -l, by rw [hl]; push_cast; ring⟩
  -- a rotation that keeps a non-zero real number real is of order two
  have key : ∀ {a b : ℂ} {i : ℤ}, conj a = a → conj b = b → a ≠ 0 →
      b = (ζ ^ i : Circle) * a → (n : ℤ) ∣ i := by
    intro a b i ha hb ha0 hab
    have h1 : ((ζ ^ (i * 2) : Circle) : ℂ) * a = a := by
      have h2 := congrArg conj hab
      rw [hb, map_mul, ha, ← Circle.coe_inv_eq_conj, hab] at h2
      rw [mul_two, zpow_add, Circle.coe_mul, mul_assoc, h2, ← mul_assoc, ← Circle.coe_mul,
        mul_inv_cancel, Circle.coe_one, one_mul]
    have h3 : ζ ^ (i * 2) = 1 := Circle.ext (by
      rw [Circle.coe_one]
      exact mul_right_cancel₀ ha0 (h1.trans (one_mul a).symm))
    exact h2.dvd_of_dvd_mul_right ((hζ.zpow_eq_one_iff_dvd _).1 h3)
  have hk : (n : ℤ) ∣ k := by
    rcases ComplexSphere.coord_ne_zero x with h0 | h1
    · exact key (congrArg
          (fun z : (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) => (z : EuclideanSpace ℂ (Fin 2)) 0)
          hx :)
        (congrArg (fun z : (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) =>
            (z : EuclideanSpace ℂ (Fin 2)) 0) hy :) h0 h₀
    · exact hm.dvd_of_dvd_mul_left
        (key (congrArg (fun z : (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) =>
            (z : EuclideanSpace ℂ (Fin 2)) 1) hx :)
          (congrArg (fun z : (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) =>
              (z : EuclideanSpace ℂ (Fin 2)) 1) hy :) h1 h₁)
  have hk1 : ∀ i : ℤ, (n : ℤ) ∣ i → ζ ^ i = 1 := fun i hi => (hζ.zpow_eq_one_iff_dvd i).2 hi
  apply ComplexSphere.ext
  · rw [h₀, hk1 k hk, Circle.coe_one, one_mul]
  · rw [h₁, hk1 _ (hk.mul_left m), Circle.coe_one, one_mul]

/-! ### The tube -/

/-- The vector of real parts of the coordinates. -/
def reVec (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : ℂ :=
  ⟨((x : EuclideanSpace ℂ (Fin 2)) 0).re, ((x : EuclideanSpace ℂ (Fin 2)) 1).re⟩

/-- The vector of imaginary parts of the coordinates. -/
def imVec (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : ℂ :=
  ⟨((x : EuclideanSpace ℂ (Fin 2)) 0).im, ((x : EuclideanSpace ℂ (Fin 2)) 1).im⟩

theorem continuous_complex_mk {α : Type*} [TopologicalSpace α] {f g : α → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun t => (⟨f t, g t⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

theorem continuous_reVec : Continuous reVec :=
  continuous_complex_mk (Complex.continuous_re.comp (continuous_coord_apply 0))
    (Complex.continuous_re.comp (continuous_coord_apply 1))

theorem continuous_imVec : Continuous imVec :=
  continuous_complex_mk (Complex.continuous_im.comp (continuous_coord_apply 0))
    (Complex.continuous_im.comp (continuous_coord_apply 1))

theorem norm_reVec_sq_add (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : ‖reVec x‖ ^ 2 + ‖imVec x‖
    ^ 2 = 1 := by
  have h := ComplexSphere.norm_sq_add x
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h ⊢
  simp only [reVec, imVec]
  linarith

theorem norm_sq_normal (c : Circle) (v : ℂ) :
    ‖((√(1 + ‖v‖ ^ 2))⁻¹ : ℝ) * (⟨(c : ℂ).re, v.re⟩ : ℂ)‖ ^ 2 +
      ‖((√(1 + ‖v‖ ^ 2))⁻¹ : ℝ) * (⟨(c : ℂ).im, v.im⟩ : ℂ)‖ ^ 2 = 1 := by
  have h : 0 < 1 + ‖v‖ ^ 2 := by positivity
  rw [norm_mul, norm_mul, mul_pow, mul_pow, ← mul_add, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, inv_pow, Real.sq_sqrt h.le, inv_mul_eq_one₀ h.ne', Complex.sq_norm, Complex.sq_norm,
    Complex.sq_norm, Complex.normSq_mk, Complex.normSq_mk]
  have hc := Circle.normSq_coe c
  rw [Complex.normSq_apply] at hc ⊢
  linarith

/-- The points of the sphere whose real parts do not both vanish are parametrised by the circle
of real points and the normal plane. -/
def normalTube : Circle × ℂ ≃ₜ {x : (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) // reVec x ≠ 0} where
  toFun q := ⟨ComplexSphere.mk (((√(1 + ‖q.2‖ ^ 2))⁻¹ : ℝ) * (⟨(q.1 : ℂ).re, q.2.re⟩ : ℂ))
      (((√(1 + ‖q.2‖ ^ 2))⁻¹ : ℝ) * (⟨(q.1 : ℂ).im, q.2.im⟩ : ℂ)) (norm_sq_normal q.1 q.2), by
    have h : (√(1 + ‖q.2‖ ^ 2))⁻¹ ≠ 0 := by positivity
    intro h0
    obtain ⟨h1, h2⟩ := Complex.ext_iff.1 h0
    simp [reVec, h] at h1 h2
    exact Circle.coe_ne_zero q.1 (Complex.ext h1 h2)⟩
  invFun x := (⟨reVec x.1 / (‖reVec x.1‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 x.2)])⟩,
    imVec x.1 / (‖reVec x.1‖ : ℂ))
  left_inv q := by
    set r := (√(1 + ‖q.2‖ ^ 2))⁻¹ with hr
    have hr0 : 0 < r := by positivity
    set y := ComplexSphere.mk ((r : ℂ) * (⟨(q.1 : ℂ).re, q.2.re⟩ : ℂ))
      ((r : ℂ) * (⟨(q.1 : ℂ).im, q.2.im⟩ : ℂ)) (norm_sq_normal q.1 q.2)
    have h1 : reVec y = r * (q.1 : ℂ) := by apply Complex.ext <;> simp [y, reVec]
    have h2 : imVec y = r * q.2 := by apply Complex.ext <;> simp [y, imVec]
    have h3 : ‖reVec y‖ = r := by
      rw [h1, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have h4 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
    refine Prod.ext (Circle.ext ?_) ?_
    · change reVec y / (‖reVec y‖ : ℂ) = _
      rw [h3, h1, mul_div_cancel_left₀ _ h4]
    · change imVec y / (‖reVec y‖ : ℂ) = _
      rw [h3, h2, mul_div_cancel_left₀ _ h4]
  right_inv x := by
    have hpos : 0 < ‖reVec x.1‖ := norm_pos_iff.2 x.2
    have h1 : (√(1 + ‖imVec x.1 / (‖reVec x.1‖ : ℂ)‖ ^ 2))⁻¹ = ‖reVec x.1‖ := by
      rw [norm_div, Complex.norm_real, norm_norm, div_pow,
        one_add_div (by positivity), norm_reVec_sq_add, Real.sqrt_div' _ (by positivity),
        Real.sqrt_one, Real.sqrt_sq hpos.le, one_div, inv_inv]
    refine Subtype.ext (ComplexSphere.ext ?_ ?_) <;>
    · simp only [ComplexSphere.mk_zero, ComplexSphere.mk_one, h1]
      have h4 : (‖reVec x.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
      apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im] <;>
        field_simp <;> simp [reVec, imVec]
  continuous_toFun := by
    have hr : Continuous fun q : Circle × ℂ => (((√(1 + ‖q.2‖ ^ 2))⁻¹ : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((Continuous.inv₀ (by fun_prop) fun q => by positivity))
    refine Continuous.subtype_mk (continuous_sphere_mk (hr.mul (continuous_complex_mk ?_ ?_))
      (hr.mul (continuous_complex_mk ?_ ?_)) _) _ <;> fun_prop
  continuous_invFun := by
    have h : ∀ x : {x : (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) // reVec x ≠ 0},
        (‖reVec x.1‖ : ℂ) ≠ 0 := fun x =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 x.2)
    have hr : Continuous fun x : {x : (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) // reVec x ≠ 0} =>
        reVec x.1 :=
      continuous_reVec.comp continuous_subtype_val
    exact (Continuous.subtype_mk (hr.div (Complex.continuous_ofReal.comp hr.norm) h) _).prodMk
      ((continuous_imVec.comp continuous_subtype_val).div
        (Complex.continuous_ofReal.comp hr.norm) h)

theorem conjBoth_normalTube (q : Circle × ℂ) :
    conjBoth (normalTube q).1 = (normalTube (q.1, -q.2)).1 := by
  apply ComplexSphere.ext <;> apply Complex.ext <;> simp [normalTube]

theorem exists_normalTube_eq {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1} (hx : conjBoth x = x) :
    ∃ c : Circle, (normalTube (c, 0)).1 = x := by
  have him : imVec x = 0 := by
    have h0 := congrArg (fun z : (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) =>
        (z : EuclideanSpace ℂ (Fin 2)) 0) hx
    have h1 := congrArg (fun z : (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) =>
        (z : EuclideanSpace ℂ (Fin 2)) 1) hx
    simp only [conjBoth_zero, conjBoth_one] at h0 h1
    exact Complex.ext (Complex.conj_eq_iff_im.1 h0 :) (Complex.conj_eq_iff_im.1 h1 :)
  have hre : reVec x ≠ 0 := by
    intro h
    have := norm_reVec_sq_add x
    rw [him, h] at this
    simp at this
  refine ⟨(normalTube.symm ⟨x, hre⟩).1, ?_⟩
  have h0 : (normalTube.symm ⟨x, hre⟩).2 = 0 := by
    change imVec x / _ = 0
    rw [him, zero_div]
  have hp : ((normalTube.symm ⟨x, hre⟩).1, (0 : ℂ)) = normalTube.symm ⟨x, hre⟩ :=
    Prod.ext rfl h0.symm
  rw [hp, Homeomorph.apply_symm_apply]

/-- The conjugation of a lens space of odd order is a half turn of a tube around its fixed
points. -/
theorem exists_lensTube {n : ℕ} (hn : 0 < n) (hodd : Odd n) {m : ℤ} (hm : IsCoprime (n : ℤ) m) :
    ∃ Φ : Circle × ℂ → LensSpace n m, IsOpenEmbedding Φ ∧
      (∀ q, lensConj n m (Φ q) = Φ (q.1, -q.2)) ∧ ∀ e, lensConj n m e = e → e ∈ range Φ := by
  have hfib : ∀ x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, LensSpace.mk n m x = LensSpace.mk n
      m y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 =
          (Circle.exp (2 * π / n) ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (Circle.exp (2 * π / n) ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1 :=
    fun x y => Quotient.eq (r := lensSetoid n m)
  have hq : IsQuotientMap (LensSpace.mk n m) := isQuotientMap_quotient_mk'
  have : T2Space (LensSpace n m) :=
    ComplexSphere.t2Space_of_cyclic hq (Circle.exp_two_pi_div_pow_self n) hn hfib
  have hloc := (ComplexSphere.isCoveringMap_of_cyclic hq
    (Circle.isPrimitiveRoot_exp_two_pi_div n hn.ne') hn hm hfib).isLocalHomeomorph
  set N : Circle × ℂ → sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := fun q => (normalTube q).1
  have hN : IsOpenEmbedding N :=
    (isOpen_ne.preimage continuous_reVec).isOpenEmbedding_subtypeVal.comp
      normalTube.isOpenEmbedding
  set K : Set (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) := range fun c : Circle => N (c, 0)
  have hreal : ∀ c : Circle, conjBoth (N (c, 0)) = N (c, 0) := fun c => by
    simp only [N, conjBoth_normalTube, neg_zero]
  obtain ⟨U, hU, hinj⟩ : ∃ U ∈ 𝓝ˢ K, InjOn (LensSpace.mk n m) U := by
    refine InjOn.exists_mem_nhdsSet ?_ (isCompact_range (hN.continuous.comp (by fun_prop)))
      (fun x _ => hq.continuous.continuousAt) fun x _ => ?_
    · rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩ h
      exact eq_of_real_of_mk_eq hn hodd hm (hreal c) (hreal c') h
    · obtain ⟨e, he, heq⟩ := hloc x
      exact ⟨e.source, e.open_source.mem_nhds he, heq ▸ e.injOn⟩
  obtain ⟨V, hVo, hKV, hVU⟩ := mem_nhdsSet_iff_exists.1 hU
  -- a tube inside
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_range (f := fun c : Circle => (c, (0 : ℂ)))
    (by fun_prop)).exists_thickening_subset_open (hVo.preimage hN.continuous)
    (range_subset_iff.2 fun c => hKV ⟨c, rfl⟩)
  set S : ℂ → ℂ := fun z => (δ : ℂ) * (Homeomorph.unitBall z : ℂ) with hS
  have hSo : IsOpenEmbedding S :=
    (Homeomorph.mulLeft₀ (δ : ℂ) (Complex.ofReal_ne_zero.2 hδ.ne')).isOpenEmbedding.comp
      (isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding)
  have hSneg : ∀ z, S (-z) = -S z := fun z => by
    simp only [hS, Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply,
      norm_neg, smul_neg, mul_neg]
  set T : Circle × ℂ → sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := fun q => N (q.1, S q.2)
  have hT : IsOpenEmbedding T := hN.comp ((IsOpenEmbedding.id).prodMap hSo)
  have hTU : ∀ q, T q ∈ U := fun q => hVU <| hsub <| Metric.mem_thickening_iff.2
    ⟨(q.1, 0), mem_range_self _, by
      have h1 := mem_ball_zero_iff.1 (Homeomorph.unitBall q.2).2
      rw [Prod.dist_eq, dist_self, dist_zero_right]
      refine max_lt hδ ?_
      rw [hS, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      nlinarith⟩
  refine ⟨LensSpace.mk n m ∘ T, IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hq.continuous.comp hT.continuous) (fun q q' h => hT.injective (hinj (hTU q) (hTU q') h))
    (hloc.isOpenMap.comp hT.isOpenMap), fun q => ?_, fun e he => ?_⟩
  · simp only [comp_apply, lensConj_mk, T, N, conjBoth_normalTube, hSneg]
  · obtain ⟨x, rfl, hx⟩ := exists_real_of_lensConj_eq hodd he
    obtain ⟨c, rfl⟩ := exists_normalTube_eq hx
    exact ⟨(c, 0), by simp [T, N, hS, Homeomorph.coe_unitBall_apply_zero]⟩

end Knot.TwoBridgeCover
