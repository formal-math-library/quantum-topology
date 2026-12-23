import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertHandle.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertHandle.Domains
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertHandle.Folding
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertHandle.Tubes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Folding the two sides of the handle

The reflections in the two axes of the plane and in the diameter of the circle fold the complement
of the ellipses onto the quadrant domain without the quarters; likewise the torus times the circle
folds onto the square domain.

## Main definitions

* `Canon.SeifertHandle.planeFolding`, `Canon.SeifertHandle.productFolding`: the two foldings.
-/

noncomputable section

open Set

namespace Canon.SeifertHandle

/-- A number with a sign. -/
def signed (b : Bool) (x : ℝ) : ℝ := if b then -x else x

theorem abs_signed (b : Bool) (x : ℝ) : |signed b x| = |x| := by cases b <;> simp [signed]

theorem signed_eq_iff {b c : Bool} {x : ℝ} : signed b x = signed c x ↔ b = c ∨ x = 0 := by
  cases b <;> cases c <;> simp [signed] <;> constructor <;> intro h <;> linarith

theorem signed_abs {b : Bool} {x : ℝ} (h : if b then x ≤ 0 else 0 ≤ x) : signed b |x| = x := by
  cases b
  · exact abs_of_nonneg h
  · show -|x| = x
    rw [abs_of_nonpos (by simpa using h), neg_neg]

/-- The angle of a point of the circle, from `0` to `1`, forgetting the side. -/
def halfAngle (ζ : Circle) : ℝ := Real.arccos (ζ : ℂ).re / Real.pi

/-- The point of the circle with a given angle on a given side. -/
def arcPoint (b : Bool) (φ : ℝ) : Circle := Circle.exp (signed b (Real.pi * φ))

theorem continuous_signed (b : Bool) : Continuous (signed b) := by
  cases b
  · exact continuous_id
  · exact continuous_neg

theorem continuous_arcPoint (b : Bool) : Continuous (arcPoint b) :=
  Circle.exp.continuous.comp ((continuous_signed b).comp (continuous_const.mul continuous_id))

theorem inv_exp_pi : (Circle.exp Real.pi)⁻¹ = Circle.exp Real.pi := by
  rw [← Circle.exp_neg, Circle.exp_eq_exp]
  exact ⟨-1, by push_cast; ring⟩

theorem halfAngle_mem (ζ : Circle) : halfAngle ζ ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩

theorem re_sq_add_im_sq (ζ : Circle) : (ζ : ℂ).re ^ 2 + (ζ : ℂ).im ^ 2 = 1 := by
  rw [← Circle.normSq_coe ζ, Complex.normSq_apply]; ring

theorem halfAngle_exp {t : ℝ} (h : |t| ≤ Real.pi) : halfAngle (Circle.exp t) = |t| / Real.pi := by
  rw [halfAngle, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  rw [← Real.cos_abs, Real.arccos_cos (abs_nonneg t) h]

theorem halfAngle_arcPoint (b : Bool) {φ : ℝ} (h : φ ∈ Icc (0 : ℝ) 1) :
    halfAngle (arcPoint b φ) = φ := by
  have hp := Real.pi_pos
  rw [arcPoint,
    halfAngle_exp (by rw [abs_signed, abs_of_nonneg (mul_nonneg hp.le h.1)]; nlinarith [h.2]),
    abs_signed, abs_of_nonneg (mul_nonneg hp.le h.1)]
  field_simp

theorem arcPoint_halfAngle {b : Bool} {ζ : Circle}
    (h : if b then (ζ : ℂ).im ≤ 0 else 0 ≤ (ζ : ℂ).im) : arcPoint b (halfAngle ζ) = ζ := by
  obtain ⟨h0, h1⟩ := abs_le.1 ((Complex.abs_re_le_norm _).trans (Circle.norm_coe ζ).le)
  have e : Real.pi * halfAngle ζ = Real.arccos (ζ : ℂ).re := by
    rw [halfAngle, mul_div_cancel₀ _ Real.pi_pos.ne']
  have hs : √(1 - (ζ : ℂ).re ^ 2) = |(ζ : ℂ).im| := by
    rw [← re_sq_add_im_sq ζ, add_sub_cancel_left, Real.sqrt_sq_eq_abs]
  refine Circle.ext ?_
  rw [arcPoint, e, Circle.coe_exp]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re]
    cases b <;> simp [signed, Real.cos_arccos h0 h1]
  · rw [Complex.exp_ofReal_mul_I_im]
    cases b
    · simp only [signed, Bool.false_eq_true, if_false] at h ⊢
      rw [Real.sin_arccos, hs, abs_of_nonneg h]
    · simp only [signed, if_true] at h ⊢
      rw [Real.sin_neg, Real.sin_arccos, hs, abs_of_nonpos h, neg_neg]

theorem arcPoint_eq_iff {b c : Bool} {φ : ℝ} (h : φ ∈ Icc (0 : ℝ) 1) :
    arcPoint b φ = arcPoint c φ ↔ b = c ∨ φ = 0 ∨ φ = 1 := by
  constructor
  · intro he
    by_contra hc
    rw [not_or, not_or] at hc
    have hs : 0 < Real.sin (Real.pi * φ) := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos (lt_of_le_of_ne h.1 (Ne.symm hc.2.1)))
      (mul_lt_of_lt_one_right Real.pi_pos (lt_of_le_of_ne h.2 hc.2.2))
    have := congrArg (fun z : Circle => (z : ℂ).im) he
    simp only [arcPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at this
    cases b <;> cases c <;> simp [signed] at this hc <;> linarith
  · rintro (rfl | rfl | rfl)
    · rfl
    · simp [arcPoint, signed]
    · cases b <;> cases c <;> simp [arcPoint, signed, inv_exp_pi]

theorem halfAngle_exp_pi_mul_inv (ζ : Circle) :
    halfAngle (Circle.exp Real.pi * ζ⁻¹) = 1 - halfAngle ζ := by
  have e : ((Circle.exp Real.pi * ζ⁻¹ : Circle) : ℂ).re = -(ζ : ℂ).re := by
    rw [Circle.coe_mul, Circle.coe_inv_eq_conj, Circle.coe_exp, Complex.exp_pi_mul_I]
    simp
  rw [halfAngle, halfAngle, e, Real.arccos_neg, sub_div, div_self Real.pi_pos.ne']

theorem exp_pi_mul_arcPoint_inv (b : Bool) (φ : ℝ) :
    Circle.exp Real.pi * (arcPoint b φ)⁻¹ = arcPoint b (1 - φ) := by
  rw [arcPoint, arcPoint, ← Circle.exp_neg, ← Circle.exp_add]
  cases b
  · simp only [signed, Bool.false_eq_true, if_false]; ring_nf
  · rw [Circle.exp_eq_exp]
    exact ⟨1, by simp only [signed, if_true]; push_cast; ring⟩

/-- The folding of the plane times the circle onto the quadrant times the interval. -/
def foldPlane (x : ℂ × Circle) : ℝ × ℝ × ℝ := (|x.1.re|, |x.1.im|, halfAngle x.2)

/-- The sheets over the quadrant domain. -/
def planeSheet (σ : Fin 3 → Bool) (k : ℝ × ℝ × ℝ) : ℂ × Circle :=
  (⟨signed (σ 0) k.1, signed (σ 1) k.2.1⟩, arcPoint (σ 2) k.2.2)

theorem foldPlane_mem (x : ℂ × Circle) : foldPlane x ∈ box :=
  ⟨abs_nonneg _, abs_nonneg _, halfAngle_mem _⟩

theorem foldPlane_planeSheet (σ : Fin 3 → Bool) {k : ℝ × ℝ × ℝ} (hk : k ∈ box) :
    foldPlane (planeSheet σ k) = k := by
  simp only [foldPlane, planeSheet, abs_signed, abs_of_nonneg hk.1, abs_of_nonneg hk.2.1,
    halfAngle_arcPoint _ hk.2.2]

theorem planeSheet_foldPlane {σ : Fin 3 → Bool} {x : ℂ × Circle}
    (h0 : if σ 0 then x.1.re ≤ 0 else 0 ≤ x.1.re) (h1 : if σ 1 then x.1.im ≤ 0 else 0 ≤ x.1.im)
    (h2 : if σ 2 then (x.2 : ℂ).im ≤ 0 else 0 ≤ (x.2 : ℂ).im) :
    planeSheet σ (foldPlane x) = x := by
  simp only [planeSheet, foldPlane, signed_abs h0, signed_abs h1, arcPoint_halfAngle h2]

theorem exists_signs (a b c : ℝ) : ∃ σ : Fin 3 → Bool, (if σ 0 then a ≤ 0 else 0 ≤ a) ∧
    (if σ 1 then b ≤ 0 else 0 ≤ b) ∧ (if σ 2 then c ≤ 0 else 0 ≤ c) := by
  have h : ∀ x : ℝ, if decide (x < 0) then x ≤ 0 else 0 ≤ x := fun x => by
    rcases lt_or_ge x 0 with h | h
    · simp [h, h.le]
    · simp [h.not_gt, h]
  exact ⟨![decide (a < 0), decide (b < 0), decide (c < 0)], h a, h b, h c⟩

theorem planeSheet_eq_iff (σ τ : Fin 3 → Bool) {k : ℝ × ℝ × ℝ} (hk : k ∈ box) :
    planeSheet σ k = planeSheet τ k ↔ ∀ i, σ i = τ i ∨ k ∈ boxWall i := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one, planeSheet, planeSheet,
    Prod.mk.injEq, Complex.ext_iff, signed_eq_iff, signed_eq_iff, arcPoint_eq_iff hk.2.2, and_assoc]
  exact Iff.rfl

theorem foldPlane_exchange (x : ℂ × Circle) :
    foldPlane (exchange x) = boxExchange (foldPlane x) := by
  simp only [foldPlane, exchange, boxExchange, halfAngle_exp_pi_mul_inv]

theorem exchange_planeSheet (σ : Fin 3 → Bool) (k : ℝ × ℝ × ℝ) :
    exchange (planeSheet σ k) = planeSheet (σ ∘ exchangeWall) (boxExchange k) := by
  simp [exchange, planeSheet, boxExchange, exchangeWall, exp_pi_mul_arcPoint_inv]

theorem mem_range_firstCurve_iff (x : ℂ × Circle) :
    x ∈ range (curve 0) ↔ foldPlane x ∈ firstArc := by
  constructor
  · rintro ⟨z, rfl⟩
    have hz := re_sq_add_im_sq z
    have hz' : |(z : ℂ).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (Circle.norm_coe z).le
    have e : foldPlane (curve 0 z) = (|(z : ℂ).re|, 0, 3 / 4 * |(z : ℂ).im|) := by
      have hp := Real.pi_pos
      simp only [curve, tube, Matrix.cons_val_zero, firstTube, foldPlane, Complex.zero_re,
        Complex.zero_im, abs_zero, add_zero, one_mul]
      rw [halfAngle_exp
          (by rw [abs_mul, abs_of_pos (by linarith)]; nlinarith [abs_nonneg (z : ℂ).im]),
        abs_mul, abs_of_pos (by linarith : 0 < 3 * Real.pi / 4)]
      field_simp
    rw [e]
    refine ⟨rfl, ?_⟩
    show √(|(z : ℂ).re| ^ 2 + (4 * (3 / 4 * |(z : ℂ).im|) / 3) ^ 2) = 1
    rw [Real.sqrt_eq_one, sq_abs, show 4 * (3 / 4 * |(z : ℂ).im|) / 3 = |(z : ℂ).im| by ring,
      sq_abs, hz]
  · rintro ⟨hv, hN⟩
    obtain ⟨σ, h0, h1, h2⟩ := exists_signs x.1.re x.1.im (x.2 : ℂ).im
    set φ := halfAngle x.2
    have hsq := ellipseSize_sq (foldPlane x).1 (foldPlane x).2.2
    rw [hN, one_pow] at hsq
    set c : ℂ := ⟨x.1.re, 4 * signed (σ 2) φ / 3⟩
    have hc : Complex.normSq c = 1 := by
      have hs : signed (σ 2) φ * signed (σ 2) φ = φ * φ := by cases σ 2 <;> simp [signed]
      rw [Complex.normSq_mk]
      have : |x.1.re| * |x.1.re| = x.1.re * x.1.re := abs_mul_abs_self _
      show x.1.re * x.1.re + 4 * signed (σ 2) φ / 3 * (4 * signed (σ 2) φ / 3) = 1
      simp only [foldPlane] at hsq
      nlinarith
    have hmem : c ∈ Submonoid.unitSphere ℂ := by
      refine mem_sphere_zero_iff_norm.2 ?_
      rw [← Real.sqrt_sq (norm_nonneg c), ← Complex.normSq_eq_norm_sq, hc, Real.sqrt_one]
    refine ⟨⟨c, hmem⟩, ?_⟩
    simp only [curve, tube, Matrix.cons_val_zero, firstTube, Complex.zero_re, Complex.zero_im,
      add_zero, one_mul]
    refine Prod.ext (Complex.ext rfl (abs_eq_zero.1 hv).symm) ?_
    show Circle.exp (3 * Real.pi / 4 * (4 * signed (σ 2) φ / 3)) = x.2
    conv_rhs => rw [← arcPoint_halfAngle h2]
    rw [arcPoint]
    congr 1
    cases σ 2 <;> simp [signed] <;> ring

theorem mem_curves_iff (x : ℂ × Circle) :
    x ∈ curves ↔ foldPlane x ∈ firstArc ∪ secondArc := by
  rw [curves, mem_iUnion, Fin.exists_fin_two, mem_union, mem_range_firstCurve_iff]
  refine or_congr_right ?_
  rw [secondArc, mem_preimage, ← foldPlane_exchange, ← mem_range_firstCurve_iff]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, by simp [curve, tube, exchange_exchange]⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, by simp [curve, tube] at hz ⊢; rw [hz, exchange_exchange]⟩

/-- The folding of the complement of the ellipses. -/
def planeFolding : SignFolding (Fin 3) ↥curvesᶜ ↥sourceDomain where
  fold x := ⟨foldPlane x, foldPlane_mem x, fun h => x.2 ((mem_curves_iff x).2 h)⟩
  sheet σ k := ⟨planeSheet σ k, fun h => k.2.2 (by
    have := (mem_curves_iff _).1 h
    rwa [foldPlane_planeSheet σ k.2.1] at this)⟩
  wall i := {k | (k : ℝ × ℝ × ℝ) ∈ boxWall i}
  continuous_fold := by
    refine Continuous.subtype_mk ?_ _
    unfold foldPlane halfAngle
    fun_prop
  continuous_sheet σ := by
    refine Continuous.subtype_mk ?_ _
    exact ((Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk
      ((continuous_signed (σ 0)).comp (by fun_prop))
      ((continuous_signed (σ 1)).comp (by fun_prop))))
      ).prodMk ((continuous_arcPoint (σ 2)).comp (by fun_prop))
  fold_sheet σ k := Subtype.ext (foldPlane_planeSheet σ k.2.1)
  exists_sheet x := by
    obtain ⟨σ, h0, h1, h2⟩ := exists_signs x.1.1.re x.1.1.im (x.1.2 : ℂ).im
    exact ⟨σ, Subtype.ext (planeSheet_foldPlane h0 h1 h2)⟩
  sheet_eq_iff σ τ k := by
    rw [Subtype.ext_iff]
    exact planeSheet_eq_iff σ τ k.2.1

/-- The folding of the product onto the square domain. -/
def foldProduct (p : Product) : ℝ × ℝ × ℝ :=
  (halfAngle p.1.1.1, halfAngle p.1.1.2, halfAngle p.2)

theorem halfAngle_eq_zero {ζ : Circle} (h : halfAngle ζ = 0) : ζ = 1 := by
  obtain ⟨σ, -, -, h2⟩ := exists_signs 0 0 (ζ : ℂ).im
  rw [← arcPoint_halfAngle h2, h]
  simp [arcPoint, signed]

theorem foldProduct_mem (p : Product) : foldProduct p ∈ squareBox := by
  refine ⟨halfAngle_mem _, halfAngle_mem _, ?_, halfAngle_mem _⟩
  by_contra h
  obtain ⟨h1, h2⟩ := max_le_iff.1 (not_lt.1 h)
  exact p.1.2 (Prod.ext (halfAngle_eq_zero (le_antisymm h1 (halfAngle_mem _).1))
    (halfAngle_eq_zero (le_antisymm h2 (halfAngle_mem _).1)))

theorem arcPoint_pair_ne_one {σ : Fin 3 → Bool} {k : ℝ × ℝ × ℝ} (hk : k ∈ squareBox) :
    (arcPoint (σ 0) k.1, arcPoint (σ 1) k.2.1) ≠ (1 : Circle × Circle) := by
  intro h
  have h0 : ∀ (b : Bool) (a : ℝ), a ∈ Icc (0 : ℝ) 1 → arcPoint b a = 1 → a = 0 := by
    intro b a ha e
    rw [← halfAngle_arcPoint b ha, e, halfAngle]
    simp
  obtain ⟨ha, hb, hpos, -⟩ := hk
  rw [h0 _ _ ha (congrArg Prod.fst h), h0 _ _ hb (congrArg Prod.snd h), max_self] at hpos
  exact lt_irrefl _ hpos

/-- The sheets over the square domain. -/
def productSheet (σ : Fin 3 → Bool) (k : ↥squareBox) : Product :=
  (⟨(arcPoint (σ 0) (k : ℝ × ℝ × ℝ).1, arcPoint (σ 1) (k : ℝ × ℝ × ℝ).2.1),
    arcPoint_pair_ne_one k.2⟩, arcPoint (σ 2) (k : ℝ × ℝ × ℝ).2.2)

theorem foldProduct_productSheet (σ : Fin 3 → Bool) (k : ↥squareBox) :
    foldProduct (productSheet σ k) = k := by
  simp only [foldProduct, productSheet, halfAngle_arcPoint _ k.2.1, halfAngle_arcPoint _ k.2.2.1,
    halfAngle_arcPoint _ k.2.2.2.2]

theorem productSheet_foldProduct {σ : Fin 3 → Bool} {p : Product}
    (h0 : if σ 0 then (p.1.1.1 : ℂ).im ≤ 0 else 0 ≤ (p.1.1.1 : ℂ).im)
    (h1 : if σ 1 then (p.1.1.2 : ℂ).im ≤ 0 else 0 ≤ (p.1.1.2 : ℂ).im)
    (h2 : if σ 2 then (p.2 : ℂ).im ≤ 0 else 0 ≤ (p.2 : ℂ).im) :
    productSheet σ ⟨foldProduct p, foldProduct_mem p⟩ = p := by
  refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_ <;>
    simp only [productSheet, foldProduct, arcPoint_halfAngle h0, arcPoint_halfAngle h1,
      arcPoint_halfAngle h2]

theorem productSheet_eq_iff (σ τ : Fin 3 → Bool) (k : ↥squareBox) :
    productSheet σ k = productSheet τ k ↔
      ∀ i, σ i = τ i ∨ (k : ℝ × ℝ × ℝ) ∈ squareWall i := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one, productSheet, productSheet,
    Prod.mk.injEq, Subtype.mk.injEq, Prod.mk.injEq, arcPoint_eq_iff k.2.1,
    arcPoint_eq_iff k.2.2.1, arcPoint_eq_iff k.2.2.2.2, and_assoc]
  exact Iff.rfl

/-- The exchange of the two cores in the square domain. -/
theorem squareBox_exchange_mem {k : ℝ × ℝ × ℝ} (hk : k ∈ squareBox) :
    boxExchange k ∈ squareBox :=
  ⟨hk.2.1, hk.1, show 0 < max k.2.1 k.1 by rw [max_comm]; exact hk.2.2.1,
    show 0 ≤ 1 - k.2.2 by linarith [hk.2.2.2.2], show 1 - k.2.2 ≤ 1 by linarith [hk.2.2.2.1]⟩

theorem exchangeProduct_productSheet (σ : Fin 3 → Bool) (k : ↥squareBox) :
    exchangeProduct (productSheet σ k) =
      productSheet (σ ∘ exchangeWall) ⟨boxExchange k, squareBox_exchange_mem k.2⟩ := by
  simp [exchangeProduct, productSheet, boxExchange, exchangeWall, exp_pi_mul_arcPoint_inv]

theorem mem_range_firstCore_iff (p : Product) :
    p ∈ range (core 0) ↔ (foldProduct p).1 = 1 ∧ (foldProduct p).2.2 = 0 := by
  have hpi : halfAngle (Circle.exp Real.pi) = 1 := by
    rw [halfAngle_exp (by rw [abs_of_pos Real.pi_pos]), abs_of_pos Real.pi_pos,
      div_self Real.pi_pos.ne']
  have h1 : halfAngle (1 : Circle) = 0 := by simp [halfAngle]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨hpi, h1⟩
  · rintro ⟨ha, hc⟩
    obtain ⟨σ, h0, -, -⟩ := exists_signs (p.1.1.1 : ℂ).im 0 0
    refine ⟨p.1.1.2, ?_⟩
    have e : p.1.1.1 = Circle.exp Real.pi := by
      rw [← arcPoint_halfAngle h0, show halfAngle p.1.1.1 = 1 from ha]
      cases σ 0 <;> simp [arcPoint, signed, inv_exp_pi]
    refine Prod.ext (Subtype.ext (Prod.ext ?_ rfl)) ?_
    · exact e.symm
    · exact (halfAngle_eq_zero hc).symm

theorem exchangeProduct_exchangeProduct (p : Product) :
    exchangeProduct (exchangeProduct p) = p := by
  simp [exchangeProduct, mul_inv_rev]

theorem mem_cores_iff (p : Product) : p ∈ cores ↔ foldProduct p ∈ coreEdges := by
  have hfold : foldProduct (exchangeProduct p) = boxExchange (foldProduct p) := by
    simp [foldProduct, exchangeProduct, boxExchange, halfAngle_exp_pi_mul_inv]
  rw [cores, mem_iUnion, Fin.exists_fin_two, mem_range_firstCore_iff]
  refine or_congr_right ?_
  have : p ∈ range (core 1) ↔ exchangeProduct p ∈ range (core 0) := by
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, by simp [core, exchangeProduct_exchangeProduct]⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, by simp [core] at hz ⊢; rw [hz, exchangeProduct_exchangeProduct]⟩
  rw [this, mem_range_firstCore_iff, hfold]
  simp only [boxExchange, sub_eq_zero, eq_comm (a := (1 : ℝ))]

/-- The folding of the complement of the cores. -/
def productFolding : SignFolding (Fin 3) ↥coresᶜ ↥targetDomain where
  fold p := ⟨foldProduct p, foldProduct_mem p, fun h => p.2 ((mem_cores_iff p).2 h)⟩
  sheet σ k := ⟨productSheet σ ⟨k, k.2.1⟩, fun h => k.2.2 (by
    have := (mem_cores_iff _).1 h
    rwa [foldProduct_productSheet] at this)⟩
  wall i := {k | (k : ℝ × ℝ × ℝ) ∈ squareWall i}
  continuous_fold := by
    refine Continuous.subtype_mk ?_ _
    unfold foldProduct halfAngle
    fun_prop
  continuous_sheet σ := by
    refine Continuous.subtype_mk ?_ _
    exact (((continuous_arcPoint (σ 0)).comp (by fun_prop)).prodMk
      ((continuous_arcPoint (σ 1)).comp (by fun_prop))).subtype_mk _ |>.prodMk
        ((continuous_arcPoint (σ 2)).comp (by fun_prop))
  fold_sheet σ k := Subtype.ext (foldProduct_productSheet σ ⟨k, k.2.1⟩)
  exists_sheet p := by
    obtain ⟨σ, h0, h1, h2⟩ :=
      exists_signs (p.1.1.1.1 : ℂ).im (p.1.1.1.2 : ℂ).im (p.1.2 : ℂ).im
    exact ⟨σ, Subtype.ext (productSheet_foldProduct h0 h1 h2)⟩
  sheet_eq_iff σ τ k := by
    rw [Subtype.ext_iff]
    exact productSheet_eq_iff σ τ ⟨k, k.2.1⟩

/-- The homeomorphism of the complements. -/
def exteriorHomeomorph : ↥curvesᶜ ≃ₜ ↥coresᶜ :=
  planeFolding.unfold productFolding domainHomeomorph fun i k =>
    domainHomeomorph_mem_wall_iff k i

theorem exteriorHomeomorph_sheet (σ : Fin 3 → Bool) (k : ↥sourceDomain) :
    exteriorHomeomorph (planeFolding.sheet σ k) = productFolding.sheet σ (domainHomeomorph k) :=
  planeFolding.unfold_sheet productFolding domainHomeomorph
    (fun i k => domainHomeomorph_mem_wall_iff k i) σ k

end Canon.SeifertHandle

end
