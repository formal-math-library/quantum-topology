import Canon.Lemmas.StatementNotions.WebsterWilliamson.LineSpace
import Canon.Lemmas.StatementNotions.WebsterWilliamson.VectorTensor

/-!
# Homotopies between families of lines

Two families of lines are homotopic if an isometry between them depends continuously on the
parameter. For example, the tensor product of a line with a fixed line is homotopic to the line.
-/

open scoped lp InnerProductSpace unitInterval
open InnerProductSpace

noncomputable section

namespace WebsterWilliamson

namespace UnitVector

/-- The unit vector in the direction of a vector. -/
def normalize {v : ℓ²(ℕ, ℂ)} (hv : v ≠ 0) : UnitVector :=
  ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]⟩

/-- The direction of a vector depends continuously on it. -/
theorem continuous_normalize {Y : Type*} [TopologicalSpace Y] {v : Y → ℓ²(ℕ, ℂ)} (hv : Continuous v)
    (h : ∀ y, v y ≠ 0) : Continuous fun y ↦ normalize (h y) :=
  ((Complex.continuous_ofReal.comp (hv.norm.inv₀ fun y ↦ norm_ne_zero_iff.2 (h y))).smul
    hv).subtype_mk _

/-- The direction of a unit vector is the vector itself. -/
theorem normalize_eq {v : ℓ²(ℕ, ℂ)} (hv : v ≠ 0) {u : UnitVector} (h : v = u.1) :
    normalize hv = u :=
  Subtype.ext (by subst h; simp [normalize, u.2])

/-- The direction of a multiple of a vector. -/
theorem normalize_smul {v v' : ℓ²(ℕ, ℂ)} (hv : v ≠ 0) (hv' : v' ≠ 0) {c : Circle}
    (h : v' = (c : ℂ) • v) : normalize hv' = c • normalize hv :=
  Subtype.ext (by
    rw [coe_smul]
    simp only [normalize, h, norm_smul, Circle.norm_coe, one_mul]
    exact smul_comm _ _ _)

/-- The tensor product of two unit vectors. -/
def tensor : C(UnitVector × UnitVector, UnitVector) where
  toFun u := ⟨WebsterWilliamson.tensor u.1.1 u.2.1,
    (norm_tensor ..).trans ((congrArg₂ _ u.1.2 u.2.2).trans (mul_one 1))⟩
  continuous_toFun := (continuous_tensor.comp ((continuous_val.comp continuous_fst).prodMk
    (continuous_val.comp continuous_snd))).subtype_mk _

/-- The tensor product is homogeneous in both factors. -/
theorem tensor_smul (c d : Circle) (u v : UnitVector) :
    tensor (c • u, d • v) = (c * d) • tensor (u, v) :=
  Subtype.ext (by
    rw [coe_smul, Circle.coe_mul]
    exact WebsterWilliamson.tensor_smul c d u.1 v.1)

/-- A vector of the standard basis. -/
def single (a : ℕ) : UnitVector := ⟨lp.single 2 a (1 : ℂ), by simp⟩

end UnitVector

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {q : Y → X}

/-- A family of lines can be given by unit vectors on a covering space. -/
theorem exists_lineMap (hq : IsOpenQuotientMap q) (w : C(Y, UnitVector))
    (h : ∀ y y', q y = q y' → ∃ c : Circle, w y' = c • w y) :
    ∃ f : C(X, Line), ∀ y, f (q y) = (w y).line := by
  have hf : Function.FactorsThrough (UnitVector.line.comp w) q := fun y y' hy ↦ by
    obtain ⟨c, hc⟩ := h y y' hy
    change (w y).line = (w y').line
    rw [hc, UnitVector.line_smul]
  exact ⟨hq.isQuotientMap.lift (f := ⟨_, hq.continuous⟩) _ hf, fun y ↦
    DFunLike.congr_fun (hq.isQuotientMap.lift_comp (f := ⟨_, hq.continuous⟩) _ hf) y⟩

/-- Two families of lines are homotopic if segments between their unit vectors do not pass through
the origin. -/
theorem homotopic_of_segment (hq : IsOpenQuotientMap q) {f g : C(X, Line)} {u v : C(Y, UnitVector)}
    (hu : ∀ y, f (q y) = (u y).line) (hv : ∀ y, g (q y) = (v y).line)
    (h : ∀ y y', q y = q y' → ∃ c : Circle, u y' = c • u y ∧ v y' = c • v y)
    (h₀ : ∀ (t : I) (y : Y), ((1 - t : ℝ) : ℂ) • (u y).1 + ((t : ℝ) : ℂ) • (v y).1 ≠ 0) :
    f.Homotopic g := by
  let s (z : I × Y) : ℓ²(ℕ, ℂ) := ((1 - z.1 : ℝ) : ℂ) • (u z.2).1 + ((z.1 : ℝ) : ℂ) • (v z.2).1
  have hs : Continuous s := by
    have hu' : Continuous fun z : I × Y ↦ (u z.2).1 :=
      UnitVector.continuous_val.comp (u.continuous.comp continuous_snd)
    have hv' : Continuous fun z : I × Y ↦ (v z.2).1 :=
      UnitVector.continuous_val.comp (v.continuous.comp continuous_snd)
    fun_prop
  obtain ⟨F, hF⟩ := exists_lineMap ((IsOpenQuotientMap.id (X := I)).prodMap hq)
    ⟨_, UnitVector.continuous_normalize hs fun z ↦ h₀ z.1 z.2⟩ fun z z' hz ↦ by
      obtain ⟨t, y⟩ := z
      obtain ⟨t', y'⟩ := z'
      obtain ⟨rfl : t = t', hy⟩ := Prod.mk.inj hz
      obtain ⟨c, hc, hc'⟩ := h y y' hy
      refine ⟨c, UnitVector.normalize_smul (h₀ t y) (h₀ t y') ?_⟩
      rw [hc, hc', UnitVector.coe_smul, UnitVector.coe_smul, smul_add, smul_comm (c : ℂ),
        smul_comm (c : ℂ)]
  have hs₀ (y : Y) : s (0, y) = (u y).1 := by
    change ((1 - (0 : ℝ) : ℝ) : ℂ) • (u y).1 + ((0 : ℝ) : ℂ) • (v y).1 = _
    rw [sub_zero, Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, add_zero]
  have hs₁ (y : Y) : s (1, y) = (v y).1 := by
    change ((1 - (1 : ℝ) : ℝ) : ℂ) • (u y).1 + ((1 : ℝ) : ℂ) • (v y).1 = _
    rw [sub_self, Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, zero_add]
  refine ⟨⟨F, fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · obtain ⟨y, rfl⟩ := hq.surjective x
    exact (hF (0, y)).trans ((congrArg _ (UnitVector.normalize_eq (h₀ 0 y) (hs₀ y))).trans
      (hu y).symm)
  · obtain ⟨y, rfl⟩ := hq.surjective x
    exact (hF (1, y)).trans ((congrArg _ (UnitVector.normalize_eq (h₀ 1 y) (hs₁ y))).trans
      (hv y).symm)

/-- **Isometric families of lines are homotopic.** -/
theorem homotopic_of_isometry (hq : IsOpenQuotientMap q) {f g : C(X, Line)} {u v : C(Y, UnitVector)}
    (hu : ∀ y, f (q y) = (u y).line) (hv : ∀ y, g (q y) = (v y).line)
    (h : ∀ y y', q y = q y' → ∃ c : Circle, u y' = c • u y ∧ v y' = c • v y) :
    f.Homotopic g := by
  let T (a : ℕ) (u : C(Y, UnitVector)) : C(Y, UnitVector) :=
    UnitVector.tensor.comp (u.prodMk (.const Y (UnitVector.single a)))
  have hT (a : ℕ) {u : C(Y, UnitVector)} {y y' : Y} {c : Circle} (hc : u y' = c • u y) :
      T a u y' = c • T a u y := by
    have := UnitVector.tensor_smul c 1 (u y) (UnitVector.single a)
    rw [one_smul, mul_one, ← hc] at this
    exact this
  obtain ⟨f', hf'⟩ := exists_lineMap hq (T 0 u) fun y y' hy ↦
    (h y y' hy).imp fun c hc ↦ hT 0 hc.1
  obtain ⟨g', hg'⟩ := exists_lineMap hq (T 1 v) fun y y' hy ↦
    (h y y' hy).imp fun c hc ↦ hT 1 hc.2
  have hT₀ (a : ℕ) (u : C(Y, UnitVector)) (t : I) (y : Y) :
      ((1 - t : ℝ) : ℂ) • (u y).1 + ((t : ℝ) : ℂ) • (T a u y).1 ≠ 0 := fun h ↦ by
    have := eq_zero_of_tensor_single a t h
    simpa [this] using (u y).2
  have h₁ : f.Homotopic f' := homotopic_of_segment hq hu hf'
    (fun y y' hy ↦ (h y y' hy).imp fun c hc ↦ ⟨hc.1, hT 0 hc.1⟩) (hT₀ 0 u)
  have h₂ : g.Homotopic g' := homotopic_of_segment hq hv hg'
    (fun y y' hy ↦ (h y y' hy).imp fun c hc ↦ ⟨hc.2, hT 1 hc.2⟩) (hT₀ 1 v)
  refine (h₁.trans (homotopic_of_segment hq hf' hg'
    (fun y y' hy ↦ (h y y' hy).imp fun c hc ↦ ⟨hT 0 hc.1, hT 1 hc.2⟩) fun t y ht ↦ ?_)).trans
    h₂.symm
  have hi : ⟪(T 0 u y).1, (T 1 v y).1⟫_ℂ = 0 := by
    refine (inner_tensor (u y).1 _ (v y).1 _).trans (mul_eq_zero_of_right _ ?_)
    change ⟪(lp.single 2 0 (1 : ℂ) : ℓ²(ℕ, ℂ)), lp.single 2 1 (1 : ℂ)⟫_ℂ = 0
    rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne zero_ne_one, inner_zero_right]
  have h₃ := congrArg (fun x ↦ ⟪(T 0 u y).1, x⟫_ℂ) ht
  have h₄ := congrArg (fun x ↦ ⟪(T 1 v y).1, x⟫_ℂ) ht
  simp only [inner_add_right, inner_smul_right, hi, inner_eq_zero_symm.1 hi,
    inner_self_eq_norm_sq_to_K, (T 0 u y).2, (T 1 v y).2, inner_zero_right] at h₃ h₄
  simp at h₃ h₄
  norm_num [h₄] at h₃

end WebsterWilliamson
