import Canon.Other.Proofs.Lemmas.Knot.CableSurface.PatternTube
import Mathlib.Topology.LocalAtTarget

/-!
# The tube about a cable

The tube about the pattern, turned by `-p q` twists and carried over by the tube of the companion,
is a tube about the cable. Its exterior is the exterior of the companion and the cable space,
glued along the boundary torus of the companion, and outside its boundary torus it has a collar
inside the cable space.

## Main results

* `Canon.CableSurface.isTube_cableTube`
* `Canon.CableSurface.mem_knotExterior_cableTube_iff`
* `Canon.CableSurface.isOpenEmbedding_cableCollar`
-/

noncomputable section

open Set Topology

namespace Canon.CableSurface

/-- The shear that adds `n` twists. -/
def shear (n : ℤ) : Circle × ℂ ≃ₜ Circle × ℂ where
  toFun x := (x.1, x.2 * ((x.1 ^ n : Circle) : ℂ))
  invFun x := (x.1, x.2 * ((x.1 ^ (-n) : Circle) : ℂ))
  left_inv x := Prod.ext rfl (by
    simp only
    rw [mul_assoc, ← Circle.coe_mul, ← zpow_add, add_neg_cancel, zpow_zero, Circle.coe_one,
      mul_one])
  right_inv x := Prod.ext rfl (by
    simp only
    rw [mul_assoc, ← Circle.coe_mul, ← zpow_add, neg_add_cancel, zpow_zero, Circle.coe_one,
      mul_one])
  continuous_toFun := continuous_fst.prodMk (continuous_snd.mul
    ((continuous_fst.zpow n : Continuous fun x : Circle × ℂ => x.1 ^ n).subtype_val))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.mul
    ((continuous_fst.zpow (-n) : Continuous fun x : Circle × ℂ => x.1 ^ (-n)).subtype_val))

theorem norm_shear (n : ℤ) (x : Circle × ℂ) : ‖(shear n x).2‖ = ‖x.2‖ := by
  simp [shear, Circle.norm_coe]

variable (p : ℤ) (q : ℕ)

/-- The tube of the pattern lies in the open solid torus. -/
theorem norm_tubeMap_lt (hq : 1 ≤ q) (x : Circle × ℂ) : ‖(tubeMap p q x).2‖ < 1 := by
  by_contra h
  have h1 := norm_orbitCoord p q (tubeMap p q x)
  rw [orbitCoord_tubeMap p q hq] at h1
  have h2 := norm_add_le (1 : ℂ) (squeeze x.2 / 2)
  rw [norm_one, norm_div, Complex.norm_ofNat] at h2
  have h3 := norm_squeeze_lt x.2
  have h4 : (2 : ℝ) ≤ (2 * ‖(tubeMap p q x).2‖) ^ q :=
    le_trans (by linarith [not_lt.1 h]) (le_self_pow₀ (by linarith [not_lt.1 h]) (by omega))
  linarith

/-- The Seifert framed tube of the pattern, in the coordinates of the solid torus. -/
def framedPatternMap (x : Circle × ℂ) : Circle × ℂ := tubeMap p q (shear (-(p * q)) x)

theorem isOpenEmbedding_framedPatternMap (hq : 1 ≤ q) (hpq : IsCoprime p (q : ℤ)) :
    IsOpenEmbedding (framedPatternMap p q) :=
  (isOpenEmbedding_tubeMap p q hq hpq).comp (shear _).isOpenEmbedding

variable {X : Type*} [TopologicalSpace X] {τ : SolidTorus → X} {p q} (hq : 1 ≤ q)

/-- The tube about the cable. -/
def cableTube (τ : SolidTorus → X) (p : ℤ) (q : ℕ) (hq : 1 ≤ q) (x : SolidTorus) : X :=
  τ ((framedPatternMap p q (x.1, x.2)).1,
    ⟨(framedPatternMap p q (x.1, x.2)).2,
      mem_closedBall_zero_iff.2 (norm_tubeMap_lt p q hq _).le⟩)

section
variable {f : Circle × ℂ → X} (hf : IsOpenEmbedding f) (hfτ : ∀ x : SolidTorus, τ x = f (x.1, x.2))
  (hpq : IsCoprime p (q : ℤ))

omit [TopologicalSpace X] in
include hfτ in
theorem cableTube_apply (x : SolidTorus) :
    cableTube τ p q hq x = f (framedPatternMap p q (x.1, x.2)) :=
  hfτ _

include hf hfτ hpq in
/-- It is a tube. -/
theorem isTube_cableTube : IsTube (cableTube τ p q hq) :=
  ⟨f ∘ framedPatternMap p q, hf.comp (isOpenEmbedding_framedPatternMap p q hq hpq),
    cableTube_apply hq hfτ⟩

include hf hfτ in
/-- A point given by the extension is outside the tube when its norm is at least one. -/
theorem mem_knotExterior_iff (x : Circle × ℂ) : f x ∈ knotExterior τ ↔ 1 ≤ ‖x.2‖ := by
  simp only [tubeExterior, iUnion_const, mem_compl_iff]
  refine ⟨fun h => not_lt.1 fun hx => h
    ⟨(x.1, ⟨x.2, mem_closedBall_zero_iff.2 hx.le⟩), hx, hfτ _⟩, ?_⟩
  rintro hx ⟨y, hy, e⟩
  rw [hfτ] at e
  rw [← hf.injective e] at hx
  exact not_lt.2 hx hy

omit [TopologicalSpace X] in
/-- The exterior of the companion is in the exterior of the cable. -/
theorem knotExterior_subset_cableTube :
    knotExterior τ ⊆ knotExterior (cableTube τ p q hq) := by
  simp only [tubeExterior, iUnion_const, compl_subset_compl]
  rintro _ ⟨y, -, rfl⟩
  exact ⟨_, norm_tubeMap_lt p q hq _, rfl⟩

include hf hfτ hpq in
/-- The exterior of the cable is the exterior of the companion and the cable space. -/
theorem mem_knotExterior_cableTube_iff {x : X} :
    x ∈ knotExterior (cableTube τ p q hq) ↔ x ∈ knotExterior τ ∪ f '' space p q := by
  have hs := space_eq p q hq hpq
  constructor
  · intro hx
    refine or_iff_not_imp_left.2 fun hxτ => ?_
    simp only [tubeExterior, iUnion_const, mem_compl_iff, not_not] at hxτ
    obtain ⟨y, hy, rfl⟩ := hxτ
    refine ⟨(y.1, y.2), hs ▸ ⟨mem_closedBall_zero_iff.1 y.2.2, ?_⟩, (hfτ y).symm⟩
    rintro ⟨z, hz, e⟩
    simp only [tubeExterior, iUnion_const, mem_compl_iff] at hx
    have hz' : ‖((shear (-(p * q))).symm z).2‖ < 1 := by
      rw [← norm_shear (-(p * q)), Homeomorph.apply_symm_apply]
      exact hz
    refine hx ⟨(((shear (-(p * q))).symm z).1,
      ⟨((shear (-(p * q))).symm z).2, mem_closedBall_zero_iff.2 hz'.le⟩), hz', ?_⟩
    rw [cableTube_apply hq hfτ, hfτ]
    refine congrArg f ?_
    rw [framedPatternMap, Prod.mk.eta, Homeomorph.apply_symm_apply]
    exact e
  · rintro (hx | ⟨y, hy, rfl⟩)
    · exact knotExterior_subset_cableTube hq hx
    · simp only [tubeExterior, iUnion_const, mem_compl_iff]
      rintro ⟨z, hz, e⟩
      rw [cableTube_apply hq hfτ] at e
      rw [← hf.injective e, hs] at hy
      exact hy.2 ⟨_, (norm_shear (-(p * q)) (z.1, (z.2 : ℂ))).trans_lt hz, rfl⟩

include hf hfτ in
/-- The two parts of the exterior of the cable meet in the boundary torus of the companion. -/
theorem mem_knotExterior_inter_iff {y : Circle × ℂ} (hy : y ∈ space p q) :
    f y ∈ knotExterior τ ↔ ‖y.2‖ = 1 :=
  (mem_knotExterior_iff hf hfτ y).trans ⟨fun h => le_antisymm hy.1 h, ge_of_eq⟩

/-- The collar of the cable's boundary torus, in the coordinates of the solid torus. -/
def collarPoint (x : Torus × Ico (0 : ℝ) 1) : Circle × ℂ :=
  framedPatternMap p q (x.1.1, ((1 + (x.2 : ℝ) / 2 : ℝ) : ℂ) * x.1.2)

theorem norm_collar_arg (x : Torus × Ico (0 : ℝ) 1) :
    ‖((1 + (x.2 : ℝ) / 2 : ℝ) : ℂ) * x.1.2‖ = 1 + (x.2 : ℝ) / 2 := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [x.2.2.1])]

include hq in
/-- The collar lies in the cable space, off the outer torus, near the inner one. -/
theorem collarPoint_mem (x : Torus × Ico (0 : ℝ) 1) :
    collarPoint (p := p) (q := q) x ∈ space p q ∧ ‖(collarPoint (p := p) (q := q) x).2‖ < 1 ∧
      ‖orbitCoord p q (collarPoint (p := p) (q := q) x)‖ ≤ 7 / 4 := by
  set y := shear (-(p * q)) (x.1.1, ((1 + (x.2 : ℝ) / 2 : ℝ) : ℂ) * x.1.2)
  have hy : ‖y.2‖ = 1 + (x.2 : ℝ) / 2 := (norm_shear _ _).trans (norm_collar_arg x)
  have h1 := norm_orbitCoord_tubeMap_sub_one p q hq y
  have h2 := norm_squeeze_sq y.2
  have hr := x.2.2
  have h3 : 1 ≤ ‖squeeze y.2‖ := not_lt.1 fun h => by
    have := (norm_squeeze_lt_one_iff _).1 h
    linarith [hr.1]
  have h4 : ‖squeeze y.2‖ ≤ 3 / 2 := by
    have h : ‖squeeze y.2‖ ^ 2 ≤ (3 / 2) ^ 2 := by
      rw [h2, hy, div_le_iff₀ (by positivity)]
      nlinarith [hr.1, hr.2]
    nlinarith [norm_nonneg (squeeze y.2)]
  refine ⟨⟨(norm_tubeMap_lt p q hq y).le, ?_⟩, norm_tubeMap_lt p q hq y, ?_⟩
  · show 1 / 2 ≤ ‖orbitCoord p q (tubeMap p q y) - 1‖
    rw [h1]
    linarith
  · have := norm_le_norm_add_norm_sub' (orbitCoord p q (tubeMap p q y)) 1
    rw [h1, norm_one] at this
    show ‖orbitCoord p q (tubeMap p q y)‖ ≤ _
    linarith

/-- The collar of the boundary torus of the cable. -/
def cableCollar (x : Torus × Ico (0 : ℝ) 1) : knotExterior (cableTube τ p q hq) :=
  ⟨f (collarPoint (p := p) (q := q) x), (mem_knotExterior_cableTube_iff hq hf hfτ hpq).2
    (Or.inr ⟨_, (collarPoint_mem hq x).1, rfl⟩)⟩

/-- The collar is open. -/
theorem isOpenEmbedding_cableCollar : IsOpenEmbedding (cableCollar hq hf hfτ hpq) := by
  let g := f ∘ framedPatternMap p q
  have hg : IsOpenEmbedding g := hf.comp (isOpenEmbedding_framedPatternMap p q hq hpq)
  have hpre : ∀ y : Circle × ℂ, g y ∈ knotExterior (cableTube τ p q hq) ↔ 1 ≤ ‖y.2‖ :=
    mem_knotExterior_iff (τ := cableTube τ p q hq) hg (cableTube_apply hq hfτ)
  let W := {y : Circle × ℂ // 1 ≤ ‖y.2‖}
  let c : Torus × Ico (0 : ℝ) 1 → g ⁻¹' knotExterior (cableTube τ p q hq) := fun x =>
    ⟨(x.1.1, ((1 + (x.2 : ℝ) / 2 : ℝ) : ℂ) * x.1.2), (hpre _).2 (by
      simp only
      rw [norm_collar_arg]
      linarith [x.2.2.1])⟩
  refine (hg.restrictPreimage _).comp (f := c) ?_
  let O : Set (g ⁻¹' knotExterior (cableTube τ p q hq)) := {y | ‖y.1.2‖ < 3 / 2}
  have hO : IsOpen O := isOpen_lt (by fun_prop) continuous_const
  have hne : ∀ y : g ⁻¹' knotExterior (cableTube τ p q hq), y.1.2 ≠ 0 := fun y h => by
    have := (hpre y.1).1 y.2
    rw [h, norm_zero] at this
    norm_num at this
  let e : Torus × Ico (0 : ℝ) 1 ≃ₜ O :=
    { toFun := fun x => ⟨c x, by
        show ‖((1 + (x.2 : ℝ) / 2 : ℝ) : ℂ) * x.1.2‖ < 3 / 2
        rw [norm_collar_arg]
        linarith [x.2.2.2]⟩
      invFun := fun y => ((y.1.1.1, unitDirection ⟨y.1.1.2, hne y.1⟩),
        ⟨2 * (‖y.1.1.2‖ - 1), by linarith [(hpre y.1.1).1 y.1.2],
          by linarith [show ‖y.1.1.2‖ < 3 / 2 from y.2]⟩)
      left_inv := fun x => by
        refine Prod.ext (Prod.ext rfl (Circle.ext ?_)) (Subtype.ext ?_)
        · show (((1 + (x.2 : ℝ) / 2 : ℝ) : ℂ) * x.1.2) /
            (‖((1 + (x.2 : ℝ) / 2 : ℝ) : ℂ) * x.1.2‖ : ℂ) = _
          rw [norm_collar_arg, mul_div_cancel_left₀]
          exact_mod_cast (by linarith [x.2.2.1] : (1 + (x.2 : ℝ) / 2) ≠ 0)
        · show 2 * (‖((1 + (x.2 : ℝ) / 2 : ℝ) : ℂ) * x.1.2‖ - 1) = _
          rw [norm_collar_arg]
          ring
      right_inv := fun y => by
        refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
        show ((1 + 2 * (‖y.1.1.2‖ - 1) / 2 : ℝ) : ℂ) * (y.1.1.2 / (‖y.1.1.2‖ : ℂ)) = y.1.1.2
        rw [show 1 + 2 * (‖y.1.1.2‖ - 1) / 2 = ‖y.1.1.2‖ by ring]
        exact mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.2 (hne y.1))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact hO.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

end

end Canon.CableSurface

end
