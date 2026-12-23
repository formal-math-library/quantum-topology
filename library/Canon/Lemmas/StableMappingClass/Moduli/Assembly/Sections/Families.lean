/-
The sections, the forgetful maps and the families of tori through the sections.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.Collision

/-!
# The families through the sections

The families of tori with nearly coinciding points lie over the families of tori with one point
fewer and meet the sections exactly at the collisions.

## Main definitions

* `forgetFst`, `forgetFstThree`, `forgetLastThree`: the forgetful maps.
* `IsGood₂`, `IsGood₃`: parameters where the families are continuous and the tori admissible.

## Main results

* `IsGood₂.mem_range_iff`, `IsGood₂.forgetFst_collision`.
* `IsGood₃.mem_range_iff`, `IsGood₃.forgetLast_collision`, `IsGood₃.forgetFst_collision`.
* `eventually_isGood₂`, `eventually_isGood₃`.
-/

open Filter Topology Set Function

noncomputable section

namespace StableMappingClass.Moduli

/-- Forgetting the first of two points. -/
def forgetFst : C(StableNodalCurve.Moduli 1 2, StableNodalCurve.Moduli 1 1) :=
  (⟨forgetClass (by norm_num), continuous_forgetClass_moduli (g := 1) (n := 1) (by norm_num)⟩ :
    C(StableNodalCurve.Moduli 1 2, StableNodalCurve.Moduli 1 1)).comp
      (relabelMap 1 (Equiv.swap 0 1))

/-- Forgetting the first of three points. -/
def forgetFstThree : C(StableNodalCurve.Moduli 1 3, StableNodalCurve.Moduli 1 2) :=
  (⟨forgetClass (by norm_num), continuous_forgetClass_moduli (g := 1) (n := 2) (by norm_num)⟩ :
    C(StableNodalCurve.Moduli 1 3, StableNodalCurve.Moduli 1 2)).comp
      (relabelMap 1 (finRotate 3)⁻¹)

/-- Forgetting the last of three points. -/
def forgetLastThree : C(StableNodalCurve.Moduli 1 3, StableNodalCurve.Moduli 1 2) :=
  ⟨forgetClass (by norm_num), continuous_forgetClass_moduli (g := 1) (n := 2) (by norm_num)⟩

variable {B : StableNodalCurve 0 3}

/-- Forgetting undoes the first section. -/
theorem forgetFst_sectionFst (x : StableNodalCurve.Moduli 1 1) :
    forgetFst (sectionFst B x) = x := by
  obtain ⟨B₀, hB, hBc, hB0⟩ := exists_threePointedSphere
  obtain ⟨C, rfl⟩ := exists_mk_eq x
  simp only [forgetFst, sectionFst, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    ContinuousMap.prod_eval, ContinuousMap.id_apply, ContinuousMap.const_apply]
  rw [@Subsingleton.elim _ subsingleton_moduli_zero_three (StableNodalCurve.Moduli.mk B) (.mk B₀)]
  exact forgetClass_relabelMap_glueSepMap (g := 1) (by norm_num) C hB hBc hB0

/-- Forgetting the last point undoes the second section. -/
theorem forgetLastThree_sectionSnd (y : StableNodalCurve.Moduli 1 2) :
    forgetLastThree (sectionSnd B y) = y :=
  forgetClass_sectionSnd (by norm_num) y

/-- The square of the sections. -/
theorem forgetFstThree_sectionSnd (y : StableNodalCurve.Moduli 1 2) :
    forgetFstThree (sectionSnd B y) = sectionFst B (forgetFst y) :=
  forgetClass_relabelMap_sectionSnd (by norm_num) (by norm_num) y

/-- The values of the sections have nodes. -/
theorem nodes_ne_zero_of_mk_eq_sectionFst {C : StableNodalCurve 1 2}
    {x : StableNodalCurve.Moduli 1 1}
    (h : StableNodalCurve.Moduli.mk C = sectionFst B x) : C.nodes ≠ 0 :=
  nodes_ne_zero_of_mk_eq_glueSepMap (g₁ := 1) (n₁ := 0) (g₂ := 0) (n₂ := 2) (h := Nat.add_zero 1)
    (h' := rfl) (p := (x, StableNodalCurve.Moduli.mk B)) h

/-- The values of the second section have nodes. -/
theorem nodes_ne_zero_of_mk_eq_sectionSnd {C : StableNodalCurve 1 3}
    {y : StableNodalCurve.Moduli 1 2}
    (h : StableNodalCurve.Moduli.mk C = sectionSnd B y) : C.nodes ≠ 0 :=
  nodes_ne_zero_of_mk_eq_glueSepMap (g₁ := 1) (n₁ := 1) (g₂ := 0) (n₂ := 2) (h := Nat.add_zero 1)
    (h' := rfl) (p := (y, StableNodalCurve.Moduli.mk B)) h

/-- Forgetting the first of two points of a torus. -/
theorem forgetFst_torusClass {τ : ℂ} {a : Fin 2 → ℂ} (h : IsAdmissibleTorus τ a) :
    forgetFst (torusClass τ a) = torusClass τ ![0] := by
  have hs : IsAdmissibleTorus τ fun j => a ((Equiv.swap (0 : Fin 2) 1).symm j) :=
    ⟨h.1, fun i j hij => (Equiv.swap (0 : Fin 2) 1).symm.injective (h.2 _ _ hij)⟩
  simp only [forgetFst, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [relabelMap_torusClass h, forgetClass_torusClass _ hs]
  refine torusClass_eq_of_affine (isAdmissibleTorus_one h.1) (mapsPeriods_one τ) (-a 1) fun j => ?_
  fin_cases j
  simp [isPeriod_zero]

/-- The parameters `(ζ, τ)` at which the family of tori with points `ζ, 0` is continuous and the
torus admissible. -/
def IsGood₂ (B : StableNodalCurve 0 3) (v : Fin 2 → ℂ) : Prop :=
  ContinuousAt (collision₂ B) v ∧ 0 < (v 1).im ∧ (IsPeriod (v 1) (v 0) → v 0 = 0)

/-- The parameters `(ζ, τ, u)` at which the family of tori with points `u, 0, -ζ` is continuous
and the tori admissible. -/
def IsGood₃ (B : StableNodalCurve 0 3) (v : Fin 3 → ℂ) : Prop :=
  ContinuousAt (collision₃ B) v ∧ 0 < (v 1).im ∧ ¬IsPeriod (v 1) (v 2) ∧
    (v 0 ≠ 0 → IsAdmissibleTorus (v 1) ![v 2, 0, -v 0])

/-- Near a collision all parameters are good. -/
theorem eventually_isGood₂ {τ₀ : ℂ} (h₀ : 0 < τ₀.im) :
    ∀ᶠ v in 𝓝 (![0, τ₀] : Fin 2 → ℂ), IsGood₂ B v :=
  (eventually_continuousAt_collision₂ h₀).and
    ((((Complex.continuous_im.comp (continuous_apply 1)).tendsto'
        (![0, τ₀] : Fin 2 → ℂ) τ₀.im rfl).eventually_const_lt h₀).and
      (((by fun_prop : Continuous fun v : Fin 2 → ℂ => (v 1, v 0)).tendsto'
        (![0, τ₀] : Fin 2 → ℂ) (τ₀, 0) (by simp)).eventually (eventually_eq_zero_of_isPeriod h₀)))

/-- Near a collision at a rigid point all parameters are good. -/
theorem eventually_isGood₃ {τ₀ u₀ : ℂ} (h₀ : 0 < τ₀.im) (hu : IsRigidPoint τ₀ u₀) :
    ∀ᶠ v in 𝓝 (![0, τ₀, u₀] : Fin 3 → ℂ), IsGood₃ B v := by
  filter_upwards [eventually_continuousAt_collision₃ h₀ hu,
    ((by fun_prop : Continuous fun v : Fin 3 → ℂ => (v 1, v 2)).tendsto'
      ![0, τ₀, u₀] (τ₀, u₀) rfl).eventually
        (isOpen_notPeriod.eventually_mem (show (τ₀, u₀) ∈ _ from ⟨h₀, hu.1⟩)),
    ((by fun_prop : Continuous fun v : Fin 3 → ℂ => (v 1, v 2 + v 0)).tendsto'
      ![0, τ₀, u₀] (τ₀, u₀) (by simp)).eventually
        (isOpen_notPeriod.eventually_mem (show (τ₀, u₀) ∈ _ from ⟨h₀, hu.1⟩)),
    ((by fun_prop : Continuous fun v : Fin 3 → ℂ => (v 1, v 0)).tendsto'
      ![0, τ₀, u₀] (τ₀, 0) (by simp)).eventually (eventually_eq_zero_of_isPeriod h₀)]
    with v h₁ h₂ h₃ h₄
  exact ⟨h₁, h₂.1, h₂.2, fun hv => isAdmissibleTorus_three h₂.1 h₂.2
    (fun h => hv (h₄ (by simpa using h.neg))) fun h => h₃.2 (by simpa [add_comm] using h.neg)⟩

variable {v : Fin 2 → ℂ} {w : Fin 3 → ℂ}

/-- The family lies over the family of moduli. -/
theorem IsGood₂.forgetFst_collision (h : IsGood₂ B v) :
    forgetFst (collision₂ B v) = torusClass (v 1) ![0] := by
  by_cases hv : v 0 = 0
  · rw [collision₂, if_pos hv, forgetFst_sectionFst]
  · rw [collision₂, if_neg hv,
      forgetFst_torusClass (isAdmissibleTorus_two h.2.1 fun hp => hv (h.2.2 hp))]

/-- The family meets the section at the collision only. -/
theorem IsGood₂.mem_range_iff (h : IsGood₂ B v) :
    collision₂ B v ∈ range (sectionFst B) ↔ v 0 = 0 := by
  refine ⟨fun ⟨x, hx⟩ => by_contra fun hv => ?_, fun hv => ⟨_, (if_pos hv).symm⟩⟩
  obtain ⟨C, hC⟩ := exists_mk_eq (collision₂ B v)
  refine nodes_ne_zero_of_mk_eq_sectionFst (hC.trans hx.symm) ?_
  rw [collision₂, if_neg hv] at hC
  exact nodes_eq_zero_of_mk_eq_torusClass
    (isAdmissibleTorus_two h.2.1 fun hp => hv (h.2.2 hp)) hC

/-- The family of three points lies over the family of two. -/
theorem IsGood₃.forgetLast_collision (h : IsGood₃ B w) :
    forgetLastThree (collision₃ B w) = torusClass (w 1) ![w 2, 0] := by
  by_cases hv : w 0 = 0
  · rw [collision₃, if_pos hv, forgetLastThree_sectionSnd]
  · rw [collision₃, if_neg hv]
    refine (forgetClass_torusClass (n := 1) (by norm_num) (h.2.2.2 hv)).trans ?_
    congr 1
    funext j
    fin_cases j <;> rfl

/-- Forgetting the first point gives the family of two colliding points. -/
theorem IsGood₃.forgetFst_collision (h : IsGood₃ B w) :
    forgetFstThree (collision₃ B w) = collision₂ B ![w 0, w 1] := by
  by_cases hv : w 0 = 0
  · rw [collision₃, if_pos hv, forgetFstThree_sectionSnd,
      forgetFst_torusClass (isAdmissibleTorus_two h.2.1 h.2.2.1), collision₂,
      if_pos (show ![w 0, w 1] 0 = 0 from hv)]
    rfl
  · have hadm := h.2.2.2 hv
    have hrot : IsAdmissibleTorus (w 1)
        fun j => ![w 2, 0, -w 0] (((finRotate 3)⁻¹).symm j) :=
      ⟨h.2.1, fun i j hij => ((finRotate 3)⁻¹).symm.injective (hadm.2 _ _ hij)⟩
    rw [collision₃, if_neg hv, collision₂, if_neg (show ¬![w 0, w 1] 0 = 0 from hv)]
    simp only [forgetFstThree, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [relabelMap_torusClass hadm, forgetClass_torusClass _ hrot]
    refine torusClass_eq_of_affine (isAdmissibleTorus_two h.2.1 fun hp => ?_)
      (mapsPeriods_one _) (w 0) fun j => ?_
    · exact absurd (hadm.2 1 2 (by simpa using hp.neg)) (by decide)
    · fin_cases j <;> simp [isPeriod_zero, Equiv.Perm.inv_def]

/-- The family of three points meets the second section at the collision only. -/
theorem IsGood₃.mem_range_iff (h : IsGood₃ B w) :
    collision₃ B w ∈ range (sectionSnd B) ↔ w 0 = 0 := by
  refine ⟨fun ⟨x, hx⟩ => by_contra fun hv => ?_, fun hv => ⟨_, (if_pos hv).symm⟩⟩
  obtain ⟨C, hC⟩ := exists_mk_eq (collision₃ B w)
  refine nodes_ne_zero_of_mk_eq_sectionSnd (hC.trans hx.symm) ?_
  rw [collision₃, if_neg hv] at hC
  exact nodes_eq_zero_of_mk_eq_torusClass (h.2.2.2 hv) hC

end StableMappingClass.Moduli
