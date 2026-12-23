/-
Disjoint copies of the core of the annulus.
-/
import Canon.MarkedSurface.BandGraph.Witnesses.Loops

/-!
# Parallel cores

The circles at all heights between the two boundary circles of the annulus are disjoint, and each is
isotopic to the core. So any number of copies of the core can be drawn without crossings.
-/

open Set Manifold Surface Surface.CutExamples Skein.AnnulusTriangles MarkedSurface
open MarkedSurface.TestLoops
open scoped Manifold

noncomputable section

namespace FurtherTheory.ParallelLoops

/-- The point `a x / (1 - x + a x)` of the unit interval. -/
def move (a : ℝ) (ha : 0 < a) (x : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨a * x / (1 - x + a * x), by
    obtain ⟨h0, h1⟩ := x.2
    have h2 := mul_nonneg ha.le h0
    exact ⟨div_nonneg h2 (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩⟩

/-- The denominator is positive. -/
theorem denominator_pos {a : ℝ} (ha : 0 < a) (x : Icc (0 : ℝ) 1) : 0 < 1 - (x : ℝ) + a * x := by
  obtain ⟨h0, h1⟩ := x.2
  rcases h0.eq_or_lt with h | h
  · rw [← h]; norm_num
  · have := mul_pos ha h
    linarith

/-- Moving by `a` and then by its inverse does nothing. -/
theorem move_move_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : b * a = 1) (x : Icc (0 : ℝ) 1) :
    move b hb (move a ha x) = x := by
  have hx := denominator_pos ha x
  have hy := denominator_pos hb (move a ha x)
  refine Subtype.ext ?_
  simp only [move] at hy ⊢
  rw [div_eq_iff hy.ne']
  field_simp
  linear_combination (x : ℝ) * h - (x : ℝ) ^ 2 * h

/-- The ends of the interval stay fixed. -/
theorem move_eq_self {a : ℝ} (ha : 0 < a) {x : Icc (0 : ℝ) 1} (h : a = 1 ∨ (x : ℝ) = 0 ∨ (x : ℝ) = 1) :
    move a ha x = x := by
  have hx := denominator_pos ha x
  refine Subtype.ext ((div_eq_iff hx.ne').2 ?_)
  rcases h with rfl | h | h
  · ring
  · rw [h]; ring
  · rw [h]; ring

/-- The moves depend continuously on the parameter and the point. -/
theorem continuous_move {X : Type*} [TopologicalSpace X] {a : X → ℝ} (ha : ∀ x, 0 < a x)
    (hc : Continuous a) {f : X → Icc (0 : ℝ) 1} (hf : Continuous f) :
    Continuous fun x => move (a x) (ha x) (f x) := by
  refine Continuous.subtype_mk (Continuous.div ?_ ?_ fun x => (denominator_pos (ha x) _).ne') _ <;>
    fun_prop

/-- The moves are homeomorphisms. -/
def moveHomeomorph (a : ℝ) (ha : 0 < a) : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1 where
  toFun := move a ha
  invFun := move a⁻¹ (inv_pos.2 ha)
  left_inv := move_move_inv ha _ (inv_mul_cancel₀ ha.ne')
  right_inv := move_move_inv _ ha (mul_inv_cancel₀ ha.ne')
  continuous_toFun := continuous_move (fun _ => ha) continuous_const continuous_id
  continuous_invFun := continuous_move (fun _ => inv_pos.2 ha) continuous_const continuous_id

/-- The annulus as a product. -/
def product : Circle × Icc (0 : ℝ) 1 ≃ₜ Annulus := ModelChange.homeomorph _ _ _

/-- The circle at the height `t`. -/
def circleAt (t : Icc (0 : ℝ) 1) : Set Annulus := range fun z : Circle => product (z, t)

/-- Circles at different heights are disjoint. -/
theorem disjoint_circleAt {s t : Icc (0 : ℝ) 1} (h : s ≠ t) : Disjoint (circleAt s) (circleAt t) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
  exact h (congrArg Prod.snd (product.injective hw)).symm

/-- The circles between the boundary circles are essential loops. -/
theorem isEssentialLoopCurve_circleAt {t : Icc (0 : ℝ) 1} (h0 : (t : ℝ) ≠ 0) (h1 : (t : ℝ) ≠ 1) :
    IsEssentialLoopCurve (𝓡∂ 2) AnnulusModel.marked (circleAt t) := by
  have ht : ∀ z, annulusHeight (product (z, t)) = t := fun z => annulusHeight_equiv (z, t)
  refine .of_not_nullhomotopic
    ⟨fun z => product (z, t), product.continuous.comp (continuous_id.prodMk continuous_const)⟩
    (fun z w h => congrArg Prod.fst (product.injective h)) (fun z => ⟨fun h => ?_, fun h => ?_⟩)
    (Brouwer.not_nullhomotopic_of_leftInverse (E := ℂ) _
      ⟨fun p => (product.symm p).1, continuous_fst.comp product.symm.continuous⟩
      fun v => congrArg Prod.fst (product.symm_apply_apply (v, t)))
  · rcases AnnulusModel.annulusHeight_of_mem_marked h with e | e <;> rw [ContinuousMap.coe_mk, ht] at e
    exacts [h0 e, h1 e]
  · rcases annulusHeight_eq_of_mem_boundary h with e | e <;> rw [ContinuousMap.coe_mk, ht] at e
    exacts [h0 e, h1 e]

/-- Each of these circles is a copy of the core. -/
theorem isRepresentative_circleAt {t : Icc (0 : ℝ) 1} (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1) :
    core.IsRepresentative (circleAt t) := by
  refine ⟨isEssentialLoopCurve_circleAt h0.ne' h1.ne, (Quot.sound ?_).symm⟩
  -- the isotopy moves the middle circle to the height `t`
  have hb : 0 < (t : ℝ) / (1 - t) := div_pos h0 (sub_pos.2 h1)
  have ha : ∀ s : unitInterval, 0 < 1 - (s : ℝ) + s * (t / (1 - t)) := fun s => by
    simpa [mul_comm] using denominator_pos hb s
  have hfix : ∀ s (x : Annulus), move _ (ha s) (product.symm x).2 = (product.symm x).2 →
      product ((product.symm x).1, move _ (ha s) (product.symm x).2) = x := fun s x h => by
    rw [h]; exact product.apply_symm_apply x
  refine ⟨fun s => product.symm.trans (((Homeomorph.refl Circle).prodCongr
    (moveHomeomorph _ (ha s))).trans product), ?_, ?_, fun s x hx => hfix s x ?_, ?_⟩
  · exact product.continuous.comp ((continuous_fst.comp (product.symm.continuous.comp
      continuous_snd)).prodMk (continuous_move (fun x : unitInterval × Annulus => ha x.1)
        (by fun_prop) (continuous_snd.comp (product.symm.continuous.comp continuous_snd))))
  · exact Homeomorph.ext fun x => hfix 0 x (move_eq_self _ (Or.inl (by simp)))
  · exact move_eq_self _ (Or.inr (AnnulusModel.annulusHeight_of_mem_marked hx))
  · have hm : move _ (ha 1) half = t := by
      refine Subtype.ext ((div_eq_iff (denominator_pos (ha 1) half).ne').2 ?_)
      have := (sub_pos.2 h1).ne'
      simp only [half, Icc.coe_one]
      field_simp
      ring
    refine (range_comp _ _).symm.trans (congrArg range (funext fun z => ?_))
    show product ((product.symm (product (z, half))).1,
      move _ (ha 1) (product.symm (product (z, half))).2) = product (z, t)
    rw [product.symm_apply_apply, hm]

end FurtherTheory.ParallelLoops

end
