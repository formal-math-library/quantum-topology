/-
Classes of the phases of pairs relative to each other.
-/
import Canon.Lemmas.ContinuousLog.Classes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PagePhase

/-!
# Classes of phases

## Main definition

* `SeibergWitten.HeegaardPlug.PlugField.phaseClass`: the class of the phase of one pair relative to
  another, up to the exponentials of functions.
-/

open Complex ContinuousLog EmbeddedContact Filter Manifold Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.PlugField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  (F : PlugField o ι a b c thin T L) (d : M → Fin 3 → ℝ) (A : Set S)

/-- The class of the phase of the pair `z` relative to `w` on the middle page, over `A`. -/
def phaseClass (z w : MonopoleFloer.Field M) : LogClasses A :=
  logClass A (F.pagePhase d z w)

variable {F d A} {z w x : MonopoleFloer.Field M} (hF : F.IsThin) (hA0 : c.symm 0 ∉ A)
  (hd1 : ∀ y, d y ⬝ᵥ d y = 1)
include hF hA0 hd1

theorem phaseClass_eq_iff {z' w' : MonopoleFloer.Field M} (hz : F.IsClear d A z)
    (hw : F.IsClear d A w) (hz' : F.IsClear d A z') (hw' : F.IsClear d A w') :
    F.phaseClass d A z w = F.phaseClass d A z' w' ↔
      HasLogOn (fun p => F.pagePhase d z w p / F.pagePhase d z' w' p) A :=
  logClass_eq_iff (fun _ hp => hz.pagePhase_ne_zero hF hA0 hd1 hw hp)
    fun _ hp => hz'.pagePhase_ne_zero hF hA0 hd1 hw' hp

theorem phaseClass_self (hd : Continuous d) (hz : F.IsClear d A z) : F.phaseClass d A z z = 1 :=
  logClass_eq_one (hz.hasLogOn_self hF hA0 hd1 hd)

/-- Phases of three pairs. -/
theorem phaseClass_mul_phaseClass (hd : Continuous d) (hz : F.IsClear d A z)
    (hw : F.IsClear d A w) (hx : F.IsClear d A x) :
    F.phaseClass d A z w * F.phaseClass d A w x = F.phaseClass d A z x := by
  have h {z w} (hz : F.IsClear d A z) (hw : F.IsClear d A w) (p) (hp : p ∈ A) :=
    hz.pagePhase_ne_zero hF hA0 hd1 hw hp
  rw [phaseClass, phaseClass, ← logClass_mul (h hz hw) (h hw hx),
    logClass_congr fun p hp => pagePhase_mul_pagePhase hF hA0 hd1 hp,
    logClass_mul (h hw hw) (h hz hx), logClass_eq_one (hw.hasLogOn_self hF hA0 hd1 hd), one_mul]
  rfl

/-- Along a path of pairs without zeros the phase does not change. -/
theorem phaseClass_eq_one (hd : Continuous d) (hA : IsCompact A) {v : ℝ → MonopoleFloer.Field M}
    {s t : ℝ} (hv : Continuous fun q : ℝ × M => (v q.1).2 q.2)
    (h : ∀ t' ∈ uIcc s t, F.IsClear d A (v t')) : F.phaseClass d A (v t) (v s) = 1 := by
  have hs := h s left_mem_uIcc
  rw [← phaseClass_self hF hA0 hd1 hd hs,
    phaseClass_eq_iff hF hA0 hd1 (h t right_mem_uIcc) hs hs hs]
  refine hasLogOn_div_of_uIcc (F := fun t p => F.pagePhase d (v t) (v s) p) hA ?_
    fun t' ht' p hp => (h t' ht').pagePhase_ne_zero hF hA0 hd1 hs hp
  exact (LargeField.continuous_phase F.contMDiff.continuous hd continuous_snd hv
    (hs.continuous.comp continuous_snd)).comp_continuousOn
      (f := fun q : ℝ × S => (q.1, F.page (q.2, 3 / 2))) (continuousOn_fst.prodMk
        (F.page.continuousOn.comp (by fun_prop) fun q hq =>
          F.mk_mem_source (fun h => hA0 (h ▸ hq.2)) (by norm_num)))

end SeibergWitten.HeegaardPlug.PlugField
