import Canon.Lemmas.Supergeometry.Line.CircleSpinors
import Canon.Lemmas.Supergeometry.Line.IntervalSpinors
import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Bordisms without closed components

Identity bordisms and intervals have no harmonic spinors that vanish outside the core.

## Main definitions

* `Supermanifold.LineBordism.multiples`: the multiples of an element as vacua of such a bordism.

## Main results

* `Supermanifold.LineBordism.closedSpinors_refl`: identity bordisms.
* `Supermanifold.closedSpinors_pointInterval`: intervals.
-/

open TopologicalSpace Set Module

noncomputable section

namespace Supermanifold

variable {S : Supermanifold.{0}} {Y₀ Y₁ : LineObject S}

namespace LineBordism

/-- The multiples of an element as vacua of a bordism without closed components. -/
def multiples (M : Type*) {V : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup V] [Module ℝ V]
    (x : V) : (M [⋀^Fin 0]→ₗ[ℝ] ℝ) →ₗ[ℝ] V :=
  AlternatingMap.constLinearEquivOfIsEmpty.symm.toLinearMap.smulRight x

theorem isMultipleAt_zero {B : LineBordism Y₀ Y₁} {a : B.family.total.functions ⊤}
    (ha : a ∈ B.closedSpinors) {y : B.family.total.space} (hy : y ∉ B.core)
    {c : LineChart B.family.total} (hc : y ∈ c.domain) : IsMultipleAt a c.coords.odd y 0 := by
  let W : Opens B.family.total.space := ⟨B.coreᶜ, B.isClosed_core.isOpen_compl⟩ ⊓ c.domain
  refine ⟨W, le_top, inf_le_right, ⟨hy, hc⟩, (ha.2 W ?_).trans (zero_smul ℝ _).symm⟩
  exact disjoint_compl_left.mono_left inter_subset_left

/-- An identity bordism over a point has no harmonic spinors that vanish outside the core. -/
theorem closedSpinors_refl (hS : S.IsPoint) (Y : LineObject S) : Y.refl.closedSpinors = ⊥ := by
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  refine (Submodule.eq_bot_iff _).2 fun a ha => eq_of_locally_eq fun y _ => ?_
  obtain ⟨c, hc, hy⟩ := Y.exists_chart y
  obtain ⟨r, W, hW, hW', hyW, e⟩ := exists_isMultipleAt hS.2.1 ha.1 hc hy trivial
  have hr : r = 0 := by
    by_cases h : y ∈ Y.refl.core
    · obtain ⟨z, hzW, hz⟩ := mem_closure_iff.1 (Y.core_subset_closure ((core_refl Y).subset h)).1
        W.1 W.2 hyW
      refine (Y.isOpenEmbedding c hc).eq_of_isMultipleAt ⟨W, hW, hW', hzW, e⟩
        (isMultipleAt_zero ha (fun h => ?_) (hW' hzW))
      exact Y.compl_core.superset (.inl hz) ((core_refl Y).subset h)
    · exact (Y.isOpenEmbedding c hc).eq_of_isMultipleAt ⟨W, hW, hW', hyW, e⟩
        (isMultipleAt_zero ha h hy)
  exact ⟨W, hW, hyW, by rw [e, hr, zero_smul, map_zero]⟩

theorem rank_closedSpinors_refl (hS : S.IsPoint) (Y : LineObject S) :
    Module.rank ℝ Y.refl.closedSpinors = (0 : ℕ) := by
  rw [closedSpinors_refl hS, rank_bot, Nat.cast_zero]

/-- A connected bordism over a point with points outside the core has no harmonic spinors that
vanish there. -/
theorem closedSpinors_eq_bot (hS : S.IsPoint) {B : LineBordism Y₀ Y₁}
    [PreconnectedSpace B.family.total.space] {y : B.family.total.space} (hy : y ∉ B.core) :
    B.closedSpinors = ⊥ := by
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  obtain ⟨c, hc, hcy⟩ := B.family.exists_chart y
  exact (Submodule.eq_bot_iff _).2 fun a ha =>
    LineFamily.eq_zero_of_isMultipleAt hS.2.1 ha.1 hc hcy (isMultipleAt_zero ha hy hcy)

end LineBordism

/-- An interval has no harmonic spinors that vanish outside the core. -/
theorem closedSpinors_pointInterval {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (ε : ℤˣ) :
    (pointInterval hℓ ε).closedSpinors = ⊥ := by
  have : ConnectedSpace pointObject.total.space := Function.Surjective.connectedSpace
    (fun y => ⟨_, timePoint_lineTime y⟩) continuous_timePoint
  have : PreconnectedSpace (pointInterval hℓ ε).family.total.space := this.toPreconnectedSpace
  refine LineBordism.closedSpinors_eq_bot isPoint_superDomain (y := timePoint (-1)) fun h => ?_
  have := ((mem_core_interval (q := 0) (W := ⊤) _).1 h).1
  rw [lineTime_timePoint] at this
  norm_num at this

theorem rank_closedSpinors_pointInterval {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (ε : ℤˣ) :
    Module.rank ℝ (pointInterval hℓ ε).closedSpinors = (0 : ℕ) := by
  rw [closedSpinors_pointInterval, rank_bot, Nat.cast_zero]

end Supermanifold

end
