/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.PuncturedTorusTriangulation
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Teichmuller.Penner.LambdaCoordinates

/-!
# Lengths vary on the Teichmüller space of the once-punctured torus

By Penner's coordinates the decorated space of the once-punctured torus is `(0, ∞)³`, and it has
one horocycle.  If no length varied, the horocycle would embed `(0, ∞)³` in `(0, ∞)`.  As the
space is connected, some closed curve has, along a suitable family of points, a length
`m + ε sin u` with `ε ≠ 0`.

## Main statements

* `Teichmuller.not_injective_of_continuous`: no continuous injection of the plane in the line.
* `Teichmuller.exists_lengthFunction_eq_sin`: a varying length.
-/

open Topology Filter Set

namespace Teichmuller

/-- No continuous function on the plane is injective. -/
theorem not_injective_of_continuous {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    ¬ Function.Injective F := by
  intro hinj
  have hH : Continuous fun s : ℝ => F (s, 0) := hF.comp (by fun_prop)
  have hI : Function.Injective fun s : ℝ => F (s, 0) := fun s t h =>
    congrArg Prod.fst (hinj h)
  have ho : F (0, 0) ∈ Ioo (min (F (-1, 0)) (F (1, 0))) (max (F (-1, 0)) (F (1, 0))) := by
    rcases hH.strictMono_of_inj hI with h | h
    · exact ⟨min_lt_of_left_lt (h (by norm_num : (-1 : ℝ) < 0)),
        lt_max_of_lt_right (h (by norm_num : (0 : ℝ) < 1))⟩
    · exact ⟨min_lt_of_right_lt (h (by norm_num : (0 : ℝ) < 1)),
        lt_max_of_lt_left (h (by norm_num : (-1 : ℝ) < 0))⟩
  have hV : Continuous fun t : ℝ => F (0, t) := hF.comp (by fun_prop)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1
    (hV.continuousAt.preimage_mem_nhds (x := 0) (isOpen_Ioo.mem_nhds ho))
  have hmem : η / 2 ∈ Metric.ball (0 : ℝ) η := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hη)]
    linarith
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := (-1 : ℝ)) (b := 1) hH.continuousOn
    (Ioo_subset_Icc_self (hball hmem))
  exact (half_pos hη).ne (congrArg Prod.snd (hinj hs))

/-- The once-punctured torus misses one point of the torus. -/
theorem compl_range_puncturedTorus :
    (range (Subtype.val : Surface.puncturedTorus → Circle × Circle))ᶜ = {1} := by
  ext z
  simp [Surface.puncturedTorus]

/-- The once-punctured torus is a surface of genus one with one puncture. -/
theorem isPuncturedSurface_puncturedTorus : Surface.IsPuncturedSurface
    (Subtype.val : Surface.puncturedTorus → Circle × Circle) 1 1 :=
  ⟨Surface.isOfType_of_homeomorph_standard Surface.torusHomeomorphStandard,
    Surface.puncturedTorus.isOpen.isOpenEmbedding_subtypeVal,
    by rw [compl_range_puncturedTorus]; exact finite_singleton _,
    by rw [compl_range_puncturedTorus, ncard_singleton]⟩

/-- Some closed curve of the once-punctured torus has the length `m + ε sin u`, `ε ≠ 0`, along
some family of points of the Teichmüller space. -/
theorem exists_lengthFunction_eq_sin :
    ∃ (c : C(Circle, Surface.puncturedTorus)) (X : ℝ → FiniteAreaSpace Surface.puncturedTorus)
      (m ε : ℝ), ε ≠ 0 ∧
        ∀ u, FiniteAreaSpace.lengthFunction c (X u) = m + ε * Real.sin u := by
  let ι : Surface.puncturedTorus → Circle × Circle := Subtype.val
  obtain ⟨-, -, -, Φ, -⟩ := exists_homeomorph_lambdaLength isPuncturedSurface_puncturedTorus
    Surface.IdealTriangulation.puncturedTorus
  let q₀ : Puncture ι := ⟨1, fun ⟨w, hw⟩ => w.2 hw⟩
  have hq : ∀ q : Puncture ι, q = q₀ := fun q =>
    Subtype.ext ((compl_range_puncturedTorus ▸ q.2 : q.1 ∈ ({1} : Set _)))
  have hpair : IsInducing fun x : DecoratedSpace ι => (x.forget, x.horocycleLength) := ⟨rfl⟩
  have hf : Continuous fun x : DecoratedSpace ι => x.forget := continuous_fst.comp hpair.continuous
  have hh : Continuous fun x : DecoratedSpace ι => (x.horocycleLength q₀ : ℝ) :=
    continuous_subtype_val.comp ((continuous_apply q₀).comp (continuous_snd.comp hpair.continuous))
  obtain ⟨c, x, y, hne⟩ : ∃ (c : C(Circle, Surface.puncturedTorus))
      (x y : FiniteAreaSpace Surface.puncturedTorus),
      FiniteAreaSpace.lengthFunction c x ≠ FiniteAreaSpace.lengthFunction c y := by
    by_contra hall
    push Not at hall
    let P : ℝ × ℝ → Fin 3 → {r : ℝ // 0 < r} := fun v e =>
      ⟨Real.exp (if e = 0 then v.1 else if e = 1 then v.2 else 0), Real.exp_pos _⟩
    have hP : Continuous P := continuous_pi fun e => Continuous.subtype_mk
      (Real.continuous_exp.comp (by split_ifs <;> fun_prop)) _
    refine not_injective_of_continuous (F := fun v => ((Φ.symm (P v)).horocycleLength q₀ : ℝ))
      (hh.comp (Φ.symm.continuous.comp hP)) fun v w h => ?_
    have hins : Inseparable (Φ.symm (P v)) (Φ.symm (P w)) := by
      rw [← hpair.inseparable_iff]
      refine Inseparable.prod ?_ (Inseparable.of_eq (funext fun q => ?_))
      · rw [← (IsInducing.mk (f := fun z (d : C(Circle, Surface.puncturedTorus)) =>
          FiniteAreaSpace.lengthFunction d z) rfl).inseparable_iff]
        exact Inseparable.of_eq (funext fun d => hall d _ _)
      · rw [hq q]
        exact Subtype.ext h
    have e := (hins.map Φ.continuous).eq
    rw [Φ.apply_symm_apply, Φ.apply_symm_apply] at e
    have e0 := congrArg Subtype.val (congrFun e 0)
    have e1 := congrArg Subtype.val (congrFun e 1)
    simp [P] at e0 e1
    exact Prod.ext e0 e1
  have hsurj : Function.Surjective fun v => (Φ.symm v).forget := fun z =>
    ⟨Φ ⟨z, fun _ => ⟨1, one_pos⟩⟩, by simp⟩
  have : PreconnectedSpace {r : ℝ // 0 < r} := Subtype.preconnectedSpace isPreconnected_Ioi
  have : PreconnectedSpace (FiniteAreaSpace Surface.puncturedTorus) :=
    hsurj.denseRange.preconnectedSpace (hf.comp Φ.symm.continuous)
  have hl : Continuous fun z : FiniteAreaSpace Surface.puncturedTorus =>
      FiniteAreaSpace.lengthFunction c z :=
    (continuous_apply c).comp (continuous_induced_dom (f := fun z (d : C(Circle, _)) =>
      FiniteAreaSpace.lengthFunction d z))
  set a := FiniteAreaSpace.lengthFunction c x
  set b := FiniteAreaSpace.lengthFunction c y
  have hmem : ∀ u, (a + b) / 2 + (b - a) / 2 * Real.sin u ∈ range fun z =>
      FiniteAreaSpace.lengthFunction c z := by
    intro u
    have := Real.sin_le_one u
    have := Real.neg_one_le_sin u
    rcases le_total a b with h | h
    · exact intermediate_value_univ x y hl ⟨by nlinarith, by nlinarith⟩
    · exact intermediate_value_univ y x hl ⟨by nlinarith, by nlinarith⟩
  choose X hX using hmem
  exact ⟨c, X, _, _, div_ne_zero (sub_ne_zero.2 hne.symm) two_ne_zero, hX⟩

end Teichmuller
