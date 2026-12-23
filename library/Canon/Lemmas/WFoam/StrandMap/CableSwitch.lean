import Canon.Lemmas.WFoam.Eval.CableSeries
import Canon.Lemmas.WFoam.Eval.Symmetry

/-!
# Cabling, switches and signs by tails

Cabling takes every end on a strand to a copy of this strand, so it commutes with the
orientation switch and with the sign by tails of a set of strands and of all their copies. All
three respect side by side unions.

## Main results

* `WFoamB.ArrowAlgebra.cableSeries_switchSeries`, `cableSeries_tailSignSeries`.
* `WFoamB.ArrowAlgebra.cableSeries_tensorSeries`, `switchSeries_tensorSeries`.
-/

namespace WFoamB

variable {n m : ℕ}

namespace StrandDiagram

variable {f : Fin m → Fin n} {d : ℕ} {L : Fin d ⊕ Fin d → Fin m}

/-- The ends on the copies of some strands are the lifted ends on these strands. -/
theorem flatMap_filter_liftTo_perm {D : StrandDiagram n} (h : IsLift f L D) (S : Fin n → Bool) :
    (((List.finRange m).filter fun j => S (f j)).flatMap (liftTo f L D).1).Perm
      (((List.finRange n).filter S).flatMap D.1) := by
  refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun z => ?_
  · exact (liftTo f L D).2.nodup.sublist (List.Sublist.flatMap List.filter_sublist _)
  · exact D.2.nodup.sublist (List.Sublist.flatMap List.filter_sublist _)
  simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, liftTo_val h,
    decide_eq_true_eq]
  refine ⟨fun ⟨j, hj, hz, _⟩ => ⟨f j, hj, hz⟩, fun ⟨i, hi, hz⟩ => ?_⟩
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 (h i z hz)
  exact ⟨j, hi, hz, hj⟩

theorem isLift_reverseOn (S : Fin n → Bool) (D : StrandDiagram n) :
    IsLift f L (D.reverseOn S) ↔ IsLift f L D := by
  unfold IsLift
  rw [reverseOn_val]
  refine forall_congr' fun i => ?_
  cases hS : S i <;> simp [hS]

theorem liftTo_reverseOn {D : StrandDiagram n} (h : IsLift f L D) (S : Fin n → Bool) :
    liftTo f L (D.reverseOn S) = (liftTo f L D).reverseOn fun j => S (f j) := by
  apply Subtype.ext
  rw [liftTo_val ((isLift_reverseOn S D).2 h), reverseOn_val, reverseOn_val, liftTo_val h]
  funext j
  cases hj : S (f j) <;> simp [hj, List.filter_reverse]

end StrandDiagram

namespace ArrowAlgebra

open StrandDiagram

variable {K : Type*} [Field K]

/-- Cabling commutes with the switch. -/
theorem cable_switchStrands (f : Fin m → Fin n) (S : Fin n → Bool) (x : ArrowAlgebra K n) :
    cable K f (switchStrands K S x) = switchStrands K (fun j => S (f j)) (cable K f x) := by
  induction x using induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof c D =>
    rw [map_smul, map_smul, map_smul, map_smul, switchStrands_of, map_smul, cable_of f D rfl,
      cable_of f _ (degree_reverseOn S D)]
    congr 1
    unfold liftSum
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr (Finset.filter_congr fun L _ => isLift_reverseOn S D) fun L hL => ?_
    have hL' := (Finset.mem_filter.1 hL).2
    rw [switchStrands_of, liftTo_reverseOn hL', endsOn, endsOn,
      (flatMap_filter_liftTo_perm hL' S).length_eq]

/-- Cabling commutes with the sign by tails. -/
theorem cable_tailSign (f : Fin m → Fin n) (S : Fin n → Bool) (x : ArrowAlgebra K n) :
    cable K f (tailSign K S x) = tailSign K (fun j => S (f j)) (cable K f x) := by
  induction x using induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof c D =>
    rw [map_smul, map_smul, map_smul, map_smul, tailSign_of, map_smul, cable_of f D rfl]
    congr 1
    unfold liftSum
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun L hL => ?_
    rw [tailSign_of, tailsOn, tailsOn,
      (flatMap_filter_liftTo_perm (Finset.mem_filter.1 hL).2 S).countP_eq]

theorem cableSeries_switchSeries (f : Fin m → Fin n) (S : Fin n → Bool) (X : Series K n) :
    cableSeries K f (switchSeries K S X) =
      switchSeries K (fun j => S (f j)) (cableSeries K f X) := by
  refine GradedCompletion.ext fun d => ?_
  simp only [component_cableSeries, component_switchSeries, cable_switchStrands]

theorem cableSeries_tailSignSeries (f : Fin m → Fin n) (S : Fin n → Bool) (X : Series K n) :
    cableSeries K f (tailSignSeries K S X) =
      tailSignSeries K (fun j => S (f j)) (cableSeries K f X) := by
  refine GradedCompletion.ext fun d => ?_
  simp only [component_cableSeries, component_tailSignSeries, cable_tailSign]

/-- Cabling respects side by side unions. -/
theorem cableSeries_tensorSeries {p q p' q' : ℕ} (φ : Fin p' → Fin p) (ψ : Fin q' → Fin q)
    (X : Series K p) (Y : Series K q) :
    cableSeries K (Fin.addCases (fun i => Fin.castAdd q (φ i)) fun i => Fin.natAdd p (ψ i))
        (tensorSeries X Y) =
      tensorSeries (cableSeries K φ X) (cableSeries K ψ Y) := by
  rw [tensorSeries, map_mul,
    cableSeries_placeSeries (Fin.castAdd_injective p q) (Fin.castAdd_injective p' q') _ φ
      (fun r => Fin.addCases_left r) ?_,
    cableSeries_placeSeries (Fin.natAdd_injective q p) (Fin.natAdd_injective q' p') _ ψ
      (fun r => Fin.addCases_right r) ?_]
  · rfl
  all_goals
    intro j
    refine Fin.addCases (fun r => ?_) (fun r => ?_) j <;> intro i h <;>
      simp only [Fin.addCases_left, Fin.addCases_right] at h <;>
      first
        | exact ⟨r, rfl⟩
        | (simp [Fin.ext_iff] at h; omega)

/-- The switch respects side by side unions. -/
theorem switchSeries_tensorSeries {p q : ℕ} (S : Fin (p + q) → Bool) (X : Series K p)
    (Y : Series K q) :
    switchSeries K S (tensorSeries X Y) =
      tensorSeries (switchSeries K (fun i => S (Fin.castAdd q i)) X)
        (switchSeries K (fun i => S (Fin.natAdd p i)) Y) := by
  refine GradedCompletion.ext fun d => ?_
  simp only [component_switchSeries, component_tensorSeries, map_sum, tensor_apply]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [switchStrands_mul_of_supported (P := fun i => i.1 < p) (Q := fun i => p ≤ i.1)
    (fun i h h' => absurd h (not_lt.2 h')) S
    (placeHom_mem_supported _ (fun j => by simp) _)
    (placeHom_mem_supported _ (fun j => by simp) _), switchStrands_placeHom, switchStrands_placeHom]
  rfl

end ArrowAlgebra

end WFoamB
