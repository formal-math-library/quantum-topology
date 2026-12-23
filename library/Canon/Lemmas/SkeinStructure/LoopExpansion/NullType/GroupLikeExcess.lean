/-
The excess of a group-like series of diagrams on intervals.
-/
import Canon.Lemmas.Jacobi.SplitMap
import Canon.Lemmas.Jacobi.Wheeling.StrandFree
import Canon.Lemmas.RingTheory.GradedCompletionExpMem
import Canon.Lemmas.RingTheory.GradedCompletionLogCongr
import Canon.Lemmas.SkeinStructure.LoopExpansion.BeadedLink.GroupLike
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.EulerFiltration

/-!
# The excess of a group-like series

A series of diagrams on intervals that the splittings send to its square is the symmetrisation of
an exponential of connected diagrams with free legs, and these have at least as many vertices as
legs at one colour in degree two or more.  So the series has excess zero over a component as soon
as its term of degree one has.  Two such series with one term of degree one differ by diagrams
with a vertex.

## Main definitions

* `SkeinStructure.NullType.openSeries hy`: the series with free legs.

## Main results

* `SkeinStructure.NullType.mem_eulerSpan_of_isSplitSquare`: the excess zero.
* `SkeinStructure.NullType.sub_mem_eulerSpan_one_of_isSplitSquare`: the difference, for series
  without legs at the component, has excess one.
-/

noncomputable section

namespace SkeinStructure.NullType

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram
open LoopExpansion LoopExpansion.ColouredPrimitive

variable {k : Type*} [Field k] [CharZero k] {S : Type} [Fintype S] [DecidableEq S]

/-- All colours are plain. -/
local instance asterisksFact : Fact (∀ t : S, (fun _ : S => SiteKind.asterisk) t =
    SiteKind.interval ∨ (fun _ : S => SiteKind.asterisk) t = SiteKind.asterisk) :=
  ⟨fun _ => Or.inr rfl⟩

omit [DecidableEq S] in
/-- All sites are plain colours on the one side and intervals on the other. -/
theorem kinds_univ : ∀ s ∈ (Finset.univ : Finset S).toList,
    (fun _ : S => SiteKind.asterisk) s = SiteKind.asterisk ∧
      (fun _ : S => SiteKind.interval) s = SiteKind.interval :=
  fun _ _ => ⟨rfl, rfl⟩

omit [DecidableEq S] in
/-- There is no other site. -/
theorem kinds_notMem_univ : ∀ t, t ∉ (Finset.univ : Finset S).toList →
    (fun _ : S => SiteKind.interval) t = (fun _ : S => SiteKind.asterisk) t :=
  fun t h => absurd (Finset.mem_toList.mpr (Finset.mem_univ t)) h

variable (k S) in
/-- Symmetrisation at all the intervals. -/
def allSymm : TangleSpace k (fun _ : S => SiteKind.asterisk) ≃ₗ[k]
    TangleSpace k (fun _ : S => SiteKind.interval) :=
  symmetrizationEquiv k (Finset.univ : Finset S).toList _ _ (Finset.nodup_toList _)
    kinds_univ kinds_notMem_univ (fun _ => by simp)

/-- Symmetrisation keeps and reflects the excess. -/
theorem allSymm_mem_eulerSpan_iff {A : Finset S} {p : ℕ}
    {x : TangleSpace k fun _ : S => SiteKind.asterisk} :
    allSymm k S x ∈ eulerSpan k _ A p ↔ x ∈ eulerSpan k _ A p :=
  symmetrization_mem_eulerSpan_iff (Finset.nodup_toList _) kinds_univ kinds_notMem_univ
    fun _ => by simp

variable {y z : ℕ → TangleSpace k fun _ : S => SiteKind.interval}
  (hy : ∀ d, y d ∈ degreePart k _ d) (hz : ∀ d, z d ∈ degreePart k _ d)

/-- The series with free legs whose symmetrisation is the series on intervals. -/
def openSeries : GradedCompletion (degreePart k fun _ : S => SiteKind.asterisk) :=
  GradedCompletion.mk _ fun d => ⟨(allSymm k S).symm (y d), by
    refine symmetrizationEquiv_symm_mem_span (Finset.nodup_toList _) kinds_univ kinds_notMem_univ
      (fun _ => by simp) (P := fun D => D.degree = d) ?_ ?_
    · exact fun D _ p q hpq hD _ _ _ => (degree_fuse D hpq).trans hD
    · exact hy d⟩

/-- Symmetrisation gives the series back degree by degree. -/
theorem allSymm_component_openSeries (d : ℕ) :
    allSymm k S (GradedCompletion.component _ d (openSeries hy)) = y d := by
  rw [openSeries, GradedCompletion.component_mk]
  exact (allSymm k S).apply_symm_apply _

/-- The empty diagram symmetrises to itself. -/
theorem allSymm_one : allSymm k S 1 = of k _ (TangleDiagram.empty S) := by
  change symmetrization k (Finset.univ : Finset S).toList _ _ (Finset.nodup_toList _) kinds_univ
    kinds_notMem_univ (of k (fun _ : S => SiteKind.asterisk) (TangleDiagram.empty S)) = _
  refine (TangleSpace.lift_of _ _ _ _ _ _ (TangleDiagram.empty S)).trans ?_
  rw [reorderings_empty, List.map_singleton, List.sum_singleton,
    List.prod_eq_one fun x hx => ?_, one_smul]
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
  rw [show (TangleDiagram.empty S).numLegs t = 0 from rfl]
  simp

/-- A series that starts with the empty diagram has open series starting with `1`. -/
theorem component_zero_openSeries (h0 : y 0 = of k _ (TangleDiagram.empty S)) :
    GradedCompletion.component _ 0 (openSeries hy) = 1 :=
  (allSymm k S).injective (by rw [allSymm_component_openSeries, h0, allSymm_one])

/-- **The logarithm with free legs is connected** for a series that the splittings square. -/
theorem component_log_openSeries_mem (h0 : y 0 = of k _ (TangleDiagram.empty S))
    (hys : IsSplitSquare k y) (d : ℕ) :
    GradedCompletion.component _ d (GradedCompletion.log (openSeries hy)) ∈
      connectedSpan k (fun _ : S => SiteKind.asterisk) d := by
  refine component_log_mem_connectedSpan (fun _ => rfl) (component_zero_openSeries hy h0)
    (fun n => ?_) d
  let f := (allSymm k S).symm.toLinearMap
  let β := (LinearMap.mul k (TangleSpace k fun _ : S => SiteKind.asterisk)).compl₁₂ f f
  have hχ : ∀ x, TangleSpace.splitMap (fun _ => by simp) β (allSymm k S x) =
      splitDouble k _ x := fun x => by
    have h := TangleSpace.splitMap_symmetrizationAlong (k := k)
      (κ := fun _ : S => SiteKind.asterisk) (κ' := fun _ : S => SiteKind.interval)
      (Finset.univ : Finset S).toList (Finset.nodup_toList _) kinds_univ kinds_notMem_univ
      (fun _ => by simp) (fun _ => by simp) β x
    rw [← symmetrization_eq_symmetrizationAlong] at h
    refine h.trans (congrArg (fun γ => TangleSpace.splitMap _ γ x) (LinearMap.ext₂ fun a b => ?_))
    exact congrArg₂ (· * ·) ((allSymm k S).symm_apply_apply a) ((allSymm k S).symm_apply_apply b)
  rw [← hχ, allSymm_component_openSeries, GradedCompletion.component_mul]
  have h := TangleSpace.map_splitMap (fun _ => by simp) (TensorProduct.mk k _ _)
    (TensorProduct.lift β) (y n)
  rw [hys n, map_sum] at h
  refine ((congrArg (fun δ => TangleSpace.splitMap _ δ (y n))
    (LinearMap.ext₂ fun _ _ => rfl)).trans h.symm).trans (Finset.sum_congr rfl fun p _ => ?_)
  rw [TensorProduct.lift.tmul, openSeries, GradedCompletion.component_mk,
    GradedCompletion.component_mk]
  rfl

include hy in
/-- **A group-like series has excess zero over a component when its term of degree one has.** -/
theorem mem_eulerSpan_of_isSplitSquare (h0 : y 0 = of k _ (TangleDiagram.empty S))
    (hys : IsSplitSquare k y) {s : S}
    (h1 : y 1 ∈ eulerSpan k _ {s} 0) (d : ℕ) : y d ∈ eulerSpan k _ {s} 0 := by
  let : SetLike.GradedMonoid
      (fun _ : ℕ => eulerSpan k (fun _ : S => SiteKind.asterisk) {s} 0) :=
    { one_mem := one_mem_eulerSpan
      mul_mem := fun _ _ {a b} ha hb =>
        mul_mem_eulerSpan (x := a) (y := b) (p := 0) (q := 0) ha hb }
  rw [← allSymm_component_openSeries hy d, allSymm_mem_eulerSpan_iff,
    ← GradedCompletion.exp_log (component_zero_openSeries hy h0)]
  refine GradedCompletion.component_exp_mem
    (𝒮 := fun _ : ℕ => eulerSpan k (fun _ : S => SiteKind.asterisk) {s} 0) _ (fun e => ?_) d
  rcases e with _ | _ | e
  · rw [GradedCompletion.component_zero_log]; exact zero_mem _
  · rw [GradedCompletion.component_one_log, ← allSymm_mem_eulerSpan_iff,
      allSymm_component_openSeries]
    exact h1
  · exact connectedSpan_le_eulerSpan rfl (by omega) (component_log_openSeries_mem hy h0 hys _)

include hy hz in
/-- **Group-like series with one term of degree one and no legs at a component** differ by
excess one over it. -/
theorem sub_mem_eulerSpan_one_of_isSplitSquare (hy0 : y 0 = of k _ (TangleDiagram.empty S))
    (hz0 : z 0 = of k _ (TangleDiagram.empty S)) (hys : IsSplitSquare k y)
    (hzs : IsSplitSquare k z) (h1 : y 1 = z 1) {s : S}
    (hyf : ∀ d, y d ∈ Submodule.span k
      {x | ∃ D : TangleDiagram S, D.numLegs s = 0 ∧ x = of k _ D})
    (hzf : ∀ d, z d ∈ Submodule.span k
      {x | ∃ D : TangleDiagram S, D.numLegs s = 0 ∧ x = of k _ D}) (d : ℕ) :
    y d - z d ∈ eulerSpan k _ {s} 1 := by
  classical
  -- a vertex
  have hN : y d - z d ∈ eulerSpan k _ ∅ 1 := by
    have htop : ∀ u : TangleSpace k fun _ : S => SiteKind.asterisk,
        u ∈ eulerSpan k _ ∅ 0 := fun u => by
      induction u using TangleSpace.induction_on with
      | h0 => exact zero_mem _
      | hof D => exact of_mem_eulerSpan (by simp [ExceedsBy])
      | hadd a b ha hb => exact add_mem ha hb
      | hsmul c a ha => exact Submodule.smul_mem _ c ha
    rw [← allSymm_component_openSeries hy d, ← allSymm_component_openSeries hz d, ← map_sub,
      allSymm_mem_eulerSpan_iff, ← GradedCompletion.exp_log (component_zero_openSeries hy hy0),
      ← GradedCompletion.exp_log (component_zero_openSeries hz hz0),
      GradedCompletion.component_exp, GradedCompletion.component_exp, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [← smul_sub]
    refine Submodule.smul_mem _ _ (GradedCompletion.component_pow_sub_mem
      (fun u v hv => by simpa using mul_mem_eulerSpan (htop u) hv)
      (fun u v hv => by simpa using mul_mem_eulerSpan hv (htop u)) (d := d) (fun e _ => ?_) j d
      le_rfl)
    rcases e with _ | _ | e
    · rw [GradedCompletion.component_zero_log, GradedCompletion.component_zero_log, sub_self]
      exact zero_mem _
    · rw [GradedCompletion.component_one_log, GradedCompletion.component_one_log,
        ← allSymm_mem_eulerSpan_iff, map_sub, allSymm_component_openSeries,
        allSymm_component_openSeries, h1, sub_self]
      exact zero_mem _
    · exact sub_mem
        (connectedSpan_le_eulerSpan_one (by omega) (component_log_openSeries_mem hy hy0 hys _))
        (connectedSpan_le_eulerSpan_one (by omega) (component_log_openSeries_mem hz hz0 hzs _))
  -- no legs at the component
  let F := strandFree (k := k) (fun _ : S => SiteKind.interval) s (Or.inl rfl)
  have hfix : F (y d - z d) = y d - z d := by
    refine LinearMap.eqOn_span (f := F) (g := LinearMap.id) ?_ (sub_mem (hyf d) (hzf d))
    rintro _ ⟨D, hD, rfl⟩
    exact (strandFree_of _ _ _ D).trans (if_pos hD)
  rw [← hfix]
  refine eulerSpan_le_comap F (N := eulerSpan k _ {s} 1) (fun D hD => ?_) hN
  rw [strandFree_of]
  split_ifs with h
  · exact of_mem_eulerSpan (by simpa [ExceedsBy, h] using hD)
  · exact zero_mem _

end SkeinStructure.NullType

end
