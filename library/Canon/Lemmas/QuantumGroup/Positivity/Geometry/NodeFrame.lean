/-
Echelon frames of the nodes of a configuration.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Kernel
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.Echelon

/-!
# Frames of the nodes

At given choices of one coordinate at every node and given parameters at the other coordinates a
node is a hyperplane in the node above it, with an echelon frame on its kernel set.  At a
coordinate of the node below the coefficient of the equation is the one for which the node
contains that node, at any other coordinate it is the parameter.

* `HodgeRiemann.Configuration.frame`, `HodgeRiemann.Configuration.space`
* `HodgeRiemann.Configuration.isEchelon_frame`
* `HodgeRiemann.Configuration.IsNested`: a node below lies in the node above.
* `HodgeRiemann.Configuration.lowSpace_le`: a node contains the node below.
* `HodgeRiemann.Configuration.space_eq_of_hyperplane`: the node as a given hyperplane.
-/

open Finset

noncomputable section

namespace HodgeRiemann.Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] (c : Configuration X V)

/-- The frame vectors of a node at choices and parameters. -/
def frame (pick : Fin c.numNodes → X) (z : Fin c.numNodes → X → ℂ) (r : Fin c.numNodes) :
    X → X → ℂ :=
  let b := pick r
  let upper : X → X → ℂ := match _h : c.up r with
    | none => fun a => Pi.single a 1
    | some s => frame pick z s
  let γ : X → ℂ := match _h : c.low r with
    | none => z r
    | some s => fun a =>
      if a ∈ c.kernel pick s then
        frame pick z s a b - ∑ x ∈ c.kernel pick r \ c.kernel pick s, frame pick z s a x * z r x
      else z r a
  fun a => upper a + γ a • upper b
termination_by r.val
decreasing_by all_goals first | exact c.up_lt r s _h | exact c.low_lt r s _h

/-- The frame vectors of an optional node, the unit vectors for the whole block. -/
def optFrame (pick : Fin c.numNodes → X) (z : Fin c.numNodes → X → ℂ) :
    Option (Fin c.numNodes) → X → X → ℂ
  | none => fun a => Pi.single a 1
  | some s => c.frame pick z s

/-- The coefficients of the equation of a node in the node above it. -/
def coefficient (pick : Fin c.numNodes → X) (z : Fin c.numNodes → X → ℂ) (r : Fin c.numNodes)
    (a : X) : ℂ :=
  if a ∈ c.lowSet pick (c.low r) then
    c.optFrame pick z (c.low r) a (pick r) -
      ∑ x ∈ c.kernel pick r \ c.lowSet pick (c.low r), c.optFrame pick z (c.low r) a x * z r x
  else z r a

/-- The space of an optional node of the block `v`, the whole block for `none`. -/
def space (pick : Fin c.numNodes → X) (z : Fin c.numNodes → X → ℂ) (v : V)
    (o : Option (Fin c.numNodes)) : Submodule ℂ (X → ℂ) :=
  echelonSpace (c.upSet pick v o) (c.optFrame pick z o)

/-- The space of an optional node, zero for `none`. -/
def lowSpace (pick : Fin c.numNodes → X) (z : Fin c.numNodes → X → ℂ)
    (o : Option (Fin c.numNodes)) : Submodule ℂ (X → ℂ) :=
  echelonSpace (c.lowSet pick o) (c.optFrame pick z o)

/-- The node below a node lies in the node above it, at all choices and parameters. -/
def IsNested : Prop :=
  ∀ pick, c.IsPick pick → ∀ z r,
    c.lowSpace pick z (c.low r) ≤ c.space pick z (c.nodeBlock r) (c.up r)

variable {c} {pick pick' : Fin c.numNodes → X} {z z' : Fin c.numNodes → X → ℂ}

theorem lowSpace_none : c.lowSpace pick z none = ⊥ := by
  refine eq_bot_iff.2 fun y hy => ?_
  simpa [lowSet] using mem_echelonSpace.1 hy

theorem lowSpace_some {r : Fin c.numNodes} :
    c.lowSpace pick z (some r) = c.space pick z (c.nodeBlock r) (some r) := rfl

theorem frame_eq (r : Fin c.numNodes) (a : X) : c.frame pick z r a =
    c.optFrame pick z (c.up r) a +
      c.coefficient pick z r a • c.optFrame pick z (c.up r) (pick r) := by
  rw [frame, coefficient]
  rcases hu : c.up r with _ | t <;> rcases hl : c.low r with _ | s <;>
    simp only [optFrame, lowSet, Finset.notMem_empty, if_false] <;> rfl

theorem coefficient_of_notMem {r : Fin c.numNodes} {a : X}
    (ha : a ∉ c.lowSet pick (c.low r)) : c.coefficient pick z r a = z r a := by
  rw [coefficient, if_neg ha]

theorem space_some_eq (r : Fin c.numNodes) (v : V) : c.space pick z v (some r) =
    echelonSpace ((c.upSet pick (c.nodeBlock r) (c.up r)).erase (pick r))
      (fun a => c.optFrame pick z (c.up r) a +
        c.coefficient pick z r a • c.optFrame pick z (c.up r) (pick r)) := by
  rw [space, upSet, kernel_eq]
  congr 1
  exact funext fun a => frame_eq r a

omit [Fintype X] in
theorem isEchelon_single (K : Finset X) : IsEchelon K fun a => (Pi.single a 1 : X → ℂ) :=
  fun _ _ _ _ => rfl

theorem isEchelon_frame (hpick : c.IsPick pick) :
    ∀ r, IsEchelon (c.kernel pick r) (c.frame pick z r) := by
  intro r
  induction r using WellFoundedLT.induction with
  | _ r ih =>
    have hb := (Finset.mem_sdiff.1 (hpick r)).1
    have hu : IsEchelon (c.upSet pick (c.nodeBlock r) (c.up r)) (c.optFrame pick z (c.up r)) := by
      rcases h : c.up r with _ | s
      · exact isEchelon_single _
      · exact ih s (c.up_lt r s h)
    intro a ha x hx
    rw [kernel_eq] at ha hx
    rw [frame_eq]
    exact hu.hyperplane hb (c.coefficient pick z r) a ha x hx

theorem isEchelon_upSet (hpick : c.IsPick pick) (v : V) :
    ∀ o, IsEchelon (c.upSet pick v o) (c.optFrame pick z o)
  | none => isEchelon_single _
  | some s => isEchelon_frame hpick s

theorem isEchelon_lowSet (hpick : c.IsPick pick) :
    ∀ o, IsEchelon (c.lowSet pick o) (c.optFrame pick z o)
  | none => fun a ha => absurd ha (Finset.notMem_empty a)
  | some s => isEchelon_frame hpick s

theorem mem_space_iff (hpick : c.IsPick pick) {r : Fin c.numNodes} {y : X → ℂ} {v : V} :
    y ∈ c.space pick z v (some r) ↔ y ∈ c.space pick z (c.nodeBlock r) (c.up r) ∧
      y (pick r) = ∑ a ∈ c.kernel pick r, c.coefficient pick z r a * y a := by
  rw [space_some_eq, kernel_eq]
  exact (isEchelon_upSet hpick _ _).mem_hyperplane_iff (Finset.mem_sdiff.1 (hpick r)).1 _

theorem space_le_up (hpick : c.IsPick pick) (r : Fin c.numNodes) :
    c.space pick z (c.nodeBlock r) (some r) ≤ c.space pick z (c.nodeBlock r) (c.up r) :=
  fun _ hy => ((mem_space_iff hpick).1 hy).1

/-- A node contains the node below it. -/
theorem lowSpace_le (h : c.IsValid) (hn : c.IsNested) (hpick : c.IsPick pick)
    (r : Fin c.numNodes) :
    c.lowSpace pick z (c.low r) ≤ c.space pick z (c.nodeBlock r) (some r) := by
  have hL := isEchelon_lowSet (z := z) hpick (c.low r)
  refine echelonSpace_le fun a ha => (mem_space_iff hpick).2
    ⟨hn pick hpick z r (hL.mem ha), ?_⟩
  rw [← Finset.sum_sdiff (lowSet_subset_kernel h hpick r), add_comm]
  have h1 : ∑ x ∈ c.lowSet pick (c.low r),
      c.coefficient pick z r x * c.optFrame pick z (c.low r) a x = c.coefficient pick z r a := by
    rw [Finset.sum_eq_single a]
    · rw [hL a ha a ha, Pi.single_eq_same, mul_one]
    · intro x hx hxa
      rw [hL a ha x hx, Pi.single_eq_of_ne hxa, mul_zero]
    · exact fun h => absurd ha h
  have h2 : ∀ x ∈ c.kernel pick r \ c.lowSet pick (c.low r),
      c.coefficient pick z r x * c.optFrame pick z (c.low r) a x =
        c.optFrame pick z (c.low r) a x * z r x := fun x hx => by
    rw [coefficient_of_notMem (Finset.mem_sdiff.1 hx).2, mul_comm]
  rw [h1, Finset.sum_congr rfl h2, coefficient, if_pos ha, sub_add_cancel]

/-- The node is a given subspace of the node above that contains the node below and has its
coordinates in the kernel set free, if the parameters are read off its frame. -/
theorem space_eq_of_hyperplane (h : c.IsValid) (hpick : c.IsPick pick) {r : Fin c.numNodes}
    {S : Submodule ℂ (X → ℂ)} (hS : S ≤ c.space pick z (c.nodeBlock r) (c.up r))
    (hlow : c.lowSpace pick z (c.low r) ≤ S) {e : X → X → ℂ}
    (he : IsEchelon (c.kernel pick r) e) (heS : echelonSpace (c.kernel pick r) e = S)
    (hz : ∀ a ∈ c.kernel pick r \ c.lowSet pick (c.low r), z r a = e a (pick r)) :
    c.space pick z (c.nodeBlock r) (some r) = S := by
  have hK := lowSet_subset_kernel h hpick r
  have hL := isEchelon_lowSet (z := z) hpick (c.low r)
  have hγ : ∀ a ∈ c.kernel pick r, c.coefficient pick z r a = e a (pick r) := fun a ha => by
    by_cases hl : a ∈ c.lowSet pick (c.low r)
    · have hmem : c.optFrame pick z (c.low r) a ∈ echelonSpace (c.kernel pick r) e :=
        heS ▸ hlow (hL.mem hl)
      have hexp := congrFun (mem_echelonSpace.1 hmem) (pick r)
      rw [Finset.sum_apply, ← Finset.sum_sdiff hK] at hexp
      have h1 : ∑ x ∈ c.lowSet pick (c.low r),
          (c.optFrame pick z (c.low r) a x • e x) (pick r) = e a (pick r) := by
        rw [Finset.sum_eq_single a]
        · rw [hL a hl a hl, Pi.single_eq_same, one_smul]
        · intro x hx hxa
          rw [hL a hl x hx, Pi.single_eq_of_ne hxa, zero_smul, Pi.zero_apply]
        · exact fun h => absurd hl h
      rw [h1] at hexp
      rw [coefficient, if_pos hl, hexp, add_comm]
      refine sub_eq_of_eq_add (congrArg _ (Finset.sum_congr rfl fun x hx => ?_))
      rw [Pi.smul_apply, smul_eq_mul, hz x hx]
    · rw [coefficient_of_notMem hl, hz a (Finset.mem_sdiff.2 ⟨ha, hl⟩)]
  refine le_antisymm ?_ fun y hy => (mem_space_iff hpick).2 ⟨hS hy, ?_⟩
  · refine echelonSpace_le fun a ha => ?_
    change a ∈ c.kernel pick r at ha
    have hmem : e a ∈ S := heS ▸ he.mem ha
    have heq : c.frame pick z r a = e a := by
      refine IsEchelon.eq_of_mem (K := c.upSet pick (c.nodeBlock r) (c.up r))
        (space_le_up hpick r ((isEchelon_frame hpick r).mem ha)) (hS hmem) fun x hx => ?_
      by_cases hxb : x = pick r
      · subst hxb
        have hu := isEchelon_upSet (z := z) hpick (c.nodeBlock r) (c.up r)
        have ha' : a ∈ c.upSet pick (c.nodeBlock r) (c.up r) :=
          Finset.mem_of_mem_erase (kernel_eq c pick r ▸ ha)
        have hne : pick r ≠ a := (Finset.ne_of_mem_erase (kernel_eq c pick r ▸ ha)).symm
        simp [frame_eq, hu a ha' _ hx, hu _ hx _ hx, Pi.single_eq_of_ne hne, hγ a ha]
      · have hxK : x ∈ c.kernel pick r := by rw [kernel_eq]; exact Finset.mem_erase.2 ⟨hxb, hx⟩
        rw [isEchelon_frame hpick r a ha x hxK, he a ha x hxK]
    change c.optFrame pick z (some r) a ∈ S
    exact (congrArg (· ∈ S) heq).mpr hmem
  · have hexp := congrFun (mem_echelonSpace.1 (heS.symm ▸ hy : y ∈ echelonSpace _ e)) (pick r)
    rw [hexp, Finset.sum_apply]
    exact Finset.sum_congr rfl fun a ha => by rw [Pi.smul_apply, smul_eq_mul, hγ a ha, mul_comm]

end HodgeRiemann.Configuration
