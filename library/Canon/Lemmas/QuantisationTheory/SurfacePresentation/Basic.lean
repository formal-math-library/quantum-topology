/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.SurfaceTube
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The presentation of the flat connections of a surface is harmless

A flat connection in the sense of `KTheory.ConjugationTwisting.SurfaceConnection` is the same
thing as a homomorphism from the free group of the loops at the base point together with paths to
the outgoing circles.  A change of generators and paths is an automorphism of this free group
which carries the loop of each circle to a conjugate of the loop of a circle; the free group, the
two kinds of loops and the conjugators are all that it depends on.

## Main definitions

* `QuantisationTheory.SurfacePresentation.loopHom`: the holonomy of a loop at the base point.
* `QuantisationTheory.SurfacePresentation.PathChange`: a change of base point, paths and generators.
* `QuantisationTheory.SurfacePresentation.PathChange.homeomorph`: its action on flat connections.

## Main results

* `PathChange.outMap_homeomorph`, `PathChange.inMap_homeomorph`: it commutes with the restriction
  to the outgoing circles and, up to a gauge transformation at the incoming ones, with the
  restriction to those.
* `PathChange.homeomorph_smul`: it is equivariant for the relabelled gauge group.
-/

noncomputable section

namespace QuantisationTheory.SurfacePresentation

open KTheory KTheory.ConjugationTwisting
open FreeGroup (of lift lift_apply_of)

variable {G : Type*} [Group G] {g p m : ℕ}

/-- The free group of the loops at the base point: those of the handles, those around the incoming
circles and those around the outgoing circles after the first. -/
abbrev Loops (g p m : ℕ) : Type :=
  FreeGroup (SurfaceSlot g p m)

/-- The paths to the outgoing circles, the one to the first being constant. -/
def outPath (x : SurfaceConnection G g p m) : Fin (m + 1) → G :=
  Fin.cons 1 fun k => x.transport (.inr (.inr k))

/-- The holonomies of all the outgoing circles, at their own base points. -/
def outHolonomy (x : SurfaceConnection G g p m) : Fin (m + 1) → G :=
  Fin.cons x.headHolonomy x.tailHolonomy

/-- The holonomy of a loop at the base point. -/
def loopHom (x : SurfaceConnection G g p m) : Loops g p m →* G :=
  lift (Sum.elim (fun h => x.transport (.inl h)) (Sum.elim (fun j => x.transport (.inr (.inl j)))
    fun k => x.transport (.inr (.inr k)) * x.tailHolonomy k *
      (x.transport (.inr (.inr k)))⁻¹))

/-- The loop around an outgoing circle, the first given by the relation of the surface. -/
def outLoop : Fin (m + 1) → Loops g p m :=
  Fin.cons
    (((List.ofFn fun i : Fin g => of (.inl (.inl i)) * of (.inl (.inr i)) *
        (of (.inl (.inl i)))⁻¹ * (of (.inl (.inr i)))⁻¹).prod *
      (List.ofFn fun j : Fin p => (of (.inr (.inl j)))⁻¹).prod)⁻¹ *
      ((List.ofFn fun k : Fin m => of (.inr (.inr k))).prod)⁻¹)
    fun k => of (.inr (.inr k))

@[simp]
theorem outPath_zero (x : SurfaceConnection G g p m) : outPath x 0 = 1 :=
  rfl

@[simp]
theorem outPath_succ (x : SurfaceConnection G g p m) (k : Fin m) :
    outPath x k.succ = x.transport (.inr (.inr k)) :=
  rfl

@[simp]
theorem outHolonomy_succ (x : SurfaceConnection G g p m) (k : Fin m) :
    outHolonomy x k.succ = x.tailHolonomy k :=
  rfl

theorem loopHom_inl (x : SurfaceConnection G g p m) (h : Fin g ⊕ Fin g) :
    loopHom x (of (.inl h)) = x.transport (.inl h) :=
  lift_apply_of

theorem loopHom_inLoop (x : SurfaceConnection G g p m) (j : Fin p) :
    loopHom x (of (.inr (.inl j))) = x.transport (.inr (.inl j)) :=
  lift_apply_of

/-- The loop around an outgoing circle has the holonomy of that circle, carried back along the
path. -/
theorem loopHom_outLoop (x : SurfaceConnection G g p m) (i : Fin (m + 1)) :
    loopHom x (outLoop i) = outPath x i * outHolonomy x i * (outPath x i)⁻¹ := by
  induction i using Fin.cases with
  | succ k => exact lift_apply_of
  | zero =>
    simp [outLoop, outPath, outHolonomy, loopHom, SurfaceConnection.headHolonomy, map_list_prod,
      List.map_ofFn, Function.comp_def]

/-- Two connections with the same handles, circles and paths are equal. -/
theorem connection_ext {x y : SurfaceConnection G g p m}
    (hl : ∀ h, x.transport (.inl h) = y.transport (.inl h))
    (hi : ∀ j, x.transport (.inr (.inl j)) = y.transport (.inr (.inl j)))
    (hp : ∀ k, outPath x k = outPath y k)
    (hd : ∀ k, x.tailHolonomy k = y.tailHolonomy k) : x = y := by
  refine Prod.ext (funext fun s => ?_) (funext hd)
  rcases s with h | j | k
  exacts [hl h, hi j, hp k.succ]

theorem outPath_smul (u : Fin (m + 1) → G) (x : SurfaceConnection G g p m) (i : Fin (m + 1)) :
    outPath (u • x) i = u 0 * outPath x i * (u i)⁻¹ := by
  induction i using Fin.cases with
  | zero => simp
  | succ k => rfl

theorem outHolonomy_smul (u : Fin (m + 1) → G) (x : SurfaceConnection G g p m) (i : Fin (m + 1)) :
    outHolonomy (u • x) i = u i * outHolonomy x i * (u i)⁻¹ := by
  induction i using Fin.cases with
  | zero => exact SurfaceConnection.headHolonomy_smul u x
  | succ k => rfl

/-- A gauge transformation conjugates the holonomy of a loop by its value at the base point. -/
theorem loopHom_smul (u : Fin (m + 1) → G) (x : SurfaceConnection G g p m) (w : Loops g p m) :
    loopHom (u • x) w = u 0 * loopHom x w * (u 0)⁻¹ := by
  suffices h : loopHom (u • x) = (MulAut.conj (u 0)).toMonoidHom.comp (loopHom x) from
    DFunLike.congr_fun h w
  refine FreeGroup.ext_hom _ _ fun s => ?_
  change loopHom (u • x) (of s) = u 0 * loopHom x (of s) * (u 0)⁻¹
  rcases s with h | j | k
  · rw [loopHom_inl, loopHom_inl]; rfl
  · rw [loopHom_inLoop, loopHom_inLoop]; rfl
  · have e : ∀ y : SurfaceConnection G g p m, loopHom y (of (.inr (.inr k))) =
        outPath y k.succ * outHolonomy y k.succ * (outPath y k.succ)⁻¹ :=
      fun y => loopHom_outLoop y k.succ
    rw [e, e, outPath_smul, outHolonomy_smul]
    group

/-- A change of base point, paths and generators: an automorphism of the free group of loops
which sends the loop around each circle to a conjugate of the loop around a circle of the same
kind. -/
structure PathChange (g p m : ℕ) where
  /-- The new loops, in terms of the old ones. -/
  loops : Loops g p m ≃* Loops g p m
  /-- The old name of each new outgoing circle. -/
  outPerm : Equiv.Perm (Fin (m + 1))
  /-- The old name of each new incoming circle. -/
  inPerm : Equiv.Perm (Fin p)
  /-- The loops by which the new paths to the outgoing circles differ from the old. -/
  outShift : Fin (m + 1) → Loops g p m
  /-- The loops by which the new paths to the incoming circles differ from the old. -/
  inShift : Fin p → Loops g p m
  loops_outLoop : ∀ i, loops (outLoop i) = outShift i * outLoop (outPerm i) * (outShift i)⁻¹
  loops_inLoop : ∀ j, loops (of (.inr (.inl j))) =
    inShift j * of (.inr (.inl (inPerm j))) * (inShift j)⁻¹

namespace PathChange

/-- The transport from the new base point to the old one. -/
def base (c : PathChange g p m) (x : SurfaceConnection G g p m) : G :=
  loopHom x (c.outShift 0) * outPath x (c.outPerm 0)

/-- The connection read in the new presentation. -/
def apply (c : PathChange g p m) (x : SurfaceConnection G g p m) : SurfaceConnection G g p m :=
  (Sum.elim (fun h => (c.base x)⁻¹ * loopHom x (c.loops (of (.inl h))) * c.base x)
    (Sum.elim (fun j => (c.base x)⁻¹ * loopHom x (c.loops (of (.inr (.inl j)))) * c.base x)
      fun k => (c.base x)⁻¹ * loopHom x (c.outShift k.succ) * outPath x (c.outPerm k.succ)),
    fun k => outHolonomy x (c.outPerm k.succ))

theorem outPath_apply (c : PathChange g p m) (x : SurfaceConnection G g p m) (i : Fin (m + 1)) :
    outPath (c.apply x) i = (c.base x)⁻¹ * loopHom x (c.outShift i) * outPath x (c.outPerm i) := by
  induction i using Fin.cases with
  | succ k => rfl
  | zero => simp [base, mul_assoc]

/-- The new holonomy of a loop is the old one, seen from the new base point. -/
theorem loopHom_apply (c : PathChange g p m) (x : SurfaceConnection G g p m) (w : Loops g p m) :
    loopHom (c.apply x) w = (c.base x)⁻¹ * loopHom x (c.loops w) * c.base x := by
  suffices h : loopHom (c.apply x) =
      (MulAut.conj (c.base x)⁻¹).toMonoidHom.comp ((loopHom x).comp c.loops.toMonoidHom) by
    simpa using DFunLike.congr_fun h w
  refine FreeGroup.ext_hom _ _ fun s => ?_
  change loopHom (c.apply x) (of s) =
    (c.base x)⁻¹ * loopHom x (c.loops (of s)) * ((c.base x)⁻¹)⁻¹
  rw [inv_inv]
  rcases s with h | j | k
  · exact loopHom_inl _ h
  · exact loopHom_inLoop _ j
  · refine (loopHom_outLoop (c.apply x) k.succ).trans ?_
    change _ = (c.base x)⁻¹ * loopHom x (c.loops (outLoop k.succ)) * c.base x
    rw [c.loops_outLoop, map_mul, map_mul, map_inv, loopHom_outLoop, outPath_apply]
    change _ * outHolonomy x (c.outPerm k.succ) * _ = _
    group

/-- The circles keep their holonomies. -/
theorem outHolonomy_apply (c : PathChange g p m) (x : SurfaceConnection G g p m)
    (i : Fin (m + 1)) : outHolonomy (c.apply x) i = outHolonomy x (c.outPerm i) := by
  induction i using Fin.cases with
  | succ k => rfl
  | zero =>
    have h := loopHom_outLoop (c.apply x) 0
    rw [loopHom_apply, c.loops_outLoop, map_mul, map_mul, map_inv, loopHom_outLoop] at h
    simp only [outPath_zero, one_mul, inv_one, mul_one] at h
    rw [← h, base]
    group

/-- The conjugator between the old and the new holonomy of an incoming circle. -/
def inConj (c : PathChange g p m) (x : SurfaceConnection G g p m) (j : Fin p) : G :=
  (c.base x)⁻¹ * loopHom x (c.inShift j)

/-- The incoming holonomies change by a gauge transformation at those circles. -/
theorem transport_in_apply (c : PathChange g p m) (x : SurfaceConnection G g p m) (j : Fin p) :
    (c.apply x).transport (.inr (.inl j)) =
      c.inConj x j * x.transport (.inr (.inl (c.inPerm j))) * (c.inConj x j)⁻¹ := by
  change (c.base x)⁻¹ * loopHom x (c.loops (of (.inr (.inl j)))) * c.base x = _
  rw [c.loops_inLoop, map_mul, map_mul, map_inv, loopHom_inLoop, inConj]
  group

theorem base_smul (c : PathChange g p m) (u : Fin (m + 1) → G) (x : SurfaceConnection G g p m) :
    c.base (u • x) = u 0 * c.base x * (u (c.outPerm 0))⁻¹ := by
  rw [base, base, loopHom_smul, outPath_smul]
  group

/-- The gauge transformation at the incoming circles is natural. -/
theorem inConj_smul (c : PathChange g p m) (u : Fin (m + 1) → G) (x : SurfaceConnection G g p m)
    (j : Fin p) : c.inConj (u • x) j = u (c.outPerm 0) * c.inConj x j * (u 0)⁻¹ := by
  rw [inConj, inConj, base_smul, loopHom_smul]
  group

/-- A change of presentation is equivariant for the relabelled gauge group. -/
theorem apply_smul (c : PathChange g p m) (u : Fin (m + 1) → G) (x : SurfaceConnection G g p m) :
    c.apply (u • x) = (u ∘ c.outPerm) • c.apply x := by
  refine connection_ext (fun h => ?_) (fun j => ?_) (fun i => ?_) (fun k => ?_)
  · change (c.base (u • x))⁻¹ * loopHom (u • x) (c.loops (of (.inl h))) * c.base (u • x) =
      u (c.outPerm 0) * ((c.base x)⁻¹ * loopHom x (c.loops (of (.inl h))) * c.base x) *
        (u (c.outPerm 0))⁻¹
    rw [base_smul, loopHom_smul]
    group
  · change (c.base (u • x))⁻¹ * loopHom (u • x) (c.loops (of (.inr (.inl j)))) * c.base (u • x) =
      u (c.outPerm 0) * ((c.base x)⁻¹ * loopHom x (c.loops (of (.inr (.inl j)))) * c.base x) *
        (u (c.outPerm 0))⁻¹
    rw [base_smul, loopHom_smul]
    group
  · rw [outPath_apply, outPath_smul (u ∘ c.outPerm), outPath_apply, base_smul, loopHom_smul,
      outPath_smul]
    simp only [Function.comp_apply]
    group
  · exact outHolonomy_smul u x (c.outPerm k.succ)

/-- The reverse change of presentation. -/
def symm (c : PathChange g p m) : PathChange g p m where
  loops := c.loops.symm
  outPerm := c.outPerm.symm
  inPerm := c.inPerm.symm
  outShift i := (c.loops.symm (c.outShift (c.outPerm.symm i)))⁻¹
  inShift j := (c.loops.symm (c.inShift (c.inPerm.symm j)))⁻¹
  loops_outLoop i := by
    apply c.loops.injective
    simp [c.loops_outLoop, mul_assoc]
  loops_inLoop j := by
    apply c.loops.injective
    simp [c.loops_inLoop, mul_assoc]

theorem symm_symm (c : PathChange g p m) : c.symm.symm = c := by
  cases c
  simp [symm]

/-- Reversing the change gives the connection back. -/
theorem symm_apply_apply (c : PathChange g p m) (x : SurfaceConnection G g p m) :
    c.symm.apply (c.apply x) = x := by
  have hb : c.symm.base (c.apply x) = (c.base x)⁻¹ := by
    rw [base, loopHom_apply, outPath_apply]
    simp [symm, mul_assoc]
  have hl : ∀ w, (c.symm.base (c.apply x))⁻¹ * loopHom (c.apply x) (c.symm.loops w) *
      c.symm.base (c.apply x) = loopHom x w := by
    intro w
    rw [hb, loopHom_apply, show c.loops (c.symm.loops w) = w from c.loops.apply_symm_apply w]
    group
  refine connection_ext (fun h => (hl _).trans (loopHom_inl x h))
    (fun j => (hl _).trans (loopHom_inLoop x j)) (fun i => ?_) (fun k => ?_)
  · rw [outPath_apply, hb, loopHom_apply, outPath_apply]
    simp [symm, mul_assoc]
  · change outHolonomy (c.apply x) (c.outPerm.symm k.succ) = _
    rw [outHolonomy_apply, Equiv.apply_symm_apply, outHolonomy_succ]

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The holonomy of each loop is continuous in the connection. -/
theorem continuous_loopHom (w : Loops g p m) :
    Continuous fun x : SurfaceConnection G g p m => loopHom x w := by
  have ht : ∀ s, Continuous fun x : SurfaceConnection G g p m => x.transport s := fun s =>
    (continuous_apply s).comp continuous_fst
  have hd : ∀ k, Continuous fun x : SurfaceConnection G g p m => x.tailHolonomy k := fun k =>
    (continuous_apply k).comp continuous_snd
  have hof : ∀ s, Continuous fun x : SurfaceConnection G g p m => loopHom x (of s) := by
    intro s
    simp only [loopHom, lift_apply_of]
    rcases s with h | j | k
    exacts [ht _, ht _, ((ht _).mul (hd k)).mul (ht _).inv]
  induction w using FreeGroup.induction_on with
  | C1 => simpa using continuous_const
  | of s => exact hof s
  | inv_of s ih => simp only [map_inv]; exact ih.inv
  | mul a b ha hb => simp only [map_mul]; exact ha.mul hb

theorem continuous_apply' (c : PathChange g p m) :
    Continuous (c.apply : SurfaceConnection G g p m → SurfaceConnection G g p m) := by
  have hp : ∀ i, Continuous fun x : SurfaceConnection G g p m => outPath x i := by
    intro i
    induction i using Fin.cases with
    | zero => exact continuous_const
    | succ k =>
      exact (continuous_apply (Sum.inr (Sum.inr k) : SurfaceSlot g p m)).comp continuous_fst
  have hd : ∀ i, Continuous fun x : SurfaceConnection G g p m => outHolonomy x i := by
    intro i
    induction i using Fin.cases with
    | zero => exact SurfaceConnection.continuous_headHolonomy
    | succ k => exact (continuous_apply k).comp continuous_snd
  have hb : Continuous fun x : SurfaceConnection G g p m => c.base x :=
    (continuous_loopHom _).mul (hp _)
  refine (continuous_pi fun s => ?_).prodMk (continuous_pi fun k => hd _)
  rcases s with h | j | k
  exacts [(hb.inv.mul (continuous_loopHom _)).mul hb, (hb.inv.mul (continuous_loopHom _)).mul hb,
    (hb.inv.mul (continuous_loopHom _)).mul (hp _)]

/-- A change of presentation is a homeomorphism of the flat connections. -/
def homeomorph (c : PathChange g p m) :
    SurfaceConnection G g p m ≃ₜ SurfaceConnection G g p m where
  toFun := c.apply
  invFun := c.symm.apply
  left_inv := c.symm_apply_apply
  right_inv x := by simpa only [symm_symm] using c.symm.symm_apply_apply x
  continuous_toFun := c.continuous_apply'
  continuous_invFun := c.symm.continuous_apply'

/-- It is equivariant, the gauge group at the base points being relabelled. -/
theorem homeomorph_smul (c : PathChange g p m) (u : Fin (m + 1) → G)
    (x : SurfaceConnection G g p m) : c.homeomorph (u • x) = (u ∘ c.outPerm) • c.homeomorph x :=
  c.apply_smul u x

/-- It commutes with the restriction to the outgoing circles. -/
theorem outMap_homeomorph (c : PathChange g p m) (x : SurfaceConnection G g p m)
    (i : Fin (m + 1)) :
    (SurfaceConnection.outMap _ _ _ _).1 (c.homeomorph x) i =
      (SurfaceConnection.outMap _ _ _ _).1 x (c.outPerm i) := by
  have h : ∀ (y : SurfaceConnection G g p m) i,
      (SurfaceConnection.outMap _ _ _ _).1 y i = Conjugation.mk (outHolonomy y i) := fun y i => by
    induction i using Fin.cases <;> rfl
  rw [h, h]
  exact congrArg Conjugation.mk (c.outHolonomy_apply x i)

/-- It commutes with the restriction to the incoming circles up to the natural gauge
transformation `inConj`. -/
theorem inMap_homeomorph (c : PathChange g p m) (x : SurfaceConnection G g p m) (j : Fin p) :
    ((SurfaceConnection.inMap G g p m).1 (c.homeomorph x)).out j =
      c.inConj x j • ((SurfaceConnection.inMap G g p m).1 x).out (c.inPerm j) :=
  congrArg Conjugation.mk (c.transport_in_apply x j)

end PathChange

end QuantisationTheory.SurfacePresentation

end
