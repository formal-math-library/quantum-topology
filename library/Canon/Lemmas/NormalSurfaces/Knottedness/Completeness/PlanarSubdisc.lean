/-
Faces of a planar map with connected rest are open discs.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.PlanarPotential
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Discs inside a planar map

Let a permutation go round the faces of a connected planar map and an involution change the side
of an edge. A set of faces that is connected across its inner edges, and whose rest is connected
in the same way, is an open disc: its faces and inner vertices are one more than its inner edges.
A connected set of faces that avoids a face lies beside such a disc, cut off by a part of its
frontier.

## Main definitions

* `NormalSurfaces.Knottedness.faceJoinSetoid`: joining within a set of faces and within the rest.

## Main results

* `NormalSurfaces.Knottedness.card_inner_of_planar`: the count of a disc of faces.
* `NormalSurfaces.Knottedness.exists_faceDisc`: such a set beside a connected one.
* `NormalSurfaces.Knottedness.exists_faceValue_of_planar`: edges orthogonal to all values at the
  vertices are the changes of values on the faces.
-/

namespace NormalSurfaces.Knottedness

open Equiv

variable {X : Type*}

/-- Joining along faces and across edges, within a set and within the rest. -/
def faceJoinSetoid (a b : Perm X) (H : X → Prop) : Setoid X :=
  Relation.EqvGen.setoid fun x y => (H x ↔ H y) ∧ (y = a x ∨ y = b x)

variable {a b : Perm X} {H : X → Prop}

/-- Steps keep a value if it does not change along faces and edges on one side. -/
theorem eq_of_faceJoinSetoid {B : Type*} {f : X → B} {x y : X}
    (h : faceJoinSetoid a b H x y)
    (hf : ∀ u, (H u ↔ H x) → f (a u) = f u ∧ ((H (b u) ↔ H x) → f (b u) = f u)) : f x = f y := by
  have key : ∀ u v, faceJoinSetoid a b H u v →
      (H u ↔ H v) ∧ ((H u ↔ H x) → f u = f v) := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      obtain ⟨hH, rfl | rfl⟩ := huv
      · exact ⟨hH, fun hu => ((hf u hu).1).symm⟩
      · exact ⟨hH, fun hu => ((hf u hu).2 (hH.symm.trans hu)).symm⟩
    | refl u => exact ⟨Iff.rfl, fun _ => rfl⟩
    | symm u v _ ih => exact ⟨ih.1.symm, fun hv => (ih.2 (ih.1.trans hv)).symm⟩
    | trans u v w _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hu => (ih.2 hu).trans (ih'.2 (ih.1.symm.trans hu))⟩
  exact (key x y h).2 Iff.rfl

/-- The classes of a permutation that lie in a set. -/
private abbrev InnerClass (p : Perm X) (H : X → Prop) :=
  {q : Quotient (Perm.SameCycle.setoid p) // ∀ x, Quotient.mk _ x = q → H x}

/-- Values on the classes of a permutation in a set as values on the elements, zero elsewhere. -/
private noncomputable def innerExt (p : Perm X) (H : X → Prop) :
    (InnerClass p H → ZMod 2) →ₗ[ZMod 2] X → ZMod 2 :=
  LinearMap.funLeft _ _ (Quotient.mk (Perm.SameCycle.setoid p)) ∘ₗ
    Function.ExtendByZero.linearMap _ Subtype.val

/-- The changes along `s` of values on inner classes of `p`, read on the inner classes of `b`. -/
private noncomputable def innerChange (p s b : Perm X) (H : X → Prop) :
    (InnerClass p H → ZMod 2) →ₗ[ZMod 2] InnerClass b H → ZMod 2 :=
  (LinearMap.funLeft _ _ (fun e => e.1.out) + LinearMap.funLeft _ _ (fun e => s e.1.out)) ∘ₗ
    innerExt p H

/-- A class in the set has the value given to it. -/
private theorem innerExt_mk {p : Perm X} (g : InnerClass p H → ZMod 2) {x : X}
    (hx : ∀ z, Quotient.mk (Perm.SameCycle.setoid p) z = Quotient.mk _ x → H z) :
    innerExt p H g x = g ⟨Quotient.mk _ x, hx⟩ :=
  Subtype.val_injective.extend_apply g (0 : Quotient (Perm.SameCycle.setoid p) → ZMod 2)
    ⟨Quotient.mk _ x, hx⟩

/-- A class that leaves the set has value zero. -/
private theorem innerExt_of_not {p : Perm X} (g : InnerClass p H → ZMod 2) {x z : X}
    (hz : Quotient.mk (Perm.SameCycle.setoid p) z = Quotient.mk _ x) (hH : ¬ H z) :
    innerExt p H g x = 0 :=
  Function.extend_apply' g (0 : Quotient (Perm.SameCycle.setoid p) → ZMod 2) (Quotient.mk _ x)
    fun ⟨q, hq⟩ => hH (q.2 z (hz.trans hq.symm))

/-- The extended values are constant on classes. -/
private theorem innerExt_congr {p : Perm X} (g : InnerClass p H → ZMod 2) {x z : X}
    (h : p.SameCycle x z) : innerExt p H g x = innerExt p H g z :=
  congrArg (Function.extend Subtype.val g (0 : Quotient (Perm.SameCycle.setoid p) → ZMod 2))
    (Quotient.sound h)

/-- A change is the sum of the values at the ends. -/
private theorem innerChange_apply {p s : Perm X} (g : InnerClass p H → ZMod 2)
    (e : InnerClass b H) :
    innerChange p s b H g e = innerExt p H g e.1.out + innerExt p H g (s e.1.out) :=
  rfl

/-- A change is read at either element of the edge. -/
private theorem innerChange_mk [Finite X] (hb : ∀ x, b (b x) = x) {p s : Perm X}
    (g : InnerClass p H → ZMod 2) {x : X}
    (hs : innerExt p H g (b x) + innerExt p H g (s (b x)) =
      innerExt p H g x + innerExt p H g (s x))
    (hx : ∀ z, Quotient.mk (Perm.SameCycle.setoid b) z = Quotient.mk _ x → H z) :
    innerChange p s b H g ⟨Quotient.mk _ x, hx⟩ = innerExt p H g x + innerExt p H g (s x) := by
  show innerExt p H g (Quotient.mk (Perm.SameCycle.setoid b) x).out +
    innerExt p H g (s (Quotient.mk (Perm.SameCycle.setoid b) x).out) = _
  rcases (sameCycle_iff_of_involutive hb).1
    (Quotient.mk_out (s := Perm.SameCycle.setoid b) x).symm with e | e <;> rw [e]
  exact hs

/-- The changes of values at vertices at either side of an edge agree. -/
private theorem innerExt_side (hb : ∀ x, b (b x) = x) (g : InnerClass (a * b) H → ZMod 2)
    (x : X) : innerExt (a * b) H g (b x) = innerExt (a * b) H g (a x) :=
  innerExt_congr g ⟨1, by simp [hb]⟩

/-- Both sides of an edge in the set lie in it. -/
private theorem mem_of_innerEdge (hb : ∀ x, b (b x) = x) (e : InnerClass b H) :
    H e.1.out ∧ H (b e.1.out) :=
  ⟨e.2 _ e.1.out_eq, e.2 _ (Eq.trans
    (Quotient.sound (s := Perm.SameCycle.setoid b) ⟨1, by simp [hb]⟩) e.1.out_eq)⟩

/-- A face has one value, and a face in the set lies in it. -/
private theorem innerExt_face [Finite X] (hHa : ∀ x, H (a x) ↔ H x) (g : InnerClass a H → ZMod 2)
    {x : X} (hx : H x) : ∃ h, innerExt a H g x = g ⟨Quotient.mk _ x, h⟩ ∧
      innerExt a H g (a x) = innerExt a H g x := by
  have h : ∀ z, Quotient.mk (Perm.SameCycle.setoid a) z = Quotient.mk _ x → H z := fun z hz =>
    (Iff.of_eq (Perm.sameCycle_setoid_le_of_step a (Setoid.ker H)
      (fun u => propext (hHa u).symm) (Quotient.exact hz) :)).2 hx
  exact ⟨h, innerExt_mk g h, (innerExt_congr g ⟨1, by simp⟩).symm⟩

variable [Fintype X]

open Classical in
/-- A sum over the edges in the set as a sum over their sides. -/
private theorem sum_mul_innerExt (hb : ∀ x, b (b x) = x) (hne : ∀ x, b x ≠ x)
    (G : InnerClass b H → ZMod 2) (f : X → ZMod 2) :
    ∑ x, f x * innerExt b H G x = G ⬝ᵥ fun e => f e.1.out + f (b e.1.out) := by
  let edge : X → Quotient (Perm.SameCycle.setoid b) := Quotient.mk _
  have hfib : ∀ q, ({x | edge x = q} : Finset X) = {q.out, b q.out} := by
    refine fun q => Finset.ext fun x => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hx => ?_, ?_⟩
    · exact (sameCycle_iff_of_involutive hb).1 (Quotient.exact (q.out_eq.trans hx.symm))
    · rintro (rfl | rfl)
      · exact q.out_eq
      · exact (Quotient.sound (s := Perm.SameCycle.setoid b) ⟨1, by simp [hb]⟩).trans q.out_eq
  rw [← Finset.sum_fiberwise Finset.univ edge, dotProduct,
    ← Finset.sum_subset (s₁ := Finset.univ.filter fun q => ∀ x, edge x = q → H x)
      (Finset.subset_univ _) fun q _ hq => Finset.sum_eq_zero fun x hx => ?_,
    Finset.sum_subtype (p := fun q => ∀ x, edge x = q → H x) _ (fun q => by simp)]
  · refine Finset.sum_congr rfl fun e _ => ?_
    have hout : innerExt b H G e.1.out = G e := by
      rw [innerExt_mk G (fun z hz => e.2 z (hz.trans e.1.out_eq))]
      exact congrArg G (Subtype.ext e.1.out_eq)
    rw [hfib, Finset.sum_pair (hne _).symm,
      (innerExt_congr G ⟨1, by simp⟩ : innerExt b H G e.1.out = innerExt b H G (b e.1.out)).symm,
      hout]
    ring
  · obtain ⟨z, hz, hzH⟩ : ∃ z, edge z = q ∧ ¬ H z := by simpa using hq
    rw [innerExt_of_not G (hz.trans (Finset.mem_filter.1 hx).2.symm) hzH, mul_zero]

/-- Values at inner vertices are found from their changes. -/
private theorem injective_vertexChange (hb : ∀ x, b (b x) = x)
    (hconn : ∀ x y, (Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid b) x y)
    (hHa : ∀ x, H (a x) ↔ H x) {y₀ : X} (hy₀ : ¬ H y₀) :
    Function.Injective (innerChange (a * b) a b H) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  have hside := innerExt_side hb g
  have hback : ∀ z, innerExt (a * b) H g z = innerExt (a * b) H g (a (b z)) := fun z => by
    simpa only [hb] using hside (b z)
  have hstep : ∀ z, innerExt (a * b) H g (a z) = innerExt (a * b) H g z := by
    intro z
    by_cases hz : ∀ u, Quotient.mk (Perm.SameCycle.setoid b) u = Quotient.mk _ z → H u
    · have h := congrFun hg ⟨_, hz⟩
      rw [innerChange_mk hb g (by rw [hside, ← hback, add_comm]) hz, Pi.zero_apply] at h
      exact (CharTwo.add_eq_zero.1 h).symm
    · by_cases hzH : H z
      · have hbz : ¬ H (b z) := fun h => hz fun u hu => by
          rcases (sameCycle_iff_of_involutive hb).1 (Quotient.exact hu.symm) with rfl | rfl <;>
            assumption
        rw [← hside, hback z, innerExt_of_not g rfl hbz,
          innerExt_of_not g rfl fun h => hbz ((hHa _).1 h)]
      · rw [innerExt_of_not g rfl hzH, innerExt_of_not g rfl fun h => hzH ((hHa z).1 h)]
  funext q
  obtain ⟨x, hx⟩ := Quotient.exists_rep q.1
  have hin := fun z hz => q.2 z (Eq.trans hz hx)
  rw [show q = ⟨Quotient.mk _ x, hin⟩ from Subtype.ext hx.symm, ← innerExt_mk g hin,
    eq_of_forall_apply hconn (f := innerExt (a * b) H g) hstep
      (fun u => (hside u).trans (hstep u)) x y₀]
  exact innerExt_of_not g rfl hy₀

/-- Only the constants have no change across the edges in the set. -/
private theorem ker_faceChange (hb : ∀ x, b (b x) = x) (hHa : ∀ x, H (a x) ↔ H x)
    (hjoin : ∀ x y, (H x ↔ H y) → faceJoinSetoid a b H x y) {x₀ : X} (hx₀ : H x₀) :
    LinearMap.ker (innerChange a b b H) = Submodule.span (ZMod 2) {fun _ => 1} := by
  refine le_antisymm (fun g hg => ?_) ?_
  · have hconst : ∀ x, H x → innerExt a H g x₀ = innerExt a H g x := fun x hx =>
      eq_of_faceJoinSetoid (hjoin x₀ x (iff_of_true hx₀ hx)) fun u hu => by
        obtain ⟨_, -, ha'⟩ := innerExt_face hHa g (hu.2 hx₀)
        refine ⟨ha', fun hbu => ?_⟩
        have h := congrFun (LinearMap.mem_ker.1 hg) ⟨Quotient.mk _ u, fun z hz => by
          rcases (sameCycle_iff_of_involutive hb).1 (Quotient.exact hz.symm) with rfl | rfl
          · exact hu.2 hx₀
          · exact hbu.2 hx₀⟩
        rw [innerChange_mk hb g (by rw [hb, add_comm]), Pi.zero_apply] at h
        exact (CharTwo.add_eq_zero.1 h).symm
    refine Submodule.mem_span_singleton.2 ⟨innerExt a H g x₀, funext fun q => ?_⟩
    obtain ⟨x, hx⟩ := Quotient.exists_rep q.1
    obtain ⟨_, he, -⟩ := innerExt_face hHa g (q.2 x hx)
    rw [hconst x (q.2 x hx), he]
    obtain rfl : q = ⟨_, by assumption⟩ := Subtype.ext hx.symm
    exact mul_one _
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    refine LinearMap.mem_ker.2 (funext fun e => ?_)
    have hone : ∀ {z}, H z → innerExt a H (fun _ => 1) z = 1 := fun hz =>
      let ⟨_, he, _⟩ := innerExt_face hHa _ hz
      he
    show innerExt a H (fun _ => 1) e.1.out + innerExt a H (fun _ => 1) (b e.1.out) = 0
    rw [hone (mem_of_innerEdge hb e).1, hone (mem_of_innerEdge hb e).2, CharTwo.add_self_eq_zero]

open Classical in
/-- Changes at inner vertices and across inner edges are orthogonal. -/
private theorem dotProduct_innerChange (hb : ∀ x, b (b x) = x) (hne : ∀ x, b x ≠ x)
    (hHa : ∀ x, H (a x) ↔ H x) (g : InnerClass (a * b) H → ZMod 2)
    (k : InnerClass a H → ZMod 2) :
    innerChange (a * b) a b H g ⬝ᵥ innerChange a b b H k = 0 := by
  have hside := innerExt_side hb g
  have hback : ∀ z, innerExt (a * b) H g z = innerExt (a * b) H g (a (b z)) := fun z => by
    simpa only [hb] using hside (b z)
  refine ((sum_mul_innerExt hb hne _ (innerExt a H k)).symm.trans
    (Finset.sum_congr rfl fun x _ => ?_)).trans
    (show ∑ x, innerExt a H k x * (innerExt (a * b) H g x + innerExt (a * b) H g (a x)) = 0 by
      simp only [mul_add, Finset.sum_add_distrib]
      refine CharTwo.add_eq_zero.2 (Fintype.sum_equiv a _ _ fun x => ?_).symm
      rw [innerExt_congr k (⟨1, by simp⟩ : a.SameCycle x (a x))])
  by_cases hx : ∀ z, Quotient.mk (Perm.SameCycle.setoid b) z = Quotient.mk _ x → H z
  · rw [innerExt_mk _ hx, innerChange_mk hb g (by rw [hside, ← hback, add_comm]) hx]
  · obtain ⟨u, hu, huH⟩ : ∃ u, Quotient.mk (Perm.SameCycle.setoid b) u = Quotient.mk _ x ∧
        ¬ H u := by simpa using hx
    rw [innerExt_of_not _ hu huH, mul_zero]
    by_cases hxH : H x
    · rcases (sameCycle_iff_of_involutive hb).1 (Quotient.exact hu.symm) with rfl | rfl
      · exact absurd hxH huH
      · rw [← hside, hback x, innerExt_of_not g rfl huH,
          innerExt_of_not g rfl fun h => huH ((hHa _).1 h), add_zero, mul_zero]
    · rw [innerExt_of_not k rfl hxH, zero_mul]

open Classical in
/-- Values on inner edges orthogonal to all changes across them are changes at inner vertices. -/
private theorem exists_vertexChange_eq (hb : ∀ x, b (b x) = x) (hne : ∀ x, b x ≠ x)
    (hconn : ∀ x y, (Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid b) x y)
    (hplanar : Nat.card (Quotient (Perm.SameCycle.setoid b)) + 2 ≤
      Nat.card (Quotient (Perm.SameCycle.setoid (a * b))) +
        Nat.card (Quotient (Perm.SameCycle.setoid a)))
    (hHa : ∀ x, H (a x) ↔ H x) (hjoin : ∀ x y, (H x ↔ H y) → faceJoinSetoid a b H x y)
    {y₀ : X} (hy₀ : ¬ H y₀) {G : InnerClass b H → ZMod 2}
    (hG : ∀ k, G ⬝ᵥ innerChange a b b H k = 0) :
    ∃ g, innerChange (a * b) a b H g = G := by
  obtain ⟨c, hcv, hcw⟩ := exists_vertexValue_of_planar hb hne hconn hplanar
    (w := innerExt b H G) (fun x => (innerExt_congr G ⟨1, by simp⟩).symm) fun f hf => by
      refine ((sum_mul_innerExt hb hne G f).trans ?_).trans (hG fun q => f q.1.out)
      refine congrArg (G ⬝ᵥ ·) (funext fun e => ?_)
      have hf' : ∀ {z}, H z → innerExt a H (fun q => f q.1.out) z = f z := fun {z} hz =>
        let ⟨_, he, _⟩ := innerExt_face hHa (fun q => f q.1.out) hz
        he.trans (Perm.sameCycle_setoid_le_of_step a (Setoid.ker f) (fun u => (hf u).symm)
          (Quotient.mk_out (s := Perm.SameCycle.setoid a) z) :)
      rw [innerChange_apply, hf' (mem_of_innerEdge hb e).1, hf' (mem_of_innerEdge hb e).2]
  have hcout : ∀ u, ¬ H u → c u = c y₀ := fun u hu =>
    eq_of_faceJoinSetoid (hjoin u y₀ (iff_of_false hu hy₀)) fun z hz => by
      have hzH : ¬ H z := fun h => hu (hz.1 h)
      have h := hcw z
      rw [innerExt_of_not G rfl hzH] at h
      have hca : c (a z) = c z := (CharTwo.add_eq_zero.1 h.symm).symm
      refine ⟨hca, fun _ => ?_⟩
      have := hcv (b z)
      rw [hb] at this
      exact this.symm.trans hca
  have hvc : ∀ {x z}, Quotient.mk (Perm.SameCycle.setoid (a * b)) z = Quotient.mk _ x →
      c z = c x := fun {x z} h =>
    (Perm.sameCycle_setoid_le_of_step (a * b) (Setoid.ker c) (fun u => (hcv u).symm)
      (Quotient.exact h) :)
  have hval : ∀ x, innerExt (a * b) H (fun q => c q.1.out + c y₀) x = c x + c y₀ := by
    intro x
    by_cases hx : ∀ z, Quotient.mk (Perm.SameCycle.setoid (a * b)) z = Quotient.mk _ x → H z
    · rw [innerExt_mk _ hx, hvc (Quotient.out_eq _)]
    · obtain ⟨z, hz, hzH⟩ : ∃ z, Quotient.mk (Perm.SameCycle.setoid (a * b)) z = Quotient.mk _ x ∧
          ¬ H z := by simpa using hx
      rw [innerExt_of_not _ hz hzH, ← hvc hz, hcout z hzH, CharTwo.add_self_eq_zero]
  refine ⟨fun q => c q.1.out + c y₀, funext fun e => ?_⟩
  rw [innerChange_apply]
  have hw : innerExt b H G e.1.out = G e :=
    (innerExt_mk G fun z hz => e.2 z (hz.trans e.1.out_eq)).trans
      (congrArg G (Subtype.ext e.1.out_eq))
  rw [hval, hval, ← hw, hcw]
  linear_combination CharTwo.add_self_eq_zero (c y₀)

/-- **A set of faces with connected rest is an open disc**: in a planar map its inner vertices and
its faces are one more than its inner edges. -/
theorem card_inner_of_planar (hb : ∀ x, b (b x) = x) (hne : ∀ x, b x ≠ x)
    (hconn : ∀ x y, (Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid b) x y)
    (hplanar : Nat.card (Quotient (Perm.SameCycle.setoid b)) + 2 ≤
      Nat.card (Quotient (Perm.SameCycle.setoid (a * b))) +
        Nat.card (Quotient (Perm.SameCycle.setoid a)))
    (hHa : ∀ x, H (a x) ↔ H x) (hjoin : ∀ x y, (H x ↔ H y) → faceJoinSetoid a b H x y)
    {x₀ y₀ : X} (hx₀ : H x₀) (hy₀ : ¬ H y₀) :
    Nat.card {q : Quotient (Perm.SameCycle.setoid (a * b)) // ∀ x, Quotient.mk _ x = q → H x} +
        Nat.card {q : Quotient (Perm.SameCycle.setoid a) // ∀ x, Quotient.mk _ x = q → H x} =
      Nat.card {q : Quotient (Perm.SameCycle.setoid b) // ∀ x, Quotient.mk _ x = q → H x} + 1 := by
  classical
  show Nat.card (InnerClass (a * b) H) + Nat.card (InnerClass a H) =
    Nat.card (InnerClass b H) + 1
  let δ := innerChange (a * b) a b H
  let τ := innerChange a b b H
  let dual := dotProductEquiv (ZMod 2) (InnerClass b H)
  have hrange : (LinearMap.range δ).map dual.toLinearMap =
      (LinearMap.range τ).dualAnnihilator := by
    refine le_antisymm ?_ fun φ hφ => ?_
    · rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      rw [Submodule.mem_dualAnnihilator]
      rintro _ ⟨k, rfl⟩
      exact dotProduct_innerChange hb hne hHa g k
    · rw [Submodule.mem_dualAnnihilator] at hφ
      obtain ⟨G, rfl⟩ := dual.surjective φ
      obtain ⟨g, hg⟩ := exists_vertexChange_eq hb hne hconn hplanar hHa hjoin hy₀
        fun k => hφ _ ⟨k, rfl⟩
      exact ⟨_, ⟨g, rfl⟩, congrArg dual hg⟩
  have h1 := LinearMap.finrank_range_of_inj (injective_vertexChange hb hconn hHa hy₀)
  have h2 := τ.finrank_range_add_finrank_ker
  obtain ⟨hF, -⟩ := innerExt_face hHa (0 : InnerClass a H → ZMod 2) hx₀
  have hone : (fun _ => 1 : InnerClass a H → ZMod 2) ≠ 0 := fun e =>
    one_ne_zero (congrFun e ⟨_, hF⟩)
  rw [show LinearMap.ker τ = _ from ker_faceChange hb hHa hjoin hx₀,
    finrank_span_singleton hone] at h2
  have h3 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range τ)
  rw [← hrange, LinearEquiv.finrank_map_eq] at h3
  simp only [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h1 h2 h3
  change Module.finrank (ZMod 2) (LinearMap.range δ) = _ at h1
  omega

/-- **A disc beside a connected set of faces.** A connected set of faces that avoids a face gives a
set of faces avoiding it too, inside or outside the given set, such that the set and the rest are
connected and every edge between the two is in the frontier of the given set. -/
theorem exists_faceDisc (hb : ∀ x, b (b x) = x)
    (hconn : ∀ x y, (Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid b) x y) {T : X → Prop}
    (hTa : ∀ x, T (a x) ↔ T x) (hT : ∀ x y, T x → T y → faceJoinSetoid a b T x y)
    {x₀ y₀ : X} (hx₀ : T x₀) (hy₀ : ¬ T y₀) :
    ∃ H : X → Prop, (∀ x, H (a x) ↔ H x) ∧ (∃ x, H x) ∧ ¬ H y₀ ∧
      (∀ x y, (H x ↔ H y) → faceJoinSetoid a b H x y) ∧
      (∀ x, H x → ¬ H (b x) → (T x ↔ ¬ T (b x))) ∧
      ((∀ x, H x → T x) ∨ ∀ x, H x → ¬ T x) := by
  classical
  let K := faceJoinSetoid a b T
  have hmem : ∀ {x y}, K x y → (T x ↔ T y) := fun {x y} h => by
    induction h with
    | rel _ _ h => exact h.1
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hKa : ∀ x y, K x (a y) ↔ K x y := fun x y =>
    have h : K y (a y) := Relation.EqvGen.rel _ _ ⟨(hTa y).symm, .inl rfl⟩
    ⟨fun hx => Setoid.trans' _ hx (Setoid.symm' _ h), fun hx => Setoid.trans' _ hx h⟩
  -- a join inside one class stays in it
  have lift : ∀ {H : X → Prop}, (∀ {x y}, K x y → (H x ↔ H y)) →
      ∀ {x y}, K x y → faceJoinSetoid a b H x y := by
    intro H hH x y h
    induction h with
    | rel u v h =>
      exact Relation.EqvGen.rel _ _ ⟨hH (Relation.EqvGen.rel _ _ h), h.2⟩
    | refl => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'
  -- each class outside is next to the set
  have hexit : ∀ x, ¬ T x → ∃ z, K x z ∧ T (b z) := by
    intro x hx
    by_contra hno
    have hclosed : ∀ z, K x z → K x (b z) := fun z hz => Setoid.trans' _ hz
      (Relation.EqvGen.rel _ _ ⟨iff_of_false ((hmem hz).not.1 hx)
        fun h => hno ⟨z, hz, h⟩, .inr rfl⟩)
    have h := eq_of_forall_apply hconn (f := K x) (fun z => propext (hKa x z))
      (fun z => propext ⟨fun hz => by simpa only [hb] using hclosed _ hz, hclosed z⟩) x x₀
    exact hx ((hmem (h ▸ Setoid.refl' _ x)).2 hx₀)
  -- the set, or a class outside it
  by_cases hrest : ∀ x, ¬ T x → K y₀ x
  · refine ⟨T, hTa, ⟨x₀, hx₀⟩, hy₀, fun x y hxy => ?_, fun x hx hbx => iff_of_true hx hbx,
      .inl fun _ hx => hx⟩
    by_cases hx : T x
    · exact hT x y hx (hxy.1 hx)
    · exact Setoid.trans' _ (Setoid.symm' _ (hrest x hx)) (hrest y fun h => hx (hxy.2 h))
  · obtain ⟨x₁, hx₁, hK⟩ : ∃ x, ¬ T x ∧ ¬ K y₀ x := by simpa using hrest
    have hH : ∀ {x y}, K x y → (K x₁ x ↔ K x₁ y) := fun h =>
      ⟨fun hx => Setoid.trans' _ hx h, fun hy => Setoid.trans' _ hy (Setoid.symm' _ h)⟩
    refine ⟨K x₁, fun x => hKa x₁ x, ⟨x₁, Setoid.refl' _ _⟩,
      fun h => hK (Setoid.symm' _ h), fun x y hxy => ?_, fun x hx hbx => ?_,
      .inr fun x hx => (hmem hx).not.1 hx₁⟩
    · by_cases hx : K x₁ x
      · exact lift hH (Setoid.trans' _ (Setoid.symm' _ hx) (hxy.1 hx))
      · have reach : ∀ u, ¬ K x₁ u → faceJoinSetoid a b (K x₁) x₀ u := by
          intro u hu
          by_cases huT : T u
          · exact lift hH (hT x₀ u hx₀ huT)
          · obtain ⟨z, hz, hbz⟩ := hexit u huT
            refine Setoid.trans' _ (lift hH (hT x₀ _ hx₀ hbz)) (Setoid.symm' _
              (Setoid.trans' _ (lift hH hz) (Relation.EqvGen.rel _ _ ⟨iff_of_false
                (fun h => hu ((hH hz).2 h)) (fun h => hx₁ ((hmem h).2 hbz)), .inr rfl⟩)))
        exact Setoid.trans' _ (Setoid.symm' _ (reach x hx)) (reach y fun h => hx (hxy.2 h))
    · have hxT : ¬ T x := (hmem hx).not.1 hx₁
      refine iff_of_false hxT fun hn => hn ?_
      by_contra h
      exact hbx (Setoid.trans' _ hx (Relation.EqvGen.rel _ _ ⟨iff_of_false hxT h, .inr rfl⟩))

/-- **Closed edge sets bound faces.** Values mod two on the edges that sum to zero round every
vertex of a planar map are the changes of values on the faces. -/
theorem exists_faceValue_of_planar (hb : ∀ x, b (b x) = x) (hne : ∀ x, b x ≠ x)
    (hconn : ∀ x y, (Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid b) x y)
    (hplanar : Nat.card (Quotient (Perm.SameCycle.setoid b)) + 2 ≤
      Nat.card (Quotient (Perm.SameCycle.setoid (a * b))) +
        Nat.card (Quotient (Perm.SameCycle.setoid a)))
    {w : X → ZMod 2} (hwb : ∀ x, w (b x) = w x)
    (hwv : ∀ f : X → ZMod 2, (∀ x, f (a (b x)) = f x) → ∑ x, f x * w x = 0) :
    ∃ c : X → ZMod 2, (∀ x, c (a x) = c x) ∧ ∀ x, w x = c x + c (b x) := by
  have hab : a * b * b = a := Equiv.ext fun x => congrArg a (hb x)
  have hconn' : ∀ x y, (Perm.SameCycle.setoid (a * b) ⊔ Perm.SameCycle.setoid b) x y := by
    refine fun x y => ?_
    have hb' : ∀ z, (Perm.SameCycle.setoid (a * b) ⊔ Perm.SameCycle.setoid b) z (b z) := fun z =>
      (le_sup_right : Perm.SameCycle.setoid b ≤ _) ⟨1, by simp⟩
    refine (sup_le (Perm.sameCycle_setoid_le_of_step a _ fun z => ?_)
      (Perm.sameCycle_setoid_le_of_step b _ hb') (hconn x y) :)
    refine Setoid.trans' _ (hb' z) ((le_sup_left : Perm.SameCycle.setoid (a * b) ≤ _) ⟨1, ?_⟩)
    simp [hb]
  obtain ⟨c, hca, hcw⟩ := exists_vertexValue_of_planar (a := a * b) hb hne hconn'
    (by rwa [hab, add_comm (Nat.card (Quotient (Perm.SameCycle.setoid a)))]) hwb hwv
  have hca' : ∀ x, c (a x) = c x := fun x => by simpa [hb] using hca x
  exact ⟨c, hca', fun x => by rw [hcw, Perm.mul_apply, hca']⟩

end NormalSurfaces.Knottedness
