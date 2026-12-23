/-
Cochains of a resewn complex as cochains of the complex.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.ResewPotential
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.ResewWalk

/-!
# From the resewn complex to the complex

A cochain is changed by values that are one on each cell without changing the values of closed
walks except by conjugation.  When the cells are balls a cochain of the resewn complex changes to
one that crosses the discs by one, and this is a cochain of the complex: a region has the value of
any of its pieces and an edge the potential of its last segment.

## Main definitions

* `PatternedComplex.Cochain.gauge`: a cochain changed by values on the cells.

## Main results

* `PatternedComplex.Pattern.piValue_eq_one_of_isLiftedWalk`: subdivided null walks are null.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex} {H : Type*} [Group H]

namespace Cochain

variable (c : C.Cochain H) (φ : Fin C.size → H) (hn : ∀ d, φ (C.next d) = φ d)
  (hf : ∀ d, φ (C.flip d) = φ d)

/-- A cochain changed by values on the cells. -/
noncomputable def gauge : C.Cochain H where
  cross d := (φ d)⁻¹ * c.cross d * φ (C.glue d)
  edge d := (φ d)⁻¹ * c.edge d
  corner d := (φ d)⁻¹ * c.corner d
  cross_next d := by
    rw [hn, c.cross_next]
    congr 1
    by_cases hd : C.kind d = .glued
    · conv_rhs => rw [← C.next_glue_next d hd, ← next_apply, ← next_apply, hn]
    · rw [C.glue_eq_self hd, C.glue_eq_self (by rwa [next_apply, C.kind_next]), hn]
  cross_glue d hd := by
    rw [C.glue_glue, eq_inv_of_mul_eq_one_left (c.cross_glue d hd)]
    group
  edge_step d hd := by
    rw [c.edge_step d hd, hf]
    group
  edge_corner d hd := by
    rw [crossing, turn_apply, hn, hf]
    have h := c.edge_corner d hd
    rw [crossing, turn_apply] at h
    simp only [mul_inv_rev, inv_inv, mul_assoc]
    rw [← mul_assoc (c.edge (C.flip d)), h]
    group

/-- Along a path the values change at the two ends. -/
theorem walkValue_gauge {x y : Fin C.size} {l : List (Fin C.size)} (h : C.IsPath x l y) :
    C.walkValue (c.gauge φ hn hf).corner l = (φ x)⁻¹ * C.walkValue c.corner l * φ y := by
  have hreg : ∀ {u v}, C.SameRegion u v → φ v = φ u := fun {u v} huv => by
    obtain ⟨n, rfl⟩ := huv.exists_nat_pow_eq
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Perm.mul_apply, hn, ih ⟨n, by simp⟩]
  induction l generalizing x with
  | nil => simp [hreg h]
  | cons d l ih =>
    rw [walkValue_cons, walkValue_cons, ih h.2, ← hreg h.1, crossing, crossing, turn_apply]
    simp only [gauge, hn]
    group

end Cochain

namespace Pattern

variable (P : C.Pattern) (c : (C.resew P).Cochain H)
  (hc : ∀ q : Point P.count, c.cross (resewEquiv P (.beside q)) = 1)
include hc

/-- With trivial values on the discs the edge potentials on the two sides of a disc agree. -/
theorem edge_beside_eq (q : Point P.count) :
    c.edge (resewEquiv P (.beside q)) = c.edge (resewEquiv P (.along (P.arc q))) := by
  have := c.edge_step (resewEquiv P (.beside q)) (by rw [resew_kind]; rfl)
  rwa [hc, one_mul, resew_glue, resew_flip] at this

/-- With trivial values on the discs the pieces on both sides of an arc have one value. -/
theorem cross_along_arc {q : Point P.count} (hq : C.kind q.1 = .glued) :
    c.cross (resewEquiv P (.along (P.arc q))) = c.cross (resewEquiv P (.along q)) := by
  have hka : C.kind (P.gluePoint q).1 = .glued := by rw [fst_gluePoint, C.kind_glue, hq]
  have h₁ := c.edge_step (resewEquiv P (.along q)) (by rw [resew_kind]; exact hq)
  have h₂ := c.edge_step (resewEquiv P (.along (P.gluePoint q))) (by rw [resew_kind]; exact hka)
  have h₃ := c.cross_glue (resewEquiv P (.along (P.gluePoint q)))
    (by rw [resew_kind]; exact hka)
  have e₁ : P.resewGlue (.along q) = .along (P.gluePoint (P.arc q)) := if_pos hq
  have e₂ : P.resewGlue (.along (P.gluePoint q)) = .along (P.arc q) := by
    rw [show P.resewGlue (.along (P.gluePoint q)) = _ from if_pos hka, P.arc_gluePoint,
      P.gluePoint_gluePoint]
  rw [resew_glue, e₁, resew_flip, cutFlip, P.edge_beside_eq c hc, P.arc_gluePoint, P.arc_arc] at h₁
  rw [resew_glue, e₂, resew_flip, cutFlip, P.edge_beside_eq c hc, P.arc_arc] at h₂
  rw [resew_glue, e₂] at h₃
  rw [h₂, ← mul_assoc] at h₁
  rw [eq_inv_of_mul_eq_one_left h₃, eq_inv_of_mul_eq_one_left (mul_eq_right.1 h₁.symm)]

/-- With trivial values on the discs a glued edge has one value. -/
theorem cross_seg_eq {x : Place P.count} (hx : C.kind x.1 = .glued) :
    c.cross (resewEquiv P (.seg x)) = c.cross (resewEquiv P (.seg ⟨x.1, 0⟩)) := by
  obtain ⟨d, i⟩ := x
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [← ih hx]
    set q : Point P.count := ⟨d, i⟩
    have h₁ := c.cross_next (resewEquiv P (.along (P.arc q)))
    have h₂ := c.cross_next (resewEquiv P (.seg (P.gapBefore q)))
    rw [resew_next, cutNext.eq_2, P.arc_arc] at h₁
    rw [resew_next, P.cutNext_seg_eq_along (q := q) rfl rfl] at h₂
    exact h₁.trans ((P.cross_along_arc c hc hx).trans h₂)

/-- Crossing an arc in a lake has the value one. -/
theorem crossing_along_eq_one {q : Point P.count} (hq : C.kind q.1 ≠ .glued) :
    (C.resew P).crossing c.corner (resewEquiv P (.along q)) = 1 := by
  rw [← c.edge_corner _ (by rw [resew_kind]; exact hq), resew_flip, cutFlip,
    P.resew_boundaryMate_along hq, P.edge_beside_eq c hc, mul_inv_cancel]

/-- **A cochain of the resewn complex with trivial values on the discs is one of the complex.** -/
theorem exists_cochain_of_cross_beside : ∃ c' : C.Cochain H, ∀ d, C.kind d ≠ .glued →
    (C.resew P).crossing c.corner (resewEquiv P (.seg ⟨d, 0⟩)) = C.crossing c'.corner d := by
  refine ⟨
    { cross := fun d => if C.kind d = .glued then c.cross (resewEquiv P (.seg ⟨d, 0⟩)) else 1
      edge := fun d => c.edge (resewEquiv P (.seg ⟨d, Fin.last _⟩))
      corner := fun d => c.corner (resewEquiv P (.seg ⟨d, 0⟩))
      cross_next := fun d => ?_
      cross_glue := fun d hd => ?_
      edge_step := fun d hd => ?_
      edge_corner := fun d hd => ?_ }, fun d hd => ?_⟩
  · simp only [show C.kind (C.next d) = C.kind d from C.kind_next d]
    split_ifs with hd
    · rw [← P.cross_seg_eq c hc (x := ⟨d, Fin.last _⟩) hd,
        ← P.cutNext_seg_eq_seg (x := ⟨d, Fin.last _⟩) (y := ⟨C.next d, 0⟩) rfl rfl rfl,
        ← resew_next, c.cross_next]
    · rfl
  · simp only [C.kind_glue, hd, ↓reduceIte]
    rw [← P.cross_seg_eq c hc (x := ⟨C.glue d, Fin.last _⟩) ((C.kind_glue d).trans hd)]
    have h := c.cross_glue (resewEquiv P (.seg ⟨d, 0⟩)) (by rw [resew_kind]; exact hd)
    rw [resew_glue] at h
    simp only [resewGlue, cutGlue, hd, ↓reduceIte, Fin.val_zero, Nat.sub_zero] at h
    convert h using 6
    exact Fin.ext (P.count_glue d)
  · simp only [hd, ↓reduceIte]
    rw [← P.cross_seg_eq c hc (x := ⟨d, Fin.last _⟩) hd,
      c.edge_step (resewEquiv P (.seg ⟨d, Fin.last _⟩)) (by rw [resew_kind]; exact hd), resew_glue]
    simp only [resewGlue, cutGlue, hd, ↓reduceIte, resew_flip, cutFlip]
    refine congrArg (fun x => _ * c.edge (resewEquiv P (.seg x))) (Place.ext_val rfl ?_)
    simp [P.count_flip, P.count_glue]
  · have h := c.edge_corner (resewEquiv P (.seg ⟨d, 0⟩)) (by rw [resew_kind]; exact hd)
    rw [resew_flip, P.resew_boundaryMate_seg hd, crossing, P.resew_turn_seg_zero hd] at h
    have e₁ : P.cutFlip (.seg ⟨d, 0⟩) = .seg ⟨C.flip d, Fin.last _⟩ :=
      congrArg CutDart.seg (Place.ext_val rfl (by simp [P.count_flip]))
    have e₂ : P.mateGap ⟨d, 0⟩ = ⟨C.boundaryMate d, Fin.last _⟩ :=
      Place.ext_val rfl (by simp [val_mateGap, P.count_boundaryMate])
    rw [e₁, e₂] at h
    rw [crossing, ← h]
  · rw [crossing, crossing, P.resew_turn_seg_zero hd]

end Pattern

namespace Pattern

/-- **Subdivided null walks are null**, when the cells are balls. -/
theorem piValue_eq_one_of_isLiftedWalk (P : C.Pattern) (hC : C.IsSpherical)
    {L : List (Fin (C.resew P).size)} {l : List (Fin C.size)} (hl : P.IsLiftedWalk L l)
    (hL : L = [] ∨ ∃ z, (C.resew P).IsPath z L z) (hv : C.piValue l = 1) :
    (C.resew P).piValue L = 1 := by
  rcases hL with rfl | ⟨z, hz⟩
  · rfl
  set v := (C.resew P).piCochain
  have harc : ∀ q, v.cross (resewEquiv P (.beside (P.arc q))) =
      (v.cross (resewEquiv P (.beside q)))⁻¹ := fun q => by
    have := v.cross_glue (resewEquiv P (.beside q)) (by rw [resew_kind]; rfl)
    rw [resew_glue] at this
    exact eq_inv_of_mul_eq_one_left this
  obtain ⟨φ, hn, hf, hj⟩ := P.exists_piecePotential hC
    (fun q => v.cross (resewEquiv P (.beside q))) harc fun q => by
      rw [← harc, ← v.cross_next (resewEquiv P (.beside (P.flipPoint q))), resew_next,
        cutNext.eq_3, flipPoint_flipPoint]
  let ψ : Fin (C.resew P).size → (C.resew P).Pi := fun d => φ ((resewEquiv P).symm d)
  have hψn : ∀ d, ψ ((C.resew P).next d) = ψ d := fun d => by
    obtain ⟨u, rfl⟩ := (resewEquiv P).surjective d
    simp only [ψ, resew_next, Equiv.symm_apply_apply, hn]
  have hψf : ∀ d, ψ ((C.resew P).flip d) = ψ d := fun d => by
    obtain ⟨u, rfl⟩ := (resewEquiv P).surjective d
    simp only [ψ, resew_flip, Equiv.symm_apply_apply, hf]
  set c := v.gauge ψ hψn hψf with hcdef
  have hc : ∀ q, c.cross (resewEquiv P (.beside q)) = 1 := fun q => by
    simp only [hcdef, Cochain.gauge, resew_glue, resewGlue, ψ, Equiv.symm_apply_apply, hj q]
    group
  obtain ⟨c', hc'⟩ := P.exists_cochain_of_cross_beside c hc
  have h := hl.walkValue_eq (q := c.corner) (q' := c'.corner)
    (fun p hp => P.crossing_along_eq_one c hc (by rw [hp]; exact RegionKind.noConfusion))
    fun d hd => hc' d (by rw [hd]; exact RegionKind.noConfusion)
  rw [← c'.hom_walkValue, show C.walkValue C.piCochain.corner l = 1 from hv, map_one,
    v.walkValue_gauge ψ hψn hψf hz, mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right] at h
  exact h

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
