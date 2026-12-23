/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.Markov.BlockObj

/-!
# Three copies over the locus of the last strands

A crossing moved around a closure adds a copy in the middle.  On the side of rank `n + 1` these are
three framed frames of which the outer two lie over the locus of the last strands; on the side of
rank `n` the middle frame has rank `n`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.threeStrands`: the three frames of rank `n + 1`.
* `OblomkovRozansky.Markov.midStrands`: two frames of rank `n + 1` and a middle one of rank `n`.
* `OblomkovRozansky.Markov.midProjection`, `OblomkovRozansky.Markov.midTotal`: its two maps.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace
open LinearAlgebraicGroup (regularFunctions)

namespace OblomkovRozansky.Markov

variable {n m m' : ℕ}

/-- The framed configuration of the chosen copies. -/
def framedSelect (c : Fin m' → Fin m) : CopyMap (framedSpace n m) (framedSpace n m') where
  toFun z := ⟨(selectCopies c).toFun z.config, z.v⟩
  copies := c
  groupPart := MonoidHom.fst _ _
  groupPart_regular _ := fst_mem_equivGroupRing
  regular a ha := by
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨b, hb, rfl⟩ | ⟨i, rfl⟩
      · exact config_mem_framedRing ((selectCopies c).regular b hb)
      · exact v_mem_framedRing i
    | algebraMap r => exact Subalgebra.algebraMap_mem _ r
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  map_smul _ _ := rfl

variable (n) in
/-- The configurations of three frames whose first and last lie over the locus. -/
def threeLocus : SubMulAction (EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 3)
    (framedSpace (n + 1) 3).Point where
  carrier := {z | (framedSelect ![0, 2]).toFun z ∈ strandsLocus n}
  smul_mem' h z hz := by
    show (framedSelect ![0, 2]).toFun (h • z) ∈ strandsLocus n
    rw [(framedSelect (n := n + 1) (![0, 2] : Fin 2 → Fin 3)).toFun_smul h z]
    exact (strandsLocus n).smul_mem' _ hz

instance : Fact ((framedSpace (n + 1) 3).IsClosedLocus (threeLocus n)) :=
  ⟨fun _ h => Fact.out (p := IsClosedLocus _ (strandsLocus n)) _ fun _ ha h0 =>
    h _ ((framedSelect ![0, 2]).regular _ ha) fun _ hy => h0 _ hy⟩

variable (n) in
/-- The space of three frames. -/
abbrev threeStrands :
    BorelSpace (GL (Fin (n + 1)) ℂ) (regularFunctions (Fin (n + 1)) ℂ) (n + 1) 3 :=
  (framedSpace (n + 1) 3).restrictSpace (threeLocus n)

variable (n) in
/-- The outer two frames. -/
def threeOuter : CopyMap (threeStrands n) (framedStrands n) where
  toFun z := ⟨(framedSelect ![0, 2]).toFun z.1, z.2⟩
  copies := ![0, 2]
  groupPart := MonoidHom.fst _ _
  groupPart_regular _ := fst_mem_equivGroupRing
  regular := by
    rintro a ⟨b, hb, rfl⟩
    exact ⟨_, (framedSelect ![0, 2]).regular b hb, rfl⟩
  map_smul h z := Subtype.ext ((framedSelect (n := n + 1) (![0, 2] : Fin 2 → Fin 3)).map_smul h z.1)

variable (n) in
/-- The configuration of the chosen two of the three frames. -/
def threePair (c : Fin 2 → Fin 3) :
    CopyMap (threeStrands n) (configurationSpace (n + 1) 2) where
  toFun z := (selectCopies c).toFun z.1.config
  copies := c
  groupPart := MonoidHom.fst _ _
  groupPart_regular _ := fst_mem_equivGroupRing
  regular a ha := ⟨_, config_mem_framedRing ((selectCopies c).regular a ha), rfl⟩
  map_smul _ _ := rfl

variable (n) in
/-- The group through which the fibre of rank `n` is acted on. -/
def midHom : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 3 →* EquivGroup (GL (Fin n) ℂ) n 3 :=
  (dropHom (GL (Fin n) ℂ) n 3).comp
    (((framedBlock n).groupPart.comp
      (restrictHom (GL (Fin (n + 1)) ℂ) (n + 1) (Fin.succAboveOrderEmb (1 : Fin 3)))).prod
        (MonoidHom.snd _ _))

theorem midHom_regular {a : EquivGroup (GL (Fin n) ℂ) n 3 → ℂ}
    (ha : a ∈ equivGroupRing (regularFunctions (Fin n) ℂ) n 3) :
    (fun h => a (midHom n h)) ∈
      equivGroupRing (regularFunctions (Fin (n + 1)) ℂ) (n + 1) 3 := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨b, hb, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hx
    · exact mem_equivGroupRing_comp_restrictHom (Fin.succAboveOrderEmb (1 : Fin 3))
        ((framedBlock n).groupPart_regular b hb)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr
        ⟨(p.1, p.2.1.succ, p.2.2.succ), rfl⟩)))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨(p.1, p.2.succ), rfl⟩))
    · refine Algebra.subset_adjoin (Or.inr ?_)
      rcases hx with rfl | rfl | rfl | rfl <;> simp [midHom, dropHom]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

variable (n) in
/-- The middle frame of rank `n`. -/
def midFibre : BorelSpace (GL (Fin (n + 1)) ℂ) (regularFunctions (Fin (n + 1)) ℂ) (n + 1) 3 where
  Point := (proj13 n).fibre.Point
  action := MulAction.compHom (proj13 n).fibre.Point (midHom n)
  ring := (proj13 n).fibre.ring
  regular_inv _ := regularFunctions_inv_mem
  regular_smul a ha := by
    suffices ∀ f ∈ prodRing (equivGroupRing (regularFunctions (Fin n) ℂ) n 3) (proj13 n).fibre.ring,
        (fun p : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 3 × (proj13 n).fibre.Point =>
          f (midHom n p.1, p.2)) ∈
          prodRing (equivGroupRing (regularFunctions (Fin (n + 1)) ℂ) (n + 1) 3)
            (proj13 n).fibre.ring from
      this _ ((proj13 n).fibre.regular_smul a ha)
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
      · exact fst_mem_prodRing (midHom_regular hc)
      · exact snd_mem_prodRing hc
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

variable (n) in
/-- The action on the pairs of a point over the locus and a middle frame of rank `n`. -/
@[reducible]
def midAction : MulAction (EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 3)
    ((framedStrands n).Point × (midFibre n).Point) where
  smul h p := (restrictHom _ _ (Fin.succAboveOrderEmb (1 : Fin 3)) h • p.1, h • p.2)
  one_smul p := by
    show (restrictHom _ _ _ 1 • p.1, (1 : EquivGroup _ _ 3) • p.2) = p
    rw [map_one, one_smul, one_smul]
  mul_smul g h p := by
    show (restrictHom _ _ _ (g * h) • p.1, (g * h) • p.2) = _
    rw [map_mul, mul_smul, mul_smul]
    rfl

variable (n) in
/-- The pairs of a point over the locus and a middle frame of rank `n`, as a space. -/
def midStrands :
    BorelSpace (GL (Fin (n + 1)) ℂ) (regularFunctions (Fin (n + 1)) ℂ) (n + 1) 3 where
  Point := (framedStrands n).Point × (midFibre n).Point
  action := midAction n
  ring := prodRing (framedStrands n).ring (midFibre n).ring
  variety := (framedStrands n).variety.prod (midFibre n).variety
  regular_inv _ := regularFunctions_inv_mem
  regular_smul a ha := by
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · suffices ∀ f ∈ prodRing (equivGroupRing (regularFunctions (Fin (n + 1)) ℂ) (n + 1) 2)
            (framedStrands n).ring,
            (fun p : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 3 ×
                ((framedStrands n).Point × (midFibre n).Point) =>
              f (restrictHom _ _ (Fin.succAboveOrderEmb (1 : Fin 3)) p.1, p.2.1)) ∈
              prodRing (equivGroupRing (regularFunctions (Fin (n + 1)) ℂ) (n + 1) 3)
                (prodRing (framedStrands n).ring (midFibre n).ring) from
          this _ ((framedStrands n).regular_smul b hb)
        intro f hf
        induction hf using Algebra.adjoin_induction with
        | mem y hy =>
          rcases hy with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
          · exact fst_mem_prodRing (mem_equivGroupRing_comp_restrictHom _ hc)
          · exact snd_mem_prodRing (b := fun q : (framedStrands n).Point × _ => c q.1)
              (fst_mem_prodRing hc)
        | algebraMap c => exact Subalgebra.algebraMap_mem _ c
        | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
        | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
      · suffices ∀ f ∈ prodRing (equivGroupRing (regularFunctions (Fin (n + 1)) ℂ) (n + 1) 3)
            (midFibre n).ring,
            (fun p : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 3 ×
                ((framedStrands n).Point × (midFibre n).Point) => f (p.1, p.2.2)) ∈
              prodRing (equivGroupRing (regularFunctions (Fin (n + 1)) ℂ) (n + 1) 3)
                (prodRing (framedStrands n).ring (midFibre n).ring) from
          this _ ((midFibre n).regular_smul b hb)
        intro f hf
        induction hf using Algebra.adjoin_induction with
        | mem y hy =>
          rcases hy with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
          · exact fst_mem_prodRing hc
          · exact snd_mem_prodRing (b := fun q : (framedStrands n).Point × _ => c q.2)
              (snd_mem_prodRing hc)
        | algebraMap c => exact Subalgebra.algebraMap_mem _ c
        | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
        | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

variable (n) in
/-- Forgetting the middle frame of rank `n`. -/
def midProjection : (midStrands n).Projection (framedStrands n) where
  copy := 1
  fibre := midFibre n
  equiv := Equiv.refl _
  equiv_smul _ _ := rfl
  ring_iff _ := Iff.rfl

variable (n) in
/-- The three frames of rank `n`. -/
def midTotal : CopyMap (midStrands n) (configurationSpace n 3).inflate where
  toFun p := (proj13 n).equiv.symm ((framedBlock n).toFun p.1, p.2)
  copies := id
  groupPart := (framedBlock n).groupPart.comp
    (restrictHom (GL (Fin (n + 1)) ℂ) (n + 1) (Fin.succAboveOrderEmb (1 : Fin 3)))
  groupPart_regular a ha :=
    mem_equivGroupRing_comp_restrictHom _ ((framedBlock n).groupPart_regular a ha)
  regular a ha := by
    suffices ∀ f ∈ prodRing (configurationSpace n 2).ring (proj13 n).fibre.ring,
        (fun p : (framedStrands n).Point × (midFibre n).Point =>
          f ((framedBlock n).toFun p.1, p.2)) ∈
          prodRing (framedStrands n).ring (midFibre n).ring from
      this _ (((proj13 n).ring_iff a).1 ha)
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
      · exact fst_mem_prodRing ((framedBlock n).regular c hc)
      · exact snd_mem_prodRing hc
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
  map_smul h p := by
    refine Eq.trans ?_ ((proj13 n).equiv_symm_smul (midHom n h) ((framedBlock n).toFun p.1) p.2).symm
    refine congrArg (proj13 n).equiv.symm (Prod.ext ?_ rfl)
    exact (framedBlock n).map_smul _ p.1

end OblomkovRozansky.Markov
