/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LinearAlgebraicGroup.GroupClosure
import Canon.Lemmas.MatrixFactorization.ProductSpace
import Canon.Lemmas.OblomkovRozansky.FinitenessUnfoldChain

/-!
# Towers of frames over the triples

The general linear group is a space on which one copy of the Borel subgroup acts from the left and
another from the right.  A tower is a product of the triples and some such frames, each with the
copy of the triples on the left and its own on the right.  A chain space projects onto each tower
by forgetting the matrices of the middle copies.

## Main definitions

* `OblomkovRozansky.translationSpace`: the general linear group with two copies.
* `OblomkovRozansky.frameTower`: a tower.
* `OblomkovRozansky.towerTriple`, `OblomkovRozansky.chainTower`: the maps to the triples and from
  a chain space.

## Main results

* `OblomkovRozansky.smul_tower_congr`: only the copies of a tower move its points.
* `OblomkovRozansky.fg_frameTower`: the ring of a tower is finitely generated.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace
open LinearAlgebraicGroup (regularFunctions)

namespace OblomkovRozansky

variable {n ℓ l : ℕ}

/-- A regular function on `GL n` of one copy is regular on the group. -/
theorem copyMatrix_mem (c : Fin ℓ) {f : GL (Fin n) ℂ → ℂ} (hf : f ∈ regularFunctions (Fin n) ℂ) :
    (fun h : EquivGroup Unit n ℓ => f (h.2.1 c)) ∈ equivGroupRing unitFunctions n ℓ := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨p, rfl⟩ | rfl
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(c, p.1, p.2), rfl⟩)))
    · have h : (∏ i : Fin n, fun h : EquivGroup Unit n ℓ =>
          ((h.2.1 c : GL (Fin n) ℂ).val i i)⁻¹) ∈ equivGroupRing unitFunctions n ℓ :=
        prod_mem fun i _ => Algebra.subset_adjoin (Or.inl (Or.inr ⟨(c, i), rfl⟩))
      convert h using 1
      funext h
      simp [Matrix.det_of_isUpperTriangular (h.2.1 c).2]
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The action of two copies on `GL n` from the two sides. -/
@[reducible] def translationAction (a b : Fin ℓ) :
    MulAction (EquivGroup Unit n ℓ) (GL (Fin n) ℂ) where
  smul h g := (h.2.1 a : GL (Fin n) ℂ) * g * (h.2.1 b : GL (Fin n) ℂ)⁻¹
  one_smul g := by
    show ((1 : borelSubgroup n) : GL (Fin n) ℂ) * g * ((1 : borelSubgroup n) : GL (Fin n) ℂ)⁻¹ = g
    simp
  mul_smul x y g := by
    show ((x.2.1 a * y.2.1 a : borelSubgroup n) : GL (Fin n) ℂ) * g *
        ((x.2.1 b * y.2.1 b : borelSubgroup n) : GL (Fin n) ℂ)⁻¹ =
      (x.2.1 a : GL (Fin n) ℂ) * ((y.2.1 a : GL (Fin n) ℂ) * g * (y.2.1 b : GL (Fin n) ℂ)⁻¹) *
        (x.2.1 b : GL (Fin n) ℂ)⁻¹
    simp [mul_assoc]

/-- `GL n` with the copy `a` acting from the left and the copy `b` from the right. -/
@[reducible] def translationSpace (n : ℕ) {ℓ : ℕ} (a b : Fin ℓ) :
    BorelSpace Unit unitFunctions n ℓ where
  Point := GL (Fin n) ℂ
  action := translationAction a b
  ring := regularFunctions (Fin n) ℂ
  variety := (isAlgebraicMonoid_regularFunctions n).2
  regular_inv := fun _ _ => Algebra.mem_top
  regular_smul f hf := by
    let P := prodRing (equivGroupRing unitFunctions n ℓ) (regularFunctions (Fin n) ℂ)
    let A : EquivGroup Unit n ℓ × GL (Fin n) ℂ → GL (Fin n) ℂ := fun q =>
      (q.1.2.1 a : GL (Fin n) ℂ) * q.2 * (q.1.2.1 b : GL (Fin n) ℂ)⁻¹
    show (fun q => f (A q)) ∈ P
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨p, rfl⟩ | rfl
      · refine matrixMul_mem (S := P) (A := fun q => ((q.1.2.1 a : GL (Fin n) ℂ) * q.2).val)
          (A' := fun q => ((q.1.2.1 b : GL (Fin n) ℂ)⁻¹).val) (fun i j => ?_) (fun i j => ?_)
          p.1 p.2
        · exact matrixMul_mem (S := P) (A := fun q => (q.1.2.1 a : GL (Fin n) ℂ).val)
            (A' := fun q => q.2.val)
            (fun i k => fst_mem_prodRing (copyMatrix_mem a
              (LinearAlgebraicGroup.entry_mem_regularFunctions ℂ i k)))
            (fun k j => snd_mem_prodRing (LinearAlgebraicGroup.entry_mem_regularFunctions ℂ k j))
            i j
        · exact fst_mem_prodRing (copyMatrix_mem (f := fun g => g⁻¹.val i j) b
            (LinearAlgebraicGroup.inverse_mem_regularFunctions
              (LinearAlgebraicGroup.entry_mem_regularFunctions ℂ i j)))
      · convert P.mul_mem
          (P.mul_mem (fst_mem_prodRing (copyMatrix_mem a
              (LinearAlgebraicGroup.det_inv_mem_regularFunctions ℂ)))
            (snd_mem_prodRing (LinearAlgebraicGroup.det_inv_mem_regularFunctions ℂ)))
          (fst_mem_prodRing (copyMatrix_mem b
            (LinearAlgebraicGroup.det_mem_regularFunctions ℂ))) using 1
        funext q
        simp [A, Matrix.coe_units_inv, Matrix.det_mul, Matrix.det_nonsing_inv,
          Ring.inverse_eq_inv', mul_comm]
    | algebraMap r => exact Subalgebra.algebraMap_mem _ r
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The triples times the frames of the copies in a list, with the copy `0` on the left. -/
@[reducible] def frameTower (n l : ℕ) : List (Fin l) → BorelSpace Unit unitFunctions n (l + 1)
  | [] => (freeTripleSpace n).withCopies (innerCopy 0)
  | k :: ks => (frameTower n l ks).prod (translationSpace n 0 k.succ)

/-- The triple of a point of a tower. -/
def towerPoint : ∀ ks : List (Fin l), (frameTower n l ks).Point → FreeTriple n
  | [], z => z
  | _ :: ks, z => towerPoint ks z.1

theorem towerPoint_smul (ks : List (Fin l)) (h : EquivGroup Unit n (l + 1))
    (z : (frameTower n l ks).Point) :
    towerPoint ks (h • z) = restrictHom Unit n (innerCopy 0) h • towerPoint ks z := by
  induction ks with
  | nil => rfl
  | cons k ks ih => exact ih z.1

/-- Only the copy `0`, those of the list and the scalings move the points of a tower. -/
theorem smul_tower_congr (ks : List (Fin l)) {h h' : EquivGroup Unit n (l + 1)}
    (h₀ : h.2.1 0 = h'.2.1 0) (hk : ∀ k ∈ ks, h.2.1 k.succ = h'.2.1 k.succ) (hs : h.2.2 = h'.2.2)
    (z : (frameTower n l ks).Point) : h • z = h' • z := by
  induction ks with
  | nil =>
    have e : restrictHom Unit n (innerCopy (ℓ := l) 0) h =
        restrictHom Unit n (innerCopy (ℓ := l) 0) h' :=
      Prod.ext rfl (Prod.ext (funext fun _ => h₀) hs)
    exact congrArg (fun x : EquivGroup Unit n 1 => x • (z : (freeTripleSpace n).Point)) e
  | cons k ks ih =>
    refine Prod.ext (ih (fun j hj => hk j (List.mem_cons_of_mem k hj)) z.1) ?_
    show (h.2.1 0 : GL (Fin n) ℂ) * z.2 * (h.2.1 k.succ : GL (Fin n) ℂ)⁻¹ =
      (h'.2.1 0 : GL (Fin n) ℂ) * z.2 * (h'.2.1 k.succ : GL (Fin n) ℂ)⁻¹
    rw [h₀, hk k List.mem_cons_self]

/-- The map of a tower to the triples. -/
def towerTriple (ks : List (Fin l)) : CopyMap (frameTower n l ks) (freeTripleSpace n) where
  toFun := towerPoint ks
  copies _ := 0
  groupPart := MonoidHom.fst _ _
  groupPart_regular a _ := Algebra.subset_adjoin
    (Or.inl (Or.inl (Or.inl ⟨a, Algebra.mem_top, rfl⟩)))
  regular a ha := by
    induction ks with
    | nil => exact ha
    | cons k ks ih => exact fst_mem_prodRing ih
  map_smul := towerPoint_smul ks

/-- A point of a chain space in a tower: the matrices of the middle copies are forgotten. -/
def chainTowerPoint : ∀ ks : List (Fin l), ChainPoint n l → (frameTower n l ks).Point
  | [], z => z.base.triple
  | k :: ks, z => (chainTowerPoint ks z, (z.flag k).1.g 0)

/-- The map of a chain space to a tower. -/
def chainTower (ks : List (Fin l)) : CopyMap (chainSpace n l) (frameTower n l ks) where
  toFun := chainTowerPoint ks
  copies := id
  groupPart := MonoidHom.fst _ _
  groupPart_regular a _ := Algebra.subset_adjoin
    (Or.inl (Or.inl (Or.inl ⟨a, Algebra.mem_top, rfl⟩)))
  regular a ha := by
    induction ks with
    | nil => exact base_mem_chainRing (triple_mem_restrictedRing ha)
    | cons k ks ih =>
      induction ha using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
        · exact ih b hb
        · suffices hflag : (fun w : flagFibre n => b (w.1.g 0)) ∈
              (configRing n 1).map (restrictFlag n) from flag_mem_chainRing k hflag
          refine ⟨fun w => b (w.g 0), ?_, rfl⟩
          simp only [SetLike.mem_coe]
          induction hb using Algebra.adjoin_induction with
          | mem y hy =>
            rcases hy with ⟨p, rfl⟩ | rfl
            · exact g_mem_configRing 0 p.1 p.2
            · exact detInv_mem_configRing 0
          | algebraMap r => exact Subalgebra.algebraMap_mem _ r
          | add x y _ _ hx hy => exact add_mem hx hy
          | mul x y _ _ hx hy => exact mul_mem hx hy
      | algebraMap r => exact Subalgebra.algebraMap_mem _ r
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
  map_smul h z := by
    induction ks with
    | nil => rfl
    | cons k ks ih => exact Prod.ext ih rfl

theorem fg_frameTower (ks : List (Fin l)) : (frameTower n l ks).ring.FG := by
  induction ks with
  | nil =>
    exact Subalgebra.fg_def.2 ⟨_, (Set.finite_range _).union (Set.finite_range _), rfl⟩
  | cons k ks ih => exact fg_prodRing ih (Subalgebra.fg_def.2 ⟨_, Set.toFinite _, rfl⟩)

/-- The triple of a chain is that of its image in a tower. -/
theorem towerPoint_chainTowerPoint (ks : List (Fin l)) (z : ChainPoint n l) :
    towerPoint ks (chainTowerPoint ks z) = z.base.triple := by
  induction ks with
  | nil => rfl
  | cons k ks ih => exact ih

end OblomkovRozansky
