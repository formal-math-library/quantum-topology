import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.FlaggedMove
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LevelComplex

/-!
# The webs of a braid word with flags at the ends

The moves between the levels of a coloured braid word do not change the closing edge of the closed
webs and the outer edges of the open webs. So the strands of these edges can be split into strands
of colour one.

## Main definitions

* `WebsterWilliamson.LevelWebs.FixedEdges`: edges that the moves do not change.
* `WebsterWilliamson.LevelWebs.flagsAt`: the webs after the strands of these edges are split.
* `WebsterWilliamson.LevelWebs.closingEdge`, `WebsterWilliamson.LevelWebs.outerEdges`

## Main results

* `WebsterWilliamson.letterMap_apply_eq`: the differential of one letter on a sum of copies.
-/

open Soergel

noncomputable section

universe w

namespace WebsterWilliamson

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)}

/-- Maps of sums of copies that commute with the maps between the levels commute with the
differentials of the letters. -/
theorem letterMap_apply_eq {R : Type*} [CommRing R] {X X' : Levels μ w → Type*}
    [∀ I, AddCommGroup (X I)] [∀ I, Module R (X I)] [∀ I, AddCommGroup (X' I)]
    [∀ I, Module R (X' I)] {E : Type*} {φ : ∀ I, (E → X I) →ₗ[R] X' I}
    {up : ∀ {t} {I J : Levels μ w}, I.IsNext t J → X I →ₗ[R] X J}
    {down : ∀ {t} {I J : Levels μ w}, I.IsNext t J → X J →ₗ[R] X I}
    {up' : ∀ {t} {I J : Levels μ w}, I.IsNext t J → X' I →ₗ[R] X' J}
    {down' : ∀ {t} {I J : Levels μ w}, I.IsNext t J → X' J →ₗ[R] X' I}
    (hup : ∀ {t} {I J : Levels μ w} (h : I.IsNext t J) (y), up' h (φ I y) = φ J fun e ↦ up h (y e))
    (hdown : ∀ {t} {I J : Levels μ w} (h : I.IsNext t J) (y),
      down' h (φ J y) = φ I fun e ↦ down h (y e)) (t : Fin w.length) (I J : Levels μ w)
    (y : E → X I) :
    letterMap up' down' t I J (φ I y) = φ J fun e ↦ letterMap up down t I J (y e) := by
  unfold letterMap
  split_ifs
  · exact hdown _ _
  · exact (map_zero (φ J)).symm
  · exact hup _ _
  · exact (map_zero (φ J)).symm

namespace LevelWebs

variable (Z : LevelWebs μ w)

/-- Edges of the webs for all levels that the moves do not change. -/
structure FixedEdges where
  /-- The edges for given levels. -/
  set (I : Levels μ w) : Set (Z.web I).Edge
  mem_iff {t : Fin w.length} {I J : Levels μ w} (h : I.IsNext t J) (x : (Z.web J).Edge) :
    (Z.move h).edge x ∈ set I ↔ x ∈ set J
  left_notMem {t : Fin w.length} {I J : Levels μ w} (h : I.IsNext t J) :
    (Z.web J).left (Z.move h).center ∉ set J
  right_notMem {t : Fin w.length} {I J : Levels μ w} (h : I.IsNext t J) :
    (Z.web J).right (Z.move h).center ∉ set J

/-- The webs after the strands of some edges are split. -/
@[simps]
def flagsAt (s : Z.FixedEdges) : LevelWebs μ w where
  web I := (Z.web I).flagsAt (s.set I)
  finite_vertex := Z.finite_vertex
  finite_edge := Z.finite_edge
  move h := (Z.move h).flagsAt (s.mem_iff h) (s.right_notMem h)

/-- The closing edge of the closed webs. -/
@[simps]
def closingEdge : (closed : LevelWebs μ w).FixedEdges where
  set I := {(0 : Fin (2 * w.length + 1))}
  mem_iff _ _ := .rfl
  left_notMem {t} _ _ _ h := by
    have h : letterMiddle w t = 0 := h
    exact Nat.succ_ne_zero _ congr(($h : ℕ))
  right_notMem {t} _ _ _ h := by
    have h : letterMiddle w t + 1 = 0 := h
    rw [letterMiddle_add_one] at h
    have := congr(($h : ℕ))
    simp [letterStart] at this

/-- The two outer edges of the open webs. -/
@[simps]
def outerEdges : (opened : LevelWebs μ w).FixedEdges where
  set I := {(0 : Fin (2 * w.length + 2)), Fin.last _}
  mem_iff _ _ := .rfl
  left_notMem {t} _ _ _ h := by
    have h : (letterMiddle w t).castSucc = 0 ∨ (letterMiddle w t).castSucc = Fin.last _ := h
    simp [letterMiddle, Fin.ext_iff] at h
    omega
  right_notMem {t} _ _ _ h := by
    have h : (letterMiddle w t).succ = 0 ∨ (letterMiddle w t).succ = Fin.last _ := h
    simp [letterMiddle, Fin.ext_iff] at h
    omega

end LevelWebs

end WebsterWilliamson
