/-
Crushing the tetrahedra that carry squares.
-/
import Canon.Topology.PiecewiseLinear.Pachner
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Crushing a gluing

Given for some tetrahedra the type `k` of their squares, crushing deletes these tetrahedra.  A
square of the type `k` pairs the four faces of its tetrahedron by the double transposition
`squareMate k`; a chain of faces that enters a deleted tetrahedron through the face `a` leaves it
through `squareMate k a`, the corners being relabelled by the transposition of the two.  The
faces of the surviving tetrahedra at the two ends of a chain are glued; closed chains disappear.

## Main definitions

* `NormalSurfaces.squareMate`, `NormalSurfaces.chainTurn`, `NormalSurfaces.chainStep`.
* `NormalSurfaces.crush`: the gluing of the surviving tetrahedra.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv

namespace NormalSurfaces

variable {τ : Type*} (g : TetrahedralGluing τ) (q : τ → Option (Fin 3))

/-- The pairing of the faces of a tetrahedron by its squares of the type `k`. -/
def squareMate : Fin 3 → Perm (Fin 4) :=
  ![swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2]

/-- The mate across a square type is an involution. -/
theorem squareMate_squareMate : ∀ k a, squareMate k (squareMate k a) = a := by decide

/-- No corner is its own mate. -/
theorem squareMate_ne : ∀ k a, squareMate k a ≠ a := by decide

/-- The face by which a chain leaves the tetrahedron that it entered by the face `f`: the same
face in a tetrahedron that survives, the mate of `f` in one that is deleted. -/
def chainTurn (f : τ × Fin 4) : τ × Fin 4 :=
  (f.1, (q f.1).elim f.2 fun k => squareMate k f.2)

/-- The relabelling of the corners between the entering and the leaving face. -/
def turnMap (f : τ × Fin 4) : Perm (Fin 4) := swap f.2 (chainTurn q f).2

/-- Turning twice gives the face back. -/
theorem chainTurn_chainTurn (f : τ × Fin 4) : chainTurn q (chainTurn q f) = f := by
  rcases h : q f.1 with _ | k <;> simp [chainTurn, h, squareMate_squareMate]

/-- Exactly the faces of surviving tetrahedra are their own turns. -/
theorem chainTurn_eq_self {f : τ × Fin 4} : chainTurn q f = f ↔ q f.1 = none := by
  rcases h : q f.1 with _ | k <;> simp [chainTurn, h, Prod.ext_iff, squareMate_ne]

/-- The relabelling of a turn carries the face to its turn. -/
theorem turnMap_self (f : τ × Fin 4) : turnMap q f f.2 = (chainTurn q f).2 := swap_apply_left _ _

/-- The relabelling of the turned face is the inverse. -/
theorem turnMap_chainTurn (f : τ × Fin 4) : turnMap q (chainTurn q f) = (turnMap q f)⁻¹ := by
  rw [turnMap, chainTurn_chainTurn, turnMap, swap_inv, swap_comm]

/-- One step along a chain: out of the tetrahedron and over to the next one. -/
def chainStep (f : τ × Fin 4) : τ × Fin 4 := g.partner (chainTurn q f)

/-- The relabelling of one step. -/
def stepMap (f : τ × Fin 4) : Perm (Fin 4) := g.vertexMap (chainTurn q f) * turnMap q f

/-- The relabelling of a step carries the face to the next. -/
theorem stepMap_self (f : τ × Fin 4) : stepMap g q f f.2 = (chainStep g q f).2 := by
  simp [stepMap, chainStep, turnMap_self, g.vertexMap_self]

/-- The relabelling of `m` steps. -/
def iterMap : ℕ → τ × Fin 4 → Perm (Fin 4)
  | 0, _ => 1
  | m + 1, f => iterMap m (chainStep g q f) * stepMap g q f

/-- The relabelling of several steps carries the face along them. -/
theorem iterMap_self : ∀ (m : ℕ) (f : τ × Fin 4),
    iterMap g q m f f.2 = ((chainStep g q)^[m] f).2
  | 0, _ => rfl
  | m + 1, f => by
    rw [iterMap, Perm.mul_apply, stepMap_self, iterMap_self, Function.iterate_succ_apply]

/-- The relabellings of consecutive runs of steps compose. -/
theorem iterMap_add : ∀ (m l : ℕ) (f : τ × Fin 4),
    iterMap g q (m + l) f = iterMap g q l ((chainStep g q)^[m] f) * iterMap g q m f
  | 0, l, f => by simp [iterMap]
  | m + 1, l, f => by
    rw [Nat.succ_add, iterMap, iterMap_add, iterMap, Function.iterate_succ_apply, mul_assoc]

/-- The step along the chains is injective. -/
theorem chainStep_injective : Function.Injective (chainStep g q) := fun f f' h => by
  have := congrArg g.partner h
  simp only [chainStep, g.partner_partner] at this
  simpa [chainTurn_chainTurn] using congrArg (chainTurn q) this

/-- Turning a face far along a chain leads back as many steps. -/
theorem chainStep_iterate_reverse : ∀ (m : ℕ) (f : τ × Fin 4),
    (chainStep g q)^[m] (chainTurn q ((chainStep g q)^[m] f)) = chainTurn q f
  | 0, f => rfl
  | m + 1, f => by
    have h : chainStep g q (chainTurn q ((chainStep g q)^[m + 1] f)) =
        g.partner ((chainStep g q)^[m + 1] f) := by
      simp [chainStep, chainTurn_chainTurn]
    rw [Function.iterate_succ_apply, h, Function.iterate_succ_apply',
      show g.partner (chainStep g q ((chainStep g q)^[m] f)) = chainTurn q ((chainStep g q)^[m] f)
        from g.partner_partner _]
    exact chainStep_iterate_reverse m f

variable {g q}

/-- The tetrahedra that crushing keeps. -/
abbrev Survivor (q : τ → Option (Fin 3)) : Type _ := {t : τ // q t = none}

/-- A face of a surviving tetrahedron is its own turn. -/
theorem chainTurn_of_survivor (f : Survivor q × Fin 4) :
    chainTurn q (f.1.1, f.2) = (f.1.1, f.2) := (chainTurn_eq_self q).2 f.1.2

variable [Finite τ]

/-- From a face glued to a surviving one a chain comes to a surviving tetrahedron. -/
theorem exists_chainEnd (g : TetrahedralGluing τ) (f : Survivor q × Fin 4) :
    ∃ m, q ((chainStep g q)^[m] (g.partner (f.1.1, f.2))).1 = none := by
  have hper : (g.partner (f.1.1, f.2)) ∈ Function.periodicPts (chainStep g q) :=
    Function.mem_periodicPts.2 <| by
      obtain ⟨i, j, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite
        fun m => (chainStep g q)^[m] (g.partner (f.1.1, f.2))
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact ⟨j - i, by omega, Function.iterate_cancel (chainStep_injective g q) h.symm⟩
      · exact ⟨i - j, by omega, Function.iterate_cancel (chainStep_injective g q) h⟩
  obtain ⟨n, hn, hfix⟩ := hper
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨m, ?_⟩
  have h : chainStep g q ((chainStep g q)^[m] (g.partner (f.1.1, f.2))) =
      chainStep g q (f.1.1, f.2) := by
    rw [← Function.iterate_succ_apply' (chainStep g q) m]
    rw [hfix.eq, chainStep, chainTurn_of_survivor]
  rw [chainStep_injective g q h]
  exact f.1.2

/-- The number of deleted tetrahedra that the chain from a surviving face passes. -/
def chainLength (g : TetrahedralGluing τ) (f : Survivor q × Fin 4) : ℕ :=
  Nat.find (exists_chainEnd g f)

/-- The surviving face at the other end of the chain. -/
def crushPartner (g : TetrahedralGluing τ) (f : Survivor q × Fin 4) : Survivor q × Fin 4 :=
  (⟨((chainStep g q)^[chainLength g f] (g.partner (f.1.1, f.2))).1,
    Nat.find_spec (exists_chainEnd g f)⟩,
    ((chainStep g q)^[chainLength g f] (g.partner (f.1.1, f.2))).2)

/-- The relabelling of the corners along the chain from a surviving face. -/
def crushMap (g : TetrahedralGluing τ) (f : Survivor q × Fin 4) : Perm (Fin 4) :=
  iterMap g q (chainLength g f) (g.partner (f.1.1, f.2)) * g.vertexMap (f.1.1, f.2)

/-- The chain back from the other end: its faces are the turned faces of the chain. -/
theorem iterate_partner_crushPartner (g : TetrahedralGluing τ) (f : Survivor q × Fin 4) {j : ℕ}
    (hj : j ≤ chainLength g f) :
    (chainStep g q)^[j] (g.partner ((crushPartner g f).1.1, (crushPartner g f).2)) =
      g.partner ((chainStep g q)^[chainLength g f - j] (g.partner (f.1.1, f.2))) := by
  induction j with
  | zero => simp [crushPartner]
  | succ j ih =>
    obtain ⟨i, hi⟩ : ∃ i, chainLength g f - j = i + 1 :=
      ⟨chainLength g f - j - 1, by omega⟩
    rw [Function.iterate_succ_apply', ih (by omega), hi, Function.iterate_succ_apply',
      show chainLength g f - (j + 1) = i by omega]
    simp [chainStep, chainTurn_chainTurn, g.partner_partner]

/-- The chains in the two directions are equally long. -/
theorem chainLength_crushPartner (g : TetrahedralGluing τ) (f : Survivor q × Fin 4) :
    chainLength g (crushPartner g f) = chainLength g f := by
  refine le_antisymm (Nat.find_min' _ ?_) (not_lt.1 fun hlt => ?_)
  · rw [iterate_partner_crushPartner g f le_rfl, Nat.sub_self]
    simpa [g.partner_partner] using f.1.2
  · have h := Nat.find_spec (exists_chainEnd g (crushPartner g f))
    change q ((chainStep g q)^[chainLength g (crushPartner g f)] _).1 = none at h
    rw [iterate_partner_crushPartner g f hlt.le] at h
    obtain ⟨i, hi⟩ : ∃ i, chainLength g f - chainLength g (crushPartner g f) = i + 1 :=
      ⟨chainLength g f - chainLength g (crushPartner g f) - 1, by omega⟩
    rw [hi, Function.iterate_succ_apply', chainStep, g.partner_partner] at h
    exact Nat.find_min (exists_chainEnd g f) (m := i)
      (by change i < chainLength g f; omega) h

/-- The crushed pairing of faces is an involution. -/
theorem crushPartner_crushPartner (g : TetrahedralGluing τ) (f : Survivor q × Fin 4) :
    crushPartner g (crushPartner g f) = f := by
  have h : (chainStep g q)^[chainLength g (crushPartner g f)]
      (g.partner ((crushPartner g f).1.1, (crushPartner g f).2)) = (f.1.1, f.2) := by
    rw [chainLength_crushPartner, iterate_partner_crushPartner g f le_rfl, Nat.sub_self]
    exact g.partner_partner _
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
    (congrArg (fun p : τ × Fin 4 => p.2) h)

/-- Crushing glues no face to itself. -/
theorem crushPartner_ne (g : TetrahedralGluing τ) (f : Survivor q × Fin 4) :
    crushPartner g f ≠ f := by
  intro h
  set m := chainLength g f with hm
  have hp : ∀ j, j ≤ m → (chainStep g q)^[j] (g.partner (f.1.1, f.2)) =
      g.partner ((chainStep g q)^[m - j] (g.partner (f.1.1, f.2))) := fun j hj => by
    simpa [h] using iterate_partner_crushPartner g f hj
  rcases Nat.even_or_odd' m with ⟨k, hk | hk⟩
  · have := hp k (by omega)
    rw [show m - k = k by omega] at this
    exact g.partner_ne _ this.symm
  · have := hp (k + 1) (by omega)
    rw [show m - (k + 1) = k by omega, Function.iterate_succ_apply', chainStep] at this
    have hfix := congrArg g.partner this
    rw [g.partner_partner, g.partner_partner] at hfix
    exact Nat.find_min (exists_chainEnd g f) (m := k) (by change k < chainLength g f; omega)
      ((chainTurn_eq_self q).1 hfix)

/-- The crushed gluing carries a face to its partner. -/
theorem crushMap_self (g : TetrahedralGluing τ) (f : Survivor q × Fin 4) :
    crushMap g f f.2 = (crushPartner g f).2 := by
  rw [crushMap, Perm.mul_apply, show f.2 = ((f.1.1, f.2) : τ × Fin 4).2 from rfl,
    g.vertexMap_self, iterMap_self]
  rfl

omit [Finite τ] in
/-- The relabellings along a chain and back cancel. -/
theorem iterMap_reverse (g : TetrahedralGluing τ) : ∀ (m : ℕ) (f : τ × Fin 4),
    iterMap g q m (g.partner ((chainStep g q)^[m] f)) *
      g.vertexMap ((chainStep g q)^[m] f) * iterMap g q m f = g.vertexMap f
  | 0, f => by simp [iterMap]
  | m + 1, f => by
    have hstep : g.partner ((chainStep g q)^[m + 1] f) =
        chainTurn q ((chainStep g q)^[m] f) := by
      rw [Function.iterate_succ_apply', chainStep, g.partner_partner]
    have hnext : chainStep g q (chainTurn q ((chainStep g q)^[m] f)) =
        g.partner ((chainStep g q)^[m] f) := by
      rw [chainStep, chainTurn_chainTurn]
    have hlast : iterMap g q (m + 1) f =
        stepMap g q ((chainStep g q)^[m] f) * iterMap g q m f := by
      rw [iterMap_add g q m 1 f]; simp [iterMap]
    have hvm : g.vertexMap ((chainStep g q)^[m + 1] f) =
        (g.vertexMap (chainTurn q ((chainStep g q)^[m] f)))⁻¹ := by
      rw [Function.iterate_succ_apply', chainStep, g.vertexMap_partner]
    rw [hstep, hvm, hlast, iterMap, hnext, stepMap, stepMap, chainTurn_chainTurn,
      turnMap_chainTurn]
    have ih := iterMap_reverse g m f
    generalize iterMap g q m (g.partner ((chainStep g q)^[m] f)) = A at ih ⊢
    generalize g.vertexMap (chainTurn q ((chainStep g q)^[m] f)) = V
    generalize turnMap q ((chainStep g q)^[m] f) = T
    rw [← ih]
    group

/-- Opposite gluing maps of the crushed gluing are inverse. -/
theorem crushMap_crushPartner (g : TetrahedralGluing τ) (f : Survivor q × Fin 4) :
    crushMap g (crushPartner g f) = (crushMap g f)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [crushMap, crushMap, chainLength_crushPartner]
  have h := iterMap_reverse g (chainLength g f) (g.partner (f.1.1, f.2)) (q := q)
  rw [g.vertexMap_partner] at h
  change iterMap g q _ (g.partner _) * g.vertexMap _ * (_ * _) = 1
  rw [← mul_assoc]
  erw [h]
  simp

/-- The gluing of the tetrahedra without squares that crushing leaves: every face is glued to
the one at the other end of its chain. -/
def crush (g : TetrahedralGluing τ) (q : τ → Option (Fin 3)) : TetrahedralGluing (Survivor q) where
  partner f := crushPartner g f
  vertexMap f := crushMap g f
  partner_partner f := crushPartner_crushPartner g f
  partner_ne f := crushPartner_ne g f
  vertexMap_self f := crushMap_self g f
  vertexMap_partner f := crushMap_crushPartner g f

end NormalSurfaces
