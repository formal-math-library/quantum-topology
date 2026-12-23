/-
The faces along the chains between surviving tetrahedra.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.Crush
import Mathlib.Tactic

/-!
# Positions on chains

Of the two surviving faces at the ends of a chain one owns it.  The chain from an owner passes
faces numbered from zero to its length; such a face determines owner and number and is glued to
none of these faces.  A deleted tetrahedron from which a surviving one can be reached lies on
exactly one such chain.

## Main definitions and results

* `NormalSurfaces.IsOwner`, `NormalSurfaces.chainFace`, `NormalSurfaces.chainPerm`.
* `NormalSurfaces.chainFace_injective`, `NormalSurfaces.partner_chainFace_ne`.
* `NormalSurfaces.exists_owner_of_reaches`.
* `NormalSurfaces.chainDepth`, `NormalSurfaces.faceDepth`: the place reserved for a chain at the
  face of its owner.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv

namespace NormalSurfaces

variable {τ : Type} [Finite τ] {q : τ → Option (Fin 3)} (g : TetrahedralGluing τ)
  (f : Survivor q × Fin 4)

/-- Of the two ends of a chain, the one that comes first in a fixed numbering owns it. -/
def IsOwner : Prop :=
  (Finite.equivFin (Survivor q × Fin 4) f).val <
    (Finite.equivFin (Survivor q × Fin 4) (crushPartner g f)).val

/-- The face number `j` of the chain from a surviving face. -/
def chainFace (j : ℕ) : τ × Fin 4 := (chainStep g q)^[j] (g.partner (f.1.1, f.2))

/-- The relabelling of the corners from a surviving face to the face number `j` of its chain. -/
def chainPerm (j : ℕ) : Perm (Fin 4) :=
  iterMap g q j (g.partner (f.1.1, f.2)) * g.vertexMap (f.1.1, f.2)

/-- The distance from the face of its owner at which the face number `j` of a chain is placed. -/
noncomputable def chainDepth (j : ℕ) : ℝ :=
  ((chainLength g f : ℝ) - j) / chainLength g f / 64

open Classical in
/-- The room that a surviving face leaves for a chain. -/
noncomputable def faceDepth : ℝ := if IsOwner g f then chainDepth g f 0 else 0

variable {g f}

/-- One of the two ends of a chain owns it. -/
theorem isOwner_or : IsOwner g f ∨ IsOwner g (crushPartner g f) := by
  rcases lt_trichotomy (Finite.equivFin (Survivor q × Fin 4) f).val
    (Finite.equivFin (Survivor q × Fin 4) (crushPartner g f)).val with h | h | h
  · exact .inl h
  · exact absurd ((Finite.equivFin _).injective (Fin.ext h)) (crushPartner_ne g f).symm
  · exact .inr (by rwa [IsOwner, crushPartner_crushPartner])

/-- The two ends of a chain do not both own it. -/
theorem not_isOwner_crushPartner (h : IsOwner g f) : ¬IsOwner g (crushPartner g f) := by
  rw [IsOwner, crushPartner_crushPartner]
  exact not_lt.2 h.le

omit [Finite τ] in
variable (g f) in
/-- A chain starts at the face glued to the surviving one. -/
theorem chainFace_zero : chainFace g f 0 = g.partner (f.1.1, f.2) := rfl

omit [Finite τ] in
variable (g f) in
/-- The faces of a chain follow the step. -/
theorem chainFace_succ (j : ℕ) : chainFace g f (j + 1) = chainStep g q (chainFace g f j) :=
  Function.iterate_succ_apply' _ _ _

variable (g f) in
/-- A chain ends at the face that crushing glues to its start. -/
theorem chainFace_length :
    chainFace g f (chainLength g f) = ((crushPartner g f).1.1, (crushPartner g f).2) := rfl

omit [Finite τ] in
variable (g f) in
/-- The first relabelling is the map of the gluing. -/
theorem chainPerm_zero : chainPerm g f 0 = g.vertexMap (f.1.1, f.2) := by
  simp [chainPerm, iterMap]

variable (g f) in
/-- The last relabelling is the map of the crushed gluing. -/
theorem chainPerm_length : chainPerm g f (chainLength g f) = crushMap g f := rfl

omit [Finite τ] in
variable (g f) in
/-- The relabellings compose along the steps. -/
theorem chainPerm_succ (j : ℕ) :
    chainPerm g f (j + 1) = stepMap g q (chainFace g f j) * chainPerm g f j := by
  rw [chainPerm, chainPerm, iterMap_add, ← mul_assoc, chainFace]
  simp [iterMap]

omit [Finite τ] in
variable (g f) in
/-- The relabelling carries the surviving face to the face of the chain. -/
theorem chainPerm_apply (j : ℕ) : chainPerm g f j f.2 = (chainFace g f j).2 := by
  rw [chainPerm, Perm.mul_apply, show f.2 = ((f.1.1, f.2) : τ × Fin 4).2 from rfl,
    g.vertexMap_self, iterMap_self]
  rfl

/-- The tetrahedra strictly inside a chain are deleted. -/
theorem exists_kind_chainFace {j : ℕ} (hj : j < chainLength g f) :
    ∃ k, q (chainFace g f j).1 = some k :=
  Option.ne_none_iff_exists'.1 (Nat.find_min (exists_chainEnd g f) hj)

/-- A face seen along the chain from the other end. -/
theorem partner_chainFace {j : ℕ} (hj : j ≤ chainLength g f) :
    g.partner (chainFace g f j) = chainFace g (crushPartner g f) (chainLength g f - j) := by
  rw [chainFace, chainFace, iterate_partner_crushPartner g f (Nat.sub_le _ _),
    Nat.sub_sub_self hj]

/-- A place on a chain determines the owner and the number. -/
theorem chainFace_injective {f' : Survivor q × Fin 4} {j j' : ℕ} (hj : j ≤ chainLength g f)
    (hj' : j' ≤ chainLength g f') (h : chainFace g f j = chainFace g f' j') :
    f = f' ∧ j = j' := by
  wlog hle : j ≤ j' generalizing f f' j j'
  · exact (this hj' hj h.symm (le_of_not_ge hle)).imp Eq.symm Eq.symm
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hle
  have h0 : g.partner (f.1.1, f.2) = (chainStep g q)^[i] (g.partner (f'.1.1, f'.2)) := by
    refine (chainStep_injective g q).iterate j ?_
    rw [← Function.iterate_add_apply]
    exact h
  rcases i with _ | i
  · have h' := congrArg g.partner h0
    rw [Function.iterate_zero_apply, g.partner_partner, g.partner_partner] at h'
    exact ⟨Prod.ext (Subtype.ext (congrArg Prod.fst h')) (congrArg (fun p : τ × Fin 4 => p.2) h' :),
        rfl⟩
  · exfalso
    rw [Function.iterate_succ_apply', chainStep] at h0
    have h' := congrArg (fun p => (g.partner p).1) h0
    simp only [g.partner_partner] at h'
    refine Nat.find_min (exists_chainEnd g f') (m := i) (by change i < chainLength g f'; omega) ?_
    change q (chainTurn q ((chainStep g q)^[i] _)).1 = none
    exact h' ▸ f.1.2

/-- No two faces of the chains from owners are glued. -/
theorem partner_chainFace_ne {f' : Survivor q × Fin 4} (hf : IsOwner g f) (hf' : IsOwner g f')
    {j j' : ℕ} (hj : j ≤ chainLength g f) (hj' : j' ≤ chainLength g f') :
    g.partner (chainFace g f j) ≠ chainFace g f' j' := by
  rw [partner_chainFace hj]
  intro h
  obtain ⟨rfl, -⟩ := chainFace_injective
    (by rw [chainLength_crushPartner]; exact Nat.sub_le _ _) hj' h
  exact not_isOwner_crushPartner hf hf'

/-- A face whose chain reaches a surviving tetrahedron lies, it or its turn, on the chain from an
owner. -/
theorem exists_owner_of_reaches {p : τ × Fin 4} (hp : q p.1 ≠ none) {i : ℕ}
    (hi : q ((chainStep g q)^[i] p).1 = none) :
    ∃ f : Survivor q × Fin 4, IsOwner g f ∧ ∃ j < chainLength g f,
      chainFace g f j = p ∨ chainFace g f j = chainTurn q p := by
  classical
  have hex : ∃ i, q ((chainStep g q)^[i] p).1 = none := ⟨i, hi⟩
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => hp ?_
    simpa [h] using Nat.find_spec hex
  set F := (chainStep g q)^[n + 1] p with hF
  have hFq : q F.1 = none := by rw [hF, ← hn]; exact Nat.find_spec hex
  set f : Survivor q × Fin 4 := (⟨F.1, hFq⟩, F.2)
  have hback : ∀ j, j ≤ n → chainFace g f j = chainTurn q ((chainStep g q)^[n - j] p) := by
    intro j hj
    have h := chainStep_iterate_reverse g q (j + 1) ((chainStep g q)^[n - j] p)
    rw [← Function.iterate_add_apply, show j + 1 + (n - j) = n + 1 by omega,
      Function.iterate_succ_apply, ← hF, chainStep, chainTurn_chainTurn] at h
    rw [← h, chainFace]
  have hlen : n < chainLength g f := by
    by_contra hge
    have h := Nat.find_spec (exists_chainEnd g f)
    change q (chainFace g f (chainLength g f)).1 = none at h
    rw [hback _ (not_lt.1 hge)] at h
    exact Nat.find_min hex (by omega : n - chainLength g f < Nat.find hex) h
  have hturn : chainFace g f n = chainTurn q p := by
    simpa using hback n le_rfl
  rcases isOwner_or (g := g) (f := f) with ho | ho
  · exact ⟨f, ho, n, hlen, .inr hturn⟩
  · refine ⟨crushPartner g f, ho, chainLength g f - (n + 1),
      by rw [chainLength_crushPartner]; omega, .inl ?_⟩
    rw [← partner_chainFace (by omega), chainFace_succ, hturn, chainStep, g.partner_partner,
      chainTurn_chainTurn]

/-- The depths decrease. -/
theorem chainDepth_lt {j : ℕ} (hj : j < chainLength g f) :
    chainDepth g f (j + 1) < chainDepth g f j := by
  have hL : (0 : ℝ) < chainLength g f := by exact_mod_cast hj.trans_le' (Nat.zero_le j)
  refine div_lt_div_of_pos_right (div_lt_div_of_pos_right ?_ hL) (by norm_num)
  push_cast
  linarith

/-- The depths decrease weakly along a chain. -/
theorem chainDepth_anti {i j : ℕ} (hij : i ≤ j) (hj : j ≤ chainLength g f) :
    chainDepth g f j ≤ chainDepth g f i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (chainDepth_lt (by omega)).le.trans (ih (by omega))

/-- The depths decrease strictly along a chain. -/
theorem chainDepth_strictAnti {i j : ℕ} (hij : i < j) (hj : j ≤ chainLength g f) :
    chainDepth g f j < chainDepth g f i :=
  (chainDepth_anti (Nat.succ_le_of_lt hij) hj).trans_lt (chainDepth_lt (by omega))

variable (g f) in
/-- At the last face the depth is zero. -/
theorem chainDepth_length : chainDepth g f (chainLength g f) = 0 := by simp [chainDepth]

/-- Depths are not negative. -/
theorem chainDepth_nonneg {j : ℕ} (hj : j ≤ chainLength g f) : 0 ≤ chainDepth g f j :=
  (chainDepth_length g f).symm.le.trans (chainDepth_anti hj le_rfl)

/-- Depths are at most `1 / 64`. -/
theorem chainDepth_le {j : ℕ} (hj : j ≤ chainLength g f) : chainDepth g f j ≤ 1 / 64 := by
  refine (chainDepth_anti (Nat.zero_le j) hj).trans ?_
  rcases eq_or_ne (chainLength g f) 0 with h | h
  · simp [chainDepth, h]
  · simp [chainDepth, h]

variable (g f) in
/-- The room left at a face is between zero and `1 / 64`. -/
theorem faceDepth_mem : 0 ≤ faceDepth g f ∧ faceDepth g f ≤ 1 / 64 := by
  rw [faceDepth]
  split_ifs
  · exact ⟨chainDepth_nonneg (Nat.zero_le _), chainDepth_le (Nat.zero_le _)⟩
  · exact ⟨le_rfl, by norm_num⟩

end NormalSurfaces
