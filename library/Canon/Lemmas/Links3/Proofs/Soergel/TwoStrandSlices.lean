/-
Presentations of a complex as the minimal complex of a power of the crossing.
-/
import Canon.Lemmas.Links3.Soergel.TwoStrandPower

/-!
# Presentations of the minimal complex of a power of the crossing

Some proofs describe a complex `M` of graded bimodules on two strands by inclusions and projections
of its terms, `Soergel.TwoStrand.Slices k M m`.  Such a description exists exactly when `M` is
isomorphic to the official minimal complex `Published3.twoStrandPower k m` of the braid `σ^m`, and
it consists of the inclusions and projections of the terms of that complex.

## Main results

* `Published3.Links.TwoStrandSlices.nonempty_slices_iff`: there is a description exactly when the
  two complexes are isomorphic.
* `Published3.Links.TwoStrandSlices.exists_equiv_of_slices`: the isomorphism sends the terms of a
  description to the terms of the minimal complex.
-/

noncomputable section

open Soergel BimoduleComplex TwoStrand
open Published3.TwoStrandPower

namespace Published3.Links.TwoStrandSlices

variable {k : Type} [CommRing k] {M : BimoduleComplex k 2} {m : ℕ}

/-- The inclusion of a term into the minimal complex. -/
def termIncl (l : Fin (m + 1)) : (powerTerm k l).carrier →ₗ[k] (twoStrandPower k m).carrier :=
  LinearMap.single k (fun l : Fin (m + 1) => (powerTerm k l).carrier) l

/-- The projection of the minimal complex onto a term. -/
def termProj (l : Fin (m + 1)) : (twoStrandPower k m).carrier →ₗ[k] (powerTerm k l).carrier :=
  LinearMap.proj (φ := fun l : Fin (m + 1) => (powerTerm k l).carrier) l

/-- Two elements of the minimal complex with the same components are equal. -/
theorem ext_termProj {v w : (twoStrandPower k m).carrier} (h : ∀ l, termProj l v = termProj l w) :
    v = w :=
  funext h

/-- The inclusion of a term followed by the projection onto it is the identity. -/
theorem termProj_termIncl (l : Fin (m + 1)) (t : (powerTerm k l).carrier) :
    termProj l (termIncl l t) = t :=
  Pi.single_eq_same (M := fun l : Fin (m + 1) => (powerTerm k l).carrier) l t

/-- The inclusion of a term followed by the projection onto another one is zero. -/
theorem termProj_termIncl_of_ne {l l' : Fin (m + 1)} (h : l' ≠ l) (t : (powerTerm k l).carrier) :
    termProj l' (termIncl l t) = 0 :=
  Pi.single_eq_of_ne (M := fun l : Fin (m + 1) => (powerTerm k l).carrier) h t

/-- The projection onto a term is a map of bimodules that preserves both degrees. -/
theorem isBimodHom_termProj (l : Fin (m + 1)) :
    IsBimodHom (twoStrandPower k m) (powerTerm k l) 0 0 (termProj l) where
  xl _ _ := rfl
  xr _ _ := rfl
  mem p q v hv := by
    rw [add_zero, add_zero]
    exact hv l trivial

/-- The inclusion of a term is a map of bimodules that preserves both degrees. -/
theorem isBimodHom_termIncl (l : Fin (m + 1)) :
    IsBimodHom (powerTerm k l) (twoStrandPower k m) 0 0 (termIncl l) where
  xl i t := ext_termProj fun l' => by
    rw [(isBimodHom_termProj l').xl]
    by_cases h : l' = l
    · subst h
      rw [termProj_termIncl, termProj_termIncl]
    · rw [termProj_termIncl_of_ne h, termProj_termIncl_of_ne h, map_zero]
  xr i t := ext_termProj fun l' => by
    rw [(isBimodHom_termProj l').xr]
    by_cases h : l' = l
    · subst h
      rw [termProj_termIncl, termProj_termIncl]
    · rw [termProj_termIncl_of_ne h, termProj_termIncl_of_ne h, map_zero]
  mem p q t ht l' _ := by
    rw [add_zero, add_zero]
    change termProj l' (termIncl l t) ∈ _
    by_cases h : l' = l
    · subst h
      rwa [termProj_termIncl]
    · rw [termProj_termIncl_of_ne h]
      exact zero_mem _

/-- The components of the differential of the minimal complex. -/
theorem termProj_d {l : ℕ} (h : l < m) (v : (twoStrandPower k m).carrier) :
    termProj ⟨l, Nat.lt_succ_of_lt h⟩ ((twoStrandPower k m).d v) =
      powerMap k l (termProj ⟨l + 1, Nat.succ_lt_succ h⟩ v) :=
  (sequenceComplex_d_apply _ _ (isHom_powerMap k) (powerMap_comp_powerMap k) m v
    ⟨l, Nat.lt_succ_of_lt h⟩).trans (dif_pos h)

/-- The component of the differential of the minimal complex in its lowest term. -/
theorem termProj_last_d (v : (twoStrandPower k m).carrier) :
    termProj (Fin.last m) ((twoStrandPower k m).d v) = 0 :=
  (sequenceComplex_d_apply _ _ (isHom_powerMap k) (powerMap_comp_powerMap k) m v
    (Fin.last m)).trans (dif_neg (lt_irrefl m))

/-- The differential of the minimal complex on a term. -/
theorem d_termIncl_succ {l : ℕ} (h : l < m) (t : (powerTerm k (l + 1)).carrier) :
    (twoStrandPower k m).d (termIncl ⟨l + 1, Nat.succ_lt_succ h⟩ t) =
      termIncl ⟨l, Nat.lt_succ_of_lt h⟩ (powerMap k l t) := by
  refine ext_termProj fun ⟨l', hl'⟩ => ?_
  rcases Nat.lt_succ_iff_lt_or_eq.1 hl' with h' | rfl
  · rw [termProj_d h']
    by_cases hl : l' = l
    · subst hl
      rw [termProj_termIncl, termProj_termIncl]
    · rw [termProj_termIncl_of_ne (by simpa using hl), termProj_termIncl_of_ne (by simpa using hl),
        map_zero]
  · exact (termProj_last_d _).trans
      (termProj_termIncl_of_ne (fun h' => h.ne (Fin.ext_iff.1 h').symm) _).symm

section OfEquiv

variable (e : M.carrier ≃ₗ[k] (twoStrandPower k m).carrier)
  (he : IsBimodHom M (twoStrandPower k m) 0 0 e.toLinearMap)

/-- The inclusion of a term into a complex isomorphic to the minimal complex. -/
def incl (l : Fin (m + 1)) : (powerTerm k l).carrier →ₗ[k] M.carrier :=
  e.symm.toLinearMap ∘ₗ termIncl l

/-- The projection of a complex isomorphic to the minimal complex onto a term. -/
def proj (l : Fin (m + 1)) : M.carrier →ₗ[k] (powerTerm k l).carrier :=
  termProj l ∘ₗ e.toLinearMap

include he in
/-- The inclusion of a term is a map of bimodules that preserves both degrees. -/
theorem isBimodHom_incl (l : Fin (m + 1)) : IsBimodHom (powerTerm k l) M 0 0 (incl e l) :=
  ((IsBimodHom.symm e he).comp (isBimodHom_termIncl l)).congr_deg (add_zero 0) (add_zero 0)

include he in
/-- The projection onto a term is a map of bimodules that preserves both degrees. -/
theorem isBimodHom_proj (l : Fin (m + 1)) : IsBimodHom M (powerTerm k l) 0 0 (proj e l) :=
  ((isBimodHom_termProj l).comp he).congr_deg (add_zero 0) (add_zero 0)

/-- The inclusion of a term followed by the projection onto it is the identity. -/
theorem proj_incl (l : Fin (m + 1)) (t : (powerTerm k l).carrier) : proj e l (incl e l t) = t := by
  change termProj l (e (e.symm (termIncl l t))) = t
  rw [e.apply_symm_apply, termProj_termIncl]

include he in
/-- In the homological degree of a term, its inclusion undoes the projection onto it. -/
theorem incl_proj (l : Fin (m + 1)) {p b : ℤ} (hb : b = -((l : ℕ) : ℤ)) {x : M.carrier}
    (hx : x ∈ M.piece p b) : incl e l (proj e l x) = x := by
  refine (LinearEquiv.symm_apply_eq e).2 (ext_termProj fun l' => ?_)
  by_cases h : l' = l
  · subst h
    exact termProj_termIncl l' _
  · have h1 := (isBimodHom_proj e he l').mem p b x hx
    rw [powerTerm_piece_of_ne (fun h' => h (Fin.ext (by omega))), Submodule.mem_bot] at h1
    exact (termProj_termIncl_of_ne h _).trans h1.symm

include he in
/-- A complex isomorphic to the minimal complex has no other degrees. -/
theorem piece_eq_bot {p b : ℤ} (hb : 0 < b ∨ b < -(m : ℤ)) : M.piece p b = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => e.map_eq_zero_iff.1 (ext_termProj fun l => ?_)
  have h1 := (isBimodHom_proj e he l).mem p b x hx
  have hl := l.2
  rw [powerTerm_piece_of_ne (by omega), Submodule.mem_bot] at h1
  exact h1.trans (map_zero _).symm

variable (hd : ∀ x, e (M.d x) = (twoStrandPower k m).d (e x))

include hd in
/-- The differential on the inclusion of a term. -/
theorem d_incl {l : ℕ} (h : l < m) (t : (powerTerm k (l + 1)).carrier) :
    M.d (incl e ⟨l + 1, Nat.succ_lt_succ h⟩ t) =
      incl e ⟨l, Nat.lt_succ_of_lt h⟩ (powerMap k l t) := by
  refine (LinearEquiv.eq_symm_apply e).2 ((hd _).trans ?_)
  change (twoStrandPower k m).d (e (e.symm _)) = _
  rw [e.apply_symm_apply, d_termIncl_succ h]

/-- An isomorphism with the minimal complex describes a complex by its terms. -/
def slices : Slices k M m where
  inc l := if h : l < m then incl e ⟨l + 1, Nat.succ_lt_succ h⟩ ∘ₗ
    (unshift (soergel k 2 0) _ _).symm.toLinearMap else 0
  pr l := if h : l < m then (unshift (soergel k 2 0) _ _).toLinearMap ∘ₗ
    proj e ⟨l + 1, Nat.succ_lt_succ h⟩ else 0
  incR := incl e 0
  prR := proj e 0
  isBimodHom_inc l h := by
    rw [dif_pos h]
    exact ((isBimodHom_incl e he _).comp (isBimodHom_unshift_symm _ _ _)).congr_deg
      (add_zero _) (add_zero _)
  isBimodHom_pr l h := by
    rw [dif_pos h]
    exact ((isBimodHom_unshift _ _ _).comp
      (isBimodHom_proj e he ⟨l + 1, Nat.succ_lt_succ h⟩)).congr_deg (zero_add _) (zero_add _)
  isBimodHom_incR := isBimodHom_incl e he 0
  isBimodHom_prR := (isBimodHom_proj e he 0).congr_deg neg_zero.symm neg_zero.symm
  pr_inc l h t := by
    rw [dif_pos h, dif_pos h]
    exact proj_incl e ⟨l + 1, Nat.succ_lt_succ h⟩ t
  prR_incR f := proj_incl e 0 f
  inc_pr l h p x hx := by
    rw [dif_pos h, dif_pos h]
    exact incl_proj e he ⟨l + 1, Nat.succ_lt_succ h⟩ (by push_cast; ring) hx
  incR_prR p x hx := incl_proj e he 0 (by simp) hx
  piece_eq_bot p b hb := piece_eq_bot e he hb
  d_inc_zero h t := by
    rw [dif_pos h]
    exact d_incl e hd h t
  d_inc_succ_of_even l h hl t := by
    rw [dif_pos h, dif_pos (Nat.lt_of_succ_lt h)]
    refine (d_incl e hd h t).trans (congrArg (incl e _) ?_)
    change ((soergel k 2 0).xl 0 - (soergel k 2 0).xr (if Even l then 0 else 1)) t = _
    rw [if_pos hl]
    rfl
  d_inc_succ_of_odd l h hl t := by
    rw [dif_pos h, dif_pos (Nat.lt_of_succ_lt h)]
    refine (d_incl e hd h t).trans (congrArg (incl e _) ?_)
    change ((soergel k 2 0).xl 0 - (soergel k 2 0).xr (if Even l then 0 else 1)) t = _
    rw [if_neg (Nat.not_even_iff_odd.2 hl)]
    exact ((unitMap_mulMap k 2 0 t).trans ((mul_comm _ _).trans (sub_mul _ _ _))).symm

end OfEquiv

/-- **A description of a complex by its terms** gives an isomorphism with the official minimal
complex, which sends the terms of the description to the terms of that complex. -/
theorem exists_equiv_of_slices (S : Slices k M m) :
    ∃ e : M.carrier ≃ₗ[k] (twoStrandPower k m).carrier,
      IsBimodHom M (twoStrandPower k m) 0 0 e.toLinearMap ∧
      (∀ x, e (M.d x) = (twoStrandPower k m).d (e x)) ∧
      (∀ f, e (S.incR f) = termIncl 0 f) ∧
      ∀ l (h : l < m) t, e (S.inc l t) = termIncl ⟨l + 1, Nat.succ_lt_succ h⟩ t := by
  have key (l : Fin (m + 1)) (t : (powerTerm k l).carrier) :
      slicesEquiv S (slicesIncl S l t) = termIncl l t := by
    refine ext_termProj fun l' => ?_
    change slicesProj S l' (slicesIncl S l t) = _
    by_cases h : l' = l
    · subst h
      rw [slicesProj_slicesIncl S (Nat.le_of_lt_succ l'.2), termProj_termIncl]
    · rw [slicesProj_slicesIncl_of_ne S (Nat.le_of_lt_succ l'.2) (Nat.le_of_lt_succ l.2)
        (fun h' => h (Fin.ext h')), termProj_termIncl_of_ne h]
  have hp (l : Fin (m + 1)) := isBimodHom_slicesProj S (Nat.le_of_lt_succ l.2)
  refine ⟨slicesEquiv S, ⟨fun i v => funext fun l => (hp l).xl i v,
    fun i v => funext fun l => (hp l).xr i v, fun p q v hv l _ => (hp l).mem p q v hv⟩,
    fun v => funext fun l => (slicesProj_d S v l (Nat.le_of_lt_succ l.2)).trans
      (sequenceComplex_d_apply _ _ (isHom_powerMap k) (powerMap_comp_powerMap k) m
        (slicesEquiv S v) l).symm, fun f => key 0 f, fun l h t => key ⟨l + 1, _⟩ t⟩

/-- **A complex has a description by terms** as in `Soergel.TwoStrand.Slices` exactly when it is
isomorphic to the official minimal complex of the braid `σ^m` on two strands: a linear equivalence
is a map of bimodules, preserves both degrees and commutes with the differentials. -/
theorem nonempty_slices_iff : Nonempty (Slices k M m) ↔
    ∃ e : M.carrier ≃ₗ[k] (twoStrandPower k m).carrier,
      IsBimodHom M (twoStrandPower k m) 0 0 e.toLinearMap ∧
        ∀ x, e (M.d x) = (twoStrandPower k m).d (e x) :=
  ⟨fun ⟨S⟩ => (exists_equiv_of_slices S).imp fun _ h => ⟨h.1, h.2.1⟩,
    fun ⟨e, he, hd⟩ => ⟨slices e he hd⟩⟩

end Published3.Links.TwoStrandSlices
