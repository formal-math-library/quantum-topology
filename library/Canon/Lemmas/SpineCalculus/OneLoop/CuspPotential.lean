/-
Potentials on the truncation triangles of complete shapes.
-/
import Canon.Lemmas.SpineCalculus.OneCusped
import Canon.Lemmas.ThreeDIndex.Gluing
import Canon.Lemmas.ThreeDIndex.NormalVector
import Mathlib.Tactic.Abel

/-!
# Potentials on the truncation triangles

The shape of a tetrahedron fixes the truncation triangle at each vertex up to a similarity: as a
vector, its side in the face opposite to `b` at the vertex `a` is a multiple of `sideVector z j`,
where `j` is the parameter of the edge `{a, b}`.  If every cusp loop has holonomy `1`, the multiples
can be chosen so that the two vectors at every pair of glued sides are opposite.

## Main results

* `SpineCalculus.OneLoop.holonomy_eq_prod`: the holonomy of a cusp loop by the sides it crosses.
* `SpineCalculus.OneLoop.exists_cuspPotential`: the multiples exist for complete shapes.
-/

noncomputable section

open Finset Equiv
open TuraevViro TuraevViro.GluedTetrahedra UpperHalfSpace

namespace SpineCalculus.OneLoop

/-- The sides `1 - z`, `z`, `-1` of the triangle with the vertices `0`, `1`, `z`. -/
def sideVector (z : ℂ) : Fin 3 → ℂ :=
  ![1 - z, z, -1]

/-- The sides of a triangle with three distinct vertices do not vanish. -/
theorem sideVector_ne_zero {z : ℂ} (h : z ≠ 0 ∧ z ≠ 1) (j : Fin 3) : sideVector z j ≠ 0 := by
  fin_cases j <;> simp [sideVector, h.1, sub_ne_zero, h.2.symm]

/-- An edge parameter is minus the ratio of two sides. -/
theorem edgeParameters_eq_neg_div {z : ℂ} (h : z ≠ 0 ∧ z ≠ 1) (j : Fin 3) :
    edgeParameters z j = -(sideVector z (j + 1) / sideVector z (j + 2)) := by
  have h1 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 h.2.symm
  have h0 : z ≠ 0 := h.1
  fin_cases j <;> simp [edgeParameters, sideVector]
  · field_simp
  · field_simp
  · field_simp
    ring

/-- The three parameters around a vertex follow each other according to the parity of the
ordering. -/
theorem pairIndex_of_sign : ∀ π : Perm (Fin 4),
    (Perm.sign π = 1 ∧ pairIndex (π 0) (π 2) = (leadingEdge π).parameterIndex + 1 ∧
        pairIndex (π 0) (π 3) = (leadingEdge π).parameterIndex + 2) ∨
      (Perm.sign π = -1 ∧ pairIndex (π 0) (π 2) = (leadingEdge π).parameterIndex + 2 ∧
        pairIndex (π 0) (π 3) = (leadingEdge π).parameterIndex + 1) := by
  decide +kernel

/-- The factor of a step is minus the ratio of the sides of leaving and of entering. -/
theorem edgeParameters_zpow_sign {z : ℂ} (h : z ≠ 0 ∧ z ≠ 1) (π : Perm (Fin 4)) :
    edgeParameters z (leadingEdge π).parameterIndex ^ (-(Perm.sign π : ℤ)) =
      -(sideVector z (pairIndex (π 0) (π 3)) / sideVector z (pairIndex (π 0) (π 2))) := by
  rcases pairIndex_of_sign π with ⟨hs, h2, h3⟩ | ⟨hs, h2, h3⟩
  · rw [hs, h2, h3, edgeParameters_eq_neg_div h]
    simp [inv_neg]
  · rw [hs, h2, h3, edgeParameters_eq_neg_div h]
    simp

/-- An integer power at a sum of exponents is the product of the powers. -/
theorem zpow_sum_eq_prod {G : Type*} [CommGroupWithZero G] {a : G} (ha : a ≠ 0) {ι : Type*}
    (s : Finset ι) (g : ι → ℤ) : a ^ (∑ i ∈ s, g i) = ∏ i ∈ s, a ^ g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.sum_cons, Finset.prod_cons, zpow_add₀ ha, ih]

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The holonomy of a cusp loop is the product of the parameters of the corners of its steps,
inverted at even orderings. -/
theorem holonomy_eq_prod_edgeParameters {T : GluedTetrahedra M} {z : T.Tet → ℂ}
    (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1) (L : T.CuspLoop) :
    L.holonomy z = ∏ i, edgeParameters (z (L.step i).1)
      (leadingEdge (L.step i).2).parameterIndex ^ (-(Equiv.Perm.sign (L.step i).2 : ℤ)) := by
  classical
  have hne : ∀ t j, edgeParameters (z t) j ≠ 0 := fun t j => by
    rw [edgeParameters_eq_neg_div (hz t)]
    simp [sideVector_ne_zero (hz t)]
  simp only [CuspLoop.holonomy, CuspLoop.cornerCount, zpow_sum_eq_prod (hne _ _)]
  rw [← Fintype.prod_prod_type', Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_eq_single ((L.step i).1, (leadingEdge (L.step i).2).parameterIndex)
      fun q hq => by rw [if_neg fun h => hq (Prod.ext h.1.symm h.2.symm), zpow_zero]]
  simp

/-- **The holonomy by the sides crossed**: the product over the steps of minus the ratio of the
side of leaving to the side of entering. -/
theorem holonomy_eq_prod (L : T.CuspLoop) {z : T.Tet → ℂ} (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1) :
    L.holonomy z = ∏ i,
      -(sideVector (z (L.step i).1) (pairIndex ((L.step i).2 0) ((L.step i).2 3)) /
        sideVector (z (L.step i).1) (pairIndex ((L.step i).2 0) ((L.step i).2 2))) := by
  rw [holonomy_eq_prod_edgeParameters hz]
  exact Finset.prod_congr rfl fun i _ => edgeParameters_zpow_sign (hz _) _

/-- A **crossing**: a truncation triangle with one of its sides. -/
abbrev Crossing : Type :=
  {x : (T.Tet × Fin 4) × Fin 4 // x.2 ≠ x.1.2}

variable {T}

/-- The triangle beyond the side of a crossing. -/
def beyond (x : Crossing T) : T.Tet × Fin 4 :=
  ((T.neighbourSide x.1.1.1 x.1.2).1, T.gluingPerm x.1.1.1 x.1.2 x.1.1.2)

/-- The crossing back through the same side. -/
def back (x : Crossing T) : Crossing T :=
  ⟨(beyond x, (T.neighbourSide x.1.1.1 x.1.2).2), fun h => by
    rw [← T.gluingPerm_apply_self] at h
    exact x.2 ((T.gluingPerm _ _).injective h)⟩

/-- Crossing back returns to the triangle. -/
theorem beyond_back (x : Crossing T) : beyond (back x) = x.1.1 := by
  simp [beyond, back, neighbourSide_neighbourSide, gluingPerm_neighbourSide]

/-- Crossing back twice is the crossing. -/
theorem back_back (x : Crossing T) : back (back x) = x := by
  apply Subtype.ext
  show (beyond (back x), _) = _
  rw [beyond_back]
  refine Prod.ext rfl ?_
  show (T.neighbourSide (T.neighbourSide x.1.1.1 x.1.2).1 (T.neighbourSide x.1.1.1 x.1.2).2).2 =
    x.1.2
  exact congrArg Prod.snd (T.neighbourSide_neighbourSide x.1.1.1 x.1.2)

/-- The side of the triangle of a crossing, up to its multiple. -/
def sideOf (z : T.Tet → ℂ) (x : Crossing T) : ℂ :=
  sideVector (z x.1.1.1) (pairIndex x.1.1.2 x.1.2)

/-- The ratio of multiples that makes the vectors at the side of a crossing opposite. -/
def crossingRatio (z : T.Tet → ℂ) (x : Crossing T) : ℂ :=
  -(sideOf z x / sideOf z (back x))

variable {z : T.Tet → ℂ} (hz : T.IsCompleteShape z)
include hz

/-- The ratios of complete shapes do not vanish. -/
theorem crossingRatio_ne_zero (x : Crossing T) : crossingRatio z x ≠ 0 := by
  simp [crossingRatio, sideOf, sideVector_ne_zero (shape_ne_of_isCompleteShape hz _)]

omit hz in
/-- Backwards the ratio is inverted. -/
theorem crossingRatio_back (x : Crossing T) :
    crossingRatio z (back x) = (crossingRatio z x)⁻¹ := by
  rw [crossingRatio, crossingRatio, back_back, inv_neg, inv_div]

/-- Around a closed sequence of crossings without backtracking the ratios multiply to `1`: it
is a cusp loop. -/
theorem prod_crossingRatio_of_reduced {n : ℕ} (c : Fin (n + 1) → Crossing T)
    (hc : ∀ i, (c (i + 1)).1.1 = beyond (c i)) (hred : ∀ i, c (i + 1) ≠ back (c i)) :
    ∏ i, crossingRatio z (c i) = 1 := by
  have key (i : Fin (n + 1)) : ∃ π : Perm (Fin 4), π 0 = (c i).1.1.2 ∧ π 3 = (c i).1.2 ∧
      π 2 = (back (c (i - 1))).1.2 := by
    have h1 : (back (c (i - 1))).1.1 = (c i).1.1 := by
      rw [show (back (c (i - 1))).1.1 = beyond (c (i - 1)) from rfl, ← hc, sub_add_cancel]
    have h2 : (back (c (i - 1))).1.2 ≠ (c i).1.2 := fun h => by
      refine hred (i - 1) ?_
      rw [sub_add_cancel]
      exact (Subtype.ext (Prod.ext h1 h)).symm
    have h3 : (back (c (i - 1))).1.2 ≠ (c i).1.1.2 := h1 ▸ (back (c (i - 1))).2
    have find : ∀ a b d : Fin 4, b ≠ a → d ≠ a → d ≠ b →
        ∃ π : Perm (Fin 4), π 0 = a ∧ π 3 = b ∧ π 2 = d := by decide +kernel
    exact find _ _ _ (c i).2 h3 h2
  choose π h0 h3 h2 using key
  let L : T.CuspLoop :=
    { n := n
      step := fun i => ((c i).1.1.1, π i)
      ideal_step := fun i => (isOrientedIdeal_of_isCompleteShape hz).1 _ _
      tet_step_succ := fun i => by
        show ((c (i + 1)).1.1.1, π (i + 1) 2) = T.neighbourSide (c i).1.1.1 (π i 3)
        rw [h2, h3, add_sub_cancel_right, hc]
        rfl
      vertex_step_succ := fun i => by
        show π (i + 1) 0 = T.gluingPerm (c i).1.1.1 (π i 3) (π i 0)
        rw [h0, h0, h3, hc]
        rfl }
  have hL := holonomy_eq_one_of_isCompleteShape hz L
  rw [holonomy_eq_prod T L (shape_ne_of_isCompleteShape hz)] at hL
  refine Eq.trans ?_ hL
  show _ = ∏ i : Fin (n + 1), -(sideVector (z (c i).1.1.1) (pairIndex (π i 0) (π i 3)) /
    sideVector (z (c i).1.1.1) (pairIndex (π i 0) (π i 2)))
  have hin (i : Fin (n + 1)) :
      sideVector (z (c i).1.1.1) (pairIndex (c i).1.1.2 (π i 2)) =
        sideOf z (back (c (i - 1))) := by
    rw [h2, sideOf, show (back (c (i - 1))).1.1 = (c i).1.1 from by
      rw [show (back (c (i - 1))).1.1 = beyond (c (i - 1)) from rfl, ← hc, sub_add_cancel]]
  simp only [h0, h3, hin, crossingRatio, ← neg_div, Finset.prod_div_distrib]
  congr 1
  exact (Equiv.prod_comp (Equiv.subRight (1 : Fin (n + 1))) fun i => sideOf z (back (c i))).symm

/-- Around every closed sequence of crossings the ratios multiply to `1`. -/
theorem prod_crossingRatio_of_closed : ∀ {n : ℕ} (c : Fin (n + 1) → Crossing T),
    (∀ i, (c (i + 1)).1.1 = beyond (c i)) → ∏ i, crossingRatio z (c i) = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c hc
    by_cases hred : ∀ i, c (i + 1) ≠ back (c i)
    · exact prod_crossingRatio_of_reduced hz c hc hred
    simp only [not_forall, not_not] at hred
    obtain ⟨i, hi⟩ := hred
    match n, c, i with
    | 0, c, i =>
      rw [show i + 1 = i from Fin.ext (by omega)] at hi
      exact absurd (congrArg (fun x : Crossing T => (x.1.1.1, x.1.2)) hi)
        (T.neighbourSide_ne _ _).symm
    | m + 1, c, i =>
      -- rotate so that the backtrack is at the two last places
      let d : Fin (m + 2) → Crossing T := fun j => c (j + (i + 2))
      have hd (j) : (d (j + 1)).1.1 = beyond (d j) := by
        simp only [d]
        rw [add_right_comm]
        exact hc _
      have hlast : d (Fin.last (m + 1)) = c (i + 1) := by
        simp only [d]
        congr 1
        rw [Fin.last, show (⟨m + 1, by omega⟩ : Fin (m + 2)) = -1 from by ext; simp [Fin.val_neg]]
        rw [add_left_comm, show (2 : Fin (m + 1 + 1)) = 1 + 1 from by ext; simp [Fin.val_add],
          neg_add_cancel_left]
      have hpen : d ((Fin.last m).castSucc) = c i := by
        simp only [d]
        congr 1
        have : ((Fin.last m).castSucc : Fin (m + 2)) + 2 = 0 := by
          ext; simp [Fin.val_add]
        rw [add_left_comm, this, add_zero]
      have hprod : ∏ j, crossingRatio z (c j) = ∏ j, crossingRatio z (d j) :=
        (Equiv.prod_comp (Equiv.addRight (i + 2)) fun j => crossingRatio z (c j)).symm
      rw [hprod, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, hlast, hpen, hi,
        crossingRatio_back, mul_assoc, mul_inv_cancel₀ (crossingRatio_ne_zero hz _), mul_one]
      cases m with
      | zero => simp
      | succ k =>
        refine ih k (by omega) (fun j => d j.castSucc.castSucc) fun j => ?_
        by_cases hj : j = Fin.last k
        · subst hj
          have e1 : ((Fin.last k + 1).castSucc.castSucc : Fin (k + 1 + 2)) =
              Fin.last (k + 2) + 1 := by simp
          have e2 : ((Fin.last k).castSucc.castSucc : Fin (k + 1 + 2)) + 1 =
              (Fin.last (k + 1)).castSucc := by ext; simp
          show (d _).1.1 = beyond (d _)
          rw [e1, hd, hlast, hi, beyond_back, ← hpen, ← e2, hd]
        · have e : ((j + 1).castSucc.castSucc : Fin (k + 1 + 2)) = j.castSucc.castSucc + 1 := by
            have := Fin.val_lt_last hj
            ext
            simp [Fin.val_add, Nat.mod_eq_of_lt, show j.val + 1 < k + 1 by omega]
          show (d _).1.1 = beyond (d _)
          rw [e]
          exact hd _

omit hz

/-- Two triangles joined by crossings, with the product of their ratios. -/
inductive Reaches (z : T.Tet → ℂ) : T.Tet × Fin 4 → T.Tet × Fin 4 → ℂ → Prop
  | refl (v) : Reaches z v v 1
  | cross {v w r} (x : Crossing T) : Reaches z v w r → x.1.1 = w →
      Reaches z v (beyond x) (r * crossingRatio z x)

/-- Joined triangles are joined by a sequence of crossings. -/
theorem Reaches.exists_seq {v w : T.Tet × Fin 4} {r : ℂ} (h : Reaches z v w r) :
    ∃ (n : ℕ) (c : Fin n → Crossing T) (p : Fin (n + 1) → T.Tet × Fin 4),
      p 0 = v ∧ p (Fin.last n) = w ∧
        (∀ i, (c i).1.1 = p i.castSucc ∧ beyond (c i) = p i.succ) ∧
          r = ∏ i, crossingRatio z (c i) := by
  induction h with
  | refl => exact ⟨0, Fin.elim0, fun _ => v, rfl, rfl, fun i => i.elim0, by simp⟩
  | @cross w r x _ hx ih =>
    obtain ⟨n, c, p, h0, hl, hp, rfl⟩ := ih
    refine ⟨n + 1, Fin.snoc c x, Fin.snoc p (beyond x), ?_, by simp, fun i => ?_, ?_⟩
    · rw [← Fin.castSucc_zero, Fin.snoc_castSucc, h0]
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simp [hx, hl]
      · simp [hp i, ← Fin.castSucc_succ]
    · simp [Fin.prod_univ_castSucc]

/-- A closed sequence of crossings has the ratio `1`. -/
theorem Reaches.eq_one (hz : T.IsCompleteShape z) {v : T.Tet × Fin 4} {r : ℂ}
    (h : Reaches z v v r) : r = 1 := by
  obtain ⟨n, c, p, h0, hl, hp, rfl⟩ := h.exists_seq
  match n, c, p with
  | 0, c, p => simp
  | n + 1, c, p =>
    refine prod_crossingRatio_of_closed hz c fun i => ?_
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.last_add_one, (hp 0).1, (hp _).2, Fin.succ_last, hl, Fin.castSucc_zero, h0]
    · rw [Fin.coeSucc_eq_succ, (hp _).1, (hp _).2, Fin.castSucc_succ]

/-- Joins compose. -/
theorem Reaches.trans {u v w : T.Tet × Fin 4} {r s : ℂ} (h : Reaches z u v r)
    (h' : Reaches z v w s) : Reaches z u w (r * s) := by
  induction h' with
  | refl => simpa using h
  | cross x _ hx ih => simpa [mul_assoc] using ih.cross x hx

/-- Joins can be reversed. -/
theorem Reaches.symm {v w : T.Tet × Fin 4} {r : ℂ} (h : Reaches z v w r) :
    ∃ s, Reaches z w v s := by
  induction h with
  | refl => exact ⟨1, .refl v⟩
  | cross x _ hx ih =>
    obtain ⟨s, hs⟩ := ih
    have h1 := (Reaches.refl (z := z) (beyond x)).cross (back x) rfl
    rw [beyond_back, hx] at h1
    exact ⟨_, h1.trans hs⟩

/-- **The multiples exist**: complete shapes give every truncation triangle a scale at which
vectors at glued sides are opposite. -/
theorem exists_cuspPotential (hz : T.IsCompleteShape z) :
    ∃ μ : T.Tet → Fin 4 → ℂ, (∀ t a, μ t a ≠ 0) ∧ ∀ t a b, b ≠ a →
      μ (T.neighbourSide t b).1 (T.gluingPerm t b a) *
          sideVector (z (T.neighbourSide t b).1)
            (pairIndex (T.gluingPerm t b a) (T.neighbourSide t b).2) =
        -(μ t a * sideVector (z t) (pairIndex a b)) := by
  let E : Setoid (T.Tet × Fin 4) :=
    ⟨fun v w => ∃ r, Reaches z v w r,
      ⟨fun v => ⟨1, .refl v⟩, fun ⟨_, h⟩ => h.symm, fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.trans h'⟩⟩⟩
  have hroot (v : T.Tet × Fin 4) : ∃ r, Reaches z (Quotient.out (Quotient.mk E v)) v r :=
    Quotient.mk_out (s := E) v
  choose R hR using hroot
  have hR0 (v) : R v ≠ 0 := by
    obtain ⟨n, c, p, -, -, -, e⟩ := (hR v).exists_seq
    rw [e, Finset.prod_ne_zero_iff]
    exact fun i _ => crossingRatio_ne_zero hz _
  refine ⟨fun t a => R (t, a), fun t a => hR0 _, fun t a b hb => ?_⟩
  let x : Crossing T := ⟨((t, a), b), hb⟩
  have hsame : Quotient.mk E (beyond x) = Quotient.mk E x.1.1 :=
    Quotient.sound ((Reaches.refl (z := z) x.1.1).cross x rfl |>.symm)
  have h1 : Reaches z (Quotient.out (Quotient.mk E x.1.1)) (beyond x) (R (beyond x)) :=
    hsame ▸ hR (beyond x)
  have h2 := (hR x.1.1).cross x rfl
  obtain ⟨s, hs⟩ := h1.symm
  have h3 : R (beyond x) * s = R x.1.1 * crossingRatio z x * s :=
    ((h1.trans hs).eq_one hz).trans ((h2.trans hs).eq_one hz).symm
  have hs0 : s ≠ 0 := fun e => by simpa [e] using (h1.trans hs).eq_one hz
  have h4 : R (beyond x) = R (t, a) * crossingRatio z x := mul_right_cancel₀ hs0 h3
  show R (beyond x) * sideOf z (back x) = -(R (t, a) * sideOf z x)
  have hb0 : sideOf z (back x) ≠ 0 := sideVector_ne_zero (shape_ne_of_isCompleteShape hz _) _
  rw [h4, crossingRatio, mul_neg, neg_mul, mul_assoc, div_mul_cancel₀ _ hb0]

end SpineCalculus.OneLoop

end
