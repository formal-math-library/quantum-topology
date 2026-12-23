/-
The parity of the rows of a Neumann–Zagier datum.
-/
import Canon.KnotResurgence.GluingRows
import Canon.Lemmas.FurtherTheory.KnotResurgence.CriticalSolutions.EdgeWeights

/-!
# The parity of the rows of a Neumann–Zagier datum

In each row of the matrices `A`, `B` of an ideal triangulation the sum of the products
`A i j * B i j` has the parity of the right-hand side `ν i`.  Their difference counts, modulo two,
the pairs of neighbouring edges of the tetrahedra that belong to an edge of the triangulation, or
are passed by a loop on the cusp.  Each pair lies in one face, and every face has two sides.

## Main results

* `Supplements.RowParity.two_dvd_sum_mul_sub`
-/

noncomputable section

open Finset Equiv SpineCalculus TuraevViro TuraevViro.GluedTetrahedra

namespace Supplements.RowParity

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The sum of the products of two of three numbers. -/
def pairs (g : Fin 3 → ℤ) : ℤ :=
  g 0 * g 1 + g 1 * g 2 + g 2 * g 0

/-- The sum of the opposite sums is that over the six edges. -/
theorem sum_oppositeSum (u : T.Tet → Fin 4 → Fin 4 → ℤ) (t : T.Tet) :
    ∑ j, oppositeSum u t j = u t 0 1 + u t 0 2 + u t 0 3 + u t 1 2 + u t 1 3 + u t 2 3 := by
  simp [Fin.sum_univ_three, oppositeSum]
  ring

/-- **Products of neighbouring edges.**  Let the weights of the edges of the tetrahedra have sums
around the sides that agree, modulo two, with numbers `c` of the faces.  Then the products of the
opposite sums of a tetrahedron, over all tetrahedra, count the numbers of the faces and the
weights. -/
theorem two_dvd_sum_pairs_sub {u : T.Tet → Fin 4 → Fin 4 → ℤ} {c : T.Face → ℤ}
    (hc : ∀ f b, (2 : ℤ) ∣ sideSum u (T.side (f, b)).1 (T.side (f, b)).2 - c f) :
    2 ∣ ∑ t, pairs (oppositeSum u t) - (∑ f, c f - ∑ t, ∑ j, oppositeSum u t j) := by
  have hsq (x : ℤ) : 2 ∣ x ^ 2 - x := by
    rw [sq, ← mul_sub_one]
    exact (Int.even_mul_pred_self x).two_dvd
  choose m hm using hc
  have h1 : ∑ t, ∑ b, sideSum u t b ^ 2 = ∑ f, ∑ b, (c f + 2 * m f b) ^ 2 := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Equiv.sum_comp T.side]
    exact sum_congr rfl fun x _ => by rw [← hm x.1 x.2, add_sub_cancel]
  have h2 (t : T.Tet) : ∑ b, sideSum u t b ^ 2 = 2 * (pairs (oppositeSum u t) +
      (u t 0 1 ^ 2 + u t 0 2 ^ 2 + u t 0 3 ^ 2 + u t 1 2 ^ 2 + u t 1 3 ^ 2 + u t 2 3 ^ 2)) := by
    simp [Fin.sum_univ_four, sideSum, pairs, oppositeSum]
    ring
  have h3 (f : T.Face) : ∑ b, (c f + 2 * m f b) ^ 2 =
      2 * (c f ^ 2 + 2 * (c f * (m f true + m f false) + (m f true ^ 2 + m f false ^ 2))) := by
    rw [Fintype.sum_bool]
    ring
  rw [sum_congr rfl fun t _ => h2 t, sum_congr rfl fun f _ => h3 f, ← mul_sum, ← mul_sum,
    mul_right_inj' two_ne_zero, sum_add_distrib, sum_add_distrib (f := fun f => c f ^ 2),
    ← mul_sum] at h1
  have h5 : 2 ∣ ∑ f, (c f ^ 2 - c f) := dvd_sum fun f _ => hsq _
  have h6 : 2 ∣ ∑ t, ((u t 0 1 ^ 2 + u t 0 2 ^ 2 + u t 0 3 ^ 2 + u t 1 2 ^ 2 + u t 1 3 ^ 2 +
      u t 2 3 ^ 2) - ∑ j, oppositeSum u t j) :=
    dvd_sum fun t _ => by
      simp only [sum_oppositeSum, add_sub_add_comm]
      exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (hsq _) (hsq _)) (hsq _)) (hsq _)) (hsq _))
        (hsq _)
  rw [sum_sub_distrib] at h5 h6
  omega

open Classical in
/-- **The row of an edge** has an even number of products. -/
theorem two_dvd_sum_pairs_edgeCount (e : T.Edge) :
    2 ∣ ∑ t, pairs fun j => (T.edgeCount e t j : ℤ) := by
  set u : T.Tet → Fin 4 → Fin 4 → ℤ := fun t a b => (Pi.single e 1 : T.Edge → ℤ) (T.joinEdge t a b)
    with hudef
  have hu (t : T.Tet) : oppositeSum u t = fun j => (T.edgeCount e t j : ℤ) := by
    funext j
    rw [← sum_edgeCount_smul_eq_oppositeSum]
    simp [Pi.single_apply]
  have hs (t : T.Tet) (a b : Fin 4) : u t a b = u t b a := by
    simp only [hudef, joinEdge, TetEdge.join_comm a b]
  have hglue (f : T.Face) : sideSum u (T.side (f, true)).1 (T.side (f, true)).2 =
      sideSum u (T.side (f, false)).1 (T.side (f, false)).2 := by
    obtain ⟨π, hb⟩ : ∃ π : Perm (Fin 4), π 3 = (T.side (f, false)).2 :=
      ⟨swap 3 _, swap_apply_left _ _⟩
    have i := (T.perm f).injective.comp π.injective
    have hne {i j : Fin 4} (h : i ≠ j) := π.injective.ne h
    rw [← T.perm_apex f, ← hb, sideSum_eq hs _ (hne (i := 0) (j := 1) (by decide))
      (hne (i := 0) (j := 2) (by decide)) (hne (by decide)) (hne (by decide)) (hne (by decide))
      (hne (by decide)), sideSum_eq hs _ (a := T.perm f (π 0)) (b := T.perm f (π 1))
      (c := T.perm f (π 2)) (d := T.perm f (π 3)) (i.ne (by decide : (0 : Fin 4) ≠ 1))
      (i.ne (by decide : (0 : Fin 4) ≠ 2)) (i.ne (by decide : (0 : Fin 4) ≠ 3))
      (i.ne (by decide : (1 : Fin 4) ≠ 2)) (i.ne (by decide : (1 : Fin 4) ≠ 3))
      (i.ne (by decide : (2 : Fin 4) ≠ 3))]
    have h3 {j : Fin 4} (h : j ≠ 3) : π j ≠ (T.side (f, false)).2 := hb ▸ hne h
    simp only [hudef, T.joinEdge_glue f (hne (show (0 : Fin 4) ≠ 1 by decide)) (h3 (by decide))
      (h3 (by decide)), T.joinEdge_glue f (hne (show (0 : Fin 4) ≠ 2 by decide)) (h3 (by decide))
      (h3 (by decide)), T.joinEdge_glue f (hne (show (1 : Fin 4) ≠ 2 by decide)) (h3 (by decide))
      (h3 (by decide))]
  have h := two_dvd_sum_pairs_sub (u := u)
    (c := fun f => sideSum u (T.side (f, false)).1 (T.side (f, false)).2) fun f b => by
      cases b
      · simp
      · simp [hglue f]
  have h1 := sum_sides_eq (sideSum u) hglue
  have h2 (t : T.Tet) : ∑ d, sideSum u t d = 2 • ∑ j, oppositeSum u t j := by
    simp [sum_oppositeSum, Fin.sum_univ_four, sideSum]
    ring
  rw [sum_congr rfl fun t _ => h2 t, ← smul_sum, smul_right_inj two_ne_zero] at h1
  rw [← h1, sub_self, sub_zero] at h
  simpa only [hu] using h

open Classical in
/-- **The row of a loop on the cusp** has an even number of products. -/
theorem two_dvd_sum_pairs_cornerCount (L : T.CuspLoop) :
    2 ∣ ∑ t, pairs (L.cornerCount t) := by
  set u : T.Tet → Fin 4 → Fin 4 → ℤ := fun t a b => loopWeight L t a b + loopWeight L t b a
  have hu (t : T.Tet) : oppositeSum u t = L.cornerCount t := by
    funext j
    rw [← turningRow_eq_oppositeSum, turningRow_loopWeight]
  have h := two_dvd_sum_pairs_sub (u := u)
    (c := fun f => SpineCalculus.sideCrossings L (T.side (f, false)).1 (T.side (f, false)).2)
    fun f b => by
      cases b
      · exact FurtherTheory.CriticalSolutions.two_dvd_sum_loopWeight_sub L _ _
      · rw [← sideCrossings_side]
        exact FurtherTheory.CriticalSolutions.two_dvd_sum_loopWeight_sub L _ _
  have h1 := two_dvd_sum_cornerCount_sub L
  simp only [hu, sum_sideCrossings] at h
  omega

/-- **The rows of a Neumann–Zagier datum**: the product of the exponents has the parity of the
right-hand side. -/
theorem two_dvd_sum_mul_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {tet : ι ≃ T.Tet}
    {L : T.CuspLoop} {A B : Matrix ι ι ℤ} {ν : ι → ℤ} (h : T.HasNeumannZagierRows tet L A B ν)
    (i : ι) : 2 ∣ ∑ j, A i j * B i j - ν i := by
  have key {n : T.Tet → Fin 3 → ℤ} (hn : 2 ∣ ∑ t, pairs (n t)) :
      2 ∣ ∑ j, (n (tet j) 0 - n (tet j) 1) * (n (tet j) 2 - n (tet j) 1) + ∑ t, n t 1 := by
    rw [tet.sum_comp fun t => (n t 0 - n t 1) * (n t 2 - n t 1), ← sum_add_distrib]
    refine (dvd_sub_right hn).1 ?_
    rw [← sum_sub_distrib]
    refine dvd_sum fun t _ => ?_
    obtain ⟨k, hk⟩ := (Int.even_mul_succ_self (n t 1)).two_dvd
    exact ⟨n t 0 * n t 1 + n t 1 * n t 2 - k, by
      rw [pairs]
      linear_combination -hk⟩
  obtain ⟨e, i₀, h⟩ := h
  by_cases hi : i = i₀
  · obtain ⟨h1, h2⟩ := (h i).2 hi
    rw [h2, sub_neg_eq_add, sum_congr rfl fun j _ => by rw [(h1 j).1, (h1 j).2]]
    exact key (two_dvd_sum_pairs_cornerCount L)
  · obtain ⟨h1, h2⟩ := (h i).1 hi
    rw [h2, sub_sub_eq_add_sub, sum_congr rfl fun j _ => by rw [(h1 j).1, (h1 j).2]]
    exact dvd_sub (key (two_dvd_sum_pairs_edgeCount (e i))) dvd_rfl

end Supplements.RowParity

end
