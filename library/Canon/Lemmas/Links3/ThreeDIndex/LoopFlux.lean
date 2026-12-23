/-
The flux of a normal loop on the cusps.
-/
import Canon.Lemmas.ThreeDIndex.Gluing
import Canon.ThreeDIndex.CuspTriangulation

/-!
# The flux of a normal loop

A normal loop on the cusps leaves each triangle through one side and enters it through another one.
The crossings, counted with these signs, form a cycle.

## Main results

* `Published3.LoopFlux.flux_mem`: the flux of a loop is a cycle.
* `Published3.LoopFlux.sum_flux`: a sum over the sides of the faces weighted by the flux is a sum
  over the steps of the loop.
* `Published3.LoopFlux.sum_sub_eq_zero`: a cycle is orthogonal to the differences of a function of
  the triangles.
-/

noncomputable section

namespace Published3.LoopFlux

open TuraevViro TuraevViro.GluedTetrahedra Finset

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (L : T.CuspLoop)

/-- The side through which the step `i` leaves its triangle. -/
def exit (i : Fin (L.n + 1)) : T.Tet × Fin 4 × Fin 4 :=
  ((L.step i).1, (L.step i).2 0, (L.step i).2 3)

/-- The side through which the step `i` enters its triangle. -/
def entry (i : Fin (L.n + 1)) : T.Tet × Fin 4 × Fin 4 :=
  ((L.step i).1, (L.step i).2 0, (L.step i).2 2)

open Classical in
/-- The number of crossings out of a triangle through a side less those into it. -/
def flux (t : T.Tet) (a b : Fin 4) : ℤ :=
  ∑ i, ((if exit L i = (t, a, b) then 1 else 0) - if entry L i = (t, a, b) then 1 else 0)

/-- The side across a side of a triangle. -/
def across (T : GluedTetrahedra M) (x : T.Tet × Fin 4 × Fin 4) : T.Tet × Fin 4 × Fin 4 :=
  ((T.neighbourSide x.1 x.2.2).1, T.gluingPerm x.1 x.2.2 x.2.1, (T.neighbourSide x.1 x.2.2).2)

theorem across_across (x : T.Tet × Fin 4 × Fin 4) : across T (across T x) = x := by
  obtain ⟨t, a, b⟩ := x
  simp only [across, neighbourSide_neighbourSide, gluingPerm_neighbourSide, Equiv.symm_apply_apply]

theorem entry_add_one (i : Fin (L.n + 1)) : entry L (i + 1) = across T (exit L i) := by
  have h := L.tet_step_succ i
  simp only [Prod.ext_iff] at h
  simp only [entry, exit, across, L.vertex_step_succ i, h.1, h.2]

theorem entry_add_one_eq_iff (i : Fin (L.n + 1)) (x : T.Tet × Fin 4 × Fin 4) :
    entry L (i + 1) = x ↔ exit L i = across T x := by
  rw [entry_add_one]
  exact ⟨fun h => by rw [← h, across_across], fun h => by rw [h, across_across]⟩

open Classical in
/-- The crossings into triangles, counted at the steps before. -/
theorem flux_eq (t : T.Tet) (a b : Fin 4) :
    flux L t a b = ∑ i, ((if exit L i = (t, a, b) then 1 else 0) -
      if exit L i = across T (t, a, b) then 1 else 0) := by
  rw [flux, sum_sub_distrib, sum_sub_distrib]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin (L.n + 1)))]
  simp only [Equiv.coe_addRight, entry_add_one_eq_iff]

theorem across_side_false (f : T.Face) (a : Fin 4) :
    across T ((T.side (f, false)).1, a, (T.side (f, false)).2) =
      ((T.side (f, true)).1, T.perm f a, (T.side (f, true)).2) := by
  simp only [across, neighbourSide_side_false, gluingPerm_side_false]

/-- The flux of a loop is a cycle. -/
theorem flux_mem : flux L ∈ T.peripheralCycles := by
  classical
  refine ⟨fun t a => ?_, fun t a => ?_, fun f a ha => ?_, fun t a b h => ?_⟩
  · refine sum_eq_zero fun i _ => ?_
    rw [if_neg, if_neg, sub_zero] <;>
    · simp only [exit, entry, Prod.mk.injEq, not_and]
      rintro - rfl
      exact (L.step i).2.injective.ne (by decide)
  · simp only [flux]
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    simp only [exit, entry, Prod.mk.injEq, sum_sub_distrib, ← and_assoc, ite_and]
    split_ifs <;> simp
  · rw [flux_eq, flux_eq, ← across_side_false, across_across, ← sum_neg_distrib]
    simp only [neg_sub]
  · refine sum_eq_zero fun i _ => ?_
    rw [if_neg, if_neg, sub_zero] <;>
    · simp only [exit, entry, Prod.mk.injEq, not_and]
      rintro rfl rfl
      exact absurd (L.ideal_step i) h

/-- The face through which the step `i` leaves its triangle, and whether its second side is left. -/
def crossing (i : Fin (L.n + 1)) : T.Face × Bool :=
  T.side.symm ((L.step i).1, (L.step i).2 3)

/-- A sum over the sides of the faces weighted by the flux is the sum over the crossings of the
loop, with a minus sign where a face is crossed from its second side. -/
theorem sum_flux {A : Type*} [AddCommGroup A] (w : T.Face → Fin 4 → A) :
    ∑ f, ∑ a, flux L (T.side (f, false)).1 a (T.side (f, false)).2 • w f a =
      ∑ i, if (crossing L i).2 then
        -w (crossing L i).1 ((T.perm (crossing L i).1).symm ((L.step i).2 0))
      else w (crossing L i).1 ((L.step i).2 0) := by
  classical
  have hout (i : Fin (L.n + 1)) (f : T.Face) (a : Fin 4) :
      exit L i = ((T.side (f, false)).1, a, (T.side (f, false)).2) ↔
        crossing L i = (f, false) ∧ (L.step i).2 0 = a := by
    rw [crossing, Equiv.symm_apply_eq]
    simp only [exit, Prod.ext_iff]
    tauto
  have hin (i : Fin (L.n + 1)) (f : T.Face) (a : Fin 4) :
      exit L i = across T ((T.side (f, false)).1, a, (T.side (f, false)).2) ↔
        crossing L i = (f, true) ∧ (T.perm f).symm ((L.step i).2 0) = a := by
    rw [across_side_false, crossing, Equiv.symm_apply_eq, Equiv.symm_apply_eq]
    simp only [exit, Prod.ext_iff]
    tauto
  simp only [flux_eq, sum_smul, hout, hin]
  rw [sum_congr rfl fun f _ => sum_comm, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨f, b⟩ := crossing L i
  cases b <;> simp [ite_and, ite_smul]

/-- A cycle is orthogonal to the differences across the sides of a function of the triangles. -/
theorem sum_sub_eq_zero {A : Type*} [AddCommGroup A] {φ : T.Tet → Fin 4 → Fin 4 → ℤ}
    (hφ : φ ∈ T.peripheralCycles) (w : T.Tet → Fin 4 → A) :
    ∑ f, ∑ a, φ (T.side (f, false)).1 a (T.side (f, false)).2 •
      (w (T.side (f, false)).1 a - w (T.side (f, true)).1 (T.perm f a)) = 0 := by
  obtain ⟨h₁, h₂, h₃, -⟩ := hφ
  have key (f : T.Face) :
      ∑ a, φ (T.side (f, false)).1 a (T.side (f, false)).2 •
        (w (T.side (f, false)).1 a - w (T.side (f, true)).1 (T.perm f a)) =
      ∑ i, ∑ a, φ (T.side (f, i)).1 a (T.side (f, i)).2 • w (T.side (f, i)).1 a := by
    rw [Fintype.sum_bool, ← Equiv.sum_comp (T.perm f) fun a => φ (T.side (f, true)).1 a _ • _,
      ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : a = (T.side (f, false)).2
    · rw [ha, T.perm_apex, h₁, h₁]
      simp
    · rw [h₃ f a ha, neg_smul, smul_sub, sub_eq_neg_add]
  rw [sum_congr rfl fun f _ => key f, ← Fintype.sum_prod_type', T.side.sum_comp
    fun x => ∑ a, φ x.1 a x.2 • w x.1 a, Fintype.sum_prod_type]
  refine sum_eq_zero fun t _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun a _ => ?_
  dsimp only
  rw [← sum_smul, h₂, zero_smul]

end Published3.LoopFlux

end
