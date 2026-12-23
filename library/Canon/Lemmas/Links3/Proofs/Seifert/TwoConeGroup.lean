import Canon.Lemmas.Manifold3.SeifertIsotopy.TwoConeGroup
import Canon.Published3.Seifert.BorderedGroup
import Mathlib.Data.Fin.VecNotation

/-!
# The group over a disc with two cone points

The proofs about isotopies of Seifert fibrations present the group of the exterior of a fibre by
three elements: two loops round cone points and a regular fibre.  It is the official group of the
Seifert fibre space with one boundary torus over a disc with two cone points.

## Main result

* `Published3.Links.TwoConeGroup.isTwoConeGroup_iff`
-/

namespace Published3.Links.TwoConeGroup

open Seifert
open FreeGroup (of)

variable {G : Type*} [Group G]

/-- The images of the generators of the official group: the loop round the boundary is inverse to
the product of those round the cone points. -/
def images (X Y H : G) : Option (Generator 0 (2 + 1) true) → G
  | none => H
  | some (.a i) => ![X, Y, (X * Y)⁻¹] i
  | some (.u j) => j.elim0
  | some (.v j) => j.elim0

/-- The relations of the official group hold for elements with the relations of the proofs. -/
theorem lift_images {q r : ℕ} {a b : ℤ} {X Y H : G} (hX : Commute X H) (hY : Commute Y H)
    (hq : X ^ q * H ^ a = 1) (hr : Y ^ r * H ^ b = 1) :
    ∀ w ∈ borderedRelators true 0 1 ![(q, a), (r, b)], FreeGroup.lift (images X Y H) w = 1 := by
  rintro w (rfl | ⟨x, rfl⟩ | ⟨i, rfl⟩)
  · simp [orbifoldWord, images]
  · cases x with
    | a i =>
      have hc : Commute (![X, Y, (X * Y)⁻¹] i) H := by
        fin_cases i
        exacts [hX, hY, (hX.mul_left hY).inv_left]
      have h : FreeGroup.lift (images X Y H) (of (some (.a i))) = ![X, Y, (X * Y)⁻¹] i :=
        FreeGroup.lift_apply_of
      have h' : FreeGroup.lift (images X Y H) (of none) = H := FreeGroup.lift_apply_of
      rw [map_mul, map_mul, map_mul, map_inv, map_zpow, h, h']
      change _ * _ ^ (-1 : ℤ) = _
      rw [zpow_neg_one, mul_assoc _ H, ← hc.eq, inv_mul_cancel_left, mul_inv_cancel]
    | u j => exact j.elim0
    | v j => exact j.elim0
  · fin_cases i
    · simpa [images] using hq
    · simpa [images] using hr

section Relations

variable {q r : ℕ} {a b : ℤ}

/-- The loop round a cone point or the boundary, in the official group. -/
abbrev loop (i : Fin 3) : BorderedGroup true 0 1 ![(q, a), (r, b)] :=
  PresentedGroup.of (some (.a i))

/-- The loops commute with the fibre. -/
theorem commute_loop (i : Fin 3) :
    Commute (loop i : BorderedGroup true 0 1 ![(q, a), (r, b)]) BorderedGroup.fibre := by
  have h := PresentedGroup.one_of_mem (rels := borderedRelators true 0 1 ![(q, a), (r, b)])
    (Set.mem_insert_of_mem _ (Or.inl ⟨.a i, rfl⟩))
  rw [map_mul, map_mul, map_mul, map_inv, map_zpow] at h
  change (loop i)⁻¹ * BorderedGroup.fibre * loop i * BorderedGroup.fibre ^ (-1 : ℤ) = 1 at h
  rw [zpow_neg_one, mul_inv_eq_one, mul_assoc, inv_mul_eq_iff_eq_mul] at h
  exact h.symm

/-- The relation of a cone point. -/
theorem loop_pow (i : Fin 2) :
    (loop i.castSucc : BorderedGroup true 0 1 ![(q, a), (r, b)]) ^ (![(q, a), (r, b)] i).1 *
      BorderedGroup.fibre ^ (![(q, a), (r, b)] i).2 = 1 := by
  have h := PresentedGroup.one_of_mem (rels := borderedRelators true 0 1 ![(q, a), (r, b)])
    (Set.mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩))
  rw [map_mul, map_pow, map_zpow] at h
  exact h

/-- The loop round the boundary is inverse to the product of the other two. -/
theorem loop_two : (loop 2 : BorderedGroup true 0 1 ![(q, a), (r, b)]) = (loop 0 * loop 1)⁻¹ := by
  have h := PresentedGroup.one_of_mem (rels := borderedRelators true 0 1 ![(q, a), (r, b)])
    (Set.mem_insert _ _)
  simp only [orbifoldWord, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, map_mul,
    mul_one, FreeGroup.map.of, ← mul_assoc] at h
  exact eq_inv_of_mul_eq_one_right h

end Relations

/-- **The group over a disc with two cone points.** Elements `x`, `y`, `h` of a group are generators
with the presentation of the proofs exactly when an isomorphism from the official group takes the
loops round the cone points and the fibre to them. -/
theorem isTwoConeGroup_iff {q r : ℕ} {a b : ℤ} {x y h : G} :
    Manifold3.IsTwoConeGroup q r a b x y h ↔
      ∃ e : BorderedGroup true 0 1 ![(q, a), (r, b)] ≃* G,
        e (PresentedGroup.of (some (.a 0))) = x ∧ e (PresentedGroup.of (some (.a 1))) = y ∧
          e BorderedGroup.fibre = h := by
  have hgen (x : Option (Generator 0 (2 + 1) true)) :
      (PresentedGroup.of x : BorderedGroup true 0 1 ![(q, a), (r, b)]) ∈
        Subgroup.closure {loop 0, loop 1, BorderedGroup.fibre} := by
    have h0 : (loop 0 : BorderedGroup true 0 1 ![(q, a), (r, b)]) ∈
      Subgroup.closure {loop 0, loop 1, BorderedGroup.fibre} := Subgroup.subset_closure (by simp)
    have h1 : (loop 1 : BorderedGroup true 0 1 ![(q, a), (r, b)]) ∈
      Subgroup.closure {loop 0, loop 1, BorderedGroup.fibre} := Subgroup.subset_closure (by simp)
    match x with
    | none => exact Subgroup.subset_closure (by simp [BorderedGroup.fibre])
    | some (.a 0) => exact h0
    | some (.a 1) => exact h1
    | some (.a 2) =>
      change loop 2 ∈ _
      rw [loop_two]
      exact inv_mem (mul_mem h0 h1)
    | some (.u j) => exact j.elim0
    | some (.v j) => exact j.elim0
  constructor
  · intro hP
    obtain ⟨ψ, hx, hy, hh⟩ := hP.exists_hom (loop 0 : BorderedGroup true 0 1 ![(q, a), (r, b)])
      (loop 1) BorderedGroup.fibre (commute_loop 0) (commute_loop 1) (loop_pow 0) (loop_pow 1)
    let φ : BorderedGroup true 0 1 ![(q, a), (r, b)] →* G := PresentedGroup.toGroup
      (lift_images hP.commute_left hP.commute_right hP.rel_left hP.rel_right)
    have hφ (z) : φ (PresentedGroup.of z) = images x y h z := PresentedGroup.toGroup.of _
    have h1 : ψ.comp φ = .id _ := MonoidHom.eq_of_eqOn_dense (s := Set.range PresentedGroup.of)
      (PresentedGroup.closure_range_of _) (by
        rintro _ ⟨z, rfl⟩
        change ψ (φ (PresentedGroup.of z)) = PresentedGroup.of z
        rw [hφ]
        match z with
        | none => exact hh
        | some (.a 0) => exact hx
        | some (.a 1) => exact hy
        | some (.a 2) =>
          change ψ (x * y)⁻¹ = loop 2
          rw [map_inv, map_mul, hx, hy, loop_two]
        | some (.u j) => exact j.elim0
        | some (.v j) => exact j.elim0)
    have h2 : φ.comp ψ = .id _ := MonoidHom.eq_of_eqOn_dense hP.closure_eq (by
      rintro _ (rfl | rfl | rfl)
      · exact (congrArg φ hx).trans (hφ _)
      · exact (congrArg φ hy).trans (hφ _)
      · exact (congrArg φ hh).trans (hφ _))
    exact ⟨MonoidHom.toMulEquiv φ ψ h1 h2, hφ _, hφ _, hφ _⟩
  · rintro ⟨e, rfl, rfl, rfl⟩
    refine ⟨?_, (commute_loop 0).map e, (commute_loop 1).map e, ?_, ?_, ?_⟩
    · have h : Subgroup.closure {loop 0, loop 1, BorderedGroup.fibre} =
          (⊤ : Subgroup (BorderedGroup true 0 1 ![(q, a), (r, b)])) := by
        rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
        rintro _ ⟨z, rfl⟩
        exact hgen z
      have h' := congrArg (Subgroup.map e.toMonoidHom) h
      rwa [MonoidHom.map_closure, Subgroup.map_top_of_surjective _ e.surjective,
        Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton] at h'
    · rw [← map_pow, ← map_zpow, ← map_mul]
      exact (congrArg e (loop_pow 0)).trans (map_one e)
    · rw [← map_pow, ← map_zpow, ← map_mul]
      exact (congrArg e (loop_pow 1)).trans (map_one e)
    · intro G' _ X Y H hX hY hq hr
      let φ : BorderedGroup true 0 1 ![(q, a), (r, b)] →* G' :=
        PresentedGroup.toGroup (lift_images hX hY hq hr)
      have hφ (z) : φ (e.symm (e (PresentedGroup.of z))) = images X Y H z := by
        rw [e.symm_apply_apply]
        exact PresentedGroup.toGroup.of _
      exact ⟨φ.comp e.symm.toMonoidHom, hφ _, hφ _, hφ _⟩

end Published3.Links.TwoConeGroup
