/-
Ideals of a Lie algebra with a non-degenerate Killing form.
-/
import Canon.Lemmas.StatementNotions.SurfaceRelations.FewBrackets

/-!
# Ideals of Killing Lie algebras

Let `L` be a Lie algebra with a non-degenerate Killing form over a field, and `S` an ideal of it.
Then `S` has a non-degenerate Killing form, the derivations of `L` preserve `S`, and in
characteristic zero `S` is zero or has at least dimension three.

## Main results

* `StatementNotions.SurfaceRelations.isKilling_lieIdeal`: the Killing form of an ideal.
* `StatementNotions.SurfaceRelations.derivation_mem_lieIdeal`: derivations preserve ideals.
* `StatementNotions.SurfaceRelations.three_le_finrank_lieIdeal`: the dimension of an ideal.
* `StatementNotions.SurfaceRelations.equiv_mem_lieIdeal`: automorphisms and ideals of dimension three.
-/

open Module LieAlgebra

noncomputable section

namespace StatementNotions.SurfaceRelations

variable {E L : Type*} [Field E] [LieRing L] [LieAlgebra E L] [FiniteDimensional E L]
  [LieAlgebra.IsKilling E L] (S : LieIdeal E L)

/-- An ideal of a Lie algebra with a non-degenerate Killing form has one itself. -/
theorem isKilling_lieIdeal : LieAlgebra.IsKilling E S := by
  refine ⟨(LieSubmodule.eq_bot_iff _).2 fun x hx => Subtype.ext ?_⟩
  refine (LieSubmodule.mem_bot _).1 ((LieIdeal.isCompl_killingCompl S).disjoint.le_bot ⟨x.2, ?_⟩)
  refine (LieIdeal.mem_killingCompl E L S).2 fun y hy => ?_
  have h := (LieIdeal.mem_killingCompl E S ⊤).1 hx ⟨y, hy⟩ trivial
  rw [LieIdeal.killingForm_eq] at h
  exact h

variable {S}

/-- An ideal commutes with its orthogonal complement. -/
theorem lie_eq_zero_of_mem_killingCompl {a b : L} (ha : a ∈ S) (hb : b ∈ S.killingCompl E L) :
    ⁅a, b⁆ = 0 :=
  (LieSubmodule.mem_bot _).1 ((LieIdeal.isCompl_killingCompl S).disjoint.le_bot
    ⟨lie_mem_left E L _ a b ha, lie_mem_right E L _ a b hb⟩)

/-- Derivations preserve the ideals. -/
theorem derivation_mem_lieIdeal (n : L →+ L) (hn : ∀ l m, n ⁅l, m⁆ = ⁅n l, m⁆ + ⁅l, n m⁆) {y : L}
    (hy : y ∈ S) : n y ∈ S := by
  have hS := LieIdeal.isCompl_killingCompl S
  have hmem (l : L) : l ∈ S ⊔ S.killingCompl E L := hS.codisjoint.eq_top ▸ LieSubmodule.mem_top l
  obtain ⟨s, hs, c, hc, hsc⟩ := (LieSubmodule.mem_sup _ _ _).1 (hmem (n y))
  have h1 : c ∈ LieAlgebra.center E L := fun l => by
    obtain ⟨a, ha, b, hb, rfl⟩ := (LieSubmodule.mem_sup _ _ _).1 (hmem l)
    have h2 := hn y b
    rw [lie_eq_zero_of_mem_killingCompl hy hb, map_zero, ← hsc, add_lie,
      lie_eq_zero_of_mem_killingCompl hs hb, zero_add] at h2
    refine (LieSubmodule.mem_bot _).1 (hS.disjoint.le_bot ⟨?_, lie_mem_right E L _ _ _ hc⟩)
    rw [add_lie, lie_eq_zero_of_mem_killingCompl ha hc, zero_add, ← lie_skew,
      eq_neg_of_add_eq_zero_left h2.symm, neg_neg]
    exact lie_mem_left E L _ _ _ hy
  rw [center_eq_bot, LieSubmodule.mem_bot] at h1
  rw [← hsc, h1, add_zero]
  exact hs

variable [CharZero E] {z : L}

/-- An ideal that is not zero has at least dimension three. -/
theorem three_le_finrank_lieIdeal (hz : z ≠ 0) (hzS : z ∈ S) : 3 ≤ finrank E S := by
  have := isKilling_lieIdeal S
  let w : S := ⟨z, hzS⟩
  have hw : w ≠ 0 := fun h => hz (congrArg Subtype.val h)
  have h := two_le_finrank_range_ad (E := E) hw
  have h1 := (ad E S w).finrank_range_add_finrank_ker
  have h2 : 0 < finrank E (LinearMap.ker (ad E S w)) :=
    finrank_pos_iff_exists_ne_zero.2 ⟨⟨w, lie_self w⟩, fun h => hw (congrArg Subtype.val h)⟩
  lia

/-- An automorphism that fixes an element of an ideal of dimension three preserves the ideal. -/
theorem equiv_mem_lieIdeal (hS : finrank E S = 3) (hz : z ≠ 0) (hzS : z ∈ S) {e : L ≃ₗ⁅E⁆ L}
    (he : e z = z) {y : L} (hy : y ∈ S) : e y ∈ S := by
  have h1 : z ∈ S ⊓ S.comap (e : L →ₗ⁅E⁆ L) :=
    ⟨hzS, LieIdeal.mem_comap.2 (he.symm ▸ hzS : e z ∈ S)⟩
  have h2 : (S ⊓ S.comap (e : L →ₗ⁅E⁆ L)).toSubmodule = S.toSubmodule :=
    Submodule.eq_of_le_of_finrank_le (fun _ h => h.1)
      (hS.trans_le (three_le_finrank_lieIdeal hz h1))
  have h3 : y ∈ (S ⊓ S.comap (e : L →ₗ⁅E⁆ L)).toSubmodule := h2.symm ▸ hy
  exact LieIdeal.mem_comap.1 h3.2

/-- An automorphism that fixes an element of an ideal of dimension three preserves its orthogonal
complement. -/
theorem equiv_mem_killingCompl (hS : finrank E S = 3) (hz : z ≠ 0) (hzS : z ∈ S) {e : L ≃ₗ⁅E⁆ L}
    (he : e z = z) {y : L} (hy : y ∈ S.killingCompl E L) : e y ∈ S.killingCompl E L := by
  refine (LieIdeal.mem_killingCompl E L S).2 fun s hs => ?_
  rw [← e.apply_symm_apply s, killingForm_of_equiv_apply]
  exact (LieIdeal.mem_killingCompl E L S).1 hy _
    (equiv_mem_lieIdeal hS hz hzS ((e.symm_apply_eq).2 he.symm) hs)

end StatementNotions.SurfaceRelations
