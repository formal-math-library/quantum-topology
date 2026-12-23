/-
The free group of a bordered surface with all boundary circles but two capped.
-/
import Canon.Lemmas.Manifold3.CyclicSurgery.Strands
import Canon.Lemmas.Surface.PuncturedBasis.Words

/-!
# Capping boundary circles: the words

In the free group of a surface of genus `g` with `m + 1` boundary circles, killing all circles but
the first and the last leaves the free group on the handles and the first circle `c`, in which the
last circle is the inverse of the product of the commutators times `c`.  Killing `c` as well
leaves the surface group.  A parity that kills every boundary circle lifts to an integer valued
homomorphism that does.

## Main results

* `Manifold3.CyclicSurgery.cappedHom_peripheralWord`: the circles after capping.
* `Manifold3.CyclicSurgery.exists_int_lift`: the lift of a parity.

This file contains lemmas and auxiliary definitions only.
-/

open Surface Port.SurfaceWord
open scoped commutatorElement

namespace Manifold3.CyclicSurgery

variable {g m : ℕ}

/-- The handles numbered by pairs. -/
def handlePair (g : ℕ) : Fin g ⊕ Fin g ≃ Fin g × Fin 2 where
  toFun := Sum.elim (fun i => (i, 0)) fun i => (i, 1)
  invFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  left_inv := by rintro (i | i) <;> simp
  right_inv := by
    rintro ⟨i, j⟩
    fin_cases j <;> simp

/-- The relator of the surface in the handles numbered by pairs. -/
theorem map_handlePair_surfaceRelator (g : ℕ) :
    FreeGroup.map (handlePair g) (surfaceRelator g) = orientableWord g := by
  rw [surfaceRelator, map_list_prod, List.map_ofFn, orientableWord]
  refine congrArg _ (congrArg _ (funext fun i => ?_))
  simp [handlePair, commutatorElement_def]

/-- All boundary circles but the first and the last are killed. -/
def cappedHom (g m : ℕ) :
    FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) →* FreeGroup ((Fin g × Fin 2) ⊕ Unit) :=
  FreeGroup.lift (Sum.elim (fun x => FreeGroup.of (Sum.inl (handlePair g x)))
    fun j => if (j : ℕ) = 0 then FreeGroup.of (Sum.inr ()) else 1)

/-- The handles and the first circle among all generators. -/
def pairHom (g : ℕ) (hm : 0 < m) :
    FreeGroup ((Fin g × Fin 2) ⊕ Unit) →* FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) :=
  FreeGroup.lift (Sum.elim (fun p => FreeGroup.of (Sum.inl ((handlePair g).symm p)))
    fun _ => FreeGroup.of (Sum.inr ⟨0, hm⟩))

/-- Capping undoes the inclusion of the remaining generators. -/
theorem cappedHom_comp_pairHom (hm : 0 < m) :
    (cappedHom g m).comp (pairHom g hm) = MonoidHom.id _ :=
  FreeGroup.ext_hom _ _ fun x => by rcases x with p | u <;> simp [cappedHom, pairHom]

/-- The product of the commutators after capping. -/
theorem cappedHom_map_inl_surfaceRelator :
    cappedHom g m (FreeGroup.map Sum.inl (surfaceRelator g)) =
      FreeGroup.map Sum.inl (orientableWord g) := by
  rw [← map_handlePair_surfaceRelator, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply]
  exact DFunLike.congr_fun (FreeGroup.ext_hom ((cappedHom g m).comp (FreeGroup.map Sum.inl))
    ((FreeGroup.map Sum.inl).comp (FreeGroup.map (handlePair g))) fun x => by simp [cappedHom]) _

/-- The product of the generators of the circles after capping is the first circle. -/
theorem cappedHom_prod_inr (hm : 0 < m) :
    cappedHom g m (List.ofFn fun j => FreeGroup.of (Sum.inr j)).prod =
      FreeGroup.of (Sum.inr ()) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [map_list_prod, List.map_ofFn, List.ofFn_succ, List.prod_cons,
    List.prod_eq_one (l := List.ofFn _) (by simp [cappedHom])]
  simp [cappedHom]

/-- **The circles after capping.** The first is the free generator, the last the inverse of the
product of the commutators times it, and the others are trivial. -/
theorem cappedHom_peripheralWord (hm : 0 < m) (k : Fin (m + 1)) :
    cappedHom g m (peripheralWord g m k) =
      if k = 0 then FreeGroup.of (Sum.inr ())
      else if k = Fin.last m then
        (FreeGroup.map Sum.inl (orientableWord g) * FreeGroup.of (Sum.inr ()))⁻¹
      else 1 := by
  induction k using Fin.lastCases with
  | last =>
    rw [peripheralWord_last, map_inv, map_mul, cappedHom_map_inl_surfaceRelator,
      cappedHom_prod_inr hm,
      if_neg (fun h => hm.ne' (by simpa using congrArg Fin.val h)), if_pos rfl]
  | cast j =>
    rw [peripheralWord_castSucc, if_neg (Fin.castSucc_lt_last j).ne]
    by_cases hj : (j : ℕ) = 0
    · rw [if_pos (Fin.ext hj)]
      simp [cappedHom, hj]
    · rw [if_neg fun h => hj (by simpa using congrArg Fin.val h)]
      simp [cappedHom, hj]

/-- The first circle is killed as well. -/
def closedHom (g : ℕ) :
    FreeGroup ((Fin g × Fin 2) ⊕ Unit) →* PresentedGroup {orientableWord g} :=
  FreeGroup.lift (Sum.elim PresentedGroup.of fun _ => 1)

/-- On the handles it is the presentation of the surface group. -/
theorem closedHom_map_inl (x : FreeGroup (Fin g × Fin 2)) :
    closedHom g (FreeGroup.map Sum.inl x) = PresentedGroup.mk _ x :=
  DFunLike.congr_fun (FreeGroup.ext_hom ((closedHom g).comp (FreeGroup.map Sum.inl))
    (PresentedGroup.mk _) fun p => by simp [closedHom, PresentedGroup.of]) x

/-- **A parity lifts.** A homomorphism to `ZMod 2` that kills every circle is the reduction of an
integer valued one that kills every circle. -/
theorem exists_int_lift (Ψ : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) →* Multiplicative (ZMod 2))
    (hΨ : ∀ k, Ψ (peripheralWord g m k) = 1) :
    ∃ χ : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) →* Multiplicative ℤ,
      (∀ k, χ (peripheralWord g m k) = 1) ∧
      (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))).comp χ = Ψ := by
  choose c hc using fun x : Fin g ⊕ Fin g =>
    ZMod.intCast_surjective (Ψ (FreeGroup.of (Sum.inl x))).toAdd
  let χ : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) →* Multiplicative ℤ :=
    FreeGroup.lift (Sum.elim (fun x => Multiplicative.ofAdd (c x)) fun _ => 1)
  refine ⟨χ, fun k => ?_, FreeGroup.ext_hom _ _ fun x => ?_⟩
  · induction k using Fin.lastCases with
    | last =>
      have h : χ (FreeGroup.map Sum.inl (surfaceRelator g)) = 1 := by
        rw [surfaceRelator, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
        refine List.prod_eq_one fun y hy => ?_
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
        simp only [Function.comp_apply, map_mul, map_inv]
        rw [mul_comm (χ _) (χ _), mul_inv_cancel_right, mul_inv_cancel]
      rw [peripheralWord_last, map_inv, map_mul, h, map_list_prod, List.map_ofFn,
        List.prod_eq_one (by simp [List.mem_ofFn, χ]), one_mul, inv_one]
    | cast j => simp [χ]
  · rcases x with x | j
    · simp [χ, hc]
    · simp only [MonoidHom.comp_apply, χ, FreeGroup.lift_apply_of, Sum.elim_inr, map_one]
      simpa using (hΨ j.castSucc).symm

end Manifold3.CyclicSurgery
