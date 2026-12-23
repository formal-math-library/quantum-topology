/-
Transvections of one handle in a basis of the group of the punctured surface.
-/
import Canon.Casson.Walker
import Canon.Lemmas.Casson.MarkingOfChart
import Canon.Lemmas.Walker.Assembly.Slopes
import Canon.Lemmas.Walker.Filling.HandleTwists

/-!
# Twists of one handle and the slopes of a splitting

A free basis of the group of a surface with one boundary circle whose product of commutators is the
boundary, in one of its two senses, identifies this group with the free group of the handles.  Under
this identification the twists of the model act on the slopes of the handlebodies by transvections.

## Main result

* `ComparisonTheorems.Walker.exists_handleFree_slopeWord`: the transvection of a handle along a primitive
  class.
-/

open Function StableMappingClass StableMappingClass.Twists StableMappingClass.Torelli
open Casson Casson.IsCassonOrientation
open Casson.IsWalkerInvariant (bracket)
open Surface (surfaceRelator)
open Surface.Johnson (wordStabilizer)

namespace ComparisonTheorems.Walker

variable {g : ℕ} {F : Type*} [Group F]

/-- The product of the commutators of a basis that goes to the generators of the handles. -/
theorem map_commutatorWord_eq (c : Fin (2 * g) → F) (E : F →* HandleFree g)
    (h : ∀ x, E (c (pairPlace g (pairSides g x))) = FreeGroup.of x) :
    E (commutatorWord c) = surfaceRelator g := by
  rw [commutatorWord_eq]
  unfold SU2Rep.commutatorProd surfaceRelator
  rw [List.take_of_length_le (by simp), map_list_prod, List.map_ofFn]
  congr 1
  refine congrArg List.ofFn (funext fun i => ?_)
  have h0 : E (c (pairPlace g (i, 0))) = FreeGroup.of (Sum.inl i) := h (Sum.inl i)
  have h1 : E (c (pairPlace g (i, 1))) = FreeGroup.of (Sum.inr i) := h (Sum.inr i)
  simp only [evenTerms_eq, oddTerms_eq, Function.comp_apply, map_mul, map_inv, h0, h1]

/-- The same for the reversed order of the handles and of the two generators of each. -/
theorem map_commutatorWord_eq_inv (c : Fin (2 * g) → F) (E : F →* HandleFree g)
    (h : ∀ i : Fin g, E (c (pairPlace g (i.rev, 1))) = FreeGroup.of (Sum.inl i) ∧
      E (c (pairPlace g (i.rev, 0))) = FreeGroup.of (Sum.inr i)) :
    E (commutatorWord c) = (surfaceRelator g)⁻¹ := by
  rw [commutatorWord_eq]
  unfold SU2Rep.commutatorProd surfaceRelator
  rw [List.take_of_length_le (by simp), map_list_prod, List.map_ofFn, List.prod_inv_reverse,
    List.map_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  have hr : (⟨i, by simpa using h₁⟩ : Fin g) = (⟨g - 1 - i, by simp at h₁; omega⟩ : Fin g).rev :=
    Fin.ext (by simp at h₁; simp [Fin.val_rev]; omega)
  simp only [List.getElem_reverse, List.getElem_ofFn, Function.comp_apply, List.length_ofFn,
    evenTerms_eq, oddTerms_eq, map_mul, map_inv, _root_.mul_inv_rev, hr, h]
  simp [mul_assoc]

/-- The homomorphism to the free group of a handlebody with given slopes, read on the letters of the
handles. -/
theorem lift_slopeWord_eq (c : FreeGroupBasis (Fin (2 * g)) F) (E : F ≃* HandleFree g)
    {y : Fin g → FreeGroup (Fin g)} {v : Fin g → Fin 2 → ℤ} {s : Fin g → ℤ × ℤ}
    (h : ∀ i e, powersHom y v (E (c (pairPlace g (i, e)))) =
      FreeGroup.of i ^ ![(s i).1, -(s i).2] e) (a : F) :
    c.lift (slopeWord s) a = powersHom y v (E a) := by
  refine DFunLike.congr_fun (c.ext_hom (c.lift (slopeWord s))
    ((powersHom y v).comp E.toMonoidHom) fun k => ?_) a
  obtain ⟨⟨i, e⟩, rfl⟩ := (pairPlace g).surjective k
  rw [FreeGroupBasis.lift_apply_apply]
  refine Eq.trans ?_ (h i e).symm
  simp [slopeWord]

/-- **The transvection of one handle.**  In a basis `c` of the group of a surface with one boundary
circle, some twist of the model acts on the slopes of the handlebodies by the transvection of the
handle `j` along `d`, in the sense given by the orientation `ε` of the boundary. -/
theorem exists_handleFree_slopeWord (c : FreeGroupBasis (Fin (2 * g)) F) (ε : ℤˣ) (j : Fin g)
    {d : ℤ × ℤ} (hd : IsCoprime d.1 d.2) :
    ∃ (E : F ≃* HandleFree g) (x : wordStabilizer g),
      E (commutatorWord c ^ (ε : ℤ)) = surfaceRelator g ∧
      ∀ s a, c.lift (slopeWord s)
          (E.symm ((x * chainTwist g 0 * x⁻¹ : wordStabilizer g).1 (E a))) =
        c.lift (slopeWord (update s j (s j + ((ε : ℤ) * bracket (s j) d) • d))) a := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · let E := (c.reindex ((pairSides g).trans (pairPlace g)).symm).repr
    have hE : ∀ x, E (c (pairPlace g (pairSides g x))) = FreeGroup.of x := fun x =>
      (c.reindex ((pairSides g).trans (pairPlace g)).symm).repr_apply_coe x
    have hl : ∀ s a, c.lift (slopeWord s) a =
        powersHom FreeGroup.of (fun i => ![(s i).1, -(s i).2]) (E a) := fun s =>
      lift_slopeWord_eq c E fun i e => by
        fin_cases e
        · exact (congrArg _ (hE (Sum.inl i))).trans (by simp [powersHom])
        · exact (congrArg _ (hE (Sum.inr i))).trans (by simp [powersHom])
    obtain ⟨x, hx⟩ := exists_conj_chainTwist (FreeGroup (Fin g)) j (f := ![d.1, -d.2])
      (by simpa [IsCoprime.neg_right_iff] using hd)
    refine ⟨E, x, ?_, fun s a => ?_⟩
    · rw [Units.val_one, zpow_one]
      exact map_commutatorWord_eq c E.toMonoidHom hE
    · rw [hl, hl, E.apply_symm_apply]
      refine (DFunLike.congr_fun (hx _ _) (E a)).trans ?_
      congr 2
      funext i
      rcases eq_or_ne i j with rfl | hi
      · ext e
        fin_cases e <;> simp [bracket] <;> ring
      · simp [hi]
  · let sw : Fin g ⊕ Fin g ≃ Fin g ⊕ Fin g :=
      (Equiv.sumComm _ _).trans (Equiv.sumCongr Fin.revPerm Fin.revPerm)
    let E := (c.reindex (sw.trans ((pairSides g).trans (pairPlace g))).symm).repr
    have hE : ∀ x, E (c (pairPlace g (pairSides g (sw x)))) = FreeGroup.of x := fun x =>
      (c.reindex (sw.trans ((pairSides g).trans (pairPlace g))).symm).repr_apply_coe x
    have hE0 : ∀ i, E (c (pairPlace g (i, 0))) = FreeGroup.of (Sum.inr i.rev) := fun i => by
      rw [← hE]
      simp [sw, pairSides]
    have hE1 : ∀ i, E (c (pairPlace g (i, 1))) = FreeGroup.of (Sum.inl i.rev) := fun i => by
      rw [← hE]
      simp [sw, pairSides]
    have hl : ∀ s a, c.lift (slopeWord s) a =
        powersHom (fun i => FreeGroup.of i.rev) (fun i => ![-(s i.rev).2, (s i.rev).1]) (E a) :=
      fun s => lift_slopeWord_eq c E fun i e => by
        fin_cases e
        · exact (congrArg _ (hE0 i)).trans (by simp [powersHom])
        · exact (congrArg _ (hE1 i)).trans (by simp [powersHom])
    obtain ⟨x, hx⟩ := exists_conj_chainTwist (FreeGroup (Fin g)) j.rev (f := ![-d.2, d.1])
      (by simpa [IsCoprime.neg_left_iff] using hd.symm)
    refine ⟨E, x, ?_, fun s a => ?_⟩
    · rw [Units.val_neg, Units.val_one, zpow_neg, zpow_one, map_inv, inv_eq_iff_eq_inv]
      exact map_commutatorWord_eq_inv c E.toMonoidHom fun i => by
        constructor
        · exact (hE1 i.rev).trans (by simp)
        · exact (hE0 i.rev).trans (by simp)
    · rw [hl, hl, E.apply_symm_apply]
      refine (DFunLike.congr_fun (hx _ _) (E a)).trans ?_
      congr 2
      funext i
      rcases eq_or_ne i j.rev with rfl | hi
      · ext e
        fin_cases e <;> simp [bracket] <;> ring
      · have hi' : i.rev ≠ j := fun h => hi (by rw [← h, Fin.rev_rev])
        simp [hi, hi']

end ComparisonTheorems.Walker
