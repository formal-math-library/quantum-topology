import Canon.Lemmas.Soergel.Yified.BasepointSplit
import Canon.Lemmas.Soergel.Yified.Lefschetz.Algebra
import Canon.Lemmas.Soergel.Yified.Lefschetz.ClassUniqueness
import Canon.Lemmas.Soergel.Yified.TautologicalQuotient

/-!
# The Lefschetz property at a base point

For a braid word that closes to a knot the Lefschetz property of the second tautological
operators on the y-ified homology gives that of the operator `F 2` on the homology at the base
point: it descends to the quotient by `x` and `y`, and that quotient is two copies of the homology
that leaves out the exterior generator of the base point.

## Main results

* `Soergel.IsLefschetz.of_prodMap`.
* `Soergel.TwistedAction.isLefschetz_tautologicalHomology`.
* `Soergel.isLefschetz_basepointClass`.
-/

open TensorProduct

noncomputable section

namespace Soergel

/-- An operator whose double is Lefschetz for a shift of the second copy along a fixed weight is
Lefschetz. -/
theorem IsLefschetz.of_prodMap {k : Type} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]
    {G : Module.End k V} {Q : ℤ → ℤ → ℤ → Submodule k V} {γ da dj : ℤ}
    (h : IsLefschetz (G.prodMap G) (fun a j b => (Q a j b).prod (Q (a + da) (j + dj) b)) γ) :
    IsLefschetz G Q γ := by
  have hpow : ∀ (m : ℕ) (v w : V), ((G.prodMap G) ^ m) (v, w) = ((G ^ m) v, (G ^ m) w) := by
    intro m
    induction m with
    | zero => exact fun v w => rfl
    | succ m ih =>
      intro v w
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
        Module.End.mul_apply, ih, LinearMap.prodMap_apply]
  intro a j b m hw
  obtain ⟨hmaps, hinj, hsurj⟩ := h a j b m hw
  refine ⟨fun v hv => ?_, fun v hv v' hv' heq => ?_, fun y hy => ?_⟩
  · have h₁ := hmaps (x := (v, 0)) ⟨hv, zero_mem _⟩
    rw [hpow] at h₁
    exact h₁.1
  · have h₁ := hinj (x₁ := (v, 0)) ⟨hv, zero_mem _⟩ (x₂ := (v', 0)) ⟨hv', zero_mem _⟩
      (by rw [hpow, hpow, heq])
    exact congrArg Prod.fst h₁
  · obtain ⟨⟨v, w⟩, hvw, he⟩ := hsurj (a := (y, 0)) ⟨hy, zero_mem _⟩
    rw [hpow] at he
    exact ⟨v, hvw.1, congrArg Prod.fst he⟩

namespace TwistedAction

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {M : BimoduleComplex k n}
  {σ : Equiv.Perm (Fin n)} (T : TwistedAction M σ) {r : Fin n}

omit [CharZero k] in
/-- For a single cycle the Lefschetz property of the twisted action is that of the second
tautological operator on y-ified homology, the centre being `1 - n`. -/
theorem isLefschetz_tautologicalHomology (h : T.IsLefschetz) (hσ : ∀ i, σ.SameCycle r i) :
    Soergel.IsLefschetz (T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) 2)
        T.homologyPiece (1 - (n : ℤ)) := by
  classical
  let _ := Fintype.ofFinite (Quotient (Equiv.Perm.SameCycle.setoid σ))
  obtain ⟨A, hA, hclass⟩ := T.yifiedClass_eq_classOperator hσ
  have h₁ := h _ (Quotient.mk (Equiv.Perm.SameCycle.setoid σ)) Quotient.mk_surjective
    (fun i j => Quotient.eq) _ A hA
  have hcard : Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨Quotient.mk _ r, fun c => Quotient.inductionOn c fun i =>
      Quotient.sound (hσ i).symm⟩
  have hF : T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) 2 =
      T.labelledClassAct hA := by
    rw [T.tautologicalHomology_eq_homologyEnd hσ 2]
    refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
    exact congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun hclass v.1))
  rw [hcard, Nat.cast_one] at h₁
  rw [hF]
  exact h₁

/-- The descent of the Lefschetz property to the quotient by the variables `x` and `y` of the
base point. -/
theorem isLefschetz_mapQ_tautologicalHomology (h : T.IsLefschetz) (hσ : ∀ i, σ.SameCycle r i) :
    Soergel.IsLefschetz
      ((LinearMap.range (T.xAct r) ⊔ LinearMap.range (T.yAct (Quotient.mk _ r))).mapQ _
        (T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) 2)
        fun _ hz => T.tautologicalHomology_mem_sup hσ le_rfl hz)
      (fun a j b => (T.homologyPiece a j b).map
        (LinearMap.range (T.xAct r) ⊔ LinearMap.range (T.yAct (Quotient.mk _ r))).mkQ)
      (1 - (n : ℤ)) := by
  have hrel := T.homology_relations r r (Quotient.mk _ r) (Quotient.mk _ r)
  refine (T.isLefschetz_tautologicalHomology h hσ).descent T.isInternal_homologyPiece
    (fun a j b v hv => (hrel.2.2.2.2.2.2.2 a j b v hv).1)
    (fun a j b v hv => (hrel.2.2.2.2.2.2.2 a j b v hv).2.1)
    (fun a j b v hv => ?_) (T.tautologicalHomology_comp_xAct hσ 2) ?_ _
  · have h₁ := T.tautologicalHomology_mem_homologyPiece hσ 2 hv
    norm_num at h₁
    exact h₁
  · rw [sub_eq_iff_eq_add]
    exact (T.tautologicalHomology_commutator_yAct hσ 2).trans (by simp; rfl)

end TwistedAction

/-- For a braid word that closes to a knot, the Lefschetz property of the second tautological
operators gives that of `F 2` on the homology at the base point without its exterior
generator. -/
theorem isLefschetz_basepointClass {k : Type} [Field k] [CharZero k] {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (r : Fin n)
    (hσ : ∀ i, (Braid.BraidGroup.toPerm n
      (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹.SameCycle r i)
    (h : (rouquierAction k n w).IsLefschetz) :
    IsLefschetz ((rouquierAction k n w).basepointClass r (Finset.Subset.refl _) hσ 2 le_rfl)
      ((rouquierEH k n w).basepointPiece (Finset.univ.erase r) r) (1 - (n : ℤ)) := by
  obtain ⟨e, he, heF, -⟩ := exists_quotientEquiv_basepointHomology_rouquier (k := k) n w r hσ
  obtain ⟨q, hq, hqF, -⟩ := (rouquierAction k n w).exists_basepointHomologyEquiv_prod hσ
  have h₁ : IsLefschetz
      ((rouquierAction k n w).basepointClass r (Finset.erase_subset _ _) hσ 2 le_rfl)
      ((rouquierEH k n w).basepointPiece Finset.univ r) (1 - (n : ℤ)) :=
    ((rouquierAction k n w).isLefschetz_mapQ_tautologicalHomology h hσ).congr e
      (Submodule.linearMap_qext _ (LinearMap.ext fun z => heF 2 le_rfl z)) he
  refine (h₁.congr q (LinearMap.ext fun z => hqF 2 le_rfl z) fun a j b => ?_).of_prodMap
    (da := 2) (dj := -1)
  simpa only [← sub_eq_add_neg] using hq a j b

end Soergel
