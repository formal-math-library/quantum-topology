/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.KoszulOperators
import Canon.Lemmas.OblomkovRozansky.RootForms
import Canon.MatrixFactorization.Equivariant.Fibre

/-!
# The forms in one copy beside a monomial in the others

Fixing a monomial in the roots outside the first copy cuts a form in the roots of all copies down to
one in those of the first.  When the operators of the outer roots vanish, this commutes with the
differential of forms on the forms that have no component of smaller outer degree.

## Main definitions

* `MatrixFactorization.formsSlice`: the components beside a given monomial.

## Main results

* `MatrixFactorization.formsSlice_rootDifferential`.
-/

noncomputable section

open OblomkovRozansky

namespace MatrixFactorization

variable {n l : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The components of a form beside the monomial `z` of the outer roots. -/
def formsSlice (z : Finset (Root n l)) :
    (Finset (Root n (l + 1)) → W) →ₗ[ℂ] (Finset (Root n 1) → W) :=
  LinearMap.funLeft ℂ W (Root.join 0 z)

theorem formsSlice_apply (z : Finset (Root n l)) (y : Finset (Root n (l + 1)) → W)
    (V : Finset (Root n 1)) : formsSlice z y V = y (Root.join 0 z V) :=
  rfl

theorem inner_zero_lt_outer (a : Root n 1) (b : Root n l) :
    Root.inner (0 : Fin (l + 1)) a < Root.outer 0 b :=
  Root.lt_iff.2 (Or.inl (by
    show (0 : Fin (l + 1)) < Fin.succAbove 0 b.copy
    simp [Fin.succ_pos]))

theorem shuffle_inner_join (a : Root n 1) (z : Finset (Root n l)) (V : Finset (Root n 1)) :
    Forms.shuffle {Root.inner (0 : Fin (l + 1)) a} (Root.join 0 z V) = Forms.shuffle {a} V := by
  have h : (Root.join 0 z V).filter (· < Root.inner 0 a) =
      (V.filter (· < a)).map (Root.inner 0) := by
    ext c
    rcases Root.exists_outer_or_inner 0 c with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · simp only [Finset.mem_filter, Finset.mem_map, (inner_zero_lt_outer a b).not_gt, and_false,
        false_iff, not_exists, not_and]
      exact fun b' _ e => Root.outer_ne_inner 0 b b' e.symm
    · simp [Root.inner_mem_join,
        (Root.mapCopy_strictMono (n := n) (innerCopy (0 : Fin (l + 1)))).lt_iff_lt]
  rw [Forms.shuffle_singleton_left, Forms.shuffle_singleton_left, KoszulForms.insertSign,
    KoszulForms.insertSign, h, Finset.card_map]

theorem erase_inner_join (a : Root n 1) (z : Finset (Root n l)) (V : Finset (Root n 1)) :
    (Root.join 0 z V).erase (Root.inner (0 : Fin (l + 1)) a) = Root.join 0 z (V.erase a) := by
  ext c
  rcases Root.exists_outer_or_inner 0 c with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · simp [Root.outer_mem_join, Root.outer_ne_inner]
  · simp [Root.inner_mem_join]

theorem insert_inner_join (a : Root n 1) (z : Finset (Root n l)) (V : Finset (Root n 1)) :
    insert (Root.inner (0 : Fin (l + 1)) a) (Root.join 0 z V) = Root.join 0 z (insert a V) := by
  rw [Root.join, Root.join, Finset.map_insert, Finset.union_insert]

/-- A generator of the first copy commutes with taking components beside a monomial. -/
theorem formsSlice_formsExt (z : Finset (Root n l)) (a : Root n 1)
    (y : Finset (Root n (l + 1)) → W) :
    formsSlice z (formsExt (Root.inner 0 a) y) = formsExt a (formsSlice z y) := funext fun V => by
  show (if _ ∈ Root.join 0 z V then _ else (0 : W)) = if a ∈ V then _ else 0
  simp only [Root.inner_mem_join, erase_inner_join, shuffle_inner_join, formsSlice_apply]

/-- So does removing one. -/
theorem formsSlice_formsInt (z : Finset (Root n l)) (a : Root n 1)
    (y : Finset (Root n (l + 1)) → W) :
    formsSlice z (formsInt (Root.inner 0 a) y) = formsInt a (formsSlice z y) := funext fun V => by
  show (if _ ∈ Root.join 0 z V then (0 : W) else _) = if a ∈ V then 0 else _
  simp only [Root.inner_mem_join, insert_inner_join, shuffle_inner_join, formsSlice_apply]

/-- The bracket of an outer root raises the outer degree. -/
theorem formsSlice_bracket_outer {z : Finset (Root n l)} {y : Finset (Root n (l + 1)) → W}
    (hy : ∀ U, (Root.outerPart 0 U).card < z.card → y U = 0) (p q a : Root n l) :
    formsSlice z (formsExt (Root.outer 0 p) (formsExt (Root.outer 0 q)
      (formsInt (Root.outer 0 a) y))) = 0 := by
  funext V
  show (if _ ∈ Root.join 0 z V then _ • (if _ ∈ _ then _ • (if _ ∈ _ then (0 : W) else
    _ • y _) else 0) else 0) = 0
  split_ifs with hp hq ha <;> try simp only [smul_zero]
  rw [Root.outer_mem_join] at hp
  rw [Finset.mem_erase, Root.outer_mem_join] at hq
  rw [hy _ ?_, smul_zero, smul_zero, smul_zero]
  have hqp : q ≠ p := fun e => hq.1 (congrArg _ e)
  refine lt_of_le_of_lt (Finset.card_le_card (t := insert a ((z.erase p).erase q))
    fun b hb => ?_) ?_
  · simp only [Root.outerPart, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase, Root.outer_mem_join, ne_eq, (Root.outer (0 : Fin (l + 1))).injective.eq_iff]
      at hb ⊢
    exact hb
  · refine lt_of_le_of_lt (Finset.card_insert_le _ _) ?_
    have h₁ := Finset.card_erase_add_one hp
    have h₂ := Finset.card_erase_add_one (Finset.mem_erase.2 ⟨hqp, hq.2⟩ : q ∈ z.erase p)
    omega

/-- **Beside a monomial of outer roots the differential is that of the first copy**, on forms with
no component of smaller outer degree, when the outer operators vanish. -/
theorem formsSlice_rootDifferential {L : Root n (l + 1) → Module.End ℂ W}
    {L₁ : Root n 1 → Module.End ℂ W} (hinner : ∀ a, L (Root.inner 0 a) = L₁ a)
    (houter : ∀ a, L (Root.outer 0 a) = 0) {z : Finset (Root n l)}
    {y : Finset (Root n (l + 1)) → W}
    (hy : ∀ U, (Root.outerPart 0 U).card < z.card → y U = 0) :
    formsSlice z (rootDifferential L y) = rootDifferential L₁ (formsSlice z y) := by
  have hsum : ∀ F : Root n (l + 1) → Finset (Root n 1) → W,
      (∀ a, F (Root.outer 0 a) = 0) → ∑ a, F a = ∑ a : Root n 1, F (Root.inner 0 a) := fun F hF =>
    (Fintype.sum_of_injective (Root.inner (0 : Fin (l + 1))) (Root.inner 0).injective _ F
      (fun b hb => by
        rcases Root.exists_outer_or_inner 0 b with ⟨c, rfl⟩ | ⟨c, rfl⟩
        · exact hF c
        · exact absurd ⟨c, rfl⟩ hb) fun _ => rfl).symm
  simp only [rootDifferential, rootBracket, LinearMap.sub_apply, LinearMap.sum_apply,
    Module.End.mul_apply, map_sub, map_sum]
  refine congrArg₂ (· - ·) ((hsum _ fun a => ?_).trans (Finset.sum_congr rfl fun a _ => ?_))
    ((hsum _ fun a => Finset.sum_eq_zero fun j _ => ?_).trans
      (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_))
  · rw [houter, map_zero, LinearMap.zero_apply, map_zero, map_zero]
  · rw [formsSlice_formsExt, hinner]
    rfl
  · exact formsSlice_bracket_outer hy (Root.mk a.copy a.row j j.2.1)
      (Root.mk a.copy j a.col j.2.2) a
  · exact (formsSlice_formsExt z (Root.mk a.copy a.row j j.2.1) _).trans
      (congrArg _ ((formsSlice_formsExt z (Root.mk a.copy j a.col j.2.2) _).trans
        (congrArg _ (formsSlice_formsInt z a y))))

end MatrixFactorization
