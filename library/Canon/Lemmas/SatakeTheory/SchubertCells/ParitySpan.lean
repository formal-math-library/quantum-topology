import Canon.Lemmas.SatakeTheory.PinningPart2.ParityStrata

/-!
# Extensions of a closed union come from the closed unions that cover it

When the extensions of the strata by `Y` live in one parity, classes on a stratum lift to every
closed union in which it is maximal.  So a functional on the extensions of a closed union that
vanishes on those coming from smaller closed unions covering it is zero.

## Main results

* `LanglandsStatement.ExtStratification.exists_incl_comp_eq_of_parity`: classes on a stratum lift.
* `LanglandsStatement.ExtStratification.eq_zero_of_forall_restr`: covering unions detect.
-/

noncomputable section

universe s v u w

open CategoryTheory CategoryTheory.Abelian

namespace LanglandsStatement.ExtStratification

variable {Λ : Type s} [PartialOrder Λ] [Finite Λ] {𝒞 : Type u} [Category.{v} 𝒞] [Abelian 𝒞]
  [HasExt.{w} 𝒞] (T : ExtStratification Λ 𝒞) (Y : 𝒞) (e : ℕ) (C : LowerSet Λ)
  (hpar : ∀ a ∈ C, ∀ q, Odd (q + e) → Subsingleton (Ext (T.stratumObj a) Y q))

include hpar in
/-- A class on a maximal stratum lifts to the closed union. -/
theorem exists_incl_comp_eq_of_parity {D : LowerSet Λ} (hD : D ≤ C) {a : Λ}
    (h : Maximal (· ∈ D) a) {q : ℕ} (m : Ext (T.stratumObj a) Y q) :
    ∃ x, (Ext.mk₀ (T.incl h)).comp x (zero_add q) = m := by
  by_cases hq : Odd (q + e)
  · have := hpar a (hD h.1) q hq
    exact ⟨0, Subsingleton.elim _ _⟩
  · exact Ext.contravariant_sequence_exact₁ (T.shortExact h) Y m (add_comm 1 q)
      ((T.subsingleton_closedObj_of_parity Y e _ (fun b (hb : b ∈ D.erase a) => hpar b (hD hb.1))
        (q + 1) (by simpa [add_right_comm] using (Nat.not_odd_iff_even.1 hq).add_one)).elim _ _)

include hpar in
/-- **A map out of the extensions of a closed union vanishes if it does on those coming from
closed unions that cover it.** -/
theorem eq_zero_of_forall_restr {ι : Type*} (E : ι → LowerSet Λ) (hE : ∀ i, E i ≤ C)
    (hcov : ∀ a ∈ C, ∃ i, a ∈ E i) {q : ℕ} {W : Type*} [AddCommGroup W]
    (φ : Ext (T.closedObj C) Y q →+ W)
    (h : ∀ i y, φ ((Ext.mk₀ (T.restr (hE i))).comp y (zero_add q)) = 0) : φ = 0 := by
  have : Finite (LowerSet Λ) := Finite.of_injective _ SetLike.coe_injective
  induction C using WellFoundedLT.induction generalizing E with
  | ind C ih =>
    refine AddMonoidHom.ext fun x => ?_
    rcases (C : Set Λ).eq_empty_or_nonempty with he | hne
    · obtain rfl : C = ⊥ := SetLike.coe_injective (by simpa using he)
      rw [← Ext.mk₀_id_comp x, T.isZero_bot.eq_of_src (𝟙 (T.closedObj ⊥)) 0, Ext.mk₀_zero,
        Ext.zero_comp, map_zero, AddMonoidHom.zero_apply]
    obtain ⟨a, ha⟩ := (Set.toFinite (C : Set Λ)).exists_maximal hne
    obtain ⟨i, hi⟩ := hcov a ha.1
    have hai : Maximal (· ∈ E i) a := ⟨hi, fun b hb hab => ha.2 (hE i hb) hab⟩
    obtain ⟨y, hy⟩ :=
      T.exists_incl_comp_eq_of_parity Y e C hpar (hE i) hai
        ((Ext.mk₀ (T.incl ha)).comp x (zero_add q))
    obtain ⟨z, hz⟩ := T.exists_restr_comp_eq Y ha
      (x - (Ext.mk₀ (T.restr (hE i))).comp y (zero_add q)) (by
        rw [sub_eq_add_neg, Ext.comp_add, Ext.comp_neg, Ext.mk₀_comp_mk₀_assoc,
          T.incl_restr ha hai (hE i), hy, add_neg_cancel])
    let ψ : Ext (T.closedObj (C.erase a)) Y q →+ W := φ.comp (AddMonoidHom.mk'
      (fun z => (Ext.mk₀ (T.restr (LowerSet.erase_le (s := C) (a := a)))).comp z (zero_add q))
      fun z z' => by simp)
    have hψ : ψ = 0 := ih (C.erase a) (LowerSet.erase_lt.2 ha.1) (fun b hb => hpar b hb.1)
      (fun i => E i ⊓ C.erase a) (fun _ => inf_le_right)
      (fun b hb => (hcov b hb.1).imp fun i hbi => ⟨hbi, hb⟩) ψ fun j w => by
        refine Eq.trans ?_
          (h j ((Ext.mk₀ (T.restr (inf_le_left : E j ⊓ C.erase a ≤ E j))).comp w (zero_add q)))
        simp only [ψ, AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply, Ext.mk₀_comp_mk₀_assoc,
          T.restr_restr]
    have hz' : φ (x - (Ext.mk₀ (T.restr (hE i))).comp y (zero_add q)) = 0 := by
      rw [← hz]
      exact DFunLike.congr_fun hψ z
    rwa [map_sub, h, sub_zero] at hz'

end LanglandsStatement.ExtStratification

end
