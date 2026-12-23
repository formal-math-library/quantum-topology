/-
The centraliser of a mirror in a mirror group.
-/
import Canon.Lemmas.LowDimensionalTopology.Mirror.Rigidity

/-!
# The centraliser of a mirror

What commutes with a mirror is an element of its subgroup, or one times the mirror.  So an
isomorphism that keeps the parities carries the subgroup of a mirror, inside the mirror group,
onto a conjugate of the subgroup of the mirror to which it carries that mirror.

## Main results

* `LowDimensionalTopology.MirrorGroup.eq_incl_or_eq_incl_mul_mirror`.
* `LowDimensionalTopology.MirrorGroup.mem_map_incl_iff`.
-/

noncomputable section

namespace LowDimensionalTopology.MirrorGroup

variable {G ι : Type*} [Group G] {H : ι → Subgroup G}

/-- A word that commutes with a letter is empty or that letter. -/
theorem eq_nil_or_eq_singleton {s : Letter H} (l : List (Letter H)) (hl : IsReducedWord l)
    (hc : Commute (wordVal H l) (reflection H s)) : l = [] ∨ l = [s] := by
  induction l using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton l u ih =>
    by_cases hu : u = s
    · subst hu
      rw [wordVal_append, wordVal_cons, wordVal_nil, mul_one] at hc
      have hc' : Commute (wordVal H l) (reflection H u) :=
        mul_right_cancel (b := reflection H u) (hc.eq.trans (mul_assoc _ _ _).symm)
      rcases ih (hl.prefix (List.prefix_append l [u])) hc' with rfl | rfl
      · exact Or.inr rfl
      · exact absurd rfl (List.isChain_cons_cons.1 hl).1
    · exfalso
      have hred : IsReducedWord ((l ++ [u]) ++ [s]) :=
        List.isChain_append.2 ⟨hl, List.isChain_singleton s, by
          intro x hx y hy
          simp at hx hy
          subst hx hy
          exact hu⟩
      have h1 := word_wordVal_mul_incl hred (1 : G)
      rw [wordVal_append, wordVal_cons s, wordVal_nil, mul_one, map_one, mul_one, hc.eq,
        word_reflection_mul] at h1
      have h2 := word_wordVal_mul_incl hl (1 : G)
      rw [map_one, mul_one] at h2
      rw [h2] at h1
      cases hk : l ++ [u] with
      | nil => simp at hk
      | cons t k =>
        rw [hk] at h1
        simp only [toggle] at h1
        split at h1
        · have := congrArg List.length h1
          simp at this
          omega
        · have h3 := congrArg List.getLast? h1
          rw [List.getLast?_cons_cons, ← hk] at h3
          simp at h3
          exact hu h3

/-- **The centraliser of a mirror.** -/
theorem eq_incl_or_eq_incl_mul_mirror {j : ι} {x : MirrorGroup H}
    (hx : Commute x (mirror H j)) :
    ∃ g ∈ H j, x = incl H g ∨ x = incl H g * mirror H j := by
  have hg : toBase H x ∈ H j :=
    (eq_and_mem_of_conj_mirror (by rw [hx.eq, mul_inv_cancel_right])).2
  set g := toBase H x
  refine ⟨g, hg, ?_⟩
  have hy : toBase H (x * (incl H g)⁻¹) = 1 := by simp [g]
  have hyc : Commute (x * (incl H g)⁻¹) (mirror H j) :=
    hx.mul_left (commute_mirror H hg).inv_left
  rw [← wordVal_word_of_toBase_eq_one hy] at hyc
  rw [← reflection_baseLetter] at hyc
  rcases eq_nil_or_eq_singleton _ (isReducedWord_word _) hyc with h | h <;>
    have hv := wordVal_word_of_toBase_eq_one hy <;> rw [h] at hv
  · rw [wordVal_nil] at hv
    exact Or.inl (mul_inv_eq_one.1 hv.symm)
  · rw [wordVal_cons, wordVal_nil, mul_one, reflection_baseLetter] at hv
    exact Or.inr (by rw [(commute_mirror H hg).eq, hv, inv_mul_cancel_right])

/-- The even centraliser of a mirror is its subgroup. -/
theorem commute_and_parity_iff {j : ι} {x : MirrorGroup H} :
    Commute x (mirror H j) ∧ parity H x = 1 ↔ x ∈ (H j).map (incl H) := by
  constructor
  · rintro ⟨hc, hp⟩
    obtain ⟨g, hg, rfl | rfl⟩ := eq_incl_or_eq_incl_mul_mirror hc
    · exact ⟨g, hg, rfl⟩
    · rw [map_mul, parity_incl, parity_mirror, one_mul] at hp
      exact absurd hp (by decide)
  · rintro ⟨g, hg, rfl⟩
    exact ⟨commute_mirror H hg, parity_incl H g⟩

variable {G' ι' : Type*} [Group G'] {H' : ι' → Subgroup G'}

/-- **An isomorphism that keeps the parities carries the subgroup of a mirror onto the conjugate
subgroup of its image.** -/
theorem mem_map_incl_iff (Ψ : MirrorGroup H ≃* MirrorGroup H')
    (hp : ∀ x, parity H' (Ψ x) = parity H x) {j : ι} {k : ι'} {d : MirrorGroup H'}
    (hd : Ψ (mirror H j) = d * mirror H' k * d⁻¹) (z : MirrorGroup H') :
    z ∈ ((H j).map (incl H)).map Ψ.toMonoidHom ↔ d⁻¹ * z * d ∈ (H' k).map (incl H') := by
  rw [Subgroup.mem_map_equiv, ← commute_and_parity_iff, ← commute_and_parity_iff]
  have h1 : parity H (Ψ.symm z) = parity H' (d⁻¹ * z * d) := by
    rw [← hp, Ψ.apply_symm_apply, map_mul, map_mul, map_inv, mul_comm _ (parity H' z),
      inv_mul_cancel_right]
  have h2 : Commute (Ψ.symm z) (mirror H j) ↔ Commute (d⁻¹ * z * d) (mirror H' k) := by
    rw [commute_iff_eq, ← Ψ.injective.eq_iff, map_mul, map_mul, Ψ.apply_symm_apply, hd,
      commute_iff_eq]
    constructor <;> intro h
    · have := congrArg (fun t => d⁻¹ * t * d) h
      simpa [mul_assoc] using this
    · have := congrArg (fun t => d * t * d⁻¹) h
      simpa [mul_assoc] using this
  rw [h1, h2]

end LowDimensionalTopology.MirrorGroup
