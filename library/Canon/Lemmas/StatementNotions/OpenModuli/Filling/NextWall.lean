/-
Two families of walls with the same ends have the same consecutive walls.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.WallFilling

/-!
# Consecutive walls

Two families of walls between the points of a cyclically ordered set have the same pairs of ends. If
two walls of one family bound one region and have an end in common, the walls of the other family
with the same ends bound one region, too, provided that all these regions reach a third point.

## Main results

* `StatementNotions.OpenModuli.IsWallTree.eq_of_consecutive`
-/

open FareySet

namespace StatementNotions.OpenModuli.IsWallTree

variable {Λ Λ' V V' C : Type*} [CircularOrder C] {a b : Λ → C} {τ : Λ → V → Bool}
  {c : Λ → C → Bool} {n : Λ → Bool → V} {A : C → V → Prop} {a' b' : Λ' → C} {τ' : Λ' → V' → Bool}
  {c' : Λ' → C → Bool} {n' : Λ' → Bool → V'} {A' : C → V' → Prop}

/-- A wall between `e` and `f` separates two regions that reach `p` and `q` if and only if the pairs
cross. -/
theorem crosses_iff_of_access (h : IsWallTree a b τ c n A) {r : Λ} {e f p q : C}
    (hr : s(a r, b r) = s(e, f)) {v w : V} (hv : A p v) (hw : A q w) (hpe : p ≠ e) (hpf : p ≠ f)
    (hqe : q ≠ e) (hqf : q ≠ f) : Crosses s(e, f) s(p, q) ↔ τ r v ≠ τ r w := by
  obtain ⟨hp, hp', hq, hq'⟩ : p ≠ a r ∧ p ≠ b r ∧ q ≠ a r ∧ q ≠ b r := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 hr
    exacts [⟨hpe, hpf, hqe, hqf⟩, ⟨hpf, hpe, hqf, hqe⟩]
  rw [← hr, h.crosses _ _ _ hp hp' hq hq', h.eq_of_access _ _ _ hv hp hp',
    h.eq_of_access _ _ _ hw hq hq']

/-- **Consecutive walls.** The walls `l` and `m` bound one region on the sides `ε`, and `l` ends
where `m` begins. Then the walls `l'` and `m'` of the second family with the same ends bound one
region on these sides. -/
theorem eq_of_consecutive (h : IsWallTree a b τ c n A) (h' : IsWallTree a' b' τ' c' n' A')
    {ε : Bool} {l m : Λ} {l' m' : Λ'} (hl : a' l' = a l ∧ b' l' = b l)
    (hm : a' m' = a m ∧ b' m' = b m) (hlm : b l = a m) (h₁ : a l ≠ b l) (h₂ : a m ≠ b m)
    (h₃ : a l ≠ b m) (hreg : ∀ r, τ r (n l ε) = τ r (n m ε))
    (hcl : ∀ x, x ≠ a l → x ≠ b l → c' l' x = c l x)
    (hcm : ∀ x, x ≠ a m → x ≠ b m → c' m' x = c m x)
    (hends : ∀ r', ∃ r, s(a r, b r) = s(a' r', b' r'))
    (hu : ∃ u w, u ≠ a l ∧ u ≠ b l ∧ A' u w ∧ ∀ r, τ' r w = τ' r (n' l' ε))
    (hv : ∃ v w, v ≠ a m ∧ v ≠ b m ∧ A' v w ∧ ∀ r, τ' r w = τ' r (n' m' ε)) (r' : Λ') :
    τ' r' (n' l' ε) = τ' r' (n' m' ε) := by
  by_contra hne
  have hx : A' (a l) (n' l' ε) := hl.1 ▸ h'.access_left l' ε
  have hz : A' (b m) (n' m' ε) := hm.2 ▸ h'.access_right m' ε
  -- the separating wall has an end in the common end
  obtain ⟨w, hw⟩ : ∃ w, s(a' r', b' r') = s(b l, w) := by
    by_contra! hno
    have h4 : b l ≠ a' r' := fun e => hno (b' r') (by rw [e])
    have h5 : b l ≠ b' r' := fun e => hno (a' r') (by rw [e, Sym2.eq_swap])
    refine hne ((h'.eq_of_access _ _ _ (hl.2 ▸ h'.access_right l' ε) h4 h5).trans
      (h'.eq_of_access _ _ _ ?_ h4 h5).symm)
    rw [hlm, ← hm.1]
    exact h'.access_left m' ε
  have hz1 : b m ≠ a l := h₃.symm
  have hz2 : b m ≠ b l := hlm ▸ h₂.symm
  by_cases hwx : w = a l
  · subst hwx
    obtain ⟨u, w, hu1, hu2, hu3, hu4⟩ := hu
    have h4 := (h'.crosses_iff_of_access hw hu3 hz hu2 hu1 hz2 hz1).2 (by rwa [hu4])
    rw [Sym2.eq_swap, ← hl.1, ← hl.2] at h4
    rw [← hl.1] at hu1
    rw [← hl.2] at hu2
    rw [h'.crosses l' _ _ hu1 hu2 (hl.1 ▸ hz1) (hl.2 ▸ hz2), ← h'.eq_of_access _ _ _ hu3 hu1 hu2,
      hu4, h'.self, hcl _ hz1 hz2, ← h.eq_of_access _ _ _ (h.access_right m ε) hz1 hz2, ← hreg,
      h.self] at h4
    exact h4 rfl
  by_cases hwz : w = b m
  · subst hwz
    obtain ⟨v, w, hv1, hv2, hv3, hv4⟩ := hv
    have h4 := (h'.crosses_iff_of_access hw hx hv3 h₁ h₃ (hlm ▸ hv1) hv2).2 (by rwa [hv4])
    rw [hlm, ← hm.1, ← hm.2] at h4
    rw [← hm.1] at hv1
    rw [← hm.2] at hv2
    rw [h'.crosses m' _ _ (hm.1 ▸ hlm ▸ h₁) (hm.2 ▸ h₃) hv1 hv2, ← h'.eq_of_access _ _ _ hv3 hv1 hv2,
      hv4, h'.self, hcm _ (hlm ▸ h₁) h₃, ← h.eq_of_access _ _ _ (h.access_left l ε) (hlm ▸ h₁) h₃,
      hreg, h.self] at h4
    exact h4 rfl
  · obtain ⟨r, hr⟩ := hends r'
    rw [hw] at hr
    have h4 := (h'.crosses_iff_of_access hw hx hz h₁ (Ne.symm hwx) hz2 (Ne.symm hwz)).2 hne
    exact (h.crosses_iff_of_access hr (h.access_left l ε) (h.access_right m ε) h₁ (Ne.symm hwx) hz2
      (Ne.symm hwz)).1 h4 (hreg r)

end StatementNotions.OpenModuli.IsWallTree
