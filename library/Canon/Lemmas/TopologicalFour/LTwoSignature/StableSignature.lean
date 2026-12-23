/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.Families
import Canon.Lemmas.TopologicalFour.LTwoSignature.Signature

/-!
# The signature of a pairing

A family spans a pairing with values in `ℂ[Γ]` if, up to nonzero factors on the left, its rows
span all rows. Over a group with Følner sets whose group algebra is a domain the `L²`-signature of
the Gram matrix of a spanning family is that of every longer family, so it depends on the pairing
only: it is the signature of the pairing. It is unchanged by maps that are onto up to the radical,
additive and odd.

## Main results

* `TopologicalFour.LTwo.HasPairingSignature`: the signature of a pairing, with `exists`, `unique`,
  `stable`, `of_map`, `prod`, `eq_zero_of_anti`.
-/

noncomputable section

namespace TopologicalFour.LTwo

variable {Γ : Type} [Group Γ] {α β : Type*} {B : α → α → MonoidAlgebra ℂ Γ}
  {B' : β → β → MonoidAlgebra ℂ Γ}

/-- Every row of the pairing is, up to a nonzero factor on the left, a combination of the rows of
the family. -/
def IsSpanning (B : α → α → MonoidAlgebra ℂ Γ) {k : ℕ} (y : Fin k → α) : Prop :=
  ∀ z, ∃ r ≠ 0, ∃ d : Fin k → MonoidAlgebra ℂ Γ, ∀ w, r * B z w = ∑ i, d i * B (y i) w

/-- The number `s` is the signature of the pairing: that of the Gram matrix of a spanning
family. -/
def HasPairingSignature (B : α → α → MonoidAlgebra ℂ Γ) (s : ℝ) : Prop :=
  ∃ (k : ℕ) (y : Fin k → α), IsSpanning B y ∧
    GroupRing.IsL2Signature (fun i j => B (y i) (y j)) s

variable [NoZeroDivisors (MonoidAlgebra ℂ Γ)]

/-- A spanning family has the signature of every longer one. -/
theorem IsSpanning.isL2Signature_append (hΓ : HasFolnerSets Γ)
    (hB : ∀ x y, B x y = GroupRing.adjointElement (B y x)) {k : ℕ} {y : Fin k → α}
    (hy : IsSpanning B y) {s : ℝ}
    (hs : GroupRing.IsL2Signature (fun i j => B (y i) (y j)) s) {l : ℕ} (ψ : Fin l → α) :
    GroupRing.IsL2Signature (fun i j => B (Fin.append y ψ i) (Fin.append y ψ j)) s := by
  choose r hr d hd using fun j => hy (ψ j)
  refine isL2Signature_of_spanning hΓ (fun i j => hB _ _) r
    (fun j b hb => (mul_eq_zero.1 hb).resolve_right (hr j)) d (fun j m => ?_) ?_
  · simp only [Fin.append_right, Fin.append_left]
    exact hd j _
  · simpa only [Fin.append_left] using hs

namespace HasPairingSignature

/-- The signature of a pairing is that of all families that begin with a suitable one. -/
theorem stable (hΓ : HasFolnerSets Γ) (hB : ∀ x y, B x y = GroupRing.adjointElement (B y x))
    {s : ℝ} (h : HasPairingSignature B s) :
    ∃ (k : ℕ) (y : Fin k → α), ∀ (l : ℕ) (ψ : Fin l → α),
      GroupRing.IsL2Signature (fun i j => B (Fin.append y ψ i) (Fin.append y ψ j)) s := by
  obtain ⟨k, y, hy, hs⟩ := h
  exact ⟨k, y, fun l ψ => hy.isL2Signature_append hΓ hB hs ψ⟩

/-- A pairing has at most one signature. -/
theorem unique (hΓ : HasFolnerSets Γ) (hB : ∀ x y, B x y = GroupRing.adjointElement (B y x))
    {s t : ℝ} (hs : HasPairingSignature B s) (ht : HasPairingSignature B t) : s = t := by
  obtain ⟨k, y, hy, hs⟩ := hs
  obtain ⟨l, y', hy', ht⟩ := ht
  refine isL2Signature_unique (hy.isL2Signature_append hΓ hB hs y') ?_
  have h := isL2Signature_reindex (hy'.isL2Signature_append hΓ hB ht y) finAddFlip
  have hflip : ∀ i, Fin.append y' y (finAddFlip.symm i) = Fin.append y y' i := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [finAddFlip.symm_apply_eq.2 (finAddFlip_apply_natAdd i l).symm, Fin.append_right,
        Fin.append_left]
    · rw [finAddFlip.symm_apply_eq.2 (finAddFlip_apply_castAdd i k).symm, Fin.append_left,
        Fin.append_right]
  refine (congrArg (GroupRing.IsL2Signature · t) (Matrix.ext fun i j => ?_)).mpr h
  change B _ _ = B (Fin.append y' y (finAddFlip.symm i)) (Fin.append y' y (finAddFlip.symm j))
  rw [hflip, hflip]

omit [NoZeroDivisors (MonoidAlgebra ℂ Γ)] in
/-- A hermitian pairing of bounded rank has a signature. -/
theorem exists_of_rank (hB : ∀ x y, B x y = GroupRing.adjointElement (B y x)) {N : ℕ}
    (hN : ∀ x : Fin (N + 1) → α, ¬RowsIndependent B x) : ∃ s, HasPairingSignature B s := by
  obtain ⟨k, -, y, -, hy, -, hmax⟩ :=
    exists_maximal_extension hN (Nat.zero_le N) Fin.elim0 fun c _ => funext fun i => i.elim0
  obtain ⟨s, hs⟩ := exists_isL2Signature (A := fun i j => B (y i) (y j)) fun i j => hB _ _
  exact ⟨s, k, y, fun z => exists_mul_eq_sum hy (hmax z), hs⟩

omit [NoZeroDivisors (MonoidAlgebra ℂ Γ)] in
/-- A map that keeps the pairing and is onto up to equal rows keeps the signature. -/
theorem of_map (f : α → β) (hf : ∀ x x', B' (f x) (f x') = B x x')
    (hB' : ∀ x y, B' x y = GroupRing.adjointElement (B' y x))
    (hsurj : ∀ z, ∃ x, ∀ w, B' z w = B' (f x) w) {s : ℝ} (h : HasPairingSignature B s) :
    HasPairingSignature B' s := by
  obtain ⟨k, y, hy, hs⟩ := h
  refine ⟨k, f ∘ y, fun z => ?_, by simpa [hf] using hs⟩
  obtain ⟨x, hx⟩ := hsurj z
  obtain ⟨r, hr, d, hd⟩ := hy x
  refine ⟨r, hr, d, fun w => ?_⟩
  obtain ⟨x', hx'⟩ := hsurj w
  have hcol : ∀ v, B' v w = B' v (f x') := fun v => by rw [hB' v w, hx', ← hB' v (f x')]
  rw [hx w, hcol, hf, hd, Finset.sum_congr rfl fun i _ => ?_]
  rw [Function.comp_apply, hcol, hf]

/-- The signature of an orthogonal sum is the sum of the signatures. -/
theorem prod (hΓ : HasFolnerSets Γ) {a : α} (ha : ∀ w, B a w = 0) (ha' : ∀ w, B w a = 0)
    {b : β} (hb : ∀ w, B' b w = 0) (hb' : ∀ w, B' w b = 0) {s t : ℝ}
    (hs : HasPairingSignature B s) (ht : HasPairingSignature B' t) :
    HasPairingSignature (fun p q : α × β => B p.1 q.1 + B' p.2 q.2) (s + t) := by
  obtain ⟨k, y, hy, hs⟩ := hs
  obtain ⟨l, y', hy', ht⟩ := ht
  refine ⟨k + l, Fin.append (fun i => (y i, b)) (fun j => (a, y' j)), fun z => ?_, ?_⟩
  · obtain ⟨r, hr, d, hd⟩ := hy z.1
    obtain ⟨r', hr', d', hd'⟩ := hy' z.2
    obtain ⟨u, v, hv, huv⟩ := exists_mul_eq_mul hΓ r hr'
    refine ⟨v * r, mul_ne_zero hv hr,
      Fin.append (fun i => v * d i) (fun j => u * d' j), fun w => ?_⟩
    rw [Fin.sum_univ_add, mul_add, mul_assoc, hd, huv, mul_assoc, hd', Finset.mul_sum,
      Finset.mul_sum]
    simp [hb, ha, mul_assoc]
  · refine (congrArg (GroupRing.IsL2Signature · (s + t)) (Matrix.ext fun i j => ?_)).mpr
      (isL2Signature_fromBlocks finSumFinEquiv hs ht)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp [ha, ha', hb, hb'] <;> rfl

/-- A pairing that an involution turns into its negative has signature zero. -/
theorem eq_zero_of_anti (hΓ : HasFolnerSets Γ)
    (hB : ∀ x y, B x y = GroupRing.adjointElement (B y x)) {τ : α → α} (hτ : ∀ x, τ (τ x) = x)
    (hanti : ∀ x y, B (τ x) (τ y) = -B x y) {s : ℝ} (h : HasPairingSignature B s) : s = 0 := by
  suffices h' : HasPairingSignature B (-s) by linarith [unique hΓ hB h h']
  obtain ⟨k, y, hy, hs⟩ := h
  refine ⟨k, τ ∘ y, fun z => ?_, ?_⟩
  · obtain ⟨r, hr, d, hd⟩ := hy (τ z)
    refine ⟨r, hr, d, fun w => ?_⟩
    have h1 := hd (τ w)
    rw [hanti] at h1
    have h2 : ∀ i, B (y i) (τ w) = -B (τ (y i)) w := fun i => by
      rw [← hanti, hτ]
    simp only [h2, mul_neg, Finset.sum_neg_distrib, neg_inj] at h1
    exact h1
  · set A : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ) := fun i j => B (y i) (y j)
    have hA : adjointMatrix A = A := Matrix.ext fun i j => (hB _ _).symm
    have hneg : adjointMatrix (-A) = -A := Matrix.ext fun i j => by
      have : ((fun i j => B ((τ ∘ y) i) ((τ ∘ y) j)) : Matrix _ _ _) = -A :=
        Matrix.ext fun i j => hanti _ _
      rw [← this]
      exact (hB _ _).symm
    have h1 := isL2Signature_l2Signature hneg (Equiv.refl _)
    rw [l2Signature_neg hA, l2Signature_eq (Equiv.refl _) hs] at h1
    refine (congrArg (GroupRing.IsL2Signature · (-s)) (Matrix.ext fun i j => ?_)).mpr h1
    exact hanti _ _

end HasPairingSignature

end TopologicalFour.LTwo

end
