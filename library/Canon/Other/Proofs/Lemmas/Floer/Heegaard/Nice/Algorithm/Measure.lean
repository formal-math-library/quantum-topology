import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Algorithm.Pivot
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Prod.Lex

/-!
# The complexity of a square map

The farthest distance of a bad face, the total badness at that distance, and a strictly concave
weight of the badness at that distance, in lexicographic order. It drops when the worst face is
cut in two parts of less total badness, at the cost of at most one more unit for another face
that is at least as bad.
-/

open Function Finset

noncomputable section

namespace Canon.Floer.Heegaard.SquareMap

variable {M : SquareMap}

/-- Lying in the same face, as a setoid. -/
def faceSetoid (M : SquareMap) : Setoid M.Dart :=
  ⟨M.SameFace, .refl, SameFace.symm, SameFace.trans⟩

/-- The faces. -/
abbrev Face (M : SquareMap) : Type := Quotient M.faceSetoid

open scoped Classical in
/-- The greatest distance of a bad face. -/
def farthest (M : SquareMap) : ℕ :=
  ((Set.toFinite {x | M.IsBad x}).toFinset).sup M.dist

open scoped Classical in
/-- The bad faces at distance `d`. -/
def farFaces (M : SquareMap) (d : ℕ) : Finset M.Face :=
  (Set.toFinite {F : M.Face | M.IsBad F.out ∧ M.dist F.out = d}).toFinset

/-- The sum of `f` of the badness over the bad faces at distance `d`. -/
def farSum (M : SquareMap) (d : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ F ∈ M.farFaces d, f (M.badness F.out)

/-- A concave weight: with bound `C` it is `C b - (2 ^ b - 1)`. -/
def weight (C b : ℕ) : ℕ := ∑ i ∈ range b, (C - 2 ^ i)

/-- The complexity. -/
def complexity (M : SquareMap) : ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex (M.farthest, toLex (M.farSum M.farthest id,
    M.farSum M.farthest (weight (2 ^ M.farSum M.farthest id))))

theorem weight_mono (C : ℕ) : Monotone (weight C) :=
  fun _ _ h => sum_le_sum_of_subset (range_subset_range.2 h)

theorem weight_add_two_pow {C b : ℕ} (h : 2 ^ b ≤ 2 * C) :
    weight C b + 2 ^ b = C * b + 1 := by
  induction b with
  | zero => simp [weight]
  | succ b ih =>
    rw [pow_succ] at h ⊢
    have := ih (by omega)
    rw [weight, sum_range_succ, ← weight, Nat.mul_add, mul_one]
    omega

theorem weight_split_lt {K p q b c : ℕ} (hb : p + q < b) (hbc : b ≤ c) (hc : c + 1 ≤ K) :
    weight (2 ^ K) p + weight (2 ^ K) q + weight (2 ^ K) (c + 1) <
      weight (2 ^ K) b + weight (2 ^ K) c := by
  have h : ∀ m ≤ K, 2 ^ m ≤ 2 * 2 ^ K := fun m hm =>
    (Nat.pow_le_pow_right two_pos hm).trans (by omega)
  have hp := weight_add_two_pow (h p (by omega))
  have hq := weight_add_two_pow (h q (by omega))
  have hb' := weight_add_two_pow (h b (by omega))
  have hc' := weight_add_two_pow (h c (by omega))
  have hc₁ := weight_add_two_pow (h (c + 1) hc)
  have h₁ := Nat.pow_le_pow_right two_pos hbc
  have h₂ := Nat.mul_le_mul_left (2 ^ K) (show p + q + 1 ≤ b from hb)
  have hp₀ := Nat.one_le_two_pow (n := p)
  have hq₀ := Nat.one_le_two_pow (n := q)
  rw [pow_succ] at hc₁
  simp only [Nat.mul_add, mul_one] at h₂ hc₁
  omega

theorem mk_out_sameFace (x : M.Dart) :
    M.SameFace (Quotient.mk M.faceSetoid x).out x :=
  Quotient.mk_out (s := M.faceSetoid) x

theorem mem_farFaces {d : ℕ} {F : M.Face} :
    F ∈ M.farFaces d ↔ M.IsBad F.out ∧ M.dist F.out = d := by
  simp [farFaces]

theorem dist_le_farthest {x : M.Dart} (h : M.IsBad x) : M.dist x ≤ M.farthest :=
  le_sup (f := M.dist) (by simpa using h)

theorem farthest_le {d : ℕ} (h : ∀ x, M.IsBad x → M.dist x ≤ d) : M.farthest ≤ d :=
  Finset.sup_le fun x hx => h x (by simpa using hx)

theorem IsPivot.farthest_eq {t : M.Dart} (ht : M.IsPivot t) : M.farthest = M.dist t :=
  le_antisymm (farthest_le ht.dist_le) (dist_le_farthest ht.isBad)

/-- The worst face is replaced by two parts, another face of its distance may get one unit of
badness, the others do not get worse: the complexity drops. -/
theorem IsPivot.complexity_lt {t : M.Dart} (ht : M.IsPivot t) {N : SquareMap} (E : M.Dart)
    (part : Bool → N.Dart) (lift : M.Dart → N.Dart)
    (hle : ∀ z, N.IsBad z → N.dist z ≤ M.dist t)
    (hcase : ∀ z, N.IsBad z → N.dist z = M.dist t →
      (∃ s, N.SameFace z (part s)) ∨ ∃ x, ¬ M.SameFace t x ∧ M.IsBad x ∧
        M.dist x = M.dist t ∧ ∀ y, M.SameFace x y → N.SameFace z (lift y))
    (hlift : ∀ x, ¬ M.SameFace t x → M.IsBad x → M.dist x = M.dist t →
      N.badness (lift x) ≤ M.badness x + 1 ∧
        (¬ M.SameFace E x → N.badness (lift x) ≤ M.badness x))
    (hpart : N.badness (part false) + N.badness (part true) < M.badness t) :
    N.complexity < M.complexity := by
  classical
  have hd := ht.farthest_eq
  rw [complexity, complexity, Prod.Lex.toLex_lt_toLex]
  rcases (farthest_le hle).lt_or_eq with hlt | heq
  · exact Or.inl (hd ▸ hlt)
  refine Or.inr ⟨heq.trans hd.symm, ?_⟩
  rw [heq, hd, Prod.Lex.toLex_lt_toLex]
  set d := M.dist t
  let R : M.Face := Quotient.mk _ t
  let Z : M.Face := Quotient.mk _ E
  have hR : R ∈ M.farFaces d := mem_farFaces.2
    ⟨(mk_out_sameFace t).symm.isBad_iff.1 ht.isBad, (mk_out_sameFace t).symm.dist_eq⟩
  have hbR : M.badness R.out = M.badness t := (mk_out_sameFace t).symm.badness_eq
  set T := (M.farFaces d).erase R
  have hbound : ∀ f : ℕ → ℕ, N.farSum d f ≤
      f (N.badness (part false)) + f (N.badness (part true)) +
        ∑ F ∈ T, f (N.badness (lift F.out)) := by
    intro f
    let g : Bool ⊕ M.Face → N.Face := fun i =>
      Quotient.mk _ (i.elim part fun F => lift F.out)
    have hsub : N.farFaces d ⊆ (univ.disjSum T).image g := by
      intro F hF
      obtain ⟨hb, hdF⟩ := mem_farFaces.1 hF
      rcases hcase _ hb hdF with ⟨s, hs⟩ | ⟨x, hxt, hxb, hxd, hx⟩
      · exact mem_image.2 ⟨.inl s, by simp, (Quotient.sound hs.symm).trans F.out_eq⟩
      · refine mem_image.2 ⟨.inr (Quotient.mk _ x), ?_,
          (Quotient.sound (hx _ (mk_out_sameFace x).symm).symm).trans F.out_eq⟩
        simp only [inr_mem_disjSum, T, mem_erase, mem_farFaces, R]
        exact ⟨fun e => hxt (Quotient.exact e).symm, (mk_out_sameFace x).symm.isBad_iff.1 hxb,
          (mk_out_sameFace x).symm.dist_eq.trans hxd⟩
    calc N.farSum d f ≤ ∑ F ∈ (univ.disjSum T).image g, f (N.badness F.out) :=
          sum_le_sum_of_subset hsub
      _ ≤ ∑ i ∈ univ.disjSum T, f (N.badness (g i).out) :=
          sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
      _ = _ := by
          simp only [g, sum_disjSum, Sum.elim_inl, Sum.elim_inr,
            (mk_out_sameFace _).symm.badness_eq, Fintype.sum_bool]
          ring
  have hT : ∀ F ∈ T, ¬ M.SameFace t F.out ∧ M.IsBad F.out ∧ M.dist F.out = d := by
    intro F hF
    obtain ⟨hne, hF⟩ := mem_erase.1 hF
    exact ⟨fun h => hne ((Quotient.sound h).trans F.out_eq).symm, mem_farFaces.1 hF⟩
  have hother : ∀ F ∈ T.erase Z, N.badness (lift F.out) ≤ M.badness F.out := by
    intro F hF
    obtain ⟨hne, hF⟩ := mem_erase.1 hF
    obtain ⟨h₁, h₂, h₃⟩ := hT F hF
    exact (hlift _ h₁ h₂ h₃).2 fun h => hne ((Quotient.sound h).trans F.out_eq).symm
  have hsplit : ∀ f : ℕ → ℕ,
      M.farSum d f = f (M.badness t) + ∑ F ∈ T, f (M.badness F.out) := fun f => by
    rw [farSum, ← add_sum_erase _ _ hR, hbR]
  have hB := hbound id
  have hM := hsplit id
  simp only [id_eq] at hB hM
  by_cases hZ : Z ∈ T
  swap
  · left
    rw [erase_eq_of_notMem hZ] at hother
    have := sum_le_sum hother
    omega
  obtain ⟨h₁, h₂, h₃⟩ := hT Z hZ
  have hz := (hlift _ h₁ h₂ h₃).1
  have hle' := sum_le_sum hother
  rw [← add_sum_erase _ _ hZ] at hB hM
  rcases (show N.farSum d id ≤ M.farSum d id by omega).lt_or_eq with hlt | heB
  · exact Or.inl hlt
  refine Or.inr ⟨heB, ?_⟩
  rw [heB]
  set K := M.farSum d id
  have hW := hbound (weight (2 ^ K))
  rw [hsplit, ← add_sum_erase _ _ hZ]
  rw [← add_sum_erase _ _ hZ] at hW
  have := weight_mono (2 ^ K) hz
  have := sum_le_sum (s := T.erase Z) fun F hF => weight_mono (2 ^ K) (hother F hF)
  have hmin := ht.badness_le _ h₂ h₃
  have := weight_split_lt (K := K) hpart hmin (by omega)
  omega

end Canon.Floer.Heegaard.SquareMap

end
