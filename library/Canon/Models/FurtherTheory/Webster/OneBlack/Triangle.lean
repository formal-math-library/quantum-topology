/-
The basis of the bimodules of crossed red strands with one black strand, for all permutations.
-/
import Canon.Lemmas.FurtherTheory.Webster.FirstCrossings
import Canon.Models.FurtherTheory.Webster.OneBlack.Step

/-!
# The basis of `B_w` for one black strand and all permutations

In the triangle of three crossings of red strands one black strand can always be drawn outside of
the triangle, without more units than required. So both first crossings of the triangle give the
same products, and by induction the bimodule `B_w` has its basis for every `w`.

## Main results

* `FurtherTheory.Webster.hasBasis`: the basis of `B_w`.
* `FurtherTheory.Webster.mulRange_eq_top`: the products of diagrams span.
-/

universe u v

noncomputable section

namespace FurtherTheory.Webster

open KLR KLR.WStendhalDiagram FoamCat.Webster
open FloerLinks.Webster (braidingMul mulRange redSwap inversions_redSwap
  eq_top_of_forall_descent)
open KLR.BraidingBimoduleSanity (exponent exponent_append)
open KLR.StendhalTriple (onePos)
open KLR.TensorProductAlgebra (lamSum lamSum_succ lamSum_mono)
open StendhalAlgebra (upAt downAt)
open KLRAlgebra (lo hi)

variable {I : Type u} {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {l : ℕ}
  {lam : Fin l → I → ℕ} {w : Equiv.Perm (Fin l)} {i : I}

/-- A crossing to the left under a diagram keeps the units. -/
theorem IsDiagram.op_upAt_smul {p q n : ℕ} {x : BraidingBimodule Q lam w ({i} : Multiset I)}
    (h : IsDiagram p q n x) (hq : q < l) : IsDiagram p (q + 1) n
      (MulOpposite.op (TensorProductAlgebra.mk Q (lam ∘ ⇑w⁻¹) (upAt Q (lam ∘ ⇑w⁻¹) i q)) • x) := by
  obtain ⟨D, h1, h2, rfl, rfl⟩ := h
  exact ⟨D ++ [leftPiece i hq], h1.append ⟨StendhalTriple.onePos_step hq, rfl, rfl⟩,
    h2.append_black [_], exponent_append _ _ _, (op_upAt_smul_stackClass Q _ D hq).symm⟩

/-- A crossing to the right under a diagram adds the weight of the red strand. -/
theorem IsDiagram.op_downAt_smul {p q n : ℕ} {x : BraidingBimodule Q lam w ({i} : Multiset I)}
    (h : IsDiagram p (q + 1) n x) (hq : q < l) : IsDiagram p q (n + lam (w⁻¹ ⟨q, hq⟩) i)
      (MulOpposite.op (TensorProductAlgebra.mk Q (lam ∘ ⇑w⁻¹) (downAt Q (lam ∘ ⇑w⁻¹) i q)) •
        x) := by
  obtain ⟨D, h1, h2, rfl, rfl⟩ := h
  refine ⟨D ++ [rightPiece i hq], h1.append ⟨StendhalTriple.onePos_step hq, rfl, rfl⟩,
    h2.append_black [_], ?_, (op_downAt_smul_stackClass Q _ D hq).symm⟩
  rw [exponent_append, one_mul, h2.1]
  rfl

/-- The required units grow to the right. -/
theorem crossedWeight_mono {p p' : ℕ} (h : p ≤ p') (q : ℕ) :
    crossedWeight lam w i p q ≤ crossedWeight lam w i p' q :=
  Finset.sum_le_sum fun r _ => by split_ifs <;> omega

/-- Strands that all must be crossed add their weights. -/
theorem crossedWeight_add {p₀ p q : ℕ} (h : p₀ ≤ p)
    (hq : ∀ r : Fin l, p₀ ≤ r → (r : ℕ) < p → q ≤ w r) :
    lamSum lam i p + crossedWeight lam w i p₀ q =
      lamSum lam i p₀ + crossedWeight lam w i p q := by
  rw [lamSum, lamSum, crossedWeight, crossedWeight, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have := hq r
  split_ifs <;> omega

/-! ### The triangle -/

/-- A stack that begins with a crossing of red strands is a product with it. -/
theorem stackClass_redCross_mem {m : Fin (l - 1)} {τ π : Equiv.Perm (Fin l)}
    (e : τ * redSwap m = π) (hlen : inversions π = inversions (redSwap m) + inversions τ)
    {a t : StendhalTriple lam ({i} : Multiset I)} (ht : t.kappa (lo m) = t.kappa (hi m))
    (D : List (Piece lam ({i} : Multiset I))) :
    stackClass π Q (a, redCross m t :: D, t) ∈ mulRange Q ({i} : Multiset I) e lam hlen :=
  braidingClass_append_mem_mulRange e hlen (D := [redCross m t]) (D' := D) (c := t) (t := t)
    ⟨ht, rfl, rfl⟩ ⟨by simp [redPerm, Piece.redPerm, redCross], (inversions_redSwap m).symm⟩

section Triangle

variable {m m' : Fin (l - 1)} (hadj : (m' : ℕ) = m + 1 ∨ (m : ℕ) = m' + 1)

variable (Q lam i m m') in
/-- The triangle of three crossings of red strands, with a vertical black strand. -/
def triangle (p : ℕ) :
    BraidingBimodule Q lam (redSwap m * redSwap m' * redSwap m) ({i} : Multiset I) :=
  stackClass _ Q (onePos lam i p, [redCross m (onePos lam i p), redCross m' (onePos lam i p),
    redCross m (onePos lam i p)], onePos lam i p)

include hadj

/-- The braid relation of the two crossings. -/
theorem braid_eq : redSwap m' * redSwap m * redSwap m' = redSwap m * redSwap m' * redSwap m := by
  rw [mul_assoc, mul_assoc]
  rcases hadj with hm | hm
  · exact (FloerLinks.Webster.crossingPerm_braid hm).symm
  · exact FloerLinks.Webster.crossingPerm_braid hm

/-- The triangle has three inversions. -/
theorem inversions_triangle : inversions (redSwap m * redSwap m' * redSwap m) = 3 := by
  have h1 : inversions (redSwap m * redSwap m' * redSwap m) =
      inversions (redSwap m' * redSwap m) + inversions (redSwap m) := by
    rw [mul_assoc]
    exact FloerLinks.Webster.inversions_crossingPerm_mul_mul hadj
  have h2 : inversions (redSwap m' * redSwap m) =
      inversions (redSwap m) + inversions (redSwap m') :=
    FloerLinks.Webster.inversions_crossingPerm_mul_adjacent hadj
  have h3 := inversions_redSwap m
  have h4 := inversions_redSwap m'
  omega

/-- The triangle beside the black strand is a diagram without units. -/
theorem isDiagram_triangle {p : ℕ} (hp : p ≠ m + 1) (hp' : p ≠ m' + 1) :
    IsDiagram p p 0 (triangle Q lam i m m' p) := by
  refine ⟨[redCross m _, redCross m' _, redCross m _],
    ⟨(kappa_lo_eq_hi_iff m p).2 hp, rfl, (kappa_lo_eq_hi_iff m' p).2 hp', rfl,
    (kappa_lo_eq_hi_iff m p).2 hp, rfl, rfl⟩, ⟨?_, ?_⟩, rfl, rfl⟩
  · simp [redPerm, Piece.redPerm, redCross, mul_assoc]
  · exact (inversions_triangle hadj).symm

/-- The triangle is a product with either first crossing. -/
theorem triangle_mem {p : ℕ} (hp : p ≠ m + 1) (hp' : p ≠ m' + 1)
    (h : inversions (redSwap m * redSwap m' * redSwap m) =
      inversions (redSwap m) + inversions (redSwap m * redSwap m'))
    (h' : inversions (redSwap m * redSwap m' * redSwap m) =
      inversions (redSwap m') + inversions (redSwap m' * redSwap m)) :
    triangle Q lam i m m' p ∈ mulRange Q ({i} : Multiset I) rfl lam h ⊓
      mulRange Q ({i} : Multiset I) (braid_eq hadj) lam h' := by
  have h3 := (kappa_lo_eq_hi_iff (lam := lam) (i := i) m p).2 hp
  have h4 := (kappa_lo_eq_hi_iff (lam := lam) (i := i) m' p).2 hp'
  refine ⟨stackClass_redCross_mem rfl h h3 _, ?_⟩
  have h2 : triangle Q lam i m m' p = stackClass _ Q (onePos lam i p, [redCross m' (onePos lam i p),
      redCross m (onePos lam i p), redCross m' (onePos lam i p)], onePos lam i p) := by
    have h5 (u v : List (Piece lam ({i} : Multiset I))) (huv : CrossingMove u v) :
        stackClass (redSwap m * redSwap m' * redSwap m) Q (onePos lam i p, u, onePos lam i p) =
          stackClass _ Q (onePos lam i p, v, onePos lam i p) := by
      simpa only [List.nil_append, List.append_nil] using
        KhovanovStudies.WebsterCrossingBlack.stackClass_move (u := []) (E := []) Q huv
    rcases hadj with hm | hm
    · exact h5 _ _ (Or.inr (Or.inr (Or.inr ⟨m, m', _, Fin.ext hm.symm, h3, h4, rfl, rfl⟩)))
    · exact (h5 _ _ (Or.inr (Or.inr (Or.inr ⟨m', m, _, Fin.ext hm.symm, h4, h3, rfl, rfl⟩)))).symm
  rw [h2]
  exact stackClass_redCross_mem (braid_eq hadj) h' h4 _

/-- The permutation of the triangle exchanges its outer strands. -/
theorem triangle_apply (r : Fin l) :
    ((redSwap m * redSwap m' * redSwap m) r : ℕ) = if (r : ℕ) = min (m : ℕ) m' then
      min (m : ℕ) m' + 2 else if (r : ℕ) = min (m : ℕ) m' + 2 then min (m : ℕ) m' else r := by
  rw [mul_assoc]
  rcases hadj with hm | hm
  · rw [FloerLinks.Webster.crossingPerm_mul_mul_left hm, Equiv.swap_apply_def]
    simp only [Fin.ext_iff, KLRAlgebra.lo_val, KLRAlgebra.hi_val]
    split_ifs <;> (try simp only [KLRAlgebra.lo_val, KLRAlgebra.hi_val]) <;> omega
  · rw [FloerLinks.Webster.crossingPerm_mul_mul_right hm, Equiv.swap_apply_def]
    simp only [Fin.ext_iff, KLRAlgebra.lo_val, KLRAlgebra.hi_val]
    split_ifs <;> (try simp only [KLRAlgebra.lo_val, KLRAlgebra.hi_val]) <;> omega

variable (Q) in
/-- **Every diagram of the triangle can be drawn outside of it** without more units. -/
theorem exists_mem_isDiagram (h : inversions (redSwap m * redSwap m' * redSwap m) =
      inversions (redSwap m) + inversions (redSwap m * redSwap m'))
    (h' : inversions (redSwap m * redSwap m' * redSwap m) =
      inversions (redSwap m') + inversions (redSwap m' * redSwap m)) {p q n : ℕ} (hp : p ≤ l)
    (hq : q ≤ l) (hn : crossedWeight lam (redSwap m * redSwap m' * redSwap m) i p q ≤ n) :
    ∃ x ∈ mulRange Q ({i} : Multiset I) rfl lam h ⊓
      mulRange Q ({i} : Multiset I) (braid_eq hadj) lam h', IsDiagram p q n x := by
  set W := mulRange Q ({i} : Multiset I) rfl lam h ⊓
    mulRange Q ({i} : Multiset I) (braid_eq hadj) lam h'
  have hρ := triangle_apply hadj
  have htop (a : TensorProductAlgebra Q lam ({i} : Multiset I)) {x} (hx : x ∈ W) : a • x ∈ W :=
    ⟨smul_mem_mulRange _ _ a hx.1, smul_mem_mulRange _ _ a hx.2⟩
  have hbot (a : TensorProductAlgebra Q _ ({i} : Multiset I)) {x} (hx : x ∈ W) :
      MulOpposite.op a • x ∈ W := ⟨op_smul_mem_mulRange _ _ a hx.1, op_smul_mem_mulRange _ _ a hx.2⟩
  suffices h1 : ∃ p₀ ≤ l, ∃ u, ∃ x ∈ W, IsDiagram p₀ q u x ∧
      u + (lamSum lam i p - lamSum lam i p₀) ≤ n by
    obtain ⟨p₀, hp₀, u, x, hx, hd, hu⟩ := h1
    have h2 := hd.word_smul hp₀ hp (n - (u + (lamSum lam i p - lamSum lam i p₀)))
    rw [show n - (u + (lamSum lam i p - lamSum lam i p₀)) +
      (lamSum lam i p - lamSum lam i p₀) + u = n by omega] at h2
    exact ⟨_, htop _ hx, h2⟩
  generalize ha : min (m : ℕ) m' = a at hρ
  have hal : a + 2 < l := by omega
  have hT {r : ℕ} (h1 : r ≠ a + 1) (h2 : r ≠ a + 2) : triangle Q lam i m m' r ∈ W ∧
      IsDiagram r r 0 (triangle Q lam i m m' r) :=
    ⟨triangle_mem hadj (by omega) (by omega) h h', isDiagram_triangle hadj (by omega) (by omega)⟩
  by_cases hqa : q ≠ a + 1 ∧ q ≠ a + 2
  · refine ⟨q, hq, 0, _, (hT hqa.1 hqa.2).1, (hT hqa.1 hqa.2).2, ?_⟩
    rcases le_total p q with hpq | hpq
    · rw [Nat.sub_eq_zero_of_le (lamSum_mono lam i hpq)]
      exact Nat.zero_le _
    · have h1 := crossedWeight_add (lam := lam) (w := redSwap m * redSwap m' * redSwap m) (i := i)
        (q := q) hpq fun r h1 _ => by rw [hρ]; split_ifs <;> omega
      omega
  have hL := (hT (r := a) (by omega) (by omega)).2.op_upAt_smul (by omega)
  have hLW := hbot (TensorProductAlgebra.mk Q _ (upAt Q _ i a))
    (hT (r := a) (by omega) (by omega)).1
  have hR := (hT (r := a + 3) (by omega) (by omega)).2.op_downAt_smul hal
  have hRW := hbot (TensorProductAlgebra.mk Q _ (downAt Q _ i (a + 2)))
    (hT (r := a + 3) (by omega) (by omega)).1
  have h1 (p₀ p' : ℕ) (hp' : p₀ ≤ p') (h : ∀ r : Fin l, p₀ ≤ r → (r : ℕ) < p' →
      q ≤ (redSwap m * redSwap m' * redSwap m) r) :=
    crossedWeight_add (lam := lam) (w := redSwap m * redSwap m' * redSwap m) (i := i) hp' h
  have h2 {p' : ℕ} (hp' : p' ≤ p) := crossedWeight_mono (lam := lam)
    (w := redSwap m * redSwap m' * redSwap m) (i := i) hp' q
  by_cases hleft : p ≤ a + 1 ∨ p = a + 2 ∧ q = a + 1
  · have h3 : 0 + (lamSum lam i p - lamSum lam i a) ≤ n := by
      rcases le_total p a with hpa | hpa
      · rw [Nat.sub_eq_zero_of_le (lamSum_mono lam i hpa)]
        exact Nat.zero_le _
      · have h4 := h1 a p hpa fun r h1 _ => by rw [hρ]; split_ifs <;> omega
        omega
    rcases (by omega : q = a + 1 ∨ q = a + 2) with rfl | rfl
    · exact ⟨a, by omega, 0, _, hLW, hL, h3⟩
    · exact ⟨a, by omega, 0, _, hbot _ hLW, hL.op_upAt_smul (by omega), h3⟩
  have e1 : (redSwap m * redSwap m' * redSwap m)⁻¹ ⟨a + 2, hal⟩ = ⟨a, by omega⟩ := by
    refine Equiv.Perm.inv_eq_iff_eq.2 (Fin.ext ?_)
    rw [hρ, if_pos rfl]
  have e2 : (redSwap m * redSwap m' * redSwap m)⁻¹ ⟨a + 1, by omega⟩ = ⟨a + 1, by omega⟩ := by
    refine Equiv.Perm.inv_eq_iff_eq.2 (Fin.ext ?_)
    rw [hρ, if_neg (by simp), if_neg (by simp)]
  rw [e1, zero_add] at hR
  have h3 := lamSum_succ lam i (show a < l by omega)
  have h4 : lamSum lam i (a + 2) = _ := lamSum_succ lam i (show a + 1 < l by omega)
  have h6 := h1 a (a + 1) (Nat.le_succ a) fun r h1 _ => by rw [hρ]; split_ifs <;> omega
  have h7 : q = a + 1 → _ := fun hq' => h1 a (a + 2) (by omega) fun r h1 _ => by
    rw [hρ]; split_ifs <;> omega
  have h8 : a + 3 ≤ p → _ := fun hp' => h1 (a + 3) p hp' fun r h1 _ => by
    rw [hρ]; split_ifs <;> omega
  have h9 {p₀ p' : ℕ} (hp' : p₀ ≤ p') := crossedWeight_mono (lam := lam)
    (w := redSwap m * redSwap m' * redSwap m) (i := i) hp' q
  rcases (by omega : q = a + 2 ∨ q = a + 1) with rfl | rfl
  · refine ⟨a + 3, by omega, _, _, hRW, hR, ?_⟩
    have h10 := h2 (p' := a + 1) (by omega)
    have h11 := h9 (show a + 1 ≤ a + 3 by omega)
    rcases le_total p (a + 3) with hpa | hpa
    · rw [Nat.sub_eq_zero_of_le (lamSum_mono lam i hpa)]
      omega
    · have h12 := h8 hpa
      omega
  · have hR' := hR.op_downAt_smul (show a + 1 < l by omega)
    rw [e2] at hR'
    refine ⟨a + 3, by omega, _, _, hbot _ hRW, hR', ?_⟩
    have h10 := h7 rfl
    have h11 := h9 (show a + 2 ≤ a + 3 by omega)
    have h12 := h8 (by omega)
    have h13 := lamSum_mono lam i (show a + 3 ≤ p by omega)
    omega

end Triangle

/-! ### All permutations -/

/-- The basis below `N` inversions, if the products span there. -/
theorem hasBasis_of_productsSpan {N : ℕ} (hs : ProductsSpan Q l ({i} : Multiset I) N)
    (lam : Fin l → I → ℕ) (hw : inversions w < N) : HasBasis Q lam w i := by
  generalize hn : inversions w = n
  induction n generalizing lam w with
  | zero =>
    obtain rfl := eq_one_of_inversions hn
    exact hasBasis_one Q lam i
  | succ n ih =>
    obtain ⟨m, hm⟩ := exists_descent_of_inversions (π := w) (by omega)
    have h1 := inversions_of_descent hm
    have h2 := inversions_redSwap m
    have h3 := ih (w := w * redSwap m) (lam ∘ ⇑(crossingPerm m)⁻¹) (by omega) (by omega)
    exact h3.mul_crossingPerm (mul_redSwap_mul_redSwap w m) h1 (hs _ _ _ hw)

/-- The products span for the triangles of crossings. -/
theorem mulRange_triangle_eq_top {m m' : Fin (l - 1)}
    (hadj : (m' : ℕ) = m + 1 ∨ (m : ℕ) = m' + 1)
    (h : inversions (redSwap m * redSwap m' * redSwap m) =
      inversions (redSwap m) + inversions (redSwap m * redSwap m')) :
    mulRange Q ({i} : Multiset I) (rfl : redSwap m * redSwap m' * redSwap m = _) lam h = ⊤ := by
  have h1 := inversions_redSwap m
  have h2 := inversions_redSwap m'
  have h3 := inversions_triangle hadj
  have h' : inversions (redSwap m * redSwap m' * redSwap m) =
      inversions (redSwap m') + inversions (redSwap m' * redSwap m) := by
    have : inversions (redSwap m' * redSwap m) = inversions (redSwap m) + inversions (redSwap m') :=
      FloerLinks.Webster.inversions_crossingPerm_mul_adjacent hadj
    omega
  have hB (σ τ : Equiv.Perm (Fin l)) (m₀ : Fin (l - 1)) (e : τ * redSwap m₀ = σ) 
      (hl : inversions σ = inversions (redSwap m₀) + inversions τ) (hτ : inversions τ < 3)
      (W : Submodule k (BraidingBimodule Q lam σ ({i} : Multiset I)))
      (hW : ∀ p ≤ l, ∀ q ≤ l, ∀ n, crossedWeight lam σ i p q ≤ n → ∃ x ∈ W, IsDiagram p q n x)
      (hle : W ≤ mulRange Q ({i} : Multiset I) e lam hl) :
      mulRange Q ({i} : Multiset I) e lam hl ≤ W := fun y hy => by
    obtain ⟨x, hx, hxy⟩ := exists_mem_forall_coefficient_eq hW y
    have h4 := (hasBasis_of_productsSpan (Q := Q) (i := i) (productsSpan_three Q l _)
      (lam ∘ ⇑(crossingPerm m₀)⁻¹) hτ).eq_zero_of_mem_mulRange e hl (sub_mem hy (hle hx))
      fun p q n => by rw [map_sub, hxy, sub_self]
    rwa [sub_eq_zero.1 h4]
  have hW := fun p hp q hq n hn => exists_mem_isDiagram (lam := lam) (i := i) Q hadj h h'
    (p := p) (q := q) (n := n) hp hq hn
  have hm := hB _ _ m rfl h (by omega) _ hW inf_le_left
  have hm' := hB _ _ m' (braid_eq hadj) h' (by omega) _ hW inf_le_right
  refine top_unique (le_trans (eq_top_of_forall_descent Q (by omega) fun r e hl => ?_).ge
    (inf_le_left (b := mulRange Q ({i} : Multiset I) (braid_eq hadj) lam h')))
  have h4 := Fin.lt_def.1 (descent_of_inversions hl)
  rw [triangle_apply hadj, triangle_apply hadj, KLRAlgebra.lo_val, KLRAlgebra.hi_val] at h4
  have h5 : r = m ∨ r = m' := by
    simp only [Fin.ext_iff]
    split_ifs at h4 <;> omega
  rcases h5 with rfl | rfl
  · refine le_trans (le_of_eq (mulRange_congr ?_ e rfl lam hl h)) hm
    rw [mul_redSwap_mul_redSwap]
  · refine le_trans (le_of_eq (mulRange_congr ?_ e (braid_eq hadj) lam hl h')) hm'
    rw [← braid_eq hadj, mul_redSwap_mul_redSwap]

variable (Q l i) in
/-- The products of diagrams span below any number of inversions. -/
theorem productsSpan (N : ℕ) : ProductsSpan Q l ({i} : Multiset I) N := by
  induction N with
  | zero => exact fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ N ih => exact ih.succ fun _ _ _ _ hadj h => mulRange_triangle_eq_top hadj h

/-- **The products of diagrams span.** -/
theorem mulRange_eq_top {σ τ π : Equiv.Perm (Fin l)} (e : τ * σ = π)
    (hlen : inversions π = inversions σ + inversions τ) :
    mulRange Q ({i} : Multiset I) e lam hlen = ⊤ :=
  productsSpan Q l i _ lam e hlen (Nat.lt_succ_self _)

variable (Q lam w i) in
/-- **The basis of `B_w`** for one black strand. -/
theorem hasBasis : HasBasis Q lam w i :=
  hasBasis_of_productsSpan (productsSpan Q l i _) lam (Nat.lt_succ_self _)

end FurtherTheory.Webster

end
