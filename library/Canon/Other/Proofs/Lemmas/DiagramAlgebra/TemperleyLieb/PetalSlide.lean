import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalModel

/-!
# Sliding tangles over a hole

An element built from cups and caps in a bundle of a petal slides over the hole and comes out
turned by a half turn in the other bundle. The idempotent of a bundle turns to itself. A strand
crossing a bundle carries such an element along.

## Main definitions

* `Canon.StrandShift.IsTurn`: the second element is the half turn of the first.

## Main results

* `Canon.StrandShift.isTurn_projection`
* `Canon.StrandShift.PetalModel.slide`
* `Canon.StrandShift.IsTurn.strandBack_mul_sh`
-/

noncomputable section

namespace Canon.StrandShift

variable {K : Type*} [Field K] {δ : K} {R : Type*} [Ring R] [Algebra K R] (S : StrandShift δ R)

/-- The element `f'` from `d` to `c` strands is the half turn of the element `f` from `c` to `d`
strands, both built from cups and caps. -/
inductive IsTurn : ℕ → ℕ → R → R → Prop
  | id (c : ℕ) : IsTurn c c 1 1
  | cup {c k : ℕ} (h : k ≤ c) : IsTurn c (c + 2) (S.sh k S.cup) (S.sh (c - k) S.cap)
  | cap {c k : ℕ} (h : k ≤ c) : IsTurn (c + 2) c (S.sh k S.cap) (S.sh (c - k) S.cup)
  | comp {c d e : ℕ} {f f' g g' : R} : IsTurn c d f f' → IsTurn d e g g' →
      IsTurn c e (g * f) (f' * g')
  | add {c d : ℕ} {f f' g g' : R} : IsTurn c d f f' → IsTurn c d g g' →
      IsTurn c d (f + g) (f' + g')
  | smul {c d : ℕ} {f f' : R} (a : K) : IsTurn c d f f' → IsTurn c d (a • f) (a • f')

variable {S} {c d : ℕ} {f f' : R}

theorem IsTurn.isHom (h : S.IsTurn c d f f') : S.IsHom c d f ∧ S.IsHom d c f' := by
  induction h with
  | id c => exact ⟨.one, .one⟩
  | @cup c k h =>
    exact ⟨fun g => ((isHom_cup S).sh k).comm g (j := c - k) (by omega) (by omega),
      fun g => ((isHom_cap S).sh (c - k)).comm g (j := k) (by omega) (by omega)⟩
  | @cap c k h =>
    exact ⟨fun g => ((isHom_cap S).sh k).comm g (j := c - k) (by omega) (by omega),
      fun g => ((isHom_cup S).sh (c - k)).comm g (j := k) (by omega) (by omega)⟩
  | comp _ _ hf hg => exact ⟨hg.1.mul hf.1, hf.2.mul hg.2⟩
  | add _ _ hf hg => exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  | smul a _ hf => exact ⟨hf.1.smul a, hf.2.smul a⟩

/-- A strand on the right turns to a strand on the left. -/
theorem IsTurn.stable (h : S.IsTurn c d f f') : S.IsTurn (c + 1) (d + 1) f (S.shift f') := by
  induction h with
  | id c => rw [map_one]; exact .id _
  | @cup c k h =>
    rw [← S.sh_succ', show c - k + 1 = c + 1 - k by omega]
    exact .cup (c := c + 1) (by omega)
  | @cap c k h =>
    rw [← S.sh_succ', show c - k + 1 = c + 1 - k by omega]
    exact .cap (c := c + 1) (by omega)
  | comp _ _ hf hg => rw [map_mul]; exact hf.comp hg
  | add _ _ hf hg => rw [map_add]; exact hf.add hg
  | smul a _ hf => rw [map_smul]; exact hf.smul a

/-- The idempotent of a bundle turns to itself. -/
theorem isTurn_projection {q : Kˣ} (hδ : δ = -qInt q 2) {r : ℕ}
    (hq : ∀ d : ℕ, 0 < d → d < r → qInt q d ≠ 0) : ∀ {n : ℕ}, n < r →
      S.IsTurn n n (S.projection q n) (S.projection q n)
  | 0, _ => by rw [projection_zero]; exact .id 0
  | n + 1, h => by
    have ih := (isTurn_projection hδ hq (n := n) (by omega)).stable
    rcases n with - | n
    · rw [projection_one]; exact .id 1
    · have hcap : S.IsTurn (n + 2) n (S.sh n S.cap) S.cup := by
        simpa using IsTurn.cap (S := S) (le_refl n)
      have hcup : S.IsTurn n (n + 2) (S.sh n S.cup) S.cap := by
        simpa using IsTurn.cup (S := S) (le_refl n)
      have := ih.add (((ih.comp hcap).comp (hcup.comp ih)).smul
        (qInt q (n + 1 : ℕ) / qInt q (n + 1 + 1 : ℕ)))
      convert this using 1
      · rw [S.projection_succ' q (n + 1), Nat.add_sub_cancel]
      · exact S.projection_succ hδ hq h

/-- A return over two runs of strands is the return over both. -/
theorem strandBack_add (A : Kˣ) (k m n : ℕ) :
    S.strandBack A k (m + n) = S.strandBack A k m * S.strandBack A (k + m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, strandBack_succ, ih, strandBack_succ, mul_assoc, add_assoc]

/-- A returning strand moves a cup and a cap one place on. -/
theorem strandBack_mul_sh_cup_cap {A : Kˣ} (hδ : δ = -qInt (A ^ 2) 2) (k i j : ℕ) :
    S.strandBack A k (i + 2 + j) * S.sh (k + i) S.cup =
      S.sh (k + 1 + i) S.cup * S.strandBack A k (i + j) ∧
    S.strandBack A k (i + j) * S.sh (k + i) S.cap =
      S.sh (k + 1 + i) S.cap * S.strandBack A k (i + 2 + j) := by
  set m := k + i with hm
  rw [show k + 1 + i = m + 1 by omega,
    show i + 2 + j = i + (2 + j) by omega, S.strandBack_add A k i,
    S.strandBack_add A k i j, ← hm, S.strandBack_add A m 2 j,
    show S.strandBack A m 2 = S.crossing A m * S.crossing A (m + 1) by
      simp [strandBack_succ]]
  have hr := S.isHom_strandBack A (k := k) (n := i) (m := m + 1) (by omega)
  have hj : S.strandBack A (m + 2) j = S.sh (m + 2) (S.strandBack A 0 j) :=
    (S.sh_strandBack A (add_zero _) j).symm
  have hj' : S.strandBack A m j = S.sh m (S.strandBack A 0 j) :=
    (S.sh_strandBack A (add_zero _) j).symm
  have hcup : S.crossing A m * S.crossing A (m + 1) * S.sh m S.cup = S.sh (m + 1) S.cup := by
    have h := congrArg MulOpposite.unop (S.op.sh_cap_mul_crossing_mul_crossing (A := A) hδ m)
    simpa [op_crossing, op_sh, show S.op.cap = .op S.cup from rfl, mul_assoc] using h
  have hcap : S.sh (m + 1) S.cap * (S.crossing A m * S.crossing A (m + 1)) = S.sh m S.cap := by
    have h := congrArg MulOpposite.unop (S.op.crossing_mul_crossing_mul_sh_cup (A := A) hδ m)
    simpa [op_crossing, op_sh, show S.op.cup = .op S.cap from rfl] using h
  constructor
  · rw [mul_assoc, mul_assoc (S.crossing A m * _), hj,
      S.sh_mul_sh_cup _ (i := m) (j := 0) rfl, add_zero, ← mul_assoc _ (S.sh m S.cup), hcup,
      ← mul_assoc, hr.comm S.cup (j := 0) rfl rfl, hj', mul_assoc]
  · rw [hj', mul_assoc, show S.sh m (S.strandBack A 0 j) * S.sh m S.cap =
        S.sh m S.cap * S.sh (m + 2) (S.strandBack A 0 j) by
      rw [S.sh_cap_mul_sh _ (i := m) (j := 0) rfl, add_zero], ← hcap, ← hj, mul_assoc,
      ← mul_assoc (S.strandBack A k i), hr.comm S.cap (j := 0) rfl rfl, mul_assoc]

/-- A strand crossing a bundle carries the elements of the bundle along. -/
theorem IsTurn.strandBack_mul_sh {A : Kˣ} (hδ : δ = -qInt (A ^ 2) 2) (h : S.IsTurn c d f f')
    (k i j : ℕ) :
    S.strandBack A k (i + d + j) * S.sh (k + i) f =
      S.sh (k + 1 + i) f * S.strandBack A k (i + c + j) ∧
    S.strandBack A k (i + c + j) * S.sh (k + i) f' =
      S.sh (k + 1 + i) f' * S.strandBack A k (i + d + j) := by
  induction h generalizing i j with
  | id c => simp
  | @cup c l h =>
    refine ⟨?_, ?_⟩
    · have := (S.strandBack_mul_sh_cup_cap hδ k (i + l) (j + (c - l))).1
      rw [show i + l + 2 + (j + (c - l)) = i + (c + 2) + j by omega,
        show i + l + (j + (c - l)) = i + c + j by omega] at this
      rw [S.sh_sh rfl, S.sh_sh rfl, add_assoc k i l, add_assoc (k + 1) i l, this]
    · have := (S.strandBack_mul_sh_cup_cap hδ k (i + (c - l)) (j + l)).2
      rw [show i + (c - l) + 2 + (j + l) = i + (c + 2) + j by omega,
        show i + (c - l) + (j + l) = i + c + j by omega] at this
      rw [S.sh_sh rfl, S.sh_sh rfl, add_assoc k i, add_assoc (k + 1) i, this]
  | @cap c l h =>
    refine ⟨?_, ?_⟩
    · have := (S.strandBack_mul_sh_cup_cap hδ k (i + l) (j + (c - l))).2
      rw [show i + l + 2 + (j + (c - l)) = i + (c + 2) + j by omega,
        show i + l + (j + (c - l)) = i + c + j by omega] at this
      rw [S.sh_sh rfl, S.sh_sh rfl, add_assoc k i l, add_assoc (k + 1) i l, this]
    · have := (S.strandBack_mul_sh_cup_cap hδ k (i + (c - l)) (j + l)).1
      rw [show i + (c - l) + 2 + (j + l) = i + (c + 2) + j by omega,
        show i + (c - l) + (j + l) = i + c + j by omega] at this
      rw [S.sh_sh rfl, S.sh_sh rfl, add_assoc k i, add_assoc (k + 1) i, this]
  | comp _ _ hf hg =>
    rw [map_mul, map_mul, map_mul, map_mul]
    exact ⟨by rw [← mul_assoc, (hg i j).1, mul_assoc, (hf i j).1, mul_assoc],
      by rw [← mul_assoc, (hf i j).2, mul_assoc, (hg i j).2, mul_assoc]⟩
  | add _ _ hf hg =>
    rw [map_add, map_add, map_add, map_add, mul_add, mul_add, add_mul, add_mul]
    exact ⟨congrArg₂ (· + ·) (hf i j).1 (hg i j).1, congrArg₂ (· + ·) (hf i j).2 (hg i j).2⟩
  | smul a _ hf =>
    simp only [map_smul, mul_smul_comm, smul_mul_assoc]
    exact ⟨congrArg (a • ·) (hf i j).1, congrArg (a • ·) (hf i j).2⟩

omit [Ring R] [Algebra K R] in
theorem rowOffset_update_eq {g : ℕ} (a : Fin g → ℕ) (i : Fin g) (c : ℕ) {m : ℕ} :
    rowOffset (Function.update a i c) m + (if (i : ℕ) < m then 2 * a i else 0) =
      rowOffset a m + (if (i : ℕ) < m then 2 * c else 0) := by
  by_cases h : (i : ℕ) < m
  · rw [if_pos h, if_pos h, rowOffset, rowOffset]
    have hi : i ∈ Finset.univ.filter fun n : Fin g => (n : ℕ) < m := by simp [h]
    rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi, Function.update_self,
      Finset.sum_congr rfl fun n hn => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hn)]]
    omega
  · rw [if_neg h, if_neg h, rowOffset, rowOffset]
    refine congrArg (· + 0) (Finset.sum_congr rfl fun n hn => ?_)
    rw [Function.update_of_ne fun e => h (by simpa [e] using (Finset.mem_filter.1 hn).2)]

omit [Ring R] [Algebra K R] in
theorem rowOffset_update_self {g : ℕ} (a : Fin g → ℕ) (i : Fin g) (c : ℕ) :
    rowOffset (Function.update a i c) i = rowOffset a i := by
  simpa using rowOffset_update_eq a i c (m := i)

omit [Ring R] [Algebra K R] in
theorem rowOffset_update_all {g : ℕ} (a : Fin g → ℕ) (i : Fin g) (c : ℕ) :
    rowOffset (Function.update a i c) g = rowOffset (Function.update a i 0) g + 2 * c := by
  have h₁ := rowOffset_update_eq a i c (m := g)
  have h₂ := rowOffset_update_eq a i 0 (m := g)
  simp only [i.isLt, if_true] at h₁ h₂
  omega

namespace PetalModel

variable {j g : ℕ} {V : Type*} [AddCommGroup V] [Module K V] (P : S.PetalModel j g V)

/-- A turned element slides over a hole, from either bundle. -/
theorem slide (a : Fin g → ℕ) (i : Fin g) (h : S.IsTurn c d f f') :
    ∀ x, S.IsHom 0 (j + rowOffset (Function.update a i 0) g + c + d) x →
      P.v (Function.update a i d) (S.sh (j + rowOffset a i) f * x) =
          P.v (Function.update a i c) (S.sh (j + rowOffset a i + c) f' * x) ∧
        P.v (Function.update a i d) (S.sh (j + rowOffset a i + d) f * x) =
          P.v (Function.update a i c) (S.sh (j + rowOffset a i) f' * x) := by
  induction h with
  | id c => intro x _; simp
  | @cup c k h =>
    intro x hx
    have hN : j + rowOffset (Function.update a i (c + 2)) g - 2 =
        j + rowOffset (Function.update a i 0) g + c + (c + 2) := by
      rw [rowOffset_update_all]; omega
    have hl := P.slideLeft (Function.update a i (c + 2)) i c k x (Function.update_self ..) h
      (by rwa [hN])
    have hr := P.slideRight (Function.update a i (c + 2)) i c k x (Function.update_self ..) h
      (by rwa [hN])
    rw [Function.update_idem, rowOffset_update_self] at hl hr
    rw [S.sh_sh rfl, S.sh_sh rfl, S.sh_sh rfl, S.sh_sh rfl]
    exact ⟨hl, hr⟩
  | @cap c k h =>
    intro x hx
    have hN : j + rowOffset (Function.update a i (c + 2)) g - 2 =
        j + rowOffset (Function.update a i 0) g + (c + 2) + c := by
      rw [rowOffset_update_all]; omega
    have hl := P.slideLeft (Function.update a i (c + 2)) i c (c - k) x (Function.update_self ..)
      (by omega) (by rwa [hN])
    have hr := P.slideRight (Function.update a i (c + 2)) i c (c - k) x (Function.update_self ..)
      (by omega) (by rwa [hN])
    rw [Function.update_idem, rowOffset_update_self, show c - (c - k) = k by omega] at hl hr
    rw [S.sh_sh rfl, S.sh_sh rfl, S.sh_sh rfl, S.sh_sh rfl]
    exact ⟨hr.symm, hl.symm⟩
  | @comp c d e f f' g' g'' hf hg ihf ihg =>
    intro x hx
    set o := j + rowOffset a i with ho
    have hcomm : ∀ {u v : ℕ} {F : R}, S.IsHom u v F → ∀ G, S.sh (o + v) G * S.sh o F =
        S.sh o F * S.sh (o + u) G := fun {u v F} hF G =>
      ((hF.sh o).comm G (j := 0) rfl rfl).symm
    obtain ⟨M, hM⟩ : ∃ M, rowOffset (Function.update a i 0) g = rowOffset a i + M :=
      ⟨rowOffset (Function.update a i 0) g - rowOffset a i, by
        have : rowOffset a i ≤ rowOffset (Function.update a i 0) g := by
          rw [← rowOffset_update_self a i 0, rowOffset, rowOffset]
          exact Finset.sum_le_sum_of_subset fun n hn => by simp
        omega⟩
    have hx' : S.IsHom 0 (o + c + e + M) x := by
      rwa [show o + c + e + M = j + rowOffset (Function.update a i 0) g + c + e by omega]
    have step : ∀ {u v w : ℕ} {F : R} (k : ℕ), S.IsHom u v F → S.IsHom 0 (o + w + u + M) x →
        (k = 0 ∨ k = w) →
        S.IsHom 0 (j + rowOffset (Function.update a i 0) g + v + w) (S.sh (o + k) F * x) := by
      intro u v w F k hF hxw hk
      have h₁ := (hF.sh (o + k)).stable (w - k + M)
      rw [show o + k + u + (w - k + M) = o + w + u + M by omega,
        show o + k + v + (w - k + M) = j + rowOffset (Function.update a i 0) g + v + w by omega]
        at h₁
      exact h₁.mul hxw
    have hx₁ : S.IsHom 0 (o + e + c + M) x := by rwa [show o + e + c + M = o + c + e + M by omega]
    have s₁ := step 0 hf.isHom.1 hx₁ (.inl rfl)
    have s₂ := step c hg.isHom.2 hx' (.inr rfl)
    have s₃ := step e hf.isHom.1 hx₁ (.inr rfl)
    have s₄ := step 0 hg.isHom.2 hx' (.inl rfl)
    rw [add_zero] at s₁ s₄
    rw [show j + rowOffset (Function.update a i 0) g + d + c =
      j + rowOffset (Function.update a i 0) g + c + d by omega] at s₂ s₄
    constructor
    · rw [map_mul (S.sh _), map_mul (S.sh _), mul_assoc, (ihg _ s₁).1, ← mul_assoc,
        hcomm hf.isHom.1, mul_assoc, (ihf _ s₂).1, mul_assoc]
    · rw [map_mul (S.sh _), map_mul (S.sh _), mul_assoc, (ihg _ s₃).2, ← mul_assoc,
        ← hcomm hg.isHom.2, mul_assoc, (ihf _ s₄).2, mul_assoc]
  | add _ _ hf hg =>
    intro x hx
    simp only [map_add, add_mul, (hf x hx).1, (hf x hx).2, (hg x hx).1, (hg x hx).2, and_self]
  | smul t _ hf =>
    intro x hx
    simp only [map_smul, smul_mul_assoc, (hf x hx).1, (hf x hx).2, and_self]

end PetalModel

end Canon.StrandShift

end
