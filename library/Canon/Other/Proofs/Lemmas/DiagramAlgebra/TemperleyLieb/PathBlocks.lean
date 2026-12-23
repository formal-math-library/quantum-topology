import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.BlockCrossing
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PathMoves

/-!
# Blocks of strands and nested arcs in a path of forks

A block of strands crosses a run of bundles of a path of forks with affine colours, and nested
arcs open next to a fork, with uniform expansions.

## Main results

* `Canon.StrandPoint.exists_expands_blockOver`, `Canon.StrandPoint.exists_expands_blockBack`
* `Canon.StrandPoint.exists_expands_arcCup`
-/

noncomputable section

namespace Canon

namespace StrandShift

variable {K : Type*} [Field K] {δ : K} {R : Type*} [Ring R] [Algebra K R] (S : StrandShift δ R)
  (A : Kˣ)

variable {q : Kˣ} (hδ : δ = -qInt q 2) {r : ℕ} (hq : ∀ d : ℕ, 0 < d → d < r → qInt q d ≠ 0)
include hδ hq

/-- An arc opened next to a fork. -/
theorem sh_cup_mul_fork {x y z p : ℕ} (hp : x + y = p) (h : p + 1 < r) :
    S.sh p S.cup * S.fork q x y z = S.fork q p 0 1 * (S.fork q p 1 0 * S.fork q x y z) -
      (qInt q p / qInt q (p + 1 : ℕ)) •
        (S.fork q (p - 1) 1 0 * (S.fork q (p - 1) 0 1 * S.fork q x y z)) := by
  have hF : S.projection q p * S.fork q x y z = S.fork q x y z :=
    S.projection_mul_fork hδ hq hp (by omega)
  have hC : S.projection q p * (S.sh p S.cup * S.fork q x y z) = S.sh p S.cup * S.fork q x y z := by
    rw [← mul_assoc, S.projection_comm q _ le_rfl, mul_assoc, hF]
  have hfork : ∀ {m : ℕ}, S.fork q m 1 0 = S.projection q (m + 1) * S.sh m S.cup *
      S.projection q m := fun {m} => by
    rw [S.fork_eq q rfl (add_zero 1) (add_zero m), projection_one, map_one, mul_one,
      show S.arcCup 1 = S.cup by simp [arcCup_succ]]
  have h₁ : S.fork q p 0 1 * (S.fork q p 1 0 * S.fork q x y z) =
      S.projection q (p + 1) * (S.sh p S.cup * S.fork q x y z) := by
    rw [S.fork_zero hδ hq h, hfork, mul_assoc (S.projection q (p + 1) * _), hF, ← mul_assoc,
      ← mul_assoc, S.projection_mul_self hδ hq h, mul_assoc]
  conv_lhs => rw [← hC, S.projection_eq_sub (q := q) p, sub_mul, smul_mul_assoc, ← h₁]
  rcases p with - | m
  · simp [qInt, qNat]
  · congr 2
    have hm : S.projection q m * S.fork q x y z = S.fork q x y z := by
      conv_lhs => rw [← hF, ← mul_assoc, S.projection_mul_projection' hδ hq (by omega) (by omega)]
      exact hF
    rw [Nat.add_sub_cancel, S.fork_zero hδ hq (show m + 1 < r by omega), hF, hfork,
      mul_assoc (S.projection q (m + 1) * S.sh m S.cup) (S.projection q m), hm, mul_assoc _
      (S.sh m S.cap * _), mul_assoc (S.sh m S.cap), hC, ← mul_assoc (S.sh m S.cap),
      sh_cap_mul_sh_cup_succ, one_mul]

end StrandShift

namespace StrandPoint

open ForkLabel AffineForm

variable {ι : Type*} [Fintype ι]

/-- The slots of `n` strands along colours with the linear part `v`. -/
def strands (n : ℕ) (v : ι → ℤ) : List (AffineForm ι × (ι → ℤ)) :=
  List.replicate n (ofInt 1, v)

omit [Fintype ι] in
theorem slotEnd_strands : ∀ (n : ℕ) (v : ι → ℤ), slotEnd v (strands n v) = v
  | 0, _ => rfl
  | n + 1, v => slotEnd_strands n v

omit [Fintype ι] in
theorem slotEnd_append : ∀ (a : ι → ℤ) (l l' : List (AffineForm ι × (ι → ℤ))),
    slotEnd a (l ++ l') = slotEnd (slotEnd a l) l'
  | _, [], _ => rfl
  | _, s :: l, l' => slotEnd_append s.2 l l'

theorem slotWidth_strands (P : StrandPoint ι) (n : ℕ) (v : ι → ℤ) :
    P.slotWidth (strands n v) = n := by
  simp [slotWidth, strands]

/-- A strand crosses a run of bundles. -/
theorem exists_expands_strandOver : ∀ (a : ι → ℤ) (l : List (AffineForm ι × (ι → ℤ))),
    (∀ s ∈ l, IsPositive s.1) → ∃ k, Expands k a ((ofInt 1, a) :: l)
      (l ++ [(ofInt 1, slotEnd a l)]) fun P => P.S.strandOver P.A 0 (P.slotWidth l)
  | a, [], _ => ⟨0, (Expands.one a _).congr fun P _ => by
      simp [slotWidth]⟩
  | a, (b, v) :: l, h => by
    obtain ⟨k, ih⟩ := exists_expands_strandOver v l fun s hs => h s (List.mem_cons_of_mem _ hs)
    have h₁ := (expands_strandOver a v (h (b, v) (List.mem_cons_self ..))).lift [] l
    have h₂ := Expands.lift [(b, v)] [] (a := a) ih
    simp only [List.nil_append, List.append_nil, List.cons_append] at h₁ h₂
    refine ⟨_, (h₁.comp h₂).congr fun P _ => ?_⟩
    simp [slotWidth, P.S.strandOver_add P.A 0 (P.natValue b), P.S.sh_strandOver P.A (add_zero _)]

/-- A block of strands crosses a run of bundles. -/
theorem exists_expands_blockOver (a : ι → ℤ) (l : List (AffineForm ι × (ι → ℤ)))
    (hl : ∀ s ∈ l, IsPositive s.1) : ∀ n : ℕ, ∃ k, Expands k a (strands n a ++ l)
      (l ++ strands n (slotEnd a l)) fun P => P.S.blockOver P.A 0 n (P.slotWidth l)
  | 0 => ⟨0, by
      simp only [strands, List.replicate_zero, List.nil_append, List.append_nil]
      exact Expands.one a l⟩
  | n + 1 => by
    obtain ⟨k, ih⟩ := exists_expands_blockOver a l hl n
    obtain ⟨k', h⟩ := exists_expands_strandOver a l hl
    have h₁ := Expands.lift (a := a) (strands n a) [] (by rw [slotEnd_strands]; exact h)
    have h₂ := ih.lift [] [(ofInt 1, slotEnd a l)]
    simp only [List.nil_append, List.append_nil] at h₁ h₂
    have e : ∀ v : ι → ℤ, strands (n + 1) v = strands n v ++ [(ofInt 1, v)] := fun v =>
      List.replicate_succ'
    rw [e, e, List.append_assoc, List.singleton_append, ← List.append_assoc l]
    rw [List.append_assoc (strands n a)] at h₂
    refine ⟨_, (h₁.comp h₂).congr fun P _ => ?_⟩
    simp only [slotWidth_strands, P.S.sh_strandOver P.A (add_zero n)]
    simp [slotWidth, StrandShift.blockOver]

/-- A returning strand crosses a run of bundles. -/
theorem exists_expands_strandBack : ∀ (a : ι → ℤ) (l : List (AffineForm ι × (ι → ℤ))),
    (∀ s ∈ l, IsPositive s.1) → ∃ k, Expands k a (l ++ [(ofInt 1, slotEnd a l)])
      ((ofInt 1, a) :: l) fun P => P.S.strandBack P.A⁻¹ 0 (P.slotWidth l)
  | a, [], _ => ⟨0, (Expands.one a _).congr fun P _ => by
      simp [slotWidth]⟩
  | a, (b, v) :: l, h => by
    obtain ⟨k, ih⟩ := exists_expands_strandBack v l fun s hs => h s (List.mem_cons_of_mem _ hs)
    have h₁ := (expands_strandBack a v (h (b, v) (List.mem_cons_self ..))).lift [] l
    have h₂ := Expands.lift [(b, v)] [] (a := a) ih
    simp only [List.nil_append, List.append_nil, List.cons_append] at h₁ h₂
    refine ⟨_, (h₂.comp h₁).congr fun P _ => ?_⟩
    simp [slotWidth, P.S.strandBack_add P.A⁻¹ 0 (P.natValue b),
        P.S.sh_strandBack P.A⁻¹ (add_zero _)]

/-- A block of strands moves back across a run of bundles. -/
theorem exists_expands_blockBack (a : ι → ℤ) (l : List (AffineForm ι × (ι → ℤ)))
    (hl : ∀ s ∈ l, IsPositive s.1) : ∀ n : ℕ, ∃ k, Expands k a (l ++ strands n (slotEnd a l))
      (strands n a ++ l) fun P => P.S.blockBack P.A⁻¹ 0 n (P.slotWidth l)
  | 0 => ⟨0, by
      simp only [strands, List.replicate_zero, List.nil_append, List.append_nil]
      exact Expands.one a l⟩
  | n + 1 => by
    obtain ⟨k, ih⟩ := exists_expands_blockBack a l hl n
    obtain ⟨k', h⟩ := exists_expands_strandBack a l hl
    have h₁ := h.lift [] (strands n (slotEnd a l))
    have h₂ := Expands.lift (a := a) [(ofInt 1, a)] [] ih
    simp only [List.nil_append, List.append_nil, List.cons_append] at h₁ h₂
    have e : ∀ v : ι → ℤ, strands (n + 1) v = (ofInt 1, v) :: strands n v := fun v => rfl
    rw [e, e, List.cons_append]
    rw [List.append_assoc l, List.singleton_append] at h₁
    refine ⟨_, (h₁.comp h₂).congr fun P _ => ?_⟩
    simp [slotWidth, StrandShift.blockBack, P.S.sh_blockBack P.A⁻¹ (add_zero 1)]

/-- An arc opens next to a fork. -/
theorem expands_cup (a : ι → ℤ) (s : AffineForm ι × (ι → ℤ)) :
    Expands 2 a [s] [(ofInt 1, a), (ofInt 1, a), s] fun P => P.S.cup := by
  intro p hpa st hst hl
  obtain ⟨F, l₁, rfl, hs, hl⟩ := List.map_eq_cons_iff.1 hl
  obtain rfl := List.map_eq_nil_iff.1 hl
  obtain ⟨hF, -⟩ := hst
  refine ⟨[(⟨1, 0, [], []⟩, [⟨p, 0, ofInt 1⟩, ⟨p, ofInt 1, 0⟩, F])] ++
    guarded p [(⟨-1, 0, [p], [p + ofInt 1]⟩, [⟨p - ofInt 1, ofInt 1, 0⟩,
      ⟨p - ofInt 1, 0, ofInt 1⟩, F])], .append ?_ (hasShape_guarded ?_), fun P w hw => ?_⟩
  iterate 2
    · intro u hu
      obtain rfl := List.mem_singleton.1 hu
      simp [IsPath, pathEnd, slot, hF, ← hs, hpa, ofInt]
  obtain ⟨hx, hy, hz, hs'⟩ := hw F (by simp)
  have hp : P.IsAbove (w + 2) p := hF ▸ hx.add hy
  have e₀ := hp.natValue_cast
  have hb : AffineForm.eval P.σ p + (w + 2 : ℕ) ≤ P.r := by
    have := hz.nonneg
    rw [← hF]; simp only [map_add] at hs' ⊢; omega
  refine ⟨.append ?_ (isRegular_guarded fun hne => ?_), ?_⟩
  iterate 2
    · intro u hu
      obtain rfl := List.mem_singleton.1 hu
      refine ⟨isRegularAt_iff.2 ?_, List.forall_mem_cons.2 ⟨⟨?_, ?_, ?_, ?_⟩,
        List.forall_mem_cons.2 ⟨⟨?_, ?_, ?_, ?_⟩, by simpa using (hw F (by simp)).mono (by omega)⟩⟩⟩
      all_goals
        first
        | exact List.forall_mem_nil _
        | (simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
            and_true, map_add, eval_ofInt, ← e₀]; omega)
        | (simp only [map_add, map_sub, map_zero, eval_ofInt]; omega)
        | exact hp.mono (by omega)
        | exact (hp.mono (by omega)).sub_one hne
        | exact isAbove_ofInt w le_rfl
        | exact isAbove_ofInt w zero_le_one
  obtain ⟨hp', -⟩ := (hw F (by simp)).values hF rfl
  simp only [pathElement, forkElement, mul_one, combination_append]
  rw [P.S.sh_cup_mul_fork P.hδ P.hq hp' (by omega), combination_guarded]
  · simp [combination, pathElement, forkElement, QuantumTerm.eval, QuantumTerm.qProduct, ← e₀,
      natValue_ofInt, show P.natValue (0 : AffineForm ι) = 0 by simp [natValue],
      show P.natValue (p - ofInt 1) = P.natValue p - 1 by
          simp [natValue], neg_div, ← sub_eq_add_neg]
  · intro hf
    simp [combination, QuantumTerm.eval, QuantumTerm.qProduct, hf, qInt, qNat]

/-- Nested arcs open next to a fork. -/
theorem exists_expands_arcCup (a : ι → ℤ) (s : AffineForm ι × (ι → ℤ)) : ∀ n : ℕ,
    ∃ k, Expands k a [s] (strands n a ++ strands n a ++ [s]) fun P => P.S.arcCup n
  | 0 => ⟨0, (Expands.one a _).congr fun P _ => StrandShift.arcCup_zero ..⟩
  | n + 1 => by
    obtain ⟨k, ih⟩ := exists_expands_arcCup a s n
    have e : ∀ m, strands (m + 1) a = (ofInt 1, a) :: strands m a := fun m => rfl
    have h : ∀ t rest, strands n a ++ [s] = t :: rest →
        Expands (2 + k) a [s] (strands (n + 1) a ++ strands (n + 1) a ++ [s])
          fun P => P.S.arcCup (n + 1) := by
      intro t rest ht
      have h₂ := Expands.lift (strands n a) rest
        (show Expands 2 (slotEnd a (strands n a)) [t] [(ofInt 1, a), (ofInt 1, a),
            t] fun P => P.S.cup
          by rw [slotEnd_strands]; exact expands_cup a t)
      rw [List.append_assoc _ [t], List.singleton_append, ← ht, ← List.append_assoc] at h₂
      have e' : strands n a ++ [(ofInt 1, a), (ofInt 1, a), t] ++ rest =
          strands (n + 1) a ++ strands (n + 1) a ++ [s] := by
        have e'' : strands (n + 1) a ++ strands (n + 1) a =
            strands n a ++ [(ofInt 1, a)] ++ (ofInt 1, a) :: strands n a := by
          rw [← e]
          exact congrArg (· ++ _) List.replicate_succ'
        rw [e'', List.append_assoc, List.cons_append, List.cons_append, List.singleton_append, ← ht]
        simp
      rw [e'] at h₂
      exact (ih.comp h₂).congr fun P _ => by
        simp [slotWidth_strands, StrandShift.arcCup_succ]
    match hh : strands n a ++ [s] with
    | [] => simp at hh
    | t :: rest => exact ⟨_, h t rest hh⟩

end StrandPoint

end Canon

end
