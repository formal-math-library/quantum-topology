import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.Components
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Tower
import Canon.Other.Proofs.QuantumGroup.RootDatum

/-!
# The tensor product algebras form a tower

With dots and crossings on the strands added at the far right, and a content `ν` as one block of
weight `Λ - ∑ ν i • α i`, the product of the algebras `T^lam(ν)` is a tower for the parameters of
the
quiver Hecke algebra.

## Main definitions

* `Canon.Stendhal.Components.tower`: the tower.
-/

noncomputable section

namespace Canon.Stendhal.Components

universe u v

open scoped Classical
open TensorProductAlgebra (ofStendhal)

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] {P : KLRParameters D k}
  {ℓ : ℕ} {lam : Fin ℓ → I → ℕ}

variable (P lam) in
/-- The sum of the triples whose last strands are black of the colours `L`. -/
def tail (L : List I) : Components P lam :=
  predIdem P lam fun l => ∃ l', l = l' ++ L.map some

lemma shift_one_eq_tail (i : I) : shift P lam i 1 = tail P lam [i] := shift_one i

lemma shift_tail (i : I) (L : List I) : shift P lam i (tail P lam L) = tail P lam (L ++ [i]) := by
  rw [tail, tail, shift_predIdem]
  refine predIdem_congr fun ν w => ⟨?_, ?_⟩
  · rintro ⟨_, h, l, rfl⟩
    exact ⟨l, by simpa using h⟩
  · rintro ⟨l, h⟩
    exact ⟨l ++ L.map some, by simpa using h, l, rfl⟩

lemma tail_mul_tail (A L : List I) :
    tail P lam L * tail P lam (A ++ L) = tail P lam (A ++ L) ∧
      tail P lam (A ++ L) * tail P lam L = tail P lam (A ++ L) := by
  simp only [tail, predIdem_mul_predIdem]
  constructor <;> refine predIdem_congr fun ν w => ?_
  · exact ⟨fun h => h.2, fun ⟨l, h⟩ => ⟨⟨l ++ A.map some, by simpa using h⟩, l, h⟩⟩
  · exact ⟨fun h => h.1, fun ⟨l, h⟩ => ⟨⟨l, h⟩, l ++ A.map some, by simpa using h⟩⟩

lemma tail_mul_self (L : List I) : tail P lam L * tail P lam L = tail P lam L := by
  simpa using (tail_mul_tail (P := P) (lam := lam) [] L).1

lemma shift_one_mul (i : I) (b : Components P lam) :
    tail P lam [i] * shift P lam i b = shift P lam i b := by
  rw [← shift_one_eq_tail, ← map_mul, one_mul]

lemma shift_mul_one (i : I) (b : Components P lam) :
    shift P lam i b * tail P lam [i] = shift P lam i b := by
  rw [← shift_one_eq_tail, ← map_mul, mul_one]

lemma commute_lastDot_tail (c : ℕ) (L : List I) :
    Commute (lastDot P lam c) (tail P lam L) :=
  commute_lastDot_predIdem c _

/-- A crossing among the last strands exchanges their colours. -/
lemma lastCross_mul_tail (A C : List I) (i j : I) :
    lastCross P lam (C.length + 2) * tail P lam (A ++ i :: j :: C) =
      tail P lam (A ++ j :: i :: C) * lastCross P lam (C.length + 2) := by
  have key : ∀ {i j : I} {ν : I →₀ ℕ} (w : Triple ν ℓ) (l : List (Option I)),
      w.1 = l ++ (A ++ i :: j :: C).map some →
      (w.swap (KLR.size ν + ℓ - (C.length + 2))).1 = l ++ (A ++ j :: i :: C).map some := by
    intro i j ν w l hl
    have hlen := w.length_eq
    rw [hl] at hlen
    simp only [List.length_append, List.length_map, List.length_cons] at hlen
    rw [Triple.swap_val_append (l₁ := l ++ A.map some) (l₂ := C.map some) (p := some i)
      (q := some j) (by simp [hl]) (by simp; omega)]
    simp
  refine lastCross_mul_predIdem _ fun ν w hc => ⟨?_, ?_⟩
  · rintro ⟨l, hl⟩
    exact ⟨l, key w l hl⟩
  · rintro ⟨l, hl⟩
    have h := key (w.swap _) l hl
    rw [Triple.swap_swap] at h
    exact ⟨l, h⟩

lemma lastCross_two_mul_tail (A : List I) (i j : I) :
    lastCross P lam 2 * tail P lam (A ++ [i, j]) =
      tail P lam (A ++ [j, i]) * lastCross P lam 2 :=
  lastCross_mul_tail A [] i j

lemma lastCross_two_mul_pair (i j : I) :
    lastCross P lam 2 * tail P lam [i, j] = tail P lam [j, i] * lastCross P lam 2 :=
  lastCross_mul_tail [] [] i j

lemma tail_mul_of_suffix {L M : List I} (h : L <:+ M) :
    tail P lam L * tail P lam M = tail P lam M ∧ tail P lam M * tail P lam L = tail P lam M := by
  obtain ⟨B, rfl⟩ := h
  exact tail_mul_tail B L

lemma lastCross_three_mul_tail (i j l : I) :
    lastCross P lam 3 * tail P lam [i, j, l] = tail P lam [j, i, l] * lastCross P lam 3 :=
  lastCross_mul_tail [] [l] i j

lemma lastDot_apply {ν : I →₀ ℕ} (w : Triple ν ℓ) {a c : ℕ} (h : w.1.length = a + c) :
    lastDot P lam c ν = ofStendhal P lam ν (StendhalAlgebra.x P lam ν a) := by
  have := w.length_eq
  rw [lastDot, if_pos (by omega), show KLR.size ν + ℓ - c = a by omega]

lemma lastCross_apply {ν : I →₀ ℕ} (w : Triple ν ℓ) {a c : ℕ} (h : w.1.length = a + c) :
    lastCross P lam c ν = ofStendhal P lam ν (StendhalAlgebra.tau P lam ν a) := by
  have := w.length_eq
  rw [lastCross, if_pos (by omega), show KLR.size ν + ℓ - c = a by omega]

lemma commute_lastDot (c d : ℕ) : Commute (lastDot P lam c) (lastDot P lam d) := by
  refine funext fun ν => ?_
  simp only [Pi.mul_apply, lastDot]
  split_ifs <;> simp [← map_mul, StendhalAlgebra.x_mul_x P lam (KLR.size ν + ℓ - c)]

lemma lastDot_mul_lastCross_two {c : ℕ} (hc : 3 ≤ c) :
    Commute (lastDot P lam c) (lastCross P lam 2) := by
  refine funext fun ν => ?_
  simp only [Pi.mul_apply, lastDot, lastCross]
  split_ifs with h h' <;> simp [← map_mul]
  rw [StendhalAlgebra.tau_mul_x P lam (by omega) (by omega)]

lemma lastCross_mul_lastCross_two {c : ℕ} (hc : 4 ≤ c) :
    Commute (lastCross P lam c) (lastCross P lam 2) := by
  refine funext fun ν => ?_
  simp only [Pi.mul_apply, lastCross]
  split_ifs with h h' <;> simp [← map_mul]
  rw [StendhalAlgebra.tau_mul_tau P lam (by omega)]

lemma lastDot_one_mul_lastCross {c : ℕ} (hc : 3 ≤ c) :
    Commute (lastDot P lam 1) (lastCross P lam c) := by
  refine funext fun ν => ?_
  simp only [Pi.mul_apply, lastDot, lastCross]
  split_ifs with h h' <;> simp [← map_mul]
  rw [StendhalAlgebra.tau_mul_x P lam (by omega) (by omega)]

lemma shift_lastDot_mul (i : I) {c : ℕ} (hc : 1 ≤ c) (b : Components P lam) :
    shift P lam i (lastDot P lam c * b) = lastDot P lam (c + 1) * shift P lam i b := by
  rw [map_mul, shift_lastDot i hc, mul_assoc, shift_one_eq_tail, shift_one_mul]

lemma shift_lastCross_mul (i : I) {c : ℕ} (hc : 2 ≤ c) (b : Components P lam) :
    shift P lam i (lastCross P lam c * b) = lastCross P lam (c + 1) * shift P lam i b := by
  rw [map_mul, shift_lastCross i hc, mul_assoc, shift_one_eq_tail, shift_one_mul]

lemma shift_lastDot_pow_mul (i : I) {c : ℕ} (hc : 1 ≤ c) (L : List I) : ∀ n : ℕ,
    shift P lam i (lastDot P lam c ^ n * tail P lam L) =
      lastDot P lam (c + 1) ^ n * tail P lam (L ++ [i])
  | 0 => by rw [pow_zero, pow_zero, one_mul, one_mul, shift_tail]
  | n + 1 => by
    rw [pow_succ', pow_succ', mul_assoc, mul_assoc, shift_lastDot_mul i hc,
      shift_lastDot_pow_mul i hc L n]

variable (P lam) in
/-- The dot on the strand added last. -/
def dot (i : I) : Components P lam := lastDot P lam 1 * tail P lam [i]

variable (P lam) in
/-- The crossing of the two strands added last. -/
def cross (i j : I) : Components P lam := lastCross P lam 2 * tail P lam [i, j]

lemma tail_mul_dot_pow (i : I) : ∀ n : ℕ,
    tail P lam [i] * dot P lam i ^ n = lastDot P lam 1 ^ n * tail P lam [i]
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, ← mul_assoc, tail_mul_dot_pow i n, dot, mul_assoc,
      ← mul_assoc (tail P lam [i]), ← (commute_lastDot_tail 1 [i]).eq, mul_assoc,
      tail_mul_self, ← mul_assoc, ← pow_succ]

lemma shift_dot (l i : I) :
    shift P lam l (dot P lam i) = lastDot P lam 2 * tail P lam [i, l] := by
  rw [dot, shift_lastDot_mul l le_rfl, shift_tail]
  rfl

lemma shift_cross (l i j : I) :
    shift P lam l (cross P lam i j) = lastCross P lam 3 * tail P lam [i, j, l] := by
  rw [cross, shift_lastCross_mul l le_rfl, shift_tail]
  rfl

lemma tail_mul_lastCross_pair (i j : I) {L : List I} (hL : L <:+ [j, i]) :
    tail P lam L * (lastCross P lam 2 * tail P lam [i, j]) =
      lastCross P lam 2 * tail P lam [i, j] := by
  rw [lastCross_two_mul_pair, ← mul_assoc, (tail_mul_of_suffix hL).1]

lemma tail_mul_lastCross_three (i j l : I) {L : List I} (hL : ∃ B, [j, i, l] = B ++ L) :
    tail P lam L * (lastCross P lam 3 * tail P lam [i, j, l]) =
      lastCross P lam 3 * tail P lam [i, j, l] := by
  obtain ⟨B, hB⟩ := hL
  rw [lastCross_three_mul_tail, ← mul_assoc, hB, (tail_mul_tail B L).1]

lemma exists_of_forall_generators {Q : Components P lam → Prop} (one : Q 1)
    (smul : ∀ (r : k) b, Q b → Q (r • b)) (add : ∀ a b, Q a → Q b → Q (a + b))
    (mul : ∀ a b, Q a → Q b → Q (a * b)) (idem : ∀ p, Q (predIdem P lam p))
    (hdot : ∀ c, 1 ≤ c → Q (lastDot P lam c)) (hcross : ∀ c, 2 ≤ c → Q (lastCross P lam c))
    {ν : I →₀ ℕ} (r : TensorProductAlgebra P lam ν) : ∃ b, b ν = r ∧ Q b := by
  have zero : Q 0 := by simpa using smul 0 1 one
  obtain ⟨r, rfl⟩ := TensorProductAlgebra.ofStendhal_surjective P lam r
  induction r using StendhalAlgebra.induction with
  | algebraMap c =>
    exact ⟨c • 1, by rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]; rfl, smul c 1 one⟩
  | e w =>
    refine ⟨predIdem P lam fun l => l = w.1, ?_, idem _⟩
    exact (Finset.sum_eq_single w (fun z _ hz => if_neg fun h => hz (Triple.ext h))
      (by simp)).trans (if_pos rfl)
  | x a =>
    rcases lt_or_ge a (KLR.size ν + ℓ) with h | h
    · refine ⟨lastDot P lam (KLR.size ν + ℓ - a), ?_, hdot _ (by omega)⟩
      rw [lastDot, if_pos (by omega), show KLR.size ν + ℓ - (KLR.size ν + ℓ - a) = a by omega]
    · exact ⟨0, by rw [StendhalAlgebra.x_out P lam h, map_zero]; rfl, zero⟩
  | tau a =>
    rcases lt_or_ge (a + 1) (KLR.size ν + ℓ) with h | h
    · refine ⟨lastCross P lam (KLR.size ν + ℓ - a), ?_, hcross _ (by omega)⟩
      rw [lastCross, if_pos (by omega), show KLR.size ν + ℓ - (KLR.size ν + ℓ - a) = a by omega]
    · exact ⟨0, by rw [StendhalAlgebra.tau_out P lam h, map_zero]; rfl, zero⟩
  | add a b ha hb =>
    obtain ⟨x, hx, hxQ⟩ := ha
    obtain ⟨y, hy, hyQ⟩ := hb
    exact ⟨x + y, by rw [map_add, ← hx, ← hy]; rfl, add x y hxQ hyQ⟩
  | mul a b ha hb =>
    obtain ⟨x, hx, hxQ⟩ := ha
    obtain ⟨y, hy, hyQ⟩ := hb
    exact ⟨x * y, by rw [map_mul, ← hx, ← hy]; rfl, mul x y hxQ hyQ⟩

/-- The dot on an added strand commutes with the diagrams to its left. -/
lemma dot_comm (i : I) (b : Components P lam) :
    dot P lam i * shift P lam i b = shift P lam i b * dot P lam i := by
  refine ext_shift (i := i) (fun μ hμ => ?_) fun ν => ?_
  · simp [shift_apply_eq_zero hμ]
  have one : Commute (lastDot P lam 1) (shift P lam i 1) := by
    rw [shift_one_eq_tail]
    exact commute_lastDot_tail 1 _
  obtain ⟨c, hc, hcc⟩ := exists_of_forall_generators
    (Q := fun b => Commute (lastDot P lam 1) (shift P lam i b)) one
    (fun r b h => by rw [map_smul]; exact h.smul_right r)
    (fun a b ha hb => by rw [map_add]; exact ha.add_right hb)
    (fun a b ha hb => by rw [map_mul]; exact ha.mul_right hb)
    (fun p => by rw [shift_predIdem]; exact commute_lastDot_predIdem 1 _)
    (fun c hc => by rw [shift_lastDot i hc]; exact (commute_lastDot 1 _).mul_right one)
    (fun c hc => by
      rw [shift_lastCross i hc]
      exact (lastDot_one_mul_lastCross (by omega)).mul_right one) (b ν)
  have h := congrFun (show dot P lam i * shift P lam i c = shift P lam i c * dot P lam i by
    rw [dot, mul_assoc, shift_one_mul, hcc.eq, (commute_lastDot_tail 1 [i]).eq, ← mul_assoc,
      shift_mul_one])
    (ν + Finsupp.single i 1)
  simpa [shift_apply_add, hc] using h

lemma shift_shift_eq_zero {i j : I} {μ : I →₀ ℕ}
    (h : ∀ ν, μ ≠ ν + Finsupp.single i 1 + Finsupp.single j 1) (b : Components P lam) :
    shift P lam j (shift P lam i b) μ = 0 := by
  rcases Nat.eq_zero_or_pos (μ j) with hj | hj
  · exact shift_apply_eq_zero hj _
  obtain ⟨ν, rfl⟩ : ∃ ν, μ = ν + Finsupp.single j 1 := ⟨_, (sub_single_add hj).symm⟩
  rw [shift_apply_add]
  rcases Nat.eq_zero_or_pos (ν i) with hi | hi
  · rw [shift_apply_eq_zero hi, map_zero]
  obtain ⟨ν, rfl⟩ : ∃ ν', ν = ν' + Finsupp.single i 1 := ⟨_, (sub_single_add hi).symm⟩
  exact absurd rfl (h ν)

/-- The crossing of two added strands commutes with the diagrams to their left. -/
lemma cross_comm (i j : I) (b : Components P lam) :
    cross P lam i j * shift P lam j (shift P lam i b) =
      shift P lam i (shift P lam j b) * cross P lam i j := by
  have hl : ∀ b, cross P lam i j * shift P lam j (shift P lam i b) =
      lastCross P lam 2 * shift P lam j (shift P lam i b) := fun b => by
    rw [cross, mul_assoc, show tail P lam [i, j] = shift P lam j (tail P lam [i]) from
      (shift_tail j [i]).symm, ← map_mul, shift_one_mul]
  have hr : ∀ b, shift P lam i (shift P lam j b) * cross P lam i j =
      shift P lam i (shift P lam j b) * lastCross P lam 2 := fun b => by
    rw [cross, lastCross_two_mul_pair, ← mul_assoc,
      show tail P lam [j, i] = shift P lam i (tail P lam [j]) from (shift_tail i [j]).symm,
      ← map_mul, shift_mul_one]
  rw [hl, hr]
  have one : lastCross P lam 2 * shift P lam j (shift P lam i 1) =
      shift P lam i (shift P lam j 1) * lastCross P lam 2 := by
    simp only [shift_one_eq_tail, shift_tail]
    exact lastCross_two_mul_pair i j
  refine funext fun μ => ?_
  by_cases hμ : ∃ ν, μ = ν + Finsupp.single i 1 + Finsupp.single j 1
  swap
  · push Not at hμ
    rw [Pi.mul_apply, Pi.mul_apply, shift_shift_eq_zero hμ,
      shift_shift_eq_zero (fun ν h => hμ ν (h.trans (add_right_comm _ _ _))), mul_zero, zero_mul]
  obtain ⟨ν, rfl⟩ := hμ
  obtain ⟨c, hc, hQ⟩ := exists_of_forall_generators
    (Q := fun b => lastCross P lam 2 * shift P lam j (shift P lam i b) =
      shift P lam i (shift P lam j b) * lastCross P lam 2) one
    (fun r b h => by simp only [map_smul, mul_smul_comm, smul_mul_assoc, h])
    (fun a b ha hb => by simp only [map_add, mul_add, add_mul, ha, hb])
    (fun a b ha hb => by
      simp only [map_mul]
      rw [← mul_assoc, ha, mul_assoc, hb, mul_assoc])
    (fun p => by
      simp only [shift_predIdem]
      refine lastCross_mul_predIdem 2 fun ν' w hn => ⟨?_, ?_⟩
      · rintro ⟨_, h, l, rfl, hp⟩
        refine ⟨l ++ [some j], ?_, l, rfl, hp⟩
        have hlen := w.length_eq
        rw [h] at hlen
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        rw [Triple.swap_val_append (l₁ := l) (l₂ := []) (p := some i) (q := some j) (by simp [h])
          (by omega)]
        simp
      · rintro ⟨_, h, l, rfl, hp⟩
        refine ⟨l ++ [some i], ?_, l, rfl, hp⟩
        have hlen := (w.swap (KLR.size ν' + ℓ - 2)).length_eq
        rw [h] at hlen
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        rw [← Triple.swap_swap w (KLR.size ν' + ℓ - 2),
          Triple.swap_val_append (l₁ := l) (l₂ := []) (p := some j) (q := some i) (by simp [h])
            (by omega)]
        simp)
    (fun d hd => by
      simp only [shift_lastDot _ hd, shift_lastDot_mul _ (show 1 ≤ d + 1 by omega)]
      rw [← mul_assoc, ← (lastDot_mul_lastCross_two (by omega)).eq, mul_assoc, one,
        mul_assoc])
    (fun d hd => by
      simp only [shift_lastCross _ hd, shift_lastCross_mul _ (show 2 ≤ d + 1 by omega)]
      rw [← mul_assoc, ← (lastCross_mul_lastCross_two (by omega)).eq, mul_assoc, one,
        mul_assoc]) (b ν)
  have h1 : ∀ (i j : I) (μ : I →₀ ℕ) (_ : μ = ν + Finsupp.single i 1 + Finsupp.single j 1),
      shift P lam j (shift P lam i c) μ = shift P lam j (shift P lam i b) μ := by
    rintro i j _ rfl
    simp only [shift_apply_add, hc]
  have h := congrFun hQ (ν + Finsupp.single i 1 + Finsupp.single j 1)
  rwa [Pi.mul_apply, Pi.mul_apply, h1 i j _ rfl, h1 j i _ (add_right_comm _ _ _)] at h

lemma mul_tail_congr {L : List I} {a b : Components P lam}
    (h : ∀ (ν : I →₀ ℕ) (w : Triple ν ℓ) (l : List (Option I)), w.1 = l ++ L.map some →
      a ν * TensorProductAlgebra.e P lam w = b ν * TensorProductAlgebra.e P lam w) :
    a * tail P lam L = b * tail P lam L :=
  mul_predIdem_congr fun ν w ⟨l, hl⟩ => h ν w l hl

section local_relations

variable {i j l : I}

lemma nilHecke_left (i : I) :
    cross P lam i i * shift P lam i (dot P lam i) - dot P lam i * cross P lam i i =
      shift P lam i (shift P lam i 1) := by
  have h : (lastCross P lam 2 * lastDot P lam 2 - lastDot P lam 1 * lastCross P lam 2) *
      tail P lam [i, i] = 1 * tail P lam [i, i] := by
    refine mul_tail_congr fun ν w m hm => ?_
    have hlen : w.1.length = m.length + 2 := by simp [hm]
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.one_apply, lastDot_apply w hlen,
      lastCross_apply w hlen, lastDot_apply w (c := 1) (a := m.length + 1) (by omega)]
    have := congrArg (ofStendhal P lam ν) (StendhalAlgebra.tau_mul_x_left P lam hm rfl)
    simp only [map_mul, map_sub, apply_ite (ofStendhal P lam ν), map_zero] at this
    rw [if_pos (by simp)] at this
    simpa [TensorProductAlgebra.e] using this
  rw [shift_one_eq_tail, shift_tail, shift_dot, cross, dot, one_mul, sub_mul] at *
  rw [mul_assoc (lastCross P lam 2), ← mul_assoc (tail P lam [i, i]),
    ← (commute_lastDot_tail 2 [i, i]).eq, mul_assoc (lastDot P lam 2), tail_mul_self,
    mul_assoc (lastDot P lam 1) (tail P lam [i]),
    show tail P lam [i] * (lastCross P lam 2 * tail P lam [i, i]) = _ from
      tail_mul_lastCross_pair i i ⟨[i], rfl⟩, ← mul_assoc, ← mul_assoc]
  exact h

lemma nilHecke_right (i : I) :
    shift P lam i (dot P lam i) * cross P lam i i - cross P lam i i * dot P lam i =
      shift P lam i (shift P lam i 1) := by
  have h : (lastDot P lam 2 * lastCross P lam 2 - lastCross P lam 2 * lastDot P lam 1) *
      tail P lam [i, i] = 1 * tail P lam [i, i] := by
    refine mul_tail_congr fun ν w m hm => ?_
    have hlen : w.1.length = m.length + 2 := by simp [hm]
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.one_apply, lastDot_apply w hlen,
      lastCross_apply w hlen, lastDot_apply w (c := 1) (a := m.length + 1) (by omega)]
    have := congrArg (ofStendhal P lam ν) (StendhalAlgebra.x_mul_tau_left P lam hm rfl)
    simp only [map_mul, map_sub, apply_ite (ofStendhal P lam ν), map_zero] at this
    rw [if_pos (by simp)] at this
    simpa [TensorProductAlgebra.e] using this
  rw [shift_one_eq_tail, shift_tail, shift_dot, cross, dot, one_mul, sub_mul] at *
  rw [mul_assoc (lastDot P lam 2) (tail P lam [i, i]),
    show tail P lam [i, i] * (lastCross P lam 2 * tail P lam [i, i]) = _ from
      tail_mul_lastCross_pair i i ⟨[], rfl⟩,
    mul_assoc (lastCross P lam 2) (tail P lam [i, i]), ← mul_assoc (tail P lam [i, i]),
    ← (commute_lastDot_tail 1 [i, i]).eq, mul_assoc (lastDot P lam 1),
    (tail_mul_of_suffix (L := [i]) (M := [i, i]) ⟨[i], rfl⟩).2, ← mul_assoc, ← mul_assoc]
  exact h

lemma dotSlide_left (hij : i ≠ j) :
    cross P lam i j * shift P lam j (dot P lam i) = dot P lam i * cross P lam i j := by
  have h : (lastCross P lam 2 * lastDot P lam 2) * tail P lam [i, j] =
      (lastDot P lam 1 * lastCross P lam 2) * tail P lam [i, j] := by
    refine mul_tail_congr fun ν w m hm => ?_
    have hlen : w.1.length = m.length + 2 := by simp [hm]
    simp only [Pi.mul_apply, lastDot_apply w hlen,
      lastCross_apply w hlen, lastDot_apply w (c := 1) (a := m.length + 1) (by omega)]
    have := congrArg (ofStendhal P lam ν) (StendhalAlgebra.tau_mul_x_left P lam hm rfl)
    rw [if_neg fun h => hij (Option.some_injective _ h.1)] at this
    simp only [map_mul, map_sub, map_zero, sub_mul, sub_eq_zero] at this
    exact this
  rw [shift_dot, cross, dot]
  rw [mul_assoc (lastCross P lam 2), ← mul_assoc (tail P lam [i, j]),
    ← (commute_lastDot_tail 2 [i, j]).eq, mul_assoc (lastDot P lam 2), tail_mul_self,
    mul_assoc (lastDot P lam 1) (tail P lam [i]),
    show tail P lam [i] * (lastCross P lam 2 * tail P lam [i, j]) = _ from
      tail_mul_lastCross_pair i j ⟨[j], rfl⟩, ← mul_assoc, ← mul_assoc]
  exact h

lemma dotSlide_right (hij : i ≠ j) :
    cross P lam i j * dot P lam j = shift P lam i (dot P lam j) * cross P lam i j := by
  have h : (lastCross P lam 2 * lastDot P lam 1) * tail P lam [i, j] =
      (lastDot P lam 2 * lastCross P lam 2) * tail P lam [i, j] := by
    refine mul_tail_congr fun ν w m hm => ?_
    have hlen : w.1.length = m.length + 2 := by simp [hm]
    simp only [Pi.mul_apply, lastDot_apply w hlen,
      lastCross_apply w hlen, lastDot_apply w (c := 1) (a := m.length + 1) (by omega)]
    have := congrArg (ofStendhal P lam ν) (StendhalAlgebra.x_mul_tau_left P lam hm rfl)
    rw [if_neg fun h => hij (Option.some_injective _ h.1)] at this
    simp only [map_mul, map_sub, map_zero, sub_mul, sub_eq_zero] at this
    exact this.symm
  rw [shift_dot, cross, dot]
  rw [mul_assoc (lastDot P lam 2) (tail P lam [j, i]),
    show tail P lam [j, i] * (lastCross P lam 2 * tail P lam [i, j]) = _ from
      tail_mul_lastCross_pair i j ⟨[], rfl⟩,
    mul_assoc (lastCross P lam 2) (tail P lam [i, j]), ← mul_assoc (tail P lam [i, j]),
    ← (commute_lastDot_tail 1 [i, j]).eq, mul_assoc (lastDot P lam 1),
    show tail P lam [i, j] * tail P lam [j] = _ from (tail_mul_of_suffix
      (L := [j]) (M := [i, j]) ⟨[i], rfl⟩).2,
    ← mul_assoc, ← mul_assoc]
  exact h

lemma dot_pow_mul {i : I} {b : Components P lam} (hb : tail P lam [i] * b = b) (n : ℕ) :
    dot P lam i ^ n * b = lastDot P lam 1 ^ n * b := by
  rw [← hb, ← mul_assoc, ← mul_assoc, ← tail_mul_dot_pow]
  congr 1
  have h : Commute (tail P lam [i]) (dot P lam i) :=
    (commute_lastDot_tail 1 [i]).symm.mul_right (Commute.refl _)
  exact (h.pow_right n).eq.symm

lemma dividedDiff_apply (p : MvPolynomial (Fin 2) k) (a b c : Components P lam) (ν : I →₀ ℕ) :
    KLR.dividedDiff p a b c ν = KLR.dividedDiff p (a ν) (b ν) (c ν) :=
  KLR.map_dividedDiff (Pi.evalAlgHom k (fun ν => TensorProductAlgebra P lam ν) ν) p a b c

lemma cross_square (i j : I) : cross P lam j i * cross P lam i j =
    ∑ m ∈ (P.Q i j).support, MvPolynomial.coeff m (P.Q i j) •
      (dot P lam j ^ m 1 * shift P lam j (shift P lam i 1 * dot P lam i ^ m 0)) := by
  have h : (lastCross P lam 2 * lastCross P lam 2) * tail P lam [i, j] =
      (∑ m ∈ (P.Q i j).support, MvPolynomial.coeff m (P.Q i j) •
        (lastDot P lam 1 ^ m 1 * lastDot P lam 2 ^ m 0)) * tail P lam [i, j] := by
    refine mul_tail_congr fun ν w m hm => ?_
    have hlen : w.1.length = m.length + 2 := by simp [hm]
    simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, lastDot_apply w hlen,
      lastCross_apply w hlen, lastDot_apply w (c := 1) (a := m.length + 1) (by omega)]
    have := congrArg (ofStendhal P lam ν) (StendhalAlgebra.tau_sq_black P lam hm rfl)
    rw [map_mul, map_mul, map_mul, KLR.map_evalPair, KLR.evalPair] at this
    refine this.trans (congrArg (· * _) (Finset.sum_congr rfl fun n _ => ?_))
    rw [((show Commute _ _ from StendhalAlgebra.x_mul_x P lam m.length (m.length + 1)).map
      (ofStendhal P lam ν)).pow_pow]
  rw [cross, cross, mul_assoc (lastCross P lam 2),
    show tail P lam [j, i] * (lastCross P lam 2 * tail P lam [i, j]) = _ from
      tail_mul_lastCross_pair i j ⟨[], rfl⟩, ← mul_assoc, h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_mul_assoc, shift_one_eq_tail, tail_mul_dot_pow,
    show shift P lam j (lastDot P lam 1 ^ m 0 * tail P lam [i]) =
      lastDot P lam 2 ^ m 0 * tail P lam [i, j] from shift_lastDot_pow_mul j le_rfl [i] (m 0),
    dot_pow_mul ?_, mul_assoc]
  rw [((commute_lastDot_tail 2 [i, j]).pow_left (m 0)).eq, ← mul_assoc,
    show tail P lam [j] * tail P lam [i, j] = _ from (tail_mul_of_suffix
      (L := [j]) (M := [i, j]) ⟨[i], rfl⟩).1]

/-- The two products of three crossings among the last three strands. -/
lemma cross_cross_cross (i j l : I) :
    shift P lam i (cross P lam j l) * cross P lam i l * shift P lam l (cross P lam i j) =
        lastCross P lam 3 * lastCross P lam 2 * lastCross P lam 3 * tail P lam [i, j, l] ∧
      cross P lam i j * shift P lam j (cross P lam i l) * cross P lam j l =
        lastCross P lam 2 * lastCross P lam 3 * lastCross P lam 2 * tail P lam [i, j, l] := by
  have h3 := lastCross_three_mul_tail (P := P) (lam := lam)
  have h2 : ∀ p q r : I, lastCross P lam 2 * tail P lam [p, q, r] =
      tail P lam [p, r, q] * lastCross P lam 2 := fun p q r => lastCross_two_mul_tail [p] q r
  have t32 : ∀ p q r : I, tail P lam [q, r] * tail P lam [p, q, r] = tail P lam [p, q, r] :=
    fun p q r => (tail_mul_of_suffix ⟨[p], rfl⟩).1
  constructor
  · rw [shift_cross, shift_cross, cross, mul_assoc, mul_assoc (lastCross P lam 2),
      show tail P lam [i, l] * (lastCross P lam 3 * tail P lam [i, j, l]) = _ from
        tail_mul_lastCross_three i j l ⟨[j], rfl⟩]
    rw [mul_assoc (lastCross P lam 3) (tail P lam [j, l, i]), h3 i j l,
      ← mul_assoc (lastCross P lam 2), h2 j i l, mul_assoc (tail P lam [j, l, i]),
      ← mul_assoc (tail P lam [j, l, i]) (tail P lam [j, l, i]), tail_mul_self,
      ← mul_assoc (tail P lam [j, l, i]), ← h2 j i l, mul_assoc (lastCross P lam 2), ← h3 i j l]
    simp only [mul_assoc]
  · rw [shift_cross, cross, cross, mul_assoc, mul_assoc (lastCross P lam 3),
      show tail P lam [i, l, j] * (lastCross P lam 2 * tail P lam [j, l]) =
        lastCross P lam 2 * tail P lam [i, j, l] by
      rw [lastCross_two_mul_pair, ← mul_assoc, h2 i j l]
      exact congrArg (· * _) (tail_mul_of_suffix ⟨[i], rfl⟩).2,
      mul_assoc (lastCross P lam 2) (tail P lam [i, j]),
      show tail P lam [i, j] * (lastCross P lam 3 * (lastCross P lam 2 * tail P lam [i, j, l])) =
        lastCross P lam 3 * (lastCross P lam 2 * tail P lam [i, j, l]) by
      rw [h2 i j l, ← mul_assoc (lastCross P lam 3), h3 i l j, mul_assoc (tail P lam [l, i, j]),
        ← mul_assoc (tail P lam [i, j]), t32]]
    simp only [mul_assoc]

lemma braid_tail (i j l : I) :
    (lastCross P lam 3 * lastCross P lam 2 * lastCross P lam 3 -
        lastCross P lam 2 * lastCross P lam 3 * lastCross P lam 2) * tail P lam [i, j, l] =
      (if i = l then KLR.dividedDiff (P.Q i j) (lastDot P lam 3) (lastDot P lam 2)
        (lastDot P lam 1) else 0) * tail P lam [i, j, l] := by
  refine mul_tail_congr fun ν w m hm => ?_
  have hlen : w.1.length = m.length + 3 := by simp [hm]
  simp only [Pi.sub_apply, Pi.mul_apply, lastCross_apply w hlen,
    lastCross_apply w (c := 2) (a := m.length + 1) (by omega)]
  have := congrArg (ofStendhal P lam ν) (StendhalAlgebra.braid_black P lam hm rfl)
  simp only [map_mul, map_sub, apply_ite (ofStendhal P lam ν), map_zero,
    KLR.map_dividedDiff] at this
  refine this.trans ?_
  split_ifs with hil
  · rw [dividedDiff_apply, lastDot_apply w hlen, lastDot_apply w (c := 2) (a := m.length + 1)
      (by omega), lastDot_apply w (c := 1) (a := m.length + 2) (by omega)]
    rfl
  · simp

lemma braid (hil : i = l → i = j) :
    shift P lam i (cross P lam j l) * cross P lam i l * shift P lam l (cross P lam i j) =
      cross P lam i j * shift P lam j (cross P lam i l) * cross P lam j l := by
  obtain ⟨h1, h2⟩ := cross_cross_cross (P := P) (lam := lam) i j l
  rw [h1, h2, ← sub_eq_zero, ← sub_mul, braid_tail]
  split_ifs with h
  · obtain rfl := hil h
    rw [P.Q_self, KLR.dividedDiff_zero, zero_mul]
  · rw [zero_mul]

lemma braid_difference (i j : I) :
    shift P lam i (cross P lam j i) * cross P lam i i * shift P lam i (cross P lam i j) -
        cross P lam i j * shift P lam j (cross P lam i i) * cross P lam j i =
      ∑ m ∈ (P.Q i j).support, MvPolynomial.coeff m (P.Q i j) • ∑ n ∈ Finset.range (m 0),
        shift P lam i (shift P lam j 1 * dot P lam j ^ m 1) * dot P lam i ^ (m 0 - 1 - n) *
          shift P lam i (shift P lam j (shift P lam i 1 * dot P lam i ^ n)) := by
  obtain ⟨h1, h2⟩ := cross_cross_cross (P := P) (lam := lam) i j i
  rw [h1, h2, ← sub_mul, braid_tail, if_pos rfl, KLR.dividedDiff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_mul_assoc, Finset.sum_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [shift_one_eq_tail, shift_one_eq_tail, tail_mul_dot_pow, tail_mul_dot_pow,
    show shift P lam i (lastDot P lam 1 ^ m 1 * tail P lam [j]) =
      lastDot P lam 2 ^ m 1 * tail P lam [j, i] from shift_lastDot_pow_mul i le_rfl [j] (m 1),
    show shift P lam j (lastDot P lam 1 ^ n * tail P lam [i]) =
      lastDot P lam 2 ^ n * tail P lam [i, j] from shift_lastDot_pow_mul j le_rfl [i] n,
    show shift P lam i (lastDot P lam 2 ^ n * tail P lam [i, j]) =
      lastDot P lam 3 ^ n * tail P lam [i, j, i] from
        shift_lastDot_pow_mul i one_le_two [i, j] n]
  set a := lastDot P lam 3 ^ n
  set b := lastDot P lam 2 ^ m 1
  set c := lastDot P lam 1 ^ (m 0 - 1 - n)
  have hab : Commute a b := (commute_lastDot 3 2).pow_pow _ _
  have hac : Commute a c := (commute_lastDot 3 1).pow_pow _ _
  have hbc : Commute b c := (commute_lastDot 2 1).pow_pow _ _
  have hd : tail P lam [i] * (a * tail P lam [i, j, i]) = a * tail P lam [i, j, i] := by
    rw [← mul_assoc, ← ((commute_lastDot_tail 3 [i]).pow_left n).eq, mul_assoc,
      show tail P lam [i] * tail P lam [i, j, i] = _ from (tail_mul_of_suffix
        (L := [i]) (M := [i, j, i]) ⟨[i, j], rfl⟩).1]
  rw [mul_assoc (b * _), dot_pow_mul hd, mul_assoc b, ← mul_assoc (tail P lam [j, i]) c,
    ← ((commute_lastDot_tail 1 [j, i]).pow_left _).eq, mul_assoc c,
    ← mul_assoc (tail P lam [j, i]) a, ← ((commute_lastDot_tail 3 [j, i]).pow_left n).eq,
    mul_assoc (lastDot P lam 3 ^ n) (tail P lam [j, i]),
    show tail P lam [j, i] * tail P lam [i, j, i] = _ from
      (tail_mul_of_suffix (L := [j, i]) (M := [i, j, i]) ⟨[i], rfl⟩).1]
  simp only [← mul_assoc]
  rw [mul_assoc a c b, ← hbc.eq, ← mul_assoc, hab.eq, mul_assoc b a c, hac.eq, ← mul_assoc]

end local_relations

variable {X : Type*} [AddCommGroup X] (R : RootDatum D X) (Λ : X)

/-- The weight `Λ + ∑ y i • α i` of the block `y`, which holds the content `-y`. -/
def blockWeight (y : I →₀ ℤ) : X := Λ + y.sum fun i n => n • R.root i

lemma blockWeight_add_single (y : I →₀ ℤ) (i : I) :
    blockWeight R Λ (y + Finsupp.single i 1) = blockWeight R Λ y + R.root i := by
  rw [blockWeight, blockWeight, Finsupp.sum_add_index' (h := fun i (n : ℤ) => n • R.root i)
    (fun i => zero_smul ℤ _) (fun i a b => add_smul a b _),
    Finsupp.sum_single_index (h := fun i (n : ℤ) => n • R.root i) (zero_smul ℤ _), one_smul,
    add_assoc]

/-- The block of a content. -/
def contentBlock (ν : I →₀ ℕ) : I →₀ ℤ := -ν.mapRange ((↑) : ℕ → ℤ) Nat.cast_zero

lemma contentBlock_add_single (ν : I →₀ ℕ) (i : I) :
    contentBlock (ν + Finsupp.single i 1) + Finsupp.single i 1 = contentBlock ν := by
  ext j
  rcases eq_or_ne i j with rfl | h <;> simp [contentBlock, *]

lemma contentBlock_injective : Function.Injective (contentBlock (I := I)) := fun ν μ h =>
  Finsupp.mapRange_injective _ Nat.cast_zero Nat.cast_injective (neg_injective h)

variable (P lam) [Module.Free ℤ X] [Module.Finite ℤ X]

/-- The tower of the algebras `T^lam(ν)`. Its blocks are indexed by `-ν`, so there is one for each
content, also when several contents have one weight. -/
def tower : TwoKacMoody.Tower k (Components P lam) R.toGeneralized P.Q (I →₀ ℤ) where
  shift := shift P lam
  dot := dot P lam
  cross := cross P lam
  block y ν := if contentBlock ν = y then 1 else 0
  weight := blockWeight R Λ
  up i := Equiv.addRight (Finsupp.single i 1)
  weight_up i y := blockWeight_add_single R Λ y i
  block_comm x b := funext fun ν => by
    rw [Pi.mul_apply, Pi.mul_apply]
    split_ifs <;> simp
  shift_block i x := by
    refine ext_shift (i := i) (fun μ hμ => ?_) fun ν => ?_
    · simp [shift_apply_eq_zero hμ]
    rw [Pi.mul_apply, shift_apply_add, shift_apply_add, Pi.one_apply,
      ← contentBlock_add_single ν i]
    simp only [Equiv.coe_addRight, add_left_inj]
    split_ifs <;> simp
  dot_comm := dot_comm
  shift_one_mul_dot i := by
    rw [shift_one_eq_tail, dot, ← mul_assoc, ← (commute_lastDot_tail 1 [i]).eq, mul_assoc,
      tail_mul_self]
  cross_comm := cross_comm
  shift_one_mul_cross i j := by
    rw [shift_one_eq_tail, shift_tail, cross]
    exact tail_mul_lastCross_pair i j ⟨[], rfl⟩
  nilHecke_left := nilHecke_left
  nilHecke_right := nilHecke_right
  dotSlide_left _ _ := dotSlide_left
  dotSlide_right _ _ := dotSlide_right
  cross_square := cross_square
  braid _ _ _ := braid
  braid_difference i j _ := braid_difference i j

end Canon.Stendhal.Components

end
