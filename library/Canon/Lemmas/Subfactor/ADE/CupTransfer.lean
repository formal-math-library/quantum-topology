import Canon.Lemmas.Subfactor.ADE.EpsilonConnection
import Mathlib.Data.List.Chain

/-!
# Flat functions on the walks of a graph, and the insertion of cups

Let `ε` be a scalar of a graph `K`. A function `F` on walks, written as lists, is carried by the
cells of `K` from the walks below to the walks above (`Subfactor.StringGraph.transfer`). Inserting
a cup, with the weight `√(μ x / μ c)` at the inserted vertices `x`, `c` after `c`, commutes with
this transfer (`Subfactor.StringGraph.EpsilonData.transfer_cupIns`): this is the relation of
`ε` with the eigenvalue. So the functions obtained from the function of the empty walk by
inserting cups are fixed by the transfer (`Subfactor.StringGraph.EpsilonData.isFlatFun_cupIns`):
they are the flat fields of Temperley and Lieb.

## Main definitions

* `Subfactor.StringGraph.transfer`, `Subfactor.StringGraph.cupIns`.
* `Subfactor.StringGraph.IsFlatFun`.
-/

namespace Subfactor

namespace StringGraph

variable (K : StringGraph)

/-- The sum, over the walks below the walk `a :: p` which begin at `c`, of the products of the
cells with a function of the lower walk. -/
noncomputable def transfer (ε : ℂ) : K.V → List K.V → K.V → (List K.V → ℂ) → ℂ
  | _, [], c, F => F [c]
  | a, b :: p, c, F => ∑ x, if K.adj c x then
      K.cell ε a b c x * transfer ε b p x (fun l => F (c :: l)) else 0

/-- The insertion of a cup after the entry with the number `i`. -/
noncomputable def cupIns : ℕ → (List K.V → ℂ) → List K.V → ℂ
  | 0, F => fun l => match l with
    | c :: x :: y :: q =>
      if c = y then ((Real.sqrt (K.μ x / K.μ c) : ℝ) : ℂ) * F (c :: q) else 0
    | _ => 0
  | i + 1, F => fun l => match l with
    | c :: q => cupIns i (fun r => F (c :: r)) q
    | [] => 0

/-- The function is fixed by the transfer on the walks of length `m`, for every lower starting
vertex that is a neighbour of the upper one. -/
def IsFlatFun (ε : ℂ) (m : ℕ) (F : List K.V → ℂ) : Prop :=
  ∀ a c p, p.length = m → List.IsChain K.adj (a :: p) → K.adj a c →
    K.transfer ε a p c F = F (a :: p)

/-- A multiple of a function has the multiple transfer. -/
theorem transfer_const_mul (ε r : ℂ) : ∀ (p : List K.V) (a c : K.V) (F : List K.V → ℂ),
    K.transfer ε a p c (fun l => r * F l) = r * K.transfer ε a p c F
  | [], _, _, _ => rfl
  | b :: p, a, c, F => by
    simp only [transfer, transfer_const_mul ε r p, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring

/-- The transfer only sees the functions on lists of the length of the walk. -/
theorem transfer_congr (ε : ℂ) : ∀ (p : List K.V) (a c : K.V) (F G : List K.V → ℂ),
    (∀ q : List K.V, q.length = p.length → F (c :: q) = G (c :: q)) →
      K.transfer ε a p c F = K.transfer ε a p c G
  | [], _, _, _, _, h => h [] rfl
  | b :: p, a, c, F, G, h => by
    simp only [transfer]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [transfer_congr ε p b x (fun l => F (c :: l)) (fun l => G (c :: l)) fun q hq =>
      h (x :: q) (congrArg (· + 1) hq)]

/-- The insertion of a cup at a walk only sees the function at the shorter walks from the same
vertex. -/
theorem cupIns_congr : ∀ (i : ℕ) {G G' : List K.V → ℂ} {a : K.V} {p : List K.V} {m : ℕ},
    p.length = m + 2 → i ≤ m → List.IsChain K.adj (a :: p) →
    (∀ r : List K.V, r.length = m → List.IsChain K.adj (a :: r) → G (a :: r) = G' (a :: r)) →
    K.cupIns i G (a :: p) = K.cupIns i G' (a :: p)
  | 0, G, G', a, [], m, hp, _, _, _ => by simp at hp
  | 0, G, G', a, [_], m, hp, _, _, _ => by simp at hp
  | 0, G, G', a, x :: y :: q, m, hp, _, hw, h => by
    simp only [cupIns]
    simp only [List.length_cons] at hp
    simp only [List.isChain_cons_cons] at hw
    split_ifs with he
    · subst he
      rw [h q (by omega) hw.2.2]
    · rfl
  | i + 1, G, G', a, [], m, hp, _, _, _ => by simp at hp
  | i + 1, G, G', a, b :: q, m, hp, hi, hw, h => by
    simp only [cupIns]
    simp only [List.length_cons] at hp
    simp only [List.isChain_cons_cons] at hw
    exact cupIns_congr i (m := m - 1) (by omega) (by omega) hw.2 fun r hr hw' =>
      h (b :: r) (by simp only [List.length_cons]; omega) (List.isChain_cons_cons.mpr ⟨hw.1, hw'⟩)

namespace EpsilonData

variable {K} (d : EpsilonData K)

/-- The sum over the middle vertex of the two cells and the weight of the cup: the relation. -/
theorem sum_cell_cell {a b a' c : K.V} (ha : K.adj a b) (hb : K.adj b a') (hc : K.adj a c) :
    ∑ x, (if K.adj c x then
        K.cell d.ε a b c x * K.cell d.ε b a' x c * ((Real.sqrt (K.μ x / K.μ c) : ℝ) : ℂ) else 0) =
      if a = a' then ((Real.sqrt (K.μ b / K.μ a) : ℝ) : ℂ) else 0 := by
  have hμ : ∀ v, (K.μ v : ℂ) ≠ 0 := fun v => Complex.ofReal_ne_zero.mpr (K.μ_pos v).ne'
  have hs : ∀ v, (Real.sqrt (K.μ v) : ℂ) ≠ 0 := fun v =>
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (K.μ_pos v)).ne'
  have hsq : ∀ v, (Real.sqrt (K.μ v) : ℂ) ^ 2 = (K.μ v : ℂ) := fun v => by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (K.μ_pos v).le]
  simp only [cell, Real.sqrt_mul (K.μ_pos _).le, Real.sqrt_div (K.μ_pos _).le,
    Complex.ofReal_div, Complex.ofReal_mul]
  by_cases hbc : b = c
  · subst hbc
    have hd := d.ne_zero
    simp only [if_true]
    have h1 : ∀ x, (if K.adj b x then
        (d.ε + (if a = x then d.ε⁻¹ *
          ((Real.sqrt (K.μ b) : ℂ) * (Real.sqrt (K.μ b) : ℂ) / (K.μ a : ℂ)) else 0)) *
        ((if a' = x then d.ε else 0) + d.ε⁻¹ *
          ((Real.sqrt (K.μ a') : ℂ) * (Real.sqrt (K.μ x) : ℂ) / (K.μ b : ℂ))) *
        ((Real.sqrt (K.μ x) : ℂ) / (Real.sqrt (K.μ b) : ℂ)) else 0) =
        (if a' = x then d.ε ^ 2 * ((Real.sqrt (K.μ a') : ℂ) / (Real.sqrt (K.μ b) : ℂ)) else 0) +
        (if a = x then if a = a' then
          (Real.sqrt (K.μ b) : ℂ) / (Real.sqrt (K.μ a) : ℂ) else 0 else 0) +
        (if a = x then d.ε⁻¹ ^ 2 * ((Real.sqrt (K.μ a') : ℂ) / (Real.sqrt (K.μ b) : ℂ)) else 0) +
        (if K.adj b x then (K.μ x : ℂ) else 0) *
          ((Real.sqrt (K.μ a') : ℂ) / ((K.μ b : ℂ) * (Real.sqrt (K.μ b) : ℂ))) := by
      intro x
      have := hs b
      have := hs a
      have := hμ a
      have := hμ b
      by_cases hx : K.adj b x
      · rw [if_pos hx, if_pos hx, ← hsq x]
        by_cases hax : a = x
        · subst hax
          by_cases haa : a' = a
          · subst haa
            simp only [if_true]
            rw [← hsq b, ← hsq a']
            field_simp
            ring
          · rw [if_pos rfl, if_neg haa, if_neg haa, if_pos rfl, if_neg (Ne.symm haa), if_pos rfl,
              ← hsq b, ← hsq a]
            field_simp
            ring
        · rw [if_neg hax, if_neg hax, if_neg hax]
          by_cases haa : a' = x
          · subst haa
            rw [if_pos rfl, if_pos rfl, ← hsq b]
            field_simp
            ring
          · rw [if_neg haa, if_neg haa, ← hsq b]
            field_simp
            ring
      · rw [if_neg hx, if_neg fun h : a' = x => hx (h ▸ hb),
          if_neg fun h : a = x => hx (h ▸ K.adj_symm hc),
          if_neg fun h : a = x => hx (h ▸ K.adj_symm hc), if_neg hx]
        simp
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      ← Finset.sum_mul]
    have hsum : ∑ x, (if K.adj b x then (K.μ x : ℂ) else 0) = (K.β : ℂ) * K.μ b := by
      rw [← Complex.ofReal_mul, ← K.sum_μ b, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [hsum]
    have hrel := d.rel
    have := hs b
    have := hμ b
    generalize (Real.sqrt (K.μ a') : ℂ) = r
    generalize (if a = a' then (Real.sqrt (K.μ b) : ℂ) / (Real.sqrt (K.μ a) : ℂ) else 0) = R
    field_simp at hrel ⊢
    linear_combination r * hrel
  · simp only [if_neg hbc, zero_add, add_zero]
    rw [Finset.sum_eq_single a]
    · rw [if_pos (K.adj_symm hc), if_pos rfl]
      by_cases h : a = a'
      · subst h
        rw [if_pos rfl, if_pos rfl, ← hsq a]
        have := hs c
        have := hs a
        have := d.ne_zero
        field_simp
      · rw [if_neg (Ne.symm h), if_neg h, mul_zero, zero_mul]
    · intro x _ hx
      rw [if_neg (Ne.symm hx), zero_mul, zero_mul, ite_self]
    · simp

/-- **The insertion of a cup commutes with the transfer.** -/
theorem transfer_cupIns : ∀ (i : ℕ) (a c : K.V) (p : List K.V) (F : List K.V → ℂ),
    i + 2 ≤ p.length → List.IsChain K.adj (a :: p) → K.adj a c →
    K.transfer d.ε a p c (K.cupIns i F) =
      K.cupIns i (fun l => match l with
        | [] => 0
        | e :: r => K.transfer d.ε e r c F) (a :: p)
  | 0, a, c, [], F, h, _, _ => by simp at h
  | 0, a, c, [_], F, h, _, _ => by simp at h
  | 0, a, c, b :: a' :: p, F, _, hp, hc => by
    simp only [List.isChain_cons_cons] at hp
    obtain ⟨hab, hba, -⟩ := hp
    have h1 : ∀ x, (if K.adj c x then
        K.cell d.ε a b c x * K.transfer d.ε b (a' :: p) x (fun l => K.cupIns 0 F (c :: l))
        else 0) = (if K.adj c x then
        K.cell d.ε a b c x * K.cell d.ε b a' x c * ((Real.sqrt (K.μ x / K.μ c) : ℝ) : ℂ)
        else 0) * K.transfer d.ε a' p c F := by
      intro x
      by_cases hx : K.adj c x
      · rw [if_pos hx, if_pos hx, transfer, Finset.sum_eq_single c]
        · rw [if_pos (K.adj_symm hx), transfer_congr K d.ε p a' c _
            (fun l => ((Real.sqrt (K.μ x / K.μ c) : ℝ) : ℂ) * F l) fun q _ => by
              simp [cupIns], transfer_const_mul]
          ring
        · intro y _ hy
          rw [transfer_congr K d.ε p a' y _ (fun _ => (0 : ℂ) * 0) fun q _ => by
              simp [cupIns, Ne.symm hy], transfer_const_mul K d.ε 0 p a' y fun _ => 0]
          simp
        · simp
      · rw [if_neg hx, if_neg hx, zero_mul]
    simp only [transfer] at h1 ⊢
    rw [Finset.sum_congr rfl fun x _ => h1 x, ← Finset.sum_mul, d.sum_cell_cell hab hba hc]
    by_cases h : a = a'
    · subst h
      simp [cupIns]
    · simp [cupIns, h]
  | i + 1, a, c, [], F, h, _, _ => by simp at h
  | i + 1, a, c, b :: p, F, h, hp, hc => by
    simp only [List.length_cons] at h
    simp only [List.isChain_cons_cons] at hp
    obtain ⟨hab, hbp⟩ := hp
    have h1 : ∀ x, (if K.adj c x then
        K.cell d.ε a b c x * K.transfer d.ε b p x (fun l => K.cupIns (i + 1) F (c :: l))
        else 0) = K.cupIns i (fun l => if K.adj c x then
          K.cell d.ε a b c x * (match l with
            | [] => 0
            | e :: r => K.transfer d.ε e r x fun q => F (c :: q)) else 0) (b :: p) := by
      intro x
      have hlin : ∀ (i : ℕ) (r : ℂ) (G : List K.V → ℂ) (l : List K.V),
          K.cupIns i (fun q => r * G q) l = r * K.cupIns i G l := by
        intro i
        induction i with
        | zero =>
          intro r G l
          match l with
          | [] => simp [cupIns]
          | [_] => simp [cupIns]
          | [_, _] => simp [cupIns]
          | _ :: _ :: _ :: _ => simp only [cupIns]; split_ifs <;> ring
        | succ i ih =>
          intro r G l
          match l with
          | [] => simp [cupIns]
          | _ :: _ => simp only [cupIns]; exact ih r _ _
      by_cases hx : K.adj c x
      · simp only [if_pos hx]
        rw [hlin]
        by_cases hcell : K.cell d.ε a b c x = 0
        · rw [hcell, zero_mul, zero_mul]
        · have hbx : K.adj b x := by
            by_contra hn
            exact hcell (cell_eq_zero hab hx fun h => hn h.2)
          rw [show (fun l => K.cupIns (i + 1) F (c :: l)) = K.cupIns i (fun l => F (c :: l))
            from rfl, transfer_cupIns i b x p (fun l => F (c :: l)) (by omega) hbp hbx]
      · simp only [if_neg hx]
        have := hlin i 0 (fun _ => 0) (b :: p)
        simpa using this.symm
    have hadd : ∀ (i : ℕ) (G : K.V → List K.V → ℂ) (l : List K.V),
        ∑ x, K.cupIns i (G x) l = K.cupIns i (fun q => ∑ x, G x q) l := by
      intro i
      induction i with
      | zero =>
        intro G l
        match l with
        | [] => simp [cupIns]
        | [_] => simp [cupIns]
        | [_, _] => simp [cupIns]
        | _ :: _ :: _ :: _ => simp only [cupIns]; split_ifs <;> simp [Finset.mul_sum]
      | succ i ih =>
        intro G l
        match l with
        | [] => simp [cupIns]
        | _ :: _ => simp only [cupIns]; exact ih _ _
    simp only [transfer] at h1 ⊢
    rw [Finset.sum_congr rfl fun x _ => h1 x, hadd]
    exact cupIns_congr K i (m := p.length - 2) (by omega) (by omega) hbp fun r _ _ => by
      simp only [transfer]

/-- **Inserting a cup keeps flatness.** -/
theorem isFlatFun_cupIns {m i : ℕ} (hi : i ≤ m) {F : List K.V → ℂ}
    (hF : K.IsFlatFun d.ε m F) : K.IsFlatFun d.ε (m + 2) (K.cupIns i F) := by
  intro a c p hp hw hc
  rw [d.transfer_cupIns i a c p F (by omega) hw hc]
  exact cupIns_congr K i hp hi hw fun r hr hw' => hF a c r hr hw' hc

end EpsilonData

end StringGraph

end Subfactor
