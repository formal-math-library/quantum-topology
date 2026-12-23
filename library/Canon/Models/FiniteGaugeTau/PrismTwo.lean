import Canon.Models.FiniteGaugeTau.Support

open Finset

noncomputable section

namespace DijkgraafWitten.Tau

variable {F : Type} [Group F]

/-- The `p`-th face of an `ℕ`-indexed tuple: `p = 0` drops `x₀`, else `x_{p-1} x_p` merge. -/
def natFace (p : ℕ) (x : ℕ → F) (j : ℕ) : F :=
  if j + 1 < p then x j else if j + 1 = p then x j * x (j + 1) else x (j + 1)

/-- The `i`-th prism argument on `ℕ`-indexed tuples: `(G₀ … G_{i-1}, c, H_i, H_{i+1} …)`. -/
def natPrism (i : ℕ) (G H : ℕ → F) (c : F) (j : ℕ) : F :=
  if j < i then G j else if j = i then c else H (j - 1)

/-- The vertical step of the `m`-th prism simplex of the face `δ_q`: `K ∘ succAbove q`. -/
def natStep (K : ℕ → F) (q m : ℕ) : F :=
  if m < q then K m else K (m + 1)

/-- Opposite signs cancel: `(-1)^(b+1) x + (-1)^b x = 0`. -/
theorem neg_one_pow_smul_cancel {A : Type*} [AddCommGroup A] (a b : ℕ) (h : a = b + 1)
    (x y : A) (hxy : x = y) : ((-1 : ℤ) ^ a) • x + ((-1 : ℤ) ^ b) • y = 0 := by
  subst h hxy
  rw [pow_succ, mul_neg_one, neg_smul, neg_add_cancel]

/-- The index set of the terms: `(i, p)` for `T(dy)`, `(q, m)` for the faces, two boundary
terms (`true`: `y(g')`, `false`: `y(g)`). -/
def prismIndex (n : ℕ) : Finset ((ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ Bool)) :=
  (range (n + 2) ×ˢ range (n + 3)).disjSum ((range (n + 2) ×ˢ range (n + 1)).disjSum univ)

/-- The signed term at each index (the boundary terms moved to the left: `-y(g')`, `y(g)`). -/
def prismTerm {A : Type*} [AddCommGroup A] (Y : (ℕ → F) → A) (G H K : ℕ → F) :
    (ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ Bool) → A
  | .inl (i, p) => ((-1 : ℤ) ^ (i + p)) • Y (natFace p (natPrism i G H (K i)))
  | .inr (.inl (q, m)) =>
      ((-1 : ℤ) ^ (q + m)) • Y (natPrism m (natFace q G) (natFace q H) (natStep K q m))
  | .inr (.inr true) => -Y H
  | .inr (.inr false) => Y G

/-- The pairing of cancelling terms (an involution of `prismIndex n`). -/
def prismPair (n : ℕ) : (ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ Bool) → (ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ Bool)
  | .inl (i, p) =>
      if p < i then .inr (.inl (p, i - 1))
      else if p = i then (if i = 0 then .inr (.inr true) else .inl (i - 1, i))
      else if p = i + 1 then (if i = n + 1 then .inr (.inr false) else .inl (i + 1, i + 1))
      else .inr (.inl (p - 1, i))
  | .inr (.inl (q, m)) => if q ≤ m then .inl (m + 1, q) else .inl (m, q + 1)
  | .inr (.inr true) => .inl (0, 0)
  | .inr (.inr false) => .inl (n + 1, n + 2)

/-- Membership in `prismIndex n`, read off. -/
theorem mem_prismIndex (n : ℕ) (x : (ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ Bool)) :
    x ∈ prismIndex n ↔ match x with
      | .inl (i, p) => i < n + 2 ∧ p < n + 3
      | .inr (.inl (q, m)) => q < n + 2 ∧ m < n + 1
      | .inr (.inr _) => True := by
  rcases x with ⟨i, p⟩ | ⟨q, m⟩ | b <;>
    simp only [prismIndex, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, Finset.mem_product,
      Finset.mem_range, Finset.mem_univ]

/-- `prismPair` maps `prismIndex n` into itself. -/
theorem prismPair_mem (n : ℕ) (x) (hx : x ∈ prismIndex n) : prismPair n x ∈ prismIndex n := by
  rw [mem_prismIndex] at hx
  rcases x with ⟨i, p⟩ | ⟨q, m⟩ | b
  · simp only [prismPair]
    split_ifs <;> simp only [mem_prismIndex] <;> omega
  · simp only [prismPair]
    split_ifs <;> simp only [mem_prismIndex] <;> omega
  · cases b <;> simp only [prismPair, mem_prismIndex] <;> omega

/-- `prismPair` on a term of `T(dy)`, unfolded. -/
theorem prismPair_inl (n i p : ℕ) : prismPair n (.inl (i, p)) =
    if p < i then .inr (.inl (p, i - 1))
    else if p = i then (if i = 0 then .inr (.inr true) else .inl (i - 1, i))
    else if p = i + 1 then (if i = n + 1 then .inr (.inr false) else .inl (i + 1, i + 1))
    else .inr (.inl (p - 1, i)) := rfl

/-- `prismPair` on a face term, unfolded. -/
theorem prismPair_face (n q m : ℕ) : prismPair n (.inr (.inl (q, m))) =
    if q ≤ m then .inl (m + 1, q) else .inl (m, q + 1) := rfl

/-- `prismPair` is an involution on `prismIndex n`. -/
theorem prismPair_prismPair (n : ℕ) (x) (hx : x ∈ prismIndex n) :
    prismPair n (prismPair n x) = x := by
  rw [mem_prismIndex] at hx
  rcases x with ⟨i, p⟩ | ⟨q, m⟩ | b
  · rw [prismPair_inl]
    by_cases h₁ : p < i
    · rw [if_pos h₁, prismPair_face, if_pos (by omega), Nat.sub_add_cancel (by omega)]
    rw [if_neg h₁]
    by_cases h₂ : p = i
    · subst h₂
      rw [if_pos rfl]
      by_cases h₀ : p = 0
      · subst h₀
        rw [if_pos rfl]
        rfl
      rw [if_neg h₀, prismPair_inl, if_neg (by omega), if_neg (by omega), if_pos (by omega),
        if_neg (by omega), Nat.sub_add_cancel (by omega)]
    rw [if_neg h₂]
    by_cases h₃ : p = i + 1
    · subst h₃
      rw [if_pos rfl]
      by_cases h₀ : i = n + 1
      · subst h₀
        rw [if_pos rfl]
        rfl
      rw [if_neg h₀, prismPair_inl, if_neg (by omega), if_pos rfl, if_neg (by omega),
        Nat.add_sub_cancel]
    rw [if_neg h₃, prismPair_face, if_neg (by omega), Nat.sub_add_cancel (by omega)]
  · rw [prismPair_face]
    by_cases h : q ≤ m
    · rw [if_pos h, prismPair_inl, if_pos (by omega), Nat.add_sub_cancel]
    · rw [if_neg h, prismPair_inl, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        Nat.add_sub_cancel]
  · cases b
    · change prismPair n (.inl (n + 1, n + 2)) = _
      rw [prismPair_inl, if_neg (by omega), if_neg (by omega), if_pos rfl, if_pos rfl]
    · change prismPair n (.inl (0, 0)) = _
      rw [prismPair_inl, if_neg (by omega), if_pos rfl, if_pos rfl]

/-- `prismPair` has no fixed point. -/
theorem prismPair_ne (n : ℕ) (x) : prismPair n x ≠ x := by
  rcases x with ⟨i, p⟩ | ⟨q, m⟩ | b
  · simp only [prismPair]
    split_ifs <;> simp only [ne_eq, Sum.inl.injEq, reduceCtorEq, Prod.mk.injEq,
      not_false_eq_true] <;> omega
  · simp only [prismPair]
    split_ifs <;> simp only [ne_eq, reduceCtorEq, not_false_eq_true]
  · cases b <;> simp only [prismPair, ne_eq, reduceCtorEq, not_false_eq_true]

/-- `δ_p` of the `i`-th prism simplex is the `(i-1)`-th prism simplex of `δ_p` (`p < i`). -/
theorem natFace_natPrism_lt (p i : ℕ) (h : p < i) (G H : ℕ → F) (c : F) :
    natFace p (natPrism i G H c) = natPrism (i - 1) (natFace p G) (natFace p H) c := by
  funext j
  simp only [natFace, natPrism]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- `δ_p` of the `i`-th prism simplex is the `i`-th prism simplex of `δ_{p-1}` (`i + 1 < p`). -/
theorem natFace_natPrism_gt (p i : ℕ) (h : i + 1 < p) (G H : ℕ → F) (c : F) :
    natFace p (natPrism i G H c) = natPrism i (natFace (p - 1) G) (natFace (p - 1) H) c := by
  funext j
  simp only [natFace, natPrism]
  split_ifs <;> first | rfl | omega | (congr 1; omega) | (congr 2; omega)

/-- `δ_{i+1}` of the `(i+1)`-th and of the `i`-th prism simplex agree, by the square at `i`. -/
theorem natFace_natPrism_succ (i : ℕ) (G H K : ℕ → F) (hL : G i * K (i + 1) = K i * H i) :
    natFace (i + 1) (natPrism (i + 1) G H (K (i + 1))) =
      natFace (i + 1) (natPrism i G H (K i)) := by
  funext j
  simp only [natFace, natPrism]
  split_ifs <;> first | rfl | omega | (congr 1; omega) |
    (rw [show j = i by omega, Nat.add_sub_cancel]; exact hL)

/-- `δ_0` of the `0`-th prism simplex is the top `H`. -/
theorem natFace_zero_natPrism_zero (G H : ℕ → F) (c : F) :
    natFace 0 (natPrism 0 G H c) = H := by
  funext j
  simp only [natFace, natPrism]
  split_ifs <;> first | rfl | omega | contradiction

/-- `δ_{n+2}` of the `(n+1)`-th prism simplex is the bottom `G` (below `n + 1`). -/
theorem natFace_last_natPrism_last (n : ℕ) (G H : ℕ → F) (c : F) (j : ℕ) (hj : j < n + 1) :
    natFace (n + 2) (natPrism (n + 1) G H c) j = G j := by
  simp only [natFace, natPrism]
  split_ifs <;> first | rfl | omega

section Cancel

variable {A : Type*} [AddCommGroup A] (n : ℕ) (Y : (ℕ → F) → A)
  (hY : ∀ x x' : ℕ → F, (∀ j < n + 1, x j = x' j) → Y x = Y x') (G H K : ℕ → F)
  (hL : ∀ j < n + 1, G j * K (j + 1) = K j * H j)

include hY hL in
/-- A term `(i, p)` of `T(dy)` cancels against its partner. -/
theorem prismTerm_inl_add (i p : ℕ) (hi : i < n + 2) (hp : p < n + 3) :
    prismTerm Y G H K (.inl (i, p)) + prismTerm Y G H K (prismPair n (.inl (i, p))) = 0 := by
  rw [prismPair_inl]
  by_cases h₁ : p < i
  · rw [if_pos h₁]
    refine neg_one_pow_smul_cancel _ (p + (i - 1)) (by omega) _ _ ?_
    rw [natFace_natPrism_lt p i h₁, natStep, if_neg (by omega), Nat.sub_add_cancel (by omega)]
  rw [if_neg h₁]
  by_cases h₂ : p = i
  · subst h₂
    rw [if_pos rfl]
    by_cases h₀ : p = 0
    · subst h₀
      rw [if_pos rfl]
      change ((-1 : ℤ) ^ (0 + 0)) • Y (natFace 0 (natPrism 0 G H (K 0))) + -Y H = 0
      rw [natFace_zero_natPrism_zero, pow_zero, one_smul, add_neg_cancel]
    rw [if_neg h₀]
    obtain ⟨i, rfl⟩ : ∃ i, p = i + 1 := ⟨p - 1, by omega⟩
    change ((-1 : ℤ) ^ (i + 1 + (i + 1))) • Y (natFace (i + 1) (natPrism (i + 1) G H (K (i + 1))))
      + ((-1 : ℤ) ^ (i + 1 - 1 + (i + 1))) •
        Y (natFace (i + 1) (natPrism (i + 1 - 1) G H (K (i + 1 - 1)))) = 0
    rw [Nat.add_sub_cancel, natFace_natPrism_succ i G H K (hL i (by omega))]
    exact neg_one_pow_smul_cancel _ _ (by omega) _ _ rfl
  rw [if_neg h₂]
  by_cases h₃ : p = i + 1
  · subst h₃
    rw [if_pos rfl]
    by_cases h₀ : i = n + 1
    · subst h₀
      rw [if_pos rfl]
      change ((-1 : ℤ) ^ (n + 1 + (n + 1 + 1))) •
        Y (natFace (n + 1 + 1) (natPrism (n + 1) G H (K (n + 1)))) + Y G = 0
      rw [hY _ G (natFace_last_natPrism_last n G H (K (n + 1))),
        Odd.neg_one_pow ⟨n + 1, by omega⟩, neg_smul, one_smul, neg_add_cancel]
    rw [if_neg h₀]
    change ((-1 : ℤ) ^ (i + (i + 1))) • Y (natFace (i + 1) (natPrism i G H (K i)))
      + ((-1 : ℤ) ^ (i + 1 + (i + 1))) •
        Y (natFace (i + 1) (natPrism (i + 1) G H (K (i + 1)))) = 0
    rw [natFace_natPrism_succ i G H K (hL i (by omega)), add_comm]
    exact neg_one_pow_smul_cancel _ _ (by omega) _ _ rfl
  rw [if_neg h₃]
  refine neg_one_pow_smul_cancel _ (p - 1 + i) (by omega) _ _ ?_
  rw [natFace_natPrism_gt p i (by omega), natStep, if_pos (by omega)]

include hY hL in
/-- Every term cancels against its partner under `prismPair`. -/
theorem prismTerm_add_pair (x) (hx : x ∈ prismIndex n) :
    prismTerm Y G H K x + prismTerm Y G H K (prismPair n x) = 0 := by
  have hx' := hx
  rw [mem_prismIndex] at hx'
  rcases x with ⟨i, p⟩ | x
  · exact prismTerm_inl_add n Y hY G H K hL i p hx'.1 hx'.2
  obtain ⟨i, p, hy⟩ : ∃ i p, prismPair n (.inr x) = .inl (i, p) := by
    rcases x with ⟨q, m⟩ | b
    · rw [prismPair_face]
      split_ifs
      · exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩
    · cases b
      · exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩
  have hm := prismPair_mem n _ hx
  rw [hy, mem_prismIndex] at hm
  have hc := prismTerm_inl_add n Y hY G H K hL i p hm.1 hm.2
  rw [← hy, prismPair_prismPair n _ hx] at hc
  rw [add_comm]
  exact hc

include hY hL in
/-- The 2-term prism identity on `ℕ`-indexed tuples:
`Σᵢ Σ_p (-1)^(i+p) y(δ_p Pᵢ) + Σ_q Σ_m (-1)^(q+m) y(P_m(δ_q)) = y(H) − y(G)`. -/
theorem natPrism_identity :
    ∑ i ∈ range (n + 2), ∑ p ∈ range (n + 3),
        ((-1 : ℤ) ^ (i + p)) • Y (natFace p (natPrism i G H (K i))) +
      ∑ q ∈ range (n + 2), ∑ m ∈ range (n + 1),
        ((-1 : ℤ) ^ (q + m)) • Y (natPrism m (natFace q G) (natFace q H) (natStep K q m)) =
      Y H - Y G := by
  have h0 : ∑ x ∈ prismIndex n, prismTerm Y G H K x = 0 :=
    Finset.sum_involution (fun x _ => prismPair n x)
      (fun x hx => prismTerm_add_pair n Y hY G H K hL x hx)
      (fun x _ _ => prismPair_ne n x) (fun x hx => prismPair_mem n x hx)
      (fun x hx => prismPair_prismPair n x hx)
  rw [prismIndex, Finset.sum_disjSum, Finset.sum_disjSum, Finset.sum_product,
    Finset.sum_product, Fintype.sum_bool] at h0
  simp only [prismTerm] at h0
  rw [← sub_eq_zero, ← h0]
  abel

end Cancel

/-- A `Fin` tuple read as an `ℕ`-indexed one (`1` past its end). -/
def natExt {m : ℕ} (x : Fin m → F) (j : ℕ) : F :=
  if h : j < m then x ⟨j, h⟩ else 1

/-- A function of `Fin m` tuples read on `ℕ`-indexed tuples (their first `m` entries). -/
def natRead {A : Type*} {m : ℕ} (y : (Fin m → F) → A) (x : ℕ → F) : A :=
  y fun j => x j

/-- `natExt` at an index of the tuple. -/
theorem natExt_apply {m : ℕ} (x : Fin m → F) (j : Fin m) : natExt x j = x j := by
  rw [natExt, dif_pos j.isLt]

/-- `natRead` undoes `natExt`. -/
theorem natRead_natExt {A : Type*} {m : ℕ} (y : (Fin m → F) → A) (x : Fin m → F) :
    natRead y (natExt x) = y x :=
  congrArg y (funext fun j => natExt_apply x j)

omit [Group F] in
/-- `natRead` reads only the first `m` entries. -/
theorem natRead_congr {A : Type*} {m : ℕ} (y : (Fin m → F) → A) (x x' : ℕ → F)
    (h : ∀ j < m, x j = x' j) : natRead y x = natRead y x' :=
  congrArg y (funext fun j => h j j.isLt)

/-- `faceTuple` is `natFace` on the extension. -/
theorem faceTuple_eq_natFace {m : ℕ} (p : Fin (m + 2)) (g : Fin (m + 1) → F) (j : Fin m) :
    faceTuple p g j = natFace p (natExt g) j := by
  have hj := j.isLt
  unfold faceTuple natFace natExt
  split_ifs <;> first | rfl | omega

/-- `natFace p` at `j < m` reads only the entries below `m + 1`. -/
theorem natFace_congr {m : ℕ} (p : ℕ) (x x' : ℕ → F) (h : ∀ l < m + 1, x l = x' l) (j : ℕ)
    (hj : j < m) : natFace p x j = natFace p x' j := by
  unfold natFace
  rw [h j (by omega), h (j + 1) (by omega)]

omit [Group F] in
/-- `natPrism i` at `j < m + 1` reads `G`, `H` only below `m` (for `i ≤ m`). -/
theorem natPrism_congr {m : ℕ} (i : ℕ) (hi : i ≤ m) (G G' H H' : ℕ → F) (c : F)
    (hG : ∀ l < m, G l = G' l) (hH : ∀ l < m, H l = H' l) (j : ℕ) (hj : j < m + 1) :
    natPrism i G H c j = natPrism i G' H' c j := by
  unfold natPrism
  split_ifs
  · exact hG j (by omega)
  · rfl
  · exact hH (j - 1) (by omega)

/-- `prismArg` is `natPrism` on the extensions. -/
theorem prismArg_eq_natPrism {m : ℕ} (i : Fin (m + 1)) (g g' : Fin m → F) (c : F)
    (j : Fin (m + 1)) : prismArg i (g, g', c) j = natPrism i (natExt g) (natExt g') c j := by
  unfold prismArg
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨l, rfl⟩
  · rw [Fin.insertNth_apply_same, natPrism, if_neg (lt_irrefl _), if_pos rfl]
  rw [Fin.insertNth_apply_succAbove]
  by_cases h : l.castSucc < i
  · rw [if_pos h, Fin.succAbove_of_castSucc_lt _ _ h, natPrism, if_pos (Fin.lt_def.mp h),
      Fin.val_castSucc, natExt_apply]
  · have h' : (i : ℕ) ≤ l := by
      rw [Fin.lt_def, Fin.val_castSucc] at h
      omega
    rw [if_neg h, Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h), natPrism, Fin.val_succ,
      if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel, natExt_apply]

/-- The inhomogeneous differential with trivial coefficients as the alternating face sum. -/
theorem d_eq_sum_faceTuple {m : ℕ} (y : (Fin m → F) → Additive ℂˣ) (x : Fin (m + 1) → F) :
    (inhomogeneousCochains.d (coeff F) m).hom y x =
      ∑ p : Fin (m + 2), ((-1 : ℤ) ^ (p : ℕ)) • y (faceTuple p x) := by
  rw [Fin.sum_univ_succ]
  have h0 : faceTuple 0 x = fun i => x i.succ := by
    funext j
    unfold faceTuple
    rw [if_neg (by simp only [Fin.val_zero]; omega), if_neg (by simp only [Fin.val_zero]; omega)]
  have hs : ∀ j : Fin (m + 1), faceTuple j.succ x = Fin.contractNth j (· * ·) x := by
    intro j
    funext l
    unfold faceTuple Fin.contractNth
    simp only [Fin.val_succ]
    split_ifs <;> first | rfl | omega
  simp only [h0, hs, Fin.val_zero, pow_zero, one_smul, Fin.val_succ]
  rfl

/-- The ladder, read on the extensions. -/
theorem ladder_natExt {n : ℕ} {g g' : Fin (n + 1) → F} {k : Fin (n + 2) → F}
    (hk : Ladder g g' k) :
    ∀ j < n + 1, natExt g j * natExt k (j + 1) = natExt k j * natExt g' j := by
  intro j hj
  have h := hk ⟨j, hj⟩
  unfold natExt
  rw [dif_pos hj, dif_pos (by omega), dif_pos (by omega), dif_pos hj]
  exact h

/-- A term of `T(dy)`, read on `ℕ`-indexed tuples. -/
theorem read_faceTuple_prismArg {A : Type*} {m : ℕ} (y : (Fin m → F) → A) (i : Fin (m + 1))
    (p : Fin (m + 2)) (g g' : Fin m → F) (c : F) :
    y (faceTuple p (prismArg i (g, g', c))) =
      natRead y (natFace p (natPrism i (natExt g) (natExt g') c)) := by
  unfold natRead
  congr 1
  funext j
  rw [faceTuple_eq_natFace]
  refine natFace_congr (m := m) _ _ _ (fun l hl => ?_) _ j.isLt
  have := prismArg_eq_natPrism i g g' c ⟨l, hl⟩
  rw [natExt, dif_pos hl]
  exact this

/-- A term of the face sum, read on `ℕ`-indexed tuples. -/
theorem read_prismArg_faceTuple {A : Type*} {N : ℕ} (y : (Fin (N + 1) → F) → A)
    (q : Fin (N + 2)) (m : Fin (N + 1)) (g g' : Fin (N + 1) → F) (c : F) :
    y (prismArg m (faceTuple q g, faceTuple q g', c)) =
      natRead y (natPrism m (natFace q (natExt g)) (natFace q (natExt g')) c) := by
  unfold natRead
  congr 1
  funext j
  rw [prismArg_eq_natPrism]
  refine natPrism_congr (m := N) _ (Nat.lt_succ_iff.mp m.isLt) _ _ _ _ _ (fun l hl => ?_)
    (fun l hl => ?_) _ j.isLt
  · rw [natExt, dif_pos hl, faceTuple_eq_natFace q g ⟨l, hl⟩]
  · rw [natExt, dif_pos hl, faceTuple_eq_natFace q g' ⟨l, hl⟩]

/-- `k ∘ succAbove q` is `natStep` on the extension. -/
theorem comp_succAbove_eq_natStep {N : ℕ} (k : Fin (N + 2) → F) (q : Fin (N + 2))
    (m : Fin (N + 1)) : (k ∘ q.succAbove) m = natStep (natExt k) q m := by
  rw [Function.comp_apply, natStep]
  by_cases h : m.castSucc < q
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, if_pos (by rwa [Fin.lt_def] at h)]
    exact (natExt_apply k m.castSucc).symm
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h),
      if_neg (by rwa [Fin.lt_def, Fin.val_castSucc] at h)]
    exact (natExt_apply k m.succ).symm

/-- `a • Σₚ f p = Σₚ a • f p` over `Fin m`. -/
theorem zsmul_fin_sum {A : Type*} [AddCommGroup A] {m : ℕ} (a : ℤ) (f : Fin m → A) :
    a • ∑ p, f p = ∑ p, a • f p :=
  Finset.smul_sum

/-- The 2-term prism identity `T(dy) + Σᵢ (-1)ⁱ (T y)(δᵢ) = y(g') − y(g)` for a
ladder `(g, g', k)`: the `Prop` `PrismTwo F`, for every group `F`. -/
theorem prismTwo : PrismTwo F := by
  intro n y g g' k hk
  have hN := natPrism_identity n (natRead y) (natRead_congr y) (natExt g) (natExt g')
    (natExt k) (ladder_natExt hk)
  rw [natRead_natExt, natRead_natExt] at hN
  rw [← hN]
  simp only [Finset.sum_range]
  congr 1
  · unfold prismSum
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [d_eq_sum_faceTuple, zsmul_fin_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [pow_add, mul_smul, read_faceTuple_prismArg y, natExt_apply]
  · refine Finset.sum_congr rfl fun q _ => ?_
    unfold prismSum
    rw [zsmul_fin_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pow_add, mul_smul, read_prismArg_faceTuple y, comp_succAbove_eq_natStep]

end DijkgraafWitten.Tau
