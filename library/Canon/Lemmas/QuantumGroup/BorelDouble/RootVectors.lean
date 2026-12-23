import Canon.Lemmas.QuantumGroup.BorelDouble.Triangular

/-!
# The root vectors of the double of a quantum Borel subalgebra

The root vectors of `D_q(𝔟)` are defined by splitting off the last simple root.  They satisfy the
same formula for every splitting of a positive root into two, and are the only elements that do so
and start with the generators.

## Main results

* `QuantumGroup.BorelDouble.eq_intervalRootVectorE_iff`,
  `QuantumGroup.BorelDouble.eq_intervalRootVectorF_iff`.
-/

namespace QuantumGroup.BorelDouble

section Fold

variable {A : Type*} [Mul A] {β : A → A → A}

/-- A bracket that keeps commuting elements commuting gives such elements by iteration. -/
theorem commute_foldl (hβ : ∀ x y z, Commute x z → Commute y z → Commute (β x y) z) {z : A} :
    ∀ (l : List A) (a : A), Commute a z → (∀ y ∈ l, Commute y z) → Commute (l.foldl β a) z
  | [], _, ha, _ => ha
  | y :: l, a, ha, hl => commute_foldl hβ l (β a y)
      (hβ a y z ha (hl y List.mem_cons_self)) fun w hw => hl w (List.mem_cons_of_mem y hw)

/-- A bracket that is associative when the outer elements commute may be iterated from the second
element. -/
theorem foldl_bracket (hβ : ∀ x y z, Commute x z → β (β x y) z = β x (β y z)) {r : A} :
    ∀ (l : List A) (b : A), (∀ z ∈ l, Commute r z) → l.foldl β (β r b) = β r (l.foldl β b)
  | [], _, _ => rfl
  | z :: l, b, hl => by
    rw [List.foldl_cons, hβ r b z (hl z List.mem_cons_self), List.foldl_cons,
      foldl_bracket hβ l (β b z) fun w hw => hl w (List.mem_cons_of_mem z hw)]

/-- The nodes after `i` up to `l`. -/
def nodes {n : ℕ} (i l : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun m => i < m ∧ m ≤ l

/-- The members of the list of nodes. -/
theorem mem_nodes {n : ℕ} {i l m : Fin n} : m ∈ nodes i l ↔ i < m ∧ m ≤ l := by
  simp [nodes]

/-- The nodes after `i` up to `l`, cut at `j'`. -/
theorem nodes_eq_append {n : ℕ} {i j j' l : Fin n} (hij : i ≤ j) (hj : (j : ℕ) + 1 = j')
    (hl : j' ≤ l) : nodes i l = nodes i j ++ j' :: nodes j' l := by
  have hs (a b : Fin n) : (nodes a b).Pairwise (· < ·) := (List.pairwise_lt_finRange n).filter _
  rw [Fin.le_def] at hij hl
  refine List.Pairwise.eq_of_mem_iff (hs i l) (List.pairwise_append.2 ⟨hs i j,
    List.pairwise_cons.2 ⟨fun m hm => (mem_nodes.1 hm).1, hs j' l⟩, fun a ha b hb => ?_⟩)
    fun m => ?_
  · have h₁ := (mem_nodes.1 ha).2
    rcases List.mem_cons.1 hb with rfl | hb
    · exact Fin.lt_def.2 (by rw [Fin.le_def] at h₁; omega)
    · have h₂ := (mem_nodes.1 hb).1
      rw [Fin.lt_def] at h₂ ⊢
      rw [Fin.le_def] at h₁
      omega
  · rw [List.mem_append, List.mem_cons]
    simp only [mem_nodes, Fin.lt_def, Fin.le_def, Fin.ext_iff]
    omega

/-- For elements `x m` of which those that are not neighbours commute, the iterated bracket along
an interval is the bracket of those along its two parts. -/
theorem foldl_nodes {n : ℕ} (hβ : ∀ x y z, Commute x z → β (β x y) z = β x (β y z))
    (hβ' : ∀ x y z, Commute x z → Commute y z → Commute (β x y) z) {x : Fin n → A}
    (hx : ∀ a m : Fin n, (a : ℕ) + 1 < m → Commute (x a) (x m)) {i j j' l : Fin n} (hij : i ≤ j)
    (hj : (j : ℕ) + 1 = j') (hl : j' ≤ l) :
    ((nodes i l).map x).foldl β (x i) =
      β (((nodes i j).map x).foldl β (x i)) (((nodes j' l).map x).foldl β (x j')) := by
  rw [nodes_eq_append hij hj hl, List.map_append, List.foldl_append, List.map_cons, List.foldl_cons]
  refine foldl_bracket hβ _ _ fun z hz => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hz
  have hm' := Fin.lt_def.1 (mem_nodes.1 hm).1
  rw [Fin.le_def] at hij
  refine commute_foldl hβ' _ _ (hx i m (by omega)) fun y hy => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
  exact hx a m (by have := Fin.le_def.1 (mem_nodes.1 ha).2; omega)

end Fold

variable {k : Type*} [Field k] {q : kˣ} {n : ℕ}

/-- The `q`-bracket is associative when the outer elements commute. -/
theorem qBracket_qBracket {A : Type*} [Ring A] [Algebra k A] (s c : k) {x y z : A}
    (h : Commute x z) :
    s • (s • (x * y - c • (y * x)) * z - c • (z * s • (x * y - c • (y * x)))) =
      s • (x * s • (y * z - c • (z * y)) - c • (s • (y * z - c • (z * y)) * x)) := by
  have e₁ : y * x * z = y * z * x := by rw [mul_assoc, h.eq, mul_assoc]
  have e₂ : z * (x * y) = x * (z * y) := by rw [← mul_assoc, ← h.eq, mul_assoc]
  simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, e₁, e₂, mul_assoc]
  module

/-- A `q`-bracket commutes with what its entries commute with. -/
theorem commute_qBracket {A : Type*} [Ring A] [Algebra k A] (s c : k) {x y z : A}
    (hx : Commute x z) (hy : Commute y z) : Commute (s • (x * y - c • (y * x))) z :=
  ((hx.mul_left hy).sub_left ((hy.mul_left hx).smul_left c)).smul_left s

/-- Generators of distant nodes commute. -/
theorem commute_generators {a m : Fin n} (h : (a : ℕ) + 1 < m) :
    Commute (E k q n a) (E k q n m) ∧ Commute (F k q n a) (F k q n m) := by
  have h₁ := mk_eq_of_rel (.comm_E (k := k) (q := q) a m (cartan_far (Or.inl h)))
  have h₂ := mk_eq_of_rel (.comm_F (k := k) (q := q) a m (cartan_far (Or.inl h)))
  rw [map_mul, map_mul] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- The root vector on one node. -/
theorem foldl_nodes_self {A : Type*} (β : A → A → A) (x : Fin n → A) (i : Fin n) :
    ((nodes i i).map x).foldl β (x i) = x i := by
  rw [List.eq_nil_iff_forall_not_mem.2 fun m hm => (mem_nodes.1 hm).1.not_ge (mem_nodes.1 hm).2]
  rfl

/-- A family that starts with `x` and satisfies a recursion for every splitting of an interval is
the iterated bracket, if this satisfies the recursion. -/
theorem eq_foldl_nodes_iff {A : Type*} {β : A → A → A} {x : Fin n → A}
    (h : ∀ i j j' l : Fin n, i ≤ j → (j : ℕ) + 1 = j' → j' ≤ l →
      ((nodes i l).map x).foldl β (x i) =
        β (((nodes i j).map x).foldl β (x i)) (((nodes j' l).map x).foldl β (x j')))
    (R : Fin n → Fin n → A) :
    (∀ i j, i ≤ j → R i j = ((nodes i j).map x).foldl β (x i)) ↔
      (∀ i, R i i = x i) ∧ ∀ i j j' l : Fin n, i ≤ j → (j : ℕ) + 1 = j' → j' ≤ l →
        R i l = β (R i j) (R j' l) := by
  constructor
  · intro hR
    refine ⟨fun i => (hR i i le_rfl).trans (foldl_nodes_self β x i), fun i j j' l hij hj hl => ?_⟩
    have hjj : j ≤ j' := Fin.le_def.2 (by omega)
    rw [hR i l (hij.trans (hjj.trans hl)), hR i j hij, hR j' l hl, h i j j' l hij hj hl]
  · rintro ⟨h₀, h₁⟩ i l hil
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.1 hil)
    induction d generalizing l with
    | zero =>
      obtain rfl : l = i := Fin.ext hd
      rw [h₀, foldl_nodes_self]
    | succ d ih =>
      have hl := l.isLt
      have hij : i ≤ (⟨i + d, by omega⟩ : Fin n) := Fin.le_def.2 (Nat.le_add_right _ _)
      rw [h₁ i ⟨i + d, by omega⟩ l l hij hd.symm le_rfl,
        h i ⟨i + d, by omega⟩ l l hij hd.symm le_rfl, ih _ hij rfl, h₀, foldl_nodes_self β x l]

/-- **The root vectors `E_(α)` of the double.**  A family `R i j`, for `i ≤ j`, consists of the root
vectors `E_(α_i + ⋯ + α_j)` of `D_q(𝔟)` exactly when it starts with the generators `E_i` and
satisfies `E_(α + β) = (E_α E_β - q E_β E_α) / (q - q⁻¹)` for every splitting of a positive root
into `α = α_i + ⋯ + α_j` and `β = α_(j + 1) + ⋯ + α_l`. -/
theorem eq_intervalRootVectorE_iff (R : Fin n → Fin n → BorelDouble k q n) :
    (∀ i j, i ≤ j → R i j = intervalRootVectorE q (E k q n) i j) ↔
      (∀ i, R i i = E k q n i) ∧ ∀ i j j' l : Fin n, i ≤ j → (j : ℕ) + 1 = j' → j' ≤ l →
        R i l = ((q : k) - (q⁻¹ : kˣ))⁻¹ • (R i j * R j' l - (q : k) • (R j' l * R i j)) :=
  eq_foldl_nodes_iff (fun _ _ _ _ => foldl_nodes (fun _ _ _ h => qBracket_qBracket _ _ h)
    (fun _ _ _ h h' => commute_qBracket _ _ h h') fun _ _ h => (commute_generators h).1) R

/-- **The root vectors `F_(α)` of the double.**  A family `R i j`, for `i ≤ j`, consists of the root
vectors `F_(α_i + ⋯ + α_j)` of `D_q(𝔟)` exactly when it starts with the generators `F_i` and
satisfies `F_(α + β) = (F_β F_α - q⁻¹ F_α F_β) / (q - q⁻¹)` for every splitting of a positive root
into `α = α_i + ⋯ + α_j` and `β = α_(j + 1) + ⋯ + α_l`. -/
theorem eq_intervalRootVectorF_iff (R : Fin n → Fin n → BorelDouble k q n) :
    (∀ i j, i ≤ j → R i j = intervalRootVectorF q (F k q n) i j) ↔
      (∀ i, R i i = F k q n i) ∧ ∀ i j j' l : Fin n, i ≤ j → (j : ℕ) + 1 = j' → j' ≤ l →
        R i l = ((q : k) - (q⁻¹ : kˣ))⁻¹ •
          (R j' l * R i j - ((q⁻¹ : kˣ) : k) • (R i j * R j' l)) :=
  eq_foldl_nodes_iff (fun _ _ _ _ => foldl_nodes
    (fun _ _ _ h => (qBracket_qBracket _ _ h.symm).symm)
    (fun _ _ _ h h' => commute_qBracket _ _ h' h) fun _ _ h => (commute_generators h).2) R

end QuantumGroup.BorelDouble
