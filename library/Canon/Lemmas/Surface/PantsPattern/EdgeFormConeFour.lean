/-
The radical of the edge form on the cone of a pants pattern modulo four times a number.
-/
import Canon.Lemmas.Surface.PantsPattern.EdgeFormCone

/-!
# The radical of the edge form on the cone modulo `4 * m`

Let `Q` be a pants pattern and `g` a vector of its cone.  The edge form of a vector of the cone
with `g` depends on `g` through its key only.  If `4 * m` divides the edge form of every vector
of the triangular cone with `g`, then `2 * m` divides every entry of the key of `g`, the key of
`g` is `m` times the key of a vector `g₁` of the cone, and `4` divides the edge form of every
vector of the triangular cone with `g₁`.

## Main results

* `Surface.PantsPattern.edgeForm_eq_of_coneKey_eq`: the edge form of a vector of the cone with
  two vectors of the cone with the same key.
* `Surface.PantsPattern.two_mul_dvd_coneKey_of_forall_dvd_edgeForm`: the entries of the key of
  a vector in the radical modulo `4 * m` are multiples of `2 * m`.
* `Surface.PantsPattern.exists_mem_coneVectors_coneKey_nsmul_eq_of_four_mul`: the radical
  modulo `4 * m` is `m` times the radical modulo `4`, in keys.
-/

open Sum

namespace Surface

namespace PantsPattern

variable {P Γ : Type*} (Q : PantsPattern P Γ)

/-! ### The edge form through the key -/

section Key

variable [Fintype P] {a g g' : Γ ⊕ P × Fin 3 × Bool → ℤ}

/-- **The edge form on the cone through the key.**  The edge form of a vector `a` of the cone,
with corner numbers `xa`, and a vector `g` of the cone is given by the numbers of `a` and of
`g` on the curves, the corner numbers of the free triangles of `a`, and the entries of the key
of `g` at the two ports of every curve. -/
theorem edgeForm_eq_sum_coneKey [Fintype Γ] {xa : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}
    (hxa : ∀ f j, a (Q.side f j) = xa f j + xa f (j + 1)) (hca : ∀ p j, xa (p, inr j) 1 = 0)
    (hg : g ∈ Q.coneVectors) {fp tp : Γ → P × Fin 3}
    (hfp : ∀ c, Q.colour (fp c).1 = false ∧ Q.curve (fp c).1 (fp c).2 = c)
    (htp : ∀ c, Q.colour (tp c).1 = true ∧ Q.curve (tp c).1 (tp c).2 = c) :
    edgeForm Q.side a g =
      ∑ q : P × Fin 3,
          (2 * (xa (q.1, inl (Q.colour q.1)) q.2 : ℤ) * Q.coneKey g (inl (Q.curve q.1 q.2)) +
            (a (inl (Q.curve q.1 q.2)) * Q.coneKey g (inl (Q.curve q.1 (q.2 + 1))) -
              a (inl (Q.curve q.1 (q.2 + 1))) * Q.coneKey g (inl (Q.curve q.1 q.2)))) -
        ∑ c, a (inl c) * Q.coneKey g (inr (fp c, tp c)) := by
  classical
  obtain ⟨x, hx, hcone⟩ := hg
  have key : ∑ c, a (inl c) * Q.coneKey g (inr (fp c, tp c)) =
      ∑ q : P × Fin 3, 2 * (a (inl (Q.curve q.1 q.2)) * x (q.1, inl (Q.colour q.1)) q.2) := by
    rw [Q.sum_port_eq
      (fun q => 2 * (a (inl (Q.curve q.1 q.2)) * (x (q.1, inl (Q.colour q.1)) q.2 : ℤ))) hfp htp]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [coneKey]
    rw [if_pos ⟨(hfp c).1, (htp c).1, (hfp c).2.trans (htp c).2.symm⟩, Q.cornerTwice_eq hx,
      Q.cornerTwice_eq hx, (hfp c).1, (htp c).1, (hfp c).2, (htp c).2]
    ring
  rw [key, ← Finset.sum_sub_distrib,
    Q.edgeForm_side_eq_of_cone (x := fun f j => (xa f j : ℤ)) (x' := fun f j => (x f j : ℤ))
      hxa hx (fun p j => by simp [hca]) (fun p j => by simp [hcone]), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [coneKey]
  ring

/-- **The edge form on the cone depends on the key only.**  The edge forms of a vector of the
cone with two vectors of the cone with the same key agree. -/
theorem edgeForm_eq_of_coneKey_eq [Finite Γ] (ha : a ∈ Q.coneVectors) (hg : g ∈ Q.coneVectors)
    (hg' : g' ∈ Q.coneVectors) (h : Q.coneKey g = Q.coneKey g') :
    edgeForm Q.side a g = edgeForm Q.side a g' := by
  have := Fintype.ofFinite Γ
  obtain ⟨xa, hxa, hca⟩ := ha
  have hport : ∀ (b : Bool) (c : Γ), ∃ q : P × Fin 3, Q.colour q.1 = b ∧ Q.curve q.1 q.2 = c :=
    fun b c => by
      obtain ⟨p, j, h1, h2⟩ := Q.exists_curve_eq c b
      exact ⟨(p, j), h1, h2⟩
  choose port hport using hport
  rw [Q.edgeForm_eq_sum_coneKey hxa hca hg (hport false) (hport true),
    Q.edgeForm_eq_sum_coneKey hxa hca hg' (hport false) (hport true), h]

end Key

/-! ### The radical modulo `4 * m` -/

section Radical

variable [Fintype P] {m : ℕ} {g : Γ ⊕ P × Fin 3 × Bool → ℤ}

/-- If `4 * m` divides the edge form of every vector of the triangular cone with the vector `g`
of the cone, then `2 * m` divides the number of `g` on every curve. -/
theorem two_mul_dvd_inl_of_forall_dvd_edgeForm [Finite Γ] (hg : g ∈ Q.coneVectors)
    (h : ∀ k' ∈ Q.triangularConeVectors, ((4 * m : ℕ) : ℤ) ∣ edgeForm Q.side k' g) (c : Γ) :
    ((2 * m : ℕ) : ℤ) ∣ g (inl c) := by
  have := Fintype.ofFinite Γ
  obtain ⟨t, ht⟩ := Q.dvd_two_mul_inl_of_forall_dvd_edgeForm hg h c
  refine ⟨t, ?_⟩
  push_cast at ht ⊢
  linarith

/-- **The radical of the edge form on the cone modulo `4 * m`.**  If `4 * m` divides the edge
form of every vector of the triangular cone with the vector `g` of the cone, then `2 * m`
divides every entry of the key of `g`: the numbers on the curves, and twice the twists. -/
theorem two_mul_dvd_coneKey_of_forall_dvd_edgeForm [Finite Γ] (hg : g ∈ Q.coneVectors)
    (h : ∀ k' ∈ Q.triangularConeVectors, ((4 * m : ℕ) : ℤ) ∣ edgeForm Q.side k' g)
    (i : Γ ⊕ (P × Fin 3) × (P × Fin 3)) : ((2 * m : ℕ) : ℤ) ∣ Q.coneKey g i := by
  classical
  have := Fintype.ofFinite Γ
  have hn : ∀ c, ((2 * m : ℕ) : ℤ) ∣ g (inl c) := fun c =>
    Q.two_mul_dvd_inl_of_forall_dvd_edgeForm hg h c
  rcases i with c | ⟨q, q'⟩
  · exact hn c
  simp only [coneKey]
  split_ifs with hv
  swap
  · exact dvd_zero _
  obtain ⟨hq, hq', hc⟩ := hv
  obtain ⟨x, hx, hcone⟩ := hg
  let n : Γ → ℕ := fun c => if c = Q.curve q.1 q.2 then 2 else 0
  let τ : P → Fin 3 → ℕ := fun _ _ => 1
  have hn2 : ∀ c, n c = 0 ∨ n c = 2 := fun c => by
    by_cases hcc : c = Q.curve q.1 q.2
    · right
      simp [n, hcc]
    · left
      simp [n, hcc]
  have hpar : ∀ p, Even (n (Q.curve p 0) + n (Q.curve p 1) + n (Q.curve p 2)) := fun p => by
    rw [Nat.even_iff]
    rcases hn2 (Q.curve p 0) with h0 | h0 <;> rcases hn2 (Q.curve p 1) with h1 | h1 <;>
      rcases hn2 (Q.curve p 2) with h2 | h2 <;> omega
  have hle : ∀ p i, n (Q.curve p (i + 1)) ≤ 2 * τ p i + n (Q.curve p i) + n (Q.curve p (i - 1)) :=
    fun p i => by
      rcases hn2 (Q.curve p (i + 1)) with h0 | h0 <;> simp only [τ] <;> omega
  have h1 := Q.dvd_edgeForm_of_mem_coneVectors h (Q.coneEdge_mem_coneVectors hpar hle)
  rw [Q.edgeForm_coneEdge hpar hle hx hcone] at h1
  -- the terms with a number of `g` on a curve are divisible by `4 * m`
  have hd : ∀ (z : ℤ) (c : Γ), ((4 * m : ℕ) : ℤ) ∣ 2 * (z * g (inl c)) := fun z c => by
    obtain ⟨t, ht⟩ := hn c
    refine ⟨z * t, ?_⟩
    rw [ht]
    push_cast
    ring
  have hd' : ∀ c c' : Γ, ((4 * m : ℕ) : ℤ) ∣ (n c : ℤ) * g (inl c') := fun c c' => by
    rcases hn2 c with h0 | h0
    · rw [h0]
      simp
    · have h1 := hd 1 c'
      rw [one_mul] at h1
      rw [h0]
      exact_mod_cast h1
  have h2 : ((4 * m : ℕ) : ℤ) ∣ ∑ y : P × Fin 3,
      (2 * ((τ y.1 y.2 : ℤ) * g (inl (Q.curve y.1 y.2))) +
        ((n (Q.curve y.1 y.2) : ℤ) * g (inl (Q.curve y.1 (y.2 + 1))) -
          n (Q.curve y.1 (y.2 + 1)) * g (inl (Q.curve y.1 y.2)))) :=
    Finset.dvd_sum fun y _ => dvd_add (hd _ _) (dvd_sub (hd' _ _) (hd' _ _))
  have h3 : ((4 * m : ℕ) : ℤ) ∣ ∑ y : P × Fin 3,
      2 * ((n (Q.curve y.1 y.2) : ℤ) * x (y.1, inl (Q.colour y.1)) y.2) := by
    have e : ∑ y : P × Fin 3,
        2 * ((n (Q.curve y.1 y.2) : ℤ) * x (y.1, inl (Q.colour y.1)) y.2) =
        ∑ y : P × Fin 3,
          (2 * ((τ y.1 y.2 : ℤ) * g (inl (Q.curve y.1 y.2))) +
            ((n (Q.curve y.1 y.2) : ℤ) * g (inl (Q.curve y.1 (y.2 + 1))) -
              n (Q.curve y.1 (y.2 + 1)) * g (inl (Q.curve y.1 y.2)))) -
        ∑ y : P × Fin 3,
          (2 * ((τ y.1 y.2 : ℤ) * g (inl (Q.curve y.1 y.2)) -
              n (Q.curve y.1 y.2) * x (y.1, inl (Q.colour y.1)) y.2) +
            ((n (Q.curve y.1 y.2) : ℤ) * g (inl (Q.curve y.1 (y.2 + 1))) -
              n (Q.curve y.1 (y.2 + 1)) * g (inl (Q.curve y.1 y.2)))) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [e]
    exact dvd_sub h2 h1
  have h4 : ∑ y : P × Fin 3, 2 * ((n (Q.curve y.1 y.2) : ℤ) * x (y.1, inl (Q.colour y.1)) y.2) =
      2 * (2 * (x (q.1, inl false) q.2 + x (q'.1, inl true) q'.2 : ℤ)) := by
    have h5 := Q.sum_ite_curve_eq (fun y => 4 * (x (y.1, inl (Q.colour y.1)) y.2 : ℤ)) hq hq'
      rfl hc.symm
    simp only [hq, hq'] at h5
    have h6 : ∑ y : P × Fin 3,
        2 * ((n (Q.curve y.1 y.2) : ℤ) * x (y.1, inl (Q.colour y.1)) y.2) =
        ∑ y : P × Fin 3, if Q.curve y.1 y.2 = Q.curve q.1 q.2 then
          4 * (x (y.1, inl (Q.colour y.1)) y.2 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : Q.curve y.1 y.2 = Q.curve q.1 q.2
      · rw [if_pos hy]
        simp only [n, if_pos hy]
        push_cast
        ring
      · rw [if_neg hy]
        simp only [n, if_neg hy]
        simp
    rw [h6, h5]
    ring
  rw [h4] at h3
  rw [Q.cornerTwice_eq hx, Q.cornerTwice_eq hx]
  obtain ⟨t, ht⟩ := h3
  refine ⟨t, ?_⟩
  push_cast at ht ⊢
  linarith

end Radical

/-! ### Division of the key -/

section Quotient

variable {m : ℕ} {g : Γ ⊕ P × Fin 3 × Bool → ℤ}

/-- **A vector of the cone whose key is divisible by twice a number.**  If `2 * m` divides
every entry of the key of the vector `g` of the cone, for a positive number `m`, then the key
of `g` is `m` times the key of a vector of the cone. -/
theorem exists_mem_coneVectors_coneKey_nsmul_eq_of_two_mul_dvd (hm : 0 < m)
    (hg : g ∈ Q.coneVectors) (h : ∀ i, ((2 * m : ℕ) : ℤ) ∣ Q.coneKey g i) :
    ∃ g₁ ∈ Q.coneVectors, Q.coneKey (m • g₁) = Q.coneKey g := by
  classical
  obtain ⟨x, hx, hcone⟩ := hg
  -- the numbers on the curves: even multiples of `m`
  have hn : ∀ c, ∃ a : ℕ, g (inl c) = ((m * (2 * a) : ℕ) : ℤ) := by
    intro c
    obtain ⟨p, j, -, rfl⟩ := Q.exists_curve_eq c false
    have h1 : g (inl (Q.curve p j)) = x (p, inr j) 1 + x (p, inr j) 2 := hx (p, inr j) 1
    have h2 : ((2 * m : ℕ) : ℤ) ∣ g (inl (Q.curve p j)) := h (inl _)
    rw [h1, ← Nat.cast_add, Int.natCast_dvd_natCast] at h2
    obtain ⟨a, ha⟩ := h2
    refine ⟨a, ?_⟩
    rw [h1, ← Nat.cast_add, ha]
    congr 1
    ring
  choose a ha using hn
  obtain ⟨n₁, hn₁a⟩ : ∃ n₁ : Γ → ℕ, ∀ c, n₁ c = 2 * a c := ⟨fun c => 2 * a c, fun _ => rfl⟩
  have hn₁ : ∀ c, g (inl c) = ((m * n₁ c : ℕ) : ℤ) := fun c => by
    rw [hn₁a]
    exact ha c
  have hport : ∀ c, ∃ q : P × Fin 3, Q.colour q.1 = false ∧ Q.curve q.1 q.2 = c := fun c => by
    obtain ⟨p, j, h1, h2⟩ := Q.exists_curve_eq c false
    exact ⟨(p, j), h1, h2⟩
  choose fp hfp using hport
  -- the corner numbers of the other triangle, from those of the free triangle
  have hrel : ∀ p i, 2 * x (p, inl (!Q.colour p)) (-i) + m * n₁ (Q.curve p (i + 1)) =
      2 * x (p, inl (Q.colour p)) i + m * n₁ (Q.curve p i) + m * n₁ (Q.curve p (i - 1)) := by
    intro p i
    have := two_mul_cornerNumber_not_colour hx hcone p i
    rw [hn₁, hn₁, hn₁] at this
    exact_mod_cast this
  have hpar' : ∀ p i, Even (n₁ (Q.curve p (i + 1)) + n₁ (Q.curve p i) +
      n₁ (Q.curve p (i - 1))) := by
    intro p i
    rw [Nat.even_iff, hn₁a, hn₁a, hn₁a]
    omega
  have hpar : ∀ p, Even (n₁ (Q.curve p 0) + n₁ (Q.curve p 1) + n₁ (Q.curve p 2)) := by
    intro p
    rw [Nat.even_iff, hn₁a, hn₁a, hn₁a]
    omega
  -- the least free corner numbers
  let L : P → Fin 3 → ℕ := fun p j =>
    (n₁ (Q.curve p (j + 1)) - (n₁ (Q.curve p j) + n₁ (Q.curve p (j - 1)))) / 2
  have hL : ∀ p j, m * L p j ≤ x (p, inl (Q.colour p)) j := by
    intro p j
    have h0 := hrel p j
    have h1 : 2 * L p j ≤ n₁ (Q.curve p (j + 1)) - (n₁ (Q.curve p j) + n₁ (Q.curve p (j - 1))) :=
      Nat.mul_div_le _ 2
    have h2 : m * (2 * L p j) ≤ m * n₁ (Q.curve p (j + 1)) -
        (m * n₁ (Q.curve p j) + m * n₁ (Q.curve p (j - 1))) := by
      rw [← mul_add, ← Nat.mul_sub]
      exact Nat.mul_le_mul_left m h1
    rw [Nat.mul_left_comm] at h2
    omega
  -- the twists
  let T : P → Fin 3 → ℕ := fun p j =>
    x ((fp (Q.curve p j)).1, inl false) (fp (Q.curve p j)).2 + x (p, inl true) j
  have hT : ∀ p j, Q.colour p = true → m ∣ T p j := by
    intro p j hp
    have h1 := h (inr (fp (Q.curve p j), (p, j)))
    simp only [coneKey] at h1
    rw [if_pos ⟨(hfp _).1, hp, (hfp _).2⟩, Q.cornerTwice_eq hx, Q.cornerTwice_eq hx,
      ← mul_add] at h1
    have e : ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) := by push_cast; ring
    rw [e] at h1
    have h2 := (mul_dvd_mul_iff_left (two_ne_zero (α := ℤ))).1 h1
    exact_mod_cast h2
  let τ : P → Fin 3 → ℕ := fun p j =>
    if Q.colour p = false then L p j
    else T p j / m - L (fp (Q.curve p j)).1 (fp (Q.curve p j)).2
  have hLT : ∀ p j, Q.colour p = true →
      m * L (fp (Q.curve p j)).1 (fp (Q.curve p j)).2 ≤
        x ((fp (Q.curve p j)).1, inl false) (fp (Q.curve p j)).2 := by
    intro p j _
    have h1 := hL (fp (Q.curve p j)).1 (fp (Q.curve p j)).2
    rwa [(hfp _).1] at h1
  have hle : ∀ p i, n₁ (Q.curve p (i + 1)) ≤
      2 * τ p i + n₁ (Q.curve p i) + n₁ (Q.curve p (i - 1)) := by
    intro p i
    by_cases hp : Q.colour p = false
    · have h1 := Nat.even_iff.1 (hpar' p i)
      simp only [τ, if_pos hp, L]
      omega
    · have hp' : Q.colour p = true := by simpa using hp
      obtain ⟨t, ht⟩ := hT p i hp'
      have h1 := hLT p i hp'
      have h2 := hrel p i
      rw [hp'] at h2
      have h3 : T p i / m = t := by rw [ht, Nat.mul_div_cancel_left _ hm]
      simp only [τ, if_neg hp, h3]
      refine Nat.le_of_mul_le_mul_left ?_ hm
      rw [mul_add, mul_add, Nat.mul_left_comm m 2, Nat.mul_sub]
      simp only [T] at ht
      omega
  refine ⟨Q.coneEdge n₁ τ, Q.coneEdge_mem_coneVectors hpar hle, ?_⟩
  funext i
  rcases i with c | ⟨q, q'⟩
  · change (m • Q.coneEdge n₁ τ) (inl c) = g (inl c)
    rw [Pi.smul_apply, coneEdge_inl, hn₁, nsmul_eq_mul]
    push_cast
    rfl
  · simp only [coneKey]
    by_cases hv : Q.colour q.1 = false ∧ Q.colour q'.1 = true ∧
        Q.curve q.1 q.2 = Q.curve q'.1 q'.2
    · rw [if_pos hv, if_pos hv]
      obtain ⟨hq, hq', hc⟩ := hv
      have e1 : Q.cornerTwice (Q.coneEdge n₁ τ) (q.1, inl false) q.2 = 2 * τ q.1 q.2 := by
        have := Q.cornerTwice_coneEdge (n := n₁) (τ := τ) q.1 q.2
        rwa [hq] at this
      have e2 : Q.cornerTwice (Q.coneEdge n₁ τ) (q'.1, inl true) q'.2 = 2 * τ q'.1 q'.2 := by
        have := Q.cornerTwice_coneEdge (n := n₁) (τ := τ) q'.1 q'.2
        rwa [hq'] at this
      have hfq : fp (Q.curve q'.1 q'.2) = q := by
        obtain ⟨h1, h2⟩ := Q.curve_injective ((hfp (Q.curve q'.1 q'.2)).1.trans hq.symm)
          ((hfp (Q.curve q'.1 q'.2)).2.trans hc.symm)
        exact Prod.ext h1 h2
      obtain ⟨t, ht⟩ := hT q'.1 q'.2 hq'
      have h1 := hLT q'.1 q'.2 hq'
      have h3 : T q'.1 q'.2 / m = t := by rw [ht, Nat.mul_div_cancel_left _ hm]
      have e3 : τ q.1 q.2 = L q.1 q.2 := by simp only [τ, if_pos hq]
      have e4 : τ q'.1 q'.2 = t - L q.1 q.2 := by
        have hne : ¬ Q.colour q'.1 = false := by simp [hq']
        simp only [τ, if_neg hne, h3, hfq]
      simp only [T] at ht
      rw [hfq] at ht h1
      have h4 : L q.1 q.2 ≤ t := by
        refine Nat.le_of_mul_le_mul_left ?_ hm
        omega
      rw [cornerTwice_nsmul, cornerTwice_nsmul, e1, e2, e3, e4, Q.cornerTwice_eq hx,
        Q.cornerTwice_eq hx, Nat.cast_sub h4]
      have ht' : (x (q.1, inl false) q.2 : ℤ) + x (q'.1, inl true) q'.2 = m * t := by
        exact_mod_cast ht
      linear_combination (-2 : ℤ) * ht'
    · rw [if_neg hv, if_neg hv]

end Quotient

/-- **The radical of the edge form on the cone of a pants pattern modulo `4 * m`.**  Let `m` be
positive.  If `4 * m` divides the edge form of every vector of the triangular cone with the
vector `g` of the cone, then the key of `g` is `m` times the key of a vector `g₁` of the cone,
and `4` divides the edge form of every vector of the triangular cone with `g₁`. -/
theorem exists_mem_coneVectors_coneKey_nsmul_eq_of_four_mul [Fintype P] [Finite Γ]
    {g : Γ ⊕ P × Fin 3 × Bool → ℤ} (hg : g ∈ Q.coneVectors) {m : ℕ} (hm : 0 < m)
    (h : ∀ k' ∈ Q.triangularConeVectors, ((4 * m : ℕ) : ℤ) ∣ edgeForm Q.side k' g) :
    ∃ g₁ ∈ Q.coneVectors, Q.coneKey (m • g₁) = Q.coneKey g ∧
      ∀ k' ∈ Q.triangularConeVectors, (4 : ℤ) ∣ edgeForm Q.side k' g₁ := by
  obtain ⟨g₁, hg₁, hkey⟩ := Q.exists_mem_coneVectors_coneKey_nsmul_eq_of_two_mul_dvd hm hg
    (Q.two_mul_dvd_coneKey_of_forall_dvd_edgeForm hg h)
  refine ⟨g₁, hg₁, hkey, fun k' hk' => ?_⟩
  have h1 := h k' hk'
  rw [← Q.edgeForm_eq_of_coneKey_eq hk'.1 (Q.nsmul_mem_coneVectors hg₁ m) hg hkey, map_nsmul,
    nsmul_eq_mul] at h1
  have e : ((4 * m : ℕ) : ℤ) = (m : ℤ) * 4 := by push_cast; ring
  rw [e] at h1
  exact (mul_dvd_mul_iff_left (by exact_mod_cast hm.ne')).1 h1

end PantsPattern

end Surface
