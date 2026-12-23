/-
The edge form of the triangulation of a pants pattern on the cone of the pattern, and its
radical.
-/
import Canon.Lemmas.Skein.ClosedDomain.ConeClass
import Canon.Lemmas.Skein.ClosedDomain.ConeInstance
import Canon.Lemmas.Surface.EdgeForm

/-!
# The edge form on the cone of a pants pattern

Let `Q` be a pants pattern.  The cone of `Q` (`Surface.PantsPattern.coneVectors`) consists of the
edge numbers which are sums of corner numbers vanishing at the corner of every hole triangle at
the start of its loop.  Such edge numbers are given by the numbers `n` on the pants curves and
by the corner numbers of the *free* triangle of every pair of pants, the triangle with the label
of the colour of the pair of pants.

## Main results

* `Surface.PantsPattern.edgeForm_side_eq_of_cone`: the edge form of two vectors of the cone.
* `Surface.PantsPattern.dvd_coneKey_of_forall_dvd_edgeForm`: if an odd number `m` divides the
  edge form of every vector of the triangular cone with a vector `g` of the cone, then `m`
  divides every entry of the key of `g`.
* `Surface.PantsPattern.exists_mem_coneVectors_coneKey_nsmul_eq`: then the key of `g` is `m`
  times the key of a vector of the cone.
* `Surface.PantsPattern.coneDegree_eq_of_coneKey_eq`: vectors of the cone with the same key have
  the same degree.
* `Surface.orderOf_dvd_edgeForm_of_zpow_eq`: the order of `w⁻¹ ^ 2` divides the edge form of
  two vectors whose monomials commute.
-/

open Sum

namespace Surface

/-- **Commuting monomials.**  If the powers of the unit `w` at the edge form of `g`, `k'` and of
`k'`, `g` agree, then the order of `w⁻¹ ^ 2` divides the edge form. -/
theorem orderOf_dvd_edgeForm_of_zpow_eq {F E : Type*} [Fintype F] {R : Type*} [Monoid R]
    (side : F → Fin 3 → E) (w : Rˣ) {g k' : E → ℤ}
    (h : w ^ edgeForm side g k' = w ^ edgeForm side k' g) :
    (orderOf (w⁻¹ ^ 2) : ℤ) ∣ edgeForm side k' g := by
  rw [orderOf_dvd_iff_zpow_eq_one]
  rw [edgeForm_antisymm side g k', zpow_neg] at h
  have h1 : w ^ edgeForm side k' g * w ^ edgeForm side k' g = 1 := by
    nth_rewrite 1 [← h]
    exact inv_mul_cancel _
  have h2 : (w⁻¹ ^ 2) ^ edgeForm side k' g =
      (w ^ edgeForm side k' g * w ^ edgeForm side k' g)⁻¹ := by
    rw [← zpow_natCast, ← zpow_mul, inv_zpow, ← zpow_add]
    congr 2
    push_cast
    ring
  rw [h2, h1, inv_one]

namespace PantsPattern

variable {P Γ : Type*} (Q : PantsPattern P Γ)

/-! ### The edge form -/

/-- The contribution of one pair of pants to the edge form, in edge numbers. -/
theorem sum_face_edgeForm (k k' : Γ ⊕ P × Fin 3 × Bool → ℤ) (p : P) :
    ∑ t : Bool ⊕ Fin 3, ∑ j : Fin 3,
        (k (Q.side (p, t) (j + 1)) * k' (Q.side (p, t) j) -
          k (Q.side (p, t) j) * k' (Q.side (p, t) (j + 1))) =
      ∑ j : Fin 3,
        ((k (inr (p, j, Q.colour p)) * k' (inr (p, j + 1, Q.colour p)) -
            k (inr (p, j + 1, Q.colour p)) * k' (inr (p, j, Q.colour p))) * (-1) +
          (k (inr (p, j, !Q.colour p)) * k' (inr (p, j + 1, !Q.colour p)) -
            k (inr (p, j + 1, !Q.colour p)) * k' (inr (p, j, !Q.colour p))) +
          (k (inl (Q.curve p j)) * k' (inr (p, j, Q.colour p)) -
            k (inr (p, j, Q.colour p)) * k' (inl (Q.curve p j))) +
          (k (inr (p, j, !Q.colour p)) * k' (inl (Q.curve p j)) -
            k (inl (Q.curve p j)) * k' (inr (p, j, !Q.colour p))) +
          (k (inr (p, j, Q.colour p)) * k' (inr (p, j, !Q.colour p)) -
            k (inr (p, j, !Q.colour p)) * k' (inr (p, j, Q.colour p)))) := by
  cases h : Q.colour p <;>
  · simp only [Fintype.sum_sum_type, Fin.sum_univ_three, Fintype.sum_bool, side, h]
    simp only [Fin.isValue, Fin.reduceAdd, Fin.rev, Bool.not_true, Bool.not_false]
    simp
    ring

/-- Edge numbers of the cone on one pair of pants: the arc with the label of the colour of the
pair of pants carries the sum of the two corner numbers of the free triangle at its ends, and
the arc with the other label from the port `j` carries the number of the curve at `j` more. -/
theorem edge_eq_of_cone {x : P × (Bool ⊕ Fin 3) → Fin 3 → ℤ}
    {k : Γ ⊕ P × Fin 3 × Bool → ℤ} (hk : ∀ f j, k (Q.side f j) = x f j + x f (j + 1))
    (hx : ∀ p j, x (p, inr j) 1 = 0) (p : P) (j : Fin 3) :
    k (inr (p, j, Q.colour p)) = x (p, inl (Q.colour p)) j + x (p, inl (Q.colour p)) (j + 1) ∧
      k (inr (p, j, !Q.colour p)) = k (inl (Q.curve p j)) + k (inr (p, j, Q.colour p)) := by
  have h0 := hk (p, inr j) 0
  have h1 := hk (p, inr j) 1
  have h2 := hk (p, inr j) 2
  have hf := hk (p, inl (Q.colour p)) j
  simp only [side, if_true, Fin.isValue, zero_add, Fin.reduceAdd] at h0 h1 h2 hf
  rw [if_neg (by decide), if_neg (by decide)] at h2
  rw [if_neg (by decide)] at h1
  rw [hx p j] at h0 h1
  exact ⟨hf, by rw [h2, h1, h0]; ring⟩

/-- **The edge form on the cone.**  For two systems of edge numbers which are sums of corner
numbers vanishing at the corner of every hole triangle at the start of its loop, the edge form
is the sum over the pairs of pants of twice the pairing of the corner numbers of the free
triangle with the numbers on the curves, made antisymmetric, plus the cyclic form of the
numbers on the three curves. -/
theorem edgeForm_side_eq_of_cone [Fintype P]
    {x x' : P × (Bool ⊕ Fin 3) → Fin 3 → ℤ} {k k' : Γ ⊕ P × Fin 3 × Bool → ℤ}
    (hk : ∀ f j, k (Q.side f j) = x f j + x f (j + 1))
    (hk' : ∀ f j, k' (Q.side f j) = x' f j + x' f (j + 1))
    (hx : ∀ p j, x (p, inr j) 1 = 0) (hx' : ∀ p j, x' (p, inr j) 1 = 0) :
    edgeForm Q.side k k' =
      ∑ p, (2 * ∑ j : Fin 3,
          (x (p, inl (Q.colour p)) j * k' (inl (Q.curve p j)) -
            k (inl (Q.curve p j)) * x' (p, inl (Q.colour p)) j) +
        ∑ j : Fin 3,
          (k (inl (Q.curve p j)) * k' (inl (Q.curve p (j + 1))) -
            k (inl (Q.curve p (j + 1))) * k' (inl (Q.curve p j)))) := by
  have key : ∀ p, ∑ t : Bool ⊕ Fin 3, ∑ j : Fin 3,
        (k (Q.side (p, t) (j + 1)) * k' (Q.side (p, t) j) -
          k (Q.side (p, t) j) * k' (Q.side (p, t) (j + 1))) =
      2 * ∑ j : Fin 3,
          (x (p, inl (Q.colour p)) j * k' (inl (Q.curve p j)) -
            k (inl (Q.curve p j)) * x' (p, inl (Q.colour p)) j) +
        ∑ j : Fin 3,
          (k (inl (Q.curve p j)) * k' (inl (Q.curve p (j + 1))) -
            k (inl (Q.curve p (j + 1))) * k' (inl (Q.curve p j))) := by
    intro p
    rw [Q.sum_face_edgeForm k k' p]
    have e := fun j => Q.edge_eq_of_cone hk hx p j
    have e' := fun j => Q.edge_eq_of_cone hk' hx' p j
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd, (e 0).1, (e 1).1, (e 2).1,
      (e 0).2, (e 1).2, (e 2).2, (e' 0).1, (e' 1).1, (e' 2).1, (e' 0).2, (e' 1).2, (e' 2).2]
    ring
  rw [edgeForm_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun p _ => key p

/-! ### The cone -/

/-- The cone is stable under sums. -/
theorem add_mem_coneVectors {k k' : Γ ⊕ P × Fin 3 × Bool → ℤ} (hk : k ∈ Q.coneVectors)
    (hk' : k' ∈ Q.coneVectors) : k + k' ∈ Q.coneVectors := by
  obtain ⟨x, hx, hx0⟩ := hk
  obtain ⟨x', hx', hx0'⟩ := hk'
  refine ⟨x + x', fun f j => ?_, fun p j => ?_⟩
  · simp only [Pi.add_apply, hx f j, hx' f j, Nat.cast_add]
    ring
  · simp only [Pi.add_apply, hx0 p j, hx0' p j]

/-- The cone is stable under multiples. -/
theorem nsmul_mem_coneVectors {g : Γ ⊕ P × Fin 3 × Bool → ℤ} (hg : g ∈ Q.coneVectors) (m : ℕ) :
    m • g ∈ Q.coneVectors := by
  obtain ⟨x, hx, hx0⟩ := hg
  refine ⟨m • x, fun f j => ?_, fun p j => ?_⟩
  · simp only [Pi.smul_apply, hx f j, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul]
    ring
  · simp only [Pi.smul_apply, hx0 p j, smul_zero]

/-- Twice the corner number is linear in the edge numbers. -/
theorem cornerTwice_nsmul (m : ℕ) (k : Γ ⊕ P × Fin 3 × Bool → ℤ) (f : P × (Bool ⊕ Fin 3))
    (j : Fin 3) : Q.cornerTwice (m • k) f j = m * Q.cornerTwice k f j := by
  simp only [cornerTwice, Pi.smul_apply, nsmul_eq_mul]
  ring

/-- The corner numbers of the cone with the numbers `n` on the curves and the corner numbers
`τ` of the free triangles. -/
def coneCorner (n : Γ → ℕ) (τ : P → Fin 3 → ℕ) : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ
  | (p, inl b), i =>
    if b = Q.colour p then τ p i
    else (2 * τ p (-i) + n (Q.curve p (-i)) + n (Q.curve p (-i - 1)) -
      n (Q.curve p (-i + 1))) / 2
  | (p, inr j), i => if i = 0 then τ p j + τ p (j + 1) else if i = 1 then 0 else n (Q.curve p j)

/-- The edge numbers of the cone with the numbers `n` on the curves and the corner numbers `τ`
of the free triangles. -/
def coneEdge (n : Γ → ℕ) (τ : P → Fin 3 → ℕ) : Γ ⊕ P × Fin 3 × Bool → ℤ
  | inl c => n c
  | inr (p, j, b) =>
    if b = Q.colour p then τ p j + τ p (j + 1) else n (Q.curve p j) + τ p j + τ p (j + 1)

variable {n : Γ → ℕ} {τ : P → Fin 3 → ℕ}

/-- The number of `coneEdge` on a curve. -/
@[simp]
theorem coneEdge_inl (c : Γ) : Q.coneEdge n τ (inl c) = n c := rfl

/-- The corner numbers of `coneCorner` in a free triangle. -/
@[simp]
theorem coneCorner_inl_colour (p : P) (i : Fin 3) :
    Q.coneCorner n τ (p, inl (Q.colour p)) i = τ p i := by
  simp [coneCorner]

/-- The corner number of `coneCorner` at the corner of a hole triangle at the start of its
loop vanishes. -/
@[simp]
theorem coneCorner_inr_one (p : P) (j : Fin 3) : Q.coneCorner n τ (p, inr j) 1 = 0 := rfl

/-- The numbers on three consecutive ports, from any port. -/
theorem sum_fin_three_shift (v : Fin 3 → ℕ) (i : Fin 3) :
    v (i + 1) + v i + v (i - 1) = v 0 + v 1 + v 2 := by
  fin_cases i
  · show v 1 + v 0 + v 2 = _
    ring
  · show v 2 + v 1 + v 0 = _
    ring
  · show v 0 + v 2 + v 1 = _
    ring

/-- The edge numbers `coneEdge` are the sums of the corner numbers `coneCorner`, when the
numbers on the three curves of every pair of pants have even sum and the free corner numbers
make up for the failure of the triangle inequalities. -/
theorem coneEdge_side
    (hpar : ∀ p, Even (n (Q.curve p 0) + n (Q.curve p 1) + n (Q.curve p 2)))
    (hle : ∀ p i, n (Q.curve p (i + 1)) ≤ 2 * τ p i + n (Q.curve p i) + n (Q.curve p (i - 1)))
    (f : P × (Bool ⊕ Fin 3)) (j : Fin 3) :
    Q.coneEdge n τ (Q.side f j) = Q.coneCorner n τ f j + Q.coneCorner n τ f (j + 1) := by
  obtain ⟨p, b | i⟩ := f
  · by_cases hb : b = Q.colour p
    · subst hb
      have e : Q.side (p, inl (Q.colour p)) j = inr (p, j, Q.colour p) := by simp [side]
      rw [e]
      simp [coneEdge]
    · have hb' : b = !Q.colour p := by
        cases b <;> cases hq : Q.colour p <;> simp_all
      subst hb'
      have e : Q.side (p, inl (!Q.colour p)) j = inr (p, Fin.rev j, !Q.colour p) := by
        simp [side]
      rw [e]
      have h0 : n (Q.curve p 1) ≤ 2 * τ p 0 + n (Q.curve p 0) + n (Q.curve p 2) := hle p 0
      have h1 : n (Q.curve p 2) ≤ 2 * τ p 1 + n (Q.curve p 1) + n (Q.curve p 0) := hle p 1
      have h2 : n (Q.curve p 0) ≤ 2 * τ p 2 + n (Q.curve p 2) + n (Q.curve p 1) := hle p 2
      have h3 := Nat.even_iff.1 (hpar p)
      have c0 : Q.coneCorner n τ (p, inl (!Q.colour p)) 0 =
          (2 * τ p 0 + n (Q.curve p 0) + n (Q.curve p 2) - n (Q.curve p 1)) / 2 := by
        simp [coneCorner]
        rfl
      have c1 : Q.coneCorner n τ (p, inl (!Q.colour p)) 1 =
          (2 * τ p 2 + n (Q.curve p 2) + n (Q.curve p 1) - n (Q.curve p 0)) / 2 := by
        simp [coneCorner]
        rfl
      have c2 : Q.coneCorner n τ (p, inl (!Q.colour p)) 2 =
          (2 * τ p 1 + n (Q.curve p 1) + n (Q.curve p 0) - n (Q.curve p 2)) / 2 := by
        simp [coneCorner]
        rfl
      have d0 : Q.coneEdge n τ (inr (p, 0, !Q.colour p)) =
          n (Q.curve p 0) + τ p 0 + τ p 1 := by
        simp [coneEdge]
      have d1 : Q.coneEdge n τ (inr (p, 1, !Q.colour p)) =
          n (Q.curve p 1) + τ p 1 + τ p 2 := by
        simp [coneEdge]
      have d2 : Q.coneEdge n τ (inr (p, 2, !Q.colour p)) =
          n (Q.curve p 2) + τ p 2 + τ p 0 := by
        simp [coneEdge]
      fin_cases j
      · show Q.coneEdge n τ (inr (p, 2, !Q.colour p)) =
          Q.coneCorner n τ (p, inl (!Q.colour p)) 0 + Q.coneCorner n τ (p, inl (!Q.colour p)) 1
        rw [d2, c0, c1]
        omega
      · show Q.coneEdge n τ (inr (p, 1, !Q.colour p)) =
          Q.coneCorner n τ (p, inl (!Q.colour p)) 1 + Q.coneCorner n τ (p, inl (!Q.colour p)) 2
        rw [d1, c1, c2]
        omega
      · show Q.coneEdge n τ (inr (p, 0, !Q.colour p)) =
          Q.coneCorner n τ (p, inl (!Q.colour p)) 2 + Q.coneCorner n τ (p, inl (!Q.colour p)) 0
        rw [d0, c2, c0]
        omega
  · fin_cases j
    · simp [coneEdge, coneCorner, side]
    · simp [coneEdge, coneCorner, side]
    · simp [coneEdge, coneCorner, side]
      ring

/-- The edge numbers `coneEdge` lie in the cone. -/
theorem coneEdge_mem_coneVectors
    (hpar : ∀ p, Even (n (Q.curve p 0) + n (Q.curve p 1) + n (Q.curve p 2)))
    (hle : ∀ p i, n (Q.curve p (i + 1)) ≤ 2 * τ p i + n (Q.curve p i) + n (Q.curve p (i - 1))) :
    Q.coneEdge n τ ∈ Q.coneVectors :=
  ⟨Q.coneCorner n τ, Q.coneEdge_side hpar hle, fun _ _ => rfl⟩

/-- Twice the free corner numbers of `coneEdge`. -/
theorem cornerTwice_coneEdge (p : P) (j : Fin 3) :
    Q.cornerTwice (Q.coneEdge n τ) (p, inl (Q.colour p)) j = 2 * τ p j := by
  have e : ∀ i, Q.side (p, inl (Q.colour p)) i = inr (p, i, Q.colour p) := fun i => by
    simp [side]
  have d : ∀ i, Q.coneEdge n τ (inr (p, i, Q.colour p)) = τ p i + τ p (i + 1) := fun i => by
    simp [coneEdge]
  simp only [cornerTwice, e, d]
  fin_cases j
  · show ((τ p 0 : ℤ) + τ p 1) + (τ p 2 + τ p 0) - (τ p 1 + τ p 2) = 2 * τ p 0
    ring
  · show ((τ p 1 : ℤ) + τ p 2) + (τ p 0 + τ p 1) - (τ p 2 + τ p 0) = 2 * τ p 1
    ring
  · show ((τ p 2 : ℤ) + τ p 0) + (τ p 1 + τ p 2) - (τ p 0 + τ p 1) = 2 * τ p 2
    ring

/-! ### The two ports of a curve -/

/-- A sum over the ports on one curve has two terms, one for each colour. -/
theorem sum_ite_curve_eq [Fintype P] [DecidableEq Γ] (f : P × Fin 3 → ℤ) {c : Γ}
    {q q' : P × Fin 3} (hq : Q.colour q.1 = false) (hq' : Q.colour q'.1 = true)
    (hc : Q.curve q.1 q.2 = c) (hc' : Q.curve q'.1 q'.2 = c) :
    ∑ y : P × Fin 3, (if Q.curve y.1 y.2 = c then f y else 0) = f q + f q' := by
  classical
  have hne : q ≠ q' := by
    rintro rfl
    rw [hq] at hq'
    exact Bool.false_ne_true hq'
  have hs : (Finset.univ.filter fun y : P × Fin 3 => Q.curve y.1 y.2 = c) = {q, q'} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hy
      cases hcol : Q.colour y.1
      · left
        obtain ⟨h1, h2⟩ := Q.curve_injective (hcol.trans hq.symm) (hy.trans hc.symm)
        exact Prod.ext h1 h2
      · right
        obtain ⟨h1, h2⟩ := Q.curve_injective (hcol.trans hq'.symm) (hy.trans hc'.symm)
        exact Prod.ext h1 h2
    · rintro (rfl | rfl)
      · exact hc
      · exact hc'
  rw [← Finset.sum_filter, hs, Finset.sum_pair hne]

/-- A sum over all ports is the sum over the curves of the terms at the two ports of the
curve. -/
theorem sum_port_eq [Fintype P] [Fintype Γ] (f : P × Fin 3 → ℤ) {fp tp : Γ → P × Fin 3}
    (hfp : ∀ c, Q.colour (fp c).1 = false ∧ Q.curve (fp c).1 (fp c).2 = c)
    (htp : ∀ c, Q.colour (tp c).1 = true ∧ Q.curve (tp c).1 (tp c).2 = c) :
    ∑ y, f y = ∑ c, (f (fp c) + f (tp c)) := by
  classical
  have h1 : ∀ y : P × Fin 3, f y = ∑ c, if Q.curve y.1 y.2 = c then f y else 0 := fun y => by
    rw [Finset.sum_ite_eq Finset.univ (Q.curve y.1 y.2) fun _ => f y, if_pos (Finset.mem_univ _)]
  rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ =>
    Q.sum_ite_curve_eq f (hfp c).1 (htp c).1 (hfp c).2 (htp c).2

/-! ### The radical of the edge form on the cone -/

/-- An odd number which divides twice an integer divides the integer. -/
theorem natCast_dvd_of_dvd_two_mul {m : ℕ} (hm : Odd m) {z : ℤ} (h : (m : ℤ) ∣ 2 * z) :
    (m : ℤ) ∣ z := by
  have hc : IsCoprime (m : ℤ) 2 := by
    have h2 : Nat.Coprime m 2 := Nat.coprime_two_right.2 hm
    exact_mod_cast Nat.isCoprime_iff_coprime.2 h2
  exact hc.dvd_of_dvd_mul_left h

section Radical

variable [Fintype P] {m : ℕ} {g : Γ ⊕ P × Fin 3 × Bool → ℤ}

/-- A number which divides the edge form of every vector of the triangular cone with `g`
divides the edge form of every vector of the cone with `g`. -/
theorem dvd_edgeForm_of_mem_coneVectors [Fintype Γ]
    (h : ∀ k' ∈ Q.triangularConeVectors, (m : ℤ) ∣ edgeForm Q.side k' g)
    {a : Γ ⊕ P × Fin 3 × Bool → ℤ} (ha : a ∈ Q.coneVectors) :
    (m : ℤ) ∣ edgeForm Q.side a g := by
  have h0 : (0 : Γ ⊕ P × Fin 3 × Bool → ℤ) ∈ Q.coneVectors :=
    ⟨0, fun f j => by simp, fun p j => rfl⟩
  obtain ⟨N₀, hN₀⟩ := Q.exists_nsmul_omegaVector_add_mem ha
  obtain ⟨N₁, hN₁⟩ := Q.exists_nsmul_omegaVector_add_mem h0
  have h1 := h _ (hN₀ (max N₀ N₁) (le_max_left _ _))
  have h2 := h _ (hN₁ (max N₀ N₁) (le_max_right _ _))
  rw [map_add, AddMonoidHom.add_apply] at h1 h2
  rw [map_zero, AddMonoidHom.zero_apply, add_zero] at h2
  exact (dvd_add_right h2).1 h1

/-- The edge form of `coneEdge n τ` with a vector of the cone. -/
theorem edgeForm_coneEdge {n : Γ → ℕ} {τ : P → Fin 3 → ℕ}
    (hpar : ∀ p, Even (n (Q.curve p 0) + n (Q.curve p 1) + n (Q.curve p 2)))
    (hle : ∀ p i, n (Q.curve p (i + 1)) ≤ 2 * τ p i + n (Q.curve p i) + n (Q.curve p (i - 1)))
    {x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ} (hx : ∀ f j, g (Q.side f j) = x f j + x f (j + 1))
    (hcone : ∀ p j, x (p, inr j) 1 = 0) :
    edgeForm Q.side (Q.coneEdge n τ) g = ∑ q : P × Fin 3,
      (2 * ((τ q.1 q.2 : ℤ) * g (inl (Q.curve q.1 q.2)) -
          n (Q.curve q.1 q.2) * x (q.1, inl (Q.colour q.1)) q.2) +
        ((n (Q.curve q.1 q.2) : ℤ) * g (inl (Q.curve q.1 (q.2 + 1))) -
          n (Q.curve q.1 (q.2 + 1)) * g (inl (Q.curve q.1 q.2)))) := by
  rw [Q.edgeForm_side_eq_of_cone (x := fun f j => (Q.coneCorner n τ f j : ℤ))
    (x' := fun f j => (x f j : ℤ)) (fun f j => Q.coneEdge_side hpar hle f j) hx
    (fun p j => by simp) (fun p j => by simp [hcone]), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [coneCorner_inl_colour, coneEdge_inl]

/-- If `m` divides the edge form of every vector of the triangular cone with the vector `g` of
the cone, then `m` divides twice the number of `g` on every curve. -/
theorem dvd_two_mul_inl_of_forall_dvd_edgeForm [Fintype Γ] (hg : g ∈ Q.coneVectors)
    (h : ∀ k' ∈ Q.triangularConeVectors, (m : ℤ) ∣ edgeForm Q.side k' g) (c : Γ) :
    (m : ℤ) ∣ 2 * g (inl c) := by
  classical
  obtain ⟨x, hx, hcone⟩ := hg
  obtain ⟨p₀, j₀, -, rfl⟩ := Q.exists_curve_eq c false
  let τ : P → Fin 3 → ℕ := fun p j => if (p, j) = (p₀, j₀) then 1 else 0
  have hpar : ∀ p, Even ((0 : Γ → ℕ) (Q.curve p 0) + (0 : Γ → ℕ) (Q.curve p 1) +
      (0 : Γ → ℕ) (Q.curve p 2)) := fun p => by simp
  have hle : ∀ p i, (0 : Γ → ℕ) (Q.curve p (i + 1)) ≤
      2 * τ p i + (0 : Γ → ℕ) (Q.curve p i) + (0 : Γ → ℕ) (Q.curve p (i - 1)) := fun p i => by
    simp
  have h1 := Q.dvd_edgeForm_of_mem_coneVectors h (Q.coneEdge_mem_coneVectors hpar hle)
  rw [Q.edgeForm_coneEdge hpar hle hx hcone, Finset.sum_eq_single (p₀, j₀)] at h1
  · simpa [τ] using h1
  · intro q _ hq
    have ht : τ q.1 q.2 = 0 := if_neg hq
    simp [ht]
  · intro hq
    exact absurd (Finset.mem_univ _) hq

/-- **The radical of the edge form on the cone.**  If an odd number `m` divides the edge form
of every vector of the triangular cone with the vector `g` of the cone, then `m` divides every
entry of the key of `g`: the numbers on the curves and the twists. -/
theorem dvd_coneKey_of_forall_dvd_edgeForm [Fintype Γ] (hm : Odd m) (hg : g ∈ Q.coneVectors)
    (h : ∀ k' ∈ Q.triangularConeVectors, (m : ℤ) ∣ edgeForm Q.side k' g)
    (i : Γ ⊕ (P × Fin 3) × (P × Fin 3)) : (m : ℤ) ∣ Q.coneKey g i := by
  classical
  have hn : ∀ c, (m : ℤ) ∣ g (inl c) := fun c =>
    natCast_dvd_of_dvd_two_mul hm (Q.dvd_two_mul_inl_of_forall_dvd_edgeForm hg h c)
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
  -- the terms with a number of `g` on a curve are divisible by `m`
  have h2 : (m : ℤ) ∣ ∑ y : P × Fin 3,
      (2 * ((τ y.1 y.2 : ℤ) * g (inl (Q.curve y.1 y.2))) +
        ((n (Q.curve y.1 y.2) : ℤ) * g (inl (Q.curve y.1 (y.2 + 1))) -
          n (Q.curve y.1 (y.2 + 1)) * g (inl (Q.curve y.1 y.2)))) :=
    Finset.dvd_sum fun y _ => dvd_add (Dvd.dvd.mul_left (Dvd.dvd.mul_left (hn _) _) _)
      (dvd_sub (Dvd.dvd.mul_left (hn _) _) (Dvd.dvd.mul_left (hn _) _))
  have h3 : (m : ℤ) ∣ ∑ y : P × Fin 3,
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
  rw [Q.cornerTwice_eq hx, Q.cornerTwice_eq hx, ← mul_add]
  exact natCast_dvd_of_dvd_two_mul hm h3

end Radical

/-! ### Division of the key -/

section Quotient

variable {m : ℕ} {g : Γ ⊕ P × Fin 3 × Bool → ℤ}

/-- **A vector of the cone whose key is divisible by an odd number.**  If the odd number `m`
divides every entry of the key of the vector `g` of the cone, then the key of `g` is `m` times
the key of a vector of the cone. -/
theorem exists_mem_coneVectors_coneKey_nsmul_eq_of_dvd (hm : Odd m) (hg : g ∈ Q.coneVectors)
    (h : ∀ i, (m : ℤ) ∣ Q.coneKey g i) :
    ∃ g₁ ∈ Q.coneVectors, Q.coneKey (m • g₁) = Q.coneKey g := by
  classical
  obtain ⟨x, hx, hcone⟩ := hg
  have hm0 : 0 < m := hm.pos
  -- the numbers on the curves
  have hn : ∀ c, ∃ n₁ : ℕ, g (inl c) = ((m * n₁ : ℕ) : ℤ) := by
    intro c
    obtain ⟨p, j, -, rfl⟩ := Q.exists_curve_eq c false
    have h1 : g (inl (Q.curve p j)) = x (p, inr j) 1 + x (p, inr j) 2 := hx (p, inr j) 1
    have h2 : (m : ℤ) ∣ g (inl (Q.curve p j)) := h (inl _)
    rw [h1, ← Nat.cast_add, Int.natCast_dvd_natCast] at h2
    obtain ⟨n₁, hn₁⟩ := h2
    exact ⟨n₁, by rw [h1, ← Nat.cast_add, hn₁]⟩
  choose n₁ hn₁ using hn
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
    have h0 := hrel p i
    have e : Even (m * (n₁ (Q.curve p (i + 1)) + n₁ (Q.curve p i) + n₁ (Q.curve p (i - 1)))) := by
      rw [Nat.even_iff, mul_add, mul_add]
      omega
    rcases Nat.even_mul.1 e with h' | h'
    · exact absurd h' (Nat.not_even_iff_odd.2 hm)
    · exact h'
  have hpar : ∀ p, Even (n₁ (Q.curve p 0) + n₁ (Q.curve p 1) + n₁ (Q.curve p 2)) := by
    intro p
    have := hpar' p 0
    rwa [sum_fin_three_shift fun l => n₁ (Q.curve p l)] at this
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
    have h2 := natCast_dvd_of_dvd_two_mul hm h1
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
      have h3 : T p i / m = t := by rw [ht, Nat.mul_div_cancel_left _ hm0]
      simp only [τ, if_neg hp, h3]
      refine Nat.le_of_mul_le_mul_left ?_ hm0
      rw [mul_add, mul_add, Nat.mul_left_comm m 2, Nat.mul_sub]
      simp only [T] at ht
      omega
  refine ⟨Q.coneEdge n₁ τ, Q.coneEdge_mem_coneVectors hpar hle, ?_⟩
  funext i
  rcases i with c | ⟨q, q'⟩
  · show (m • Q.coneEdge n₁ τ) (inl c) = g (inl c)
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
      have h3 : T q'.1 q'.2 / m = t := by rw [ht, Nat.mul_div_cancel_left _ hm0]
      have e3 : τ q.1 q.2 = L q.1 q.2 := by simp only [τ, if_pos hq]
      have e4 : τ q'.1 q'.2 = t - L q.1 q.2 := by
        have hne : ¬ Q.colour q'.1 = false := by simp [hq']
        simp only [τ, if_neg hne, h3, hfq]
      simp only [T] at ht
      rw [hfq] at ht h1
      have h4 : L q.1 q.2 ≤ t := by
        refine Nat.le_of_mul_le_mul_left ?_ hm0
        omega
      rw [cornerTwice_nsmul, cornerTwice_nsmul, e1, e2, e3, e4, Q.cornerTwice_eq hx,
        Q.cornerTwice_eq hx, Nat.cast_sub h4]
      have ht' : (x (q.1, inl false) q.2 : ℤ) + x (q'.1, inl true) q'.2 = m * t := by
        exact_mod_cast ht
      linear_combination (-2 : ℤ) * ht'
    · rw [if_neg hv, if_neg hv]

end Quotient

/-- **The radical of the edge form on the cone of a pants pattern.**  Let `m` be odd and `n₀`
be `m` or `2 * m`.  If `n₀` divides the edge form of every vector of the triangular cone with
the vector `g` of the cone, then the key of `g` is `m` times the key of a vector of the cone. -/
theorem exists_mem_coneVectors_coneKey_nsmul_eq [Fintype P] [Fintype Γ]
    {g : Γ ⊕ P × Fin 3 × Bool → ℤ} (hg : g ∈ Q.coneVectors) {m n₀ : ℕ} (hm : Odd m)
    (hn₀ : n₀ = m ∨ n₀ = 2 * m)
    (h : ∀ k' ∈ Q.triangularConeVectors, (n₀ : ℤ) ∣ edgeForm Q.side k' g) :
    ∃ g₁ ∈ Q.coneVectors, Q.coneKey (m • g₁) = Q.coneKey g := by
  have hdvd : (m : ℤ) ∣ (n₀ : ℤ) := by
    rcases hn₀ with rfl | rfl
    · exact dvd_rfl
    · exact_mod_cast Dvd.intro_left 2 rfl
  exact Q.exists_mem_coneVectors_coneKey_nsmul_eq_of_dvd hm hg
    (Q.dvd_coneKey_of_forall_dvd_edgeForm hm hg fun k' hk' => hdvd.trans (h k' hk'))

/-! ### The degree -/

/-- **Vectors of the cone with the same key have the same degree.** -/
theorem coneDegree_eq_of_coneKey_eq [Fintype P] [Fintype Γ]
    {k k' : Γ ⊕ P × Fin 3 × Bool → ℤ} (hk : k ∈ Q.coneVectors) (hk' : k' ∈ Q.coneVectors)
    (h : Q.coneKey k = Q.coneKey k') : PantsPattern.coneDegree k = PantsPattern.coneDegree k' := by
  classical
  obtain ⟨x, hx, hcone⟩ := hk
  obtain ⟨x', hx', hcone'⟩ := hk'
  have hn : ∀ c, k (inl c) = k' (inl c) := fun c => congrFun h (inl c)
  have hport : ∀ (b : Bool) (c : Γ), ∃ q : P × Fin 3, Q.colour q.1 = b ∧ Q.curve q.1 q.2 = c :=
    fun b c => by
      obtain ⟨p, j, h1, h2⟩ := Q.exists_curve_eq c b
      exact ⟨(p, j), h1, h2⟩
  choose port hport using hport
  -- the sum of all edge numbers, from the key
  have hsum : ∀ {k : Γ ⊕ P × Fin 3 × Bool → ℤ} {x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ},
      (∀ f j, k (Q.side f j) = x f j + x f (j + 1)) → (∀ p j, x (p, inr j) 1 = 0) →
      ∑ e, k e = ∑ c, k (inl c) + ∑ c, (k (inl c) + k (inl c) +
        2 * (Q.coneKey k (inr (port false c, port true c)))) := by
    intro k x hx hcone
    have h1 : ∀ p : P, ∑ y : Fin 3 × Bool, k (inr (p, y)) =
        ∑ j : Fin 3, (k (inl (Q.curve p j)) + 4 * x (p, inl (Q.colour p)) j) := by
      intro p
      have hb : ∀ f : Bool → ℤ, ∑ b, f b = f (Q.colour p) + f (!Q.colour p) := by
        intro f
        cases Q.colour p <;> simp [add_comm]
      rw [Fintype.sum_prod_type]
      simp only [hb, edgeNumber_inr_not_colour hx hcone, edgeNumber_inr_colour hx,
        Fin.sum_univ_three]
      have e01 : (0 : Fin 3) + 1 = 1 := rfl
      have e11 : (1 : Fin 3) + 1 = 2 := rfl
      have e21 : (2 : Fin 3) + 1 = 0 := rfl
      rw [e01, e11, e21]
      ring
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    rw [Finset.sum_congr rfl fun p _ => h1 p, ← Fintype.sum_prod_type
      (f := fun y : P × Fin 3 => k (inl (Q.curve y.1 y.2)) + 4 * x (y.1, inl (Q.colour y.1)) y.2),
      Q.sum_port_eq _ (hport false) (hport true)]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [coneKey]
    rw [if_pos ⟨(hport false c).1, (hport true c).1, (hport false c).2.trans (hport true c).2.symm⟩,
      Q.cornerTwice_eq hx, Q.cornerTwice_eq hx, (hport false c).1, (hport true c).1,
      (hport false c).2, (hport true c).2]
    ring
  have hs : ∑ e, k e = ∑ e, k' e := by
    rw [hsum hx hcone, hsum hx' hcone', h]
    simp only [hn]
  have hs' : ∑ c, k (inl c) = ∑ c, k' (inl c) := Finset.sum_congr rfl fun c _ => hn c
  rw [coneDegree, coneDegree, hs, hs']

end PantsPattern

end Surface
