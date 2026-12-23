/-
Reading the auxiliary torus of the transport matrix in a quantum torus of the triangle.
-/
import Canon.Lemmas.QuantumTrace.SLn.TransportInverse

/-!
# From the auxiliary torus to the monomials of the triangle

The weights of the transport paths span a subgroup `SLnTriangle.weightLattice` of the exponents of
the auxiliary torus.  On it the form of the triangle is `n²` times the form of the chips plus `n`
times the exterior product of the bottom count and the degree
(`SLnTriangle.form_pathExponent_of_mem`), so the linear map `SLnTriangle.evalWeight` multiplies
up to this twist.  The weights of the chains of segments lie in the subgroup.
-/

open Finset

namespace SLnTriangle

/-- A family of elements indexed by the exponents of the triangle multiplies like the monomials
of its quantum torus, on the exponents vanishing at the corners. -/
structure IsMonomialFamily {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B] (n : ℕ)
    (ω : Rˣ) (y : (Point n → ℤ) → B) : Prop where
  /-- The monomial of the zero exponent is `1`. -/
  map_zero : y 0 = 1
  /-- The product of two monomials. -/
  map_mul : ∀ a b, VanishesAtCorners n (extend n a) → VanishesAtCorners n (extend n b) →
    y a * y b = ((ω ^ latticeForm n a b : Rˣ) : R) • y (a + b)

/-- The subgroup spanned by the weights of the transport paths. -/
def weightLattice (n : ℕ) : AddSubgroup Exponent :=
  AddSubgroup.closure {w | ∃ p : ℕ → ℕ, p n < n ∧
    (∀ m, m < n → IsStep n m (p m) (p (m + 1))) ∧ pathWeight n n p = w}

/-- The weight of a path lies in the weight lattice. -/
theorem pathWeight_mem {n : ℕ} {p : ℕ → ℕ} (hend : p n < n)
    (hsteps : ∀ m, m < n → IsStep n m (p m) (p (m + 1))) :
    pathWeight n n p ∈ weightLattice n :=
  AddSubgroup.subset_closure ⟨p, hend, hsteps, rfl⟩

/-- The count of the bottom starts in a weight. -/
def bottomCount (v : Exponent) : ℤ := v.2.1 0 0

/-- The form is additive in the first argument. -/
theorem form_add_left (n : ℕ) (f f' g : ℕ → ℕ → ℤ) :
    form n (f + f') g = form n f g + form n f' g := by
  have h := form_smul_add_left n 1 f f' g
  simp only [one_mul] at h
  exact h

/-- The form is additive in the second argument. -/
theorem form_add_right (n : ℕ) (f g g' : ℕ → ℕ → ℤ) :
    form n f (g + g') = form n f g + form n f g' := by
  have h := form_smul_add_right n 1 f g g'
  simp only [one_mul] at h
  exact h

/-- **The form of the triangle on the span of the weights of paths.** -/
theorem form_pathExponent_of_mem {n : ℕ} (hn : 0 < n) {v w : Exponent}
    (hv : v ∈ weightLattice n) (hw : w ∈ weightLattice n) :
    form n (pathExponent n v) (pathExponent n w) =
      (n : ℤ) ^ 2 * chipForm n v w + n * (bottomCount v * w.2.2 - v.2.2 * bottomCount w) := by
  let L : Exponent → Exponent → ℤ := fun v w => form n (pathExponent n v) (pathExponent n w) -
    ((n : ℤ) ^ 2 * chipForm n v w + n * (bottomCount v * w.2.2 - v.2.2 * bottomCount w))
  have hadd : ∀ a b c, L (a + b) c = L a c + L b c := fun a b c => by
    simp only [L, map_add, AddMonoidHom.add_apply, form_add_left, bottomCount, Prod.snd_add,
      Prod.fst_add, Pi.add_apply]
    ring
  have hadd' : ∀ a b c, L c (a + b) = L c a + L c b := fun a b c => by
    simp only [L, map_add, form_add_right, bottomCount, Prod.snd_add, Prod.fst_add, Pi.add_apply]
    ring
  let L₁ : Exponent →+ Exponent →+ ℤ :=
    AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (L a) fun b c => hadd' b c a)
      fun a b => AddMonoidHom.ext fun c => hadd a b c
  suffices h : L₁ v w = 0 by
    have : L v w = 0 := h
    simp only [L] at this
    omega
  have hgen : ∀ p, p n < n → (∀ m, m < n → IsStep n m (p m) (p (m + 1))) →
      ∀ p', p' n < n → (∀ m, m < n → IsStep n m (p' m) (p' (m + 1))) →
        L₁ (pathWeight n n p) (pathWeight n n p') = 0 := by
    intro p hp hps p' hp' hps'
    change L (pathWeight n n p) (pathWeight n n p') = 0
    simp only [L, degree_pathWeight, bottomCount, rows_pathWeight]
    rw [form_congr (f' := pathVec n fun M => lineState n M (p M))
        (g' := pathVec n fun M => lineState n M (p' M))
        (fun M hM => funext (pathExponent_pathWeight p hM))
        (fun M hM => funext (pathExponent_pathWeight p' hM)),
      form_pathVec hn (isPath_lineState hp hps) (isPath_lineState hp' hps'),
      chipForm_pathWeight n p p']
    have h1 : ∀ r : ℕ → ℕ, (lineState n 0 (r 0) : ℤ) =
        if 0 ≤ n ∧ 0 < lineState n 0 (r 0) then 1 else 0 := by
      intro r
      unfold lineState
      split_ifs <;> omega
    simp only [h1]
    ring
  induction hv using AddSubgroup.closure_induction with
  | mem v hv =>
    obtain ⟨p, hp, hps, rfl⟩ := hv
    induction hw using AddSubgroup.closure_induction with
    | mem w hw =>
      obtain ⟨p', hp', hps', rfl⟩ := hw
      exact hgen p hp hps p' hp' hps'
    | zero => exact map_zero _
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | neg a _ ha => rw [map_neg, ha, neg_zero]
  | zero => rw [map_zero, AddMonoidHom.zero_apply]
  | add a b _ _ ha hb => rw [map_add, AddMonoidHom.add_apply, ha, hb, add_zero]
  | neg a _ ha => rw [map_neg, AddMonoidHom.neg_apply, ha, neg_zero]

/-- The exponents of the weights in the subgroup vanish at the corners. -/
theorem vanishesAtCorners_of_mem {n : ℕ} (hn : 0 < n) {v : Exponent} (hv : v ∈ weightLattice n) :
    VanishesAtCorners n (pathExponent n v) := by
  induction hv using AddSubgroup.closure_induction with
  | mem v hv =>
    obtain ⟨p, hp, hps, rfl⟩ := hv
    exact vanishesAtCorners_pathExponent hn hp hps
  | zero => rw [map_zero]; exact ⟨rfl, rfl, rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨a1, a2, a3⟩ := ha
    obtain ⟨b1, b2, b3⟩ := hb
    rw [map_add]
    exact ⟨by simp [a1, b1], by simp [a2, b2], by simp [a3, b3]⟩
  | neg a _ ha =>
    obtain ⟨a1, a2, a3⟩ := ha
    rw [map_neg]
    exact ⟨by simp [a1], by simp [a2], by simp [a3]⟩

/-- Restriction and extension keep the vanishing at the corners. -/
theorem vanishesAtCorners_onPoints {n : ℕ} {a : ℕ → ℕ → ℤ} (h : VanishesAtCorners n a) :
    VanishesAtCorners n (extend n (onPoints n a)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> simp [extend, onPoints_apply, h1, h2, h3]

section Eval

open Skein.QuantumTorus

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B] {n : ℕ} {ω : Rˣ}
  {y : (Point n → ℤ) → B}

/-- The monomial of the triangle of a weight. -/
def monomialOf (y : (Point n → ℤ) → B) (v : Exponent) : B :=
  y (onPoints n (pathExponent n v))

variable (ω) in
/-- The linear map from the auxiliary torus that reads a monomial on the triangle. -/
noncomputable def evalWeight (y : (Point n → ℤ) → B) :
    Skein.QuantumTorus R (ω ^ n ^ 2) (chipForm n) →ₗ[R] B :=
  (basis (ω ^ n ^ 2) (chipForm n)).constr R (monomialOf y)

/-- A generator evaluates to its monomial. -/
theorem evalWeight_e (v : Exponent) :
    evalWeight ω y (e (ω ^ n ^ 2) (chipForm n) v) = monomialOf y v := by
  rw [evalWeight, ← basis_apply, Module.Basis.constr_basis]

/-- **The reading multiplies up to the twist.** -/
theorem monomialOf_mul (hy : IsMonomialFamily n ω y) (hn : 0 < n) {v w : Exponent}
    (hv : v ∈ weightLattice n) (hw : w ∈ weightLattice n) :
    monomialOf y v * monomialOf y w =
      ((ω ^ ((n : ℤ) * (bottomCount v * w.2.2 - v.2.2 * bottomCount w)) : Rˣ) : R) •
        evalWeight ω y (e (ω ^ n ^ 2) (chipForm n) v * e (ω ^ n ^ 2) (chipForm n) w) := by
  rw [e_mul_e, map_smul, evalWeight_e, smul_smul, ← Units.val_mul]
  simp only [monomialOf]
  rw [hy.map_mul _ _ (vanishesAtCorners_onPoints (vanishesAtCorners_of_mem hn hv))
    (vanishesAtCorners_onPoints (vanishesAtCorners_of_mem hn hw)), latticeForm_onPoints,
    form_pathExponent_of_mem hn hv hw, ← map_add, ← map_add]
  congr 2
  rw [← zpow_natCast ω (n ^ 2), ← zpow_mul, ← zpow_add]
  push_cast
  ring_nf

end Eval

/-! ### The weights of chains -/

/-- The weight of the straight steps in the position `c` up to the line `M`. -/
def straightWeight (n M c : ℕ) : Exponent := pathWeight n M fun _ => c

/-- The weight up to a line depends on the points up to it. -/
theorem pathWeight_congr (n : ℕ) : ∀ (M : ℕ) (p p' : ℕ → ℕ), (∀ N, N ≤ M → p N = p' N) →
    pathWeight n M p = pathWeight n M p'
  | 0, p, p', h => by simp [pathWeight, h 0 le_rfl]
  | M + 1, p, p', h => by
    simp [pathWeight, pathWeight_congr n M p p' fun N hN => h N (by omega),
      h M (by omega), h (M + 1) le_rfl]

/-- The weight between two lines depends on the points between them. -/
theorem pathWeight_tail (n M : ℕ) (p p' : ℕ → ℕ) : ∀ d, (∀ N, M ≤ N → N ≤ M + d → p N = p' N) →
    pathWeight n (M + d) p - pathWeight n M p = pathWeight n (M + d) p' - pathWeight n M p'
  | 0, _ => by simp
  | d + 1, h => by
    have ih := pathWeight_tail n M p p' d fun N h1 h2 => h N h1 (by omega)
    change pathWeight n (M + d) p + stepVec n (M + d) (p (M + d)) (p (M + d + 1)) -
        pathWeight n M p = pathWeight n (M + d) p' +
          stepVec n (M + d) (p' (M + d)) (p' (M + d + 1)) - pathWeight n M p'
    rw [h (M + d) (by omega) (by omega), h (M + d + 1) (by omega) (by omega)]
    calc _ = (pathWeight n (M + d) p - pathWeight n M p) +
          stepVec n (M + d) (p' (M + d)) (p' (M + d + 1)) := by abel
      _ = _ := by rw [ih]; abel

/-- The weight of a straight path lies in the lattice. -/
theorem straightWeight_mem {n c : ℕ} (hc : c < n) : straightWeight n n c ∈ weightLattice n :=
  pathWeight_mem (p := fun _ => c) hc fun _ _ => Or.inl ⟨rfl, hc⟩

/-- A first detour differs from a straight path by an element of the lattice. -/
theorem detour_mem {n m c : ℕ} (hc1 : c + 1 < n) (hb : n ≤ c + 1 + m) (hm : m < n) :
    straightWeight n m (c + 1) + stepVec n m (c + 1) c - straightWeight n (m + 1) c ∈
      weightLattice n := by
  let p : ℕ → ℕ := fun N => if N ≤ m then c + 1 else c
  have hp : pathWeight n n p ∈ weightLattice n := by
    refine pathWeight_mem (p := p) (by simp [p, Nat.not_le.mpr hm]; omega) fun N hN => ?_
    simp only [p, IsStep]
    split_ifs <;> omega
  obtain ⟨d, hd⟩ : ∃ d, m + 1 + d = n := ⟨n - (m + 1), by omega⟩
  have ht := pathWeight_tail n (m + 1) p (fun _ => c) d fun N h1 _ => by simp [p]; omega
  rw [hd] at ht
  have hmid : pathWeight n (m + 1) p = straightWeight n m (c + 1) + stepVec n m (c + 1) c := by
    simp only [pathWeight, straightWeight, p, if_pos le_rfl, if_neg (Nat.not_succ_le_self m)]
    rw [pathWeight_congr n m p (fun _ => c + 1) fun N hN => by simp [p, hN]]
  have e : straightWeight n m (c + 1) + stepVec n m (c + 1) c - straightWeight n (m + 1) c =
      pathWeight n n p - straightWeight n n c := by
    simp only [straightWeight] at *
    rw [← hmid]
    exact (sub_eq_sub_iff_sub_eq_sub.mp ht).symm
  rw [e]
  exact sub_mem hp (straightWeight_mem (by omega))

/-- A segment, closed by straight pieces, lies in the lattice. -/
theorem segment_mem {n m s : ℕ} (hm : m < n) (hs : s < n) : ∀ r, IsSegment n m s r →
    segmentVec n m s r + straightWeight n (m + 1) s - straightWeight n m r ∈ weightLattice n := by
  intro r hr
  obtain ⟨hle, -, hb⟩ := hr
  obtain ⟨d, rfl⟩ : ∃ d, s = r + d := ⟨s - r, by omega⟩
  clear hle
  induction d generalizing r with
  | zero =>
    rw [Nat.add_zero] at hs ⊢
    rw [segmentVec_self hs]
    simp [straightWeight, pathWeight]
  | succ d ih =>
    have hb' : n ≤ r + m + 1 := by
      rcases hb with h | h
      · omega
      · exact h
    rw [show r + (d + 1) = r + 1 + d by omega] at hs ⊢
    have h1 := ih (r + 1) hs (Or.inr (by omega))
    have h2 := detour_mem (m := m) (c := r) (by omega) (by omega) hm
    have hrec := segmentVec_recurrence_right (n := n) (m := m) (s := r + 1 + d) (r := r)
      (by omega) hs hb'
    have hP : straightWeight n (m + 1) r = straightWeight n m r + stepVec n m r r := rfl
    rw [eq_sub_of_add_eq hrec]
    convert add_mem h1 h2 using 1
    rw [hP]
    abel

/-- The positions of a chain are top positions. -/
theorem position_of_mem_chains {n M s I : ℕ} {q : ℕ → ℕ} (hq : q ∈ chains n M s I) (hI : I < n) :
    ∀ N, N ≤ M → q N < n ∧ (N + I < n → q N = I) ∧ (n ≤ N + I → n ≤ q N + N) := by
  obtain ⟨h0, -, hs⟩ := eq_and_isSegment_of_mem_chains n M s I q hq
  intro N
  induction N with
  | zero => intro _; omega
  | succ N ih =>
    intro hN
    have := ih (by omega)
    have := hs N (by omega)
    unfold IsSegment at this
    omega

/-- **A chain, closed by a straight piece, lies in the lattice.** -/
theorem chainWeight_mem {n M s I : ℕ} {q : ℕ → ℕ} (hq : q ∈ chains n M s I) (hI : I < n)
    (hM : M ≤ n) : chainWeight n M q + straightWeight n M s ∈ weightLattice n := by
  have hpos := position_of_mem_chains hq hI
  obtain ⟨-, hqM, hs⟩ := eq_and_isSegment_of_mem_chains n M s I q hq
  suffices h : ∀ N, N ≤ M →
      chainWeight n N q + straightWeight n N (q N) ∈ weightLattice n by
    simpa [hqM] using h M le_rfl
  intro N
  induction N with
  | zero => intro _; simp [chainWeight, straightWeight, pathWeight]
  | succ N ih =>
    intro hN
    have h1 := ih (by omega)
    have h2 := segment_mem (n := n) (m := N) (by omega) (hpos (N + 1) hN).1 (q N) (hs N (by omega))
    convert add_mem h1 h2 using 1
    simp only [chainWeight]
    abel

end SLnTriangle
