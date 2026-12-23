/-
Chains of cells below lattice paths in the plane.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.Interval
import Mathlib.Logic.Relation
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chains below closed paths in a lattice window

Lattice paths in a square window, and the chain of cells below a closed parallelogram path.  When
the patches of the cells repeat along the two pairs of sides, the chain pushes forward to a cycle on
the patches whose total is the determinant of the two periods (`exists_cycle_of_two_periods`).
-/

namespace LowDimensionalTopology.EuclideanWindow

open Relation Finset

/-- `Near r z s` says that the two coordinates of `s - z` have absolute value at most `r`. -/
def Near (r : ℤ) (z s : ℤ × ℤ) : Prop :=
  |s.1 - z.1| ≤ r ∧ |s.2 - z.2| ≤ r

/-- The square window of half side `A` about the origin, as a finite set. -/
def box (A : ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-A) A ×ˢ Finset.Icc (-A) A

/-- Membership in the square window, coordinate by coordinate. -/
theorem mem_box {A : ℤ} {z : ℤ × ℤ} : z ∈ box A ↔ |z.1| ≤ A ∧ |z.2| ≤ A := by
  simp [box, abs_le]

/-- A point within `r` of the window of half side `A` lies in the window of half side `R`,
if `A + r ≤ R`. -/
theorem add_mem_box {A r R : ℤ} {z w : ℤ × ℤ} (hz : z ∈ box A) (hw : w ∈ box r) (h : A + r ≤ R) :
    z + w ∈ box R := by
  rw [mem_box] at *
  simp only [abs_le, Prod.fst_add, Prod.snd_add] at *
  omega

/-- A smaller window lies in a larger one. -/
theorem box_mono {A R : ℤ} (h : A ≤ R) {z : ℤ × ℤ} (hz : z ∈ box A) : z ∈ box R := by
  rw [mem_box] at *
  exact ⟨hz.1.trans h, hz.2.trans h⟩

/-- The difference of two points at distance at most `r` lies in the window of half side `r`. -/
theorem Near.sub_mem_box {r : ℤ} {z s : ℤ × ℤ} (h : Near r z s) : s - z ∈ box r := by
  rw [mem_box]
  exact h

/-- Two lattice points are adjacent when they differ by a unit vector along an axis. -/
def Adj (q q' : ℤ × ℤ) : Prop :=
  q' = q + (1, 0) ∨ q = q' + (1, 0) ∨ q' = q + (0, 1) ∨ q = q' + (0, 1)

/-- Adjacency is symmetric. -/
theorem Adj.symm {q q' : ℤ × ℤ} (h : Adj q q') : Adj q' q := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

/-- Adjacency is invariant under translation. -/
theorem Adj.add_right {q q' : ℤ × ℤ} (h : Adj q q') (w : ℤ × ℤ) : Adj (q + w) (q' + w) := by
  rcases h with h | h | h | h
  · exact Or.inl (by rw [h]; abel)
  · exact Or.inr (Or.inl (by rw [h]; abel))
  · exact Or.inr (Or.inr (Or.inl (by rw [h]; abel)))
  · exact Or.inr (Or.inr (Or.inr (by rw [h]; abel)))

/-- Being joined by a lattice path whose points all lie in a given set. -/
def Reach (S : Set (ℤ × ℤ)) : ℤ × ℤ → ℤ × ℤ → Prop :=
  ReflTransGen fun q q' => Adj q q' ∧ q ∈ S ∧ q' ∈ S

/-- A path in a smaller set is a path in a larger one. -/
theorem Reach.mono {S T : Set (ℤ × ℤ)} (hST : S ⊆ T) {a b : ℤ × ℤ} (h : Reach S a b) :
    Reach T a b :=
  ReflTransGen.mono (fun _ _ hq => ⟨hq.1, hST hq.2.1, hST hq.2.2⟩) a b h

/-- Paths can be reversed. -/
theorem Reach.symm {S : Set (ℤ × ℤ)} {a b : ℤ × ℤ} (h : Reach S a b) : Reach S b a := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hq ih => exact ReflTransGen.head ⟨hq.1.symm, hq.2.2, hq.2.1⟩ ih

/-- Paths can be joined end to start. -/
theorem Reach.trans {S : Set (ℤ × ℤ)} {a b c : ℤ × ℤ} (h : Reach S a b) (h' : Reach S b c) :
    Reach S a c :=
  ReflTransGen.trans h h'

/-- The end of a path from a point of the set lies in the set. -/
theorem Reach.mem {S : Set (ℤ × ℤ)} {a b : ℤ × ℤ} (ha : a ∈ S) (h : Reach S a b) : b ∈ S := by
  induction h with
  | refl => exact ha
  | tail _ hq _ => exact hq.2.2

/-- A sequence of adjacent points of a set joins its first point to each of its points. -/
theorem reach_of_sequence {S : Set (ℤ × ℤ)} (f : ℕ → ℤ × ℤ) (n : ℕ) (hS : ∀ k ≤ n, f k ∈ S)
    (hadj : ∀ k < n, Adj (f k) (f (k + 1))) : ∀ k ≤ n, Reach S (f 0) (f k) := by
  intro k
  induction k with
  | zero => exact fun _ => ReflTransGen.refl
  | succ k ih =>
    exact fun hk => ReflTransGen.tail (ih (by omega))
      ⟨hadj k (by omega), hS k (by omega), hS (k + 1) hk⟩

/-- A path can be listed as a sequence of adjacent points of its set. -/
theorem Reach.exists_sequence {S : Set (ℤ × ℤ)} {a b : ℤ × ℤ} (ha : a ∈ S) (h : Reach S a b) :
    ∃ n, ∃ f : ℕ → ℤ × ℤ, f 0 = a ∧ f n = b ∧ (∀ k ≤ n, f k ∈ S) ∧
      ∀ k < n, Adj (f k) (f (k + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => a, rfl, rfl, fun _ _ => ha, fun k hk => absurd hk (by omega)⟩
  | @tail b c _ hq ih =>
    obtain ⟨n, f, hf0, hfn, hfS, hfA⟩ := ih
    refine ⟨n + 1, fun k => if k ≤ n then f k else c, ?_, ?_, ?_, ?_⟩
    · simp [hf0]
    · simp
    · intro k hk
      by_cases hkn : k ≤ n
      · simpa [hkn] using hfS k hkn
      · simpa [hkn] using hq.2.2
    · intro k hk
      by_cases hkn : k + 1 ≤ n
      · have hk' : k ≤ n := by omega
        simpa [hkn, hk'] using hfA k (by omega)
      · have hk' : k = n := by omega
        subst hk'
        simpa [hfn] using hq.1

/-! ### Chains below lattice paths -/

section Step

variable {M : Type*} [AddCommGroup M]

/-- The value of the `e`-directed one-cochain `c` on the step from `q` to `q'`: `c q` forwards
along `e`, minus `c q'` backwards, zero in other directions. -/
def step (e : ℤ × ℤ) (c : ℤ × ℤ → M) (q q' : ℤ × ℤ) : M :=
  if q' = q + e then c q else if q = q' + e then -c q' else 0

/-- A step cochain is unchanged by a translation that fixes its values at the two ends. -/
theorem step_add_right {e w q q' : ℤ × ℤ} {c : ℤ × ℤ → M} (hq : c (q + w) = c q)
    (hq' : c (q' + w) = c q') : step e c (q + w) (q' + w) = step e c q q' := by
  simp only [step, add_right_comm _ w e, add_left_inj, hq, hq']

/-- The value of a step cochain on a step against its unit vector. -/
theorem step_back {e q : ℤ × ℤ} (he : e ≠ 0) (c : ℤ × ℤ → M) : step e c (q + e) q = -c q := by
  have h : q ≠ q + e + e := by
    intro h
    apply he
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at h ⊢
    omega
  simp [step, h]

/-- The difference of the sums of a step cochain over a translated path and over the path. -/
def twist (e : ℤ × ℤ) (c : ℤ × ℤ → M) (w : ℤ × ℤ) (f : ℕ → ℤ × ℤ) (n : ℕ) : M :=
  ∑ k ∈ Finset.range n, (step e c (f k + w) (f (k + 1) + w) - step e c (f k) (f (k + 1)))

end Step

/-- The sum of a function on the cells of the column of `q` below `q` and above height `y₀`. -/
def colSum (y₀ : ℤ) (q : ℤ × ℤ) : (ℤ × ℤ → ℤ) →ₗ[ℤ] ℤ :=
  ∑ t ∈ Finset.range (q.2 - y₀).toNat, LinearMap.proj (q.1, y₀ + t)

/-- The column sum, evaluated. -/
theorem colSum_apply (y₀ : ℤ) (q : ℤ × ℤ) (F : ℤ × ℤ → ℤ) :
    colSum y₀ q F = ∑ t ∈ Finset.range (q.2 - y₀).toNat, F (q.1, y₀ + t) := by
  simp [colSum]

/-- A linear step cochain, evaluated. -/
theorem step_apply (e : ℤ × ℤ) (c : ℤ × ℤ → (ℤ × ℤ → ℤ) →ₗ[ℤ] ℤ) (q q' : ℤ × ℤ)
    (F : ℤ × ℤ → ℤ) : step e c q q' F = step e (fun z => c z F) q q' := by
  unfold step
  split_ifs <;> simp

/-- A linear twist, evaluated. -/
theorem twist_apply (e w : ℤ × ℤ) (c : ℤ × ℤ → (ℤ × ℤ → ℤ) →ₗ[ℤ] ℤ) (f : ℕ → ℤ × ℤ) (n : ℕ)
    (F : ℤ × ℤ → ℤ) : twist e c w f n F = twist e (fun z => c z F) w f n := by
  simp [twist, step_apply]

/-- The chain below the parallelogram path with sides `f` and `g`: the cells below `g` translated
by `v`, minus those below `g`, minus the same difference for `f` and `u`. -/
def loopChain (y₀ : ℤ) (u v : ℤ × ℤ) (f : ℕ → ℤ × ℤ) (n : ℕ) (g : ℕ → ℤ × ℤ) (m : ℕ) :
    (ℤ × ℤ → ℤ) →ₗ[ℤ] ℤ :=
  twist (1, 0) (colSum y₀) v g m - twist (1, 0) (colSum y₀) u f n

/-- The cells in the column below a point of the window lie in the window. -/
theorem mk_mem_box {R : ℤ} {q : ℤ × ℤ} (hq : q ∈ box R) {t : ℕ} (ht : t ≤ (q.2 - -R).toNat) :
    (q.1, -R + (t : ℤ)) ∈ box R := by
  rw [mem_box] at *
  simp only [abs_le] at *
  omega

section Cycle

variable {P Eh Ev : Type*} {p : ℤ × ℤ → P}

/-- A twist of a cochain which on every step is the differential of `G` minus a cochain fixed by
the translation is the difference of the increments of `G`. -/
theorem twist_eq_of_step {S : Set (ℤ × ℤ)} {e e' w : ℤ × ℤ} {c b : ℤ × ℤ → ℤ} {G : ℤ × ℤ → ℤ}
    {f : ℕ → ℤ × ℤ} {n : ℕ}
    (hstep : ∀ q q', Adj q q' → q ∈ S → q' ∈ S →
      step e c q q' = G q' - G q + step e' b q q')
    (hfS : ∀ k ≤ n, f k ∈ S ∧ f k + w ∈ S) (hadj : ∀ k < n, Adj (f k) (f (k + 1)))
    (hb : ∀ k ≤ n, b (f k + w) = b (f k)) :
    twist e c w f n = G (f n + w) - G (f n) - (G (f 0 + w) - G (f 0)) := by
  rw [← Finset.sum_range_sub (fun k => G (f k + w) - G (f k)) n]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < n := Finset.mem_range.1 hk
  have h0 := hfS k hk'.le
  have h1 := hfS (k + 1) hk'
  rw [hstep _ _ ((hadj k hk').add_right w) h0.2 h1.2, hstep _ _ (hadj k hk') h0.1 h1.1,
    step_add_right (hb k hk'.le) (hb (k + 1) hk')]
  ring

variable (top bottom : P → Eh) (left right : P → Ev) {R : ℤ}

/-- The column sum of the vertical boundary is a difference of values at its two ends. -/
theorem colSum_vertical_boundary
    (htop : ∀ z, z ∈ box R → z + (0, 1) ∈ box R → top (p z) = bottom (p (z + (0, 1))))
    (g : Eh → ℤ) {q : ℤ × ℤ} (hq : q ∈ box R) :
    colSum (-R) q (fun z => g (top (p z)) - g (bottom (p z))) =
      g (bottom (p q)) - g (bottom (p (q.1, -R))) := by
  rw [colSum_apply]
  have hq' : q = (q.1, -R + (((q.2 - -R).toNat : ℕ) : ℤ)) := by
    rw [mem_box, abs_le, abs_le] at hq
    refine Prod.ext rfl ?_
    simp only
    omega
  conv_rhs => rw [hq']
  rw [show g (bottom (p (q.1, -R))) = g (bottom (p (q.1, -R + ((0 : ℕ) : ℤ)))) by simp,
    ← Finset.sum_range_sub (fun t : ℕ => g (bottom (p (q.1, -R + (t : ℤ)))))]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t < (q.2 - -R).toNat := Finset.mem_range.1 ht
  have e : ((q.1, -R + (t : ℤ)) + (0, 1) : ℤ × ℤ) = (q.1, -R + ((t + 1 : ℕ) : ℤ)) := by
    ext <;> simp; ring
  rw [htop _ (mk_mem_box hq ht'.le) (by rw [e]; exact mk_mem_box hq ht'), e]

/-- A closed parallelogram path whose sides are periodic gives a cycle on the patches with total
coefficient `det (v, u)`. -/
theorem exists_cycle_of_two_periods [Fintype P] [DecidableEq P]
    (htop : ∀ z, z ∈ box R → z + (0, 1) ∈ box R → top (p z) = bottom (p (z + (0, 1))))
    (hright : ∀ z, z ∈ box R → z + (1, 0) ∈ box R → right (p z) = left (p (z + (1, 0))))
    {a u v : ℤ × ℤ} (f : ℕ → ℤ × ℤ) (n : ℕ) (hf0 : f 0 = a) (hfn : f n = a + v)
    (hf : ∀ k ≤ n, f k ∈ box R ∧ f k + u ∈ box R ∧ p (f k + u) = p (f k))
    (hfA : ∀ k < n, Adj (f k) (f (k + 1)))
    (g : ℕ → ℤ × ℤ) (m : ℕ) (hg0 : g 0 = a) (hgm : g m = a + u)
    (hg : ∀ k ≤ m, g k ∈ box R ∧ g k + v ∈ box R ∧ p (g k + v) = p (g k))
    (hgA : ∀ k < m, Adj (g k) (g (k + 1)))
    (hdet : v.1 * u.2 - v.2 * u.1 ≠ 0) :
    ∃ c : P → ℤ, (∀ x, c x ≠ 0 → ∃ z ∈ box R, p z = x) ∧ ∑ x, c x ≠ 0 ∧
      (∀ φ : Eh → ℤ, ∑ x, c x * (φ (top x) - φ (bottom x)) = 0) ∧
      ∀ φ : Ev → ℤ, ∑ x, c x * (φ (right x) - φ (left x)) = 0 := by
  set K := loopChain (-R) u v f n g m with hK
  have hlin : ∀ φ : P → ℤ,
      ∑ x, K (fun z => if p z = x then 1 else 0) * φ x = K (fun z => φ (p z)) := by
    intro φ
    have hφ : (fun z => φ (p z)) = ∑ x, φ x • fun z => (if p z = x then 1 else 0 : ℤ) := by
      funext z
      simp [Finset.sum_apply]
    rw [hφ, map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨fun x => K (fun z => if p z = x then 1 else 0), ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_contra hne
    push Not at hne
    have hcol : ∀ q ∈ box R, colSum (-R) q (fun z => if p z = x then 1 else 0) = 0 := by
      intro q hq
      rw [colSum_apply]
      exact Finset.sum_eq_zero fun t ht =>
        if_neg (hne _ (mk_mem_box hq (Finset.mem_range.1 ht).le))
    apply hx
    simp only [hK, loopChain, LinearMap.sub_apply, twist_apply]
    rw [twist_eq_of_step (S := {q | q ∈ box R}) (G := 0) (b := 0) (e' := (0, 1)),
      twist_eq_of_step (S := {q | q ∈ box R}) (G := 0) (b := 0) (e' := (0, 1))]
    · simp
    all_goals first
      | exact fun k hk => ⟨(hf k hk).1, (hf k hk).2.1⟩
      | exact fun k hk => ⟨(hg k hk).1, (hg k hk).2.1⟩
      | exact hfA
      | exact hgA
      | exact fun _ _ => rfl
      | skip
    all_goals
      intro q q' _ hq hq'
      unfold step
      split_ifs <;> simp [hcol q hq, hcol q' hq']
  · have hone := hlin fun _ => 1
    simp only [mul_one] at hone
    rw [hone]
    have hcol : ∀ q ∈ box R, colSum (-R) q (fun _ => 1) = q.2 + R := by
      intro q hq
      rw [colSum_apply]
      rw [mem_box, abs_le, abs_le] at hq
      simp
      omega
    have hval : ∀ (w : ℤ × ℤ) (f : ℕ → ℤ × ℤ) (n : ℕ),
        (∀ k ≤ n, f k ∈ box R ∧ f k + w ∈ box R) → (∀ k < n, Adj (f k) (f (k + 1))) →
        twist (1, 0) (fun z => colSum (-R) z (fun _ => 1)) w f n = w.2 * ((f n).1 - (f 0).1) := by
      intro w f n hS hA
      rw [mul_sub, ← Finset.sum_range_sub (fun k => w.2 * (f k).1) n]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < n := Finset.mem_range.1 hk
      have h0 := hS k hk'.le
      have h1 := hS (k + 1) hk'
      have hw : ∀ q q' : ℤ × ℤ, q ∈ box R → q' ∈ box R → Adj q q' →
          step (1, 0) (fun z => colSum (-R) z (fun _ => 1)) q q' = (q.2 + R) * (q'.1 - q.1) := by
        intro q q' hq hq' hqq
        rcases hqq with h | h | h | h
        · subst h; simp [step, hcol q hq]
        · subst h
          rw [step_back (by simp)]
          simp [hcol q' hq']
        · subst h; simp [step, Prod.ext_iff]
        · subst h; simp [step, Prod.ext_iff]
      rw [hw _ _ h0.2 h1.2 ((hA k hk').add_right w), hw _ _ h0.1 h1.1 (hA k hk')]
      simp only [Prod.fst_add, Prod.snd_add]
      ring
    simp only [hK, loopChain, LinearMap.sub_apply, twist_apply]
    rw [hval v g m (fun k hk => ⟨(hg k hk).1, (hg k hk).2.1⟩) hgA,
      hval u f n (fun k hk => ⟨(hf k hk).1, (hf k hk).2.1⟩) hfA, hf0, hfn, hg0, hgm]
    simp only [Prod.fst_add, add_sub_cancel_left]
    intro h0
    apply hdet
    rw [show v.1 * u.2 - v.2 * u.1 = -(v.2 * u.1 - u.2 * v.1) by ring, h0, neg_zero]
  · intro φ
    rw [hlin fun x => φ (top x) - φ (bottom x)]
    set base : ℤ → ℤ := fun x => φ (bottom (p (x, -R))) with hbase
    set G : ℤ × ℤ → ℤ := fun q => -∑ t ∈ Finset.range (q.1 + R).toNat, base (-R + t) with hG
    have hstep : ∀ q q', Adj q q' → q ∈ {q | q ∈ box R} → q' ∈ {q | q ∈ box R} →
        step (1, 0) (fun z => colSum (-R) z (fun z => φ (top (p z)) - φ (bottom (p z)))) q q' =
          G q' - G q + step (1, 0) (fun z => φ (bottom (p z))) q q' := by
      intro q q' hqq (hq : q ∈ box R) (hq' : q' ∈ box R)
      have hinc : ∀ z ∈ box R, G (z + (1, 0)) - G z = -φ (bottom (p (z.1, -R))) := by
        intro z hz
        rw [mem_box, abs_le, abs_le] at hz
        have e1 : ((z + (1, 0) : ℤ × ℤ).1 + R).toNat = (z.1 + R).toNat + 1 := by simp; omega
        have e2 : -R + (((z.1 + R).toNat : ℕ) : ℤ) = z.1 := by omega
        simp only [hG, e1, Finset.sum_range_succ, e2, hbase]
        ring
      rcases hqq with h | h | h | h
      · subst h
        rw [hinc q hq]
        simp only [step, if_true]
        rw [colSum_vertical_boundary top bottom htop φ hq]
        ring
      · subst h
        rw [step_back (by simp), step_back (by simp),
          colSum_vertical_boundary top bottom htop φ hq']
        have h := hinc q' hq'
        linarith
      · subst h; simp [step, hG, Prod.ext_iff]
      · subst h; simp [step, hG, Prod.ext_iff]
    simp only [hK, loopChain, LinearMap.sub_apply, twist_apply]
    rw [twist_eq_of_step hstep (fun k hk => ⟨(hg k hk).1, (hg k hk).2.1⟩) hgA
        (fun k hk => by simp [(hg k hk).2.2]),
      twist_eq_of_step hstep (fun k hk => ⟨(hf k hk).1, (hf k hk).2.1⟩) hfA
        (fun k hk => by simp [(hf k hk).2.2]), hf0, hfn, hg0, hgm, add_right_comm a v u]
    ring
  · intro φ
    rw [hlin fun x => φ (right x) - φ (left x)]
    set A : ℤ × ℤ → ℤ := fun q => colSum (-R) q (fun z => φ (left (p z))) with hA
    have hstep : ∀ q q', Adj q q' → q ∈ {q | q ∈ box R} → q' ∈ {q | q ∈ box R} →
        step (1, 0) (fun z => colSum (-R) z (fun z => φ (right (p z)) - φ (left (p z)))) q q' =
          A q' - A q + step (0, 1) (fun z => -φ (left (p z))) q q' := by
      intro q q' hqq (hq : q ∈ box R) (hq' : q' ∈ box R)
      have hx : ∀ z ∈ box R, z + (1, 0) ∈ box R →
          colSum (-R) z (fun z => φ (right (p z)) - φ (left (p z))) = A (z + (1, 0)) - A z := by
        intro z hz hz'
        simp only [hA, colSum_apply, Prod.snd_add, add_zero, Prod.fst_add, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t ht => ?_
        have e : ((z.1, -R + (t : ℤ)) + (1, 0) : ℤ × ℤ) = (z.1 + 1, -R + (t : ℤ)) := by simp
        have ht' := (Finset.mem_range.1 ht).le
        rw [hright _ (mk_mem_box hz ht') (by
          rw [e]
          have := mk_mem_box hz' (t := t) (by simpa using ht')
          simpa using this), e]
      have hy : ∀ z ∈ box R, A (z + (0, 1)) - A z = φ (left (p z)) := by
        intro z hz
        rw [mem_box, abs_le, abs_le] at hz
        have e1 : ((z + (0, 1) : ℤ × ℤ).2 - -R).toNat = (z.2 - -R).toNat + 1 := by simp; omega
        have e2 : -R + (((z.2 - -R).toNat : ℕ) : ℤ) = z.2 := by omega
        simp only [hA, colSum_apply, e1, Finset.sum_range_succ, Prod.fst_add, add_zero, e2]
        simp
      rcases hqq with h | h | h | h
      · subst h
        simp [step, hx q hq hq', Prod.ext_iff]
      · subst h
        rw [step_back (by simp), hx q' hq' hq]
        simp [step, Prod.ext_iff]
      · subst h
        simp [step, Prod.ext_iff, hy q hq]
      · subst h
        rw [step_back (by simp)]
        simp [step, Prod.ext_iff]
        linarith [hy q' hq']
    simp only [hK, loopChain, LinearMap.sub_apply, twist_apply]
    rw [twist_eq_of_step hstep (fun k hk => ⟨(hg k hk).1, (hg k hk).2.1⟩) hgA
        (fun k hk => by simp [(hg k hk).2.2]),
      twist_eq_of_step hstep (fun k hk => ⟨(hf k hk).1, (hf k hk).2.1⟩) hfA
        (fun k hk => by simp [(hf k hk).2.2]), hf0, hfn, hg0, hgm, add_right_comm a v u]
    ring

end Cycle

end LowDimensionalTopology.EuclideanWindow
