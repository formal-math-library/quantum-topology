import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Arms of the tube round a lattice polygon

Near each lattice point of a polygon with unit steps a tube of half-width `ε` is the union of two
boxes, one along each step there, cut off at points inside the steps. The outside of such a union
meets every ray from the lattice point once, and the unions at two lattice points meet only where
one step is cut.

## Main results

* `Canon.GridExterior.eq_one_of_ray`
* `Canon.GridExterior.IsTubeData.eq_one_of_corners`
* `Canon.GridExterior.IsTubeData.section_disjoint`
-/

noncomputable section

namespace Canon.GridExterior

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The real point of a lattice point. -/
def latticePoint (p : Fin 3 → ℤ) : E := WithLp.toLp 2 fun i => (p i : ℝ)

/-- A signed unit vector of the lattice. -/
def IsUnitStep (d : Fin 3 → ℤ) : Prop :=
  ∃ a, (d a = 1 ∨ d a = -1) ∧ ∀ i, i ≠ a → d i = 0

/-- The lower bounds on the offsets from the lattice point of the box of half-width `ε` along `d`
of length `τ`. -/
def armLower (ε τ : ℝ) (d : Fin 3 → ℤ) (i : Fin 3) : ℝ := if d i = -1 then -τ else -ε

/-- The upper bounds on the offsets from the lattice point of the box along `d` of length `τ`. -/
def armUpper (ε τ : ℝ) (d : Fin 3 → ℤ) (i : Fin 3) : ℝ := if d i = 1 then τ else ε

/-- The closed box of half-width `ε` round the step of length `τ` from `p` along `d`. -/
def arm (ε τ : ℝ) (p d : Fin 3 → ℤ) : Set E :=
  {y | ∀ i, y i - p i ∈ Set.Icc (armLower ε τ d i) (armUpper ε τ d i)}

/-- Its interior. -/
def openArm (ε τ : ℝ) (p d : Fin 3 → ℤ) : Set E :=
  {y | ∀ i, y i - p i ∈ Set.Ioo (armLower ε τ d i) (armUpper ε τ d i)}

/-- The outside of the union of the two arms at a lattice point. -/
def cornerBoundary (ε τ τ' : ℝ) (p d d' : Fin 3 → ℤ) : Set E :=
  (arm ε τ p d ∪ arm ε τ' p d') \ (openArm ε τ p d ∪ openArm ε τ' p d')

variable {ε τ τ' : ℝ} {p q d d' e e' : Fin 3 → ℤ} {y : E}

/-- The bounds of an arm lie on the two sides of zero. -/
theorem arm_bounds (hε : 0 < ε) (hτ : 0 < τ) (i : Fin 3) :
    armLower ε τ d i < 0 ∧ 0 < armUpper ε τ d i := by
  unfold armLower armUpper
  constructor <;> split_ifs <;> linarith

/-- The points between the lattice point and a point of an arm are in the open arm. -/
theorem mem_openArm_of_mem (hε : 0 < ε) (hτ : 0 < τ) (hy : y ∈ arm ε τ p d) {s : ℝ} (hs : 0 ≤ s)
    (hs' : s < 1) : latticePoint p + s • (y - latticePoint p) ∈ openArm ε τ p d := fun i => by
  obtain ⟨hl, hu⟩ := arm_bounds (d := d) hε hτ i
  obtain ⟨h₁, h₂⟩ := hy i
  simp only [latticePoint, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    Set.mem_Ioo, add_sub_cancel_left]
  constructor
  · nlinarith
  · nlinarith

/-- A ray from the lattice point meets the outside of its arms once. -/
theorem eq_one_of_ray (hε : 0 < ε) (hτ : 0 < τ) (hτ' : 0 < τ') {y' : E}
    (hy : y ∈ cornerBoundary ε τ τ' p d d') (hy' : y' ∈ cornerBoundary ε τ τ' p d d')
    {s : ℝ} (hs : 0 ≤ s) (h : y' = latticePoint p + s • (y - latticePoint p)) : s = 1 := by
  have lt : ∀ {y y' : E} {s : ℝ}, y ∈ cornerBoundary ε τ τ' p d d' →
      y' ∈ cornerBoundary ε τ τ' p d d' → 0 ≤ s → s < 1 →
      y' ≠ latticePoint p + s • (y - latticePoint p) := by
    intro y y' s hy hy' hs hs' h
    rcases hy.1 with h' | h'
    · exact hy'.2 (.inl (h ▸ mem_openArm_of_mem hε hτ h' hs hs'))
    · exact hy'.2 (.inr (h ▸ mem_openArm_of_mem hε hτ' h' hs hs'))
  rcases lt_trichotomy s 1 with h₁ | h₁ | h₁
  · exact absurd h (lt hy hy' hs h₁)
  · exact h₁
  · have hs0 : s ≠ 0 := by linarith
    refine absurd ?_ (lt hy' hy (inv_nonneg.2 hs) (inv_lt_one_of_one_lt₀ h₁))
    rw [h, add_sub_cancel_left, inv_smul_smul₀ hs0, add_sub_cancel]

/-- A point of an arm is within `ε` of the step. -/
theorem exists_near_of_mem_arm (hε : 0 < ε) (hd : IsUnitStep d) (hτ : 0 ≤ τ)
    (hy : y ∈ arm ε τ p d) :
    ∃ u ∈ Set.Icc 0 τ, ∀ i, |y i - p i - u * d i| ≤ ε := by
  obtain ⟨a, ha, hi0⟩ := hd
  have hw : -ε ≤ (y a - p a) * d a ∧ (y a - p a) * d a ≤ τ := by
    obtain ⟨h₁, h₂⟩ := hy a
    rcases ha with ha | ha <;> rw [armLower, ha] at h₁ <;> rw [armUpper, ha] at h₂ <;>
      norm_num at h₁ h₂ <;> rw [ha] <;> norm_num <;> constructor <;> linarith
  refine ⟨max 0 ((y a - p a) * d a), ⟨le_max_left _ _, max_le hτ hw.2⟩, fun i => ?_⟩
  obtain ⟨h₁, h₂⟩ := hy i
  rw [abs_le]
  rcases eq_or_ne i a with rfl | hia
  · rcases max_cases 0 ((y i - p i) * (d i : ℝ)) with ⟨e, he⟩ | ⟨e, he⟩ <;> rw [e] <;>
      rcases ha with ha | ha <;> rw [ha] at hw he ⊢ <;> push_cast at hw he ⊢ <;>
      constructor <;> linarith [hw.1, hw.2]
  · rw [armLower, hi0 i hia] at h₁
    rw [armUpper, hi0 i hia] at h₂
    norm_num at h₁ h₂
    rw [hi0 i hia]
    push_cast
    constructor <;> linarith

/-- An integer nearer than one to zero is zero. -/
private theorem int_eq_zero {z : ℤ} (h₁ : (-1 : ℝ) < z) (h₂ : (z : ℝ) < 1) : z = 0 := by
  have : (-1 : ℤ) < z := by exact_mod_cast h₁
  have : z < 1 := by exact_mod_cast h₂
  omega

/-- Unit steps from two lattice points that come within `δ` of each other, short of their far
ends by more than `δ`, are one step seen from its two ends. -/
theorem eq_add_of_near {δ u u' : ℝ} (hδ : δ < 1 / 2) (hd : IsUnitStep d) (hd' : IsUnitStep d')
    (hu : 0 ≤ u) (hu' : u + δ < 1) (hv : 0 ≤ u') (hv' : u' + δ < 1)
    (h : ∀ i, |(p i + u * d i : ℝ) - (q i + u' * d' i)| ≤ δ) (hpq : p ≠ q) :
    q = p + d ∧ d' = -d := by
  obtain ⟨a, ha, hi0⟩ := hd
  obtain ⟨b, hb, hj0⟩ := hd'
  have hi := fun i => abs_le.1 (h i)
  by_cases hab : a = b
  · subst hab
    have hzero : ∀ i, i ≠ a → q i = p i := fun i hia => by
      have := hi i
      rw [hi0 i hia, hj0 i hia] at this
      push_cast at this
      have h0 : q i - p i = 0 := int_eq_zero (by push_cast; linarith) (by push_cast; linarith)
      omega
    have hne : q a ≠ p a := fun e => hpq (funext fun i => by
      rcases eq_or_ne i a with rfl | hia
      exacts [e.symm, (hzero i hia).symm])
    have key : q a = p a + d a ∧ d' a = -d a := by
      have h' := hi a
      have hz : q a - p a ≠ 0 := sub_ne_zero.2 hne
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at h' <;> push_cast at h'
      · exact absurd (int_eq_zero (by push_cast; linarith) (by push_cast; linarith)) hz
      · have : q a - p a - 1 = 0 ∨ q a - p a = 0 := by
          have h₁ : (-1 : ℤ) < q a - p a := by exact_mod_cast (show (-1 : ℝ) < _ by
            push_cast; linarith : (-1 : ℝ) < ((q a - p a : ℤ) : ℝ))
          have h₂ : q a - p a < 2 := by exact_mod_cast (show ((q a - p a : ℤ) : ℝ) < 2 by
            push_cast; linarith)
          omega
        exact ⟨by rw [ha]; omega, by rw [ha, hb]⟩
      · have : q a - p a + 1 = 0 ∨ q a - p a = 0 := by
          have h₁ : (-2 : ℤ) < q a - p a := by exact_mod_cast (show (-2 : ℝ) < _ by
            push_cast; linarith : (-2 : ℝ) < ((q a - p a : ℤ) : ℝ))
          have h₂ : q a - p a < 1 := by exact_mod_cast (show ((q a - p a : ℤ) : ℝ) < 1 by
            push_cast; linarith)
          omega
        exact ⟨by rw [ha]; omega, by rw [ha, hb]; norm_num⟩
      · exact absurd (int_eq_zero (by push_cast; linarith) (by push_cast; linarith)) hz
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩ <;> rcases eq_or_ne i a with rfl | hia
    exacts [key.1, by simp [hzero i hia, hi0 i hia], key.2, by simp [hi0 i hia, hj0 i hia]]
  · refine absurd (funext fun i => ?_) hpq
    suffices q i - p i = 0 by omega
    have h' := hi i
    by_cases hia : i = a
    · subst hia
      rw [hj0 i hab] at h'
      rcases ha with ha | ha <;> rw [ha] at h' <;> push_cast at h' <;>
        exact int_eq_zero (by push_cast; linarith) (by push_cast; linarith)
    rw [hi0 i hia] at h'
    by_cases hib : i = b
    · subst hib
      rcases hb with hb | hb <;> rw [hb] at h' <;> push_cast at h' <;>
        exact int_eq_zero (by push_cast; linarith) (by push_cast; linarith)
    · rw [hj0 i hib] at h'
      push_cast at h'
      exact int_eq_zero (by push_cast; linarith) (by push_cast; linarith)

/-- The coordinate along a signed unit vector. -/
def alongStep (d : Fin 3 → ℤ) (z : E) : ℝ := ∑ i, z i * d i

/-- Along one of its two arms a union of arms reaches no further than that arm. -/
theorem alongStep_le (hε : ε ≤ τ) (hd : IsUnitStep d) (hd' : IsUnitStep d') (hne : d' ≠ d)
    (hy : y ∈ arm ε τ p d ∪ arm ε τ' p d') : alongStep d (y - latticePoint p) ≤ τ := by
  obtain ⟨a, ha, hi0⟩ := hd
  obtain ⟨b, hb, hj0⟩ := hd'
  have hne' : d' a ≠ d a := fun e => hne (funext fun i => by
    obtain rfl : a = b := by
      by_contra hab
      rw [hj0 a hab] at e
      omega
    rcases eq_or_ne i a with rfl | hia
    exacts [e, by rw [hi0 i hia, hj0 i hia]])
  rw [alongStep, Finset.sum_eq_single a (fun i _ hia => by simp [hi0 i hia]) (by simp)]
  simp only [latticePoint, PiLp.sub_apply]
  rcases hy with hy | hy <;> obtain ⟨h₁, h₂⟩ := hy a <;> rcases ha with ha | ha <;>
    simp [ha] at hne' <;> unfold armLower at h₁ <;> unfold armUpper at h₂ <;>
    simp [ha, hne'] at h₁ h₂ <;> simp [ha] <;> linarith

/-- The meridian section of a step, at distance `τ` along it. -/
def stepSection (ε τ : ℝ) (p d : Fin 3 → ℤ) : Set E :=
  {y | ∀ i, |y i - p i - τ * d i| ≤ if d i = 0 then ε else 0}

/-- The centre of a meridian section. -/
def stepPoint (τ : ℝ) (p d : Fin 3 → ℤ) : E :=
  WithLp.toLp 2 fun i => (p i : ℝ) + τ * d i

/-- The centre belongs to the section. -/
theorem stepPoint_mem (hε : 0 ≤ ε) : stepPoint τ p d ∈ stepSection ε τ p d := fun i => by
  simp only [stepPoint, add_sub_cancel_left, sub_self, abs_zero]
  split_ifs <;> linarith

/-- A section is convex. -/
theorem convex_stepSection : Convex ℝ (stepSection ε τ p d) := by
  intro y hy z hz a b ha hb hab i
  have h₁ := abs_le.1 (hy i)
  have h₂ := abs_le.1 (hz i)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have e : ∀ r : ℝ, r = a * r + b * r := fun r => by rw [← add_mul, hab, one_mul]
  rw [abs_le, e (p i : ℝ), e (τ * d i), e (if d i = 0 then ε else 0)]
  constructor <;> nlinarith

/-- A section is on the outside of any union of two arms one of which ends in it. -/
theorem stepSection_subset (hε : 0 < ε) (hτ : ε ≤ τ) (hd : IsUnitStep d) (hne : d' ≠ d)
    (hd' : IsUnitStep d') : stepSection ε τ p d ⊆ cornerBoundary ε τ τ' p d d' := by
  intro y hy
  obtain ⟨a, ha, hi0⟩ := hd
  have hya : y a - p a = τ * d a := by
    have := hy a
    rw [if_neg (by omega), abs_nonpos_iff] at this
    linarith
  refine ⟨.inl fun i => ?_, ?_⟩
  · unfold armLower armUpper
    rcases eq_or_ne i a with rfl | hia
    · rw [hya]
      rcases ha with ha | ha <;> simp [ha] <;> linarith
    · have h := hy i
      rw [hi0 i hia, if_pos rfl, abs_le] at h
      simp only [Int.cast_zero, mul_zero, sub_zero] at h
      simp [hi0 i hia]
      constructor <;> linarith
  rintro (h | h) <;> obtain ⟨h₁, h₂⟩ := h a
  · unfold armLower at h₁
    unfold armUpper at h₂
    rw [hya] at h₁ h₂
    rcases ha with ha | ha <;> simp [ha] at h₁ h₂
  · obtain ⟨b, hb, hj0⟩ := hd'
    have hne' : d' a ≠ d a := fun e => hne (funext fun i => by
      obtain rfl : a = b := by
        by_contra hab
        rw [hj0 a hab] at e
        omega
      rcases eq_or_ne i a with rfl | hia
      exacts [e, by rw [hi0 i hia, hj0 i hia]])
    unfold armLower at h₁
    unfold armUpper at h₂
    rw [hya] at h₁ h₂
    rcases ha with ha | ha <;> simp [ha] at hne' h₁ h₂ <;> simp [hne'] at h₁ h₂ <;> linarith

/-- A closed lattice polygon with unit steps, a half-width `ε` and a cut `τ k` on every step. -/
structure IsTubeData (n : ℕ) (v : ℕ → Fin 3 → ℤ) (ε : ℝ) (τ : ℕ → ℝ) : Prop where
  three_le : 3 ≤ n
  periodic : ∀ k, v (k + n) = v k
  injOn : Set.InjOn v (Set.Iio n)
  isUnitStep : ∀ k, IsUnitStep (v (k + 1) - v k)
  eps_pos : 0 < ε
  eps_lt : 4 * ε < 1
  cut_mem : ∀ k, τ k ∈ Set.Ioo (2 * ε) (1 - 2 * ε)
  cut_periodic : ∀ k, τ (k + n) = τ k

/-- The outside of the two arms at the vertex `k + 1`, between the cuts `k` and `k + 1`. -/
def corner (v : ℕ → Fin 3 → ℤ) (ε : ℝ) (τ : ℕ → ℝ) (k : ℕ) : Set E :=
  cornerBoundary ε (τ (k + 1)) (1 - τ k) (v (k + 1)) (v (k + 2) - v (k + 1)) (v k - v (k + 1))

/-- The section at the cut `k`. -/
def meridianSection (v : ℕ → Fin 3 → ℤ) (ε : ℝ) (τ : ℕ → ℝ) (k : ℕ) : Set E :=
  stepSection ε (τ k) (v k) (v (k + 1) - v k)

namespace IsTubeData

variable {n : ℕ} {v : ℕ → Fin 3 → ℤ} {cut : ℕ → ℝ} {j k : ℕ}

/-- Vertices agree only periodically. -/
theorem mod_eq (h : IsTubeData n v ε cut) (e : v j = v k) : j % n = k % n := by
  have hp : Function.Periodic v n := h.periodic
  have hn := h.three_le
  refine h.injOn (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) ?_
  rw [hp.map_mod_nat, hp.map_mod_nat, e]

/-- A period is longer than two steps. -/
theorem add_two_ne (h : IsTubeData n v ε cut) (k : ℕ) : (k + 2) % n ≠ k % n := fun e => by
  have h2 : (2 : ℕ) % n = 0 % n := Nat.ModEq.add_left_cancel' k e
  have := h.three_le
  rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h2
  omega

/-- Corners are periodic. -/
theorem corner_mod (h : IsTubeData n v ε cut) (k : ℕ) :
    corner v ε cut (k % n) = corner v ε cut k := by
  have hp : Function.Periodic v n := h.periodic
  have hc : Function.Periodic cut n := h.cut_periodic
  simp only [corner]
  rw [hp.map_mod_nat, hc.map_mod_nat, ← hp.map_mod_nat (k % n + 1), ← hp.map_mod_nat (k % n + 2),
    ← hc.map_mod_nat (k % n + 1), Nat.mod_add_mod, Nat.mod_add_mod, hp.map_mod_nat,
    hp.map_mod_nat, hc.map_mod_nat]

/-- Sections are periodic. -/
theorem meridianSection_mod (h : IsTubeData n v ε cut) (k : ℕ) :
    meridianSection v ε cut (k % n) = meridianSection v ε cut k := by
  have hp : Function.Periodic v n := h.periodic
  have hc : Function.Periodic cut n := h.cut_periodic
  simp only [meridianSection]
  rw [hp.map_mod_nat, hc.map_mod_nat, ← hp.map_mod_nat (k % n + 1), Nat.mod_add_mod,
    hp.map_mod_nat]

/-- Two steps at a vertex are not the same. -/
theorem back_ne (h : IsTubeData n v ε cut) (k : ℕ) :
    v k - v (k + 1) ≠ v (k + 2) - v (k + 1) := fun e => by
  exact h.add_two_ne k (h.mod_eq (sub_left_injective e)).symm

/-- The step back is a unit step too. -/
theorem isUnitStep_back (h : IsTubeData n v ε cut) (k : ℕ) : IsUnitStep (v k - v (k + 1)) := by
  obtain ⟨a, ha, h0⟩ := h.isUnitStep k
  simp only [Pi.sub_apply] at ha h0
  refine ⟨a, ?_, fun i hi => ?_⟩
  · simp only [Pi.sub_apply]; omega
  · simp only [Pi.sub_apply]; have := h0 i hi; omega

/-- A section lies on the outside of the arms at both its ends. -/
theorem meridianSection_subset (h : IsTubeData n v ε cut) (k : ℕ) :
    meridianSection v ε cut (k + 1) ⊆ corner v ε cut k ∧
      meridianSection v ε cut k ⊆ corner v ε cut k := by
  have h₁ := h.cut_mem (k + 1)
  have h₂ := h.cut_mem k
  have hε := h.eps_pos
  refine ⟨stepSection_subset hε (by linarith [h₁.1]) (h.isUnitStep (k + 1)) (h.back_ne k)
    (h.isUnitStep_back k), fun y hy => ?_⟩
  have hy' : y ∈ stepSection ε (1 - cut k) (v (k + 1)) (v k - v (k + 1)) := fun i => by
    have := hy i
    simp only [Pi.sub_apply, sub_eq_zero] at this ⊢
    push_cast at this ⊢
    rw [if_congr eq_comm rfl rfl] at this
    rwa [show y i - v (k + 1) i - (1 - cut k) * (v k i - v (k + 1) i) =
      y i - v k i - cut k * (v (k + 1) i - v k i) by ring]
  have := stepSection_subset (τ' := cut (k + 1)) hε (by linarith [h₂.2]) (h.isUnitStep_back k)
    (h.back_ne k).symm (h.isUnitStep (k + 1)) hy'
  rwa [corner, cornerBoundary, Set.union_comm, Set.union_comm (openArm _ _ _ _)]

/-- Two sections that share a point are one. -/
theorem section_disjoint (h : IsTubeData n v ε cut) (hj : y ∈ meridianSection v ε cut j)
    (hk : y ∈ meridianSection v ε cut k) : j % n = k % n := by
  have hε := h.eps_pos
  have hcj := h.cut_mem j
  have hck := h.cut_mem k
  have near : ∀ {l : ℕ}, y ∈ meridianSection v ε cut l → ∀ i,
      |y i - v l i - cut l * ((v (l + 1) - v l) i : ℤ)| ≤ ε := fun hl i =>
    (hl i).trans (by split_ifs <;> linarith)
  by_contra hne
  obtain ⟨e₁, e₂⟩ := eq_add_of_near (δ := 2 * ε) (u := cut j) (u' := cut k)
    (by linarith [h.eps_lt]) (h.isUnitStep j)
    (h.isUnitStep k) (by linarith [hcj.1]) (by linarith [hcj.2]) (by linarith [hck.1])
    (by linarith [hck.2]) (fun i => abs_le.2 (by
      have := abs_le.1 (near hj i)
      have := abs_le.1 (near hk i)
      constructor <;> linarith))
    fun e => hne (h.mod_eq e)
  have e₃ : v k = v (j + 1) := by rw [e₁]; abel
  have e₄ : v (k + 1) = v j := by rw [e₃] at e₂; linear_combination (norm := abel) e₂
  exact h.add_two_ne j ((Nat.ModEq.add_right 1 (h.mod_eq e₃).symm).trans (h.mod_eq e₄))

/-- Cones from two vertices on the outsides of their arms meet only in the section between, in
points that are not drawn towards the vertices. -/
theorem eq_one_of_corners (h : IsTubeData n v ε cut) (hjk : j % n ≠ k % n) {z : E}
    (hy : y ∈ corner v ε cut j) (hz : z ∈ corner v ε cut k) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (e : latticePoint (v (j + 1)) + s • (y - latticePoint (v (j + 1))) =
      latticePoint (v (k + 1)) + t • (z - latticePoint (v (k + 1)))) :
    s = 1 ∧ t = 1 ∧ ∃ l, (l % n = j % n ∨ l % n = (j + 1) % n) ∧
      (l % n = k % n ∨ l % n = (k + 1) % n) ∧ y ∈ meridianSection v ε cut l := by
  have hn := h.three_le
  have hε := h.eps_pos
  set P := latticePoint (v (j + 1)) + s • (y - latticePoint (v (j + 1))) with hP
  have shrink : ∀ {τ : ℝ} {p d : Fin 3 → ℤ} {y : E} {s : ℝ}, 0 < τ → s ∈ Set.Icc (0 : ℝ) 1 →
      y ∈ arm ε τ p d → latticePoint p + s • (y - latticePoint p) ∈ arm ε τ p d := by
    intro τ p d y s hτ hs hy
    rcases hs.2.lt_or_eq with h' | h'
    · intro i; exact Set.Ioo_subset_Icc_self (mem_openArm_of_mem hε hτ hy hs.1 h' i)
    · rw [h', one_smul, add_sub_cancel]; exact hy
  -- which arm of which vertex holds the common point
  have arms : ∀ {m : ℕ} {y : E} {s : ℝ}, y ∈ corner v ε cut m → s ∈ Set.Icc (0 : ℝ) 1 →
      ∃ D, IsUnitStep D ∧ ∃ u : ℝ, 0 ≤ u ∧ u + 2 * ε < 1 ∧
        (∀ i, |(latticePoint (v (m + 1)) + s • (y - latticePoint (v (m + 1)))) i -
          v (m + 1) i - u * D i| ≤ ε) ∧
        ((D = v (m + 2) - v (m + 1) ∧
            latticePoint (v (m + 1)) + s • (y - latticePoint (v (m + 1))) ∈
              arm ε (cut (m + 1)) (v (m + 1)) D) ∨
          (D = v m - v (m + 1) ∧
            latticePoint (v (m + 1)) + s • (y - latticePoint (v (m + 1))) ∈
              arm ε (1 - cut m) (v (m + 1)) D)) := by
    intro m y s hy hs
    have h₁ := h.cut_mem (m + 1)
    have h₂ := h.cut_mem m
    rcases hy.1 with hy' | hy'
    · have := shrink (by linarith [h₁.1]) hs hy'
      obtain ⟨u, hu, hu'⟩ := exists_near_of_mem_arm hε (h.isUnitStep (m + 1))
        (by linarith [h₁.1]) this
      exact ⟨_, h.isUnitStep (m + 1), u, hu.1,
        by linarith [hu.2, h₁.2], hu', .inl ⟨rfl, this⟩⟩
    · have := shrink (by linarith [h₂.2]) hs hy'
      obtain ⟨u, hu, hu'⟩ := exists_near_of_mem_arm hε (h.isUnitStep_back m)
        (by linarith [h₂.2]) this
      exact ⟨_, h.isUnitStep_back m, u, hu.1,
        by linarith [hu.2, h₂.1], hu', .inr ⟨rfl, this⟩⟩
  obtain ⟨D, hD, u, hu, hu', hPu, hPD⟩ := arms hy hs
  obtain ⟨D', hD', u', hw, hw', hPw, hPD'⟩ := arms hz ht
  rw [← e] at hPw hPD'
  rw [← hP] at hPu hPD
  obtain ⟨e₁, e₂⟩ := eq_add_of_near (δ := 2 * ε) (by linarith [h.eps_lt]) hD hD' hu hu' hw hw'
    (fun i => abs_le.2 (by
      have := abs_le.1 (hPu i)
      have := abs_le.1 (hPw i)
      constructor <;> linarith))
    fun e' => hjk (Nat.ModEq.add_right_cancel' 1 (h.mod_eq e'))
  -- the two vertices are joined by the step `l`
  have step : ∀ {a b : ℕ} {y z : E} {s t : ℝ}, y ∈ corner v ε cut a → z ∈ corner v ε cut b →
      s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      latticePoint (v (a + 1)) + s • (y - latticePoint (v (a + 1))) =
        latticePoint (v (b + 1)) + t • (z - latticePoint (v (b + 1))) →
      latticePoint (v (a + 1)) + s • (y - latticePoint (v (a + 1))) ∈
        arm ε (cut (a + 1)) (v (a + 1)) (v (a + 2) - v (a + 1)) →
      b % n = (a + 1) % n → s = 1 ∧ t = 1 ∧ y ∈ meridianSection v ε cut (a + 1) := by
    intro a b y z s t hy hz hs ht e hPa hb
    have hp : Function.Periodic v n := h.periodic
    have hpc : Function.Periodic cut n := h.cut_periodic
    have eb : ∀ i, v (b + i) = v (a + 1 + i) := fun i => by
      rw [← hp.map_mod_nat, Nat.add_mod, hb, ← Nat.add_mod, hp.map_mod_nat]
    have ecb : cut b = cut (a + 1) := by rw [← hpc.map_mod_nat, hb, hpc.map_mod_nat]
    have eb₁ : v (b + 1) = v (a + 2) := eb 1
    have hca := h.cut_mem (a + 1)
    set P := latticePoint (v (a + 1)) + s • (y - latticePoint (v (a + 1))) with hP
    set d := v (a + 2) - v (a + 1) with hd
    have hdu : IsUnitStep d := h.isUnitStep (a + 1)
    have hy₁ := alongStep_le (by linarith [hca.1]) hdu (h.isUnitStep_back a) (h.back_ne a) hy.1
    have hz₁ := alongStep_le (d := v b - v (b + 1)) (τ := 1 - cut b) (by
      rw [ecb]; linarith [hca.2]) (h.isUnitStep_back b) (h.isUnitStep (b + 1))
      (h.back_ne b).symm (Set.union_comm _ _ ▸ hz.1)
    obtain ⟨c, hc, hc0⟩ := hdu
    have sum1 : ∀ w : E, alongStep d w = w c * d c := fun w => by
      rw [alongStep, Finset.sum_eq_single c (fun i _ hic => by simp [hc0 i hic]) (by simp)]
    have hvb : v b - v (b + 1) = -d := by rw [show v b = v (a + 1) from eb 0, eb₁, hd]; abel
    have sum2 : ∀ w : E, alongStep (v b - v (b + 1)) w = -(w c * d c) := fun w => by
      rw [hvb, ← sum1, alongStep, alongStep, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp
    rw [sum1] at hy₁
    rw [sum2, ecb, eb₁] at hz₁
    rw [eb₁] at e
    have ec := congrArg (fun w : E => w c) e
    have hPc : P c = v (a + 1) c + s * (y c - v (a + 1) c) := by simp [P, latticePoint]
    simp only [latticePoint, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      hPc] at ec
    simp only [latticePoint, PiLp.sub_apply] at hy₁ hz₁
    have hdc : (v (a + 2) c : ℝ) = v (a + 1) c + d c := by simp [hd]
    have hD2 : (d c : ℝ) * d c = 1 := by rcases hc with hc | hc <;> simp [hc]
    rw [hdc] at ec hz₁
    have ec' : s * ((y c - v (a + 1) c) * d c) =
        1 - t * -((z c - (v (a + 1) c + d c)) * d c) := by
      linear_combination (d c : ℝ) * ec + hD2
    have hs₁ : s * ((y c - v (a + 1) c) * d c) ≤ s * cut (a + 1) :=
      mul_le_mul_of_nonneg_left hy₁ hs.1
    have ht₁ := mul_le_mul_of_nonneg_left hz₁ ht.1
    have hs1 : s = 1 := by nlinarith [hs.2, ht.2, hca.1, hca.2]
    have ht1 : t = 1 := by nlinarith [hs.2, ht.2, hca.1, hca.2]
    refine ⟨hs1, ht1, ?_⟩
    have hPy : P = y := by simp [P, hs1]
    rw [hs1, one_mul] at ec'
    rw [ht1, one_mul] at ec'
    have hyc : (y c - v (a + 1) c) * d c = cut (a + 1) := le_antisymm hy₁ (by linarith)
    intro i
    obtain ⟨h₁, h₂⟩ := hPa i
    rw [hPy] at h₁ h₂
    rcases eq_or_ne i c with rfl | hic
    · rw [if_neg (show (v (a + 1 + 1) - v (a + 1)) i ≠ 0 by
        show d i ≠ 0
        omega), abs_nonpos_iff]
      show y i - v (a + 1) i - cut (a + 1) * d i = 0
      linear_combination (d i : ℝ) * hyc - (y i - v (a + 1) i) * hD2
    · show |y i - v (a + 1) i - cut (a + 1) * d i| ≤ if d i = 0 then ε else 0
      rw [if_pos (hc0 i hic), hc0 i hic, abs_le]
      rw [armLower, hc0 i hic, if_neg (by omega)] at h₁
      rw [armUpper, hc0 i hic, if_neg (by omega)] at h₂
      push_cast
      constructor <;> linarith
  rcases hPD with ⟨rfl, hPa⟩ | ⟨rfl, hPa⟩
  · -- forwards
    have hb : k % n = (j + 1) % n := Nat.ModEq.add_right_cancel' 1 (h.mod_eq (show v (k + 1) =
      v (j + 2) by rw [e₁]; abel))
    obtain ⟨hs1, ht1, hmem⟩ := step hy hz hs ht e hPa hb
    exact ⟨hs1, ht1, j + 1, .inr rfl, .inl hb.symm, hmem⟩
  · -- backwards
    have hb : j % n = (k + 1) % n := h.mod_eq (show v j = v (k + 1) by rw [e₁]; abel)
    rcases hPD' with ⟨hD'', hPb⟩ | ⟨hD'', -⟩
    · obtain ⟨ht1, hs1, hmem⟩ := step hz hy ht hs e.symm (by rwa [e, hD''] at hPb) hb
      refine ⟨hs1, ht1, k + 1, .inl hb.symm, .inr rfl, ?_⟩
      simp only [P, hs1, ht1, one_smul, add_sub_cancel] at e
      rwa [e]
    · have hv' : v k = v (j + 1) := by
        have := e₂.symm.trans hD''
        rw [e₁] at this
        linear_combination (norm := abel) -this
      exact absurd ((Nat.ModEq.add_right 1 (h.mod_eq hv').symm).trans hb.symm) (h.add_two_ne j)

end IsTubeData

end Canon.GridExterior
