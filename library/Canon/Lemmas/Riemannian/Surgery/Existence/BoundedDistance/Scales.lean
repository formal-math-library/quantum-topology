/-
A scale at which the squared distance from a point is almost quadratic along segments.
-/
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Scales at which a tube looks like a cone

Let `S` be a tube running into a point `y` of a metric space: its points are joined to `y` by
minimising rays inside it, squared distances are almost as concave along its segments as in the
plane, and its spheres about `y` are covered by boundedly many small balls.  Then over enough
dyadic scales there is one at which half the squared distance from `y` has second derivative `1`
along segments, up to any error: the comparison angles of the rays decrease with the radius, so
the number of well separated rays, and the angles between them, are stationary on some scale; a
point on this scale is then close to a ray that goes on beyond it.  This replaces the tangent cone
at the missing end of a tube of necks.

## Main results

* `ConicalScale.twoCos_le_twoCos_add`: comparison angles decrease along rays.
* `ConicalScale.exists_scale_quadratic`: the scale.
-/

open Set Finset

namespace ConicalScale

universe u

variable {X : Type u} [MetricSpace X]

/-- Twice the cosine of the comparison angle at `y` of the triangle `y`, `p`, `q`. -/
noncomputable def twoCos (y p q : X) : ℝ :=
  (dist y p ^ 2 + dist y q ^ 2 - dist p q ^ 2) / (dist y p * dist y q)

variable {y p q : X}

theorem twoCos_comm (y p q : X) : twoCos y p q = twoCos y q p := by
  rw [twoCos, twoCos, dist_comm p q, add_comm, mul_comm]

theorem twoCos_le_two (hp : 0 < dist y p) (hq : 0 < dist y q) : twoCos y p q ≤ 2 := by
  rw [twoCos, div_le_iff₀ (mul_pos hp hq)]
  have h1 := dist_triangle y p q
  have h2 := dist_triangle y q p
  rw [dist_comm q p] at h2
  have h3 : |dist y p - dist y q| ≤ dist p q := abs_le.2 ⟨by linarith, by linarith⟩
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) h3 2, sq_abs (dist y p - dist y q)]

theorem neg_two_le_twoCos (hp : 0 < dist y p) (hq : 0 < dist y q) : -2 ≤ twoCos y p q := by
  rw [twoCos, le_div_iff₀ (mul_pos hp hq)]
  have h := dist_triangle p y q
  rw [dist_comm p y] at h
  nlinarith [pow_le_pow_left₀ dist_nonneg h 2]

theorem sq_dist_eq (hp : 0 < dist y p) (hq : 0 < dist y q) :
    dist p q ^ 2 = dist y p ^ 2 + dist y q ^ 2 - twoCos y p q * (dist y p * dist y q) := by
  rw [twoCos, div_mul_cancel₀ _ (mul_pos hp hq).ne']
  ring

/-- A minimising ray from `y` inside `S`, from the radius `ρ` to the radius `r`. -/
def IsRay (y : X) (S : Set X) (ρ r : ℝ) (σ : ℝ → X) : Prop :=
  ∀ s ∈ Icc ρ r, σ s ∈ S ∧ dist y (σ s) = s ∧ ∀ s' ∈ Icc ρ r, dist (σ s) (σ s') = |s - s'|

/-- Squared distances are almost as concave as in the plane along the segments of `S ∪ {y}`
within distance `t` of `y`, with the error `ω ρ²`. -/
def IsAlmostConcave (y : X) (S : Set X) (t ρ ω : ℝ) : Prop :=
  ∀ q ∈ insert y S, ∀ x ∈ insert y S, ∀ w ∈ S, ∀ z ∈ S, dist x z + dist z w = dist x w →
    dist y q ≤ t → dist y x ≤ t → dist y w ≤ t →
      dist z w * dist q x ^ 2 + dist x z * dist q w ^ 2 - dist x z * dist z w * dist x w ≤
        dist x w * (dist q z ^ 2 + ω * ρ ^ 2)

variable {S : Set X} {t ρ ω : ℝ}

/-- Comparison angles decrease along a ray. -/
theorem twoCos_le_twoCos_add (hc : IsAlmostConcave y S t ρ ω) (hρ : 0 < ρ) (hω : 0 ≤ ω)
    (hp : p ∈ S) (hpρ : ρ ≤ dist y p) (hpt : dist y p ≤ t) {σ : ℝ → X} {R r r' : ℝ}
    (hσ : IsRay y S ρ R σ) (hr' : ρ ≤ r') (hr : r' ≤ r) (hR : r ≤ R) (ht : r ≤ t) :
    twoCos y p (σ r') ≤ twoCos y p (σ r) + ω := by
  obtain ⟨hrS, hry, hrr⟩ := hσ r ⟨hr'.trans hr, hR⟩
  obtain ⟨hrS', hry', -⟩ := hσ r' ⟨hr', hr.trans hR⟩
  have hd : dist (σ r') (σ r) = r - r' := by
    rw [dist_comm, hrr r' ⟨hr', hr.trans hR⟩, abs_of_nonneg (sub_nonneg.2 hr)]
  have h := hc p (mem_insert_of_mem _ hp) y (mem_insert _ _) (σ r) hrS (σ r') hrS'
    (by rw [hry', hd, hry]; ring) hpt (by rw [dist_self]; linarith) (by rw [hry]; exact ht)
  rw [hd, hry', hry, dist_comm p y] at h
  set s := dist y p with hs
  have hs0 : 0 < s := hρ.trans_le hpρ
  have hr0' : 0 < r' := hρ.trans_le hr'
  have hr0 : 0 < r := hr0'.trans_le hr
  simp only [twoCos, hry, hry', ← hs]
  rw [div_add' _ _ _ (by positivity : s * r ≠ 0), div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : r * (ω * ρ ^ 2) ≤ r * (ω * (s * r')) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_mul hpρ hr' hρ.le hs0.le) hω) hr0.le
  nlinarith [mul_le_mul_of_nonneg_left (h.trans (le_refl _)) hs0.le,
    mul_le_mul_of_nonneg_left h2 hs0.le]

/-- Comparison angles decrease in both radii. -/
theorem twoCos_le_twoCos_add_two (hc : IsAlmostConcave y S t ρ ω) (hρ : 0 < ρ) (hω : 0 ≤ ω)
    {σ τ : ℝ → X} {R R' s s' r r' : ℝ} (hσ : IsRay y S ρ R σ) (hτ : IsRay y S ρ R' τ)
    (hs' : ρ ≤ s') (hs : s' ≤ s) (hsR : s ≤ R) (hst : s ≤ t)
    (hr' : ρ ≤ r') (hr : r' ≤ r) (hrR : r ≤ R') (hrt : r ≤ t) :
    twoCos y (σ s') (τ r') ≤ twoCos y (σ s) (τ r) + 2 * ω := by
  obtain ⟨hS, hy, -⟩ := hσ s' ⟨hs', hs.trans hsR⟩
  obtain ⟨hS', hy', -⟩ := hτ r ⟨hr'.trans hr, hrR⟩
  have h1 := twoCos_le_twoCos_add hc hρ hω hS (by rw [hy]; exact hs') (by rw [hy]; linarith) hτ
    hr' hr hrR hrt
  have h2 := twoCos_le_twoCos_add hc hρ hω hS' (by rw [hy']; linarith) (by rw [hy']; exact hrt)
    hσ hs' hs hsR hst
  rw [twoCos_comm y (τ r), twoCos_comm y (τ r)] at h2
  linarith

/-- A bounded sequence of natural numbers does not rise over every interval of a given length. -/
theorem exists_plateau {f : ℕ → ℕ} {N k : ℕ}
    (hN : ∀ i ≤ (N + 1) * k, f i ≤ N) : ∃ a, a + k ≤ (N + 1) * k ∧ f (a + k) ≤ f a := by
  by_contra h
  push Not at h
  have key : ∀ l ≤ N + 1, l ≤ f (l * k) := fun l => by
    induction l with
    | zero => intro _; exact Nat.zero_le _
    | succ l ih =>
      intro hl
      have h1 : l * k + k ≤ (N + 1) * k := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right k hl
      have h2 := h _ h1
      rw [← Nat.succ_mul] at h2
      have h3 := ih (Nat.le_of_succ_le hl)
      simp only [Nat.succ_eq_add_one] at h2
      omega
  have h1 := key (N + 1) le_rfl
  have h2 := hN _ le_rfl
  omega

/-- Of the steps of a sequence with small total drop one drops little. -/
theorem exists_small_drop {ψ : ℕ → ℝ} {k : ℕ} (hk : 0 < k) {B : ℝ} (hB : ψ 0 - ψ k ≤ B) :
    ∃ l < k, ψ l - ψ (l + 1) ≤ B / k := by
  obtain ⟨l, hl, h⟩ := exists_le_of_sum_le (s := range k) (f := fun l => ψ l - ψ (l + 1))
    (g := fun _ => B / k) (by simpa using hk.ne') (by
      rw [sum_range_sub' ψ k, sum_const, card_range, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hk.ne')]
      exact hB)
  exact ⟨l, mem_range.1 hl, h⟩

/-- If no term of a double sum rises by more than `ω`, none drops by much more than the sum. -/
theorem le_add_of_sum_sub {ι : Type*} {F : Finset ι} {c c' : ι → ι → ℝ} {ω : ℝ}
    (h : ∀ f ∈ F, ∀ g ∈ F, c' f g ≤ c f g + ω) (hω : 0 ≤ ω) {f g : ι} (hf : f ∈ F) (hg : g ∈ F) :
    c f g ≤ c' f g + ((∑ p ∈ F, ∑ q ∈ F, c p q) - ∑ p ∈ F, ∑ q ∈ F, c' p q) +
      ω * (F.card : ℝ) ^ 2 := by
  have h1 : c f g - c' f g + ω ≤ ∑ p ∈ F, ∑ q ∈ F, (c p q - c' p q + ω) := by
    refine le_trans ?_ (single_le_sum (fun p hp => sum_nonneg fun q hq => ?_) hf)
    · exact single_le_sum (f := fun q => c f q - c' f q + ω)
        (fun q hq => by linarith [h f hf q hq]) hg
    · linarith [h p hp q hq]
  have h2 : ∑ p ∈ F, ∑ q ∈ F, (c p q - c' p q + ω) =
      ((∑ p ∈ F, ∑ q ∈ F, c p q) - ∑ p ∈ F, ∑ q ∈ F, c' p q) + ω * (F.card : ℝ) ^ 2 := by
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  linarith

/-- The arithmetic behind the upper estimate at a scale `e`: the squared distances from a point
twice as far out on the ray of `z` are those of the cone. -/
theorem le_of_extended {A B e η a b L Z X W qz qx qw : ℝ} (hL : L = a + b) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : b * qx + a * qw - a * b * L ≤ L * (qz + A))
    (hqz : qz ≤ Z ^ 2 + B)
    (hqx : 2 * Z ^ 2 - X ^ 2 + 2 * a ^ 2 - η * e ≤ qx)
    (hqw : 2 * Z ^ 2 - W ^ 2 + 2 * b ^ 2 - η * e ≤ qw) :
    L * Z ^ 2 - b * X ^ 2 - a * W ^ 2 + a * b * L ≤ (A + B + η * e) * L := by
  subst hL
  have h1 := mul_le_mul_of_nonneg_left hqx hb
  have h2 := mul_le_mul_of_nonneg_left hqw ha
  have h3 := mul_le_mul_of_nonneg_left hqz (add_nonneg ha hb)
  nlinarith

/-- A point twice as far out on a ray as a point close to `z` has almost the distance of a cone
from a point `x` close to another ray. -/
theorem le_sq_dist_extended {x z x' z' q₀ q₁ : X} {η e : ℝ} (hη : 0 ≤ η) (he : 0 ≤ e)
    (hX : dist y x ∈ Ioc (0 : ℝ) (e / 2)) (hZ : dist y z ∈ Ioc (0 : ℝ) (e / 2))
    (hx : dist x x' ≤ η * e) (hz : dist z z' ≤ η * e) (hxd : dist y x' = dist y x)
    (hzd : dist y z' = dist y z) (hq₀ : q₀ = z') (hq : dist y q₁ = 2 * dist y z)
    (hcos : twoCos y q₁ x' ≤ twoCos y q₀ x' + η) :
    2 * dist y z ^ 2 - dist y x ^ 2 + 2 * dist x z ^ 2 - 16 * η * e ^ 2 ≤ dist q₁ x ^ 2 := by
  set Z := dist y z
  set X₀ := dist y x
  obtain ⟨hX0, hXe⟩ := hX
  obtain ⟨hZ0, hZe⟩ := hZ
  have h1 : dist q₁ x' ^ 2 = 4 * Z ^ 2 + X₀ ^ 2 - twoCos y q₁ x' * (2 * Z * X₀) := by
    rw [sq_dist_eq (by rw [hq]; positivity) (by rw [hxd]; exact hX0), hq, hxd]
    ring
  have h2 : dist z' x' ^ 2 = Z ^ 2 + X₀ ^ 2 - twoCos y q₀ x' * (Z * X₀) := by
    rw [hq₀, sq_dist_eq (by rw [hzd]; exact hZ0) (by rw [hxd]; exact hX0), hzd, hxd]
  have h3 : twoCos y q₁ x' * (2 * Z * X₀) ≤ (twoCos y q₀ x' + η) * (2 * Z * X₀) :=
    mul_le_mul_of_nonneg_right hcos (by positivity)
  have h4 : η * (2 * Z * X₀) ≤ η * e ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hη
  -- moving the ends changes little
  have hza : dist x z ≤ e := (dist_triangle_left x z y).trans (by linarith)
  have hza' : dist z' x' ≤ e := (dist_triangle_left z' x' y).trans (by rw [hzd, hxd]; linarith)
  have h5 : dist x z ≤ dist z' x' + 2 * (η * e) := by
    linarith [dist_triangle4 x x' z' z, dist_comm x' z', dist_comm z' z]
  have h6 : dist q₁ x' ≤ dist q₁ x + η * e := (dist_triangle q₁ x x').trans (by linarith)
  have h7 : dist q₁ x' ≤ 2 * e := (dist_triangle_left q₁ x' y).trans (by rw [hq, hxd]; linarith)
  have h8 : dist q₁ x ≤ 2 * e := (dist_triangle_left q₁ x y).trans (by rw [hq]; linarith)
  have h9 : dist x z ^ 2 ≤ dist z' x' ^ 2 + 4 * η * e ^ 2 := by
    nlinarith [dist_nonneg (x := x) (y := z), dist_nonneg (x := z') (y := x'),
      mul_nonneg (mul_nonneg hη he) (sub_nonneg.2 hza), mul_nonneg (mul_nonneg hη he) (sub_nonneg.2 hza')]
  have h10 : dist q₁ x' ^ 2 ≤ dist q₁ x ^ 2 + 4 * η * e ^ 2 := by
    nlinarith [dist_nonneg (x := q₁) (y := x), dist_nonneg (x := q₁) (y := x'),
      mul_nonneg (mul_nonneg hη he) (sub_nonneg.2 h7), mul_nonneg (mul_nonneg hη he) (sub_nonneg.2 h8)]
  nlinarith [h1, h2, h3, h4, h9, h10, mul_nonneg hη (sq_nonneg e)]

/-- A scale on which finitely many rays are near all points and their angles do not move. -/
theorem exists_stationary_rays {N k m : ℕ} {η₁ : ℝ} (hη10 : 0 < η₁) (hk0 : 0 < k)
    (hk : 8 * ((N : ℝ) + 1) ^ 2 / η₁ < k) (hm : m = (N + 1) * (2 * k)) (hω : 0 < ω)
    (hω1 : 2 * ω * m ≤ η₁ ^ 2) (hω2 : 8 * ω * ((N : ℝ) + 1) ^ 2 ≤ η₁ ^ 2) (hη11 : η₁ ≤ 1 / 4)
    (ht : 0 < t)
    (hray : ∀ z ∈ S, dist y z ∈ Icc (t / 2 ^ m) t →
      ∃ σ, σ (dist y z) = z ∧ IsRay y S (t / 2 ^ m) (dist y z) σ)
    (hconc : IsAlmostConcave y S t (t / 2 ^ m) ω)
    (hcard : ∀ s ∈ Icc (t / 2 ^ m) t, ∀ A : Finset X, (∀ a ∈ A, a ∈ S ∧ dist y a = s) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → η₁ * s ≤ dist a b) → A.card ≤ N) :
    ∃ i, i + 2 ≤ m ∧ ∃ (F : Finset X) (σ : X → ℝ → X),
      (∀ f ∈ F, IsRay y S (t / 2 ^ m) (t / 2 ^ i) (σ f)) ∧
      (∀ p ∈ S, dist y p = t / 2 ^ (i + 2) →
        ∃ f ∈ F, 2 - twoCos y p (σ f (t / 2 ^ (i + 2))) ≤ 2 * η₁ ^ 2) ∧
      ∀ f ∈ F, ∀ g ∈ F, twoCos y (σ f (t / 2 ^ i)) (σ g (t / 2 ^ i)) ≤
        twoCos y (σ f (t / 2 ^ (i + 2))) (σ g (t / 2 ^ (i + 2))) + η₁ := by
  classical
  subst hm
  have hη12 : η₁ ^ 2 ≤ η₁ / 4 := by nlinarith
  set m := (N + 1) * (2 * k) with hm
  set ρ := t / 2 ^ m with hρdef
  have hρ : 0 < ρ := by positivity
  -- the scales
  set s : ℕ → ℝ := fun j => t / 2 ^ j with hsdef
  have hs : ∀ i j, i ≤ j → s j ≤ s i := fun i j hij =>
    div_le_div_of_nonneg_left ht.le (by positivity) (pow_le_pow_right₀ one_le_two hij)
  have hst : ∀ j, s j ≤ t := fun j => by simpa [hsdef] using hs 0 j (Nat.zero_le j)
  have hsρ : ∀ j ≤ m, ρ ≤ s j := fun j hj => hs j m hj
  have hs2 : ∀ j, 2 * s (j + 1) = s j := fun j => by simp [hsdef, pow_succ]; ring
  have hs0 : ∀ j, 0 < s j := fun j => by positivity
  have hray' : ∀ z, ∃ σ : ℝ → X, z ∈ S → dist y z ∈ Icc ρ t →
      σ (dist y z) = z ∧ IsRay y S ρ (dist y z) σ := fun z => by
    by_cases h : z ∈ S ∧ dist y z ∈ Icc ρ t
    · obtain ⟨σ, hσ⟩ := hray z h.1 h.2
      exact ⟨σ, fun _ _ => hσ⟩
    · exact ⟨fun _ => z, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose σ hσ using hray'
  have hdiag : ∀ {p q : X} {r : ℝ}, 0 < r → dist y p = r → dist y q = r →
      dist p q ^ 2 = (2 - twoCos y p q) * r ^ 2 := fun {p q r} hr hp hq => by
    rw [sq_dist_eq (hp ▸ hr) (hq ▸ hr), hp, hq]
    ring
  -- separated sets on the spheres
  set θ : ℕ → ℝ := fun j => η₁ ^ 2 + 2 * ω * ((m : ℝ) - j) with hθ
  have hθ1 : ∀ j ≤ m, η₁ ^ 2 ≤ θ j := fun j hj => by
    have : (j : ℝ) ≤ m := Nat.cast_le.2 hj
    simp only [hθ]
    nlinarith
  have hθ2 : ∀ j, θ j ≤ 2 * η₁ ^ 2 := fun j => by
    simp only [hθ]
    nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * ω) (Nat.cast_nonneg (α := ℝ) j)]
  set Sep : ℕ → Finset X → Prop := fun j A => (∀ a ∈ A, a ∈ S ∧ dist y a = s j) ∧
    ∀ a ∈ A, ∀ b ∈ A, a ≠ b → θ j ≤ 2 - twoCos y a b with hSep
  have hsepN : ∀ j ≤ m, ∀ A, Sep j A → A.card ≤ N := by
    rintro j hj A ⟨hA, hAs⟩
    refine hcard (s j) ⟨hsρ j hj, hst j⟩ A hA fun a ha b hb hab => ?_
    refine (sq_le_sq₀ (mul_nonneg hη10.le (hs0 j).le) dist_nonneg).1 ?_
    rw [hdiag (hs0 j) (hA a ha).2 (hA b hb).2, mul_pow]
    exact mul_le_mul_of_nonneg_right ((hθ1 j hj).trans (hAs a ha b hb hab)) (sq_nonneg _)
  set P : ℕ → ℕ := fun j => Nat.findGreatest (fun n => ∃ A, Sep j A ∧ A.card = n) N with hP
  have hPspec : ∀ j, ∃ A, Sep j A ∧ A.card = P j := fun j =>
    Nat.findGreatest_spec (P := fun n => ∃ A, Sep j A ∧ A.card = n) (Nat.zero_le N)
      ⟨∅, by simp [hSep]⟩
  have hPle : ∀ j ≤ m, ∀ A, Sep j A → A.card ≤ P j := fun j hj A hA =>
    Nat.le_findGreatest (hsepN j hj A hA) ⟨A, hA, rfl⟩
  -- rays of the points of a sphere, at the smaller radii
  have hatlevel : ∀ {j : ℕ} {a : X}, j ≤ m → a ∈ S → dist y a = s j →
      σ a (s j) = a ∧ IsRay y S ρ (s j) (σ a) := fun {j a} hj ha hd => by
    have := hσ a ha ⟨hd ▸ hsρ j hj, hd ▸ hst j⟩
    rwa [hd] at this
  have hpush : ∀ i j, i ≤ j → j ≤ m → ∀ A, Sep i A → Sep j (A.image fun a => σ a (s j)) ∧
      (A.image fun a => σ a (s j)).card = A.card := by
    rintro i j hij hj A ⟨hA, hAs⟩
    have hi := hij.trans hj
    have hmem : ∀ a ∈ A, σ a (s j) ∈ S ∧ dist y (σ a (s j)) = s j := fun a ha =>
      ⟨((hatlevel hi (hA a ha).1 (hA a ha).2).2 (s j) ⟨hsρ j hj, hs i j hij⟩).1,
        ((hatlevel hi (hA a ha).1 (hA a ha).2).2 (s j) ⟨hsρ j hj, hs i j hij⟩).2.1⟩
    have hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → θ j ≤ 2 - twoCos y (σ a (s j)) (σ b (s j)) := by
      intro a ha b hb hab
      rcases eq_or_lt_of_le hij with rfl | hlt
      · rw [(hatlevel hi (hA a ha).1 (hA a ha).2).1, (hatlevel hi (hA b hb).1 (hA b hb).2).1]
        exact hAs a ha b hb hab
      have h := twoCos_le_twoCos_add_two hconc hρ hω.le (hatlevel hi (hA a ha).1 (hA a ha).2).2
        (hatlevel hi (hA b hb).1 (hA b hb).2).2 (hsρ j hj) (hs i j hij) le_rfl (hst i)
        (hsρ j hj) (hs i j hij) le_rfl (hst i)
      rw [(hatlevel hi (hA a ha).1 (hA a ha).2).1, (hatlevel hi (hA b hb).1 (hA b hb).2).1] at h
      have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
      have h2 := hAs a ha b hb hab
      simp only [hθ] at h2 ⊢
      nlinarith
    have hinj : Set.InjOn (fun a => σ a (s j)) A := fun a ha b hb hab => by
      by_contra hne
      have h1 := hsep a ha b hb hne
      have h2 := hdiag (hs0 j) (hmem a ha).2 (hmem b hb).2
      simp only at hab
      rw [hab, dist_self] at h2
      rw [hab] at h1
      have h3 := (hθ1 j hj).trans h1
      nlinarith [mul_pos (pow_pos hη10 2) (pow_pos (hs0 j) 2), mul_le_mul_of_nonneg_right h3
        (sq_nonneg (s j))]
    refine ⟨⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩, card_image_of_injOn hinj⟩
    · obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
      exact hmem a ha'
    · obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 hb
      exact hsep a ha' b hb' fun h => hab (h ▸ rfl)
  have hPmono : ∀ i j, i ≤ j → j ≤ (N + 1) * (2 * k) → P i ≤ P j := fun i j hij hj => by
    obtain ⟨A, hA, hAc⟩ := hPspec i
    obtain ⟨h1, h2⟩ := hpush i j hij hj A hA
    exact hAc ▸ h2 ▸ hPle j hj _ h1
  obtain ⟨a, ha, hPa⟩ :=
    exists_plateau (k := 2 * k) fun i (_ : i ≤ (N + 1) * (2 * k)) => Nat.findGreatest_le (P := fun n => ∃ A, Sep i A ∧ A.card = n) N
  obtain ⟨F, hF, hFc⟩ := hPspec a
  have ham : a ≤ m := le_trans (Nat.le_add_right a _) ha
  have hFr : ∀ f ∈ F, IsRay y S ρ (s a) (σ f) := fun f hf => (hatlevel ham (hF.1 f hf).1 (hF.1 f hf).2).2
  -- every point of a sphere of the plateau is close to a ray of `F`
  have hnear : ∀ j, a ≤ j → j ≤ a + 2 * k → ∀ p ∈ S, dist y p = s j →
      ∃ f ∈ F, 2 - twoCos y p (σ f (s j)) ≤ 2 * η₁ ^ 2 := by
    intro j haj hj p hp hpd
    have hjm : j ≤ m := hj.trans ha
    by_contra h
    push Not at h
    obtain ⟨hA, hAc⟩ := hpush a j haj hjm F hF
    have hpA : p ∉ F.image fun f => σ f (s j) := fun hpA => by
      obtain ⟨f, hf, hfp⟩ := Finset.mem_image.1 hpA
      have h1 := h f hf
      have h2 := hdiag (hs0 j) hpd hpd
      rw [hfp] at h1
      rw [dist_self] at h2
      nlinarith [mul_pos (show 0 < 2 - twoCos y p p by nlinarith) (pow_pos (hs0 j) 2)]
    have hsep : Sep j (insert p (F.image fun f => σ f (s j))) := by
      refine ⟨fun b hb => ?_, fun b hb c hc hbc => ?_⟩
      · rcases Finset.mem_insert.1 hb with rfl | hb
        · exact ⟨hp, hpd⟩
        · exact hA.1 b hb
      · rcases Finset.mem_insert.1 hb with hb' | hb' <;>
          rcases Finset.mem_insert.1 hc with hc' | hc'
        · exact absurd (hb'.trans hc'.symm) hbc
        · obtain ⟨f, hf, hfc⟩ := Finset.mem_image.1 hc'
          rw [hb', ← hfc]
          exact (hθ2 j).trans (h f hf).le
        · obtain ⟨f, hf, hfb⟩ := Finset.mem_image.1 hb'
          rw [hc', ← hfb, twoCos_comm]
          exact (hθ2 j).trans (h f hf).le
        · exact hA.2 b hb' c hc' hbc
    have h1 := hPle j hjm _ hsep
    rw [Finset.card_insert_of_notMem hpA, hAc, hFc] at h1
    have h2 := hPmono j (a + 2 * k) hj ha
    have h3 : P (a + 2 * k) ≤ P a := hPa
    omega
  -- a step on which no angle of `F` moves
  set c : X → X → ℕ → ℝ := fun f g j => twoCos y (σ f (s j)) (σ g (s j)) with hc
  set ψ : ℕ → ℝ := fun l => ∑ f ∈ F, ∑ g ∈ F, c f g (a + 2 * l) with hψ
  have hFN : (F.card : ℝ) ≤ N := Nat.cast_le.2 (hsepN a ham F hF)
  have hpos : ∀ f ∈ F, ∀ j, a ≤ j → j ≤ m → 0 < dist y (σ f (s j)) := fun f hf j haj hj => by
    rw [((hFr f hf) (s j) ⟨hsρ j hj, hs a j haj⟩).2.1]
    exact hs0 j
  have hψB : ψ 0 - ψ k ≤ 4 * (N : ℝ) ^ 2 := by
    have h1 : ∀ f ∈ F, ∀ g ∈ F, c f g (a + 2 * 0) - c f g (a + 2 * k) ≤ 4 := fun f hf g hg => by
      have h2 := twoCos_le_two (hpos f hf (a + 2 * 0) (by omega) (by omega))
        (hpos g hg (a + 2 * 0) (by omega) (by omega))
      have h3 := neg_two_le_twoCos (hpos f hf (a + 2 * k) (by omega) (by omega))
        (hpos g hg (a + 2 * k) (by omega) (by omega))
      simp only [hc]
      linarith
    calc ψ 0 - ψ k = ∑ f ∈ F, ∑ g ∈ F, (c f g (a + 2 * 0) - c f g (a + 2 * k)) := by
          simp only [hψ, ← sum_sub_distrib]
      _ ≤ ∑ _f ∈ F, ∑ _g ∈ F, (4 : ℝ) := sum_le_sum fun f hf => sum_le_sum fun g hg => h1 f hf g hg
      _ = 4 * (F.card : ℝ) ^ 2 := by simp; ring
      _ ≤ 4 * (N : ℝ) ^ 2 := by gcongr
  obtain ⟨l, hl, hdrop⟩ := exists_small_drop hk0 hψB
  set i := a + 2 * l with hi
  have hai : a ≤ i := Nat.le_add_right _ _
  have hia : i + 2 ≤ a + 2 * k := by omega
  have him : i + 2 ≤ m := hia.trans ha
  have hstep : ∀ f ∈ F, ∀ g ∈ F, c f g i - c f g (i + 2) ≤ η₁ := by
    intro f hf g hg
    have h0 : ∀ p ∈ F, ∀ q ∈ F, c p q (i + 2) ≤ c p q i + 2 * ω := fun p hp q hq =>
      twoCos_le_twoCos_add_two hconc hρ hω.le (hFr p hp) (hFr q hq)
        (hsρ _ him) (hs i _ (Nat.le_add_right _ _)) (hs a i hai) (hst i)
        (hsρ _ him) (hs i _ (Nat.le_add_right _ _)) (hs a i hai) (hst i)
    have h1 : c f g i ≤ c f g (i + 2) + (ψ l - ψ (l + 1)) + 2 * ω * (F.card : ℝ) ^ 2 :=
      le_add_of_sum_sub h0 (by positivity) hf hg
    have h3 : 2 * ω * (F.card : ℝ) ^ 2 ≤ η₁ / 4 := by
      have h5 : (F.card : ℝ) ^ 2 ≤ ((N : ℝ) + 1) ^ 2 := by gcongr; linarith
      nlinarith [mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2 * ω)]
    have h4 : 4 * (N : ℝ) ^ 2 / k ≤ η₁ / 2 := by
      rw [div_lt_iff₀ hη10] at hk
      rw [div_le_iff₀ (by exact_mod_cast hk0)]
      nlinarith [N.cast_nonneg (α := ℝ)]
    linarith [hdrop]
  refine ⟨i, him, F, σ, fun f hf p hp => hFr f hf p ⟨hp.1, hp.2.trans (hs a i hai)⟩ |>.imp_right
    (fun h => ⟨h.1, fun q hq => h.2 q ⟨hq.1, hq.2.trans (hs a i hai)⟩⟩), fun p hp hpd =>
    hnear (i + 2) (by omega) hia p hp hpd, fun f hf g hg => ?_⟩
  have := hstep f hf g hg
  simp only [hc] at this
  linarith

/-- A point of the middle of a stationary step is close to one of its rays. -/
theorem exists_near_ray (hc : IsAlmostConcave y S t ρ ω) (hρ : 0 < ρ) (hω : 0 ≤ ω) {η₁ e : ℝ}
    (hη : 0 ≤ η₁) (hωη : 2 * ω ≤ η₁ ^ 2) (hρe : ρ ≤ e / 4) (het : e ≤ t) {F : Finset X}
    {σ : X → ℝ → X} (hF : ∀ f ∈ F, IsRay y S ρ e (σ f))
    (hnear : ∀ p ∈ S, dist y p = e / 4 → ∃ f ∈ F, 2 - twoCos y p (σ f (e / 4)) ≤ 2 * η₁ ^ 2)
    (hpd : dist y p ∈ Icc (e / 4) (e / 2)) {τ : ℝ → X} (hτp : τ (dist y p) = p)
    (hτ : IsRay y S ρ (dist y p) τ) : ∃ f ∈ F, dist p (σ f (dist y p)) ≤ η₁ * e := by
  obtain ⟨hpl, hpu⟩ := hpd
  have he : 0 ≤ e := by linarith
  obtain ⟨hS, hy, -⟩ := hτ (e / 4) ⟨hρe, hpl⟩
  obtain ⟨f, hf, hfd⟩ := hnear _ hS hy
  refine ⟨f, hf, ?_⟩
  have hp0 : 0 < dist y p := by linarith
  have h := twoCos_le_twoCos_add_two hc hρ hω hτ (hF f hf) hρe hpl le_rfl (by linarith)
    hρe hpl (by linarith) (by linarith)
  rw [hτp] at h
  obtain ⟨-, hy', -⟩ := hF f hf (dist y p) ⟨hρe.trans hpl, by linarith⟩
  set q := σ f (dist y p) with hq
  have h2 : dist p q ^ 2 = (2 - twoCos y p q) * dist y p ^ 2 := by
    rw [sq_dist_eq hp0 (hy'.symm ▸ hp0), hy']
    ring
  refine (sq_le_sq₀ dist_nonneg (mul_nonneg hη he)).1 ?_
  have h3 : 2 - twoCos y p q ≤ 4 * η₁ ^ 2 := by linarith [sq_nonneg η₁]
  have h4 : dist y p ^ 2 ≤ e ^ 2 / 4 := by
    linarith [pow_le_pow_left₀ hp0.le hpu 2, div_pow e 2 2]
  calc dist p q ^ 2 = (2 - twoCos y p q) * dist y p ^ 2 := h2
    _ ≤ 4 * η₁ ^ 2 * dist y p ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    _ ≤ 4 * η₁ ^ 2 * (e ^ 2 / 4) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = (η₁ * e) ^ 2 := by ring

/-- Twice as far out on a ray near `z` the squared distance from a point near another ray is at
least that of the cone. -/
theorem le_sq_dist_double (hc : IsAlmostConcave y S t ρ ω) (hρ : 0 < ρ) (hω : 0 ≤ ω) {η₁ e : ℝ}
    (hη : 0 ≤ η₁) (hωη : 4 * ω ≤ η₁) (hρe : ρ ≤ e / 4) (het : e ≤ t) {σ τ : ℝ → X}
    (hσ : IsRay y S ρ e σ) (hτ : IsRay y S ρ e τ)
    (hstep : twoCos y (σ e) (τ e) ≤ twoCos y (σ (e / 4)) (τ (e / 4)) + η₁)
    {z v : X} (hzd : dist y z ∈ Icc (e / 4) (e / 2)) (hvd : dist y v ∈ Icc (e / 4) (e / 2))
    (hzz : dist z (σ (dist y z)) ≤ η₁ * e) (hvv : dist v (τ (dist y v)) ≤ η₁ * e) :
    2 * dist y z ^ 2 - dist y v ^ 2 + 2 * dist v z ^ 2 - 32 * η₁ * e ^ 2 ≤
      dist (σ (2 * dist y z)) v ^ 2 := by
  obtain ⟨hzl, hzu⟩ := hzd
  obtain ⟨hvl, hvu⟩ := hvd
  obtain ⟨-, hqd, -⟩ := hσ (2 * dist y z) ⟨by linarith, by linarith⟩
  obtain ⟨-, hz'd, -⟩ := hσ (dist y z) ⟨by linarith, by linarith⟩
  obtain ⟨-, hv'd, -⟩ := hτ (dist y v) ⟨by linarith, by linarith⟩
  have hcos : twoCos y (σ (2 * dist y z)) (τ (dist y v)) ≤
      twoCos y (σ (dist y z)) (τ (dist y v)) + 2 * η₁ := by
    have h1 := twoCos_le_twoCos_add_two hc hρ hω hσ hτ
      (by linarith : ρ ≤ 2 * dist y z) (by linarith : 2 * dist y z ≤ e) le_rfl het
      (by linarith : ρ ≤ dist y v) (by linarith : dist y v ≤ e) le_rfl het
    have h2 := twoCos_le_twoCos_add_two hc hρ hω hσ hτ
      hρe hzl (by linarith) (by linarith) hρe hvl (by linarith) (by linarith)
    linarith
  have he : 0 ≤ e := by linarith
  have h0 : η₁ * e ≤ 2 * η₁ * e := by linarith [mul_nonneg hη he]
  have h := le_sq_dist_extended (y := y) (mul_nonneg zero_le_two hη) he
    ⟨by linarith, hvu⟩ ⟨by linarith, hzu⟩ (hvv.trans h0) (hzz.trans h0) hv'd hz'd rfl hqd hcos
  linarith

/-- **A conical scale.**  For `η > 0` there is `η'` such that, for every bound `N` on the number
of `η' s`-separated points of the spheres of radius `s` in a tube, there are `m` dyadic scales
and an error `ω` of concavity so that on one of the scales the squared distance from `y` is
quadratic along segments up to `η s²`. -/
theorem exists_scale_quadratic {η : ℝ} (hη : 0 < η) :
    ∃ η' > (0 : ℝ), ∀ N : ℕ, ∃ (m : ℕ) (ω : ℝ), 0 < ω ∧
      ∀ {X : Type u} [MetricSpace X] {y : X} {S : Set X} {t : ℝ}, 0 < t →
        (∀ z ∈ S, dist y z ∈ Icc (t / 2 ^ m) t →
          ∃ σ, σ (dist y z) = z ∧ IsRay y S (t / 2 ^ m) (dist y z) σ) →
        IsAlmostConcave y S t (t / 2 ^ m) ω →
        (∀ s ∈ Icc (t / 2 ^ m) t, ∀ A : Finset X, (∀ a ∈ A, a ∈ S ∧ dist y a = s) →
          (∀ a ∈ A, ∀ b ∈ A, a ≠ b → η' * s ≤ dist a b) → A.card ≤ N) →
        ∃ s ∈ Icc (t / 2 ^ m) t, ∀ x ∈ S, ∀ z ∈ S, ∀ w ∈ S, dist y x ∈ Icc (s / 2) s →
          dist y z ∈ Icc (s / 2) s → dist y w ∈ Icc (s / 2) s →
          dist x z + dist z w = dist x w →
          |dist x w * dist y z ^ 2 - dist z w * dist y x ^ 2 - dist x z * dist y w ^ 2 +
              dist x z * dist z w * dist x w| ≤ η * s ^ 2 * dist x w := by
  set η₁ : ℝ := min (η / 160) (1 / 4) with hη₁
  have hη10 : 0 < η₁ := lt_min (by linarith) (by norm_num)
  have hη11 : η₁ ≤ 1 / 4 := min_le_right _ _
  have hη1η : 160 * η₁ ≤ η := by linarith [min_le_left (η / 160) (1 / 4 : ℝ)]
  refine ⟨η₁, hη10, fun N => ?_⟩
  -- the number of steps and the error
  obtain ⟨k, hk⟩ := exists_nat_gt (8 * ((N : ℝ) + 1) ^ 2 / η₁)
  have hk0 : 0 < k := by
    have : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hk
    exact_mod_cast this
  set m : ℕ := (N + 1) * (2 * k) with hm
  set ω : ℝ := η₁ ^ 2 / (8 * ((m : ℝ) + 1) * ((N : ℝ) + 1) ^ 2) with hωdef
  have hω : 0 < ω := by positivity
  have hN1 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := one_le_pow₀ (le_add_of_nonneg_left N.cast_nonneg)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := le_add_of_nonneg_left m.cast_nonneg
  have hωm : ω * (8 * ((m : ℝ) + 1) * ((N : ℝ) + 1) ^ 2) = η₁ ^ 2 :=
    div_mul_cancel₀ _ (by positivity)
  have hω1 : 2 * ω * m ≤ η₁ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hN1 (by positivity : 0 ≤ ω * (8 * ((m : ℝ) + 1)))]
  have hω2 : 8 * ω * ((N : ℝ) + 1) ^ 2 ≤ η₁ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ ω * (8 * ((N : ℝ) + 1) ^ 2))]
  have hη12 : η₁ ^ 2 ≤ η₁ / 4 := by nlinarith
  refine ⟨m, ω, hω, fun {X} _ {y S t} ht hray hconc hcard => ?_⟩
  classical
  set ρ := t / 2 ^ m with hρdef
  have hρ : 0 < ρ := by positivity
  -- the scales
  set s : ℕ → ℝ := fun j => t / 2 ^ j with hsdef
  have hs : ∀ i j, i ≤ j → s j ≤ s i := fun i j hij =>
    div_le_div_of_nonneg_left ht.le (by positivity) (pow_le_pow_right₀ one_le_two hij)
  have hst : ∀ j, s j ≤ t := fun j => by simpa [hsdef] using hs 0 j (Nat.zero_le j)
  have hsρ : ∀ j ≤ m, ρ ≤ s j := fun j hj => hs j m hj
  have hs2 : ∀ j, 2 * s (j + 1) = s j := fun j => by simp [hsdef, pow_succ]; ring
  have hs0 : ∀ j, 0 < s j := fun j => by positivity
  have hdiag : ∀ {p q : X} {r : ℝ}, 0 < r → dist y p = r → dist y q = r →
      dist p q ^ 2 = (2 - twoCos y p q) * r ^ 2 := fun {p q r} hr hp hq => by
    rw [sq_dist_eq (hp ▸ hr) (hq ▸ hr), hp, hq]
    ring
  obtain ⟨i, him, F, σF, hFr, hnear, hstep⟩ :=
    exists_stationary_rays hη10 hk0 hk hm hω hω1 hω2 hη11 ht hray hconc hcard
  refine ⟨s (i + 1), ⟨hsρ _ (by omega), hst _⟩, ?_⟩
  set e := s i with hedef
  have he : s (i + 1) = e / 2 := by linarith [hs2 i]
  have he2 : s (i + 2) = e / 4 := by linarith [hs2 (i + 1)]
  have he0 : 0 < e := hs0 i
  have het : e ≤ t := hst i
  have hρe : ρ ≤ e / 4 := he2 ▸ hsρ _ him
  intro x hx z hz w hw hxd hzd hwd hsum
  rw [he, show e / 2 / 2 = e / 4 by ring] at hxd hzd hwd
  rw [he]
  have hωη : 2 * ω ≤ η₁ ^ 2 := by linarith [mul_le_mul_of_nonneg_left hN1 hω.le]
  have hωη' : 4 * ω ≤ η₁ := by linarith [mul_le_mul_of_nonneg_left hN1 hω.le]
  have hsi2 : t / 2 ^ (i + 2) = e / 4 := he2
  rw [hsi2] at hnear hstep
  have hclose : ∀ p ∈ S, dist y p ∈ Icc (e / 4) (e / 2) →
      ∃ f ∈ F, dist p (σF f (dist y p)) ≤ η₁ * e := fun p hp hpd => by
    obtain ⟨τ, hτp, hτ⟩ := hray p hp ⟨hρe.trans hpd.1, by linarith [hpd.2]⟩
    exact exists_near_ray hconc hρ hω.le hη10.le hωη hρe het hFr hnear hpd hτp hτ
  obtain ⟨fx, hfx, hxx⟩ := hclose x hx hxd
  obtain ⟨fz, hfz, hzz⟩ := hclose z hz hzd
  obtain ⟨fw, hfw, hww⟩ := hclose w hw hwd
  obtain ⟨hxl, hxu⟩ := hxd
  obtain ⟨hzl, hzu⟩ := hzd
  obtain ⟨hwl, hwu⟩ := hwd
  -- the point twice as far out
  set q := σF fz (2 * dist y z) with hq
  obtain ⟨hqS, hqd, hqray⟩ := hFr fz hfz (2 * dist y z) ⟨by linarith, by linarith⟩
  have hqz : dist q z ≤ dist y z + η₁ * e := by
    have h1 := hqray (dist y z) ⟨by linarith, by linarith⟩
    rw [show |2 * dist y z - dist y z| = dist y z by
      rw [two_mul, add_sub_cancel_right, abs_of_nonneg dist_nonneg]] at h1
    linarith [dist_triangle q (σF fz (dist y z)) z, dist_comm z (σF fz (dist y z))]
  have hup : dist x w * dist y z ^ 2 - dist z w * dist y x ^ 2 - dist x z * dist y w ^ 2 +
      dist x z * dist z w * dist x w ≤
        (ω * ρ ^ 2 + 2 * η₁ * e ^ 2 + 32 * η₁ * e * e) * dist x w := by
    have h := hconc q (mem_insert_of_mem _ hqS) x (mem_insert_of_mem _ hx) w hw z hz hsum
      (by rw [hqd]; linarith) (by linarith) (by linarith)
    refine le_of_extended hsum.symm dist_nonneg dist_nonneg h ?_ ?_ ?_
    · have h1 := pow_le_pow_left₀ dist_nonneg hqz 2
      have h2 : η₁ * e * dist y z ≤ η₁ * e * (e / 2) :=
        mul_le_mul_of_nonneg_left hzu (by positivity)
      have h3 : (η₁ * e) ^ 2 ≤ η₁ * e ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg e)
      linear_combination h1 + 2 * h2 + h3
    · exact le_trans (le_of_eq (by ring)) (le_sq_dist_double hconc hρ hω.le hη10.le hωη' hρe het
        (hFr fz hfz) (hFr fx hfx) (hstep fz hfz fx hfx) ⟨hzl, hzu⟩ ⟨hxl, hxu⟩ hzz hxx)
    · rw [dist_comm z w]
      exact le_trans (le_of_eq (by ring)) (le_sq_dist_double hconc hρ hω.le hη10.le hωη' hρe het
        (hFr fz hfz) (hFr fw hfw) (hstep fz hfz fw hfw) ⟨hzl, hzu⟩ ⟨hwl, hwu⟩ hzz hww)
  have hlow := hconc y (mem_insert _ _) x (mem_insert_of_mem _ hx) w hw z hz hsum
    (by rw [dist_self]; linarith) (by linarith) (by linarith)
  have hωρ : ω * ρ ^ 2 ≤ η₁ * e ^ 2 :=
    mul_le_mul (by linarith) (pow_le_pow_left₀ hρ.le (by linarith) 2) (by positivity) hη10.le
  have hb : 35 * η₁ * e ^ 2 ≤ η * (e / 2) ^ 2 := by
    calc 35 * η₁ * e ^ 2 ≤ η / 4 * e ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg e)
      _ = η * (e / 2) ^ 2 := by ring
  have hL : 0 ≤ dist x w := dist_nonneg
  have h5 := mul_le_mul_of_nonneg_left hωρ hL
  have h6 := mul_le_mul_of_nonneg_left hb hL
  have h7 : 0 ≤ η₁ * e ^ 2 * dist x w := by positivity
  rw [abs_le]
  constructor <;> linarith

end ConicalScale
