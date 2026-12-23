/-
The value of an invariant of order at most `k` on a `k`-singular curve depends only on the
projection of the curve along a regular direction.
-/
import Canon.Lemmas.Vassiliev.CrossingEvent
import Canon.Lemmas.Vassiliev.RegularDir

/-!
# Changing the height function of a singular curve

Let `κ` be a singular closed curve in `ℝ³` with `k` double points and let `e` be a direction that
is regular for `κ`: the projection of `κ` along `e` is an immersion whose only multiple points
are transversal double points, among them the images of the double points of `κ`
(`Vassiliev.IsRegularDir`).  The other double points of the projection are the crossings of the
diagram of `κ`.  Adding to `κ` a multiple `ζ t • e` of the direction changes the heights of the
points of the curve over the plane of projection; the result is again a singular curve with the
same double points as long as the two ends of each chord get the same height and no crossing
becomes a double point (`Vassiliev.IsHeightFor`).

The main result, `Vassiliev.singVal_add_height_eq`, says that an isotopy invariant of order at most
`k` takes the same value on all these singular curves: the value depends on the projection
only.  Two height functions with the same crossings over and under are joined by a path of
height functions, and a crossing is changed by a crossing event
(`Vassiliev.singVal_eq_of_event`).
-/

open scoped ContDiff Topology
open Filter

namespace Vassiliev

variable {k : ℕ} {A : Type*}

/-- The function `ζ` is an admissible height for the singular curve `κ` and the direction `e`:
it is smooth and periodic, takes the same value at the two ends of each chord, and the curve
`κ + ζ • e` has no double point over a crossing of the projection of `κ` along `e`. -/
def IsHeightFor (κ : ℝ → EuclideanSpace ℝ (Fin 3)) (a b : Fin k → ℝ)
    (e : EuclideanSpace ℝ (Fin 3)) (ζ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ζ ∧ (∀ t, ζ (t + 2 * Real.pi) = ζ t) ∧ (∀ j, ζ (a j) = ζ (b j)) ∧
    ∀ (s t r : ℝ), r ≠ 0 → κ s - κ t = r • e → r + ζ s - ζ t ≠ 0

/-- A regular direction is not zero. -/
theorem IsRegularDir.ne_zero {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ}
    {e : EuclideanSpace ℝ (Fin 3)} (he : IsRegularDir κ a b e) : e ≠ 0 := by
  have h := (he.1 0).ne_zero 1
  simpa using h

/-- The velocity of a curve whose height in the direction `e` is changed by `ζ`. -/
theorem deriv_add_height {κ : ℝ → EuclideanSpace ℝ (Fin 3)} (hκ : ContDiff ℝ ∞ κ) {ζ : ℝ → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (e : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    deriv (fun t => κ t + ζ t • e) t = deriv κ t + deriv ζ t • e := by
  have h1 := (hκ.differentiable (by simp) t).hasDerivAt
  have h2 := (hζ.differentiable (by simp) t).hasDerivAt
  exact (h1.add (h2.smul_const e)).deriv

/-- If two vectors and `e` are linearly independent, the two vectors stay linearly independent
when multiples of `e` are added to them. -/
theorem linearIndependent_pair_add_smul {x y e : EuclideanSpace ℝ (Fin 3)}
    (h : LinearIndependent ℝ ![x, y, e]) (c d : ℝ) :
    LinearIndependent ℝ ![x + c • e, y + d • e] := by
  refine linearIndependent_pair_of_tripleProduct_ne_zero (z := e) ?_
  rw [tripleProduct_add_smul_add_smul]
  exact tripleProduct_ne_zero_of_linearIndependent h

/-- A curve obtained from `κ` by changing the height in a direction `e` that is parallel to no
velocity of `κ` is a singular curve with double points at given parameters as soon as its
coincidences are the ends of the chords and the velocities of `κ` at the ends of each chord are
linearly independent of `e`. -/
theorem isSingCurve_add_height {k' : ℕ} {κ : ℝ → EuclideanSpace ℝ (Fin 3)} (hκ : ContDiff ℝ ∞ κ)
    {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) {e : EuclideanSpace ℝ (Fin 3)}
    (hvel : ∀ t, LinearIndependent ℝ ![deriv κ t, e]) {a' b' : Fin k' → ℝ}
    (hcoin : ∀ s t, κ s + ζ s • e = κ t + ζ t • e ↔ SamePt s t ∨ ∃ j, IsChordPair a' b' j s t)
    (htr : ∀ j, LinearIndependent ℝ ![deriv κ (a' j), deriv κ (b' j), e]) :
    IsSingCurve (fun t => κ t + ζ t • e) a' b' := by
  refine ⟨hκ.add (hζ.smul contDiff_const), fun t h0 => ?_, hcoin, fun j => ?_⟩
  · rw [deriv_add_height hκ hζ] at h0
    have h1 := (LinearIndependent.pair_iff.1 (hvel t)) 1 (deriv ζ t) (by simpa using h0)
    exact one_ne_zero h1.1
  · rw [deriv_add_height hκ hζ, deriv_add_height hκ hζ]
    exact linearIndependent_pair_add_smul (htr j) _ _

/-- Changing the height of a singular curve by an admissible height function gives a singular
curve with the same double points. -/
theorem IsHeightFor.isSingCurve {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ}
    {e : EuclideanSpace ℝ (Fin 3)} {ζ : ℝ → ℝ} (hζ : IsHeightFor κ a b e ζ)
    (hκ : IsSingCurve κ a b) (he : IsRegularDir κ a b e) :
    IsSingCurve (fun t => κ t + ζ t • e) a b := by
  refine isSingCurve_add_height hκ.1 hζ.1 he.1 (fun s t => ?_) he.2.1
  constructor
  · intro h
    have h1 : κ s - κ t = (ζ t - ζ s) • e := by
      rw [sub_smul]
      rw [← sub_eq_zero] at h ⊢
      rw [← h]
      abel
    by_cases h2 : ζ t - ζ s = 0
    · rw [h2, zero_smul, sub_eq_zero] at h1
      exact (hκ.2.2.1 s t).1 h1
    · exact absurd (by ring) (hζ.2.2.2 s t _ h2 h1)
  · rintro (h | ⟨j, h | h⟩)
    · rw [h.apply_eq hκ.periodic, h.apply_eq hζ.2.1]
    · rw [h.1.apply_eq hκ.periodic, h.1.apply_eq hζ.2.1, h.2.apply_eq hκ.periodic,
        h.2.apply_eq hζ.2.1, hκ.apply_eq j, hζ.2.2.1 j]
    · rw [h.1.apply_eq hκ.periodic, h.1.apply_eq hζ.2.1, h.2.apply_eq hκ.periodic,
        h.2.apply_eq hζ.2.1, hκ.apply_eq j, hζ.2.2.1 j]

/-- A convex combination of two real numbers of the same sign is not zero. -/
theorem convex_combination_ne_zero {x y τ : ℝ} (h : 0 < x * y) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    (1 - τ) * x + τ * y ≠ 0 := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (min_le_left x y))
    have := mul_nonneg h0 (sub_nonneg.2 (min_le_right x y))
    have := lt_min hx hy
    nlinarith
  · have := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (le_max_left x y))
    have := mul_nonneg h0 (sub_nonneg.2 (le_max_right x y))
    have := max_lt hx hy
    nlinarith

/-- The curves between `κ + ζ₀ • e` and `κ + ζ₁ • e` obtained by interpolating the heights. -/
noncomputable def heightPath (κ : ℝ → EuclideanSpace ℝ (Fin 3)) (e : EuclideanSpace ℝ (Fin 3))
    (ζ₀ ζ₁ : ℝ → ℝ) (τ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  κ t + ((1 - τ) * ζ₀ t + τ * ζ₁ t) • e

/-- The path of curves between two heights is jointly smooth. -/
theorem contDiff_heightPath {κ : ℝ → EuclideanSpace ℝ (Fin 3)} (hκ : ContDiff ℝ ∞ κ)
    (e : EuclideanSpace ℝ (Fin 3)) {ζ₀ ζ₁ : ℝ → ℝ} (h₀ : ContDiff ℝ ∞ ζ₀) (h₁ : ContDiff ℝ ∞ ζ₁) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => heightPath κ e ζ₀ ζ₁ p.1 p.2 := by
  unfold heightPath
  exact (hκ.comp contDiff_snd).add
    ((((contDiff_const.sub contDiff_fst).mul (h₀.comp contDiff_snd)).add
      (contDiff_fst.mul (h₁.comp contDiff_snd))).smul contDiff_const)

/-- The path of curves between two heights starts at the first one. -/
theorem heightPath_zero (κ : ℝ → EuclideanSpace ℝ (Fin 3)) (e : EuclideanSpace ℝ (Fin 3))
    (ζ₀ ζ₁ : ℝ → ℝ) : heightPath κ e ζ₀ ζ₁ 0 = fun t => κ t + ζ₀ t • e := by
  funext t
  simp [heightPath]

/-- The path of curves between two heights ends at the second one. -/
theorem heightPath_one (κ : ℝ → EuclideanSpace ℝ (Fin 3)) (e : EuclideanSpace ℝ (Fin 3))
    (ζ₀ ζ₁ : ℝ → ℝ) : heightPath κ e ζ₀ ζ₁ 1 = fun t => κ t + ζ₁ t • e := by
  funext t
  simp [heightPath]

/-- The heights between two admissible heights that have the same crossings over and under are
admissible. -/
theorem IsHeightFor.segment {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ}
    {e : EuclideanSpace ℝ (Fin 3)} {ζ₀ ζ₁ : ℝ → ℝ} (h₀ : IsHeightFor κ a b e ζ₀)
    (h₁ : IsHeightFor κ a b e ζ₁)
    (hsame : ∀ (s t r : ℝ), r ≠ 0 → κ s - κ t = r • e →
      0 < (r + ζ₀ s - ζ₀ t) * (r + ζ₁ s - ζ₁ t))
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    IsHeightFor κ a b e fun t => (1 - τ) * ζ₀ t + τ * ζ₁ t := by
  refine ⟨(contDiff_const.mul h₀.1).add (contDiff_const.mul h₁.1), fun t => ?_, fun j => ?_,
    fun s t r hr hc => ?_⟩
  · simp only [h₀.2.1, h₁.2.1]
  · simp only [h₀.2.2.1, h₁.2.2.1]
  · have h := convex_combination_ne_zero (hsame s t r hr hc) hτ.1 hτ.2
    intro h'
    apply h
    linear_combination h'

/-- Two admissible heights with the same crossings over and under give singular curves on which
an isotopy invariant takes the same value. -/
theorem singVal_add_height_eq_of_same_sign [AddCommGroup A]
    {w : (ℝ → EuclideanSpace ℝ (Fin 3)) → A} (hw : IsIsotopyInvariant w) {a b : Fin k → ℝ}
    (hab : IsChordParams a b) {κ : ℝ → EuclideanSpace ℝ (Fin 3)} (hκ : IsSingCurve κ a b)
    {e : EuclideanSpace ℝ (Fin 3)} (he : IsRegularDir κ a b e) {ζ₀ ζ₁ : ℝ → ℝ}
    (h₀ : IsHeightFor κ a b e ζ₀) (h₁ : IsHeightFor κ a b e ζ₁)
    (hsame : ∀ (s t r : ℝ), r ≠ 0 → κ s - κ t = r • e →
      0 < (r + ζ₀ s - ζ₀ t) * (r + ζ₁ s - ζ₁ t)) :
    singVal w (fun t => κ t + ζ₀ t • e) a b = singVal w (fun t => κ t + ζ₁ t • e) a b := by
  have h := singVal_eq_of_path hw hab (contDiff_heightPath hκ.1 e h₀.1 h₁.1)
    (fun τ t => by simp only [heightPath, hκ.periodic, h₀.2.1, h₁.2.1]) zero_le_one
    (fun τ hτ => (h₀.segment h₁ hsame hτ).isSingCurve hκ he)
  rwa [heightPath_zero, heightPath_one] at h

/-- The two parameters of a crossing of the projection along a regular direction are not ends of
chords, and they are different points of the circle: together with the chord parameters they are
chord parameters with one more chord. -/
theorem IsRegularDir.isChordParams_snoc {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ}
    {e : EuclideanSpace ℝ (Fin 3)} (he : IsRegularDir κ a b e) (hκ : IsSingCurve κ a b)
    (hab : IsChordParams a b) {s₀ t₀ r₀ : ℝ} (hr₀ : r₀ ≠ 0) (hc : κ s₀ - κ t₀ = r₀ • e) :
    IsChordParams (Fin.snoc a s₀ : Fin (k + 1) → ℝ) (Fin.snoc b t₀) := by
  have hc' : κ t₀ - κ s₀ = (-r₀) • e := by
    rw [neg_smul, ← hc]
    abel
  have F1 : ∀ j, ¬ SamePt s₀ (a j) := fun j h =>
    he.2.2.2.1 t₀ j (-r₀) (neg_ne_zero.2 hr₀) (by rw [← h.apply_eq hκ.periodic]; exact hc')
  have F2 : ∀ j, ¬ SamePt s₀ (b j) := fun j h =>
    he.2.2.2.1 t₀ j (-r₀) (neg_ne_zero.2 hr₀)
      (by rw [hκ.apply_eq j, ← h.apply_eq hκ.periodic]; exact hc')
  have F3 : ∀ j, ¬ SamePt t₀ (a j) := fun j h =>
    he.2.2.2.1 s₀ j r₀ hr₀ (by rw [← h.apply_eq hκ.periodic]; exact hc)
  have F4 : ∀ j, ¬ SamePt t₀ (b j) := fun j h =>
    he.2.2.2.1 s₀ j r₀ hr₀ (by rw [hκ.apply_eq j, ← h.apply_eq hκ.periodic]; exact hc)
  have F5 : ¬ SamePt s₀ t₀ := fun h => by
    rw [h.apply_eq hκ.periodic, sub_self] at hc
    exact (smul_ne_zero hr₀ he.ne_zero) hc.symm
  refine ⟨fun i i' => ?_, fun i i' => ?_, fun i i' => ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) i'
    · exact fun _ => rfl
    · intro h
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
      exact absurd h (F1 j')
    · intro h
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
      exact absurd h.symm (F1 j)
    · intro h
      simp only [Fin.snoc_castSucc] at h
      rw [hab.1 j j' h]
  · refine Fin.lastCases ?_ (fun j => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) i'
    · exact fun _ => rfl
    · intro h
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
      exact absurd h (F4 j')
    · intro h
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
      exact absurd h.symm (F4 j)
    · intro h
      simp only [Fin.snoc_castSucc] at h
      rw [hab.2.1 j j' h]
  · refine Fin.lastCases ?_ (fun j => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) i'
    · simpa using F5
    · simpa using F2 j'
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact fun h => F3 j h.symm
    · simpa using hab.2.2 j j'

/-- **Changing one crossing.**  Two admissible heights whose crossings over and under differ at
exactly one crossing of the projection give singular curves on which an isotopy invariant of
order at most `k` takes the same value. -/
theorem singVal_add_height_eq_of_flip [AddCommGroup A]
    {w : (ℝ → EuclideanSpace ℝ (Fin 3)) → A} (hw : IsIsotopyInvariant w) (hord : HasOrderLE k w)
    {a b : Fin k → ℝ} (hab : IsChordParams a b) {κ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hκ : IsSingCurve κ a b) {e : EuclideanSpace ℝ (Fin 3)} (he : IsRegularDir κ a b e)
    {ζ₀ ζ₁ : ℝ → ℝ} (h₀ : IsHeightFor κ a b e ζ₀) (h₁ : IsHeightFor κ a b e ζ₁) {s₀ t₀ r₀ : ℝ}
    (hr₀ : r₀ ≠ 0) (hc : κ s₀ - κ t₀ = r₀ • e)
    (hflip : (r₀ + ζ₀ s₀ - ζ₀ t₀) * (r₀ + ζ₁ s₀ - ζ₁ t₀) < 0)
    (hsame : ∀ (s t r : ℝ), r ≠ 0 → κ s - κ t = r • e → ¬ (SamePt s s₀ ∧ SamePt t t₀) →
      ¬ (SamePt s t₀ ∧ SamePt t s₀) → 0 < (r + ζ₀ s - ζ₀ t) * (r + ζ₁ s - ζ₁ t)) :
    singVal w (fun t => κ t + ζ₀ t • e) a b = singVal w (fun t => κ t + ζ₁ t • e) a b := by
  have he0 := he.ne_zero
  have hinj : ∀ r r' : ℝ, r • e = r' • e → r = r' := fun r r' h =>
    smul_left_injective ℝ he0 h
  set P : ℝ := r₀ + ζ₀ s₀ - ζ₀ t₀ with hP
  set Q : ℝ := r₀ + ζ₁ s₀ - ζ₁ t₀ with hQ
  have hPQ : P - Q ≠ 0 := by
    intro h
    have : P = Q := by linarith
    rw [this] at hflip
    nlinarith [mul_self_nonneg Q]
  set τ' : ℝ := P / (P - Q) with hτ'
  have hτ'0 : 0 < τ' := by
    rcases mul_neg_iff.1 hflip with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact div_pos hp (by linarith)
    · exact div_pos_of_neg_of_neg hp (by linarith)
  have hτ'1 : τ' < 1 := by
    rcases mul_neg_iff.1 hflip with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · rw [hτ', div_lt_one (by linarith)]
      linarith
    · rw [hτ', div_lt_one_of_neg (by linarith)]
      linarith
  -- the height gap at the crossing that changes, at time `τ`
  have hgap : ∀ τ : ℝ, (1 - τ) * P + τ * Q = (P - Q) * (τ' - τ) := by
    intro τ
    rw [hτ']
    field_simp
    ring
  -- the height functions along the path
  set ζ : ℝ → ℝ → ℝ := fun τ t => (1 - τ) * ζ₀ t + τ * ζ₁ t with hζ
  have hζper : ∀ τ t, ζ τ (t + 2 * Real.pi) = ζ τ t := fun τ t => by
    simp only [hζ, h₀.2.1, h₁.2.1]
  have hζsm : ∀ τ, ContDiff ℝ ∞ (ζ τ) := fun τ =>
    (contDiff_const.mul h₀.1).add (contDiff_const.mul h₁.1)
  have hζab : ∀ τ j, ζ τ (a j) = ζ τ (b j) := fun τ j => by
    simp only [hζ, h₀.2.2.1, h₁.2.2.1]
  -- a crossing whose height gap vanishes at a time in `[0, 1]` is the one that changes, at `τ'`
  have key : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ (s t r : ℝ), r ≠ 0 → κ s - κ t = r • e →
      r + ζ τ s - ζ τ t = 0 →
        τ = τ' ∧ ((SamePt s s₀ ∧ SamePt t t₀) ∨ (SamePt s t₀ ∧ SamePt t s₀)) := by
    intro τ hτ s t r hr hcr h0
    by_cases c1 : SamePt s s₀ ∧ SamePt t t₀
    · refine ⟨?_, Or.inl c1⟩
      have hrr : r = r₀ := hinj _ _ (by
        rw [← hcr, ← hc, c1.1.apply_eq hκ.periodic, c1.2.apply_eq hκ.periodic])
      have h2 : (1 - τ) * P + τ * Q = 0 := by
        rw [← h0, c1.1.apply_eq (hζper τ), c1.2.apply_eq (hζper τ), hrr]
        simp only [hζ, hP, hQ]
        ring
      rw [hgap] at h2
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd h3 hPQ
      · linarith
    · by_cases c2 : SamePt s t₀ ∧ SamePt t s₀
      · refine ⟨?_, Or.inr c2⟩
        have hrr : r = -r₀ := hinj _ _ (by
          rw [← hcr, neg_smul, ← hc, c2.1.apply_eq hκ.periodic, c2.2.apply_eq hκ.periodic]
          abel)
        have h2 : (1 - τ) * P + τ * Q = 0 := by
          have h3 : (1 - τ) * P + τ * Q = -(r + ζ τ s - ζ τ t) := by
            rw [c2.1.apply_eq (hζper τ), c2.2.apply_eq (hζper τ), hrr]
            simp only [hζ, hP, hQ]
            ring
          rw [h3, h0, neg_zero]
        rw [hgap] at h2
        rcases mul_eq_zero.1 h2 with h3 | h3
        · exact absurd h3 hPQ
        · linarith
      · exfalso
        refine convex_combination_ne_zero (hsame s t r hr hcr c1 c2) hτ.1 hτ.2 ?_
        rw [← h0]
        simp only [hζ]
        ring
  have hΓ := contDiff_heightPath hκ.1 e h₀.1 h₁.1
  have hper : ∀ τ t, heightPath κ e ζ₀ ζ₁ τ (t + 2 * Real.pi) = heightPath κ e ζ₀ ζ₁ τ t :=
    fun τ t => by simp only [heightPath, hκ.periodic, h₀.2.1, h₁.2.1]
  have hpath : ∀ τ, heightPath κ e ζ₀ ζ₁ τ = fun t => κ t + ζ τ t • e := fun τ => rfl
  have hab'' := he.isChordParams_snoc hκ hab hr₀ hc
  -- the gap at the changing crossing vanishes at time `τ'`
  have hgap0 : r₀ + ζ τ' s₀ - ζ τ' t₀ = 0 := by
    have h2 : r₀ + ζ τ' s₀ - ζ τ' t₀ = (1 - τ') * P + τ' * Q := by
      simp only [hζ, hP, hQ]
      ring
    rw [h2, hgap, sub_self, mul_zero]
  have hmeet : κ s₀ + ζ τ' s₀ • e = κ t₀ + ζ τ' t₀ • e := by
    have h2 : κ s₀ + ζ τ' s₀ • e - (κ t₀ + ζ τ' t₀ • e) = (r₀ + ζ τ' s₀ - ζ τ' t₀) • e := by
      have h3 : κ s₀ = κ t₀ + r₀ • e := by
        rw [← hc]
        abel
      rw [h3]
      module
    rw [hgap0, zero_smul, sub_eq_zero] at h2
    exact h2
  have h := singVal_eq_of_event hw hord hab'' hΓ hper hτ'0 hτ'1 ?_ ?_ ?_
  · rwa [heightPath_zero, heightPath_one] at h
  · -- away from `τ'` the curves are singular with the same double points
    intro τ hτ hne
    rw [hpath]
    refine IsHeightFor.isSingCurve ⟨hζsm τ, hζper τ, hζab τ, fun s t r hr hcr h0 => ?_⟩ hκ he
    exact hne (key τ hτ s t r hr hcr h0).1
  · -- at `τ'` the curve has one more double point
    rw [hpath]
    refine isSingCurve_add_height hκ.1 (hζsm τ') he.1 (fun s t => ?_) fun i => ?_
    · constructor
      · intro heq
        have h1 : κ s - κ t = (ζ τ' t - ζ τ' s) • e := by
          rw [sub_smul]
          rw [← sub_eq_zero] at heq ⊢
          rw [← heq]
          abel
        by_cases h2 : ζ τ' t - ζ τ' s = 0
        · rw [h2, zero_smul, sub_eq_zero] at h1
          rcases (hκ.2.2.1 s t).1 h1 with h3 | ⟨j, h3⟩
          · exact Or.inl h3
          · refine Or.inr ⟨Fin.castSucc j, ?_⟩
            simpa [IsChordPair] using h3
        · have h3 := (key τ' ⟨hτ'0.le, hτ'1.le⟩ s t _ h2 h1 (by ring)).2
          refine Or.inr ⟨Fin.last k, ?_⟩
          simpa [IsChordPair] using h3
      · rintro (h3 | ⟨i, h3⟩)
        · rw [h3.apply_eq hκ.periodic, h3.apply_eq (hζper τ')]
        · revert h3
          refine Fin.lastCases ?_ (fun j => ?_) i
          · intro h3
            simp only [IsChordPair, Fin.snoc_last] at h3
            rcases h3 with h3 | h3
            · rw [h3.1.apply_eq hκ.periodic, h3.1.apply_eq (hζper τ'),
                h3.2.apply_eq hκ.periodic, h3.2.apply_eq (hζper τ'), hmeet]
            · rw [h3.1.apply_eq hκ.periodic, h3.1.apply_eq (hζper τ'),
                h3.2.apply_eq hκ.periodic, h3.2.apply_eq (hζper τ'), hmeet]
          · intro h3
            simp only [IsChordPair, Fin.snoc_castSucc] at h3
            rcases h3 with h3 | h3
            · rw [h3.1.apply_eq hκ.periodic, h3.1.apply_eq (hζper τ'),
                h3.2.apply_eq hκ.periodic, h3.2.apply_eq (hζper τ'), hκ.apply_eq j, hζab τ' j]
            · rw [h3.1.apply_eq hκ.periodic, h3.1.apply_eq (hζper τ'),
                h3.2.apply_eq hκ.periodic, h3.2.apply_eq (hζper τ'), hκ.apply_eq j, hζab τ' j]
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using he.2.2.1 s₀ t₀ r₀ hr₀ hc
      · simpa using he.2.1 j
  · -- the two branches pass through each other at nonzero speed
    rw [hpath, deriv_add_height hκ.1 (hζsm τ'), deriv_add_height hκ.1 (hζsm τ')]
    have hd : HasDerivAt (fun τ => heightPath κ e ζ₀ ζ₁ τ s₀ - heightPath κ e ζ₀ ζ₁ τ t₀)
        ((Q - P) • e) τ' := by
      have e1 : (fun τ => heightPath κ e ζ₀ ζ₁ τ s₀ - heightPath κ e ζ₀ ζ₁ τ t₀) =
          fun τ => (κ s₀ - κ t₀) + ((ζ₀ s₀ - ζ₀ t₀) + τ * (Q - P)) • e := by
        funext τ
        simp only [heightPath, hP, hQ]
        module
      rw [e1]
      have d1 : HasDerivAt (fun τ : ℝ => (ζ₀ s₀ - ζ₀ t₀) + τ * (Q - P)) (Q - P) τ' := by
        have := ((hasDerivAt_id τ').mul_const (Q - P)).const_add (ζ₀ s₀ - ζ₀ t₀)
        simpa using this
      exact (d1.smul_const e).const_add _
    rw [hd.deriv, tripleProduct_smul_right, tripleProduct_add_smul_add_smul]
    refine mul_ne_zero (fun h => hPQ (by linarith)) ?_
    exact tripleProduct_ne_zero_of_linearIndependent (he.2.2.1 s₀ t₀ r₀ hr₀ hc)

/-- A periodic bump function that equals `1` at a point of the circle and vanishes at finitely
many other points. -/
theorem exists_bump_of_finset (s₀ : ℝ) (S : Finset ℝ) (hS : ∀ x ∈ S, ¬ SamePt x s₀) :
    ∃ γ : ℝ → ℝ, ContDiff ℝ ∞ γ ∧ (∀ t, γ (t + 2 * Real.pi) = γ t) ∧ γ s₀ = 1 ∧
      ∀ x ∈ S, γ x = 0 := by
  have h : ∀ x : ℝ, ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ t, β (t + 2 * Real.pi) = β t) ∧
      (x ∈ S → β x = 1 ∧ β s₀ = 0) := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨β, h1, h2, h3, h4⟩ := exists_bumps (ι := Bool) (fun c => if c then x else s₀) (by
        intro c c' h
        cases c <;> cases c' <;> simp only [Bool.false_eq_true, if_false, if_true] at h
        · rfl
        · exact absurd h.symm (hS x hx)
        · exact absurd h (hS x hx)
        · rfl)
      refine ⟨β true, h1 true, h2 true, fun _ => ⟨?_, ?_⟩⟩
      · simpa using h3 true
      · simpa using h4 true false (by simp)
    · exact ⟨fun _ => 0, contDiff_const, fun _ => rfl, fun h => absurd h hx⟩
  choose β h1 h2 h3 using h
  refine ⟨fun t => ∏ x ∈ S, (1 - β x t), ?_, fun t => ?_, ?_, fun x hx => ?_⟩
  · exact contDiff_prod fun x _ => contDiff_const.sub (h1 x)
  · simp only [h2]
  · exact Finset.prod_eq_one fun x hx => by rw [(h3 x hx).2, sub_zero]
  · exact Finset.prod_eq_zero hx (by rw [(h3 x hx).1, sub_self])

/-- For a regular direction, a point of the curve lies on a line of that direction with at most
one other point of the curve. -/
theorem IsRegularDir.samePt_of_crossing {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ}
    {e : EuclideanSpace ℝ (Fin 3)} (he : IsRegularDir κ a b e) (hκ : IsSingCurve κ a b)
    {s t t' r r' : ℝ} (hr : r ≠ 0) (hr' : r' ≠ 0) (h : κ s - κ t = r • e)
    (h' : κ s - κ t' = r' • e) : SamePt t t' := by
  by_cases hrr : r = r'
  · subst hrr
    have h1 : κ t = κ t' := by
      have := h.trans h'.symm
      exact sub_right_injective this
    rcases (hκ.2.2.1 t t').1 h1 with h2 | ⟨j, h2 | h2⟩
    · exact h2
    · exact absurd (by rw [← h2.1.apply_eq hκ.periodic]; exact h) (he.2.2.2.1 s j r hr)
    · exact absurd (by rw [hκ.apply_eq j, ← h2.1.apply_eq hκ.periodic]; exact h)
        (he.2.2.2.1 s j r hr)
  · have h2 : κ t' - κ s = (-r') • e := by
      rw [neg_smul, ← h']
      abel
    exact absurd h (he.2.2.2.2 t' s t (-r') r (neg_ne_zero.2 hr') hr
      (fun h3 => hrr (by linarith)) h2)

/-- For a regular direction, a pair of points of the curve on a line of that direction is a given
such pair, or the same pair in the other order, or it has no point in common with it. -/
theorem IsRegularDir.crossing_cases {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ}
    {e : EuclideanSpace ℝ (Fin 3)} (he : IsRegularDir κ a b e) (hκ : IsSingCurve κ a b)
    {s₀ t₀ r₀ : ℝ} (hr₀ : r₀ ≠ 0) (hc : κ s₀ - κ t₀ = r₀ • e) {s t r : ℝ} (hr : r ≠ 0)
    (hcr : κ s - κ t = r • e) :
    (SamePt s s₀ ∧ SamePt t t₀ ∧ r = r₀) ∨ (SamePt s t₀ ∧ SamePt t s₀ ∧ r = -r₀) ∨
      (¬ SamePt s s₀ ∧ ¬ SamePt t s₀ ∧ ¬ SamePt s t₀ ∧ ¬ SamePt t t₀) := by
  have hinj : ∀ r r' : ℝ, r • e = r' • e → r = r' := fun r r' h =>
    smul_left_injective ℝ he.ne_zero h
  have hc' : κ t₀ - κ s₀ = (-r₀) • e := by
    rw [neg_smul, ← hc]
    abel
  have hcr' : κ t - κ s = (-r) • e := by
    rw [neg_smul, ← hcr]
    abel
  by_cases h1 : SamePt s s₀
  · have h2 : SamePt t t₀ := he.samePt_of_crossing hκ hr hr₀
      (by rw [← h1.apply_eq hκ.periodic]; exact hcr) hc
    refine Or.inl ⟨h1, h2, hinj _ _ ?_⟩
    rw [← hcr, ← hc, h1.apply_eq hκ.periodic, h2.apply_eq hκ.periodic]
  · by_cases h2 : SamePt t s₀
    · have h3 : SamePt s t₀ := he.samePt_of_crossing hκ (neg_ne_zero.2 hr) hr₀
        (by rw [← h2.apply_eq hκ.periodic]; exact hcr') hc
      refine Or.inr (Or.inl ⟨h3, h2, hinj _ _ ?_⟩)
      rw [← hcr, ← hc', h3.apply_eq hκ.periodic, h2.apply_eq hκ.periodic]
    · refine Or.inr (Or.inr ⟨h1, h2, fun h3 => h2 ?_, fun h3 => h1 ?_⟩)
      · exact he.samePt_of_crossing hκ hr (neg_ne_zero.2 hr₀)
          (by rw [← h3.apply_eq hκ.periodic]; exact hcr) hc'
      · exact he.samePt_of_crossing hκ (neg_ne_zero.2 hr) (neg_ne_zero.2 hr₀)
          (by rw [← h3.apply_eq hκ.periodic]; exact hcr') hc'

/-- **The value depends on the projection only.**  For a direction `e` that is regular for the
singular curve `κ`, with finitely many crossings of the projection, any two admissible heights
give singular curves on which an isotopy invariant of order at most `k` takes the same value. -/
theorem singVal_add_height_eq_of_finset [AddCommGroup A]
    {w : (ℝ → EuclideanSpace ℝ (Fin 3)) → A} (hw : IsIsotopyInvariant w) (hord : HasOrderLE k w)
    {a b : Fin k → ℝ} (hab : IsChordParams a b) {κ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hκ : IsSingCurve κ a b) {e : EuclideanSpace ℝ (Fin 3)} (he : IsRegularDir κ a b e)
    (C : Finset (ℝ × ℝ))
    (hC : ∀ (s t r : ℝ), r ≠ 0 → κ s - κ t = r • e → ∃ c ∈ C, SamePt s c.1 ∧ SamePt t c.2)
    {ζ₀ ζ₁ : ℝ → ℝ} (h₀ : IsHeightFor κ a b e ζ₀) (h₁ : IsHeightFor κ a b e ζ₁) :
    singVal w (fun t => κ t + ζ₀ t • e) a b = singVal w (fun t => κ t + ζ₁ t • e) a b := by
  classical
  -- the crossings at which the heights `ζ` and `ζ₁` disagree
  set D : (ℝ → ℝ) → Finset (ℝ × ℝ) := fun ζ => C.filter fun c =>
    ∃ r : ℝ, r ≠ 0 ∧ κ c.1 - κ c.2 = r • e ∧ (r + ζ c.1 - ζ c.2) * (r + ζ₁ c.1 - ζ₁ c.2) < 0
    with hD
  suffices H : ∀ (n : ℕ) (ζ : ℝ → ℝ), IsHeightFor κ a b e ζ → (D ζ).card ≤ n →
      singVal w (fun t => κ t + ζ t • e) a b = singVal w (fun t => κ t + ζ₁ t • e) a b from
    H _ ζ₀ h₀ le_rfl
  -- without disagreement the two heights are joined by a path
  have base : ∀ ζ : ℝ → ℝ, IsHeightFor κ a b e ζ → D ζ = ∅ →
      singVal w (fun t => κ t + ζ t • e) a b = singVal w (fun t => κ t + ζ₁ t • e) a b := by
    intro ζ hζ hemp
    refine singVal_add_height_eq_of_same_sign hw hab hκ he hζ h₁ fun s t r hr hcr => ?_
    obtain ⟨c, hcC, h1, h2⟩ := hC s t r hr hcr
    have hcr' : κ c.1 - κ c.2 = r • e := by
      rw [← h1.apply_eq hκ.periodic, ← h2.apply_eq hκ.periodic]
      exact hcr
    have hnot : c ∉ D ζ := by
      rw [hemp]
      exact Finset.notMem_empty c
    have h3 : ¬ (r + ζ c.1 - ζ c.2) * (r + ζ₁ c.1 - ζ₁ c.2) < 0 := fun h =>
      hnot (Finset.mem_filter.2 ⟨hcC, r, hr, hcr', h⟩)
    have h4 := hζ.2.2.2 c.1 c.2 r hr hcr'
    have h5 := h₁.2.2.2 c.1 c.2 r hr hcr'
    rw [h1.apply_eq hζ.2.1, h2.apply_eq hζ.2.1, h1.apply_eq h₁.2.1, h2.apply_eq h₁.2.1]
    exact lt_of_le_of_ne (not_lt.1 h3) (Ne.symm (mul_ne_zero h4 h5))
  intro n
  induction n with
  | zero =>
    intro ζ hζ hcard
    exact base ζ hζ (Finset.card_eq_zero.1 (Nat.le_zero.1 hcard))
  | succ n ih =>
    intro ζ hζ hcard
    by_cases hemp : D ζ = ∅
    · exact base ζ hζ hemp
    obtain ⟨c, hcD⟩ := Finset.nonempty_iff_ne_empty.2 hemp
    obtain ⟨hcC, r₀, hr₀, hc, hneg⟩ := Finset.mem_filter.1 hcD
    set s₀ := c.1 with hs₀
    set t₀ := c.2 with ht₀
    set P : ℝ := r₀ + ζ s₀ - ζ t₀ with hP
    set Q : ℝ := r₀ + ζ₁ s₀ - ζ₁ t₀ with hQ
    have hab'' := he.isChordParams_snoc hκ hab hr₀ hc
    have F1 : ∀ j, ¬ SamePt (a j) s₀ := fun j h => by
      have := hab''.1 (Fin.castSucc j) (Fin.last k) (by simpa using h)
      exact (Fin.castSucc_lt_last j).ne this
    have F2 : ∀ j, ¬ SamePt (b j) s₀ := fun j h => by
      have := hab''.2.2 (Fin.last k) (Fin.castSucc j)
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at this
      exact this h.symm
    have F5 : ¬ SamePt t₀ s₀ := fun h => by
      have := hab''.2.2 (Fin.last k) (Fin.last k)
      simp only [Fin.snoc_last] at this
      exact this h.symm
    -- a bump at `s₀` that vanishes at all other parameters in sight
    set S : Finset ℝ := (({t₀} ∪ Finset.univ.image a ∪ Finset.univ.image b) ∪
      (C.image Prod.fst ∪ C.image Prod.snd)).filter fun x => ¬ SamePt x s₀ with hS
    obtain ⟨γ, hγ, hγper, hγ1, hγ0⟩ := exists_bump_of_finset s₀ S fun x hx =>
      (Finset.mem_filter.1 hx).2
    have hγt : γ t₀ = 0 := hγ0 _ (Finset.mem_filter.2 ⟨by simp, F5⟩)
    have hγa : ∀ j, γ (a j) = 0 := fun j => hγ0 _ (Finset.mem_filter.2 ⟨by simp, F1 j⟩)
    have hγb : ∀ j, γ (b j) = 0 := fun j => hγ0 _ (Finset.mem_filter.2 ⟨by simp, F2 j⟩)
    have hγC : ∀ x : ℝ, ¬ SamePt x s₀ → (∃ c' ∈ C, SamePt x c'.1 ∨ SamePt x c'.2) → γ x = 0 := by
      rintro x hx ⟨c', hc', h | h⟩
      · rw [h.apply_eq hγper]
        refine hγ0 _ (Finset.mem_filter.2 ⟨?_, fun h' => hx (h.trans h')⟩)
        simp only [Finset.mem_union, Finset.mem_image]
        exact Or.inr (Or.inl ⟨c', hc', rfl⟩)
      · rw [h.apply_eq hγper]
        refine hγ0 _ (Finset.mem_filter.2 ⟨?_, fun h' => hx (h.trans h')⟩)
        simp only [Finset.mem_union, Finset.mem_image]
        exact Or.inr (Or.inr ⟨c', hc', rfl⟩)
    -- the new height agrees with `ζ₁` at the crossing `c` and with `ζ` at the other crossings
    set ζ' : ℝ → ℝ := fun t => ζ t + (Q - P) * γ t with hζ'
    have hζ'per : ∀ t, ζ' (t + 2 * Real.pi) = ζ' t := fun t => by
      simp only [hζ', hζ.2.1, hγper]
    have gap : ∀ (s t r : ℝ), r ≠ 0 → κ s - κ t = r • e →
        (r + ζ' s - ζ' t = Q ∧ r + ζ s - ζ t = P ∧ r + ζ₁ s - ζ₁ t = Q ∧
          SamePt s s₀ ∧ SamePt t t₀) ∨
        (r + ζ' s - ζ' t = -Q ∧ r + ζ s - ζ t = -P ∧ r + ζ₁ s - ζ₁ t = -Q ∧
          SamePt s t₀ ∧ SamePt t s₀) ∨
        (r + ζ' s - ζ' t = r + ζ s - ζ t ∧ ¬ SamePt s s₀ ∧ ¬ SamePt t s₀) := by
      intro s t r hr hcr
      rcases he.crossing_cases hκ hr₀ hc hr hcr with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2, -, -⟩
      · refine Or.inl ⟨?_, ?_, ?_, g1, g2⟩
        · rw [g1.apply_eq hζ'per, g2.apply_eq hζ'per, g3]
          simp only [hζ', hγ1, hγt, hP, hQ]
          ring
        · rw [g1.apply_eq hζ.2.1, g2.apply_eq hζ.2.1, g3]
        · rw [g1.apply_eq h₁.2.1, g2.apply_eq h₁.2.1, g3]
      · refine Or.inr (Or.inl ⟨?_, ?_, ?_, g1, g2⟩)
        · rw [g1.apply_eq hζ'per, g2.apply_eq hζ'per, g3]
          simp only [hζ', hγ1, hγt, hP, hQ]
          ring
        · rw [g1.apply_eq hζ.2.1, g2.apply_eq hζ.2.1, g3, hP]
          ring
        · rw [g1.apply_eq h₁.2.1, g2.apply_eq h₁.2.1, g3, hQ]
          ring
      · refine Or.inr (Or.inr ⟨?_, g1, g2⟩)
        obtain ⟨c', hc', h1, h2⟩ := hC s t r hr hcr
        have e1 : γ s = 0 := hγC s g1 ⟨c', hc', Or.inl h1⟩
        have e2 : γ t = 0 := hγC t g2 ⟨c', hc', Or.inr h2⟩
        simp only [hζ', e1, e2]
        ring
    have hPQ : P * Q < 0 := hneg
    have hQ0 : Q ≠ 0 := fun h => by
      rw [h, mul_zero] at hPQ
      exact lt_irrefl _ hPQ
    have hζ'h : IsHeightFor κ a b e ζ' := by
      refine ⟨hζ.1.add (contDiff_const.mul hγ), hζ'per, fun j => ?_, fun s t r hr hcr => ?_⟩
      · simp only [hζ', hγa, hγb, hζ.2.2.1 j]
      · rcases gap s t r hr hcr with ⟨g, -⟩ | ⟨g, -⟩ | ⟨g, -⟩
        · rw [g]
          exact hQ0
        · rw [g]
          exact neg_ne_zero.2 hQ0
        · rw [g]
          exact hζ.2.2.2 s t r hr hcr
    -- first change the crossing `c`
    have step1 : singVal w (fun t => κ t + ζ t • e) a b =
        singVal w (fun t => κ t + ζ' t • e) a b := by
      refine singVal_add_height_eq_of_flip hw hord hab hκ he hζ hζ'h hr₀ hc ?_ ?_
      · have e1 : r₀ + ζ' s₀ - ζ' t₀ = Q := by
          simp only [hζ', hγ1, hγt, hP, hQ]
          ring
        rw [e1]
        exact hPQ
      · intro s t r hr hcr n1 n2
        rcases gap s t r hr hcr with ⟨-, -, -, g⟩ | ⟨-, -, -, g⟩ | ⟨g, -⟩
        · exact absurd g n1
        · exact absurd g n2
        · rw [g]
          exact mul_self_pos.2 (hζ.2.2.2 s t r hr hcr)
    -- then fewer crossings disagree
    have hsub : D ζ' ⊆ (D ζ).erase c := by
      intro c' hc'
      obtain ⟨hc'C, r, hr, hcr, hlt⟩ := Finset.mem_filter.1 hc'
      rcases gap c'.1 c'.2 r hr hcr with ⟨g, -, g', -⟩ | ⟨g, -, g', -⟩ | ⟨g, g1, -⟩
      · rw [g, g'] at hlt
        exact absurd hlt (not_lt.2 (mul_self_nonneg Q))
      · rw [g, g'] at hlt
        exact absurd hlt (not_lt.2 (mul_self_nonneg (-Q)))
      · refine Finset.mem_erase.2 ⟨fun h => g1 ?_, Finset.mem_filter.2 ⟨hc'C, r, hr, hcr, ?_⟩⟩
        · rw [h]
          exact SamePt.refl _
        · rw [← g]
          exact hlt
    have hcard' : (D ζ').card ≤ n := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hcD] at h1
      omega
    exact step1.trans (ih ζ' hζ'h hcard')

/-- **The value depends on the projection only.**  For a direction `e` that is regular for the
singular curve `κ`, with finitely many crossings of the projection, changing the height of `κ`
by an admissible height function does not change the value of an isotopy invariant of order at
most `k`. -/
theorem singVal_add_height_eq [AddCommGroup A] {w : (ℝ → EuclideanSpace ℝ (Fin 3)) → A}
    (hw : IsIsotopyInvariant w) (hord : HasOrderLE k w) {a b : Fin k → ℝ}
    (hab : IsChordParams a b) {κ : ℝ → EuclideanSpace ℝ (Fin 3)} (hκ : IsSingCurve κ a b)
    {e : EuclideanSpace ℝ (Fin 3)} (he : IsRegularDir κ a b e) (C : Finset (ℝ × ℝ))
    (hC : ∀ (s t r : ℝ), r ≠ 0 → κ s - κ t = r • e → ∃ c ∈ C, SamePt s c.1 ∧ SamePt t c.2)
    {ζ : ℝ → ℝ} (hζ : IsHeightFor κ a b e ζ) :
    singVal w (fun t => κ t + ζ t • e) a b = singVal w κ a b := by
  have h0 : IsHeightFor κ a b e fun _ => 0 :=
    ⟨contDiff_const, fun _ => rfl, fun _ => rfl, fun s t r hr _ => by simpa using hr⟩
  have h := singVal_add_height_eq_of_finset hw hord hab hκ he C hC hζ h0
  have e0 : (fun t => κ t + (0 : ℝ) • e) = κ := by
    funext t
    simp
  rwa [e0] at h

end Vassiliev
