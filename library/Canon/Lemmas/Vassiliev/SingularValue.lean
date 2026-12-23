/-
The value of an isotopy invariant on a singular curve: independence of the unfolding and
invariance along paths of singular curves.
-/
import Canon.Lemmas.Vassiliev.Curve
import Canon.Lemmas.Vassiliev.Pushoff
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The value of an invariant on a singular curve

For a function `w` of closed curves in `ℝ³` that is constant along smooth families of embedded
curves, the alternating sum of `w` over the corners of a positive unfolding of a singular curve
depends only on the singular curve: this is `Vassiliev.singVal`, and the statement is
`Vassiliev.cornerSum_eq_singVal`.  The value is constant along smooth paths of singular curves
whose double points stay at the same parameters (`Vassiliev.singVal_eq_of_path`).

Both facts follow from the perturbation lemma of `Canon.Lemmas.Vassiliev.Perturbation`, restated
here for single curves and positive unfoldings as `Vassiliev.exists_isPosUnfOn_of_isCompact`.
-/

open scoped ContDiff Topology
open Filter

namespace Vassiliev

variable {k : ℕ} {A : Type*}

/-- **Perturbation lemma for positive unfoldings.**  Let `X τ u` be closed curves in `ℝ³`
depending smoothly on `u ∈ ℝ ^ k` and on a parameter `τ` of a finite-dimensional space, and let
`T` be a compact set of parameters.  Suppose that for `τ ∈ T` the curve `X τ 0` is singular with
double points at the parameters `a j`, `b j`, that the `j`-th double point persists where
`u j = 0` and `u` is small, and that at `u = 0` the velocities of the two branches and the velocity
at which the first branch leaves the second as `u j` grows form a positive basis.  Then there is
`δ > 0` such that every `X τ`, `τ ∈ T`, is a positive unfolding on the cube `|u j| < δ`. -/
theorem exists_isPosUnfOn_of_isCompact {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {T : Set P} (hT : IsCompact T)
    {X : P → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ}
    (hX : ContDiff ℝ ∞ fun q : P × (Fin k → ℝ) × ℝ => X q.1 q.2.1 q.2.2)
    (hper : ∀ τ u t, X τ u (t + 2 * Real.pi) = X τ u t)
    (hsing : ∀ τ ∈ T, IsSingCurve (X τ 0) a b)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hwall : ∀ τ ∈ T, ∀ u : Fin k → ℝ, (∀ j, |u j| < δ₀) → ∀ j, u j = 0 →
      X τ u (a j) = X τ u (b j))
    (hpos : ∀ τ ∈ T, ∀ j, 0 < Knot.tripleProduct (deriv (X τ 0) (a j)) (deriv (X τ 0) (b j))
      (sepVel (X τ) a b 0 j)) :
    ∃ δ > 0, ∀ τ ∈ T, IsPosUnfOn δ (X τ) a b := by
  set Y : P → (Fin k → ℝ) → Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3) := fun τ u _ t => X τ u t
    with hY
  set br : Fin k → Bool → Fin 1 × ℝ := fun j c => (0, if c then a j else b j) with hbr
  have hY1 : ∀ i, ContDiff ℝ 1 fun w : P × (Fin k → ℝ) × ℝ => Y w.1 w.2.1 i w.2.2 :=
    fun i => hX.of_le (by simp)
  have hperY : ∀ τ u i t, Y τ u i (t + 2 * Real.pi) = Y τ u i t := fun τ u i t => hper τ u t
  have himm : ∀ τ ∈ T, ∀ i t, deriv (Y τ 0 i) t ≠ 0 := fun τ hτ i t => (hsing τ hτ).2.1 t
  have hcoin : ∀ τ ∈ T, ∀ p q : Fin 1 × ℝ, Y τ 0 p.1 p.2 = Y τ 0 q.1 q.2 →
      (p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * Real.pi)) ∨
        ∃ j c, (p.1 = (br j c).1 ∧ ∃ m : ℤ, p.2 - (br j c).2 = m * (2 * Real.pi)) ∧
          q.1 = (br j !c).1 ∧ ∃ m : ℤ, q.2 - (br j !c).2 = m * (2 * Real.pi) := by
    intro τ hτ p q h
    rcases ((hsing τ hτ).2.2.1 p.2 q.2).1 h with h1 | ⟨j, h1 | h1⟩
    · exact Or.inl ⟨Subsingleton.elim _ _, h1⟩
    · exact Or.inr ⟨j, true, ⟨Subsingleton.elim _ _, h1.1⟩, Subsingleton.elim _ _, h1.2⟩
    · exact Or.inr ⟨j, false, ⟨Subsingleton.elim _ _, h1.1⟩, Subsingleton.elim _ _, h1.2⟩
  have hwallY : ∀ᶠ u in 𝓝 (0 : Fin k → ℝ), ∀ τ ∈ T, ∀ j, u j = 0 →
      Y τ u (br j true).1 (br j true).2 = Y τ u (br j false).1 (br j false).2 := by
    have hball : Metric.ball (0 : Fin k → ℝ) δ₀ ∈ 𝓝 (0 : Fin k → ℝ) :=
      Metric.ball_mem_nhds 0 hδ₀
    filter_upwards [hball] with u hu τ hτ j hj
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ₀] at hu
    exact hwall τ hτ u (fun l => by simpa [Real.norm_eq_abs] using hu l) j hj
  have hframe : ∀ τ ∈ T, ∀ j, ![deriv (Y τ 0 (br j true).1) (br j true).2,
      deriv (Y τ 0 (br j false).1) (br j false).2,
      deriv (fun x => Y τ (Function.update 0 j x) (br j true).1 (br j true).2) 0 -
        deriv (fun x => Y τ (Function.update 0 j x) (br j false).1 (br j false).2) 0] ∈
      {f : Fin 3 → EuclideanSpace ℝ (Fin 3) | 0 < Knot.tripleProduct (f 0) (f 1) (f 2)} :=
    fun τ hτ j => hpos τ hτ j
  have hind : ∀ τ ∈ T, ∀ j, LinearIndependent ℝ ![deriv (Y τ 0 (br j true).1) (br j true).2,
      deriv (Y τ 0 (br j false).1) (br j false).2,
      deriv (fun x => Y τ (Function.update 0 j x) (br j true).1 (br j true).2) 0 -
        deriv (fun x => Y τ (Function.update 0 j x) (br j false).1 (br j false).2) 0] :=
    fun τ hτ j => linearIndependent_of_tripleProduct_ne_zero (hpos τ hτ j).ne'
  have hO : IsOpen
      {f : Fin 3 → EuclideanSpace ℝ (Fin 3) | 0 < Knot.tripleProduct (f 0) (f 1) (f 2)} :=
    isOpen_lt continuous_const
      (continuous_tripleProduct (continuous_apply 0) (continuous_apply 1) (continuous_apply 2))
  have h1 := Perturbation.eventually_deriv_ne_zero hY1 hperY hT himm
  have h2 := Perturbation.eventually_eq_iff hY1 hperY hT himm hcoin hwallY hind
  have h3 := Perturbation.eventually_frame_mem (br := br) hY1 hT hO hframe
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 (h1.and (h2.and h3))
  refine ⟨ε, hε, fun τ hτ => ⟨?_, hper τ, fun u hu => ?_⟩⟩
  · have h4 : ContDiff ℝ ∞ fun p : (Fin k → ℝ) × ℝ => ((τ, p.1, p.2) : P × (Fin k → ℝ) × ℝ) :=
      contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)
    exact hX.comp h4
  · have hu' : dist u 0 < ε := by
      rw [dist_zero_right, pi_norm_lt_iff hε]
      exact fun j => by simpa [Real.norm_eq_abs] using hu j
    obtain ⟨g1, g2, g3⟩ := H hu'
    refine ⟨fun t => g1 τ hτ 0 t, fun s t => ?_, fun j hj => ?_⟩
    · rw [show X τ u s = Y τ u (0, s).1 (0, s).2 from rfl,
        show X τ u t = Y τ u (0, t).1 (0, t).2 from rfl, g2 τ hτ (0, s) (0, t)]
      constructor
      · rintro (h | ⟨j, c, hj, h5, h6⟩)
        · exact Or.inl h.2
        · cases c
          · exact Or.inr ⟨j, hj, Or.inr ⟨h5.2, h6.2⟩⟩
          · exact Or.inr ⟨j, hj, Or.inl ⟨h5.2, h6.2⟩⟩
      · rintro (h | ⟨j, hj, h5 | h5⟩)
        · exact Or.inl ⟨rfl, h⟩
        · exact Or.inr ⟨j, true, hj, ⟨rfl, h5.1⟩, rfl, h5.2⟩
        · exact Or.inr ⟨j, false, hj, ⟨rfl, h5.1⟩, rfl, h5.2⟩
    · have h7 := g3 τ hτ j
      rw [hj] at h7
      exact h7

/-- Periodic bump functions separating finitely many distinct points of the circle: the `x`-th
function equals `1` at the `x`-th point and vanishes at the others. -/
theorem exists_bumps {ι : Type*} [Finite ι] (z : ι → ℝ) (hz : ∀ x y, SamePt (z x) (z y) → x = y) :
    ∃ β : ι → ℝ → ℝ, (∀ x, ContDiff ℝ ∞ (β x)) ∧ (∀ x t, β x (t + 2 * Real.pi) = β x t) ∧
      (∀ x, β x (z x) = 1) ∧ ∀ x y, x ≠ y → β x (z y) = 0 := by
  obtain ⟨r, hr, hsep⟩ := Pushoff.exists_pos_separation (c := 1) (fun x => ((0 : Fin 1), z x))
    fun x y h => hz x y h.2
  refine ⟨fun x => Pushoff.bump (r / 3) (z x), fun x => Pushoff.contDiff_bump _ _, fun x t => ?_,
    fun x => Pushoff.bump_center _ _, fun x y hxy => ?_⟩
  · have h := Pushoff.bump_add_int_mul (r / 3) (z x) t 1
    simpa using h
  · refine Pushoff.bump_eq_zero (by positivity) fun m => ?_
    have h := hsep y x (Ne.symm hxy) rfl m
    simp only at h
    linarith

/-- The cross product of two vectors of `ℝ³`. -/
noncomputable def cross (x y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

/-- The triple product of two vectors with their cross product is the square of the length of
the cross product. -/
theorem tripleProduct_cross (x y : EuclideanSpace ℝ (Fin 3)) :
    Knot.tripleProduct x y (cross x y) =
      (x 1 * y 2 - x 2 * y 1) ^ 2 + (x 2 * y 0 - x 0 * y 2) ^ 2 + (x 0 * y 1 - x 1 * y 0) ^ 2 := by
  rw [tripleProduct_eq]
  simp only [cross]
  simp
  ring

/-- Two linearly independent vectors of `ℝ³` and their cross product form a positive basis. -/
theorem tripleProduct_cross_pos {x y : EuclideanSpace ℝ (Fin 3)}
    (h : LinearIndependent ℝ ![x, y]) : 0 < Knot.tripleProduct x y (cross x y) := by
  rw [tripleProduct_cross]
  by_contra hcon
  have h0 : (x 1 * y 2 - x 2 * y 1) ^ 2 + (x 2 * y 0 - x 0 * y 2) ^ 2 +
      (x 0 * y 1 - x 1 * y 0) ^ 2 = 0 :=
    le_antisymm (not_lt.1 hcon) (by positivity)
  have s1 := sq_nonneg (x 1 * y 2 - x 2 * y 1)
  have s2 := sq_nonneg (x 2 * y 0 - x 0 * y 2)
  have s3 := sq_nonneg (x 0 * y 1 - x 1 * y 0)
  have h1 : x 1 * y 2 - x 2 * y 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)
  have h2 : x 2 * y 0 - x 0 * y 2 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)
  have h3 : x 0 * y 1 - x 1 * y 0 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)
  rw [LinearIndependent.pair_iff] at h
  have key : ∀ i : Fin 3, y i • x + (-x i) • y = 0 := by
    intro i
    ext l
    fin_cases i <;> fin_cases l <;> simp <;> linarith
  have hx : x = 0 := by
    ext l
    have := (h _ _ (key l)).2
    simpa using this
  have := (h 1 0 (by simp [hx])).1
  exact one_ne_zero this

/-- The cross product of two smooth maps is smooth. -/
theorem contDiff_cross {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    {f g : E → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n fun p => cross (f p) (g p) := by
  have hf' := contDiff_euclidean.1 hf
  have hg' := contDiff_euclidean.1 hg
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [cross] using ((hf' 1).mul (hg' 2)).sub ((hf' 2).mul (hg' 1))
  · simpa [cross] using ((hf' 2).mul (hg' 0)).sub ((hf' 0).mul (hg' 2))
  · simpa [cross] using ((hf' 0).mul (hg' 1)).sub ((hf' 1).mul (hg' 0))

/-- The corner of a cube depends smoothly on the half-side. -/
theorem contDiff_cubeCorner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (ε : Fin k → Bool) : ContDiff ℝ ∞ fun p => cubeCorner (f p) ε := by
  rw [contDiff_pi]
  intro j
  unfold cubeCorner
  by_cases hj : ε j
  · simpa [hj] using hf
  · simpa [hj] using hf.neg

/-- The alternating sum of an isotopy invariant over the corners of a cube inside a positive
unfolding does not depend on the size of the cube. -/
theorem cornerSum_eq_of_size [AddCommGroup A] {w : (ℝ → EuclideanSpace ℝ (Fin 3)) → A}
    (hw : IsIsotopyInvariant w) {a b : Fin k → ℝ}
    {X : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)} {δ η η' : ℝ} (hX : IsPosUnfOn δ X a b)
    (hη : 0 < η) (hηδ : η < δ) (hη' : 0 < η') (hηδ' : η' < δ) :
    cornerSum w X η = cornerSum w X η' := by
  unfold cornerSum
  refine Finset.sum_congr rfl fun ε _ => ?_
  congr 1
  have h := hw (fun τ => X (cubeCorner ((1 - τ) * η + τ * η') ε)) ?_ ?_
  · simpa using h
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1) * η + p.1 * η' := by fun_prop
    exact hX.1.comp ((contDiff_cubeCorner h1 ε).prodMk contDiff_snd)
  · intro τ hτ
    have h0 : 0 < (1 - τ) * η + τ * η' := by
      rcases eq_or_lt_of_le hτ.1 with h | h
      · subst h
        simpa using hη
      · have : 0 ≤ (1 - τ) * η := mul_nonneg (by linarith [hτ.2]) hη.le
        have : 0 < τ * η' := mul_pos h hη'
        linarith
    have h1 : (1 - τ) * η + τ * η' < δ := by
      have e1 : (1 - τ) * η ≤ (1 - τ) * δ := mul_le_mul_of_nonneg_left hηδ.le (by linarith [hτ.2])
      have e2 : τ * η' ≤ τ * δ := mul_le_mul_of_nonneg_left hηδ'.le hτ.1
      rcases eq_or_lt_of_le hτ.1 with h | h
      · subst h
        simpa using hηδ
      · have e3 : τ * η' < τ * δ := mul_lt_mul_of_pos_left hηδ' h
        nlinarith
    exact hX.isEmbCurve_cubeCorner h0 h1 ε

/-- The map sending `s` to the point of `ℝ ^ k` with `j`-th coordinate `s` and the other
coordinates those of `u` is smooth. -/
theorem contDiff_update (u : Fin k → ℝ) (j : Fin k) :
    ContDiff ℝ ∞ fun s : ℝ => Function.update u j s := by
  rw [contDiff_pi]
  intro i
  by_cases hi : i = j
  · subst hi
    have e : (fun s : ℝ => Function.update u i s i) = fun s => s := by
      funext s
      simp
    rw [e]
    exact contDiff_id
  · simpa [Function.update_of_ne hi] using contDiff_const

/-- In a positive unfolding the point of parameter `t` is a differentiable function of each
coordinate of `u`. -/
theorem IsPosUnfOn.differentiableAt_update {δ : ℝ}
    {X : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ} (h : IsPosUnfOn δ X a b)
    (u : Fin k → ℝ) (j : Fin k) (t s : ℝ) :
    DifferentiableAt ℝ (fun s => X (Function.update u j s) t) s := by
  have h1 : ContDiff ℝ ∞ fun s : ℝ => X (Function.update u j s) t :=
    h.1.comp ((contDiff_update u j).prodMk contDiff_const)
  exact (h1.differentiable (by simp)) s

/-- Two positive unfoldings of the same singular curve have the same alternating sums of an
isotopy invariant over all sufficiently small cubes. -/
theorem exists_cornerSum_eq [AddCommGroup A] {w : (ℝ → EuclideanSpace ℝ (Fin 3)) → A}
    (hw : IsIsotopyInvariant w) {a b : Fin k → ℝ}
    {X X' : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)} {δ δ' : ℝ} (hX : IsPosUnfOn δ X a b)
    (hX' : IsPosUnfOn δ' X' a b) (h0 : X 0 = X' 0) (hδ : 0 < δ) (hδ' : 0 < δ') :
    ∃ δ'' > 0, δ'' ≤ δ ∧ δ'' ≤ δ' ∧ ∀ η, 0 < η → η < δ'' → cornerSum w X η = cornerSum w X' η := by
  set Y : ℝ → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun l u t => (1 - l) • X u t + l • X' u t with hY
  have hYsm : ContDiff ℝ ∞ fun q : ℝ × (Fin k → ℝ) × ℝ => Y q.1 q.2.1 q.2.2 := by
    have e1 : ContDiff ℝ ∞ fun q : ℝ × (Fin k → ℝ) × ℝ => X q.2.1 q.2.2 :=
      hX.1.comp contDiff_snd
    have e2 : ContDiff ℝ ∞ fun q : ℝ × (Fin k → ℝ) × ℝ => X' q.2.1 q.2.2 :=
      hX'.1.comp contDiff_snd
    exact ((contDiff_const.sub contDiff_fst).smul e1).add (contDiff_fst.smul e2)
  have hY0 : ∀ l, Y l 0 = X 0 := by
    intro l
    funext t
    simp only [hY, ← h0]
    module
  have hsing := hX.isSingCurve hδ
  obtain ⟨δ₁, hδ₁, H⟩ := exists_isPosUnfOn_of_isCompact (T := Set.Icc (0 : ℝ) 1) isCompact_Icc
    (X := Y) (a := a) (b := b) hYsm
    (fun l u t => by simp only [hY, hX.2.1 u t, hX'.2.1 u t])
    (fun l _ => by rw [hY0 l]; exact hsing) (lt_min hδ hδ')
    (fun l _ u hu j hj => by
      have e1 : X u (a j) = X u (b j) :=
        ((hX.2.2 u fun i => (hu i).trans_le (min_le_left _ _)).2.1 _ _).2
          (Or.inr ⟨j, hj, isChordPair_self a b j⟩)
      have e2 : X' u (a j) = X' u (b j) :=
        ((hX'.2.2 u fun i => (hu i).trans_le (min_le_right _ _)).2.1 _ _).2
          (Or.inr ⟨j, hj, isChordPair_self a b j⟩)
      simp only [hY, e1, e2])
    (fun l hl j => by
      have hz : ∀ i : Fin k, |(0 : Fin k → ℝ) i| < δ := fun i => by simpa using hδ
      have hz' : ∀ i : Fin k, |(0 : Fin k → ℝ) i| < δ' := fun i => by simpa using hδ'
      have p1 := (hX.2.2 0 hz).2.2 j rfl
      have p2 := (hX'.2.2 0 hz').2.2 j rfl
      have e : sepVel (Y l) a b 0 j = (1 - l) • sepVel X a b 0 j + l • sepVel X' a b 0 j := by
        unfold sepVel
        have d1 := (hX.differentiableAt_update 0 j (a j) 0).hasDerivAt
        have d2 := (hX'.differentiableAt_update 0 j (a j) 0).hasDerivAt
        have d3 := (hX.differentiableAt_update 0 j (b j) 0).hasDerivAt
        have d4 := (hX'.differentiableAt_update 0 j (b j) 0).hasDerivAt
        have d5 : deriv (fun s => (1 - l) • X (Function.update 0 j s) (a j) +
            l • X' (Function.update 0 j s) (a j)) 0 =
            (1 - l) • deriv (fun s => X (Function.update 0 j s) (a j)) 0 +
              l • deriv (fun s => X' (Function.update 0 j s) (a j)) 0 :=
          ((d1.const_smul (1 - l)).add (d2.const_smul l)).deriv
        have d6 : deriv (fun s => (1 - l) • X (Function.update 0 j s) (b j) +
            l • X' (Function.update 0 j s) (b j)) 0 =
            (1 - l) • deriv (fun s => X (Function.update 0 j s) (b j)) 0 +
              l • deriv (fun s => X' (Function.update 0 j s) (b j)) 0 :=
          ((d3.const_smul (1 - l)).add (d4.const_smul l)).deriv
        simp only [hY]
        rw [d5, d6]
        module
      rw [hY0 l, e, tripleProduct_add_right, tripleProduct_smul_right, tripleProduct_smul_right]
      rw [← h0] at p2
      have q1 : 0 ≤ (1 - l) * Knot.tripleProduct (deriv (X 0) (a j)) (deriv (X 0) (b j))
          (sepVel X a b 0 j) := mul_nonneg (by linarith [hl.2]) p1.le
      have q2 : 0 ≤ l * Knot.tripleProduct (deriv (X 0) (a j)) (deriv (X 0) (b j))
          (sepVel X' a b 0 j) := mul_nonneg hl.1 p2.le
      rcases eq_or_lt_of_le hl.1 with h | h
      · subst h
        simpa using p1
      · have q3 := mul_pos h p2
        linarith)
  refine ⟨min δ₁ (min δ δ'), lt_min hδ₁ (lt_min hδ hδ'), (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), fun η hη hηδ => ?_⟩
  unfold cornerSum
  refine Finset.sum_congr rfl fun ε _ => ?_
  congr 1
  have h := hw (fun l => Y l (cubeCorner η ε)) ?_ ?_
  · simpa [hY] using h
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((p.1, cubeCorner η ε, p.2) : ℝ × (Fin k → ℝ) × ℝ) :=
      contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
    exact hYsm.comp h1
  · intro l hl
    exact (H l hl).isEmbCurve_cubeCorner hη (hηδ.trans_le (min_le_left _ _)) ε

/-- **Independence of the unfolding.**  The alternating sum of an isotopy invariant over the
corners of a positive unfolding of a singular curve depends only on the singular curve. -/
theorem cornerSum_eq_of_isPosUnfOn [AddCommGroup A] {w : (ℝ → EuclideanSpace ℝ (Fin 3)) → A}
    (hw : IsIsotopyInvariant w) {a b : Fin k → ℝ}
    {X X' : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)} {δ δ' η η' : ℝ} (hX : IsPosUnfOn δ X a b)
    (hX' : IsPosUnfOn δ' X' a b) (h0 : X 0 = X' 0) (hη : 0 < η) (hηδ : η < δ) (hη' : 0 < η')
    (hηδ' : η' < δ') : cornerSum w X η = cornerSum w X' η' := by
  obtain ⟨δ'', hδ'', h1, h2, h3⟩ := exists_cornerSum_eq hw hX hX' h0 (hη.trans hηδ)
    (hη'.trans hηδ')
  have hm : δ'' / 2 < δ'' := by linarith
  rw [cornerSum_eq_of_size hw hX hη hηδ (half_pos hδ'') (hm.trans_le h1),
    h3 _ (half_pos hδ'') hm,
    cornerSum_eq_of_size hw hX' (half_pos hδ'') (hm.trans_le h2) hη' hηδ']

open Classical in
/-- The value of the function `w` of curves on the singular curve `κ` with double points at the
parameters `a j`, `b j`: the alternating sum of `w` over the corners of a positive unfolding of
`κ`, and `0` if there is none.  For an isotopy invariant `w` it does not depend on the unfolding
(`Vassiliev.cornerSum_eq_singVal`). -/
noncomputable def singVal [AddCommGroup A] (w : (ℝ → EuclideanSpace ℝ (Fin 3)) → A)
    (κ : ℝ → EuclideanSpace ℝ (Fin 3)) (a b : Fin k → ℝ) : A :=
  if h : ∃ (X : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
      0 < δ ∧ IsPosUnfOn δ X a b ∧ X 0 = κ then
    cornerSum w h.choose (h.choose_spec.choose / 2)
  else 0

/-- The alternating sum of an isotopy invariant over the corners of a positive unfolding is the
value of the invariant on the singular curve at the centre of the unfolding. -/
theorem cornerSum_eq_singVal [AddCommGroup A] {w : (ℝ → EuclideanSpace ℝ (Fin 3)) → A}
    (hw : IsIsotopyInvariant w) {a b : Fin k → ℝ}
    {X : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)} {δ η : ℝ} (hX : IsPosUnfOn δ X a b)
    (hη : 0 < η) (hηδ : η < δ) : cornerSum w X η = singVal w (X 0) a b := by
  have h : ∃ (X' : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)) (δ' : ℝ),
      0 < δ' ∧ IsPosUnfOn δ' X' a b ∧ X' 0 = X 0 := ⟨X, δ, hη.trans hηδ, hX, rfl⟩
  unfold singVal
  rw [dif_pos h]
  obtain ⟨h1, h2, h3⟩ := h.choose_spec.choose_spec
  exact cornerSum_eq_of_isPosUnfOn hw hX h2 h3.symm hη hηδ (half_pos h1) (by linarith)

/-- Periodic bump functions for chord parameters: the `j`-th function equals `1` at `a j` and
vanishes at all the other chord parameters. -/
theorem IsChordParams.exists_bumps {a b : Fin k → ℝ} (hab : IsChordParams a b) :
    ∃ β : Fin k → ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (β j)) ∧ (∀ j t, β j (t + 2 * Real.pi) = β j t) ∧
      (∀ j, β j (a j) = 1) ∧ (∀ j l, l ≠ j → β j (a l) = 0) ∧ ∀ j l, β j (b l) = 0 := by
  obtain ⟨β, h1, h2, h3, h4⟩ := Vassiliev.exists_bumps (ι := Fin k ⊕ Fin k) (Sum.elim a b) (by
    rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (hab.1 x y h)
    · exact absurd h (hab.2.2 x y)
    · exact absurd h.symm (hab.2.2 y x)
    · exact congrArg Sum.inr (hab.2.1 x y h))
  refine ⟨fun j => β (Sum.inl j), fun j => h1 _, fun j => h2 _, fun j => h3 (Sum.inl j),
    fun j l hl => ?_, fun j l => ?_⟩
  · exact h4 (Sum.inl j) (Sum.inl l) fun h => hl (Sum.inl_injective h).symm
  · exact h4 (Sum.inl j) (Sum.inr l) (by simp)

/-- The velocity of a curve of a smooth family, as a derivative of the joint map. -/
theorem hasDerivAt_family {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hΓ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 p.2) (τ t : ℝ) :
    HasDerivAt (Γ τ) (fderiv ℝ (fun p : ℝ × ℝ => Γ p.1 p.2) (τ, t) (0, 1)) t := by
  have hG := ((hΓ.differentiable (by simp)) (τ, t)).hasFDerivAt
  have hγ : HasDerivAt (fun s : ℝ => ((τ, s) : ℝ × ℝ)) (0, 1) t :=
    (hasDerivAt_const t τ).prodMk (hasDerivAt_id t)
  exact hG.comp_hasDerivAt t hγ

/-- The velocities of the curves of a smooth family depend smoothly on both parameters. -/
theorem contDiff_deriv_family {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hΓ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 p.2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (Γ p.1) p.2 := by
  have e : (fun p : ℝ × ℝ => deriv (Γ p.1) p.2) =
      fun p => fderiv ℝ (fun p : ℝ × ℝ => Γ p.1 p.2) p (0, 1) := by
    funext p
    exact (hasDerivAt_family hΓ p.1 p.2).deriv
  rw [e]
  exact (hΓ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The push-off of a family of curves `Γ τ` along the cross products of the velocities at the
chord parameters, with the weights `u j * β j`. -/
noncomputable def pushFamily (Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (a b : Fin k → ℝ)
    (β : Fin k → ℝ → ℝ) (τ : ℝ) (u : Fin k → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Γ τ t + ∑ j, (u j * β j t) • cross (deriv (Γ τ) (a j)) (deriv (Γ τ) (b j))

/-- The push-off family is jointly smooth. -/
theorem contDiff_pushFamily {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hΓ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 p.2) (a b : Fin k → ℝ) {β : Fin k → ℝ → ℝ}
    (hβ : ∀ j, ContDiff ℝ ∞ (β j)) :
    ContDiff ℝ ∞ fun q : ℝ × (Fin k → ℝ) × ℝ => pushFamily Γ a b β q.1 q.2.1 q.2.2 := by
  unfold pushFamily
  have h1 : ContDiff ℝ ∞ fun q : ℝ × (Fin k → ℝ) × ℝ => Γ q.1 q.2.2 :=
    hΓ.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  refine h1.add (ContDiff.sum fun j _ => ?_)
  have h2 : ContDiff ℝ ∞ fun q : ℝ × (Fin k → ℝ) × ℝ => q.2.1 j * β j q.2.2 :=
    ((contDiff_apply ℝ ℝ j).comp (contDiff_fst.comp contDiff_snd)).mul
      ((hβ j).comp (contDiff_snd.comp contDiff_snd))
  have h3 : ∀ s : ℝ, ContDiff ℝ ∞ fun q : ℝ × (Fin k → ℝ) × ℝ => deriv (Γ q.1) s := fun s =>
    (contDiff_deriv_family hΓ).comp (contDiff_fst.prodMk contDiff_const)
  exact h2.smul (contDiff_cross (h3 _) (h3 _))

/-- The push-off family consists of closed curves. -/
theorem pushFamily_periodic {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hper : ∀ τ t, Γ τ (t + 2 * Real.pi) = Γ τ t) (a b : Fin k → ℝ) {β : Fin k → ℝ → ℝ}
    (hβ : ∀ j t, β j (t + 2 * Real.pi) = β j t) (τ : ℝ) (u : Fin k → ℝ) (t : ℝ) :
    pushFamily Γ a b β τ u (t + 2 * Real.pi) = pushFamily Γ a b β τ u t := by
  unfold pushFamily
  simp only [hper, hβ]

/-- The push-off family at `u = 0` is the given family. -/
theorem pushFamily_zero (Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (a b : Fin k → ℝ)
    (β : Fin k → ℝ → ℝ) (τ : ℝ) : pushFamily Γ a b β τ 0 = Γ τ := by
  funext t
  simp [pushFamily]

/-- The push-off does not move the points where all the bump functions vanish. -/
theorem pushFamily_apply_of_eq_zero (Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (a b : Fin k → ℝ)
    {β : Fin k → ℝ → ℝ} (τ : ℝ) (u : Fin k → ℝ) {t : ℝ} (h : ∀ j, β j t = 0) :
    pushFamily Γ a b β τ u t = Γ τ t := by
  simp [pushFamily, h]

/-- The push-off moves the point of parameter `a j` by `u j` times the `j`-th cross product. -/
theorem pushFamily_apply_left (Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (a b : Fin k → ℝ)
    {β : Fin k → ℝ → ℝ} (h1 : ∀ j, β j (a j) = 1) (h0 : ∀ j l, l ≠ j → β j (a l) = 0) (τ : ℝ)
    (u : Fin k → ℝ) (j : Fin k) :
    pushFamily Γ a b β τ u (a j) =
      Γ τ (a j) + u j • cross (deriv (Γ τ) (a j)) (deriv (Γ τ) (b j)) := by
  unfold pushFamily
  congr 1
  rw [Finset.sum_eq_single j]
  · rw [h1, mul_one]
  · intro l _ hl
    rw [h0 l j (Ne.symm hl), mul_zero, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- The separation velocities of the push-off family at `u = 0` are the cross products of the
velocities of the two branches. -/
theorem sepVel_pushFamily (Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (a b : Fin k → ℝ)
    {β : Fin k → ℝ → ℝ} (h1 : ∀ j, β j (a j) = 1) (h0 : ∀ j l, l ≠ j → β j (a l) = 0)
    (hb : ∀ j l, β j (b l) = 0) (τ : ℝ) (j : Fin k) :
    sepVel (pushFamily Γ a b β τ) a b 0 j = cross (deriv (Γ τ) (a j)) (deriv (Γ τ) (b j)) := by
  unfold sepVel
  have e1 : (fun s : ℝ => pushFamily Γ a b β τ (Function.update 0 j s) (a j)) =
      fun s => Γ τ (a j) + s • cross (deriv (Γ τ) (a j)) (deriv (Γ τ) (b j)) := by
    funext s
    rw [pushFamily_apply_left Γ a b h1 h0, Function.update_self]
  have e2 : (fun s : ℝ => pushFamily Γ a b β τ (Function.update 0 j s) (b j)) =
      fun _ => Γ τ (b j) := by
    funext s
    exact pushFamily_apply_of_eq_zero Γ a b τ _ fun l => hb l j
  rw [e1, e2]
  have d1 : HasDerivAt (fun s : ℝ => Γ τ (a j) + s • cross (deriv (Γ τ) (a j)) (deriv (Γ τ) (b j)))
      (cross (deriv (Γ τ) (a j)) (deriv (Γ τ) (b j))) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const
      (cross (deriv (Γ τ) (a j)) (deriv (Γ τ) (b j)))).const_add (Γ τ (a j))
    simpa using this
  rw [d1.deriv]
  simp

/-- **Invariance along paths.**  The value of an isotopy invariant on a singular curve is constant
along a smooth path of singular curves whose double points stay at the same parameters. -/
theorem singVal_eq_of_path [AddCommGroup A] {w : (ℝ → EuclideanSpace ℝ (Fin 3)) → A}
    (hw : IsIsotopyInvariant w) {a b : Fin k → ℝ} (hab : IsChordParams a b)
    {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} (hΓ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 p.2)
    (hper : ∀ τ t, Γ τ (t + 2 * Real.pi) = Γ τ t) {τ₀ τ₁ : ℝ} (h01 : τ₀ ≤ τ₁)
    (hsing : ∀ τ ∈ Set.Icc τ₀ τ₁, IsSingCurve (Γ τ) a b) :
    singVal w (Γ τ₀) a b = singVal w (Γ τ₁) a b := by
  obtain ⟨β, hβ, hβper, hβ1, hβ0, hβb⟩ := hab.exists_bumps
  have hXsm := contDiff_pushFamily hΓ a b hβ
  obtain ⟨δ, hδ, H⟩ := exists_isPosUnfOn_of_isCompact (T := Set.Icc τ₀ τ₁) isCompact_Icc hXsm
    (pushFamily_periodic hper a b hβper)
    (fun τ hτ => by rw [pushFamily_zero]; exact hsing τ hτ) one_pos
    (fun τ hτ u _ j hj => by
      rw [pushFamily_apply_left Γ a b hβ1 hβ0, pushFamily_apply_of_eq_zero Γ a b τ u
        (fun l => hβb l j), hj, zero_smul, add_zero]
      exact (hsing τ hτ).apply_eq j)
    (fun τ hτ j => by
      rw [pushFamily_zero, sepVel_pushFamily Γ a b hβ1 hβ0 hβb]
      exact tripleProduct_cross_pos ((hsing τ hτ).2.2.2 j))
  have e0 := cornerSum_eq_singVal hw (H τ₀ (Set.left_mem_Icc.2 h01)) (half_pos hδ)
    (by linarith)
  have e1 := cornerSum_eq_singVal hw (H τ₁ (Set.right_mem_Icc.2 h01)) (half_pos hδ)
    (by linarith)
  rw [pushFamily_zero] at e0 e1
  rw [← e0, ← e1]
  unfold cornerSum
  refine Finset.sum_congr rfl fun ε _ => ?_
  congr 1
  have h := hw (fun l => pushFamily Γ a b β (τ₀ + l * (τ₁ - τ₀)) (cubeCorner (δ / 2) ε)) ?_ ?_
  · simpa using h
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        ((τ₀ + p.1 * (τ₁ - τ₀), cubeCorner (δ / 2) ε, p.2) : ℝ × (Fin k → ℝ) × ℝ) :=
      (contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk
        (contDiff_const.prodMk contDiff_snd)
    exact hXsm.comp h1
  · intro l hl
    have hl' : τ₀ + l * (τ₁ - τ₀) ∈ Set.Icc τ₀ τ₁ := by
      constructor
      · nlinarith [hl.1, hl.2]
      · nlinarith [hl.1, hl.2]
    exact (H _ hl').isEmbCurve_cubeCorner (half_pos hδ) (by linarith) ε

end Vassiliev
