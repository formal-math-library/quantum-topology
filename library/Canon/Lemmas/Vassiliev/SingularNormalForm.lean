/-
The normal form of a singular knot.
-/
import Canon.Lemmas.Knot.AmbientEquivalence
import Canon.Lemmas.PLAlexander.PlanarTwist
import Canon.Lemmas.Vassiliev.CurveDiffeo
import Canon.Lemmas.Vassiliev.CurveVal
import Canon.Lemmas.Vassiliev.PositivePushoff
import Canon.Lemmas.Vassiliev.Windows
import Canon.Vassiliev.Symbol

/-!
# The normal form of a singular knot

Every singular knot in `ℝ³` with `k` double points has a positive resolution that is isotopic,
corner by corner, to the push-offs of one closed curve in normal form: a curve with windows
around its double points, pushed up or down at every double point by a bump function.

## Main result

* `Vassiliev.exists_isWindowed_of_singularLink`: the normal form.
-/

open scoped Manifold ContDiff

namespace Vassiliev

open PolyLink Knot

variable {k : ℕ}

/-- **The positive resolution by push-offs, in coordinates.**  After a rotation of space the
singular knot `K` is a singular curve `κ₀` whose double points are regular for the vertical
direction, and for every width `δ` the positive resolution of `K` is isotopic to the curves
obtained from `κ₀` by pushing the first branch of every double point up or down with a bump of
width `δ`. -/
theorem exists_pushoff_resolution (K : MarkedSingularLink 𝓘(ℝ, R3) R3 1 k) :
    ∃ (κ₀ : ℝ → R3) (up : Fin k → Bool),
      IsSingCurve κ₀ (fun l => (K.branch l true).2) (fun l => (K.branch l false).2) ∧
      IsRegularDir κ₀ (fun l => (K.branch l true).2) (fun l => (K.branch l false).2)
        (EuclideanSpace.single 2 1) ∧
      (∀ l, up l = true ↔
        0 < cross2 (deriv κ₀ (K.branch l true).2) (deriv κ₀ (K.branch l false).2)) ∧
      ∀ δ : ℝ, 0 < δ → ∃ (T : (Fin k → Bool) → Link 𝓘(ℝ, R3) R3 1) (ζ : Fin k → ℝ → ℝ),
        K.IsPositiveResolution T ∧ (∀ l, ContDiff ℝ ∞ (ζ l)) ∧
        (∀ l t, ζ l (t + 2 * Real.pi) = ζ l t) ∧ (∀ l, ζ l (K.branch l true).2 = 1) ∧
        (∀ l t, 0 ≤ ζ l t ∧ ζ l t ≤ 1) ∧
        (∀ l t, ζ l t ≠ 0 → ∃ m : ℤ, |t - (K.branch l true).2 - m * (2 * Real.pi)| < δ) ∧
        ∀ ε : Fin k → Bool, ∃ L : Link 𝓘(ℝ, R3) R3 1, (T ε).IsotopicB L ∧
          ∀ t, L 0 t = κ₀ t +
            (∑ l, (if ε l = up l then (1 : ℝ) else -1) * ζ l t) • EuclideanSpace.single 2 1 := by
  obtain ⟨A, up, hsing, hreg, hup, hδ⟩ := exists_isPositiveResolution_pushoff K
  refine ⟨fun t => A (K 0 t), up, hsing, hreg, fun l => ?_, fun δ hδpos => ?_⟩
  · rw [hup l, Knot.tripleProduct_single_two]
    rfl
  · obtain ⟨T, ζ, hT, h1, h2, h3, h4, h5, h6⟩ := hδ δ hδpos
    exact ⟨T, ζ, hT, h1, h2, h3, fun l t => h4 l t, h5, h6⟩

/-! ### The assembly -/

/-- Two points on one vertical line differ by a multiple of the vertical unit vector. -/
theorem sub_eq_smul_single_of_sameProj {p q : R3} (h : SameProj p q) :
    p - q = (p 2 - q 2) • (EuclideanSpace.single 2 1 : R3) := by
  apply ext3
  · simp [h.1]
  · simp [h.2]
  · simp

/-- Two vectors that are linearly independent together with the vertical unit vector have
linearly independent horizontal projections. -/
theorem cross2_ne_zero_of_linearIndependent {u v : R3}
    (h : LinearIndependent ℝ ![u, v, (EuclideanSpace.single 2 1 : R3)]) : cross2 u v ≠ 0 := by
  intro h0
  unfold cross2 at h0
  rw [Fintype.linearIndependent_iff] at h
  have key : ∀ α β : ℝ, α * u 0 + β * v 0 = 0 → α * u 1 + β * v 1 = 0 → α = 0 ∧ β = 0 := by
    intro α β h1 h2
    have h3 := h ![α, β, -(α * u 2 + β * v 2)] (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      apply ext3
      · simpa using h1
      · simpa using h2
      · simp)
    exact ⟨by simpa using h3 0, by simpa using h3 1⟩
  by_cases hu0 : u 0 = 0
  · by_cases hu1 : u 1 = 0
    · have := (key 1 0 (by simp [hu0]) (by simp [hu1])).1
      exact one_ne_zero this
    · have := (key (v 1) (-u 1) (by rw [hu0] at h0 ⊢; linarith) (by ring)).2
      exact hu1 (by linarith)
  · have := (key (v 0) (-u 0) (by ring) (by linarith)).2
    exact hu0 (by linarith)

/-- **The normal form of a singular knot.**  A singular knot `K` with `k` double points has a
positive resolution `T` and a closed curve `κ` with windows at the parameters of the double
points of `K`, with bumps `ζ`, such that every knot `T ε` is isotopic to a knot that runs
through the curve `κ` raised by `ζ l` if `ε l = up l` and lowered by `ζ l` otherwise. -/
theorem exists_isWindowed_of_singularLink
    (K : MarkedSingularLink 𝓘(ℝ, R3) R3 1 k) :
    ∃ (T : (Fin k → Bool) → Link 𝓘(ℝ, R3) R3 1) (κ : ℝ → R3) (ζ : Fin k → ℝ → ℝ)
      (up : Fin k → Bool) (η μ : ℝ) (x y : Fin k → R3)
      (L : (Fin k → Bool) → Link 𝓘(ℝ, R3) R3 1),
      K.IsPositiveResolution T ∧
      IsWindowed κ (fun l => (K.branch l true).2) (fun l => (K.branch l false).2) up η μ x y ∧
      IsBumpSystem ζ (fun l => (K.branch l true).2) η ∧
      ∀ ε, (T ε).IsotopicB (L ε) ∧ ∀ t, L ε 0 t =
        withHeight (κ t) ((κ t) 2 + ∑ l, (if ε l = up l then 1 else -1) * ζ l t) := by
  obtain ⟨κ₀, up, hsing, hreg, hupiff, hres⟩ := exists_pushoff_resolution K
  set a : Fin k → ℝ := fun l => (K.branch l true).2 with ha
  set b : Fin k → ℝ := fun l => (K.branch l false).2 with hb
  have hchord : IsChordParams a b := isChordParams_branch K
  have hκ₀ : ContDiff ℝ ∞ κ₀ := hsing.1
  have hdouble₀ : ∀ l, κ₀ (a l) = κ₀ (b l) := fun l =>
    (hsing.2.2.1 (a l) (b l)).2 (Or.inr ⟨l, Or.inl ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩⟩)
  -- the hypotheses of the twists
  have hp : ∀ j j', j ≠ j' → ¬ SameProj (κ₀ (a j)) (κ₀ (a j')) := by
    intro j j' hjj' h
    have h1 := sub_eq_smul_single_of_sameProj h
    by_cases hr : (κ₀ (a j)) 2 - (κ₀ (a j')) 2 = 0
    · rw [hr, zero_smul, sub_eq_zero] at h1
      rcases (hsing.2.2.1 (a j) (a j')).1 h1 with hs | ⟨l, ⟨-, hl⟩ | ⟨hl, -⟩⟩
      · exact hjj' (hchord.1 j j' hs)
      · exact hchord.2.2 j' l hl
      · exact hchord.2.2 j l hl
    · exact hreg.2.2.2.1 (a j) j' _ hr h1
  have hab : ∀ j, (deriv κ₀ (a j)) 0 * (deriv κ₀ (b j)) 1 -
      (deriv κ₀ (a j)) 1 * (deriv κ₀ (b j)) 0 ≠ 0 := fun j =>
    cross2_ne_zero_of_linearIndependent (hreg.2.1 j)
  obtain ⟨Ψ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_diffeo_crossings_pos
    (fun j => κ₀ (a j)) (fun j => deriv κ₀ (a j)) (fun j => deriv κ₀ (b j)) hp hab
  have he : ∀ (x : R3) (r : ℝ), Ψ (x + r • (EuclideanSpace.single 2 1 : R3)) =
      Ψ x + r • (EuclideanSpace.single 2 1 : R3) := fun x r => h2 x _ r (by simp) (by simp)
  have hsing' : IsSingCurve (Ψ ∘ κ₀) a b := hsing.comp_diffeomorph Ψ h1
  have hreg' : IsRegularDir (Ψ ∘ κ₀) a b (EuclideanSpace.single 2 1) :=
    IsRegularDir.comp_diffeomorph hsing hreg Ψ h1 he
  have hΨs : ContDiff ℝ ∞ Ψ := contMDiff_iff_contDiff.1 Ψ.contMDiff
  have hderiv : ∀ t, deriv (Ψ ∘ κ₀) t = fderiv ℝ Ψ (κ₀ t) (deriv κ₀ t) :=
    deriv_comp_smooth hΨs hκ₀
  -- the hypotheses of the windows
  have hper : ∀ t, (Ψ ∘ κ₀) (t + 2 * Real.pi) = (Ψ ∘ κ₀) t := fun t =>
    (hsing'.2.2.1 (t + 2 * Real.pi) t).2 (Or.inl ⟨1, by ring⟩)
  have hdouble : ∀ l, (Ψ ∘ κ₀) (a l) = (Ψ ∘ κ₀) (b l) := fun l => congrArg Ψ (hdouble₀ l)
  have hproj : ∀ l t, SameProj ((Ψ ∘ κ₀) t) ((Ψ ∘ κ₀) (a l)) → SamePt t (a l) ∨ SamePt t (b l) := by
    intro l t h
    have h9 := sub_eq_smul_single_of_sameProj h
    by_cases hr : ((Ψ ∘ κ₀) t) 2 - ((Ψ ∘ κ₀) (a l)) 2 = 0
    · rw [hr, zero_smul, sub_eq_zero] at h9
      rcases (hsing'.2.2.1 t (a l)).1 h9 with hs | ⟨j, ⟨-, hj⟩ | ⟨hj1, hj2⟩⟩
      · exact Or.inl hs
      · exact absurd hj (hchord.2.2 l j)
      · have hlj : l = j := hchord.1 l j hj2
        subst hlj
        exact Or.inr hj1
    · exact absurd h9 (hreg'.2.2.2.1 t l _ hr)
  have hup : ∀ l, 0 < (if up l then 1 else -1 : ℝ) *
      cross2 (deriv (Ψ ∘ κ₀) (a l)) (deriv (Ψ ∘ κ₀) (b l)) := by
    intro l
    rw [hderiv, hderiv, ← hdouble₀ l]
    have hne : cross2 (deriv κ₀ (a l)) (deriv κ₀ (b l)) ≠ 0 := hab l
    by_cases hu : up l = true
    · rw [if_pos hu, one_mul]
      exact (h7 _ _ _).2 ((hupiff l).1 hu)
    · have hneg : cross2 (deriv κ₀ (a l)) (deriv κ₀ (b l)) < 0 :=
        lt_of_le_of_ne (not_lt.1 fun h => hu ((hupiff l).2 h)) hne
      have hpos : 0 < cross2 (deriv κ₀ (b l)) (deriv κ₀ (a l)) := by
        rw [cross2_antisymm]; linarith
      have h10 := (h7 (κ₀ (a l)) (deriv κ₀ (b l)) (deriv κ₀ (a l))).2 hpos
      rw [cross2_antisymm] at h10
      rw [if_neg hu]
      linarith
  have hposa : ∀ l, 0 < cross2 ((Ψ ∘ κ₀) (a l)) (deriv (Ψ ∘ κ₀) (a l)) := by
    intro l
    rw [hderiv]
    exact (h4 l).1
  have hposb : ∀ l, 0 < cross2 ((Ψ ∘ κ₀) (b l)) (deriv (Ψ ∘ κ₀) (b l)) := by
    intro l
    rw [hderiv, Function.comp_apply, ← hdouble₀ l]
    exact (h4 l).2
  have hangle : ∀ l l', l ≠ l' → cross2 ((Ψ ∘ κ₀) (a l)) ((Ψ ∘ κ₀) (a l')) ≠ 0 :=
    fun l l' hll' => h6 l l' hll'
  obtain ⟨η₀, hη₀, hwin⟩ :=
    exists_isWindowed hsing'.1 hper hchord hdouble hproj up hup hposa hposb hangle
  obtain ⟨μ, x, y, hW⟩ := hwin η₀ hη₀ le_rfl
  obtain ⟨T, ζ, hT, z1, z2, z3, z4, z5, hL⟩ := hres η₀ hη₀
  choose L₀ hL₀iso hL₀ using hL
  refine ⟨T, Ψ ∘ κ₀, ζ, up, η₀, μ, x, y, fun ε => (L₀ ε).mapDiffeo Ψ, hT, hW,
    ⟨z1, z2, z3, fun l t => z4 l t, fun l t h => ?_⟩, fun ε => ⟨?_, fun t => ?_⟩⟩
  · obtain ⟨m, hm⟩ := z5 l t h
    exact ⟨m, hm.le⟩
  · exact (hL₀iso ε).trans (Link.isotopic_mapDiffeo_of_det_pos (L₀ ε) Ψ h1).symm
  · rw [Link.mapDiffeo_apply, hL₀, he]
    apply ext3 <;> simp [withHeight]

end Vassiliev
