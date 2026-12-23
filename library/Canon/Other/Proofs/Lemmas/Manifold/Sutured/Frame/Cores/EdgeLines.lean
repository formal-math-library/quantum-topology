import Canon.Other.Proofs.Lemmas.Manifold.ConstrainedBand
import Canon.Other.Proofs.Lemmas.Manifold.FlowSpeed
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Lines across a level that keep the whole turns of an angle

Let the regular levels `|k| ≤ b`, one level if `b = 0`, be transversal to the whole turns of an
angle `θ`. Then a band a little wider is run through by lines on which `k` rises at unit speed,
`θ` moves at bounded speed, and `θ` stands still near its whole turns.

## Main definitions

* `Canon.Sutured.IsEdgeLines`

## Main results

* `Canon.Sutured.exists_isEdgeLines`, `Canon.Sutured.IsEdgeLines.affine`,
  `Canon.Sutured.IsEdgeLines.shift`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The flow `Φ` of `X` runs across the band `|k| ≤ δ` at unit speed, moves `θ` at speed at most
`M` and not at all within `η` of its whole turns, which are transversal to the levels of `k`. -/
structure IsEdgeLines (k θ : N → ℝ) (δ η M : ℝ) (Φ : ℝ → N → N)
    (X : (x : N) → TangentSpace (𝓡 3) x) : Prop where
  continuous : Continuous fun p : ℝ × N => Φ p.1 p.2
  map_zero : ∀ x, Φ 0 x = x
  map_add : ∀ s t x, Φ (s + t) x = Φ s (Φ t x)
  integral : ∀ x, IsMIntegralCurve (fun s => Φ s x) X
  speed : ∀ x, |k x| ≤ δ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x (X x) = (1 : ℝ)
  bound : ∀ x, |k x| ≤ δ → |(show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ x (X x))| ≤ M
  still : ∀ x, |k x| ≤ δ → |sin (θ x / 2)| ≤ η → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ x (X x) = (0 : ℝ)
  transverse : ∀ x, |k x| ≤ δ → |sin (θ x / 2)| ≤ η →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, θ y)) x)
  height : ∀ x τ, |k x| ≤ δ → |k x + τ| ≤ δ → k (Φ τ x) = k x + τ
  turn : ∀ x τ (n : ℤ), |k x| ≤ δ → |k x + τ| ≤ δ → θ x = 2 * π * n → θ (Φ τ x) = 2 * π * n

/-- Lines of an angle are lines of its negative and of its translates by whole turns. -/
theorem IsEdgeLines.affine {k θ : N → ℝ} {δ η M : ℝ} {Φ : ℝ → N → N}
    {X : (x : N) → TangentSpace (𝓡 3) x} (h : IsEdgeLines k θ δ η M Φ X)
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (n : ℤ) :
    IsEdgeLines k (fun x => s * θ x + 2 * π * n) δ η M Φ X := by
  have hd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) θ x := fun x => (hθ x).mdifferentiableAt (by simp)
  have hder : ∀ x v, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => s * θ y + 2 * π * n) x v) =
      s * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ x v) := fun x v => by
    have hF : HasFDerivAt (fun r => s * r + 2 * π * n) (s • ContinuousLinearMap.id ℝ ℝ) (θ x) :=
      (((ContinuousLinearMap.id ℝ ℝ).hasFDerivAt).const_smul s).add_const _
    exact DFunLike.congr_fun (hF.hasMFDerivAt.comp x (hd x).hasMFDerivAt).mfderiv v
  have habs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hsin : ∀ x, |sin ((s * θ x + 2 * π * n) / 2)| = |sin (θ x / 2)| := fun x => by
    rw [show (s * θ x + 2 * π * n) / 2 = s * (θ x / 2) + n * π by ring, sin_add_int_mul_pi,
      abs_mul, abs_neg_one_zpow, one_mul]
    rcases hs with rfl | rfl <;> simp
  refine ⟨h.continuous, h.map_zero, h.map_add, h.integral, h.speed, fun x hx => ?_,
    fun x hx hx' => ?_, fun x hx hx' p => ?_, h.height, fun x τ m hx hτ hm => ?_⟩
  · rw [hder, abs_mul, habs, one_mul]
    exact h.bound x hx
  · refine (hder x (X x)).trans ?_
    rw [show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ x (X x)) = 0 from h.still x hx (hsin x ▸ hx'),
      mul_zero]
  · have hs0 : s ≠ 0 := fun h0 => by simp [h0] at habs
    obtain ⟨v, hv, hv'⟩ := exists_mfderiv_pair ((hk x).mdifferentiableAt (by simp)) (hd x)
      (h.transverse x hx (hsin x ▸ hx')) (show ℝ × ℝ from p).1 ((show ℝ × ℝ from p).2 / s)
    refine ⟨v, (mfderiv_pair_apply ((hk x).mdifferentiableAt (by simp))
      (((contMDiff_const.mul hθ).add contMDiff_const x).mdifferentiableAt (by simp :
        (∞ : WithTop ℕ∞) ≠ 0)) v).trans (Prod.ext hv ((hder x v).trans ?_))⟩
    rw [hv', mul_div_cancel₀ _ hs0]
  · obtain ⟨j, hj⟩ : ∃ j : ℤ, θ x = 2 * π * j := by
      rcases hs with rfl | rfl
      · exact ⟨m - n, by push_cast; linarith⟩
      · exact ⟨n - m, by push_cast; linarith⟩
    show s * θ (Φ τ x) + 2 * π * n = _
    rw [h.turn x τ j hx hτ hj, ← hj]
    exact hm

/-- Lines about a shifted level are lines about the level itself in a narrower band. -/
theorem IsEdgeLines.shift {k θ : N → ℝ} {c δ δ' η M : ℝ} {Φ : ℝ → N → N}
    {X : (x : N) → TangentSpace (𝓡 3) x} (h : IsEdgeLines (fun x => k x + c) θ δ η M Φ X)
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ)
    (hδ : δ' + |c| ≤ δ) : IsEdgeLines k θ δ' η M Φ X := by
  have hkd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k x := fun x => (hk x).mdifferentiableAt (by simp)
  have hd : ∀ x v, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => k y + c) x v) =
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x v) := fun x v =>
    DFunLike.congr_fun (((hasFDerivAt_id (k x)).add_const c).hasMFDerivAt.comp x
      (hkd x).hasMFDerivAt).mfderiv v
  have hin : ∀ {r : ℝ}, |r| ≤ δ' → |r + c| ≤ δ := fun {r} hr => by linarith [abs_add_le r c]
  refine ⟨h.continuous, h.map_zero, h.map_add, h.integral, fun x hx => (hd x _).symm.trans
    (h.speed x (hin hx)), fun x hx => h.bound x (hin hx), fun x hx => h.still x (hin hx),
    fun x hx hs p => ?_, fun x τ hx hτ => ?_, fun x τ n hx hτ => h.turn x τ n (hin hx) ?_⟩
  · obtain ⟨v, hv, hv'⟩ := exists_mfderiv_pair ((hk.add contMDiff_const x).mdifferentiableAt
      (by simp)) ((hθ x).mdifferentiableAt (by simp)) (h.transverse x (hin hx) hs)
      (show ℝ × ℝ from p).1 (show ℝ × ℝ from p).2
    exact ⟨v, (mfderiv_pair_apply (hkd x) ((hθ x).mdifferentiableAt (by simp)) v).trans
      (Prod.ext ((hd x v).symm.trans hv) hv')⟩
  · linarith [show k (Φ τ x) + c = k x + c + τ from
      h.height x τ (hin hx) (by rw [add_right_comm]; exact hin hτ)]
  · rw [add_right_comm]
    exact hin hτ

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- A band of regular levels that are transversal to the whole turns of an angle has lines across
a band a little wider. With `b = 0` the first is one level. -/
theorem exists_isEdgeLines {k θ : N → ℝ} (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) {a b : ℝ} (hb : 0 ≤ b) (hba : b < a)
    (hC : IsCompact {x | |k x| ≤ a})
    (hreg : ∀ x, |k x| ≤ b → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0)
    (htr : ∀ x, |k x| ≤ b → sin (θ x / 2) = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, θ y)) x)) :
    ∃ δ ∈ Ioo b a, ∃ η > (0 : ℝ), ∃ M, ∃ Φ X, IsEdgeLines k θ δ η M Φ X := by
  set U₁ := interior {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0}
  set U₂ := interior {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, θ y)) x)}
  have hsin : Continuous fun x => sin (θ x / 2) := continuous_sin.comp (hθ.continuous.div_const 2)
  obtain ⟨m₁, hm₁, hm₁C⟩ := (hC.diff (isOpen_interior : IsOpen U₁)).exists_forall_le' (a := b)
    hk.continuous.abs.continuousOn fun x hx => lt_of_not_ge fun h => hx.2
      (mem_interior_iff_mem_nhds.2 (eventually_mfderiv_ne_zero hk (hreg x h)))
  obtain ⟨m₂, hm₂, hm₂C⟩ := (hC.diff (isOpen_interior : IsOpen U₂)).exists_forall_le' (a := 0)
    ((continuous_const.max (hk.continuous.abs.sub continuous_const)).add
      hsin.abs).continuousOn (f := fun x => max 0 (|k x| - b) + |sin (θ x / 2)|) fun x hx => by
      refine lt_of_le_of_ne (by positivity) fun h => hx.2 ?_
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (le_max_left _ _) (abs_nonneg _)).1 h.symm
      exact mem_interior_iff_mem_nhds.2 (eventually_surjective_mfderiv_prod hk hθ
        (htr x (by linarith [le_max_right 0 (|k x| - b)]) (abs_eq_zero.1 h2)))
  set δ := min ((a + b) / 2) (min ((m₁ + b) / 2) (b + m₂ / 4))
  have hδb : b < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδ : 0 < δ := hb.trans_lt hδb
  have hδa : δ < a := (min_le_left _ _).trans_lt (by linarith)
  set C : Set N := {x | |k x| ≤ δ}
  have hCc : IsCompact C := hC.of_isClosed_subset (isClosed_le hk.continuous.abs continuous_const)
    fun x hx => le_trans hx hδa.le
  have hreg' : ∀ x ∈ C, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0 := fun x hx =>
    interior_subset (by_contra fun h => by
      linarith [hm₁C x ⟨le_trans hx hδa.le, h⟩, show |k x| ≤ δ from hx,
        show δ ≤ (m₁ + b) / 2 from (min_le_right _ _).trans (min_le_left _ _)])
  have htr' : ∀ x ∈ C, |sin (θ x / 2)| ≤ m₂ / 4 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, θ y)) x) := fun x hx hs =>
    interior_subset (by_contra fun h => by
      have h' : max 0 (|k x| - b) ≤ m₂ / 4 := max_le (by positivity) (by
        linarith [show |k x| ≤ δ from hx,
          show δ ≤ b + m₂ / 4 from (min_le_right _ _).trans (min_le_right _ _)])
      linarith [show m₂ ≤ max 0 (|k x| - b) + |sin (θ x / 2)| from
        hm₂C x ⟨le_trans hx hδa.le, h⟩])
  set Z : Unit → Set N := fun _ => {x | |sin (θ x / 2)| ≤ m₂ / 4}
  obtain ⟨X, K, V, W, hX, hK, hX0, hV, hCV, hXk, hW⟩ :=
    exists_constrained_field (σ := fun _ : Unit => θ) (Z := Z) hk (fun _ => hθ) hCc
      (fun _ => isClosed_le hsin.abs continuous_const) fun x hx c v => by
        by_cases hs : |sin (θ x / 2)| ≤ m₂ / 4
        · obtain ⟨w, hw, hw'⟩ := exists_mfderiv_pair ((hk x).mdifferentiableAt (by simp))
            ((hθ x).mdifferentiableAt (by simp)) (htr' x hx hs) c (v ())
          exact ⟨w, hw, fun _ _ => hw'⟩
        · obtain ⟨w, hw⟩ := exists_mfderiv_single (hreg' x hx) c
          exact ⟨w, hw, fun _ h => absurd h hs⟩
  obtain ⟨hW₁, hCW, hWθ⟩ := hW ()
  obtain ⟨Φ, h0, hadd, hint, -⟩ := exists_flow_of_eq_zero hX hK hX0
  obtain ⟨M, hM⟩ := hCc.exists_bound_of_continuousOn
    ((continuousOn_mfderiv_apply isOpen_univ hθ.contMDiffOn hX.contMDiffOn).mono (subset_univ C))
  have hline : ∀ x τ, |k x| ≤ δ → |k x + τ| ≤ δ → ∀ s ∈ Icc (min 0 τ) (max 0 τ),
      k (Φ s x) = k x + s ∧ Φ s x ∈ C := by
    intro x τ hx hτ s hs
    have hmem : ∀ s ∈ Icc (min 0 τ) (max 0 τ), |k x + s| ≤ δ := fun s hs => by
      rw [abs_le] at hx hτ ⊢
      rcases le_total 0 τ with h | h <;> simp [h] at hs <;> constructor <;> linarith
    have h := map_curve_eq_add_smul (v := (1 : ℝ)) (hint x) hk.continuous hV
      (fun y hy => ⟨(hk y).mdifferentiableAt (by simp), hXk y hy⟩)
      (t₀ := 0) (a := min 0 τ) (b := max 0 τ) ⟨min_le_left _ _, le_max_left _ _⟩
      (fun r hr he => hCV (show |k (Φ r x)| ≤ δ by
        simp only [h0, sub_zero, smul_eq_mul, mul_one] at he
        rw [he]
        exact hmem r hr)) s hs
    simp only [h0, sub_zero, smul_eq_mul, mul_one] at h
    exact ⟨h, show |k (Φ s x)| ≤ δ from h ▸ hmem s hs⟩
  refine ⟨δ, ⟨hδb, hδa⟩, m₂ / 4, by positivity, M, Φ, X,
    (contMDiff_flow_of_eq_zero hX h0 hint hK hX0).continuous, h0, hadd, hint,
    fun x hx => hXk x (hCV hx), fun x hx => hM x hx,
    fun x hx hs => hWθ x (hCW ⟨hx, hs⟩), htr', fun x τ hx hτ => (hline x τ hx hτ τ
      ⟨min_le_right _ _, le_max_right _ _⟩).1, fun x τ n hx hτ hn => ?_⟩
  have h := map_curve_eq_add_smul (v := (0 : ℝ)) (hint x) hθ.continuous hW₁
    (fun y hy => ⟨(hθ y).mdifferentiableAt (by simp), hWθ y hy⟩)
    (t₀ := 0) (a := min 0 τ) (b := max 0 τ) ⟨min_le_left _ _, le_max_left _ _⟩
    (fun r hr he => hCW ⟨(hline x τ hx hτ r hr).2, by
      simp only [h0, smul_zero, add_zero] at he
      show |sin (θ (Φ r x) / 2)| ≤ m₂ / 4
      rw [he, hn, show 2 * π * n / 2 = n * π by ring, sin_int_mul_pi]
      simpa using (by positivity : 0 ≤ m₂ / 4)⟩) τ ⟨min_le_right _ _, le_max_right _ _⟩
  simp only [h0, smul_zero, add_zero] at h
  exact h.trans hn

end Canon.Sutured
