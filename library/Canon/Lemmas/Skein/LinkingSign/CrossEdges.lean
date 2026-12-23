/-
The model cocycles of a crossing and of its smoothings on the edges of the strips in the box.
-/
import Canon.Lemmas.Skein.LinkingSign.CrossModel
import Canon.Lemmas.Skein.FrameSign.CutClosingManifold
import Canon.Lemmas.FundamentalGroup.CocycleSeg

/-!
# Implanted model cocycles on the edges of the strips in the box of a crossing

Let two model cocycles, of the standard crossing or of one of its smoothings, be implanted
through an oriented coordinate ball `φ` in one cocycle of a three-manifold
(`Skein.IsOrientedBall.exists_isCocycleOn_implant`): each implant `Ψ` takes the value
`u a * μ p * u b` on the image of a path `p` from `a` to `b` of the open cube, with a gauge `u`
which is not known.  This file compares the two implants on the upper edges of the strips which
close a cut of the crossing in the box (`Skein.KauffmanSphere.IsBoxStrip`), prolonged through
their flat ends to the distance `11/4` from the centre.

The two implants agree with the given cocycle outside the box, and the models are trivial on the
paths of the closed upper half of the shell between the box and the cube; so the product of the
two gauges is constant there (`Skein.IsOrientedBall.gauge_mul_eq_of_implants`).  As the edges of
two closings of one cut have the same end points, the gauges cancel in the product of the values
of the two implants on the edges (`Skein.IsOrientedBall.prod_segOn_boxStrip_mul`), which is
therefore the product of the values of the models: `-1` on the two strands of the crossing and
`1` on the two bands of a smoothing.  The push-off signs of two closings of one cut are compared
in this way in `Skein.KauffmanSphere.IsCrossingCutM.pushOffSign_mul_pushOffSign`.

## Main results

* `Skein.IsOrientedBall.gauge_mul_eq_of_implants`: the product of the gauges of two implants
  is constant on the closed upper half of the shell.
* `Skein.IsOrientedBall.prod_segOn_boxStrip_mul`: the gauges cancel on the edges of two closings
  of one cut.
* `Skein.KauffmanSphere.prod_segOn_crossCocycle_boxStrand`: the model of the crossing on the
  edges of its two strands.
* `Skein.KauffmanSphere.segOn_smoothingStrip_eq_one`: a model of a smoothing on the edges of
  its bands.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open KauffmanSphere VanKampen CrossShell

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace CrossShell

/-- The closed upper half of the shell of half-side `5/2` without the axes. -/
def upperShell : Set E3 := {q | q ∈ crossRegion (5 / 2) (5 / 2) 0 ∧ 0 ≤ q 2}

/-- A point of the closed upper half of the shell is joined in it to the point above it at the
height `11/4`. -/
theorem joinedIn_upperShell_top {x : E3} (hx : x ∈ upperShell) :
    JoinedIn upperShell x !₂[x 0, x 1, 11 / 4] := by
  refine JoinedIn.of_segment_subset ?_
  rintro z ⟨a, b, ha, hb, hab, rfl⟩
  obtain ⟨⟨hx1, hx2, hx3⟩, hx0⟩ := hx
  have e0 : (a • x + b • (!₂[x 0, x 1, 11 / 4] : E3)) 0 = x 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    rw [← add_mul, hab, one_mul]
  have e1 : (a • x + b • (!₂[x 0, x 1, 11 / 4] : E3)) 1 = x 1 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [← add_mul, hab, one_mul]
  have e2 : (a • x + b • (!₂[x 0, x 1, 11 / 4] : E3)) 2 = a * x 2 + b * (11 / 4) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
  have h2 := abs_lt.1 (hx1 2)
  have hz0 : 0 ≤ a * x 2 + b * (11 / 4) := by positivity
  have hz3 : a * x 2 + b * (11 / 4) < 3 := by nlinarith
  refine ⟨⟨fun k => ?_, ?_, ?_⟩, ?_⟩
  · fin_cases k
    · change |(a • x + b • (!₂[x 0, x 1, 11 / 4] : E3)) 0| < 3
      rw [e0]
      exact hx1 0
    · change |(a • x + b • (!₂[x 0, x 1, 11 / 4] : E3)) 1| < 3
      rw [e1]
      exact hx1 1
    · change |(a • x + b • (!₂[x 0, x 1, 11 / 4] : E3)) 2| < 3
      rw [e2, abs_of_nonneg hz0]
      exact hz3
  · rw [e0, e1, e2, abs_of_nonneg hz0]
    rcases hx2 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rw [abs_of_nonneg hx0] at h
      refine Or.inr (Or.inr ?_)
      nlinarith
  · rw [e0, e1, e2]
    rintro ⟨h0, h⟩
    have hb0 : b = 0 := by
      by_contra hne
      have : 0 < b := lt_of_le_of_ne hb (Ne.symm hne)
      nlinarith [mul_nonneg ha hx0]
    have ha1 : a = 1 := by rw [hb0, add_zero] at hab; exact hab
    rw [ha1, hb0, one_mul, zero_mul, add_zero] at h0
    exact hx3 ⟨h0, h⟩
  · rw [e2]
    exact hz0

/-- The closed upper half of the shell without the axes is path connected. -/
theorem joinedIn_upperShell {x y : E3} (hx : x ∈ upperShell) (hy : y ∈ upperShell) :
    JoinedIn upperShell x y := by
  have htop : ∀ {z : E3}, z ∈ upperShell → (!₂[z 0, z 1, 11 / 4] : E3) ∈ top true (11 / 4) := by
    intro z hz
    refine ⟨fun k => ?_, ?_⟩
    · fin_cases k
      · exact hz.1.1 0
      · exact hz.1.1 1
      · change |(11 / 4 : ℝ)| < 3
        rw [abs_of_pos] <;> norm_num
    · simp [sg]
  have hsub : top true (11 / 4) ⊆ upperShell := by
    rintro z ⟨hz1, hz2⟩
    have hz : (11 : ℝ) / 4 ≤ z 2 := by simpa [sg] using hz2
    refine ⟨⟨hz1, Or.inr (Or.inr ?_), fun h => ?_⟩, by linarith⟩
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [h.1] at hz
      norm_num at hz
  have hmid : JoinedIn upperShell (!₂[x 0, x 1, 11 / 4] : E3) !₂[y 0, y 1, 11 / 4] :=
    (JoinedIn.of_segment_subset
      ((convex_top true (11 / 4)).segment_subset (htop hx) (htop hy))).mono hsub
  exact ((joinedIn_upperShell_top hx).trans hmid).trans (joinedIn_upperShell_top hy).symm

end CrossShell

/-- **The gauges of two implants on the upper half of the shell.**  Let `Ψ₁` and `Ψ₂` be two
functions on the paths of `M` which agree on the paths off a set `S` and the image of the box,
and which take the values `u₁ a * μ₁ p * u₁ b` and `u₂ a * μ₂ p * u₂ b` on the image, under the
chart `φ`, of a path `p` from `a` to `b` of the open cube which avoids the model set `K₁`,
respectively `K₂`.  If the two model sets are the pair of axes between the box and the cube, the
image of the shell without the axes misses `S`, and the models `μ₁`, `μ₂` are trivial on the
paths of the closed upper half of the shell, then the product `u₁ * u₂` of the two gauges is
constant on the closed upper half of the shell. -/
theorem IsOrientedBall.gauge_mul_eq_of_implants {o : Manifold.Orientation I M} {φ : E3 → M}
    (hφ : IsOrientedBall o φ) {S : Set M}
    (hS : ∀ q ∈ crossRegion (5 / 2) (5 / 2) 0, φ q ∉ S)
    {Ψ₁ Ψ₂ : ∀ a b : M, Path a b → ℤˣ}
    (hΨ : ∀ {a b : M} (p : Path a b), (∀ t, p t ∈ (S ∪ φ '' crossBox)ᶜ) →
      Ψ₁ _ _ p = Ψ₂ _ _ p)
    {K₁ K₂ : Set E3}
    (hK₁ : ({q : E3 | ∀ k, |q k| < 3} \ crossBox) \ K₁ = crossRegion (5 / 2) (5 / 2) 0)
    (hK₂ : ({q : E3 | ∀ k, |q k| < 3} \ crossBox) \ K₂ = crossRegion (5 / 2) (5 / 2) 0)
    {μ₁ μ₂ : ∀ a b : E3, Path a b → ℤˣ} {u₁ u₂ : E3 → ℤˣ}
    (h₁ : ∀ {a b : E3} (p : Path a b), (∀ t, p t ∈ {q : E3 | ∀ k, |q k| < 3} \ K₁) →
      Ψ₁ _ _ (p.map hφ.1.continuous) = u₁ a * μ₁ _ _ p * u₁ b)
    (h₂ : ∀ {a b : E3} (p : Path a b), (∀ t, p t ∈ {q : E3 | ∀ k, |q k| < 3} \ K₂) →
      Ψ₂ _ _ (p.map hφ.1.continuous) = u₂ a * μ₂ _ _ p * u₂ b)
    (hμ₁ : ∀ {a b : E3} (p : Path a b), (∀ t, p t ∈ crossRegion (5 / 2) (5 / 2) 0) →
      (∀ t, 0 ≤ p t 2) → μ₁ _ _ p = 1)
    (hμ₂ : ∀ {a b : E3} (p : Path a b), (∀ t, p t ∈ crossRegion (5 / 2) (5 / 2) 0) →
      (∀ t, 0 ≤ p t 2) → μ₂ _ _ p = 1)
    {x y : E3} (hx : x ∈ upperShell) (hy : y ∈ upperShell) :
    u₁ x * u₂ x = u₁ y * u₂ y := by
  have hj := joinedIn_upperShell hx hy
  set γ := hj.somePath with hγ
  have hmem : ∀ t, γ t ∈ upperShell := hj.somePath_mem
  have hin₁ : ∀ t, γ t ∈ {q : E3 | ∀ k, |q k| < 3} \ K₁ := fun t => by
    have h := (hmem t).1
    rw [← hK₁] at h
    exact ⟨h.1.1, h.2⟩
  have hin₂ : ∀ t, γ t ∈ {q : E3 | ∀ k, |q k| < 3} \ K₂ := fun t => by
    have h := (hmem t).1
    rw [← hK₂] at h
    exact ⟨h.1.1, h.2⟩
  have hout : ∀ t, (γ.map hφ.1.continuous) t ∈ (S ∪ φ '' crossBox)ᶜ := by
    rintro t (h | ⟨q, hq, hqt⟩)
    · exact hS _ (hmem t).1 h
    · have hball : γ t ∈ standardBall := fun k => ((hmem t).1.1 k).le
      have e : q = γ t := hφ.2.2 (crossBox_subset_standardBall hq) hball hqt
      have h := (hmem t).1
      rw [← cube_diff_crossBox_diff_crossArcs] at h
      exact h.1.2 (e ▸ hq)
  have e := hΨ _ hout
  rw [h₁ γ hin₁, h₂ γ hin₂, hμ₁ γ (fun t => (hmem t).1) (fun t => (hmem t).2),
    hμ₂ γ (fun t => (hmem t).1) (fun t => (hmem t).2), mul_one, mul_one] at e
  have e' : u₁ x * u₂ x * (u₁ y * u₂ y) = 1 := by
    rw [mul_mul_mul_comm, e, Int.units_mul_self]
  rw [mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at e'
  exact e'

namespace CrossShell

/-- The end points of the edges of the flat stubs at the distance `11/4` lie in the closed
upper half of the shell. -/
theorem flatEnd_mem_upperShell (d : Fin 4) {e : ℝ} (he : |e| = 1) :
    flatEnd (axis d) (11 / 4) e ∈ upperShell := by
  have he' : e = 1 ∨ e = -1 := by
    rcases abs_eq (zero_le_one' ℝ) |>.1 he with h | h
    · exact Or.inl h
    · exact Or.inr h
  refine ⟨⟨fun k => ?_, ?_, ?_⟩, ?_⟩
  · rcases he' with rfl | rfl <;> fin_cases d <;> fin_cases k <;>
      simp [flatEnd, axis, abs_lt] <;> norm_num
  · rcases he' with rfl | rfl <;> fin_cases d <;> simp [flatEnd, axis] <;> norm_num
  · rcases he' with rfl | rfl <;> fin_cases d <;> simp [flatEnd, axis]
  · exact le_of_eq rfl

end CrossShell

namespace KauffmanSphere

/-- A strip in the box, prolonged through its flat ends to the parameters `[-5/2, 5/2]`, lies
in the open cube of half-side `3`. -/
theorem IsBoxStrip.abs_lt_three {σ : ℝ × ℝ → E3} {d d' : Fin 4} (hσ : IsBoxStrip σ d d')
    {r t : ℝ} (hr : |r| ≤ 5 / 2) (ht : |t| ≤ 1) (k : Fin 3) : |σ (r, t) k| < 3 := by
  have hflat : ∀ (c : Fin 4) (ρ τ : ℝ), 0 ≤ ρ → ρ ≤ 11 / 4 → |τ| ≤ 1 →
      |flatEnd (axis c) ρ τ k| < 3 := by
    intro c ρ τ h0 h1 hτ
    have hτ' := abs_le.1 hτ
    fin_cases c <;> fin_cases k <;> simp [flatEnd, axis] <;> rw [_root_.abs_lt] <;>
      constructor <;> linarith
  have hr' := abs_le.1 hr
  rcases le_or_gt r (-(3 / 2)) with h1 | h1
  · rw [hσ.apply_of_le r t h1 ht]
    exact hflat d _ _ (by linarith) (by linarith) (by rwa [abs_neg])
  rcases le_or_gt (3 / 2) r with h2 | h2
  · rw [hσ.apply_of_ge r t h2 ht]
    exact hflat d' _ _ (by linarith) (by linarith) ht
  · exact (hσ.abs_lt r t (_root_.abs_lt.2 ⟨by linarith, by linarith⟩) ht k).trans (by norm_num)

end KauffmanSphere

/-- **The value of an implant on an edge of a strip in the box.**  Let `Ψ` take the value
`u a * μ p * u b` on the image, under the chart `φ`, of every path `p` from `a` to `b` of the
open cube which avoids `K`.  On the image of the upper edge of a strip in the box which avoids
`K`, prolonged through the flat ends of the strip to the distance `11/4`, the value of `Ψ` is
the value of `μ` on the edge times the values of `u` at its two ends. -/
theorem IsOrientedBall.segOn_boxStrip_eq {o : Manifold.Orientation I M} {φ : E3 → M}
    (hφ : IsOrientedBall o φ) {Ψ : ∀ a b : M, Path a b → ℤˣ} {K : Set E3}
    {μ : ∀ a b : E3, Path a b → ℤˣ} {u : E3 → ℤˣ}
    (h : ∀ {a b : E3} (p : Path a b), (∀ t, p t ∈ {q : E3 | ∀ k, |q k| < 3} \ K) →
      Ψ _ _ (p.map hφ.1.continuous) = u a * μ _ _ p * u b)
    {σ : ℝ × ℝ → E3} {d d' : Fin 4} (hσ : IsBoxStrip σ d d')
    (hσK : ∀ r ∈ Icc (-(5 / 2) : ℝ) (5 / 2), σ (r, 1) ∉ K) :
    segOn Ψ (fun r => φ (σ (r, 1))) (-(5 / 2)) (5 / 2) =
      u (flatEnd (axis d) (11 / 4) (-1)) * segOn μ (fun r => σ (r, 1)) (-(5 / 2)) (5 / 2) *
        u (flatEnd (axis d') (11 / 4) 1) := by
  have hle : (-(5 / 2) : ℝ) ≤ 5 / 2 := by norm_num
  have hc : ContinuousOn (fun r : ℝ => σ (r, 1)) (uIcc (-(5 / 2)) (5 / 2)) :=
    (hσ.contDiff.continuous.comp (by fun_prop)).continuousOn
  have hc' : ContinuousOn (fun r : ℝ => φ (σ (r, 1))) (uIcc (-(5 / 2)) (5 / 2)) :=
    hφ.1.continuous.comp_continuousOn hc
  have hmem : ∀ t, FundamentalGroup.segPath (fun r : ℝ => σ (r, 1)) (-(5 / 2)) (5 / 2) hc t ∈
      {q : E3 | ∀ k, |q k| < 3} \ K := by
    intro t
    have ht := FundamentalGroup.add_mul_sub_mem_uIcc (-(5 / 2)) (5 / 2) t
    rw [uIcc_of_le hle] at ht
    exact ⟨fun k => hσ.abs_lt_three (abs_le.2 ht) (by norm_num) k, hσK _ ht⟩
  have e1 : σ (-(5 / 2), 1) = flatEnd (axis d) (11 / 4) (-1) := by
    rw [hσ.apply_of_le _ _ (by norm_num) (by norm_num)]
    norm_num
  have e2 : σ (5 / 2, 1) = flatEnd (axis d') (11 / 4) 1 := by
    rw [hσ.apply_of_ge _ _ (by norm_num) (by norm_num)]
    norm_num
  rw [segOn_eq Ψ hc', segOn_eq μ hc, ← e1, ← e2, ← h _ hmem]
  exact congr_of_forall_eq Ψ _ _ fun t => rfl

/-- **Two implants on the edges of two closings of a cut.**  Let `Ψ₁` and `Ψ₂` be two implants,
of model cocycles `μ₁` and `μ₂` off model sets `K₁` and `K₂`, in one cocycle off a set `S`
through the chart `φ`, the two models being trivial on the paths of the closed upper half of
the shell.  Let two pairs of strips in the box join the same two faces `dE k` to the same two
faces `dS k`, in some order.  Then the product of the values of `Ψ₁` and `Ψ₂` on the images of
the upper edges of the strips, prolonged to the distance `11/4`, is the product of the values
of the models on the edges: the gauges cancel. -/
theorem IsOrientedBall.prod_segOn_boxStrip_mul {o : Manifold.Orientation I M} {φ : E3 → M}
    (hφ : IsOrientedBall o φ) {S : Set M}
    (hS : ∀ q ∈ crossRegion (5 / 2) (5 / 2) 0, φ q ∉ S)
    {Ψ₁ Ψ₂ : ∀ a b : M, Path a b → ℤˣ}
    (hΨ : ∀ {a b : M} (p : Path a b), (∀ t, p t ∈ (S ∪ φ '' crossBox)ᶜ) →
      Ψ₁ _ _ p = Ψ₂ _ _ p)
    {K₁ K₂ : Set E3}
    (hK₁ : ({q : E3 | ∀ k, |q k| < 3} \ crossBox) \ K₁ = crossRegion (5 / 2) (5 / 2) 0)
    (hK₂ : ({q : E3 | ∀ k, |q k| < 3} \ crossBox) \ K₂ = crossRegion (5 / 2) (5 / 2) 0)
    {μ₁ μ₂ : ∀ a b : E3, Path a b → ℤˣ} {u₁ u₂ : E3 → ℤˣ}
    (h₁ : ∀ {a b : E3} (p : Path a b), (∀ t, p t ∈ {q : E3 | ∀ k, |q k| < 3} \ K₁) →
      Ψ₁ _ _ (p.map hφ.1.continuous) = u₁ a * μ₁ _ _ p * u₁ b)
    (h₂ : ∀ {a b : E3} (p : Path a b), (∀ t, p t ∈ {q : E3 | ∀ k, |q k| < 3} \ K₂) →
      Ψ₂ _ _ (p.map hφ.1.continuous) = u₂ a * μ₂ _ _ p * u₂ b)
    (hμ₁ : ∀ {a b : E3} (p : Path a b), (∀ t, p t ∈ crossRegion (5 / 2) (5 / 2) 0) →
      (∀ t, 0 ≤ p t 2) → μ₁ _ _ p = 1)
    (hμ₂ : ∀ {a b : E3} (p : Path a b), (∀ t, p t ∈ crossRegion (5 / 2) (5 / 2) 0) →
      (∀ t, 0 ≤ p t 2) → μ₂ _ _ p = 1)
    {dS dE : Fin 2 → Fin 4} (π₁ π₂ : Equiv.Perm (Fin 2)) {σ₁ σ₂ : Fin 2 → ℝ × ℝ → E3}
    (hσ₁ : ∀ k, IsBoxStrip (σ₁ k) (dE k) (dS (π₁ k)))
    (hσ₂ : ∀ k, IsBoxStrip (σ₂ k) (dE k) (dS (π₂ k)))
    (hσK₁ : ∀ k, ∀ r ∈ Icc (-(5 / 2) : ℝ) (5 / 2), σ₁ k (r, 1) ∉ K₁)
    (hσK₂ : ∀ k, ∀ r ∈ Icc (-(5 / 2) : ℝ) (5 / 2), σ₂ k (r, 1) ∉ K₂) :
    (∏ k, segOn Ψ₁ (fun r => φ (σ₁ k (r, 1))) (-(5 / 2)) (5 / 2)) *
        ∏ k, segOn Ψ₂ (fun r => φ (σ₂ k (r, 1))) (-(5 / 2)) (5 / 2) =
      (∏ k, segOn μ₁ (fun r => σ₁ k (r, 1)) (-(5 / 2)) (5 / 2)) *
        ∏ k, segOn μ₂ (fun r => σ₂ k (r, 1)) (-(5 / 2)) (5 / 2) := by
  -- the product of the two gauges is constant on the end points of the edges
  set w : ℤˣ := u₁ (flatEnd (axis 0) (11 / 4) 1) * u₂ (flatEnd (axis 0) (11 / 4) 1) with hw
  have hgauge : ∀ (d : Fin 4) {e : ℝ}, |e| = 1 →
      u₁ (flatEnd (axis d) (11 / 4) e) * u₂ (flatEnd (axis d) (11 / 4) e) = w := fun d e he =>
    hφ.gauge_mul_eq_of_implants hS hΨ hK₁ hK₂ h₁ h₂ hμ₁ hμ₂ (flatEnd_mem_upperShell d he)
      (flatEnd_mem_upperShell 0 (by norm_num))
  have hA : ∀ d : Fin 4, u₁ (flatEnd (axis d) (11 / 4) (-1)) *
      u₂ (flatEnd (axis d) (11 / 4) (-1)) = w := fun d => hgauge d (by norm_num)
  have hB : ∀ d : Fin 4, u₁ (flatEnd (axis d) (11 / 4) 1) *
      u₂ (flatEnd (axis d) (11 / 4) 1) = w := fun d => hgauge d (by norm_num)
  have e₁ : ∀ k, segOn Ψ₁ (fun r => φ (σ₁ k (r, 1))) (-(5 / 2)) (5 / 2) =
      u₁ (flatEnd (axis (dE k)) (11 / 4) (-1)) *
        segOn μ₁ (fun r => σ₁ k (r, 1)) (-(5 / 2)) (5 / 2) *
        u₁ (flatEnd (axis (dS (π₁ k))) (11 / 4) 1) := fun k =>
    hφ.segOn_boxStrip_eq h₁ (hσ₁ k) (hσK₁ k)
  have e₂ : ∀ k, segOn Ψ₂ (fun r => φ (σ₂ k (r, 1))) (-(5 / 2)) (5 / 2) =
      u₂ (flatEnd (axis (dE k)) (11 / 4) (-1)) *
        segOn μ₂ (fun r => σ₂ k (r, 1)) (-(5 / 2)) (5 / 2) *
        u₂ (flatEnd (axis (dS (π₂ k))) (11 / 4) 1) := fun k =>
    hφ.segOn_boxStrip_eq h₂ (hσ₂ k) (hσK₂ k)
  have hπ₁ : ∏ k, u₁ (flatEnd (axis (dS (π₁ k))) (11 / 4) 1) =
      ∏ k, u₁ (flatEnd (axis (dS k)) (11 / 4) 1) :=
    Equiv.prod_comp π₁ fun k => u₁ (flatEnd (axis (dS k)) (11 / 4) 1)
  have hπ₂ : ∏ k, u₂ (flatEnd (axis (dS (π₂ k))) (11 / 4) 1) =
      ∏ k, u₂ (flatEnd (axis (dS k)) (11 / 4) 1) :=
    Equiv.prod_comp π₂ fun k => u₂ (flatEnd (axis (dS k)) (11 / 4) 1)
  simp only [e₁, e₂, Finset.prod_mul_distrib, hπ₁, hπ₂]
  have hEE : (∏ k, u₁ (flatEnd (axis (dE k)) (11 / 4) (-1))) *
      ∏ k, u₂ (flatEnd (axis (dE k)) (11 / 4) (-1)) = 1 := by
    rw [← Finset.prod_mul_distrib, Fin.prod_univ_two, hA, hA, Int.units_mul_self]
  have hSS : (∏ k, u₁ (flatEnd (axis (dS k)) (11 / 4) 1)) *
      ∏ k, u₂ (flatEnd (axis (dS k)) (11 / 4) 1) = 1 := by
    rw [← Finset.prod_mul_distrib, Fin.prod_univ_two, hB, hB, Int.units_mul_self]
  calc _ = ((∏ k, u₁ (flatEnd (axis (dE k)) (11 / 4) (-1))) *
          ∏ k, u₂ (flatEnd (axis (dE k)) (11 / 4) (-1))) *
        ((∏ k, u₁ (flatEnd (axis (dS k)) (11 / 4) 1)) *
          ∏ k, u₂ (flatEnd (axis (dS k)) (11 / 4) 1)) *
        ((∏ k, segOn μ₁ (fun r => σ₁ k (r, 1)) (-(5 / 2)) (5 / 2)) *
          ∏ k, segOn μ₂ (fun r => σ₂ k (r, 1)) (-(5 / 2)) (5 / 2)) := by
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = _ := by rw [hEE, hSS, one_mul, one_mul]

namespace KauffmanSphere

/-! ### The edges of the bands of a smoothing -/

/-- **The level of a point of a band of a smoothing.**  For orthonormal directions `v`, `v'`
the function whose zero set is the rounded corner between them takes the value `-κ t / 2` at
the point of the band of parameters `(T, t)`, where `κ` is the determinant of `v`, `v'`. -/
theorem smoothingStrip_level {v v' : ℝ × ℝ} (h1 : v.1 * v.1 + v.2 * v.2 = 1)
    (h2 : v'.1 * v'.1 + v'.2 * v'.2 = 1) (h3 : v.1 * v'.1 + v.2 * v'.2 = 0) (T t : ℝ) :
    smoothingStrip v v' (T, t) 0 * v.1 + smoothingStrip v v' (T, t) 1 * v.2 +
        (smoothingStrip v v' (T, t) 0 * v'.1 + smoothingStrip v v' (T, t) 1 * v'.2) -
      smoothAbs (smoothingStrip v v' (T, t) 0 * v'.1 + smoothingStrip v v' (T, t) 1 * v'.2 -
        (smoothingStrip v v' (T, t) 0 * v.1 + smoothingStrip v v' (T, t) 1 * v.2)) =
      -((v.1 * v'.2 - v.2 * v'.1) * t) / 2 := by
  set U : ℝ := T + turnStep T * (1 / 4 + (v.1 * v'.2 - v.2 * v'.1) * t / 4) with hU
  set W : ℝ := -((v.1 * v'.2 - v.2 * v'.1) * t) / 2 with hW
  have e0 : smoothingStrip v v' (T, t) 0 =
      (smoothAbs U + W - U) / 2 * v.1 + (smoothAbs U + W + U) / 2 * v'.1 := rfl
  have e1 : smoothingStrip v v' (T, t) 1 =
      (smoothAbs U + W - U) / 2 * v.2 + (smoothAbs U + W + U) / 2 * v'.2 := rfl
  have hA : smoothingStrip v v' (T, t) 0 * v.1 + smoothingStrip v v' (T, t) 1 * v.2 =
      (smoothAbs U + W - U) / 2 := by
    rw [e0, e1]
    linear_combination (smoothAbs U + W - U) / 2 * h1 + (smoothAbs U + W + U) / 2 * h3
  have hB : smoothingStrip v v' (T, t) 0 * v'.1 + smoothingStrip v v' (T, t) 1 * v'.2 =
      (smoothAbs U + W + U) / 2 := by
    rw [e0, e1]
    linear_combination (smoothAbs U + W - U) / 2 * h3 + (smoothAbs U + W + U) / 2 * h2
  rw [hA, hB]
  have e : (smoothAbs U + W + U) / 2 - (smoothAbs U + W - U) / 2 = U := by ring
  rw [e]
  ring

/-- Consecutive axis directions are orthonormal, with determinant `1` or `-1`. -/
theorem axis_orthonormal {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) :
    (axis d).1 * (axis d).1 + (axis d).2 * (axis d).2 = 1 ∧
      (axis d').1 * (axis d').1 + (axis d').2 * (axis d').2 = 1 ∧
      (axis d).1 * (axis d').1 + (axis d).2 * (axis d').2 = 0 ∧
      |(axis d).1 * (axis d').2 - (axis d).2 * (axis d').1| = 1 := by
  rcases h with rfl | rfl <;> fin_cases d <;> simp [axis]

/-- The band of a smoothing around a corner lies in the region of the corner. -/
theorem smoothingStrip_mem_smoothingRegion {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3)
    (T : ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    smoothingStrip (axis d) (axis d') (T, t) ∈ smoothingRegion (axis d) (axis d') := by
  obtain ⟨h1, h2, h3, h4⟩ := axis_orthonormal h
  refine ⟨rfl, ?_⟩
  rw [smoothingStrip_level h1 h2 h3, abs_div, abs_neg, abs_mul, h4, one_mul, abs_two]
  linarith

/-- A point of the band of a smoothing off its centre line is not on the rounded corner. -/
theorem smoothingStrip_notMem_smoothingCore {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3)
    (T : ℝ) {t : ℝ} (ht : t ≠ 0) :
    smoothingStrip (axis d) (axis d') (T, t) ∉ smoothingCore (axis d) (axis d') := by
  obtain ⟨h1, h2, h3, h4⟩ := axis_orthonormal h
  rintro ⟨-, hc⟩
  have hl := smoothingStrip_level h1 h2 h3 T t
  rw [hc, sub_self] at hl
  have hκ : (axis d).1 * (axis d').2 - (axis d).2 * (axis d').1 ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at h4
    exact zero_ne_one h4
  have : ((axis d).1 * (axis d').2 - (axis d).2 * (axis d').1) * t = 0 := by linarith
  rcases mul_eq_zero.1 this with h0 | h0
  · exact hκ h0
  · exact ht h0

/-- The rounded corner lies in the region of the corner. -/
theorem smoothingCore_subset_smoothingRegion (v v' : ℝ × ℝ) :
    smoothingCore v v' ⊆ smoothingRegion v v' := by
  rintro p ⟨h2, hc⟩
  refine ⟨h2, ?_⟩
  rw [hc, sub_self, abs_zero]
  norm_num

/-- **The edges of the bands of a smoothing avoid its cores.**  Let `μ` be the pairing of the
four faces of the box by a smoothing with the cores `C`.  The points off the centre line of the
band of the smoothing around the corner at the face `d` are not on the cores. -/
theorem smoothingStrip_notMem_of_pairing {T C : Set E3} {μ : Fin 4 → Fin 4}
    (hμ : ∀ d, μ d = d + 1 ∨ μ d = d + 3)
    (hpair : ∀ d d' : Fin 4, d' ≠ d → d' ≠ μ d →
      T = smoothingRegion (axis d) (axis (μ d)) ∪ smoothingRegion (axis d') (axis (μ d')) ∧
      C = smoothingCore (axis d) (axis (μ d)) ∪ smoothingCore (axis d') (axis (μ d')) ∧
      Disjoint (smoothingRegion (axis d) (axis (μ d)))
        (smoothingRegion (axis d') (axis (μ d'))))
    (d : Fin 4) (r : ℝ) {e : ℝ} (he : |e| = 1) :
    smoothingStrip (axis d) (axis (μ d)) (r, e) ∉ C := by
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [abs_zero] at he
    exact zero_ne_one he
  have h1 : d + 2 ≠ d := by
    revert d
    decide
  have h13 : ∀ c : Fin 4, c + 2 ≠ c + 1 ∧ c + 2 ≠ c + 3 := by decide
  have h2 : d + 2 ≠ μ d := by
    rcases hμ d with h | h <;> rw [h]
    · exact (h13 d).1
    · exact (h13 d).2
  obtain ⟨-, hC, hdisj⟩ := hpair d (d + 2) h1 h2
  rw [hC]
  rintro (h | h)
  · exact smoothingStrip_notMem_smoothingCore (hμ d) r he0 h
  · exact Set.disjoint_left.1 hdisj (smoothingStrip_mem_smoothingRegion (hμ d) r he.le)
      (smoothingCore_subset_smoothingRegion _ _ h)

/-- **A model of a smoothing on the edges of its bands.**  A function on paths which is trivial
on the paths off the cores `C` of a smoothing, at nonnegative heights, is trivial on every
segment of an edge of a band of the smoothing. -/
theorem segOn_smoothingStrip_eq_one {T C : Set E3} {μ : Fin 4 → Fin 4}
    (hμ : ∀ d, μ d = d + 1 ∨ μ d = d + 3)
    (hpair : ∀ d d' : Fin 4, d' ≠ d → d' ≠ μ d →
      T = smoothingRegion (axis d) (axis (μ d)) ∪ smoothingRegion (axis d') (axis (μ d')) ∧
      C = smoothingCore (axis d) (axis (μ d)) ∪ smoothingCore (axis d') (axis (μ d')) ∧
      Disjoint (smoothingRegion (axis d) (axis (μ d)))
        (smoothingRegion (axis d') (axis (μ d'))))
    {ν : ∀ a b : E3, Path a b → ℤˣ}
    (hν : ∀ {a b : E3} (p : Path a b), (∀ t, p t ∉ C) → (∀ t, 0 ≤ p t 2) → ν _ _ p = 1)
    (d : Fin 4) {θ : ℝ → ℝ} {a b : ℝ} (hθ : ContinuousOn θ (uIcc a b)) {e : ℝ}
    (he : |e| = 1) :
    segOn ν (fun r => smoothingStrip (axis d) (axis (μ d)) (θ r, e)) a b = 1 := by
  have hc : ContinuousOn (fun r => smoothingStrip (axis d) (axis (μ d)) (θ r, e)) (uIcc a b) :=
    (contDiff_smoothingStrip _ _).continuous.comp_continuousOn (hθ.prodMk continuousOn_const)
  rw [segOn_eq _ hc]
  exact hν _ (fun t => smoothingStrip_notMem_of_pairing hμ hpair d _ he) fun t => le_of_eq rfl

/-! ### The edges of the strands of the crossing -/

/-- The points of a strand of the crossing off its centre line are not on the cores. -/
theorem boxStrand_notMem_crossArcs (d : Fin 4) (u : ℝ) {e : ℝ} (he : e ≠ 0) :
    boxStrand d (u, e) ∉ crossArcs := by
  have h4 : e / 4 ≠ 0 := div_ne_zero he (by norm_num)
  rintro (⟨h1, h2⟩ | ⟨h0, h2⟩)
  · have h1' : boxStrand d (u, e) 1 = 0 := h1
    have h2' : boxStrand d (u, e) 2 = hill (boxStrand d (u, e) 0) := h2
    fin_cases d
    · simp [axis] at h1'
      exact he h1'
    · simp [axis] at h1' h2'
      rw [h1', hill_zero] at h2'
      linarith [hill_nonneg (e / 4)]
    · simp [axis] at h1'
      exact he h1'
    · simp [axis] at h1' h2'
      rw [h1', hill_zero] at h2'
      have e3 : ((-1 : ℝ) ^ 3) = -1 := by norm_num
      rw [e3] at h2'
      linarith [hill_nonneg (-(e / 4))]
  · have h0' : boxStrand d (u, e) 0 = 0 := h0
    have h2' : boxStrand d (u, e) 2 = -hill (boxStrand d (u, e) 1) := h2
    fin_cases d
    · simp [axis] at h0' h2'
      rw [h0', hill_zero] at h2'
      linarith [hill_nonneg (-(e / 4))]
    · simp [axis] at h0'
      exact he h0'
    · simp [axis] at h0' h2'
      rw [h0', hill_zero] at h2'
      linarith [hill_nonneg (e / 4)]
    · simp [axis] at h0'
      exact he h0'

end KauffmanSphere

/-- **The model of the crossing on the edges of the upper band.**  The model cocycle of the
standard crossing is trivial on every segment of an edge of the upper band. -/
theorem segOn_crossCocycle_boxStrand_over {d : Fin 4} (hd : d = 0 ∨ d = 2) {θ : ℝ → ℝ}
    {a b : ℝ} (hθ : ContinuousOn θ (uIcc a b)) {e : ℝ} (he : e ≠ 0) :
    segOn crossCocycle (fun r => boxStrand d (θ r, e)) a b = 1 := by
  have hc : ContinuousOn (fun r => boxStrand d (θ r, e)) (uIcc a b) :=
    (contDiff_boxStrand d).continuous.comp_continuousOn (hθ.prodMk continuousOn_const)
  rw [segOn_eq _ hc]
  refine crossCocycle_eq_one _ (fun t ht => ?_) fun t ht => ?_
  · have h1 : boxStrand d (θ (a + (t : ℝ) * (b - a)), e) 1 = 0 := ht.1
    rcases hd with rfl | rfl
    · simp [axis] at h1
      exact he h1
    · simp [axis] at h1
      exact he h1
  · have h0 : boxStrand d (θ (a + (t : ℝ) * (b - a)), e) 0 = 0 := ht.1
    have h2 : boxStrand d (θ (a + (t : ℝ) * (b - a)), e) 2 ≤
        -hill (boxStrand d (θ (a + (t : ℝ) * (b - a)), e) 1) := ht.2
    have hu : θ (a + (t : ℝ) * (b - a)) = 0 := by
      rcases hd with rfl | rfl
      · simpa [axis] using h0
      · simpa [axis] using h0
    have h3 : boxStrand d (θ (a + (t : ℝ) * (b - a)), e) 2 = 1 := by
      rw [boxStrand_apply_two, hu, hill_zero]
      rcases hd with rfl | rfl <;> norm_num
    rw [h3] at h2
    linarith [hill_nonneg (boxStrand d (θ (a + (t : ℝ) * (b - a)), e) 1)]

/-- **The model of the crossing on the edges of the lower band.**  The model cocycle of the
standard crossing takes the value `-1` on a segment of an edge of the lower band whose ends lie
on the two sides of the upper band. -/
theorem segOn_crossCocycle_boxStrand_under {d : Fin 4} (hd : d = 1 ∨ d = 3) {θ : ℝ → ℝ}
    {a b : ℝ} (hθ : ContinuousOn θ (uIcc a b)) {e : ℝ} (he : e ≠ 0) (hab : θ a * θ b < 0) :
    segOn crossCocycle (fun r => boxStrand d (θ r, e)) a b = -1 := by
  have hc : ContinuousOn (fun r => boxStrand d (θ r, e)) (uIcc a b) :=
    (contDiff_boxStrand d).continuous.comp_continuousOn (hθ.prodMk continuousOn_const)
  rw [segOn_eq _ hc]
  refine crossCocycle_eq_neg_one _ (fun t ht => ?_) (fun t ht => ?_) ?_
  · have h1 : boxStrand d (θ (a + (t : ℝ) * (b - a)), e) 1 = 0 := ht.1
    have h2 : hill (boxStrand d (θ (a + (t : ℝ) * (b - a)), e) 0) ≤
        boxStrand d (θ (a + (t : ℝ) * (b - a)), e) 2 := ht.2
    have hu : θ (a + (t : ℝ) * (b - a)) = 0 := by
      rcases hd with rfl | rfl
      · simpa [axis] using h1
      · simpa [axis] using h1
    have h3 : boxStrand d (θ (a + (t : ℝ) * (b - a)), e) 2 = -1 := by
      rw [boxStrand_apply_two, hu, hill_zero]
      rcases hd with rfl | rfl <;> norm_num
    rw [h3] at h2
    linarith [hill_nonneg (boxStrand d (θ (a + (t : ℝ) * (b - a)), e) 0)]
  · have h0 : boxStrand d (θ (a + (t : ℝ) * (b - a)), e) 0 = 0 := ht.1
    rcases hd with rfl | rfl
    · simp [axis] at h0
      exact he h0
    · simp [axis] at h0
      exact he h0
  · rcases hd with rfl | rfl
    · simp only [boxStrand_apply_one, axis]
      simp
      linarith
    · simp only [boxStrand_apply_one, axis]
      simp
      linarith

/-- **The model of the crossing on the edges of two strands.**  For two faces of the box, one
of the upper and one of the lower band, the product of the values of the model cocycle of the
standard crossing on the upper edges of the two strands which enter the box through these
faces, prolonged to the distance `11/4`, is `-1`. -/
theorem prod_segOn_crossCocycle_boxStrand {dE : Fin 2 → Fin 4}
    (hpar : ((dE 0 = 0 ∨ dE 0 = 2) ∧ (dE 1 = 1 ∨ dE 1 = 3)) ∨
      ((dE 0 = 1 ∨ dE 0 = 3) ∧ (dE 1 = 0 ∨ dE 1 = 2))) :
    ∏ k, segOn crossCocycle (fun r => boxStrand (dE k) (strandShift r, 1)) (-(5 / 2))
      (5 / 2) = -1 := by
  have hθ : ContinuousOn strandShift (uIcc (-(5 / 2)) (5 / 2)) :=
    contDiff_strandShift.continuous.continuousOn
  have hab : strandShift (-(5 / 2)) * strandShift (5 / 2) < 0 := by
    rw [strandShift_of_le (by norm_num), strandShift_of_ge (by norm_num)]
    norm_num
  rw [Fin.prod_univ_two]
  rcases hpar with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [segOn_crossCocycle_boxStrand_over h0 hθ one_ne_zero,
      segOn_crossCocycle_boxStrand_under h1 hθ one_ne_zero hab, one_mul]
  · rw [segOn_crossCocycle_boxStrand_under h0 hθ one_ne_zero hab,
      segOn_crossCocycle_boxStrand_over h1 hθ one_ne_zero, mul_one]

/-- Two faces `a ≠ b` of the box such that the face opposite to `a` is not `b` belong one to
the upper and one to the lower band. -/
theorem parity_of_ne {a b : Fin 4} (h1 : a ≠ b) (h2 : a + 2 ≠ b) :
    ((a = 0 ∨ a = 2) ∧ (b = 1 ∨ b = 3)) ∨ ((a = 1 ∨ a = 3) ∧ (b = 0 ∨ b = 2)) := by
  revert a b
  decide

end Skein
