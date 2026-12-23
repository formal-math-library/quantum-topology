/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.AffineGerm
import Canon.Lemmas.Skein.Wall.AffineWindow
import Canon.Lemmas.Skein.Wall.ExactEquiv
import Canon.Lemmas.Skein.Wall.FieldHomotopy
import Canon.Lemmas.Skein.Wall.HeightChange
import Canon.Lemmas.Skein.Wall.StraightWindow
import Canon.Lemmas.Skein.Wall.TwistTurned

/-!
# The twist of a germ which is affine along a window about a wall point

Let a germ of a tangle be `ψ (γ s + t • α s)` along a window of one of its cores about a
parameter `s₀` over the wall, in a wall chart `ψ`, where `γ` is the core read in the chart and
the field `α` is upward vertical at `s₀`.  Let a second germ with the same cores differ from it
only along the window, where it is `ψ (γ s + t • axisRot (Θ s) (α s))` for an angle `Θ` which
vanishes near the two ends of the window and is a multiple of the full turn at `s₀`.  Then the
thin bands of the two germs are equivalent under the moves of the wall presentation, as soon as
a full turn of a standard band goes through the wall.

## Main results

* `Skein.KRel.IsTangleGerm.thinWallEquiv_heightChange`: a change of heights which is the
  identity over the wall and over the boundary of the surface takes an exactly vertical germ to
  such a germ with an equivalent thin band;
* `Skein.KRel.thinWallEquiv_of_turned_field`: turning the field of an affine germ by an angle and
  straightening it near `s₀` are joined by a homotopy of fields, so that the thin bands are
  equivalent;
* `Skein.KRel.thinWallEquiv_of_twist_of`: the theorem above, as soon as a full turn of a standard
  band goes through the wall (`Skein.KRel.HasFullTurn`).

## The proof

The field is first made upward vertical near `s₀` and the turn is concentrated there, by two
homotopies of fields (`Skein.KRel.thinWallEquiv_of_field_homotopy`).  A change of heights and a
change of the wall chart (`Skein.KRel.exists_straight_window`) make the core a straight
horizontal segment across the wall near `s₀`; there the two germs are the standard vertical band
and the band turned about its core, which are compared by
`Skein.KRel.thinWallEquiv_of_standard_twist_of`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}

/-- **A change of heights which is the identity over the wall.**  Let `f u` be a smooth family
of changes of heights `(x, z) ↦ (x, f u x z)`, increasing on every fibre, the identity at the
time `0`, over the wall and over the boundary of the surface.  It carries a germ of a tangle
with cores in good position which is exactly vertical at the wall to such a germ, exactly
vertical up to the same width, and the thin bands of the two germs are equivalent. -/
theorem IsTangleGerm.thinWallEquiv_heightChange [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hW : IsWallCurve I W)
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hg : IsTangleGerm I (I.boundary S) c a) (hgood : IsCoreGood o W c a) {τ : ℝ} (hτ : 0 < τ)
    (hex : IsExactAtWall W c a τ) {f : ℝ → S → ℝ → ℝ}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × S × ℝ => f q.1 q.2.1 q.2.2)
    (hpos : ∀ u x z, 0 < deriv (f u x) z) (hf0 : ∀ x z, f 0 x z = z)
    (hfW : ∀ u, ∀ x ∈ W, ∀ z, f u x z = z) (hfb : ∀ u, ∀ x ∈ I.boundary S, ∀ z, f u x z = z) :
    IsTangleGerm I (I.boundary S) (fun i q => ((c i q).1, f 1 (c i q).1 (c i q).2))
        (fun j q => ((a j q).1, f 1 (a j q).1 (a j q).2)) ∧
      IsCoreGood o W (fun i q => ((c i q).1, f 1 (c i q).1 (c i q).2))
        (fun j q => ((a j q).1, f 1 (a j q).1 (a j q).2)) ∧
      IsExactAtWall W (fun i q => ((c i q).1, f 1 (c i q).1 (c i q).2))
        (fun j q => ((a j q).1, f 1 (a j q).1 (a j q).2)) τ ∧
      ThinWallEquiv o W c (fun i q => ((c i q).1, f 1 (c i q).1 (c i q).2)) a
        (fun j q => ((a j q).1, f 1 (a j q).1 (a j q).2)) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the family of the images
  have hfam := hg.isTangleGermFamily_const.comp_heightChange hf hpos fun u _ j t ht =>
    hfb u _ (hg.end_vertical j t ht 0).2 _
  -- its members, read through the changes of heights
  have helim : ∀ u k q, Sum.elim (fun i q => ((c i q).1, f u (c i q).1 (c i q).2))
      (fun j q => ((a j q).1, f u (a j q).1 (a j q).2)) k q =
      ((Sum.elim c a k q).1, f u (Sum.elim c a k q).1 (Sum.elim c a k q).2) := by
    intro u k q
    cases k <;> rfl
  have hcore : ∀ u k s, core (fun i q => ((c i q).1, f u (c i q).1 (c i q).2))
      (fun j q => ((a j q).1, f u (a j q).1 (a j q).2)) k s =
      ((core c a k s).1, f u (core c a k s).1 (core c a k s).2) := by
    intro u k s
    cases k <;> rfl
  have hgoodu : ∀ u, IsCoreGood o W (fun i q => ((c i q).1, f u (c i q).1 (c i q).2))
      (fun j q => ((a j q).1, f u (a j q).1 (a j q).2)) := by
    intro u
    refine ⟨hgood.1.comp_of_fst_eq (Ψ := fun p : S × ℝ => (p.1, f u p.1 p.2)) fun _ => rfl,
      fun k k' s hs s' hs' hw hw' hcomp hh => ?_⟩
    simp only [hcore] at hw hw' hcomp hh
    rw [hfW u _ hw, hfW u _ hw'] at hh
    exact hgood.2 k k' s hs s' hs' hw hw' hcomp hh
  have hexu : ∀ u, IsExactAtWall W (fun i q => ((c i q).1, f u (c i q).1 (c i q).2))
      (fun j q => ((a j q).1, f u (a j q).1 (a j q).2)) τ := by
    intro u k s hs hw
    rw [hcore] at hw ⊢
    simp only at hw ⊢
    obtain ⟨hv, hmono⟩ := hex k s hs hw
    refine ⟨fun t ht => by rw [helim]; exact hv t ht, ?_⟩
    refine hmono.congr fun t ht => ?_
    have ht' : |t| ≤ τ := abs_le.2 ht
    simp only [helim]
    rw [hv t ht', hfW u _ hw]
  have hequiv := hfam.thinWallEquiv hE o hW (fun u _ => hgoodu u) hτ fun u _ => hexu u
  have hc0 : (fun i q => ((c i q).1, f 0 (c i q).1 (c i q).2)) = c := by
    funext i q
    rw [hf0]
  have ha0 : (fun j q => ((a j q).1, f 0 (a j q).1 (a j q).2)) = a := by
    funext j q
    rw [hf0]
  simp only [hc0, ha0] at hequiv
  exact ⟨hfam.isTangleGerm h1, hgoodu 1, hexu 1, hequiv⟩


/-- A convex combination of a positive number and `1` is positive. -/
theorem one_sub_mul_add_pos {x a : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ha : 0 < a) :
    0 < (1 - x) * a + x := by
  rcases hx0.eq_or_lt with h | h
  · rw [← h]
    simpa using ha
  · nlinarith [mul_nonneg (sub_nonneg.2 hx1) ha.le]

/-- **Turning and straightening the field of an affine germ.**  Let a germ of a tangle with
cores in good position, exactly vertical at the wall, be `ψ (γ s + t • α s)` along a window of a
core about a parameter `s₀` over the wall, the field `α` being a positive multiple of the
vertical vector at `s₀`.  Let `Θ` be an angle which vanishes near the ends of the window and is
the multiple `2πM` of the full turn at `s₀`, and let `β`, `ρ` be cut-offs which are `1` at `s₀`
and vanish near the ends, `β` having values in `[0, 1]` and vanishing wherever `α` does not
point upwards.  Then the germ with the field `α` turned by `Θ` and the germ with the field
`(1 - β) α + β (0, 0, 1)` turned by `2πM ρ` (both with the cores of the given germ and equal to
it off the window) have equivalent thin bands: the two fields are joined by the fields
`(1 - r β) α + r β (0, 0, 1)` turned by `(1 - r) Θ + r 2πM ρ`, which are positive multiples of
the vertical vector at `s₀`. -/
theorem thinWallEquiv_of_turned_field [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hW : IsWallCurve I W)
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    {c₀ c d : Fin n → ℝ × ℝ → S × ℝ} {a₀ a b : Fin m → ℝ × ℝ → S × ℝ}
    (hg₀ : IsTangleGerm I (I.boundary S) c₀ a₀) (hgood : IsCoreGood o W c₀ a₀)
    {k₀ : Fin n ⊕ Fin m} {s₀ δ δ₁ τ κ : ℝ} (hδ₁ : 0 < δ₁) (hδ : δ₁ < δ) (hδ2 : δ < 1 / 2)
    (hτ : 0 < τ) (hκ : 0 < κ)
    (hwin : Icc (s₀ - δ) (s₀ + δ) ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hsrc : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), (core c₀ a₀ k₀ s).1 ∈ e.source)
    (htr : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), deriv (fun s' => e (core c₀ a₀ k₀ s').1 0) s ≠ 0)
    (hs₀ : (core c₀ a₀ k₀ s₀).1 ∈ W) (hex : IsExactAtWall W c₀ a₀ τ)
    {α : ℝ → EuclideanSpace ℝ (Fin 3)} (hα : ContDiff ℝ ∞ α) (hα0 : ∀ s, α s 0 = 0)
    (hαne : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), α s ≠ 0)
    (hαs₀ : α s₀ = κ • EuclideanSpace.single 2 1)
    (haff₀ : ∀ s t, |s - s₀| ≤ δ → |t| ≤ τ →
      Sum.elim c₀ a₀ k₀ (s, t) = ψ (Fibred.fibreInv ψ (core c₀ a₀ k₀ s) + t • α s))
    {Θ β ρ : ℝ → ℝ} (hΘ : ContDiff ℝ ∞ Θ) (hΘend : ∀ s, δ₁ ≤ |s - s₀| → Θ s = 0)
    {M : ℤ} (hΘs₀ : Θ s₀ = M * (2 * Real.pi))
    (hβ : ContDiff ℝ ∞ β) (hβ01 : ∀ s, β s ∈ Icc (0 : ℝ) 1) (hβs₀ : β s₀ = 1)
    (hβpos : ∀ s, β s ≠ 0 → 0 < α s 2) (hβend : ∀ s, δ₁ ≤ |s - s₀| → β s = 0)
    (hρ : ContDiff ℝ ∞ ρ) (hρs₀ : ρ s₀ = 1) (hρend : ∀ s, δ₁ ≤ |s - s₀| → ρ s = 0)
    (hg : IsTangleGerm I (I.boundary S) c a) (hg' : IsTangleGerm I (I.boundary S) d b)
    (hcore : SameCores c c₀ a a₀) (hcore' : SameCores d c₀ b a₀)
    (hoff : EqOffArc c c₀ a a₀ k₀ (s₀ - δ) (s₀ + δ))
    (hoff' : EqOffArc d c₀ b a₀ k₀ (s₀ - δ) (s₀ + δ))
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (haff : ∀ s t, |s - s₀| ≤ δ → |t| ≤ τ₁ → Sum.elim c a k₀ (s, t) =
      ψ (Fibred.fibreInv ψ (core c₀ a₀ k₀ s) + t • axisRot (Θ s) (α s)))
    (haff' : ∀ s t, |s - s₀| ≤ δ → |t| ≤ τ₂ → Sum.elim d b k₀ (s, t) =
      ψ (Fibred.fibreInv ψ (core c₀ a₀ k₀ s) + t • axisRot (M * (2 * Real.pi) * ρ s)
        ((1 - β s) • α s + β s • EuclideanSpace.single 2 1))) :
    ThinWallEquiv o W c d a b := by
  -- the homotopy of fields
  set V : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun r s =>
    (1 - r * β s) • α s + (r * β s) • EuclideanSpace.single 2 1 with hV
  set F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun r s =>
    axisRot ((1 - r) * Θ s + r * (M * (2 * Real.pi) * ρ s)) (V r s) with hF
  have hVc : Continuous fun q : ℝ × ℝ => V q.1 q.2 := by
    have h1 : Continuous fun q : ℝ × ℝ => q.1 * β q.2 :=
      continuous_fst.mul (hβ.continuous.comp continuous_snd)
    exact ((continuous_const.sub h1).smul (hα.continuous.comp continuous_snd)).add
      (h1.smul continuous_const)
  have hVsm : ∀ r, ContDiff ℝ ∞ (V r) := fun r =>
    ((contDiff_const.sub (contDiff_const.mul hβ)).smul hα).add
      ((contDiff_const.mul hβ).smul contDiff_const)
  have hV0 : ∀ r s, V r s 0 = 0 := by
    intro r s
    simp [hV, hα0]
  have hVne : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), V r s ≠ 0 := by
    intro r hr s hs
    by_cases hb : β s = 0
    · simp only [hV, hb, mul_zero, sub_zero, one_smul, zero_smul, add_zero]
      exact hαne s hs
    · have hx0 : 0 ≤ r * β s := mul_nonneg hr.1 (hβ01 s).1
      have hx1 : r * β s ≤ 1 := mul_le_one₀ hr.2 (hβ01 s).1 (hβ01 s).2
      have hpos := one_sub_mul_add_pos hx0 hx1 (hβpos s hb)
      intro h0
      have h2 : V r s 2 = 0 := by rw [h0]; rfl
      simp [hV] at h2
      linarith
  have hVend : ∀ r s, δ₁ ≤ |s - s₀| → V r s = α s := by
    intro r s hs
    simp [hV, hβend s hs]
  have hVs₀ : ∀ r, V r s₀ = ((1 - r) * κ + r) • EuclideanSpace.single 2 1 := by
    intro r
    simp only [hV, hβs₀, mul_one, hαs₀, smul_smul, ← add_smul]
  refine thinWallEquiv_of_field_homotopy hE o hW hψ hg₀ hgood hδ₁ hδ hδ2 hτ hwin hsrc htr hs₀
    hex haff₀ (F := F) (fun r _ => ?_) ?_ (fun r _ s => ?_) (fun r hr s hs => ?_)
    (fun r _ s hs _ => ?_) (fun r hr => ?_) hg hg' hcore hcore' hoff hoff' hτ₁ hτ₂
    (fun s t hs ht => ?_) fun s t hs ht => ?_
  · exact ((contDiff_const.mul hΘ).add
      (contDiff_const.mul (contDiff_const.mul hρ))).axisRot (hVsm r)
  · refine ContinuousOn.axisRot (Continuous.continuousOn ?_) hVc.continuousOn
    exact ((continuous_const.sub continuous_fst).mul (hΘ.continuous.comp continuous_snd)).add
      (continuous_fst.mul (continuous_const.mul (hρ.continuous.comp continuous_snd)))
  · simp only [hF, axisRot_apply_zero]
    exact hV0 r s
  · exact mt axisRot_eq_zero_iff.1 (hVne r hr s hs)
  · simp only [hF, hΘend s hs, hρend s hs, mul_zero, add_zero, axisRot_zero]
    exact hVend r s hs
  · refine ⟨(1 - r) * κ + r, ?_, ?_⟩
    · have := one_sub_mul_add_pos hr.1 hr.2 hκ
      linarith
    · have hang : (1 - r) * Θ s₀ + r * (M * (2 * Real.pi) * ρ s₀) = M * (2 * Real.pi) := by
        rw [hΘs₀, hρs₀]
        ring
      simp only [hF, hang, axisRot_int_mul_two_pi]
      exact hVs₀ r
  · have h1 : F 0 s = axisRot (Θ s) (α s) := by
      simp [hF, hV]
    rw [h1]
    exact haff s t hs ht
  · have h1 : F 1 s = axisRot (M * (2 * Real.pi) * ρ s)
        ((1 - β s) • α s + β s • EuclideanSpace.single 2 1) := by
      simp [hF, hV]
    rw [h1]
    exact haff' s t hs ht


/-- **The twist of an affine germ about a wall point.**  Let a germ of a tangle with cores in
good position, exactly vertical at the wall, be `ψ (γ s + t • α s)` along a window of a core
about a parameter `s₀` over the wall: `ψ` is a wall chart, `γ` the core read in it, whose shadow
is transverse to the lines parallel to the wall along the window, and `α` a smooth field with
vanishing first coordinate, which does not vanish along the window and is a positive multiple of
the vertical vector at `s₀`.  Let a second germ have the same cores, be equal to the first off
the window and be `ψ (γ s + t • axisRot (Θ s) (α s))` on it, where the angle `Θ` vanishes near
the two ends of the window and is an integer multiple of the full turn at `s₀`.  Then the thin
bands of the two germs are equivalent under the moves of the wall presentation, as soon as a
full turn of a standard band goes through the wall. -/
theorem thinWallEquiv_of_twist_of [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hmodel : HasFullTurn I o W n m)
    (hW : IsWallCurve I W)
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    {c₁ c₂ : Fin n → ℝ × ℝ → S × ℝ} {a₁ a₂ : Fin m → ℝ × ℝ → S × ℝ}
    (hg₁ : IsTangleGerm I (I.boundary S) c₁ a₁) (hg₂ : IsTangleGerm I (I.boundary S) c₂ a₂)
    (hcore : SameCores c₂ c₁ a₂ a₁) (hgood : IsCoreGood o W c₁ a₁)
    {k₀ : Fin n ⊕ Fin m} {s₀ δ δ₁ τ κ : ℝ} (hδ₁ : 0 < δ₁) (hδ : δ₁ < δ) (hδ2 : δ < 1 / 2)
    (hτ : 0 < τ) (hκ : 0 < κ)
    (hwin : Icc (s₀ - δ) (s₀ + δ) ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hsrc : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), (core c₁ a₁ k₀ s).1 ∈ e.source)
    (htr : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), deriv (fun s' => e (core c₁ a₁ k₀ s').1 0) s ≠ 0)
    (hs₀ : (core c₁ a₁ k₀ s₀).1 ∈ W)
    (hoff : EqOffArc c₂ c₁ a₂ a₁ k₀ (s₀ - δ) (s₀ + δ))
    (hex : IsExactAtWall W c₁ a₁ τ)
    {α : ℝ → EuclideanSpace ℝ (Fin 3)} (hα : ContDiff ℝ ∞ α) (hα0 : ∀ s, α s 0 = 0)
    (hαne : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), α s ≠ 0)
    (hαs₀ : α s₀ = κ • EuclideanSpace.single 2 1)
    {Θ : ℝ → ℝ} (hΘ : ContDiff ℝ ∞ Θ) (hΘend : ∀ s, δ₁ ≤ |s - s₀| → Θ s = 0)
    {M : ℤ} (hΘs₀ : Θ s₀ = M * (2 * Real.pi))
    (haff₁ : ∀ s t, |s - s₀| ≤ δ → |t| ≤ τ →
      Sum.elim c₁ a₁ k₀ (s, t) = ψ (Fibred.fibreInv ψ (core c₁ a₁ k₀ s) + t • α s))
    (haff₂ : ∀ s t, |s - s₀| ≤ δ → |t| ≤ τ → Sum.elim c₂ a₂ k₀ (s, t) =
      ψ (Fibred.fibreInv ψ (core c₁ a₁ k₀ s) + t • axisRot (Θ s) (α s))) :
    ThinWallEquiv o W c₁ c₂ a₁ a₂ := by
  have hδpos : 0 < δ := hδ₁.trans hδ
  have hs₀mem : s₀ ∈ Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  have h0 : e (core c₁ a₁ k₀ s₀).1 0 = 0 := (hψ.mem_wall_iff _ (hsrc s₀ hs₀mem)).1 hs₀
  -- the straight chart and the changes of heights
  obtain ⟨e', ψ', f, δ', z₀, ε, hδ', -, hε, hψ', hf, hfpos, hf0, hfW, hnorm⟩ :=
    exists_straight_window hψ hg₁ hδpos hwin hsrc h0 htr
  -- the field points upwards near `s₀`
  obtain ⟨η₀, hη₀, hαpos⟩ : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ s, |s - s₀| < η₀ → 0 < α s 2 := by
    have hc : ContinuousAt (fun s => α s 2) s₀ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hα.continuous).continuousAt
    have hpos : 0 < α s₀ 2 := by
      rw [hαs₀]
      simpa using hκ
    obtain ⟨η₀, hη₀, h⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (lt_mem_nhds hpos))
    exact ⟨η₀, hη₀, fun s hs => h (by rwa [Real.dist_eq])⟩
  -- the sizes and the two bumps
  set r₃ : ℝ := min δ₁ η₀ with hr₃
  set η : ℝ := min (r₃ / 2) δ' with hη
  have hr₃pos : 0 < r₃ := lt_min hδ₁ hη₀
  have hr₃δ₁ : r₃ ≤ δ₁ := min_le_left _ _
  have hr₃η₀ : r₃ ≤ η₀ := min_le_right _ _
  have hηpos : 0 < η := lt_min (by linarith) hδ'
  have hηr : η < r₃ := (min_le_left _ _).trans_lt (by linarith)
  have hηδ' : η ≤ δ' := min_le_right _ _
  have hηδ : η < δ := by linarith
  let βb : ContDiffBump s₀ := ⟨η, r₃, hηpos, hηr⟩
  let ρb : ContDiffBump s₀ := ⟨η / 4, η / 2, by positivity, by linarith⟩
  have hβ1 : ∀ s, |s - s₀| ≤ η → βb s = 1 := fun s hs =>
    βb.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, Real.dist_eq])
  have hβend : ∀ s, r₃ ≤ |s - s₀| → βb s = 0 := fun s hs =>
    βb.zero_of_le_dist (by rwa [Real.dist_eq])
  have hβ01 : ∀ s, βb s ∈ Icc (0 : ℝ) 1 := fun s => ⟨βb.nonneg, βb.le_one⟩
  have hβs₀ : βb s₀ = 1 := hβ1 s₀ (by simpa using hηpos.le)
  have hβpos : ∀ s, βb s ≠ 0 → 0 < α s 2 := by
    intro s hs
    refine hαpos s ?_
    by_contra hcon
    exact hs (hβend s (hr₃η₀.trans (not_lt.1 hcon)))
  have hρs₀ : ρb s₀ = 1 :=
    ρb.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  have hρend : ∀ s, η / 2 ≤ |s - s₀| → ρb s = 0 := fun s hs =>
    ρb.zero_of_le_dist (by rwa [Real.dist_eq])
  have hρend' : ∀ s, δ₁ ≤ |s - s₀| → ρb s = 0 := fun s hs => hρend s (by linarith)
  have hβend' : ∀ s, δ₁ ≤ |s - s₀| → βb s = 0 := fun s hs => hβend s (hr₃δ₁.trans hs)
  -- the straightened field
  set F₁ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s =>
    (1 - βb s) • α s + βb s • EuclideanSpace.single 2 1 with hF₁
  have hF₁sm : ContDiff ℝ ∞ F₁ :=
    ((contDiff_const.sub βb.contDiff).smul hα).add (βb.contDiff.smul contDiff_const)
  have hF₁0 : ∀ s, F₁ s 0 = 0 := fun s => by simp [hF₁, hα0]
  have hF₁ne : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), F₁ s ≠ 0 := by
    intro s hs
    by_cases hb : βb s = 0
    · simp only [hF₁, hb, sub_zero, one_smul, zero_smul, add_zero]
      exact hαne s hs
    · have hpos := one_sub_mul_add_pos (hβ01 s).1 (hβ01 s).2 (hβpos s hb)
      intro h0'
      have h2 : F₁ s 2 = 0 := by rw [h0']; rfl
      simp [hF₁] at h2
      linarith
  have hF₁end : ∀ s, δ₁ ≤ |s - s₀| → F₁ s = α s := fun s hs => by simp [hF₁, hβend' s hs]
  have hF₁η : ∀ s, |s - s₀| ≤ η → F₁ s = EuclideanSpace.single 2 1 := fun s hs => by
    simp [hF₁, hβ1 s hs]
  -- the germ with the straightened field
  obtain ⟨d₁, b₁, τ₁, hτ₁, hgd₁, hcd₁, hod₁, had₁⟩ := exists_affine_germ_of_field hψ hg₁ hδ₁ hδ
    hδ2 hτ hwin hsrc htr haff₁ hF₁sm hF₁0 hF₁ne fun s hs _ => hF₁end s hs
  have h1 : ThinWallEquiv o W c₁ d₁ a₁ b₁ := by
    refine thinWallEquiv_of_turned_field hE o hW hψ hg₁ hgood hδ₁ hδ hδ2 hτ hκ hwin hsrc htr
      hs₀ hex hα hα0 hαne hαs₀ haff₁ (Θ := fun _ => 0) (M := 0) contDiff_const
      (fun _ _ => rfl) (by simp) βb.contDiff hβ01 hβs₀ hβpos hβend' ρb.contDiff hρs₀ hρend'
      hg₁ hgd₁ (SameCores.refl _ _) hcd₁ (EqOffArc.refl _ _ _ _ _) hod₁ hτ hτ₁
      (fun s t hs ht => ?_) fun s t hs ht => ?_
    · rw [axisRot_zero]
      exact haff₁ s t hs ht
    · simp only [Int.cast_zero, zero_mul, axisRot_zero]
      exact had₁ s t hs ht
  -- the turn concentrated near `s₀`
  have hwinη : Icc (s₀ - η) (s₀ + η) ⊆ Icc (s₀ - δ) (s₀ + δ) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hcoreEq : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), core d₁ b₁ k₀ s = core c₁ a₁ k₀ s := fun s hs =>
    hcd₁ k₀ s (interior_subset (hwin hs))
  obtain ⟨d₂, b₂, τ₂, hτ₂, hgd₂, hcd₂, hod₂, had₂⟩ := exists_affine_germ_of_field hψ hgd₁
    (k₀ := k₀) (s₀ := s₀) (δ := η) (δ₁ := η / 2) (τ := τ₁) (by positivity) (by linarith)
    (by linarith) hτ₁ (hwinη.trans hwin)
    (fun s hs => by rw [hcoreEq s (hwinη hs)]; exact hsrc s (hwinη hs))
    (fun s hs => by
      have hev : (fun s' => e (core d₁ b₁ k₀ s').1 0) =ᶠ[𝓝 s]
          fun s' => e (core c₁ a₁ k₀ s').1 0 :=
        (hcd₁.eventuallyEq (hwin (hwinη hs))).fun_comp fun x : S × ℝ => e x.1 0
      rw [hev.deriv_eq]
      exact htr s (hwinη hs))
    (α := fun _ => EuclideanSpace.single 2 1)
    (β := fun s => axisRot (M * (2 * Real.pi) * ρb s) (EuclideanSpace.single 2 1))
    (fun s t hs ht => by
      have hs' := abs_sub_le_iff_mem_Icc.1 hs
      rw [hcoreEq s (hwinη hs'), had₁ s t (abs_sub_le_iff_mem_Icc.2 (hwinη hs')) ht,
        hF₁η s hs])
    ((contDiff_const.mul ρb.contDiff).axisRot contDiff_const)
    (fun s => by simp) (fun s _ => mt axisRot_eq_zero_iff.1 (by simp))
    (fun s hs _ => by simp [hρend s hs])
  have hod₂' : EqOffArc d₂ c₁ b₂ a₁ k₀ (s₀ - δ) (s₀ + δ) :=
    (hod₂.mono (by linarith) (by linarith)).trans hod₁
  have had₂' : ∀ s t, |s - s₀| ≤ δ → |t| ≤ min τ₁ τ₂ → Sum.elim d₂ b₂ k₀ (s, t) =
      ψ (Fibred.fibreInv ψ (core c₁ a₁ k₀ s) + t • axisRot (M * (2 * Real.pi) * ρb s)
        ((1 - βb s) • α s + βb s • EuclideanSpace.single 2 1)) := by
    intro s t hs ht
    have hsI := abs_sub_le_iff_mem_Icc.1 hs
    by_cases hsη : |s - s₀| ≤ η
    · rw [had₂ s t hsη (ht.trans (min_le_right _ _)), hcoreEq s hsI, hβ1 s hsη]
      simp
    · have hne : ¬∃ s' ∈ Icc (s₀ - η) (s₀ + η), SameParam k₀ k₀ s s' := by
        rintro ⟨s', hs', -, rfl | ⟨-, z, rfl⟩⟩
        · exact hsη (abs_sub_le_iff_mem_Icc.2 hs')
        · have ha := abs_sub_le_iff_mem_Icc.2 hs'
          have hz : z = 0 := by
            have h1 : |(z : ℝ)| < 1 := by
              have h2 : (z : ℝ) = (s + z - s₀) - (s - s₀) := by ring
              rw [h2]
              calc |(s + z - s₀) - (s - s₀)| ≤ |s + z - s₀| + |s - s₀| := abs_sub _ _
                _ ≤ η + δ := add_le_add ha hs
                _ < 1 := by linarith
            exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
          rw [hz, Int.cast_zero, add_zero] at ha
          exact hsη ha
      rw [hod₂ k₀ s (interior_subset (hwin hsI)) hne t,
        had₁ s t hs (ht.trans (min_le_left _ _))]
      have hρ0 : ρb s = 0 := hρend s (by linarith [not_le.1 hsη])
      simp [hρ0, hF₁]
  have h2 : ThinWallEquiv o W c₂ d₂ a₂ b₂ :=
    thinWallEquiv_of_turned_field hE o hW hψ hg₁ hgood hδ₁ hδ hδ2 hτ hκ hwin hsrc htr hs₀ hex
      hα hα0 hαne hαs₀ haff₁ hΘ hΘend hΘs₀ βb.contDiff hβ01 hβs₀ hβpos hβend' ρb.contDiff
      hρs₀ hρend' hg₂ hgd₂ hcore (hcd₂.trans hcd₁) hoff hod₂' hτ (lt_min hτ₁ hτ₂) haff₂ had₂'
  -- both germs are exactly vertical at the wall, with cores in good position
  have hexd₁ : IsExactAtWall W d₁ b₁ (min τ τ₁) :=
    isExactAtWall_of_affine hψ hgd₁ hex hcd₁ hδpos.le hod₁ (hwin.trans interior_subset) hsrc
      htr h0 one_pos fun t ht => by
        rw [had₁ s₀ t (by simpa using hδpos.le) ht, hF₁η s₀ (by simpa using hηpos.le), one_smul]
  have hexd₂ : IsExactAtWall W d₂ b₂ (min τ (min τ₁ τ₂)) :=
    isExactAtWall_of_affine hψ hgd₂ hex (hcd₂.trans hcd₁) hδpos.le hod₂'
      (hwin.trans interior_subset) hsrc htr h0 one_pos fun t ht => by
        rw [had₂' s₀ t (by simpa using hδpos.le) ht, hβs₀, hρs₀, mul_one,
          axisRot_int_mul_two_pi]
        simp
  have hgoodd₁ : IsCoreGood o W d₁ b₁ := IsCoreGood.of_sameCores_on hg₁ hgood hcd₁
  have hgoodd₂ : IsCoreGood o W d₂ b₂ :=
    IsCoreGood.of_sameCores_on hg₁ hgood (hcd₂.trans hcd₁)
  -- the changes of heights
  have hfW' : ∀ u, ∀ x ∈ W, ∀ z, f u x z = z := fun u x hx z => hfW u x (Or.inl hx) z
  have hfb : ∀ u, ∀ x ∈ I.boundary S, ∀ z, f u x z = z := fun u x hx z =>
    hfW u x (Or.inr fun hx' =>
      (I.isInteriorPoint_iff_not_isBoundaryPoint x).1 (hψ.isInteriorPoint hx') hx) z
  obtain ⟨hgD₁, hgoodD₁, hexD₁, h3⟩ := hgd₁.thinWallEquiv_heightChange hE o hW hgoodd₁
    (lt_min hτ hτ₁) hexd₁ hf hfpos hf0 hfW' hfb
  obtain ⟨hgD₂, -, -, h4⟩ := hgd₂.thinWallEquiv_heightChange hE o hW hgoodd₂
    (lt_min hτ (lt_min hτ₁ hτ₂)) hexd₂ hf hfpos hf0 hfW' hfb
  -- the two germs in the straight chart: the standard band and the band turned near `s₀`
  have helim : ∀ (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) k q,
      Sum.elim (fun i q => ((c i q).1, f 1 (c i q).1 (c i q).2))
        (fun j q => ((a j q).1, f 1 (a j q).1 (a j q).2)) k q =
      ((Sum.elim c a k q).1, f 1 (Sum.elim c a k q).1 (Sum.elim c a k q).2) := by
    intro c a k q
    cases k <;> rfl
  have hcoreh : ∀ (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) k s,
      core (fun i q => ((c i q).1, f 1 (c i q).1 (c i q).2))
        (fun j q => ((a j q).1, f 1 (a j q).1 (a j q).2)) k s =
      ((core c a k s).1, f 1 (core c a k s).1 (core c a k s).2) := by
    intro c a k s
    cases k <;> rfl
  obtain ⟨M', hM'⟩ : ∃ M' : ℤ, (M' : ℝ) = ε * M := by
    rcases hε with rfl | rfl
    · exact ⟨M, by simp⟩
    · exact ⟨-M, by simp⟩
  have hsin : ∀ x, Real.sin (ε * x) = ε * Real.sin x := by
    rcases hε with rfl | rfl <;> simp
  have hcos : ∀ x, Real.cos (ε * x) = Real.cos x := by
    rcases hε with rfl | rfl <;> simp
  set τs : ℝ := min (min τ (min τ₁ τ₂)) δ' with hτs
  have hτspos : 0 < τs := lt_min (lt_min hτ (lt_min hτ₁ hτ₂)) hδ'
  have hτsδ' : τs ≤ δ' := min_le_right _ _
  have hτsτ₁ : τs ≤ τ₁ :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτsτ₂ : τs ≤ τ₂ :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h5 := thinWallEquiv_of_standard_twist_of hE o hmodel hW hψ' hgD₁ hgoodD₁ (k₀ := k₀)
    (s₀ := s₀) (δ := η) (δ₁ := η / 2) (τ := τs) (z₀ := z₀) (by positivity) (by linarith)
    (by linarith)
    hτspos (hwinη.trans hwin)
    (fun s t hs ht => by
      have hvec : t • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) = !₂[0, 0, t] := by
        ext i
        fin_cases i <;> simp
      rw [helim, had₁ s t (hs.trans hηδ.le) (ht.trans hτsτ₁), hF₁η s hs, hvec,
        hnorm s 0 t (hs.trans hηδ') (by simpa using hδ'.le) (ht.trans hτsδ'), mul_zero])
    (hexD₁.mono ((min_le_left _ _).trans (min_le_min le_rfl (min_le_left _ _))))
    hgD₂
    (fun k s hs => by rw [hcoreh, hcoreh, hcd₂ k s hs])
    (fun k s hs hn t => by rw [helim, helim, hod₂ k s hs hn t])
    (Θ := fun s => ε * (M * (2 * Real.pi) * ρb s))
    (contDiff_const.mul (contDiff_const.mul ρb.contDiff))
    (fun s hs => by simp [hρend s hs]) (M := M')
    (by simp only [hρs₀, mul_one, hM']; ring)
    (fun s t hs ht => by
      have hsI := abs_sub_le_iff_mem_Icc.1 hs
      have hvec : t • axisRot (M * (2 * Real.pi) * ρb s) (EuclideanSpace.single 2 1) =
          !₂[0, t * Real.sin (M * (2 * Real.pi) * ρb s),
            t * Real.cos (M * (2 * Real.pi) * ρb s)] := by
        rw [axisRot_single_two]
        ext i
        fin_cases i <;> simp
      have hy : |t * Real.sin (M * (2 * Real.pi) * ρb s)| ≤ δ' := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg t) (Real.abs_sin_le_one _)).trans
          (ht.trans hτsδ')
      have hz : |t * Real.cos (M * (2 * Real.pi) * ρb s)| ≤ δ' := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg t) (Real.abs_cos_le_one _)).trans
          (ht.trans hτsδ')
      rw [helim, had₂ s t hs (ht.trans hτsτ₂), hcoreEq s (hwinη hsI), hvec,
        hnorm s _ _ (hs.trans hηδ') hy hz, axisRot_single_two, hsin, hcos]
      congr 1
      ext i
      fin_cases i <;> simp
      ring)
  -- the chain
  exact (((h1.trans hgd₁ h3).trans hgD₁ h5).trans hgD₂ h4.symm).trans hgd₂ h2.symm

end Skein.KRel
