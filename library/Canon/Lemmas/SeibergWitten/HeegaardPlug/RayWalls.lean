/-
The walls of the wide curve of a disc over the rays of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayPlaces
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideDiscCurve

/-!
# The walls over the rays

The wide curve of a holomorphic disc in the plug has walls behind the edges of the strip. Over the
rays of the handles they do not depend on the disc: they are the rates at which the lines of the
field leave the rays. Between the barriers they have a bound that does not depend on the barriers.

## Main results

* `SeibergWitten.HeegaardPlug.DiscSetting.IsWideCurve.wall_eq_rate`: the walls over the rays.
* `SeibergWitten.HeegaardPlug.DiscSetting.IsWideCurve.wall_le`: their bound.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves Metric SeibergWitten.VortexSurface Set
open scoped ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {s : FineScale w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ a₀ t : ℝ}

section Sheet

variable {q : ℂ → SymmetricProductSpace S g} {X : Fin g ⊕ Fin g → ℂ → ℂ}
  {D : DiscSetting F s.handle P ν ε δ K κ ℓ a₀ s.strip s.right q X t} {j : Fin g ⊕ Fin g}
  {C x₀ x₁ : ℝ} {F₁ : ℂ → ℝ × M} {E k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n n' : ℂ → ℂ} {S₀ : ℂ → ℂ →L[ℝ] ℂ}
  {B : Set ℝ} {m c' : ℂ → ℝ}

/-- Over the ray of the handle `j` the wall of a sheet is the rate at which the lines leave the
ray. -/
theorem DiscSetting.IsEdgeSheet.wall_eq_rate
    (hS : D.IsEdgeSheet (s.axis o ι a b c T L j) j C x₀ x₁ F₁ E k' n n' S₀ B m c')
    (h : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d) (hε : ε < 1 / 2) {x : ℝ} {z : ℂ}
    (hz : (edgeCoord (zeroSign j) z).re = x)
    (hx : x ∈ Ioc (x₁ - 8 * D.μ) (D.field.rayPlace s (s.right + s.room) j)) :
    let k := (1 - 2 * ε) / D.μ
    m z = k * D.handle.rate (s.right + k * (x - D.field.rayPlace s s.right j)) ∧ c' z = 0 := by
  intro k
  have hμ := D.pos
  have hc : 0 < 1 - 2 * ε := by linarith
  have hk : 0 < k := div_pos hc hμ
  have hs := s.hasLongRay.add_le_tubeLength
  obtain ⟨r, hr⟩ : ∃ r, r = s.right + k * (x - D.field.rayPlace s s.right j) := ⟨_, rfl⟩
  have hr1 : r ≤ s.handle.tubeLength - 1 / 2 := by
    have h1 := hx.2
    rw [D.field.rayPlace_eq_add s h hw hd (r' := s.right) (by linarith)
      (by linarith [s.hasLongRay.nine_le]) j, ← sub_le_iff_le_add', le_div_iff₀ hk] at h1
    linarith
  have hr2 : D.field.rayPlace s r j = x := by
    rw [D.field.rayPlace_eq_add s h hw hd (r' := s.right) hr1
      (by linarith [s.hasLongRay.nine_le]) j, hr, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hk.ne']
    ring
  have hr3 := D.field.point_rayPlace (s := s) h hw hd hε hμ.ne' hr1 j
  rw [hr2] at hr3
  obtain ⟨h1, h2, -, -⟩ := hS.ray _ (hr3.trans_le hr1)
  obtain ⟨-, h3, h4, -⟩ := hS.axis z ⟨hz ▸ hx.1, by
    rw [hz, le_div_iff₀ hc]
    have h3 : (D.field.delay j + (1 - 2 * ε) * x) / D.μ ≤ 0 := hS.strictMono.le_iff_le.1 (by
      rw [hr3, hS.point_zero]
      linarith [s.handle.tubeLength_le_core, s.handle.le_radius 0 le_rfl])
    linarith [(div_le_iff₀ hμ).1 h3]⟩
  rw [hz] at h3 h4
  rw [h3, h4, h1, h2, hr3, hr]
  simp [k]

end Sheet

variable {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {X₀ : Fin g ⊕ Fin g → ℂ → ℂ}
  {D : DiscSetting F s.handle P ν ε δ K κ ℓ a₀ s.strip s.right
    (fun ζ => stripForm f (ζ.re, ζ.im)) X₀ t} [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)] {s₀ : S}
  {x y : SymmetricProductSpace S g} {n : ℕ} {R : RegularDisc p a b s₀ x y f n}
  {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {K₁ ℓ' : ℝ} {X : WideCurve M g}

/-- **The walls over the rays of the handles** are the rates at which the lines leave the rays. -/
theorem DiscSetting.IsWideCurve.wall_eq_rate
    (hX : D.IsWideCurve R G (s.axis o ι a b c T L) K₁ ℓ' (D.field.rayPlace s s.right)
      (D.field.rayPlace s s.strip) X)
    (h : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d) (hε : ε < 1 / 2) (i : Fin g) (e : Bool) {x : ℝ}
    (hx : x ≤ D.field.rayPlace s (s.right + s.room) (edgeHandle i e)) (t : ℝ) :
    let k := (1 - 2 * ε) / D.μ
    let r := max (s.strip - 4 * (1 - 2 * ε))
      (s.right + k * (x - D.field.rayPlace s s.right (edgeHandle i e)))
    let x' := if e then 1 - x else x
    X.m i (x', t) = -zeroSign (edgeHandle i e) * (k * D.handle.rate r) ∧ X.c i (x', t) = 0 := by
  intro k r x'
  have hμ := D.pos
  have hc : 0 < 1 - 2 * ε := by linarith
  have hk : 0 < k := div_pos hc hμ
  have hs := s.hasLongRay.add_le_tubeLength
  have hs' : s.strip < s.right := (s.hasLongRay_strip h).lt
  have hneg (j : Fin g ⊕ Fin g) : D.field.rayPlace s (s.right + s.room) j < 0 := by
    refine div_neg_of_neg_of_pos ?_ hc
    have h1 := (s.point_invFun (o := o) (ι := ι) (a := a) (b := b) (c := c) (T := T) (L := L) h hw
      hd (r := s.right + s.room) (by linarith) j).2
    nlinarith [D.field.delay_pos hμ (by linarith) j]
  have hle (j : Fin g ⊕ Fin g) : D.field.rayPlace s s.strip j - 4 * D.μ <
      D.field.rayPlace s (s.right + s.room) j := by
    rw [D.field.rayPlace_eq_add s h hw hd (r := s.right + s.room) (r' := s.strip) (by linarith)
      (by linarith) j]
    linarith [div_pos (by linarith : 0 < s.right + s.room - s.strip) (div_pos hc hμ)]
  obtain ⟨-, -, -, -, -, F₁, E', k', n₁, n₂, S₀, B, m, c', -, -, -, -, hS, hm, hm', -⟩ :=
    hX.exists_isAtlas
  have key : EqOn
      (fun y : ℝ => (X.m i (if e then 1 - y else y, t), X.c i (if e then 1 - y else y, t)))
      (fun y => (-zeroSign (edgeHandle i e) * (k * D.handle.rate
        (s.right + k * (y - D.field.rayPlace s s.right (edgeHandle i e)))), 0))
      (Icc (D.field.rayPlace s s.strip (edgeHandle i e) - 4 * D.μ)
        (D.field.rayPlace s (s.right + s.room) (edgeHandle i e))) := by
    rw [← closure_Ioo (hle _).ne]
    refine EqOn.closure (fun y hy => ?_) ?_ ?_
    · have hy0 := hy.2.trans (hneg _)
      have h1 (z : ℂ) (hz : (edgeCoord (zeroSign (edgeHandle i e)) z).re = y) :=
        (hS (edgeHandle i e)).wall_eq_rate h hw hd hε hz ⟨by linarith [hy.1], hy.2.le⟩
      cases e
      · obtain ⟨h2, h3⟩ := hm i ⟨y, t⟩ ⟨hy.1, hy0⟩
        obtain ⟨h4, h5⟩ := h1 ⟨y, t⟩ (by simp [edgeHandle, zeroSign, edgeCoord])
        exact Prod.ext (h2.trans (h4.trans (by simp [edgeHandle, zeroSign, k]))) (h3.trans h5)
      · have hy1 : D.field.rayPlace s s.strip (.inl i) - 4 * D.μ < y := hy.1
        obtain ⟨h2, h3⟩ := hm' i ⟨1 - y, t⟩ (by constructor <;> dsimp only <;> linarith)
        obtain ⟨h4, h5⟩ := h1 ⟨1 - y, t⟩ (by simp [edgeHandle, zeroSign, edgeCoord]; ring)
        exact Prod.ext (h2.trans ((congrArg Neg.neg h4).trans
          (by simp [edgeHandle, zeroSign, k]))) (h3.trans h5)
    · have h1 : Continuous fun y : ℝ => (if e then 1 - y else y, t) := by
        cases e <;> simp only [if_true, if_false, Bool.false_eq_true] <;> fun_prop
      exact ((X.m i).continuous.comp h1).prodMk ((X.c i).continuous.comp h1)
    · have := D.handle.isRayProfile.contDiff_rate.continuous
      fun_prop
  obtain ⟨y, hy⟩ : ∃ y, y = max (D.field.rayPlace s s.strip (edgeHandle i e) - 4 * D.μ) x :=
    ⟨_, rfl⟩
  have hy' : y ≤ D.field.rayPlace s (s.right + s.room) (edgeHandle i e) := hy ▸ max_le (hle _).le hx
  have h1 := key (x := y) ⟨hy ▸ le_max_left _ _, hy'⟩
  have h2 : r = s.right + k * (y - D.field.rayPlace s s.right (edgeHandle i e)) := by
    have h2 : s.strip - 4 * (1 - 2 * ε) = s.right + k *
        (D.field.rayPlace s s.strip (edgeHandle i e) - 4 * D.μ -
          D.field.rayPlace s s.right (edgeHandle i e)) := by
      rw [D.field.rayPlace_eq_add s h hw hd (r := s.strip) (r' := s.right) (by linarith)
        (by linarith) _]
      have h2 : k * ((s.strip - s.right) / k) = s.strip - s.right := by
        rw [mul_div_assoc', mul_div_cancel_left₀ _ hk.ne']
      linear_combination -h2 + 4 * div_mul_cancel₀ (1 - 2 * ε) hμ.ne'
    rw [hy, ← max_sub_sub_right, mul_max_of_nonneg _ _ hk.le, ← max_add_add_left, ← h2]
  have h3 : (if e then 1 - y else y) = max (D.field.rayPlace s s.strip (.inr i) - 4 * D.μ)
      (min x' (1 - D.field.rayPlace s s.strip (.inl i) + 4 * D.μ)) := by
    have h3 (j : Fin g ⊕ Fin g) := (hle j).trans (hneg j)
    have h4 := hy'.trans_lt (hneg _)
    have h5 := hx.trans_lt (hneg _)
    cases e <;> simp only [edgeHandle, if_true, if_false, Bool.false_eq_true, x'] at hy ⊢
    · rw [min_eq_left (by linarith [h3 (.inl i)]), hy]
    · rw [sub_add, min_sub_sub_left, max_comm x, ← hy, max_eq_right (by linarith [h3 (.inr i)])]
  obtain ⟨h4, h5⟩ := hX.wall_eq i x' t
  rw [h4, h5, ← h3, h2]
  exact Prod.ext_iff.1 h1

/-- **Between the barriers the walls have a bound** that is the same for all barriers. -/
theorem DiscSetting.IsWideCurve.wall_le {Z : StripSize g}
    (hX : D.IsWideCurve R G (s.axis o ι a b c T L) Z.K ℓ' (D.field.rayPlace s s.right)
      (D.field.rayPlace s s.strip) X) {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : M) → TangentSpace (𝓡 3) y}
    (hX' : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hZ : D.field.IsStripSize s Z) (hK : 4 * Z.K ≤ Z.exchange) (h : 156 ≤ s.room) (hw : 0 < w)
    (hd : 2 < d) (hε : ε < 1 / 2) (hℓ : 0 < ℓ) {i : Fin g} {x : ℝ}
    (hx : x ∈ Ioo (Z.p₁ i false) (Z.p₁ i true)) (t : ℝ) :
    |X.m i (x, t)| ≤ Z.exchange / (8 * Z.r) ∧ |X.c i (x, t)| ≤ Z.exchange / (8 * Z.r) := by
  have hμ := D.pos
  have hc : 0 < 1 - 2 * ε := by linarith
  have hs := s.hasLongRay.add_le_tubeLength
  have hle (j : Fin g ⊕ Fin g) :
      D.field.rayPlace s s.right j < D.field.rayPlace s (s.right + s.room / 4) j := by
    rw [D.field.rayPlace_eq_add s h hw hd (r := s.right + s.room / 4) (r' := s.right) (by linarith)
      (by linarith) j]
    exact lt_add_of_pos_right _ (div_pos (by linarith) (div_pos hc hμ))
  have hle' (j : Fin g ⊕ Fin g) : D.field.rayPlace s s.strip j < D.field.rayPlace s s.right j := by
    have hs' : s.strip < s.right := (s.hasLongRay_strip h).lt
    rw [D.field.rayPlace_eq_add s h hw hd (r := s.right) (r' := s.strip) (by linarith)
      (by linarith) j]
    exact lt_add_of_pos_right _ (div_pos (by linarith) (div_pos hc hμ))
  have h0 {x : ℝ} (hx : |x| ≤ Z.K / 2 / (4 * D.μ)) : |x| ≤ Z.exchange / (8 * Z.r) := by
    refine hx.trans ?_
    rw [hZ.r_eq, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [hZ.p₁_eq] at hx
  obtain ⟨hx0, hx1⟩ : D.field.rayPlace s (s.right + s.room / 4) (.inr i) < x ∧
    x < 1 - D.field.rayPlace s (s.right + s.room / 4) (.inl i) := hx
  obtain ⟨-, -, -, -, -, F₁, E', k', n₁, n₂, S₀, B, m, c', -, -, -, -, hS, hm, hm', -⟩ :=
    hX.exists_isAtlas
  rcases lt_or_ge x 0 with h1 | h1
  · obtain ⟨h2, h3⟩ := hm i ⟨x, t⟩ ⟨by linarith [hle (.inr i), hle' (.inr i)], h1⟩
    obtain ⟨h4, h5⟩ := (hS (.inr i)).abs_le ⟨x, t⟩ (by
      have h4 : (edgeCoord (zeroSign (.inr i : Fin g ⊕ Fin g)) ⟨x, t⟩).re = x := by
        simp [zeroSign, edgeCoord]
      constructor <;> rw [h4] <;> linarith [hle (.inr i)])
    exact ⟨h0 (h2 ▸ h4), h0 (h3 ▸ h5)⟩
  rcases lt_or_ge 1 x with h2 | h2
  · obtain ⟨h3, h4⟩ := hm' i ⟨x, t⟩ ⟨h2, by linarith [hle (.inl i), hle' (.inl i)]⟩
    obtain ⟨h5, h6⟩ := (hS (.inl i)).abs_le ⟨x, t⟩ (by
      have h5 : (edgeCoord (zeroSign (.inl i : Fin g ⊕ Fin g)) ⟨x, t⟩).re = 1 - x := by
        simp [zeroSign, edgeCoord]
        ring
      constructor <;> rw [h5] <;> linarith [hle (.inl i)])
    exact ⟨h0 (h3 ▸ (abs_neg _).trans_le h5), h0 (h4 ▸ h6)⟩
  · obtain ⟨D₀, m₀, c₀, h3⟩ := hX'.exists_isSlowWall
    obtain ⟨h4, h5⟩ := ((h3 i).1.isThinWall t).page ⟨h1, h2⟩
    have h6 : 0 ≤ Z.exchange / (8 * Z.r) :=
      div_nonneg (by linarith [Z.K_pos]) (by linarith [Z.r_pos])
    change X.m i (x, t) = 0 at h4
    change X.c i (x, t) = 0 at h5
    rw [h4, h5, abs_zero]
    exact ⟨h6, h6⟩

end SeibergWitten.HeegaardPlug
