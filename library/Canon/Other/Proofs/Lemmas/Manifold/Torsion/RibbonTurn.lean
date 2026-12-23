import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreSecants
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonVelocity
import Canon.Other.Proofs.Lemmas.Topology.SecantTurn
import Canon.Other.Proofs.Lemmas.Topology.StripTurn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The half turn of a ribbon

In the logarithmic coordinates of a shifted tube a ribbon from deep in the collar is a family of
curves joined radially, so by the secant argument the half turn from the scaling field through the
share field to its negative is the half turn from the outward vector through any horizontal one.

## Main definitions

* `Canon.LoopOffZero.constLoop`.

## Main results

* `Canon.LoopOffZero.homotopic_horizontalTurn`;
* `Canon.LoopOffZero.halfTurn_eq_horizontalTurn`;
* `Canon.SmoothTriangulation.RibbonCycle.exists_halfTurn`.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff unitInterval

namespace Canon

namespace LoopOffZero

/-- A constant loop. -/
def constLoop {V : Type*} [NormedAddCommGroup V] (v : V) (hv : v ≠ 0) : LoopOffZero V :=
  ⟨ContinuousMap.const ℝ v, fun _ => ⟨rfl, hv⟩⟩

@[simp] theorem constLoop_apply {V : Type*} [NormedAddCommGroup V] (v : V) (hv : v ≠ 0) (t : ℝ) :
    (constLoop v hv).1 t = v := rfl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A segment from a vector that a functional does not lower to one it raises misses zero. -/
theorem segment_ne_zero_of_nonneg (L : V →L[ℝ] ℝ) {x y : V} (hx : x ≠ 0) (hLx : 0 ≤ L x)
    (hy : 0 < L y) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (1 - s) • x + s • y ≠ 0 := by
  rcases hs.1.eq_or_lt with rfl | h0
  · simpa using hx
  intro h
  have := congrArg L h
  rw [map_add, map_smul, map_smul, map_zero, smul_eq_mul, smul_eq_mul] at this
  nlinarith [mul_nonneg (sub_nonneg.2 hs.2) hLx, mul_pos h0 hy]

/-- The scalar product with a horizontal vector. -/
def horizontalDot (a : ℝ × ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  a.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
    a.2 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

@[simp] theorem horizontalDot_apply (a : ℝ × ℝ) (v : ℝ × ℝ × ℝ) :
    horizontalDot a v = a.1 * v.1 + a.2 * v.2.1 := rfl

theorem horizontalDot_self_pos {a : ℝ × ℝ} (ha : a ≠ 0) :
    0 < horizontalDot a (a.1, a.2, 0) := by
  rcases a with ⟨p, q⟩
  have : p ≠ 0 ∨ q ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (by simp [h.1, h.2])
  rcases this with h | h <;>
    simp only [horizontalDot_apply] <;>
    nlinarith [mul_self_pos.2 h, mul_self_nonneg p, mul_self_nonneg q]

/-- A horizontal vector across a vertical half turn. -/
theorem segment_horizontal_vertical {a : ℝ × ℝ} (ha : a ≠ 0) {c : ℝ} (hc : c ≠ 0) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s) • ((0, 0, c) : ℝ × ℝ × ℝ) + s • ((a.1, a.2, 0) : ℝ × ℝ × ℝ) ≠ 0 ∧
      (1 - s) • ((a.1, a.2, 0) : ℝ × ℝ × ℝ) + s • ((0, 0, c) : ℝ × ℝ × ℝ) ≠ 0 := by
  have h1 : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      (1 - s) • ((0, 0, c) : ℝ × ℝ × ℝ) + s • ((a.1, a.2, 0) : ℝ × ℝ × ℝ) ≠ 0 := fun hs =>
    segment_ne_zero_of_nonneg (horizontalDot a) (by simp [Prod.ext_iff, hc]) (by simp)
      (horizontalDot_self_pos ha) hs
  refine ⟨h1 hs, fun h => h1 (s := 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ ?_⟩
  rw [← h]; module

/-- The half turn from the vertical vector to its negative does not depend on the horizontal
vector through which it passes. -/
theorem homotopic_horizontalTurn {R R' K B : LoopOffZero (ℝ × ℝ × ℝ)} (hR : ∀ t, R.1 t = (0, 0, 1))
    (hR' : ∀ t, R'.1 t = (0, 0, -1)) {a b : ℝ × ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hK : ∀ t, K.1 t = (a.1, a.2, 0)) (hB : ∀ t, B.1 t = (b.1, b.2, 0)) (h₁ h₂ h₃ h₄) :
    ((segmentPath R K h₁).trans (segmentPath K R' h₂)).Homotopic
      ((segmentPath R B h₃).trans (segmentPath B R' h₄)) := by
  set ε : ℝ := if 0 ≤ -a.2 * b.1 + a.1 * b.2 then 1 else -1 with hε
  set c : ℝ × ℝ := (ε * -a.2, ε * a.1) with hc
  have hε2 : ε * ε = 1 := by rw [hε]; split_ifs <;> norm_num
  have hbc : 0 ≤ c.1 * b.1 + c.2 * b.2 := by
    simp only [hc, hε]
    split_ifs with h <;> linarith
  have hc0 : c ≠ 0 := fun h => by
    have hε0 : ε ≠ 0 := fun e => by rw [e] at hε2; norm_num at hε2
    simp [hc, Prod.ext_iff, hε0] at h
    exact ha (Prod.ext h.2 h.1)
  have hne : ((c.1, c.2, 0) : ℝ × ℝ × ℝ) ≠ 0 := fun h => hc0 (by simpa [Prod.ext_iff] using h)
  let Q : LoopOffZero (ℝ × ℝ × ℝ) := constLoop ((c.1, c.2, 0) : ℝ × ℝ × ℝ) hne
  have hRQ : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) • R.1 t + u • Q.1 t ≠ 0 := fun t u hu => by
    rw [hR]; exact (segment_horizontal_vertical hc0 one_ne_zero hu).1
  have hQR : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) • Q.1 t + u • R'.1 t ≠ 0 := fun t u hu => by
    rw [hR']; exact (segment_horizontal_vertical hc0 (by norm_num) hu).2
  have hac : a.1 * c.1 + a.2 * c.2 = 0 := by simp only [hc]; ring
  have h₅ := horizontalDot_self_pos ha
  have h₆ := horizontalDot_self_pos hc0
  have h₇ := horizontalDot_self_pos hb
  simp only [horizontalDot_apply] at h₅ h₆ h₇
  refine (homotopic_rotate h₁ h₂ hRQ hQR (horizontalDot (a + c)) (fun t => by simp [hR])
    (fun t => by simp [hR']) (fun t => ?_) fun t => ?_).trans
    (homotopic_rotate hRQ hQR h₃ h₄ (horizontalDot (c + b)) (fun t => by simp [hR])
      (fun t => by simp [hR']) (fun t => ?_) fun t => ?_)
  all_goals
    simp only [Q, hK, hB, constLoop_apply, horizontalDot_apply, Prod.fst_add, Prod.snd_add]
    nlinarith

/-- A half turn through `m` and a half turn through `K` differing by their reversed ends. -/
theorem halfTurn_reversed {e e' R R' m K : LoopOffZero V} (h₁ h₂ h₃ h₄ h₅ h₆)
    (heR : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • e.1 t + s • R.1 t ≠ 0)
    (hRm : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • R.1 t + s • m.1 t ≠ 0)
    (hmR' : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • m.1 t + s • R'.1 t ≠ 0)
    (hR'e : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • R'.1 t + s • e'.1 t ≠ 0)
    (heK : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • e.1 t + s • K.1 t ≠ 0)
    (hKe' : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • K.1 t + s • e'.1 t ≠ 0)
    (hRe : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • R.1 t + s • e.1 t ≠ 0)
    (he'R : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • e'.1 t + s • R'.1 t ≠ 0)
    (key : ((segmentPath R' m h₁).trans (segmentPath m R h₂)).Homotopic
      (((segmentPath R' e' h₃).trans (segmentPath e' K h₄)).trans
        ((segmentPath K e h₅).trans (segmentPath e R h₆)))) :
    (((Path.Homotopic.Quotient.mk (segmentPath e R heR)).trans
      ((Path.Homotopic.Quotient.mk (segmentPath R m hRm)).trans
        (Path.Homotopic.Quotient.mk (segmentPath m R' hmR')))).trans
      (Path.Homotopic.Quotient.mk (segmentPath R' e' hR'e))) =
    (Path.Homotopic.Quotient.mk (segmentPath e K heK)).trans
      (Path.Homotopic.Quotient.mk (segmentPath K e' hKe')) := by
  have key' := congrArg Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.eq.2 key)
  simp only [Path.Homotopic.Quotient.mk_trans] at key'
  have hrev : ∀ {u v w : LoopOffZero V} (p : Path.Homotopic.Quotient u v)
      (q : Path.Homotopic.Quotient v w), (p.trans q).symm = q.symm.trans p.symm := fun p q => by
    induction p using Path.Homotopic.Quotient.ind with | mk p =>
    induction q using Path.Homotopic.Quotient.ind with | mk q =>
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_trans, Path.trans_symm]
  simp only [hrev, ← Path.Homotopic.Quotient.mk_symm] at key'
  rw [segmentPath_symm h₁ hmR', segmentPath_symm h₂ hRm, segmentPath_symm h₃ he'R,
    segmentPath_symm h₄ hKe', segmentPath_symm h₅ heK, segmentPath_symm h₆ hRe] at key'
  rw [key']
  have c1 : ∀ {z : LoopOffZero V} (q : Path.Homotopic.Quotient e z),
      (Path.Homotopic.Quotient.mk (segmentPath e R heR)).trans
        ((Path.Homotopic.Quotient.mk (segmentPath R e hRe)).trans q) = q := fun q => by
    rw [← Path.Homotopic.Quotient.trans_assoc, ← segmentPath_symm heR hRe,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  have c2 : (Path.Homotopic.Quotient.mk (segmentPath e' R' he'R)).trans
      (Path.Homotopic.Quotient.mk (segmentPath R' e' hR'e)) =
        Path.Homotopic.Quotient.refl e' := by
    rw [← segmentPath_symm hR'e he'R, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.symm_trans]
  simp only [Path.Homotopic.Quotient.trans_assoc, c1, c2, Path.Homotopic.Quotient.trans_refl]

/-- For a family of curves joined radially, the half turn through a vector across the curves is the
horizontal half turn. -/
theorem halfTurn_eq_horizontalTurn {k : ℝ × ℝ} (hk : k ≠ 0) (F : ℝ → ℝ → (ℝ × ℝ × ℝ))
    (hF : Continuous ↿F)
    (hFp : ∀ r t, F r (t + 1) = F r t + (k.1, k.2, 0))
    (hinj : ∀ r ∈ Icc (0 : ℝ) 1, ∀ r' ∈ Icc (0 : ℝ) 1, ∀ t t', F r t = F r' t' → t = t')
    (hdepth : ∀ t t', (F 0 t').2.2 < (F 1 t).2.2)
    (G : ℝ → ℝ → (ℝ × ℝ × ℝ)) (hG : Continuous ↿G) (hGp : ∀ r t, G r (t + 1) = G r t)
    (hFG : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, F 1 t - F r t = (1 - r) • G r t)
    (hGe : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • G r t + s • ((0, 0, 1) : ℝ × ℝ × ℝ) ≠ 0)
    {φ : ℝ → (ℝ × ℝ × ℝ) →L[ℝ] ℝ} (hφ : Continuous φ) (hφp : ∀ t, φ (t + 1) = φ t)
    (hφG : ∀ t, φ t (G 1 t) = 0) {h₀ c B : ℝ} (hh₀ : 0 < h₀) (hc : 0 < c)
    (hC : ∀ t, ∀ h ∈ Ioc 0 h₀,
      c * h ≤ φ t (F 1 (t + h) - F 1 t) ∧ ‖F 1 (t + h) - F 1 t‖ ≤ B * h)
    {e e' R R' m W : LoopOffZero (ℝ × ℝ × ℝ)} {b : ℝ × ℝ} (hR : ∀ t, R.1 t = G 1 t)
    (hR' : ∀ t, R'.1 t = -G 1 t) (hm : ∀ t, 0 < φ t (m.1 t)) (hb : b ≠ 0)
    (he : ∀ t, e.1 t = (0, 0, 1)) (he' : ∀ t, e'.1 t = (0, 0, -1))
    (hW : ∀ t, W.1 t = (b.1, b.2, 0)) :
    ∃ h₁ h₂ h₃ h₄ h₅ h₆,
      (((Path.Homotopic.Quotient.mk (segmentPath e R h₁)).trans
        ((Path.Homotopic.Quotient.mk (segmentPath R m h₂)).trans
          (Path.Homotopic.Quotient.mk (segmentPath m R' h₃)))).trans
        (Path.Homotopic.Quotient.mk (segmentPath R' e' h₄))) =
      (Path.Homotopic.Quotient.mk (segmentPath e W h₅)).trans
        (Path.Homotopic.Quotient.mk (segmentPath W e' h₆)) := by
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have rev : ∀ {u v : LoopOffZero (ℝ × ℝ × ℝ)},
      (∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • u.1 t + s • v.1 t ≠ 0) →
      ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • v.1 t + s • u.1 t ≠ 0 := fun h t s hs h0 =>
    h t (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (Eq.trans (by module) h0)
  have hR0 : ∀ t, G 1 t ≠ 0 := fun t => hR t ▸ (R.2 t).2
  have hRm : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • R.1 t + s • m.1 t ≠ 0 := fun t s hs =>
    segment_ne_zero_of_nonneg (φ t) ((hR t).symm ▸ hR0 t) (by rw [hR, hφG]) (hm t) hs
  have hR'm : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • R'.1 t + s • m.1 t ≠ 0 := fun t s hs =>
    segment_ne_zero_of_nonneg (φ t) ((hR' t).symm ▸ neg_ne_zero.2 (hR0 t))
      (by rw [hR', map_neg, hφG, neg_zero]) (hm t) hs
  have hRe : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • R.1 t + s • e.1 t ≠ 0 := fun t s hs => by
    rw [hR, he]; exact hGe 1 one t s hs
  have hR'e : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • R'.1 t + s • e'.1 t ≠ 0 := fun t s hs => by
    have : ((0, 0, -1) : ℝ × ℝ × ℝ) = -(0, 0, 1) := by simp
    rw [hR', he', this, smul_neg, smul_neg, ← neg_add]
    exact neg_ne_zero.2 (hGe 1 one t s hs)
  let K : LoopOffZero (ℝ × ℝ × ℝ) := constLoop (k.1, k.2, 0) fun e0 => hk
    (Prod.ext (congrArg Prod.fst e0 :) (congrArg (fun v : (ℝ × ℝ × ℝ) => v.2.1) e0 :))
  have hK : ∀ t, K.1 t = (k.1, k.2, 0) := fun t => rfl
  have heK : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • e.1 t + s • K.1 t ≠ 0 := fun t s hs => by
    rw [he, hK]; exact (segment_horizontal_vertical hk one_ne_zero hs).1
  have he'K : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • e'.1 t + s • K.1 t ≠ 0 := fun t s hs => by
    rw [he', hK]; exact (segment_horizontal_vertical hk (by norm_num) hs).1
  have heW : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • e.1 t + s • W.1 t ≠ 0 := fun t s hs => by
    rw [he, hW]; exact (segment_horizontal_vertical hb one_ne_zero hs).1
  have hWe' : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • W.1 t + s • e'.1 t ≠ 0 := fun t s hs => by
    rw [he', hW]; exact (segment_horizontal_vertical hb (by norm_num) hs).2
  refine ⟨rev hRe, hRm, rev hR'm, hR'e, heW, hWe', ?_⟩
  rw [halfTurn_reversed hR'm (rev hRm) hR'e he'K (rev heK) (rev hRe) (rev hRe) hRm (rev hR'm)
    hR'e heK (rev he'K) hRe (rev hR'e) (halfTurn_homotopic_of_secants
      (ψ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      (φ := φ) (k := ((k.1, k.2, 0) : ℝ × ℝ × ℝ)) (χ := horizontalDot k) (by simp)
      (horizontalDot_self_pos hk) F hF hFp hinj hdepth G hG hGp hFG (e₀ := ((0, 0, 1) : ℝ × ℝ × ℝ))
      (by simp) (by simp) hGe hφ hφp hφG hh₀ hc hC hR hR' hm he
      (fun t => by rw [he']; simp) hK hR'm (rev hRm) hR'e he'K (rev heK) (rev hRe))]
  have hrot := Path.Homotopic.Quotient.eq.2
    (homotopic_horizontalTurn he he' hk hb hK hW heK (rev he'K) heW hWe')
  simp only [Path.Homotopic.Quotient.mk_trans] at hrot
  exact hrot

end LoopOffZero

open LoopOffZero

namespace SmoothTriangulation.RibbonCycle

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
  [Nonempty M] {T T' : SmoothTriangulation 3 M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)} {C : Finset (Fin T.numVertices)} {δ : ℝ}
  (R : RibbonCycle F C δ) (S : ShiftedTube M)

/-- The distance from the core along a strip between two distances. -/
def stripHeight (l₀ l₁ a : ℝ) : ℝ := l₀ + (projIcc (0 : ℝ) 1 zero_le_one a : ℝ) * (l₁ - l₀)

theorem stripHeight_mem {l₀ l₁ : ℝ} (hl : l₀ ≤ l₁) (a : ℝ) :
    stripHeight l₀ l₁ a ∈ Icc l₀ l₁ := by
  have := (projIcc (0 : ℝ) 1 zero_le_one a).2
  constructor <;> simp only [stripHeight] <;> nlinarith [this.1, this.2]

theorem continuous_stripHeight (l₀ l₁ : ℝ) : Continuous (stripHeight l₀ l₁) := by
  unfold stripHeight; fun_prop

omit [T2Space M] in
theorem loop_add_one (l t : ℝ) : R.loop l (t + 1) = R.loop l t :=
  congrArg T'.extend (R.curve_periodic l t)

omit [T2Space M] in
theorem continuous_loop_uncurry {α : Type*} [TopologicalSpace α]
    {l t : α → ℝ} (hl : Continuous l) (hlI : ∀ a, l a ∈ Icc (0 : ℝ) 1) (ht : Continuous t) :
    Continuous fun a => R.loop (l a) (t a) := by
  have e : (fun a => R.loop (l a) (t a)) =
      fun a => T'.homeo ⟨R.curve (l a) (t a), R.curve_mem (hlI a) (t a)⟩ :=
    funext fun a => T'.toTriangulation.extend_apply ⟨_, R.curve_mem (hlI a) (t a)⟩
  rw [e]
  refine T'.homeo.continuous.comp (Continuous.subtype_mk ?_ _)
  exact Continuous.add ((continuous_const.sub hl).smul (R.continuous_coreWeight.comp ht))
    (hl.smul (R.continuous_outerWeight.comp ht))

omit [T2Space M] in
/-- Pushed parallel fields read along a lift of a family of loops are continuous. -/
theorem continuous_coordField {α : Type*} [TopologicalSpace α] {l t : α → ℝ} {Γ : α → (ℝ × ℝ × ℝ)}
    (hl : Continuous l) (hlI : ∀ a, l a ∈ Icc (0 : ℝ) 1) (ht : Continuous t) (hΓ : Continuous Γ)
    (hlift : ∀ a, S.logTube (Γ a) = R.loop (l a) (t a))
    {W : (Fin T'.numVertices → ℝ) → Fin T'.numVertices → ℝ} (hW : T'.IsParallel W)
    (hWc : Continuous W) :
    Continuous fun a => S.coordRead (Γ a) (T'.pushField W (R.loop (l a) (t a))) := by
  rw [← continuousOn_univ]
  refine S.continuousOn_coordRead hΓ.continuousOn (Continuous.continuousOn ?_)
  have h := T'.continuous_pushField (R.continuous_loop_uncurry hl hlI ht)
    (W := fun _ : α => W) (fun _ => hW) (hWc.comp (continuous_subtype_val.comp
      (T'.homeo.symm.continuous.comp (R.continuous_loop_uncurry hl hlI ht))))
  exact h.congr fun a => Bundle.TotalSpace.ext (hlift a).symm (heq_of_eq rfl)

omit [T2Space M] in
theorem coordField_add_one (l : ℝ) {Γ : ℝ → (ℝ × ℝ × ℝ)} {n₀ m₀ : ℤ}
    (hper : ∀ t, Γ (t + 1) = Γ t + ((n₀ : ℝ), 2 * Real.pi * m₀, 0))
    (W : (Fin T'.numVertices → ℝ) → Fin T'.numVertices → ℝ) (t : ℝ) :
    R.coordField S l Γ W (t + 1) = R.coordField S l Γ W t := by
  simp only [coordField]
  rw [R.loop_add_one, hper, S.coordRead_add_lattice]

/-- The velocity along the strip, in coordinates along a lift. -/
def radialRate (l₀ l₁ : ℝ) (Γ : ℝ × ℝ → (ℝ × ℝ × ℝ)) (r t : ℝ) : (ℝ × ℝ × ℝ) :=
  ((l₁ - l₀) / (stripHeight l₀ l₁ r * (1 - stripHeight l₀ l₁ r))) •
    S.coordRead (Γ (r, t)) (T'.pushField (scaleOff (Finset.univ.filter fun v => ¬F v ⊆ C))
      (R.loop (stripHeight l₀ l₁ r) t))

variable {R S} {l₀ l₁ : ℝ} {Γ : ℝ × ℝ → (ℝ × ℝ × ℝ)}

theorem stripHeight_mem_Ioo (hl : 0 < l₀ ∧ l₀ < l₁ ∧ l₁ < 1) (a : ℝ) :
    stripHeight l₀ l₁ a ∈ Ioo (0 : ℝ) 1 :=
  ⟨hl.1.trans_le (stripHeight_mem hl.2.1.le a).1,
    (stripHeight_mem hl.2.1.le a).2.trans_lt hl.2.2⟩

omit [T2Space M] in
theorem continuous_radialRate (hl : 0 < l₀ ∧ l₀ < l₁ ∧ l₁ < 1) (hΓ : Continuous Γ)
    (hlift : ∀ a, S.logTube (Γ a) = R.loop (stripHeight l₀ l₁ a.1) a.2) :
    Continuous fun p : ℝ × ℝ => R.radialRate S l₀ l₁ Γ p.1 p.2 := by
  refine Continuous.smul (Continuous.div continuous_const ?_ fun p : ℝ × ℝ =>
    (mul_pos (stripHeight_mem_Ioo hl p.1).1 (sub_pos.2 (stripHeight_mem_Ioo hl p.1).2)).ne') ?_
  · exact ((continuous_stripHeight l₀ l₁).comp continuous_fst).mul
      (continuous_const.sub ((continuous_stripHeight l₀ l₁).comp continuous_fst))
  · exact R.continuous_coordField S ((continuous_stripHeight l₀ l₁).comp continuous_fst)
      (fun a => Ioo_subset_Icc_self (stripHeight_mem_Ioo hl a.1)) continuous_snd hΓ hlift
      (isParallel_scaleOff _) (continuous_scaleOff _)

omit [T2Space M] in
/-- The pushed scaling field at a point of a ribbon cycle, in coordinates. -/
theorem coordRead_scaleOff {l t : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) {s : Finset (Fin T'.numVertices)}
    (hs : s ∈ T'.complex.faces) (hκ : R.coreWeight t ∈ closedSimplex s)
    (ho : R.outerWeight t ∈ closedSimplex s) (p : ℝ × ℝ × ℝ) :
    S.coordRead p (T'.pushField (scaleOff (Finset.univ.filter fun v => ¬F v ⊆ C)) (R.loop l t)) =
      (l * (1 - l)) • S.coordRead p (mfderivWithin 𝓘(ℝ, Fin T'.numVertices → ℝ) (𝓡 3) T'.extend
        (closedSimplex s) (R.curve l t) (R.outerWeight t - R.coreWeight t)) := by
  rw [loop, T'.toTriangulation.extend_apply ⟨_, R.curve_mem hl t⟩,
    pushField_homeo (isParallel_scaleOff _) hs _ (R.curve_mem_closedSimplex hκ ho hl)]
  simp only [R.scaleOff_curve]
  let d : (Fin T'.numVertices → ℝ) →L[ℝ] (ℝ × ℝ × ℝ) := (S.coordRead p).comp
    (mfderivWithin 𝓘(ℝ, Fin T'.numVertices → ℝ) (𝓡 3) T'.extend (closedSimplex s)
      (R.curve l t) : (Fin T'.numVertices → ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 3)))
  show d ((l * (1 - l)) • (R.outerWeight t - R.coreWeight t)) =
    (l * (1 - l)) • d (R.outerWeight t - R.coreWeight t)
  exact map_smul _ _ _

omit [T2Space M] in
theorem hasDerivWithinAt_radialRate (hl : 0 < l₀ ∧ l₀ < l₁ ∧ l₁ < 1) (hΓ : Continuous Γ)
    (hlift : ∀ a, S.logTube (Γ a) = R.loop (stripHeight l₀ l₁ a.1) a.2) (t : ℝ) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun r => Γ (r, t)) (R.radialRate S l₀ l₁ Γ r t) (Icc 0 1) r := by
  have hH := stripHeight_mem_Ioo hl
  obtain ⟨s, hs, hκ, ho⟩ := R.exists_face t
  have hy : ∀ u ∈ Icc (0 : ℝ) 1, R.curve (stripHeight l₀ l₁ u) t ∈ closedSimplex s := fun u _ =>
    R.curve_mem_closedSimplex hκ ho (Ioo_subset_Icc_self (hH u))
  have hd : HasDerivWithinAt (fun u => R.curve (stripHeight l₀ l₁ u) t)
      ((l₁ - l₀) • (R.outerWeight t - R.coreWeight t)) (Icc 0 1) r := by
    have e : HasDerivWithinAt (fun u => R.coreWeight t +
        (l₀ + u * (l₁ - l₀)) • (R.outerWeight t - R.coreWeight t))
        ((l₁ - l₀) • (R.outerWeight t - R.coreWeight t)) (Icc 0 1) r := by
      simpa using (((((hasDerivAt_id r).mul_const (l₁ - l₀)).const_add l₀).smul_const
        (R.outerWeight t - R.coreWeight t)).const_add (R.coreWeight t)).hasDerivWithinAt
    refine e.congr (fun u hu => ?_) ?_ <;>
      simp only [curve, stripHeight, projIcc_of_mem _ hr] <;>
      (try simp only [projIcc_of_mem _ hu]) <;> module
  have hlift' := S.hasDerivWithinAt_lift (ext := T'.extend) hr
    (hΓ.comp (by fun_prop : Continuous fun u : ℝ => (u, t))).continuousWithinAt
    (fun u _ => hlift (u, t)) hd hy
    ((T'.contMDiffOn s hs _ (hy r hr)).mdifferentiableWithinAt one_ne_zero)
  refine hlift'.congr_deriv ?_
  have hyr := hy r hr
  show S.coordRead (Γ (r, t)) _ = R.radialRate S l₀ l₁ Γ r t
  simp only [radialRate]
  rw [R.coordRead_scaleOff (Ioo_subset_Icc_self (hH r)) hs hκ ho, smul_smul,
    div_mul_cancel₀ _ (mul_pos (hH r).1 (sub_pos.2 (hH r).2)).ne']
  let d : (Fin T'.numVertices → ℝ) →L[ℝ] (ℝ × ℝ × ℝ) := (S.coordRead (Γ (r, t))).comp
    (mfderivWithin 𝓘(ℝ, Fin T'.numVertices → ℝ) (𝓡 3) T'.extend (closedSimplex s)
      (R.curve (stripHeight l₀ l₁ r) t) : (Fin T'.numVertices → ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 3)))
  show d ((l₁ - l₀) • (R.outerWeight t - R.coreWeight t)) =
    (l₁ - l₀) • d (R.outerWeight t - R.coreWeight t)
  exact map_smul _ _ _


variable (R S l₀ l₁ Γ) in
/-- The average velocity between a point of a strip and its outer end. -/
def radialSecant (r t : ℝ) : (ℝ × ℝ × ℝ) :=
  ∫ s in (0 : ℝ)..1, R.radialRate S l₀ l₁ Γ
    ((projIcc (0 : ℝ) 1 zero_le_one r : ℝ) + s * (1 - projIcc (0 : ℝ) 1 zero_le_one r)) t

omit [T2Space M] in
theorem continuous_radialSecant (hl : 0 < l₀ ∧ l₀ < l₁ ∧ l₁ < 1) (hΓ : Continuous Γ)
    (hlift : ∀ a, S.logTube (Γ a) = R.loop (stripHeight l₀ l₁ a.1) a.2) :
    Continuous ↿(R.radialSecant S l₀ l₁ Γ) := by
  have hcl : Continuous fun r : ℝ => (projIcc (0 : ℝ) 1 zero_le_one r : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  let f : ℝ × ℝ → ℝ → (ℝ × ℝ × ℝ) := fun p s => R.radialRate S l₀ l₁ Γ
    ((projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ) + s * (1 - projIcc (0 : ℝ) 1 zero_le_one p.1)) p.2
  have hc : Continuous fun q : (ℝ × ℝ) × ℝ =>
      ((projIcc (0 : ℝ) 1 zero_le_one q.1.1 : ℝ) + q.2 * (1 - projIcc (0 : ℝ) 1 zero_le_one q.1.1),
        q.1.2) := by
    have h1 : Continuous fun q : (ℝ × ℝ) × ℝ => (projIcc (0 : ℝ) 1 zero_le_one q.1.1 : ℝ) :=
      hcl.comp (continuous_fst.comp continuous_fst)
    exact (h1.add (continuous_snd.mul (continuous_const.sub h1))).prodMk
      (continuous_snd.comp continuous_fst)
  have hf : Continuous ↿f := by
    have := (R.continuous_radialRate hl hΓ hlift).comp' hc
    dsimp only at this
    exact this
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 1

omit [T2Space M] in
theorem radialRate_add_one {n₀ m₀ : ℤ}
    (hper : ∀ r t, Γ (r, t + 1) = Γ (r, t) + ((n₀ : ℝ), 2 * Real.pi * m₀, 0)) (r t : ℝ) :
    R.radialRate S l₀ l₁ Γ r (t + 1) = R.radialRate S l₀ l₁ Γ r t := by
  simp only [radialRate]
  rw [R.loop_add_one, hper, S.coordRead_add_lattice]

omit [T2Space M] in
theorem radialSecant_add_one {n₀ m₀ : ℤ}
    (hper : ∀ r t, Γ (r, t + 1) = Γ (r, t) + ((n₀ : ℝ), 2 * Real.pi * m₀, 0)) (r t : ℝ) :
    R.radialSecant S l₀ l₁ Γ r (t + 1) = R.radialSecant S l₀ l₁ Γ r t :=
  intervalIntegral.integral_congr fun _ _ => R.radialRate_add_one hper _ t

omit [T2Space M] in
theorem radialSecant_one (t : ℝ) :
    R.radialSecant S l₀ l₁ Γ 1 t = R.radialRate S l₀ l₁ Γ 1 t := by
  simp [radialSecant]

omit [T2Space M] in
theorem sub_eq_radialSecant (hl : 0 < l₀ ∧ l₀ < l₁ ∧ l₁ < 1) (hΓ : Continuous Γ)
    (hlift : ∀ a, S.logTube (Γ a) = R.loop (stripHeight l₀ l₁ a.1) a.2) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    Γ (1, t) - Γ (r, t) = (1 - r) • R.radialSecant S l₀ l₁ Γ r t := by
  simp only [radialSecant, projIcc_of_mem _ hr]
  have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, r + s * (1 - r) ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by nlinarith [hr.1, hr.2, hs.1], by nlinarith [hr.1, hr.2, hs.2]⟩
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => Γ (r + s * (1 - r), t))
      ((1 - r) • R.radialRate S l₀ l₁ Γ (r + s * (1 - r)) t) (Icc 0 1) s := fun s hs => by
    have h' := (R.hasDerivWithinAt_radialRate hl hΓ hlift t (hmaps s hs)).scomp s
      (((hasDerivAt_id s).mul_const (1 - r)).const_add r).hasDerivWithinAt hmaps
    simpa [Function.comp_def] using h'
  have hint : IntervalIntegrable
      (fun s => (1 - r) • R.radialRate S l₀ l₁ Γ (r + s * (1 - r)) t) MeasureTheory.volume 0 1 := by
    have hp : Continuous fun s : ℝ => (r + s * (1 - r), t) :=
      (continuous_const.add (continuous_id.mul continuous_const)).prodMk continuous_const
    have hc : Continuous fun s => R.radialRate S l₀ l₁ Γ (r + s * (1 - r)) t := by
      have := (R.continuous_radialRate hl hΓ hlift).comp' hp
      dsimp only at this
      exact this
    exact (hc.const_smul (1 - r)).intervalIntegrable 0 1
  have hsm := intervalIntegral.integral_smul (μ := MeasureTheory.volume) (a := 0) (b := 1)
    (1 - r) fun s => R.radialRate S l₀ l₁ Γ (r + s * (1 - r)) t
  rw [← hsm, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)) hint]
  simp

omit [T2Space M] in
/-- Where the secant to the outer end stands still horizontally, it rises. -/
theorem radialSecant_rise (hl : 0 < l₀ ∧ l₀ < l₁ ∧ l₁ < 1) (hΓ : Continuous Γ)
    (hlift : ∀ a, Γ a ∈ ShiftedTube.logDomain ∧
      S.logTube (Γ a) = R.loop (stripHeight l₀ l₁ a.1) a.2) {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    {s : Finset (Fin T'.numVertices)} (hs : s ∈ T'.complex.faces)
    (hκ : R.coreWeight t ∈ closedSimplex s) (ho : R.outerWeight t ∈ closedSimplex s)
    (hR : S.RisesAlong T' s (R.coreWeight t) (R.outerWeight t) l₁)
    (e1 : (R.radialSecant S l₀ l₁ Γ r t).1 = 0) (e2 : (R.radialSecant S l₀ l₁ Γ r t).2.1 = 0) :
    0 < (R.radialSecant S l₀ l₁ Γ r t).2.2 := by
  have hl₁ : l₁ ∈ Ioo (0 : ℝ) 1 := ⟨hl.1.trans hl.2.1, hl.2.2⟩
  have hH1 : stripHeight l₀ l₁ 1 = l₁ := by simp [stripHeight]
  have hlift1 : S.logTube (Γ (1, t)) = R.loop l₁ t := by
    rw [(hlift _).2]; simp only [hH1]
  rcases hr.2.eq_or_lt with rfl | hr1
  · rw [R.radialSecant_one] at e1 e2 ⊢
    have hpos : (0 : ℝ) < (l₁ - l₀) := sub_pos.2 hl.2.1
    set v := (l₁ - l₀)⁻¹ • R.radialRate S l₀ l₁ Γ 1 t with hvdef
    have hGv : v = S.coordRead (Γ (1, t)) (mfderivWithin 𝓘(ℝ, Fin T'.numVertices → ℝ) (𝓡 3)
        T'.extend (closedSimplex s) ((1 - l₁) • R.coreWeight t + l₁ • R.outerWeight t)
          (R.outerWeight t - R.coreWeight t)) := by
      rw [hvdef, radialRate, hH1, R.coordRead_scaleOff (Ioo_subset_Icc_self hl₁) hs hκ ho,
        smul_smul, smul_smul]
      have := (mul_pos hl₁.1 (sub_pos.2 hl₁.2)).ne'
      rw [show (l₁ - l₀)⁻¹ * ((l₁ - l₀) / (l₁ * (1 - l₁))) * (l₁ * (1 - l₁)) = 1 by
        rw [mul_assoc, div_mul_cancel₀ _ this, inv_mul_cancel₀ hpos.ne'], one_smul]
      rfl
    have hv : 0 < v.2.2 := hR.2 (Γ (1, t)) (hlift _).1 v hlift1
      (by rw [hGv]; exact S.mfderiv_coordRead _ _) (by simp [hvdef, e1]) (by simp [hvdef, e2])
    rw [hvdef, Prod.smul_snd, Prod.smul_snd, smul_eq_mul] at hv
    exact (mul_pos_iff_of_pos_left (inv_pos.2 hpos)).1 hv
  · have hμ : stripHeight l₀ l₁ r / l₁ ∈ Ico (0 : ℝ) 1 := by
      refine ⟨div_nonneg (stripHeight_mem_Ioo hl r).1.le hl₁.1.le, (div_lt_one hl₁.1).2 ?_⟩
      simp only [stripHeight, projIcc_of_mem _ hr]
      nlinarith
    have key := hR.1 _ hμ (Γ (1, t)) (hlift _).1 (Γ (r, t)) (hlift _).1 hlift1
      (by rw [(hlift (r, t)).2, div_mul_cancel₀ _ hl₁.1.ne']; rfl)
    have hFr := R.sub_eq_radialSecant hl hΓ (fun a => (hlift a).2) hr t
    have a1 : (Γ (1, t)).1 = (Γ (r, t)).1 := sub_eq_zero.1 (by
      rw [← Prod.fst_sub, hFr, Prod.smul_fst, e1, smul_zero])
    have a2 : (Γ (1, t)).2.1 = (Γ (r, t)).2.1 := sub_eq_zero.1 (by
      rw [← Prod.fst_sub, ← Prod.snd_sub, hFr, Prod.smul_snd, Prod.smul_fst, e2, smul_zero])
    have a3 := key a1 a2
    have e3 : (Γ (1, t)).2.2 - (Γ (r, t)).2.2 = (1 - r) * (R.radialSecant S l₀ l₁ Γ r t).2.2 := by
      rw [← Prod.snd_sub, ← Prod.snd_sub, hFr]; rfl
    exact (mul_pos_iff_of_pos_left (sub_pos.2 hr1)).1 (by linarith)

omit [T2Space M] in
/-- The secants to the outer end miss the negative of the outward vector. -/
theorem segment_radialSecant_ne_zero (hl : 0 < l₀ ∧ l₀ < l₁ ∧ l₁ < 1) (hΓ : Continuous Γ)
    (hlift : ∀ a, Γ a ∈ ShiftedTube.logDomain ∧
      S.logTube (Γ a) = R.loop (stripHeight l₀ l₁ a.1) a.2)
    (hface : ∀ t, ∃ s ∈ T'.complex.faces, R.coreWeight t ∈ closedSimplex s ∧
      R.outerWeight t ∈ closedSimplex s ∧
      S.RisesAlong T' s (R.coreWeight t) (R.outerWeight t) l₁)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (t : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (1 - u) • R.radialSecant S l₀ l₁ Γ r t + u • ((0, 0, 1) : ℝ × ℝ × ℝ) ≠ 0 := by
  obtain ⟨s, hs, hκ, ho, hR⟩ := hface t
  intro he
  rcases hu.2.eq_or_lt with rfl | hu1
  · simp [Prod.ext_iff] at he
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_zero, Prod.snd_zero, smul_eq_mul, mul_zero, add_zero, mul_one] at he
  have hu' := (sub_pos.2 hu1).ne'
  have := R.radialSecant_rise hl hΓ hlift hr hs hκ ho hR
    ((mul_eq_zero.1 he.1).resolve_left hu') ((mul_eq_zero.1 he.2.1).resolve_left hu')
  nlinarith [he.2.2, mul_pos (sub_pos.2 hu1) this, hu.1]

omit [T2Space M] in
/-- A lift of a strip takes equal values only at equal times. -/
theorem eq_of_lift_eq (hl : 0 < l₀ ∧ l₀ < l₁ ∧ l₁ < 1)
    (hlift : ∀ a, S.logTube (Γ a) = R.loop (stripHeight l₀ l₁ a.1) a.2)
    {n₀ m₀ : ℤ} (hper : ∀ r t, Γ (r, t + 1) = Γ (r, t) + ((n₀ : ℝ), 2 * Real.pi * m₀, 0))
    (hka : (((n₀ : ℝ), 2 * Real.pi * m₀) : ℝ × ℝ) ≠ 0) {r r' : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hr' : r' ∈ Icc (0 : ℝ) 1) {t t' : ℝ} (e : Γ (r, t) = Γ (r', t')) : t = t' := by
  have hH := stripHeight_mem_Ioo hl
  have h01 := hl.2.1
  set k : (ℝ × ℝ × ℝ) := ((n₀ : ℝ), 2 * Real.pi * m₀, 0) with hkdef
  have el : R.loop (stripHeight l₀ l₁ r) t = R.loop (stripHeight l₀ l₁ r') t' := by
    rw [← hlift (r, t), ← hlift (r', t'), e]
  have eh : stripHeight l₀ l₁ r = stripHeight l₀ l₁ r' := by
    rw [← R.offWeight_loop (Ioo_subset_Icc_self (hH r)) t, el,
      R.offWeight_loop (Ioo_subset_Icc_self (hH r')) t']
  have er : r = r' := by
    simp only [stripHeight, projIcc_of_mem _ hr, projIcc_of_mem _ hr', add_right_inj,
      mul_eq_mul_right_iff, (sub_pos.2 h01).ne', or_false] at eh
    exact eh
  subst er
  have ec := R.homeo_symm_loop (Ioo_subset_Icc_self (hH r)) t
  rw [el, R.homeo_symm_loop (Ioo_subset_Icc_self (hH r)) t'] at ec
  have hw : (R.coreWeight t, R.outerWeight t) = (R.coreWeight t', R.outerWeight t') := by
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
    all_goals
      have := congrFun ec v
      by_cases hv : F v ⊆ C
      · simp [curve, R.outerWeight_core _ v hv] at this ⊢
        try linarith [this.resolve_right (sub_ne_zero.2 (hH r).2.ne')]
      · simp [curve, R.coreWeight_off _ v hv] at this ⊢
        try linarith [this.resolve_right (hH r).1.ne']
  have hfr : Int.fract t = Int.fract t' := R.injOn
    ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ ⟨Int.fract_nonneg t', Int.fract_lt_one t'⟩ (by
      have e₁ : ∀ u, (R.coreWeight (Int.fract u), R.outerWeight (Int.fract u)) =
          (R.coreWeight u, R.outerWeight u) := fun u => by
        have h₁ := R.periodic_coreWeight.sub_int_mul_eq (x := u) ⌊u⌋
        have h₂ := R.periodic_outerWeight.sub_int_mul_eq (x := u) ⌊u⌋
        rw [mul_one] at h₁ h₂
        exact Prod.ext h₁ h₂
      exact (e₁ t).trans (hw.trans (e₁ t').symm))
  obtain ⟨j, hj⟩ := Int.fract_eq_fract.1 hfr
  have hlin : ∀ u : ℝ, Γ (r, u + j) = Γ (r, u) + (j : ℝ) • k := fun u => by
    have hp : Function.Periodic (fun u => Γ (r, u) - u • k) 1 := fun u => by
      simp only [hper, add_smul, one_smul, hkdef]; abel
    have := hp.int_mul j u
    simp only [mul_one, add_smul] at this
    rw [sub_eq_sub_iff_add_eq_add] at this
    exact add_right_cancel (b := u • k) (this.trans (by abel))
  have hj0 : (j : ℝ) • k = 0 := by
    have ht : t = t' + j := by linarith
    rw [ht, hlin] at e
    exact add_eq_left.1 e
  rcases smul_eq_zero.1 hj0 with hj1 | hk0
  · linarith
  · exact absurd ((by simpa [hkdef, Prod.ext_iff] using hk0)) hka

omit [T2Space M] in
theorem continuous_coordField_const {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) {Γ : ℝ → (ℝ × ℝ × ℝ)}
    (hΓ : Continuous Γ) (hlift : ∀ t, S.logTube (Γ t) = R.loop l t)
    {W : (Fin T'.numVertices → ℝ) → Fin T'.numVertices → ℝ} (hW : T'.IsParallel W)
    (hWc : Continuous W) : Continuous (R.coordField S l Γ W) :=
  R.continuous_coordField S (l := fun _ => l) continuous_const (fun _ => hl) continuous_id hΓ
    hlift hW hWc


omit [T2Space M] in
/-- Deep in the collar the half turn through the share field is the horizontal half turn. -/
theorem exists_halfTurn (h : T.IsFlagSubdivision T' F) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 3))
    (hcore : ∀ t, T'.extend (R.coreWeight t) ∈ S.core) {l₀ l₁ : ℝ}
    (hl : 0 < l₀ ∧ l₀ < l₁ ∧ l₁ < 1)
    (hrise : ∀ s ∈ T'.complex.faces, ∀ κ ∈ closedSimplex s, T'.extend κ ∈ S.core →
      (∀ v ∈ Finset.univ.filter (fun v => ¬F v ⊆ C), κ v = 0) → ∀ o ∈ closedSimplex s,
      (∀ v ∉ Finset.univ.filter (fun v => ¬F v ⊆ C), o v = 0) →
        ∀ l ∈ Ioc 0 l₁, S.RisesAlong T' s κ o l)
    (Γ : ℝ × ℝ → (ℝ × ℝ × ℝ)) (hΓ : Continuous Γ)
    (hlift : ∀ a, Γ a ∈ ShiftedTube.logDomain ∧
      S.logTube (Γ a) = R.loop (stripHeight l₀ l₁ a.1) a.2)
    {n₀ m₀ : ℤ} (hper : ∀ r t, Γ (r, t + 1) = Γ (r, t) + ((n₀ : ℝ), 2 * Real.pi * m₀, 0))
    (hk : n₀ ≠ 0 ∨ m₀ ≠ 0) (hdepth : ∀ t t', (Γ (0, t')).2.2 < (Γ (1, t)).2.2) :
    ∃ c : ℝ, 0 < c ∧ ∃ G G' m : LoopOffZero (ℝ × ℝ × ℝ),
      (∀ t, G.1 t = c • R.coordField S l₁ (fun u => Γ (1, u))
        (scaleOff (Finset.univ.filter fun v => ¬F v ⊆ C)) t) ∧ (∀ t, G'.1 t = -G.1 t) ∧
      (∀ t, m.1 t = R.coordField S l₁ (fun u => Γ (1, u)) (shareField R.lower R.side) t) ∧
      ∀ {e e' B : LoopOffZero (ℝ × ℝ × ℝ)} {b : ℝ × ℝ}, b ≠ 0 → (∀ t, e.1 t = (0, 0, 1)) →
        (∀ t, e'.1 t = (0, 0, -1)) → (∀ t, B.1 t = (b.1, b.2, 0)) →
        ∃ h₁ h₂ h₃ h₄ h₅ h₆,
          (((Path.Homotopic.Quotient.mk (segmentPath e G h₁)).trans
            ((Path.Homotopic.Quotient.mk (segmentPath G m h₂)).trans
              (Path.Homotopic.Quotient.mk (segmentPath m G' h₃)))).trans
            (Path.Homotopic.Quotient.mk (segmentPath G' e' h₄))) =
          (Path.Homotopic.Quotient.mk (segmentPath e B h₅)).trans
            (Path.Homotopic.Quotient.mk (segmentPath B e' h₆)) := by
  obtain ⟨h0, h01, h1⟩ := hl
  have hl₁ : l₁ ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans h01, h1⟩
  set ka : ℝ × ℝ := ((n₀ : ℝ), 2 * Real.pi * m₀)
  have hka : ka ≠ 0 := fun e => by
    have hpi := Real.pi_ne_zero
    simp [ka, Prod.ext_iff, hpi] at e
    omega
  have hH1 : stripHeight l₀ l₁ 1 = l₁ := by simp [stripHeight]
  have hlift1 : ∀ t, S.logTube (Γ (1, t)) = R.loop l₁ t := fun t => by
    rw [(hlift _).2]; simp only [hH1]
  have hΓ1 : Continuous fun t => Γ (1, t) := hΓ.comp (by fun_prop)
  have hscale := R.continuous_coordField_const (S := S) (Ioo_subset_Icc_self hl₁) hΓ1 hlift1
    (isParallel_scaleOff (Finset.univ.filter fun v => ¬F v ⊆ C)) (continuous_scaleOff _)
  have hshare : Continuous (R.coordField S l₁ (fun u => Γ (1, u)) (shareField R.lower R.side)) :=
    R.continuous_coordField_const (Ioo_subset_Icc_self hl₁) hΓ1 hlift1
      (isParallel_shareField R.disjoint_lower_side) (continuous_shareField _ _)
  obtain ⟨φ, B', hφc, hφp, hφG, hφm, c₀, hc₀, h₀', hh₀, hsec⟩ :=
    R.exists_covector h hδ hl₁ hΓ1 hlift1 (n₀ := n₀) (m₀ := m₀) (fun t => hper 1 t) hscale hshare
  have hface : ∀ t, ∃ s ∈ T'.complex.faces, R.coreWeight t ∈ closedSimplex s ∧
      R.outerWeight t ∈ closedSimplex s ∧
      S.RisesAlong T' s (R.coreWeight t) (R.outerWeight t) l₁ := fun t => by
    obtain ⟨s, hs, hκ, ho⟩ := R.exists_face t
    exact ⟨s, hs, hκ, ho, hrise s hs _ hκ (hcore t)
      (fun v hv => R.coreWeight_off t v (by simpa using hv)) _ ho
      (fun v hv => R.outerWeight_core t v (by simpa using hv)) l₁ ⟨hl₁.1, le_rfl⟩⟩
  have hl' : 0 < l₀ ∧ l₀ < l₁ ∧ l₁ < 1 := ⟨h0, h01, h1⟩
  have hlift₂ : ∀ a, S.logTube (Γ a) = R.loop (stripHeight l₀ l₁ a.1) a.2 := fun a => (hlift a).2
  obtain ⟨Gm, hGmdef⟩ : ∃ G, G = R.radialSecant S l₀ l₁ Γ := ⟨_, rfl⟩
  have hGm : Continuous ↿Gm := hGmdef ▸ R.continuous_radialSecant hl' hΓ hlift₂
  have hGp : ∀ r t, Gm r (t + 1) = Gm r t := hGmdef ▸ R.radialSecant_add_one hper
  have hFG : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, Γ (1, t) - Γ (r, t) = (1 - r) • Gm r t :=
    hGmdef ▸ fun r hr => R.sub_eq_radialSecant hl' hΓ hlift₂ hr
  have hG1 : ∀ t, Gm 1 t = R.radialRate S l₀ l₁ Γ 1 t := hGmdef ▸ R.radialSecant_one
  have hGe : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • Gm r t + s • ((0, 0, 1) : ℝ × ℝ × ℝ) ≠ 0 :=
    hGmdef ▸ fun r hr t s hs => R.segment_radialSecant_ne_zero hl' hΓ hlift hface hr t hs
  set c : ℝ := (l₁ - l₀) / (l₁ * (1 - l₁))
  have hG1' : ∀ t, Gm 1 t = c • R.coordField S l₁ (fun u => Γ (1, u))
      (scaleOff (Finset.univ.filter fun v => ¬F v ⊆ C)) t := fun t => by
    rw [hG1, radialRate, coordField, hH1]
  have hG0 : ∀ t, Gm 1 t ≠ 0 := fun t e => by
    simpa [e] using hGe 1 (right_mem_Icc.2 zero_le_one) t 0 ⟨le_rfl, zero_le_one⟩
  have hGc : Continuous (Gm 1) :=
    hGm.comp' (Continuous.prodMk (continuous_const (y := (1 : ℝ))) continuous_id)
  let G : LoopOffZero (ℝ × ℝ × ℝ) := ⟨⟨Gm 1, hGc⟩, fun t => ⟨hGp 1 t, hG0 t⟩⟩
  let G' : LoopOffZero (ℝ × ℝ × ℝ) := ⟨⟨fun t => -Gm 1 t, hGc.neg⟩,
    fun t => ⟨congrArg Neg.neg (hGp 1 t), neg_ne_zero.2 (hG0 t)⟩⟩
  obtain ⟨M, hMdef⟩ : ∃ M, M = R.coordField S l₁ (fun u => Γ (1, u)) (shareField R.lower R.side) :=
    ⟨_, rfl⟩
  have hMc : Continuous M := hMdef ▸ hshare
  have hMp : ∀ t, M (t + 1) = M t := hMdef ▸ R.coordField_add_one S l₁ (fun u => hper 1 u) _
  rw [← hMdef] at hφm ⊢
  let m : LoopOffZero (ℝ × ℝ × ℝ) := ⟨⟨M, hMc⟩, fun t => ⟨hMp t, fun e => by
    have := hφm t
    rw [show M t = 0 from e, map_zero] at this
    exact lt_irrefl _ this⟩⟩
  refine ⟨c, div_pos (sub_pos.2 h01) (mul_pos hl₁.1 (sub_pos.2 hl₁.2)), G, G', m, hG1',
    fun _ => rfl, fun _ => rfl, ?_⟩
  intro e e' B b hb he he' hB
  exact halfTurn_eq_horizontalTurn (k := ka) hka (fun r t => Γ ((projIcc (0 : ℝ) 1 zero_le_one r :
      ℝ), t)) (hΓ.comp (((continuous_subtype_val.comp continuous_projIcc).comp
      continuous_fst).prodMk continuous_snd))
    (fun r t => hper _ t) (fun r hr r' hr' t t' he'' => R.eq_of_lift_eq hl' hlift₂ hper hka hr hr'
      (by simpa [projIcc_of_mem _ hr, projIcc_of_mem _ hr'] using he''))
    (fun t t' => by simpa using hdepth t t') Gm hGm hGp
    (fun r hr t => by simpa [projIcc_of_mem _ hr] using hFG r hr t) hGe hφc hφp
    (fun t => by rw [hG1', map_smul, hφG, smul_zero]) hh₀ hc₀
    (fun t x hx => by simpa using hsec t x hx) (fun _ => rfl) (fun _ => rfl) hφm hb he he' hB

end SmoothTriangulation.RibbonCycle

end Canon

end
