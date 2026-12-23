/-
Linking transports through the box of a crossing.
-/
import Canon.Lemmas.FundamentalGroup.CocycleTransport
import Canon.Lemmas.Skein.LinkingSign.CrossGlue
import Canon.Lemmas.Skein.LinkingSign.CrossShell
import Canon.Lemmas.Skein.LinkingSign.Local

/-!
# Linking transports through the box of a crossing

Let `φ` be an oriented coordinate ball of an oriented three-manifold `M` and let `b` and `b'` be
two families of bands whose centre lines agree off the image of the box of half-side `5/2`,
while inside the image of the open cube of half-side `3` the centre lines of `b'` are the image
of a model set `K'` which, in the shell between the box and the cube, is the flat cross along
the first two axes.  The three links of a skein triple are related in this way, in every
direction, with `K'` the cores of the standard crossing or of one of its smoothings.

`Skein.IsOrientedBall.exists_isLinkingTransport_implant` turns a linking transport of `b`,
given as a cocycle `Φ` on the paths off the centre lines of `b`, into a linking transport of
`b'`, a cocycle `Ψ` on the paths off the centre lines of `b'`, which agrees with `Φ` on the
paths off the centre lines and the image of the box and which is, up to a gauge, a given model
cocycle of `K'` on the paths of the cube; on the loops of the cube it is the model cocycle.
The model cocycle has to take the value `-1` on the meridians of the four stubs of the flat
cross.

The proof puts together: the shell carries no transport beyond its four meridians
(`Skein.CrossShell.exists_eq_trivial_gauge`), the implant of a model cocycle
(`Skein.IsOrientedBall.exists_isCocycleOn_implant`), the value `-1` of a linking transport on
the meridians of the stubs, read in the charts `Skein.CrossShell.stubChart` around the stubs
(`Skein.IsLinkingTransport.toFun_eq_neg_one_of_isOpenEmbedding`), and the local nature of the
linking condition (`Skein.IsLinkingTransport.of_eqOn`).
-/

open Set Topology
open scoped Manifold ContDiff

namespace Skein

namespace CrossShell

open Skein.KauffmanSphere (E3 axis crossBox)

/-- The directions of the axes are unit vectors. -/
theorem axis_mul_self_add (d : Fin 4) :
    (axis d).1 * (axis d).1 + (axis d).2 * (axis d).2 = 1 := by
  rcases axis_cases d with h | h | h | h <;> rw [h] <;> norm_num

/-- The chart of `ℝ³` around the half-axis of direction `axis d`: the point `(t, w)` of `ℝ × ℂ`
goes to the point at the distance `m + t` along the half-axis, displaced by `ρ re w` to the
left of the half-axis in the plane `z = 0` and by `ρ im w` upwards.  The half-axis is `w = 0`
and the circles `stubCircle m ρ d` are the unit circle of the plane `t = 0`. -/
noncomputable def stubChart (m ρ : ℝ) (hρ : ρ ≠ 0) (d : Fin 4) : ℝ × ℂ ≃ₜ E3 where
  toFun q := !₂[(m + q.1) * (axis d).1 - ρ * q.2.re * (axis d).2,
    (m + q.1) * (axis d).2 + ρ * q.2.re * (axis d).1, ρ * q.2.im]
  invFun p := (p 0 * (axis d).1 + p 1 * (axis d).2 - m,
    (((p 1 * (axis d).1 - p 0 * (axis d).2) / ρ : ℝ) : ℂ) + ((p 2 / ρ : ℝ) : ℂ) * Complex.I)
  left_inv q := by
    have ha := axis_mul_self_add d
    generalize axis d = a at ha ⊢
    obtain ⟨a₁, a₂⟩ := a
    refine Prod.ext ?_ (Complex.ext ?_ ?_)
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (m + q.1) * ha
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re,
        Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_self, add_zero]
      rw [div_eq_iff hρ]
      linear_combination (ρ * q.2.re) * ha
    · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      exact mul_div_cancel_left₀ _ hρ
  right_inv p := by
    have ha := axis_mul_self_add d
    generalize axis d = a at ha ⊢
    obtain ⟨a₁, a₂⟩ := a
    ext k
    fin_cases k
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Complex.add_re,
        Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_self, add_zero]
      field_simp
      linear_combination (p 0) * ha
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.add_re,
        Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_self, add_zero]
      field_simp
      linear_combination (p 1) * ha
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      exact mul_div_cancel₀ _ hρ
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The points of the chart around a half-axis. -/
theorem stubChart_apply (m ρ : ℝ) (hρ : ρ ≠ 0) (d : Fin 4) (q : ℝ × ℂ) :
    stubChart m ρ hρ d q = !₂[(m + q.1) * (axis d).1 - ρ * q.2.re * (axis d).2,
      (m + q.1) * (axis d).2 + ρ * q.2.re * (axis d).1, ρ * q.2.im] :=
  rfl

/-- In the chart around a half-axis the circle `stubCircle m ρ d` is the unit circle of the
plane `t = 0`. -/
theorem stubChart_circle (m ρ : ℝ) (hρ : ρ ≠ 0) (d : Fin 4) (t : ℝ) :
    stubChart m ρ hρ d (0, Complex.exp (2 * Real.pi * t * Complex.I)) = stubCircle m ρ d t := by
  have e : (2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I) =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [stubChart_apply, stubCircle, e, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    add_zero]

/-- A point of the region lies outside the box of the crossing. -/
theorem notMem_crossBox_of_mem_crossRegion {r : ℝ} {p : E3}
    (hp : p ∈ crossRegion (5 / 2) (5 / 2) r) : p ∉ crossBox := by
  intro hbox
  rcases hp.2.1 with h | h | h
  · exact absurd (hbox 0) (not_le.2 h)
  · exact absurd (hbox 1) (not_le.2 h)
  · exact absurd (hbox 2) (not_le.2 h)

/-- The part `|t| < 1/4`, `‖w‖ < 3/2` of the chart around a half-axis with the centre `11/4`
and the radius `3/2` lies in the open cube of half-side `3`, outside the box of the crossing. -/
theorem stubChart_mem_cube {q : ℝ × ℂ} (ht : |q.1| < 1 / 4) (hw : ‖q.2‖ < 3 / 2) (d : Fin 4) :
    (∀ k, |stubChart ((5 / 2 + 3) / 2) ((0 + 3) / 2) (by norm_num) d q k| < 3) ∧
      stubChart ((5 / 2 + 3) / 2) ((0 + 3) / 2) (by norm_num) d q ∉ crossBox := by
  have hre : |q.2.re| < 3 / 2 := (Complex.abs_re_le_norm _).trans_lt hw
  have him : |q.2.im| < 3 / 2 := (Complex.abs_im_le_norm _).trans_lt hw
  have ht' := abs_lt.1 ht
  have hre' := abs_lt.1 hre
  have him' := abs_lt.1 him
  have hA : |(5 / 2 + 3) / 2 + q.1| < 3 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hA' : 5 / 2 < |(5 / 2 + 3) / 2 + q.1| := by
    rw [abs_of_pos (by linarith)]
    linarith
  have hB : |(0 + 3) / 2 * q.2.re| < 3 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hZ : |(0 + 3) / 2 * q.2.im| < 3 := abs_lt.2 ⟨by linarith, by linarith⟩
  rw [stubChart_apply]
  generalize (5 / 2 + 3) / 2 + q.1 = A at hA hA' ⊢
  generalize (0 + 3) / 2 * q.2.re = B at hB ⊢
  generalize (0 + 3) / 2 * q.2.im = Z at hZ ⊢
  rcases axis_cases d with hd | hd | hd | hd <;> rw [hd]
  · refine ⟨fun k => ?_, fun hbox => absurd (hbox 0) (not_le.2 ?_)⟩
    · fin_cases k
      · simpa using hA
      · simpa using hB
      · simpa using hZ
    · simpa using hA'
  · refine ⟨fun k => ?_, fun hbox => absurd (hbox 1) (not_le.2 ?_)⟩
    · fin_cases k
      · simpa using hB
      · simpa using hA
      · simpa using hZ
    · simpa using hA'
  · refine ⟨fun k => ?_, fun hbox => absurd (hbox 0) (not_le.2 ?_)⟩
    · fin_cases k
      · simpa using hA
      · simpa using hB
      · simpa using hZ
    · simpa using hA'
  · refine ⟨fun k => ?_, fun hbox => absurd (hbox 1) (not_le.2 ?_)⟩
    · fin_cases k
      · simpa using hB
      · simpa using hA
      · simpa using hZ
    · simpa using hA'

/-- In the part `|t| < 1/4`, `‖w‖ < 3/2` of the chart around a half-axis with the centre `11/4`
and the radius `3/2`, the region around the box without the flat cross is the complement of
the axis `w = 0`. -/
theorem stubChart_mem_crossRegion_iff {q : ℝ × ℂ} (ht : |q.1| < 1 / 4) (hw : ‖q.2‖ < 3 / 2)
    (d : Fin 4) :
    stubChart ((5 / 2 + 3) / 2) ((0 + 3) / 2) (by norm_num) d q ∈
      crossRegion (5 / 2) (5 / 2) 0 ↔ q.2 ≠ 0 := by
  have hre : |q.2.re| < 3 / 2 := (Complex.abs_re_le_norm _).trans_lt hw
  have him : |q.2.im| < 3 / 2 := (Complex.abs_im_le_norm _).trans_lt hw
  have ht' := abs_lt.1 ht
  have hre' := abs_lt.1 hre
  have him' := abs_lt.1 him
  constructor
  · intro hmem h0
    refine hmem.2.2 ?_
    rw [stubChart_apply, h0]
    rcases axis_cases d with hd | hd | hd | hd <;> rw [hd] <;> simp
  · intro h0
    rw [stubChart_apply]
    refine frame_mem_crossRegion le_rfl (by norm_num) (by linarith) (by linarith)
      (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
      (fun hZ => ?_) d
    have him0 : q.2.im = 0 := by
      rcases mul_eq_zero.1 hZ with h | h
      · norm_num at h
      · exact h
    have hre0 : q.2.re ≠ 0 := fun h => h0 (Complex.ext h him0)
    exact abs_pos.2 (mul_ne_zero (by norm_num) hre0)

/-- A normed space is squeezed radially into a ball by an open embedding. -/
private theorem exists_isOpenEmbedding_ball {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r : ℝ} (hr : 0 < r) :
    ∃ S : V → V, IsOpenEmbedding S ∧
      (∀ v, S v = (r * (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹) • v) ∧ ∀ v, ‖S v‖ < r := by
  let e : V ≃ₜ Metric.ball (0 : V) 1 := Homeomorph.unitBall
  refine ⟨fun v => r • (e v : V), ?_, fun v => ?_, fun v => ?_⟩
  · exact (Homeomorph.smulOfNeZero r hr.ne').isOpenEmbedding.comp
      (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding)
  · rw [mul_smul]
    rfl
  · show ‖r • (e v : V)‖ < r
    have h : ‖(e v : V)‖ < 1 := mem_ball_zero_iff.1 (e v).2
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith [mul_pos hr (sub_pos.2 h)]

/-- An open embedding of `ℝ × ℂ` into its part `|t| < 1/4`, `‖w‖ < 3/2` which keeps the axis
`w = 0` and fixes the unit circle of the plane `t = 0`. -/
private theorem exists_isOpenEmbedding_squeeze :
    ∃ S : ℝ × ℂ → ℝ × ℂ, IsOpenEmbedding S ∧
      (∀ q, |(S q).1| < 1 / 4 ∧ ‖(S q).2‖ < 3 / 2) ∧ (∀ q, (S q).2 = 0 ↔ q.2 = 0) ∧
      ∀ t : ℝ, S (0, Complex.exp (2 * Real.pi * t * Complex.I)) =
        (0, Complex.exp (2 * Real.pi * t * Complex.I)) := by
  obtain ⟨f, hf, hf', hfr⟩ := exists_isOpenEmbedding_ball (V := ℝ) (r := 1 / 4) (by norm_num)
  obtain ⟨g, hg, hg', hgr⟩ :=
    exists_isOpenEmbedding_ball (V := ℂ) (r := Real.sqrt 2) (by positivity)
  have h2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨Prod.map f g, hf.prodMap hg,
    fun q => ⟨(Real.norm_eq_abs _).symm.trans_lt (hfr q.1), (hgr q.2).trans h2⟩,
    fun q => ?_, fun t => ?_⟩
  · have h0 : g 0 = 0 := by rw [hg', smul_zero]
    exact ⟨fun h => hg.injective (h.trans h0.symm), fun h => (congrArg g h).trans h0⟩
  · have e : (2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I) =
        ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have hn : ‖Complex.exp (2 * Real.pi * t * Complex.I)‖ = 1 := by
      rw [e, Complex.norm_exp_ofReal_mul_I]
    generalize Complex.exp (2 * Real.pi * t * Complex.I) = w at hn ⊢
    have hc : Real.sqrt 2 * (Real.sqrt (1 + 1 ^ 2))⁻¹ = 1 := by
      rw [show (1 + 1 ^ 2 : ℝ) = 2 by norm_num]
      exact mul_inv_cancel₀ (by positivity)
    refine Prod.ext ?_ ?_
    · show f 0 = 0
      rw [hf', smul_zero]
    · show g w = w
      rw [hg', hn, hc, one_smul]

end CrossShell

open KauffmanSphere VanKampen CrossShell

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}

/-- **A linking transport through the box of a crossing.**  Let `φ` be an oriented coordinate
ball of an oriented Hausdorff three-manifold `M`, and `b`, `b'` two families of bands whose
centre lines agree off the image of the box of half-side `5/2`, every centre line of `b'`
leaving that image.  Let `K'` be a closed subset of `ℝ³` which is the flat cross along the first
two axes in the shell between the box and the open cube of half-side `3`, and suppose that
inside the image of the cube the centre lines of `b'` are the image of `K'`.  Let `Φ` be a
cocycle on the paths off the centre lines of `b` whose path transport is a linking transport of
`b`, and `μ` a cocycle with values `±1` on the paths of the cube off `K'` with the value `-1` on
the meridians `m d` of the four stubs of the cross.  Then there are a cocycle `Ψ` on the paths
off the centre lines of `b'` and a function `u` such that the path transport of `Ψ` is a linking
transport of `b'`, `Ψ` agrees with `Φ` on the paths which avoid the centre lines of `b` and the
image of the box, and `Ψ` takes the value `u a * μ p * u c` on the image of every path `p` from
`a` to `c` of the cube off `K'`; on the image of a loop it takes the value of `μ`. -/
theorem IsOrientedBall.exists_isLinkingTransport_implant [T2Space M]
    (hE : Module.finrank ℝ E = 3) {o : Manifold.Orientation I M} {φ : E3 → M}
    (hφ : IsOrientedBall o φ) (hb : IsBandFamily I b) (hb' : IsBandFamily I b') {K' : Set E3}
    (hK' : IsClosed K')
    (hR' : ({q : E3 | ∀ k, |q k| < 3} \ crossBox) \ K' = crossRegion (5 / 2) (5 / 2) 0)
    (hcore' : ∀ q : E3, (∀ k, |q k| < 3) → (φ q ∈ coreSet b' ↔ q ∈ K'))
    (hout : ∀ x, x ∉ φ '' crossBox → (x ∈ coreSet b ↔ x ∈ coreSet b'))
    (hmeet : ∀ j, ∃ s, b' j (s, 0) ∉ φ '' crossBox)
    {Φ : ∀ a c : M, Path a c → ℤˣ} (hΦ : IsCocycleOn (coreSet b)ᶜ Φ)
    (hlink : IsLinkingTransport b hΦ.toPathTransport)
    {μ : ∀ a c : E3, Path a c → ℤˣ} (hμ : IsCocycleOn ({q : E3 | ∀ k, |q k| < 3} \ K') μ)
    {x : Fin 4 → E3} (m : ∀ d, Path (x d) (x d))
    (hm : ∀ d (t : unitInterval), m d t = stubCircle ((5 / 2 + 3) / 2) ((0 + 3) / 2) d t)
    (hμm : ∀ d, μ _ _ (m d) = -1) :
    ∃ (Ψ : ∀ a c : M, Path a c → ℤˣ) (hΨ : IsCocycleOn (coreSet b')ᶜ Ψ) (u : E3 → ℤˣ),
      IsLinkingTransport b' hΨ.toPathTransport ∧
      (∀ {a c : M} (p : Path a c), (∀ t, p t ∉ coreSet b ∧ p t ∉ φ '' crossBox) →
        Ψ _ _ p = Φ _ _ p) ∧
      (∀ {a c : E3} (p : Path a c), (∀ t, p t ∈ {q : E3 | ∀ k, |q k| < 3} \ K') →
        Ψ _ _ (p.map hφ.1.continuous) = u a * μ _ _ p * u c) ∧
      ∀ {a : E3} (p : Path a a), (∀ t, p t ∈ {q : E3 | ∀ k, |q k| < 3} \ K') →
        Ψ _ _ (p.map hφ.1.continuous) = μ _ _ p := by
  classical
  have hr : (0 : ℝ) ≤ 0 := le_rfl
  have hrc : (0 : ℝ) < 5 / 2 := by norm_num
  have hc : (5 / 2 : ℝ) < 3 := by norm_num
  have hOball : {q : E3 | ∀ k, |q k| < 3} ⊆ standardBall := fun q hq k => (hq k).le
  have hBball : crossBox ⊆ standardBall := fun q hq k => le_trans (hq k) (by norm_num)
  have hcirc : ∀ d (t : ℝ), stubCircle ((5 / 2 + 3) / 2) ((0 + 3) / 2) d t ∈
      crossRegion (5 / 2) (5 / 2) 0 := fun d t => stubCircle_mem hr hrc hc d t
  -- in the shell the centre lines of `b` are the flat cross
  have hshell : ∀ q : E3, (∀ k, |q k| < 3) → q ∉ crossBox →
      (φ q ∈ coreSet b ↔ q ∉ crossRegion (5 / 2) (5 / 2) 0) := by
    intro q hq hqB
    have hφq : φ q ∉ φ '' crossBox := by
      rintro ⟨q', hq', hqq'⟩
      exact hqB (hφ.2.2 (hBball hq') (hOball hq) hqq' ▸ hq')
    rw [hout _ hφq, hcore' q hq, ← hR']
    exact ⟨fun h hmem => hmem.2 h, fun h => by_contra fun hK => h ⟨⟨hq, hqB⟩, hK⟩⟩
  -- the charts around the stubs, squeezed into the cube, are open embeddings
  obtain ⟨S, hS, hSmem, hS0, hS1⟩ := exists_isOpenEmbedding_squeeze
  have hemb : ∀ d, IsOpenEmbedding
      (φ ∘ stubChart ((5 / 2 + 3) / 2) ((0 + 3) / 2) (by norm_num) d ∘ S) := by
    intro d
    have hball : ∀ q, stubChart ((5 / 2 + 3) / 2) ((0 + 3) / 2) (by norm_num) d (S q) ∈
        standardBall := fun q => hOball (stubChart_mem_cube (hSmem q).1 (hSmem q).2 d).1
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hφ.1.continuous.comp ((Homeomorph.continuous _).comp hS.continuous)) ?_
      ((isLocalDiffeomorph_of_preserves hφ.1 hφ.2.1).isOpenMap.comp
        ((Homeomorph.isOpenMap _).comp hS.isOpenMap))
    intro q q' h
    exact hS.injective ((stubChart ((5 / 2 + 3) / 2) ((0 + 3) / 2) (by norm_num) d).injective
      (hφ.2.2 (hball q) (hball q') h))
  -- the given transport has the value `-1` on the meridians of the stubs
  have hΦm : ∀ d, Φ _ _ ((m d).map hφ.1.continuous) = -1 := by
    intro d
    have hcoreψ : ∀ q : ℝ × ℂ, q.1 ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) → ‖q.2‖ < 3 / 2 →
        ((φ ∘ stubChart ((5 / 2 + 3) / 2) ((0 + 3) / 2) (by norm_num) d ∘ S) q ∈ coreSet b ↔
          q.2 = 0) := by
      intro q _ _
      obtain ⟨hcube, hbox⟩ := stubChart_mem_cube (hSmem q).1 (hSmem q).2 d
      show φ (stubChart ((5 / 2 + 3) / 2) ((0 + 3) / 2) (by norm_num) d (S q)) ∈ coreSet b ↔ _
      rw [hshell _ hcube hbox,
        stubChart_mem_crossRegion_iff (hSmem q).1 (hSmem q).2 d, not_not, hS0]
    have hmem : ∀ t, ((m d).map hφ.1.continuous) t ∈ (coreSet b)ᶜ := by
      intro t
      show φ (m d t) ∉ coreSet b
      rw [hm d t, hshell _ (hcirc d t).1 (notMem_crossBox_of_mem_crossRegion (hcirc d t)),
        not_not]
      exact hcirc d t
    rw [← hΦ.toPathTransport_subtypeMk _ hmem]
    refine hlink.toFun_eq_neg_one_of_isOpenEmbedding o hE hb (hemb d)
      isOpen_Ioo (convex_Ioo _ _) (t₀ := 0) (by norm_num) (ρ := 3 / 2) (by norm_num) hcoreψ _
      fun s => ?_
    show φ (m d s) = φ (stubChart ((5 / 2 + 3) / 2) ((0 + 3) / 2) (by norm_num) d
      (S (0, Complex.exp (2 * Real.pi * s * Complex.I))))
    rw [hS1, stubChart_circle, hm d s]
  -- the shell carries no transport beyond its four meridians
  have hgen : ∀ Θ : ∀ a c : E3, Path a c → ℤˣ,
      IsCocycleOn (({q : E3 | ∀ k, |q k| < 3} \ crossBox) \ K') Θ → (∀ d, Θ _ _ (m d) = 1) →
      ∃ u : E3 → ℤˣ, ∀ {a c : E3} (p : Path a c),
        (∀ t, p t ∈ ({q : E3 | ∀ k, |q k| < 3} \ crossBox) \ K') → Θ _ _ p = u a * u c := by
    intro Θ hΘ h1
    rw [hR'] at hΘ ⊢
    have hmer : ∀ d, hΘ.toPathTransport.toFun (stubMeridian hr hrc hc (5 / 2) d) = 1 := by
      intro d
      rw [← h1 d]
      exact congr_of_forall_eq Θ _ _ fun t => (hm d t).symm
    obtain ⟨u, hu⟩ := exists_eq_trivial_gauge hr hrc hc (by norm_num) (by norm_num)
      hΘ.toPathTransport hmer
    refine ⟨fun q => if h : q ∈ crossRegion (5 / 2) (5 / 2) 0 then u ⟨q, h⟩ else 1,
      fun {a c} p hp => ?_⟩
    have ha : a ∈ crossRegion (5 / 2) (5 / 2) 0 := by simpa using hp 0
    have hc' : c ∈ crossRegion (5 / 2) (5 / 2) 0 := by simpa using hp 1
    rw [← hΘ.toPathTransport_subtypeMk p hp, hu, PathTransport.trivial_gauge_toFun,
      Int.units_inv_eq_self]
    show u ⟨a, _⟩ * u ⟨c, _⟩ =
      (if h : a ∈ crossRegion (5 / 2) (5 / 2) 0 then u ⟨a, h⟩ else 1) *
        (if h : c ∈ crossRegion (5 / 2) (5 / 2) 0 then u ⟨c, h⟩ else 1)
    rw [dif_pos ha, dif_pos hc']
  -- the implant
  obtain ⟨Ψ, u, hΨ, hΨU, hΨV, hΨl⟩ := hφ.exists_isCocycleOn_implant hK' hb.isClosed_coreSet
    hcore' hout (hΦ.mono (compl_subset_compl.2 subset_union_left)) hμ m
    (fun d t k => by rw [hm d t]; exact (hcirc d t).1 k) hgen
    fun d => (hΦm d).trans (hμm d).symm
  have hU : ∀ {a c : M} (p : Path a c), (∀ t, p t ∉ coreSet b ∧ p t ∉ φ '' crossBox) →
      Ψ _ _ p = Φ _ _ p := fun p hp =>
    hΨU p fun t h => h.elim (hp t).1 (hp t).2
  refine ⟨Ψ, hΨ, u, ?_, hU, hΨV, hΨl⟩
  -- the new transport is linking: it is the old one off the image of the box
  have hB : IsClosed (φ '' crossBox) :=
    (Bridge.isCompact_crossBox.image hφ.1.continuous).isClosed
  refine hlink.of_eqOn o hE hb hb' hB.isOpen_compl (fun x hx => hout x hx) hmeet
    fun p hp hp' hpV => ?_
  rw [hΨ.toPathTransport_subtypeMk, hΦ.toPathTransport_subtypeMk]
  exact hU p fun t => ⟨hp t, hpV t⟩

end Skein
