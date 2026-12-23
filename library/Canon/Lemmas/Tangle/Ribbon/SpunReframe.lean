/-
The framing of a turned cable is moved from the normal vector of its band to the horizontal
framing that turns with the cable.
-/
import Canon.Lemmas.Tangle.Ribbon.SpunCable

/-!
# The horizontal framing of a turned cable

Below a height, let a framed tangle consist of vertical strands and of a cable turned about a
vertical axis, framed by the normal vector of the band of the cable. Where the phase of the turn
is not stationary this normal vector has a vertical component. If the phase is stationary near
the bottom and near the top of the collar, the framing can be moved, by a fixed-end isotopy that
leaves the tangle and the framing above the collar alone, to the horizontal framing that turns
with the cable.

## Main results

* `FramedTangleB.exists_contDiff_cylinder_cutoff`: a smooth function on space that is `1` on a
  slab of a vertical cylinder and vanishes outside a larger one.
* `FramedTangleB.IsSpunCollar.exists_reframe`: the framed tangle with the horizontal framing on
  the collar, and its fixed-end isotopy with the given one.
-/

open Set
open scoped ContDiff

namespace FramedTangleB

open TangleB

variable {a c : ℕ}

/-- A smooth function on space with values in `[0, 1]` for a slab of the vertical cylinder about
the axis over `(x₀, 0)`: it is `1` at the points of the heights from `a₁` to `b₀` whose squared
distance from the axis is at most `r₀`, and it vanishes at the heights up to `a₀`, at the heights
from `b₁` on, and at the points whose squared distance from the axis is at least `r₁`. -/
theorem exists_contDiff_cylinder_cutoff (x₀ : ℝ) {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ} (ha : a₀ < a₁)
    (hb : b₀ < b₁) (hr : r₀ < r₁) :
    ∃ B : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ B ∧ (∀ p, B p ∈ Icc (0 : ℝ) 1) ∧
      (∀ p, p.2.2 ≤ a₀ → B p = 0) ∧ (∀ p, b₁ ≤ p.2.2 → B p = 0) ∧
      (∀ p, r₁ ≤ (p.1 - x₀) ^ 2 + p.2.1 ^ 2 → B p = 0) ∧
      ∀ p, a₁ ≤ p.2.2 → p.2.2 ≤ b₀ → (p.1 - x₀) ^ 2 + p.2.1 ^ 2 ≤ r₀ → B p = 1 := by
  have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.1 - x₀) ^ 2 + p.2.1 ^ 2 :=
    ((contDiff_fst.sub contDiff_const).pow 2).add ((contDiff_fst.comp contDiff_snd).pow 2)
  refine ⟨fun p => Real.smoothTransition ((p.2.2 - a₀) / (a₁ - a₀)) *
    (1 - Real.smoothTransition ((p.2.2 - b₀) / (b₁ - b₀))) *
    (1 - Real.smoothTransition (((p.1 - x₀) ^ 2 + p.2.1 ^ 2 - r₀) / (r₁ - r₀))),
    ?_, fun p => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p h1 h2 h3 => ?_⟩
  · exact ((Real.smoothTransition.contDiff.comp ((hz.sub contDiff_const).div_const _)).mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((hz.sub contDiff_const).div_const _)))).mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((hs.sub contDiff_const).div_const _)))
  · have u1 := Real.smoothTransition.nonneg ((p.2.2 - a₀) / (a₁ - a₀))
    have u2 := Real.smoothTransition.le_one ((p.2.2 - a₀) / (a₁ - a₀))
    have v1 := Real.smoothTransition.nonneg ((p.2.2 - b₀) / (b₁ - b₀))
    have v2 := Real.smoothTransition.le_one ((p.2.2 - b₀) / (b₁ - b₀))
    have w1 := Real.smoothTransition.nonneg (((p.1 - x₀) ^ 2 + p.2.1 ^ 2 - r₀) / (r₁ - r₀))
    have w2 := Real.smoothTransition.le_one (((p.1 - x₀) ^ 2 + p.2.1 ^ 2 - r₀) / (r₁ - r₀))
    have m1 : 0 ≤ Real.smoothTransition ((p.2.2 - a₀) / (a₁ - a₀)) *
        (1 - Real.smoothTransition ((p.2.2 - b₀) / (b₁ - b₀))) := mul_nonneg u1 (by linarith)
    have m2 : Real.smoothTransition ((p.2.2 - a₀) / (a₁ - a₀)) *
        (1 - Real.smoothTransition ((p.2.2 - b₀) / (b₁ - b₀))) ≤ 1 :=
      mul_le_one₀ u2 (by linarith) (by linarith)
    exact ⟨mul_nonneg m1 (by linarith), mul_le_one₀ m2 (by linarith) (by linarith)⟩
  · have e : Real.smoothTransition ((p.2.2 - a₀) / (a₁ - a₀)) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    simp only [e, zero_mul]
  · have e : Real.smoothTransition ((p.2.2 - b₀) / (b₁ - b₀)) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
    simp only [e, sub_self, mul_zero, zero_mul]
  · have e : Real.smoothTransition (((p.1 - x₀) ^ 2 + p.2.1 ^ 2 - r₀) / (r₁ - r₀)) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
    simp only [e, sub_self, mul_zero]
  · have e1 : Real.smoothTransition ((p.2.2 - a₀) / (a₁ - a₀)) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
    have e2 : Real.smoothTransition ((p.2.2 - b₀) / (b₁ - b₀)) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    have e3 : Real.smoothTransition (((p.1 - x₀) ^ 2 + p.2.1 ^ 2 - r₀) / (r₁ - r₀)) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    simp only [e1, e2, e3, sub_zero, mul_one]

/-- No vector of the segment from the normal vector of a helicoidal band to its horizontal part
is tangent to the helix: with `s = sin φ`, `c = cos φ` and `w = (x - A) φ'`, the vector
`(s, -c, (1 - u) w)` is not a multiple of `(-w s, w c, 1)`. -/
theorem band_segment_not_tangent {s c w u m : ℝ} (hsc : s ^ 2 + c ^ 2 = 1) (hu : u ≤ 1)
    (h1 : s = m * -(w * s)) (h2 : -c = m * (w * c)) (h3 : (1 - u) * w = m) : False := by
  have e1 : (1 + m * w) * s = 0 := by linarith
  have e2 : (1 + m * w) * c = 0 := by linarith
  have e3 : 1 + m * w = 0 := by
    have : (1 + m * w) * (s ^ 2 + c ^ 2) = 0 := by
      have : (1 + m * w) * (s ^ 2 + c ^ 2) = (1 + m * w) * s * s + (1 + m * w) * c * c := by ring
      rw [this, e1, e2]
      ring
    rwa [hsc, mul_one] at this
  have e4 : 1 + (1 - u) * w ^ 2 = 0 := by
    rw [← h3] at e3
    linarith
  nlinarith [sq_nonneg w, mul_nonneg (sub_nonneg.2 hu) (sq_nonneg w)]

/-- **The horizontal framing of a turned cable.** Below the height `ζ₁`, let the framed tangle
`T` consist of vertical strands and of a cable turned about a vertical axis by the phase `φ`,
framed by the normal vector of its band. If the phase vanishes up to a height `ε > 0` and is
constant from a height `ζ₀` on, and `ζ₀ < ζ₂ ≤ ζ₁`, then there is a framing of the same tangle,
fixed-end isotopic to the given one, that below `ζ₁` is the framing `(0, -1, 0)` on the vertical
strands and the horizontal framing of angle `φ` on the cable, and that agrees with the given
framing from the height `ζ₂` on. -/
theorem IsSpunCollar.exists_reframe {T : FramedTangleB a c} {Lc cable Rc : List (ℝ × Bool)}
    {x₀ R : ℝ} {φ : ℝ → ℝ} {ζ₁ : ℝ} (h : T.IsSpunCollar Lc cable Rc x₀ R φ ζ₁) (hR : 0 < R)
    (hφ : ContDiff ℝ ∞ φ) {ε ζ₀ ζ₂ : ℝ} (hε : 0 < ε) (h02 : ζ₀ < ζ₂) (h21 : ζ₂ ≤ ζ₁)
    (h1H : ζ₁ < T.height) (hφ0 : ∀ z ≤ ε, φ z = 0) {κ : ℝ} (hφ1 : ∀ z, ζ₀ ≤ z → φ z = κ) :
    ∃ T' : FramedTangleB a c, T'.toTangleB = T.toTangleB ∧ T.FixedEndIsotopic T' ∧
      (∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q.1.2.2 ≤ ζ₁ → (q ∈ T'.framing ↔
        q ∈ (⋃ b ∈ Lc ++ Rc, Curve.graphFrames ζ₁ (fun _ => (b.1, 0)) fun _ => 0) ∪
          ⋃ b ∈ cable, Curve.graphFrames ζ₁ (Curve.spunPath x₀ b.1 φ) φ)) ∧
      ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ζ₂ ≤ q.1.2.2 → (q ∈ T'.framing ↔ q ∈ T.framing) := by
  -- a radius that bounds the cable
  obtain ⟨ρ, hρ0, hρR, hρ⟩ : ∃ ρ, 0 ≤ ρ ∧ ρ < R ∧ ∀ q ∈ cable, |q.1 - x₀| ≤ ρ := by
    have key : ∀ l : List (ℝ × Bool), (∀ q ∈ l, |q.1 - x₀| < R) →
        ∃ ρ, 0 ≤ ρ ∧ ρ < R ∧ ∀ q ∈ l, |q.1 - x₀| ≤ ρ := by
      intro l
      induction l with
      | nil => exact fun _ => ⟨0, le_rfl, hR, fun q hq => absurd hq List.not_mem_nil⟩
      | cons q l ih =>
        intro hl
        obtain ⟨ρ, h0, h1, h2⟩ := ih fun q' hq' => hl q' (List.mem_cons_of_mem _ hq')
        refine ⟨max ρ |q.1 - x₀|, le_max_of_le_left h0, max_lt h1 (hl q List.mem_cons_self), ?_⟩
        intro q' hq'
        rcases List.mem_cons.1 hq' with rfl | hq'
        · exact le_max_right _ _
        · exact (h2 q' hq').trans (le_max_left _ _)
    exact key cable h.cable_mem
  obtain ⟨B, hB, hB01, hBlow, hBhigh, hBfar, hBone⟩ :=
    exists_contDiff_cylinder_cutoff x₀ (a₀ := ε / 4) (a₁ := ε / 2) (b₀ := ζ₀) (b₁ := ζ₂)
      (r₀ := ρ ^ 2) (r₁ := R ^ 2) (by linarith) h02 (by nlinarith)
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      C = fun p => (Real.sin (φ p.2.2), -Real.cos (φ p.2.2), (0 : ℝ)) := ⟨_, rfl⟩
  have hC : ContDiff ℝ ∞ C := by
    have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => φ p.2.2 := hφ.comp (contDiff_snd.comp contDiff_snd)
    rw [hCdef]
    exact (Real.contDiff_sin.comp hz).prodMk
      ((Real.contDiff_cos.comp hz).neg.prodMk contDiff_const)
  have hCap : ∀ p, C p = (Real.sin (φ p.2.2), -Real.cos (φ p.2.2), (0 : ℝ)) := fun p => by
    rw [hCdef]
  -- the phase is stationary up to `ε` and from `ζ₀` on
  have hdφ : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hd0 : ∀ z ≤ ε, deriv φ z = 0 := fun z hz => by
    have e := Curve.deriv_eq_of_eqOn_Icc (f := φ) (g := fun _ => (0 : ℝ)) (a := z - 1) (b := ε)
      (z := z) (by linarith) ⟨by linarith, hz⟩ (hdφ z) (differentiableAt_const _)
      fun x hx => hφ0 x hx.2
    rw [e, deriv_const]
  have hd1 : ∀ z, ζ₀ ≤ z → deriv φ z = 0 := fun z hz => by
    have e := Curve.deriv_eq_of_eqOn_Icc (f := φ) (g := fun _ => κ) (a := ζ₀) (b := z + 1)
      (z := z) (by linarith) ⟨hz, by linarith⟩ (hdφ z) (differentiableAt_const _)
      fun x hx => hφ1 x hx.1
    rw [e, deriv_const]
  -- the cutoff at the points of the vertical strands and of the cable
  have hline : ∀ b ∈ Lc ++ Rc, ∀ z : ℝ, B (b.1, 0, z) = 0 := fun b hb z => by
    refine hBfar _ ?_
    show R ^ 2 ≤ (b.1 - x₀) ^ 2 + (0 : ℝ) ^ 2
    rcases List.mem_append.1 hb with hb | hb
    · nlinarith [(h.left_mem b hb).2]
    · nlinarith [(h.right_mem b hb).1]
  have hcab : ∀ b ∈ cable, ∀ z : ℝ,
      (1 - B ((Curve.spunPath x₀ b.1 φ z).1, (Curve.spunPath x₀ b.1 φ z).2, z)) *
        ((b.1 - x₀) * deriv φ z) = 0 := fun b hb z => by
    rcases le_or_gt z ε with hz | hz
    · rw [hd0 z hz, mul_zero, mul_zero]
    rcases le_or_gt ζ₀ z with hz' | hz'
    · rw [hd1 z hz', mul_zero, mul_zero]
    have e : B ((Curve.spunPath x₀ b.1 φ z).1, (Curve.spunPath x₀ b.1 φ z).2, z) = 1 := by
      refine hBone _ (by show ε / 2 ≤ z; linarith) hz'.le ?_
      show (x₀ + (b.1 - x₀) * Real.cos (φ z) - x₀) ^ 2 + ((b.1 - x₀) * Real.sin (φ z)) ^ 2 ≤
        ρ ^ 2
      have e1 : (x₀ + (b.1 - x₀) * Real.cos (φ z) - x₀) ^ 2 +
          ((b.1 - x₀) * Real.sin (φ z)) ^ 2 = (b.1 - x₀) ^ 2 := by
        have := Real.sin_sq_add_cos_sq (φ z)
        linear_combination (b.1 - x₀) ^ 2 * this
      rw [e1, ← sq_abs (b.1 - x₀)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hρ b hb) 2
    rw [e, sub_self, zero_mul]
  -- the new framing vectors over the collar
  have htrans : ∀ p ν : ℝ × ℝ × ℝ,
      (p, ν) ∈ (⋃ b ∈ Lc ++ Rc, Curve.graphFrames ζ₁ (fun _ => (b.1, 0)) fun _ => 0) ∪
          ⋃ b ∈ cable, Curve.graphFrames ζ₁ (Curve.spunPath x₀ b.1 φ) φ ↔
        ∃ ν₀ : ℝ × ℝ × ℝ,
          (p, ν₀) ∈ (⋃ b ∈ Lc ++ Rc, Curve.graphFrames ζ₁ (fun _ => (b.1, 0)) fun _ => 0) ∪
            ⋃ b ∈ cable, Curve.bandFrames ζ₁ x₀ b.1 φ ∧
          ν = (1 - B p) • ν₀ + B p • C p := by
    intro p ν
    constructor
    · rintro (hq | hq)
      · obtain ⟨b, hb, z, hz, e⟩ := mem_iUnion₂.1 hq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        refine ⟨_, Or.inl (mem_iUnion₂.2 ⟨b, hb, z, hz, rfl⟩), ?_⟩
        rw [hline b hb z, sub_zero, one_smul, zero_smul, add_zero]
      · obtain ⟨b, hb, z, hz, e⟩ := mem_iUnion₂.1 hq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        refine ⟨(Real.sin (φ z), -Real.cos (φ z), (b.1 - x₀) * deriv φ z),
          Or.inr (mem_iUnion₂.2 ⟨b, hb, z, hz, rfl⟩), ?_⟩
        rw [hCap]
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero, hcab b hb z]
        refine Prod.ext ?_ (Prod.ext ?_ rfl)
        · show Real.sin (φ z) = _
          ring
        · show -Real.cos (φ z) = _
          ring
    · rintro ⟨ν₀, hq | hq, rfl⟩
      · obtain ⟨b, hb, z, hz, e⟩ := mem_iUnion₂.1 hq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        rw [hline b hb z, sub_zero, one_smul, zero_smul, add_zero]
        exact Or.inl (mem_iUnion₂.2 ⟨b, hb, z, hz, rfl⟩)
      · obtain ⟨b, hb, z, hz, e⟩ := mem_iUnion₂.1 hq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        refine Or.inr (mem_iUnion₂.2 ⟨b, hb, z, hz, ?_⟩)
        rw [hCap]
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero, hcab b hb z]
        refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
        · show _ = Real.sin (φ z)
          ring
        · show _ = -Real.cos (φ z)
          ring
  -- where the cutoff does not vanish, the segment of framing vectors is never tangent
  have key : ∀ p ν v : ℝ × ℝ × ℝ, (p, ν) ∈ T.framing → (p, v) ∈ T.toTangleB.orientedCarrier →
      B p ≠ 0 → ∀ u ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, (1 - u) • ν + u • C p ≠ r • v := by
    intro p ν v hν hv hBp u hu r heq
    have hz : p.2.2 ≤ ζ₁ := by
      by_contra hcon
      exact hBp (hBhigh p (by linarith))
    rcases (h.frame_iff (p, ν) hz).1 hν with hq | hq
    · obtain ⟨b, hb, z, -, e⟩ := mem_iUnion₂.1 hq
      obtain ⟨rfl, -⟩ := Prod.mk.inj e
      exact hBp (hline b hb z)
    obtain ⟨b, hb, z, -, e⟩ := mem_iUnion₂.1 hq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rcases (h.mem_iff (_, v) hz).1 hv with hq' | hq'
    · obtain ⟨b', hb', z', -, k, -, e'⟩ := mem_iUnion₂.1 hq'
      obtain ⟨e'', -⟩ := Prod.mk.inj e'
      rw [e''] at hBp
      exact hBp (hline b' hb' z')
    obtain ⟨b', hb', z', -, k, hk, e'⟩ := mem_iUnion₂.1 hq'
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e'
    have ez : z = z' := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e1
    subst ez
    have ex : (b.1 - x₀) * Real.cos (φ z) = (b'.1 - x₀) * Real.cos (φ z) := by
      have : x₀ + (b.1 - x₀) * Real.cos (φ z) = x₀ + (b'.1 - x₀) * Real.cos (φ z) :=
        congrArg (fun p : ℝ × ℝ × ℝ => p.1) e1
      linarith
    have ey : (b.1 - x₀) * Real.sin (φ z) = (b'.1 - x₀) * Real.sin (φ z) :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e1
    have hsc := Real.sin_sq_add_cos_sq (φ z)
    have eb : b'.1 - x₀ = b.1 - x₀ := by
      linear_combination (-(b'.1 - b.1)) * hsc - Real.cos (φ z) * ex - Real.sin (φ z) * ey
    rw [Curve.deriv_spunPath x₀ b'.1 (hdφ z), eb, hCap] at heq
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero, mul_one,
      Prod.mk.injEq] at heq
    obtain ⟨q1, q2, q3⟩ := heq
    refine band_segment_not_tangent (s := Real.sin (φ z)) (c := Real.cos (φ z))
      (w := (b.1 - x₀) * deriv φ z) (u := u) (m := r * (if b'.2 then -k else k)) hsc hu.2
      ?_ ?_ ?_
    · linear_combination q1
    · linear_combination q2
    · linear_combination q3
  obtain ⟨T', hT', hA, hCi, hiso⟩ := T.exists_reframe hB hC hB01
    (fun p hp => by
      rcases hp.2.2.2 with e | e
      · exact hBlow p (by rw [e]; linarith)
      · exact hBhigh p (by rw [e]; linarith))
    (fun i t ht hBp u hu r => key _ _ _ (Or.inl ⟨i, t, ht, rfl⟩)
      (Or.inl ⟨i, t, ht, 1, one_pos, by rw [one_smul]⟩) hBp u hu r)
    (fun j t hBp u hu r => key _ _ _ (Or.inr ⟨j, t, rfl⟩)
      (Or.inr ⟨j, t, 1, one_pos, by rw [one_smul]⟩) hBp u hu r)
  have earc : T'.arc = T.arc := congrArg TangleB.arc hT'
  have ecirc : T'.circle = T.circle := congrArg TangleB.circle hT'
  have hfr' : ∀ p ν : ℝ × ℝ × ℝ, (p, ν) ∈ T'.framing ↔
      ∃ ν₀ : ℝ × ℝ × ℝ, (p, ν₀) ∈ T.framing ∧ ν = (1 - B p) • ν₀ + B p • C p := by
    intro p ν
    constructor
    · rintro (⟨i, t, ht, e⟩ | ⟨j, t, e⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact ⟨T.arcFrame i t, Or.inl ⟨i, t, ht, by rw [earc]⟩, by rw [hA, earc]⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact ⟨T.circleFrame j t, Or.inr ⟨j, t, by rw [ecirc]⟩, by rw [hCi, ecirc]⟩
    · rintro ⟨ν₀, ⟨i, t, ht, e⟩ | ⟨j, t, e⟩, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact Or.inl ⟨i, t, ht, by rw [hA, earc]⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact Or.inr ⟨j, t, by rw [hCi, ecirc]⟩
  refine ⟨T', hT', hiso, ?_, ?_⟩
  · rintro ⟨p, ν⟩ hq
    rw [hfr', htrans]
    constructor
    · rintro ⟨ν₀, h0, rfl⟩
      exact ⟨ν₀, (h.frame_iff (p, ν₀) hq).1 h0, rfl⟩
    · rintro ⟨ν₀, h0, rfl⟩
      exact ⟨ν₀, (h.frame_iff (p, ν₀) hq).2 h0, rfl⟩
  · rintro ⟨p, ν⟩ hq
    have hB0 : B p = 0 := hBhigh p hq
    rw [hfr', hB0]
    constructor
    · rintro ⟨ν₀, h0, rfl⟩
      rwa [sub_zero, one_smul, zero_smul, add_zero]
    · intro h0
      exact ⟨ν, h0, by rw [sub_zero, one_smul, zero_smul, add_zero]⟩

end FramedTangleB
