/-
The surface dual to an axis with trace the circles of an angle.
-/
import Canon.Lemmas.Analysis.AxisCrossings
import Canon.Manifold3.Fibration.Proofs.TracedPart
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.AngleLabels
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LabellingOps
import Canon.Other.Proofs.Manifold.ThreeManifold.Irreducible

/-!
# The dual surface of an axis

A boundary torus has a smooth angle, pushed in from a neighbourhood, and its group translates a
line of a tree by `L` times the winding of the angle.  The middles of the edges of the line give
`L` circles on the torus, the labels of the line on either side of them, and so a surface dual to
the tree whose trace on the torus is parallel circles.  Two points of the trace joined by a path
of the surface that goes back into the torus have the same angle.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_traced_component`
-/

open Set Function Metric Topology
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk
open scoped Manifold ContDiff unitInterval Real

noncomputable section

namespace NormalSurfaces.TorusUniqueness

/-- A continuous function on the interval that misses the integers has one integral part. -/
private theorem floor_eq_of_forall_ne (f : C(I, ℝ)) (h : ∀ t (n : ℤ), f t ≠ n) :
    ⌊f 0⌋ = ⌊f 1⌋ := by
  simpa using AxisCrossings.floor_eq_of_forall_ne_intCast zero_le_one
    (f.continuous.Icc_extend' (h := zero_le_one)).continuousOn fun s hs m => by
      simpa [IccExtend_of_mem zero_le_one f hs] using h ⟨s, hs⟩ m

/-- The real and imaginary part of a power of a point of the circle given by a height. -/
theorem pow_exp_height {L : ℕ} (hL : 0 < L) {z : Circle} {r : ℝ}
    (h : Circle.exp (2 * π / L * r) = z) :
    ((z : ℂ) ^ L).re = Real.cos (2 * π * r) ∧ ((z : ℂ) ^ L).im = Real.sin (2 * π * r) := by
  have : (z : ℂ) ^ L = Complex.exp ((2 * π * r : ℝ) * Complex.I) := by
    rw [← h, ← Circle.coe_pow, ← Circle.exp_natCast_mul, Circle.coe_exp]
    congr 2
    norm_cast
    field_simp
  rw [this, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  exact ⟨rfl, rfl⟩

/-- Where the real part of the power is positive the height is near one integer, and conversely. -/
theorem re_pow_pos_iff {L : ℕ} (hL : 0 < L) {z : Circle} {r : ℝ}
    (h : Circle.exp (2 * π / L * r) = z) :
    0 < ((z : ℂ) ^ L).re ↔ |r - round r| < 1 / 4 := by
  rw [(pow_exp_height hL h).1]
  set n := round r
  have he : Real.cos (2 * π * r) = Real.cos (2 * π * |r - n|) := by
    rw [show 2 * π * |r - n| = |2 * π * (r - n)| by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)], Real.cos_abs]
    rw [show 2 * π * (r - n) = 2 * π * r - n * (2 * π) by ring, Real.cos_sub_int_mul_two_pi]
  rw [he]
  have h3 : |r - n| ≤ 1 / 2 := abs_sub_round r
  constructor
  · intro hpos
    by_contra hge
    exact hpos.not_ge (Real.cos_nonpos_of_pi_div_two_le_of_le
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]))
  · intro hlt
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos, abs_nonneg (r - n)]

/-- A real number less than a quarter from an integer is nearest to it. -/
private theorem round_eq_of_abs_sub_lt {r : ℝ} {n : ℤ} (h : |r - n| < 1 / 4) : round r = n := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> linarith

/-- Two heights over one point differ by a multiple of `L`. -/
private theorem exists_eq_add_int {L : ℕ} (hL : 0 < L) {r r' : ℝ}
    (h : Circle.exp (2 * π / L * r) = Circle.exp (2 * π / L * r')) :
    ∃ k : ℤ, r' = r + ((L * k : ℤ) : ℝ) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h.symm
  refine ⟨m, mul_left_cancel₀ (by positivity : (2 * π / L : ℝ) ≠ 0) ?_⟩
  rw [hm]
  push_cast
  field_simp

open scoped Classical in
/-- The imaginary part of the power, with the sign that the nearest integer of a height asks for. -/
private def signedIm (L : ℕ) (P : ℤ → Prop) (z : Circle) : ℝ :=
  if ∃ r : ℝ, Circle.exp (2 * π / L * r) = z ∧ P (round r) then ((z : ℂ) ^ L).im
  else -((z : ℂ) ^ L).im

section SignedIm

variable {L : ℕ} {P : ℤ → Prop} [DecidablePred P] (hL : 0 < L) (hP : ∀ n k : ℤ, P (n + L * k) ↔ P n)

omit [DecidablePred P] in
/-- The absolute value of the signed imaginary part. -/
private theorem abs_signedIm (z : Circle) : |signedIm L P z| = |((z : ℂ) ^ L).im| := by
  unfold signedIm
  split_ifs <;> simp [abs_neg]

omit [DecidablePred P] in
/-- Where the real part is positive the signed imaginary part is less than one. -/
private theorem signedIm_mem_Ioo {z : Circle} (hz : 0 < ((z : ℂ) ^ L).re) :
    signedIm L P z ∈ Ioo (-1 : ℝ) 1 := by
  refine abs_lt.1 ?_
  rw [abs_signedIm]
  refine (Complex.abs_im_lt_norm.2 hz.ne').trans_le (le_of_eq ?_)
  rw [norm_pow, Circle.norm_coe, one_pow]

include hL hP

/-- The sign is that of the integer nearest to any height. -/
private theorem signedIm_eq {z : Circle} {r : ℝ} (h : Circle.exp (2 * π / L * r) = z) :
    signedIm L P z =
      (if P (round r) then 1 else -1) * Real.sin (2 * π * (r - round r)) := by
  have hQ : (∃ r' : ℝ, Circle.exp (2 * π / L * r') = z ∧ P (round r')) ↔ P (round r) := by
    refine ⟨fun ⟨r', h', hr'⟩ => ?_, fun hr => ⟨r, h, hr⟩⟩
    obtain ⟨k, rfl⟩ := exists_eq_add_int hL (h.trans h'.symm)
    rwa [round_add_intCast, hP] at hr'
  have he : Real.sin (2 * π * (r - round r)) = ((z : ℂ) ^ L).im := by
    rw [(pow_exp_height hL h).2,
      show 2 * π * (r - round r) = 2 * π * r - round r * (2 * π) by ring,
      Real.sin_sub_int_mul_two_pi]
  unfold signedIm
  by_cases hn : P (round r) <;> simp [hQ, hn, he]

/-- Where the real part is positive the signed imaginary part of a smooth angle is smooth. -/
private theorem contMDiffOn_signedIm {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] {θ : X → Circle} {U : Set X} (hU : IsOpen U)
    (hθ : ContMDiffOn (𝓡∂ 3) (𝓡 1) ∞ θ U) (hre : ∀ x ∈ U, 0 < ((θ x : ℂ) ^ L).re) :
    ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun x => signedIm L P (θ x)) U := by
  intro x hx
  obtain ⟨t, ht⟩ := Circle.exp_surjective (θ x)
  have hr : Circle.exp (2 * π / L * (L / (2 * π) * t)) = θ x := by
    rw [← ht]; congr 1; field_simp
  set r : ℝ := L / (2 * π) * t
  obtain ⟨hn1, hn2⟩ := abs_lt.1 ((re_pow_pos_iff hL hr).1 (hre x hx))
  let J : Set ℝ := Ioo ((round r : ℝ) - 1 / 4) (round r + 1 / 4)
  have hJ : IsOpen ((fun s => Circle.exp (2 * π / L * s)) '' J) := by
    have : IsOpenMap fun s : ℝ => Circle.exp (2 * π / L * s) :=
      isLocalHomeomorph_circleExp.isOpenMap.comp
        (Homeomorph.mulLeft₀ _ (by positivity : (2 * π / L : ℝ) ≠ 0)).isOpenMap
    exact this _ isOpen_Ioo
  have hmem : U ∩ θ ⁻¹' ((fun s => Circle.exp (2 * π / L * s)) '' J) ∈ 𝓝 x :=
    (hθ.continuousOn.isOpen_inter_preimage hU hJ).mem_nhds
      ⟨hx, r, ⟨by linarith, by linarith⟩, hr⟩
  have hnhds : (fun y => signedIm L P (θ y)) =ᶠ[𝓝 x]
      fun y => (if P (round r) then 1 else -1) * ((θ y : ℂ) ^ L).im := by
    filter_upwards [hmem] with y hy
    obtain ⟨-, s, hs, hsy⟩ := hy
    have hNs : round s = round r :=
      round_eq_of_abs_sub_lt (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    rw [signedIm_eq hL hP hsy, hNs, (pow_exp_height hL hsy).2,
      show 2 * π * (s - round r) = 2 * π * s - round r * (2 * π) by ring,
      Real.sin_sub_int_mul_two_pi]
  refine (ContMDiffAt.congr_of_eventuallyEq ?_ hnhds).contMDiffWithinAt
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have h1 : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ (fun y => (θ y : ℂ)) x :=
    contMDiff_coe_sphere.contMDiffAt.comp x (hθ.contMDiffAt (hU.mem_nhds hx))
  exact ((contDiff_const.mul (Complex.imCLM.contDiff.comp
    (contDiff_id.pow L))).contMDiff.contMDiffAt.comp x h1)

end SignedIm

/-- The sign of the signed sine tells the integral part of a height near an integer: it is `lo` of
the nearest integer on the negative side and `hi` on the positive side. -/
private theorem floor_eq_of_signed_sin {P : ℤ → Prop} [DecidablePred P] {r : ℝ}
    (h : |r - round r| < 1 / 4) :
    ((if P (round r) then 1 else -1) * Real.sin (2 * π * (r - round r)) < 0 →
        ⌊r⌋ = if P (round r) then round r - 1 else round r) ∧
      (0 < (if P (round r) then 1 else -1) * Real.sin (2 * π * (r - round r)) →
        ⌊r⌋ = if P (round r) then round r else round r - 1) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rcases lt_or_ge (r - round r) 0 with hd | hd
  · have hs : Real.sin (2 * π * (r - round r)) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have he : ⌊r⌋ = round r - 1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [he]
    by_cases hn : P (round r) <;> simp [hn] <;> linarith
  · have hs : 0 ≤ Real.sin (2 * π * (r - round r)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
    have he : ⌊r⌋ = round r := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
    rw [he]
    by_cases hn : P (round r) <;> simp [hn] <;> intro h' <;> linarith

/-- Heights near one integer with one sine are one. -/
private theorem eq_of_sin_eq {r r' : ℝ} {n : ℤ} (h : |r - n| < 1 / 4) (h' : |r' - n| < 1 / 4)
    (he : Real.sin (2 * π * (r - n)) = Real.sin (2 * π * (r' - n))) : r = r' := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  obtain ⟨h3, h4⟩ := abs_lt.1 h'
  have := mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0)
    (Real.injOn_sin ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ he)
  linarith

/-- A height near zero with given signed sine. -/
private theorem exists_height_of_sine {s c : ℝ} (hs : |s| < 1) (hc : c = 1 ∨ c = -1) :
    ∃ r : ℝ, |r| < 1 / 4 ∧ c * Real.sin (2 * π * r) = s := by
  obtain ⟨hs1, hs2⟩ := abs_lt.1 hs
  refine ⟨c * (Real.arcsin s / (2 * π)), ?_, ?_⟩
  · have h1 := (Real.arcsin_lt_pi_div_two (x := s)).2 (by linarith)
    have h2 := (Real.neg_pi_div_two_lt_arcsin (x := s)).2 (by linarith)
    rw [abs_mul, show |c| = 1 by rcases hc with rfl | rfl <;> simp, one_mul, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * π), div_lt_iff₀ (by positivity), abs_lt]
    constructor <;> linarith
  · rw [show 2 * π * (c * (Real.arcsin s / (2 * π))) = c * Real.arcsin s by field_simp]
    rcases hc with rfl | rfl <;> simp [Real.sin_arcsin hs1.le hs2.le]

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ 3) ∞ X]
  [ChartedSpace (EuclideanHalfSpace 3) X] in
/-- A deformation of an open set into a part of the boundary that keeps a smaller open set
joins each of its points to that part and pushes its paths into it. -/
private theorem exists_paths_of_push {U₀ U C : Set X} (H : C(I × ↥U₀, X))
    (hH0 : ∀ x, H (0, x) = x) (hH1 : ∀ x, H (1, x) ∈ C) (hU : U ⊆ U₀)
    (hHU : ∀ t (x : ↥U₀), (x : X) ∈ U → H (t, x) ∈ U)
    (hHC : ∀ t (x : ↥U₀), (x : X) ∈ C → H (t, x) = x) :
    (∀ x ∈ U, ∃ c ∈ U ∩ C, ∃ e : Path x c, ∀ t, e t ∈ U) ∧
      ∀ a b : X, a ∈ U ∩ C → b ∈ U ∩ C → ∀ ζ : Path a b, (∀ t, ζ t ∈ U) →
        ∃ ζ' : Path a b, (∀ t, ζ' t ∈ U ∩ C) ∧ ζ.Homotopic ζ' := by
  refine ⟨fun x hx => ?_, fun a b ha hb ζ hζ => ?_⟩
  · exact ⟨H (1, ⟨x, hU hx⟩), ⟨hHU 1 _ hx, hH1 _⟩,
      ⟨⟨fun t => H (t, ⟨x, hU hx⟩), by fun_prop⟩, hH0 _, rfl⟩, fun t => hHU t _ hx⟩
  · let ζ₀ : C(I, ↥U₀) := ⟨fun t => ⟨ζ t, hU (hζ t)⟩, ζ.continuous.subtype_mk _⟩
    have hend : ∀ s, H (s, ζ₀ 0) = a ∧ H (s, ζ₀ 1) = b := fun s =>
      ⟨(hHC s _ (by show ζ 0 ∈ C; rw [ζ.source]; exact ha.2)).trans ζ.source,
        (hHC s _ (by show ζ 1 ∈ C; rw [ζ.target]; exact hb.2)).trans ζ.target⟩
    refine ⟨⟨⟨fun t => H (1, ζ₀ t), by fun_prop⟩, (hend 1).1, (hend 1).2⟩,
      fun t => ⟨hHU 1 _ (hζ t), hH1 _⟩,
      ⟨{ toFun := fun p => H (p.1, ζ₀ p.2)
         continuous_toFun := by fun_prop
         map_zero_left := fun t => hH0 _
         map_one_left := fun t => rfl
         prop' := fun s t ht => ?_ }⟩⟩
    rcases ht with rfl | rfl
    · exact (hend s).1.trans ζ.source.symm
    · exact (hend s).2.trans ζ.target.symm

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ 3) ∞ X]
  [ChartedSpace (EuclideanHalfSpace 3) X] in
/-- A path class from the base point to a path connected set is a loop followed by a path class
of the set. -/
private theorem exists_loop_trans_map {C : Set X} [PathConnectedSpace ↥C] {y₀ : ↥C} (y : ↥C)
    (p : Quotient (y₀ : X) y) : ∃ (g : FundamentalGroup X (y₀ : X)) (q : Quotient y₀ y),
      p = g.toPath.trans (q.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥C, X))) := by
  let q : Quotient y₀ y := qmk (PathConnectedSpace.somePath y₀ y)
  let ι : C(↥C, X) := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨FundamentalGroup.fromPath (p.trans (q.map ι).symm), q, ?_⟩
  show p = (p.trans (q.map ι).symm).trans (q.map ι)
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

open scoped Classical in
/-- The first end of the edge of the line whose middle is at `n`, in the orientation of the tree. -/
private def edgeTail (P : ℤ → Prop) (n : ℤ) : ℤ := if P n then n - 1 else n

open scoped Classical in
/-- The second end of the edge of the line whose middle is at `n`, in the orientation. -/
private def edgeHead (P : ℤ → Prop) (n : ℤ) : ℤ := if P n then n else n - 1

/-- The ends of an edge shift with it. -/
private theorem edgeTail_edgeHead_add {L : ℕ} {P : ℤ → Prop}
    (hP : ∀ n k : ℤ, P (n + L * k) ↔ P n) (n k : ℤ) :
    edgeTail P (n + L * k) = edgeTail P n + L * k ∧
      edgeHead P (n + L * k) = edgeHead P n + L * k := by
  by_cases hn : P n <;> simp [edgeTail, edgeHead, hP n k, hn] <;> ring

/-- The ends of an edge of the line are adjacent and ordered by the orientation. -/
private theorem edge_adj {V : Type*} {T : SimpleGraph V} {pos : V → V → Prop} {v : ℤ → V}
    (hstep : ∀ n, T.Adj (v n) (v (n + 1))) (hposiff : ∀ a b, T.Adj a b → (pos a b ↔ ¬ pos b a))
    (n : ℤ) :
    T.Adj (v (edgeTail (fun n => pos (v (n - 1)) (v n)) n))
        (v (edgeHead (fun n => pos (v (n - 1)) (v n)) n)) ∧
      pos (v (edgeTail (fun n => pos (v (n - 1)) (v n)) n))
        (v (edgeHead (fun n => pos (v (n - 1)) (v n)) n)) := by
  have h : T.Adj (v (n - 1)) (v n) := by simpa using hstep (n - 1)
  by_cases hn : pos (v (n - 1)) (v n)
  · simp only [edgeTail, edgeHead, if_pos hn]
    exact ⟨h, hn⟩
  · simp only [edgeTail, edgeHead, if_neg hn]
    exact ⟨h.symm, not_not.1 fun h' => hn ((hposiff _ _ h).2 h')⟩

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ 3) ∞ X]
  [ChartedSpace (EuclideanHalfSpace 3) X] in
/-- The closed middle of the strip of a torus is a compact part of the strip. -/
private theorem isCompact_stripMiddle [CompactSpace X] {C U₀ : Set X} {θ : X → Circle} {L : ℕ}
    {P : ℤ → Prop} (hcl : IsClosed C) (hCU : C ⊆ U₀) (hθ : ContinuousOn θ U₀) {U : Set X}
    (hUdef : U = U₀ ∩ {x | 0 < ((θ x : ℂ) ^ L).re}) :
    IsCompact {x ∈ U ∩ C | |signedIm L P (θ x)| ≤ 1 / 2} ∧
      closure {x ∈ U ∩ C | signedIm L P (θ x) = 0} ∩ C ⊆ U := by
  subst hUdef
  let R : X → ℂ := fun x => (θ x : ℂ) ^ L
  have hRc : ContinuousOn R U₀ := (continuous_subtype_val.comp_continuousOn hθ).pow L
  have hclosed : IsClosed {x ∈ C | 0 ≤ (R x).re ∧ |(R x).im| ≤ 1 / 2} :=
    (hRc.mono hCU).preimage_isClosed_of_isClosed hcl
      ((isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le Complex.continuous_im.abs continuous_const))
  have hinU : ∀ x ∈ C, 0 ≤ (R x).re → |(R x).im| ≤ 1 / 2 →
      x ∈ U₀ ∩ {x | 0 < ((θ x : ℂ) ^ L).re} := fun x hx h0 h1 => by
    refine ⟨hCU hx, lt_of_le_of_ne h0 fun he => ?_⟩
    have h2 : (R x).re * (R x).re + (R x).im * (R x).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      show ‖(θ x : ℂ) ^ L‖ ^ 2 = 1
      rw [norm_pow, Circle.norm_coe, one_pow, one_pow]
    rw [← he] at h2
    nlinarith [abs_le.1 h1]
  have hKeq : {x ∈ (U₀ ∩ {x | 0 < ((θ x : ℂ) ^ L).re}) ∩ C | |signedIm L P (θ x)| ≤ 1 / 2} =
      {x ∈ C | 0 ≤ (R x).re ∧ |(R x).im| ≤ 1 / 2} := by
    ext x
    simp only [mem_ofPred_eq, abs_signedIm]
    exact ⟨fun h => ⟨h.1.2, le_of_lt h.1.1.2, h.2⟩,
      fun h => ⟨⟨hinU x h.1 h.2.1 h.2.2, h.1⟩, h.2.2⟩⟩
  refine ⟨hKeq ▸ hclosed.isCompact, fun x hx => ?_⟩
  have h := closure_minimal (fun y hy => hKeq.le ⟨hy.1, by rw [hy.2]; norm_num⟩) hclosed hx.1
  exact hinU x h.1 h.2.1 h.2.2

section Labels

variable {C : Set X} [PathConnectedSpace ↥C] (y₀ : ↥C) {θ : X → Circle}
  {U₀ : Set X} {L : ℕ} {P : ℤ → Prop} {V : Type*} [MulAction (FundamentalGroup X (y₀ : X)) V]
  {T : SimpleGraph V} {pos : V → V → Prop} {v : ℤ → V} {u : ∀ y : ↥C, Quotient y₀ y → ℝ}

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ 3) ∞ X]
  [ChartedSpace (EuclideanHalfSpace 3) X] in
/-- An equivariant function of the integer nearest to the height labels the part of the torus
where the power of the angle has positive real part. -/
private theorem exists_labelling_of_round {W : Set X} (hW : W ⊆ C)
    (hWre : ∀ x ∈ W, 0 < ((θ x : ℂ) ^ L).re) (hL : 0 < L) (k : FundamentalGroup ↥C y₀ → ℤ)
    (hushift : ∀ y (q : Quotient y₀ y) a, u y (a.toPath.trans q) = u y q + ((L * k a : ℤ) : ℝ))
    (hupath : ∀ y z (q : Quotient y₀ y) (η : Path y z), ∃ f : C(I, ℝ), f 0 = u y q ∧
      f 1 = u z (q.trans (qmk η)) ∧ ∀ t, Circle.exp (2 * π / L * f t) = θ (η t))
    (hact : ∀ a n, (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥C, X)) y₀
      a)⁻¹ • v n = v (n + L * k a))
    (F : ℤ → ℤ) (hF : ∀ n k, F (n + L * k) = F n + L * k) :
    ∃ Lab : Canon.Labelling (fun (g : FundamentalGroup X (y₀ : X)) (w : V) => g • w) W,
      ∀ (y : ↥C) hy (q : Quotient y₀ y),
        Lab.toFun y hy (q.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥C, X))) =
          v (F (round (u y q))) := by
  refine exists_labelling_of_height y₀ hW (fun y q => v (F (round (u y q))))
    (fun y q a => ?_) fun y z q e he => ?_
  · rw [hushift, round_add_intCast, hF, hact]
  · obtain ⟨f, hf0, hf1, hf⟩ := hupath y z q e
    have := floor_eq_of_forall_ne ⟨fun t => f t + 1 / 2, by fun_prop⟩ fun t n hn => by
      have h1 := (re_pow_pos_iff hL (hf t)).1 (hWre _ (he t))
      change f t + 1 / 2 = n at hn
      rw [round_eq, show f t = (n : ℝ) - 1 / 2 by linarith, sub_add_cancel,
        Int.floor_intCast] at h1
      norm_num at h1
    rw [round_eq, round_eq, ← hf0, ← hf1]
    exact congrArg (fun n => v (F n)) this.symm

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ 3) ∞ X]
  [ChartedSpace (EuclideanHalfSpace 3) X] in
/-- **The labels of the strip.**  The strip has the two ends of the edges of the line as labels,
the part of the torus off its middle the vertex below the height, and on either side of the middle
this is one of those ends. -/
private theorem exists_stripLabels (hL : 0 < L) (hP : ∀ n k : ℤ, P (n + L * k) ↔ P n)
    (H : C(I × ↥U₀, X)) (hH0 : ∀ x, H (0, x) = x) (hH1 : ∀ x, H (1, x) ∈ C)
    (hHθ : ∀ t (x : ↥U₀), H (t, x) ∈ U₀ ∧ θ (H (t, x)) = θ x)
    (hHC : ∀ t (x : ↥U₀), (x : X) ∈ C → H (t, x) = x) (hCU : C ⊆ U₀)
    (hadj : ∀ (g : FundamentalGroup X (y₀ : X)) {a b}, T.Adj a b → T.Adj (g • a) (g • b))
    (hpos : ∀ (g : FundamentalGroup X (y₀ : X)) a b, pos (g • a) (g • b) ↔ pos a b)
    (hedge : ∀ n, T.Adj (v (edgeTail P n)) (v (edgeHead P n)) ∧
      pos (v (edgeTail P n)) (v (edgeHead P n)))
    (hu : ∀ y q, Circle.exp (2 * π / L * u y q) = θ y)
    (k : FundamentalGroup ↥C y₀ → ℤ)
    (hushift : ∀ y (q : Quotient y₀ y) a, u y (a.toPath.trans q) = u y q + ((L * k a : ℤ) : ℝ))
    (hupath : ∀ y z (q : Quotient y₀ y) (η : Path y z), ∃ f : C(I, ℝ), f 0 = u y q ∧
      f 1 = u z (q.trans (qmk η)) ∧ ∀ t, Circle.exp (2 * π / L * f t) = θ (η t))
    (hact : ∀ a n, (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥C, X)) y₀
      a)⁻¹ • v n = v (n + L * k a))
    {U : Set X} (hUdef : U = U₀ ∩ {x | 0 < ((θ x : ℂ) ^ L).re}) :
    ∃ (La Lb : Canon.Labelling (fun (g : FundamentalGroup X (y₀ : X)) (w : V) => g • w) U)
      (L₀ : Canon.Labelling (fun (g : FundamentalGroup X (y₀ : X)) (w : V) => g • w)
        (C \ {x ∈ U | signedIm L P (θ x) = 0})),
      (∀ x hx p, T.Adj (La.toFun x hx p) (Lb.toFun x hx p) ∧
        pos (La.toFun x hx p) (Lb.toFun x hx p)) ∧
      (∀ x hx₀ (hx : x ∈ U) p,
        (signedIm L P (θ x) < 0 → L₀.toFun x hx₀ p = La.toFun x hx p) ∧
          (0 < signedIm L P (θ x) → L₀.toFun x hx₀ p = Lb.toFun x hx p)) ∧
      ∀ (y : ↥C) (hy : (y : X) ∈ U) (q : Quotient y₀ y),
        La.toFun y hy (q.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥C, X))) =
            v (edgeTail P (round (u y q))) ∧
          Lb.toFun y hy (q.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥C, X))) =
            v (edgeHead P (round (u y q))) := by
  classical
  subst hUdef
  let ι : C(↥C, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let R : X → ℂ := fun x => (θ x : ℂ) ^ L
  let U : Set X := U₀ ∩ {x | 0 < (R x).re}
  let σ₀ : X → ℝ := fun x => signedIm L P (θ x)
  have hσsin : ∀ {x : X} {r : ℝ}, Circle.exp (2 * π / L * r) = θ x →
      signedIm L P (θ x) = (if P (round r) then 1 else -1) * Real.sin (2 * π * (r - round r)) :=
    fun {x r} h => signedIm_eq hL hP h
  have hnearC : ∀ (y : ↥C) q, (y : X) ∈ U → |u y q - round (u y q)| < 1 / 4 := fun y q hy =>
    (re_pow_pos_iff hL (hu y q)).1 hy.2
  have hlab := exists_labelling_of_round y₀ (W := U ∩ C) inter_subset_right
    (fun x hx => hx.1.2) hL k hushift hupath hact
  obtain ⟨Ma, hMa⟩ := hlab (edgeTail P) fun n k => (edgeTail_edgeHead_add hP n k).1
  obtain ⟨Mb, hMb⟩ := hlab (edgeHead P) fun n k => (edgeTail_edgeHead_add hP n k).2
  obtain ⟨h₁, h₂⟩ := exists_paths_of_push (U := U) H hH0 hH1 inter_subset_left
    (fun t x hx => ⟨(hHθ t x).1, by
      show 0 < (R (H (t, x))).re
      rw [show R (H (t, x)) = R x from congrArg (fun z : Circle => (z : ℂ) ^ L) (hHθ t x).2]
      exact hx.2⟩) hHC
  let La := Ma.extend h₁ h₂
  let Lb := Mb.extend h₁ h₂
  have hext : ∀ (M : Canon.Labelling (fun (g : FundamentalGroup X (y₀ : X)) (w : V) => g • w)
      (U ∩ C)) (y : ↥C) (hy : (y : X) ∈ U) p,
      (M.extend h₁ h₂).toFun y hy p = M.toFun y ⟨hy, y.2⟩ p := fun M y hy p =>
    (Canon.Labelling.extend_apply M h₁ h₂ hy ⟨hy, y.2⟩ p (Path.refl _) fun _ => hy).trans
      (by rw [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl])
  have hab : ∀ x hx p, T.Adj (La.toFun x hx p) (Lb.toFun x hx p) ∧
      pos (La.toFun x hx p) (Lb.toFun x hx p) := fun x hx p => by
    obtain ⟨c, hc, e, he⟩ := h₁ x hx
    rw [Canon.Labelling.extend_apply Ma h₁ h₂ hx hc p e he,
      Canon.Labelling.extend_apply Mb h₁ h₂ hx hc p e he]
    obtain ⟨g, q, hgq⟩ := exists_loop_trans_map ⟨c, hc.2⟩ (p.trans (qmk e))
    rw [hgq, Ma.map_loop c hc g, Mb.map_loop c hc g, hMa ⟨c, hc.2⟩, hMb ⟨c, hc.2⟩]
    exact ⟨hadj _ (hedge _).1, (hpos _ _ _).2 (hedge _).2⟩
  obtain ⟨L₀, hL₀⟩ := exists_labelling_of_height y₀
    (W := C \ {x ∈ U | σ₀ x = 0}) sdiff_subset (fun y q => v ⌊u y q⌋)
    (fun y q a => by rw [hushift, Int.floor_add_intCast, hact])
    (fun y z q e he => by
      obtain ⟨f, hf0, hf1, hf⟩ := hupath y z q e
      rw [← hf0, ← hf1]
      refine congrArg v (floor_eq_of_forall_ne f fun t n hn => (he t).2 ?_).symm
      have hr := hf t
      have hNn : round (f t) = n := by rw [hn]; exact round_intCast n
      refine ⟨⟨hCU (e t).2, (re_pow_pos_iff hL hr).2 ?_⟩, ?_⟩
      · rw [hNn, hn, sub_self, abs_zero]
        norm_num
      · rw [show σ₀ (e t) = _ from hσsin hr, hNn, hn, sub_self, mul_zero, Real.sin_zero,
          mul_zero])
  have hside : ∀ (y : ↥C) q (hy : (y : X) ∈ U),
      (σ₀ y < 0 → ⌊u y q⌋ = edgeTail P (round (u y q))) ∧
        (0 < σ₀ y → ⌊u y q⌋ = edgeHead P (round (u y q))) :=
    fun y q hy => by
      rw [show σ₀ y = _ from hσsin (hu y q)]
      exact floor_eq_of_signed_sin (hnearC y q hy)
  have hLL : ∀ x hx₀ (hx : x ∈ U) p,
      (σ₀ x < 0 → L₀.toFun x hx₀ p = La.toFun x hx p) ∧
        (0 < σ₀ x → L₀.toFun x hx₀ p = Lb.toFun x hx p) := fun x hx₀ hx p => by
    obtain ⟨y, rfl⟩ : ∃ y : ↥C, (y : X) = x := ⟨⟨x, hx₀.1⟩, rfl⟩
    obtain ⟨g, q, rfl⟩ := exists_loop_trans_map y p
    have hxC : (y : X) ∈ U ∩ C := ⟨hx, y.2⟩
    rw [hext Ma y hx, hext Mb y hx, L₀.map_loop _ hx₀ g, Ma.map_loop _ hxC g,
      Mb.map_loop _ hxC g, hL₀, hMa y hxC, hMb y hxC]
    exact ⟨fun h => by rw [(hside y q hx).1 h], fun h => by rw [(hside y q hx).2 h]⟩
  exact ⟨La, Lb, L₀, hab, hLL, fun y hy q =>
    ⟨(hext Ma y hy _).trans (hMa y ⟨hy, y.2⟩ q), (hext Mb y hy _).trans (hMb y ⟨hy, y.2⟩ q)⟩⟩

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ 3) ∞ X]
  [ChartedSpace (EuclideanHalfSpace 3) X] in
/-- **One label, one angle**: two points of the middle of the strip whose edges of the line are
one have the same angle. -/
private theorem angle_eq_of_edge_eq (hL : 0 < L) (hP : ∀ n k : ℤ, P (n + L * k) ↔ P n)
    (hv : Injective v) {r r' : ℝ} {z z' : Circle} (hr : Circle.exp (2 * π / L * r) = z)
    (hr' : Circle.exp (2 * π / L * r') = z') (hz : 0 < ((z : ℂ) ^ L).re)
    (hz' : 0 < ((z' : ℂ) ^ L).re) (hs : signedIm L P z = signedIm L P z')
    (ha : v (edgeTail P (round r')) = v (edgeTail P (round r)))
    (hb : v (edgeHead P (round r')) = v (edgeHead P (round r))) : z = z' := by
  classical
  have hsum : ∀ n, edgeTail P n + edgeHead P n = 2 * n - 1 := fun n => by
    by_cases hn : P n <;> simp [edgeTail, edgeHead, hn] <;> ring
  have hn : round r' = round r := by
    have := hsum (round r)
    have := hsum (round r')
    have := hv ha
    have := hv hb
    omega
  have hnear' := (re_pow_pos_iff hL hr').1 hz'
  rw [hn] at hnear'
  rw [signedIm_eq hL hP hr, signedIm_eq hL hP hr', hn] at hs
  rw [← hr, ← hr', eq_of_sin_eq ((re_pow_pos_iff hL hr).1 hz) hnear'
    (mul_left_cancel₀ (by split_ifs <;> norm_num) hs)]

end Labels

/-- **The traced component.**  The surface dual to the line with trace the middles of its edges
has a component that contains a whole circle of the angle, and two of its points on the torus
joined inside it by a path that goes back into the torus have the same angle. -/
theorem exists_traced_component [PathConnectedSpace X] (hirr : Canon.IsIrreducible X) {C : Set X}
    (hC : C ⊆ Canon.manifoldBoundary 3 X) (hcl : IsClosed C)
    (hrest : IsClosed (Canon.manifoldBoundary 3 X \ C)) [PathConnectedSpace ↥C] (y₀ : ↥C)
    (η : ↥C ≃ₜ Circle × Circle) (θ : X → Circle) {U₀ : Set X} (hU₀ : IsOpen U₀) (hCU : C ⊆ U₀)
    (hθ : ContMDiffOn (𝓡∂ 3) (𝓡 1) ∞ θ U₀) (hθη : ∀ y : ↥C, θ y = (η y).1)
    (H : C(I × ↥U₀, X)) (hH0 : ∀ x, H (0, x) = x) (hH1 : ∀ x, H (1, x) ∈ C)
    (hHθ : ∀ t (x : ↥U₀), H (t, x) ∈ U₀ ∧ θ (H (t, x)) = θ x)
    (hHC : ∀ t (x : ↥U₀), (x : X) ∈ C → H (t, x) = x)
    {V : Type*} [MulAction (FundamentalGroup X (y₀ : X)) V] {T : SimpleGraph V} (hT : T.IsTree)
    (hadj : Canon.TreeSplitting.PreservesAdj (FundamentalGroup X (y₀ : X)) T)
    (hinv : Canon.TreeSplitting.NoInversion (FundamentalGroup X (y₀ : X)) T)
    {v : ℤ → V} {L : ℕ} (hL : 0 < L) (hv : Injective v) (hstep : ∀ n, T.Adj (v n) (v (n + 1)))
    (wind : FundamentalGroup ↥C y₀ →* Multiplicative ℤ) (hwind : ∀ a,
      Circle.fundamentalGroupEquiv _ (FundamentalGroup.map
        ((⟨Prod.fst, continuous_fst⟩ : C(Circle × Circle, Circle)).comp
          (η : C(↥C, Circle × Circle))) y₀ a) = wind a)
    (hsurj : Surjective wind) (hact : ∀ a n, FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥C, X)) y₀ a • v n =
        v (n - L * (wind a).toAdd)) :
    ∃ A : Set X, Canon.IsSmoothTwoSidedSurface A ∧ Canon.IsPi1Injective A ∧ IsPreconnected A ∧
      (∃ z₁ : Circle, ∀ z, (η.symm (z₁, z) : X) ∈ A) ∧
      ∀ (y y' : ↥C) (ζ : Path (y : X) y') (β : Path y y'), (∀ t, ζ t ∈ A) →
        ζ.Homotopic (β.map continuous_subtype_val) → θ y = θ y' := by
  classical
  let ι : C(↥C, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let θC : C(↥C, Circle) := (⟨Prod.fst, continuous_fst⟩ : C(Circle × Circle, Circle)).comp
    (η : C(↥C, Circle × Circle))
  have hθC : ∀ y : ↥C, θC y = θ y := fun y => (hθη y).symm
  obtain ⟨u, hu, hushift, hupath⟩ := exists_height θC L hL y₀
  have hushift' : ∀ y (q : Quotient y₀ y) a,
      u y (a.toPath.trans q) = u y q + ((L * (wind a).toAdd : ℤ) : ℝ) := fun y q a => by
    rw [hushift, hwind]
    push_cast
    rfl
  have hact' : ∀ a n, (FundamentalGroup.map ι y₀ a)⁻¹ • v n = v (n + L * (wind a).toAdd) :=
    fun a n => by
      rw [inv_smul_eq_iff, hact]
      exact congrArg v (by ring)
  -- the orientation of the edges of the line repeats
  obtain ⟨pos, hpos, hposiff⟩ := Canon.exists_orientation hinv
  let P : ℤ → Prop := fun n => pos (v (n - 1)) (v n)
  have hP : ∀ n k : ℤ, P (n + L * k) ↔ P n := fun n k => by
    obtain ⟨a, ha⟩ := hsurj (Multiplicative.ofAdd k)
    show pos (v (n + L * k - 1)) (v (n + L * k)) ↔ _
    rw [show n + (L : ℤ) * k - 1 = n - 1 + L * (wind a).toAdd by rw [ha, toAdd_ofAdd]; ring,
      show n + (L : ℤ) * k = n + L * (wind a).toAdd by rw [ha, toAdd_ofAdd], ← hact', ← hact']
    exact hpos _ _ _
  have hedge := edge_adj (pos := pos) hstep hposiff
  -- the strip and its labels
  let U : Set X := U₀ ∩ {x | 0 < ((θ x : ℂ) ^ L).re}
  have hU : IsOpen U := ((continuous_subtype_val.comp_continuousOn hθ.continuousOn).pow L
    ).isOpen_inter_preimage hU₀ (isOpen_lt continuous_const Complex.continuous_re)
  obtain ⟨hK, hz⟩ := isCompact_stripMiddle (P := P) (U := U) hcl hCU hθ.continuousOn rfl
  obtain ⟨La, Lb, L₀, hab, hLL, hLab⟩ := exists_stripLabels (U := U) y₀ hL hP H hH0 hH1 hHθ hHC
    hCU hadj hpos hedge (fun y q => (hu y q).trans (hθC y)) (fun a => (wind a).toAdd) hushift'
    (fun y z q e => by simpa only [hθC] using hupath y z q e) hact' rfl
  obtain ⟨s, hs, S, hS, htr, hinj, -, Lc, Ls, -, hLse, -, -, -⟩ :=
    Canon.exists_dualSurface_part (M := X) (x₀ := (y₀ : X))
      (fun S' hS' x _ ⟨f⟩ => hirr.2 _ ⟨f⟩ (hS'.component x).isTwoSided)
      hT hadj hpos hposiff (Bd := C) (W₀ := C) hC hcl subset_rfl hrest hU
      (contMDiffOn_signedIm hL hP hU (hθ.mono inter_subset_left) fun x hx => hx.2)
      (fun x hx => signedIm_mem_Ioo hx.2)
      (δ := 1 / 2) (by norm_num) hK hz La Lb hab L₀
      (fun x hx₀ hx h p => (hLL x hx₀ hx p).1 h) fun x hx₀ hx h p => (hLL x hx₀ hx p).2 h
  -- one circle of the trace
  obtain ⟨r₀, hr₀, hr₀s⟩ := exists_height_of_sine (c := if P 0 then 1 else -1)
    (s := s) (by linarith : |s| < 1)
    (by split_ifs <;> simp)
  have hN₀ : round r₀ = 0 := round_eq_of_abs_sub_lt (by simpa using hr₀)
  let z₁ : Circle := Circle.exp (2 * π / L * r₀)
  have hz₁ : ∀ z, (η.symm (z₁, z) : X) ∈ S := fun z => by
    have hr : Circle.exp (2 * π / L * r₀) = θ (η.symm (z₁, z) : X) := by
      rw [hθη, η.apply_symm_apply]
    refine (htr.ge ⟨⟨⟨hCU (η.symm (z₁, z)).2, (re_pow_pos_iff hL hr).2 ?_⟩,
      (η.symm (z₁, z)).2⟩, ?_⟩).1
    · rwa [hN₀, Int.cast_zero, sub_zero]
    · rw [signedIm_eq hL hP hr, hN₀, Int.cast_zero, sub_zero, hr₀s]
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  refine ⟨connectedComponentIn S (η.symm (z₁, 1)), hS.component _, hinj.connectedComponentIn _,
    isPreconnected_connectedComponentIn, ⟨z₁, fun z => ?_⟩, fun y y' ζ β hζ hζβ => ?_⟩
  · exact (isPreconnected_range (f := fun z => (η.symm (z₁, z) : X)) (by fun_prop)
      ).subset_connectedComponentIn (mem_range_self 1) (range_subset_iff.2 hz₁) (mem_range_self z)
  -- one label, one angle
  have hyS : (y : X) ∈ S := ζ.source ▸ connectedComponentIn_subset _ _ (hζ 0)
  have hy'S : (y' : X) ∈ S := ζ.target ▸ connectedComponentIn_subset _ _ (hζ 1)
  obtain ⟨⟨hyU, -⟩, hys⟩ := htr.le ⟨hyS, y.2⟩
  obtain ⟨⟨hy'U, -⟩, hy's⟩ := htr.le ⟨hy'S, y'.2⟩
  let q : Quotient y₀ y := qmk (PathConnectedSpace.somePath y₀ y)
  let q' : Quotient y₀ y' := q.trans (qmk β)
  have hsame := Ls.map_path _ _ hyS hy'S (q.map ι) ζ fun t =>
    connectedComponentIn_subset _ _ (hζ t)
  rw [hLse _ hyS y.2 hyU, hLse _ hy'S y'.2 hy'U,
    show (q.map ι).trans (qmk ζ) = q'.map ι by
      rw [Canon.quotient_map_trans, Path.Homotopic.Quotient.eq.2 hζβ,
        ← Path.Homotopic.Quotient.mk_map]
      rfl] at hsame
  exact angle_eq_of_edge_eq hL hP hv ((hu y q).trans (hθC y))
    ((hu y' q').trans (hθC y')) hyU.2 hy'U.2 (hys.trans hy's.symm)
    ((hLab y' hy'U q').1.symm.trans ((congrArg Prod.fst hsame).trans (hLab y hyU q).1))
    ((hLab y' hy'U q').2.symm.trans ((congrArg Prod.snd hsame).trans (hLab y hyU q).2))

end NormalSurfaces.TorusUniqueness
