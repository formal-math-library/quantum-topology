/-
The bracket of the stated tangles of the strip on parallel arcs.
-/
import Canon.Lemmas.Skein.BigonBracket
import Canon.Lemmas.Skein.BigonBoxProfile
import Canon.Lemmas.Skein.BigonBoxValue
import Canon.Lemmas.Skein.BigonRightWordBasic
import Canon.Lemmas.Tangle.LineFamily
import Canon.Lemmas.Tangle.FramedExamples
import Canon.Lemmas.Tangle.Ribbon.Classes
import Canon.Lemmas.Tangle.CollaredCurves

/-!
# The bracket of parallel arcs

A bracket of the stated tangles of the strip (`Skein.Bigon.IsBracket`) has the value `1` on the
parallel arcs `Skein.Bigon.arcs.tangle 1 η μ` with the same states on the two edges, and `0` on
the others.  The parallel bands, clamped, are a germ; the image in the box of a collar of this
germ consists of arcs which stay over the points `boxSigmoid j` of the bottom line, go from the
bottom face to the top face with increasing height, and carry framing vectors which are positive
multiples of `(0, -1, 0)`.  Such a framed tangle is isotopic with free ends to the vertical
strands, whose value is `1` for equal words of states and `0` for different words.

## Main statements

* `TangleB.deriv_arc_snd_snd_pos`: an arc which is a graph over its height and ends higher than
  it starts goes upwards.
* `Skein.Bigon.boxValue_strands`: the value of the vertical strands.
* `Skein.Bigon.boxValue_eq_of_upward`: the value of upward strands.
* `Skein.Bigon.boxValue_of_isBoxModel_band`: the value of the image in the box of a collar of
  parallel bands.
* `Skein.Bigon.leftWord_band`, `Skein.Bigon.rightWord_band`: the words of the states of parallel
  bands.
* `Skein.Bigon.IsBracket.arcs`: the bracket of parallel arcs.
-/

open scoped ContDiff Manifold Topology
open Set

noncomputable section

namespace TangleB

/-- **An arc which is a graph over its height goes upwards.**  If an arc of a tangle in a box is,
on the parameter interval, the image of its height under a differentiable map, and ends higher
than it starts, then its height has a positive derivative on the parameter interval: the
derivative does not vanish, since the velocity of the arc does not, and it is positive
somewhere. -/
theorem deriv_arc_snd_snd_pos {a c : ℕ} (B : TangleB a c) (j : Fin a) {ψ : ℝ → ℝ × ℝ × ℝ}
    (hψ : Differentiable ℝ ψ) (hgraph : ∀ t ∈ Icc (0 : ℝ) 1, B.arc j t = ψ (B.arc j t).2.2)
    (hends : (B.arc j 0).2.2 < (B.arc j 1).2.2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < (deriv (B.arc j) t).2.2 := by
  set Z : ℝ → ℝ := fun t => (B.arc j t).2.2 with hZ
  have hZsm : ContDiff ℝ ∞ Z := contDiff_snd.comp (contDiff_snd.comp (B.arc_contDiff j))
  have hZdiff : Differentiable ℝ Z := hZsm.differentiable (by simp)
  have hBdiff : Differentiable ℝ (B.arc j) := (B.arc_contDiff j).differentiable (by simp)
  have hZd : ∀ t, (deriv (B.arc j) t).2.2 = deriv Z t := fun t => Curve.deriv_snd_snd (hBdiff t)
  -- the derivative of the height does not vanish
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, deriv Z t ≠ 0 := by
    intro t ht h0
    have hcomp : HasDerivAt (fun t => ψ (Z t)) (deriv Z t • deriv ψ (Z t)) t :=
      (hψ (Z t)).hasDerivAt.scomp t (hZdiff t).hasDerivAt
    have e : deriv (B.arc j) t = deriv (fun t => ψ (Z t)) t :=
      deriv_eq_of_eqOn_Icc ht (hBdiff t) hcomp.differentiableAt fun u hu => hgraph u hu
    rw [hcomp.deriv, h0, zero_smul] at e
    exact B.arc_deriv_ne_zero j t ht e
  -- it is positive somewhere
  obtain ⟨c₀, hc₀, hc₀'⟩ := exists_deriv_eq_slope Z zero_lt_one hZsm.continuous.continuousOn
    hZdiff.differentiableOn
  have hpos : 0 < deriv Z c₀ := by
    rw [hc₀', sub_zero, div_one]
    exact sub_pos.2 hends
  rw [hZd]
  by_contra hle
  have hlt : deriv Z t < 0 := lt_of_le_of_ne (not_lt.1 hle) (hne t ht)
  have hcont : Continuous (deriv Z) := hZsm.continuous_deriv (by simp)
  have hsub : uIcc c₀ t ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc ⟨hc₀.1.le, hc₀.2.le⟩ ht
  have h0mem : (0 : ℝ) ∈ uIcc (deriv Z c₀) (deriv Z t) := by
    rw [mem_uIcc]
    exact Or.inr ⟨hlt.le, hpos.le⟩
  obtain ⟨x, hx, hx0⟩ := intermediate_value_uIcc hcont.continuousOn h0mem
  exact hne x (hsub hx) hx0

end TangleB

namespace Skein.Bigon

open KRel TangleB

variable {R : Type*} [CommRing R]

/-! ### Upward strands in a box -/

/-- The value of the vertical strands is `1` for equal states on the two lines and `0` for
different states. -/
theorem boxValue_strands (w : Rˣ) (b : Bool) (v : List Bool) (s t : List ℤˣ)
    (hs : s.length = v.length) :
    boxValue (R := R) w b (FramedTangleB.strands v) s t = if s = t then 1 else 0 :=
  (boxValue_eq_classEval w b (FramedTangleB.strands v)
    ⟨TangleB.strands_botWord v, TangleB.strands_topWord v⟩ s t).trans
      (Biangle.classEval_strands _ w b v s t hs)

/-- **The value of upward strands.**  Let `B` be a framed tangle in the box of width `1` and
height `1`, without closed components, whose arcs stay over points `x j` of the bottom line
which increase with `j`, go from the bottom face to the top face with increasing height, and
carry framing vectors which are positive multiples of the vector `(0, -1, 0)`.  Then the value
of `B` is `1` for equal states on the two lines and `0` for different states: `B` is isotopic
with free ends to the vertical strands. -/
theorem boxValue_eq_of_upward (w : Rˣ) (b : Bool) {k : ℕ} (B : FramedTangleB k 0)
    (hw : B.width = 1) (hh : B.height = 1) {x : Fin k → ℝ} (hx : StrictMono x)
    (hfst : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (B.arc j t).1 = x j)
    (h0 : ∀ j, (B.arc j 0).2.2 = 0) (h1 : ∀ j, (B.arc j 1).2.2 = 1)
    (hd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, 0 < (deriv (B.arc j) t).2.2)
    (hfr : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∃ l : ℝ, 0 < l ∧
      B.arcFrame j t = l • ((0, -1, 0) : ℝ × ℝ × ℝ))
    (s t : List ℤˣ) (hs : s.length = k) :
    boxValue (R := R) w b B s t = if s = t then 1 else 0 := by
  obtain ⟨v, rfl, hv⟩ : ∃ v : List Bool, v.length = k ∧ ∀ i : Fin v.length, v.get i = false :=
    ⟨List.replicate k false, List.length_replicate, fun i => by simp⟩
  set m : ℝ := max 1 (v.length : ℝ) with hm
  have hmpos : 0 < m := lt_max_of_lt_left one_pos
  have hdiff : ∀ j t, DifferentiableAt ℝ (B.arc j) t := fun j t =>
    (B.arc_contDiff j).differentiable (by simp) t
  -- the blackboard framing
  have hbb : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      (deriv (B.arc i) t).1 ≠ 0 ∨ (deriv (B.arc i) t).2.2 ≠ 0 :=
    fun i t ht => Or.inr (hd i t ht).ne'
  set B' : FramedTangleB v.length 0 :=
    FramedTangleB.blackboard B.toTangleB hbb (fun j => j.elim0) with hB'
  have e1 : B.FixedEndIsotopic B' := by
    refine FramedTangleB.fixedEndIsotopic_of_eq_smul_add rfl (fun i t ht => ?_) fun j => j.elim0
    obtain ⟨l, hl, he⟩ := hfr i t ht
    refine ⟨l⁻¹, 0, inv_pos.2 hl, ?_⟩
    rw [he, smul_smul, inv_mul_cancel₀ hl.ne', one_smul, zero_smul, add_zero]
    rfl
  have hB'bb : B'.IsBlackboard := ⟨fun _ _ _ => rfl, fun j => j.elim0⟩
  -- the rescaling to the box of the strands
  have hf : IsIncrDiffeo fun x : ℝ => m * x := FramedTangleB.isIncrDiffeo_const_mul hmpos
  set B₁ : FramedTangleB v.length 0 :=
    B'.rescale (fun x => m * x) (fun z => z) hf isIncrDiffeo_id (mul_zero m) rfl with hB₁
  have e2 : B'.IsotopicB B₁ :=
    FramedTangleB.isotopic_rescale B' hf isIncrDiffeo_id (mul_zero m) rfl
  have hB₁bb : B₁.IsBlackboard :=
    (FramedTangleB.isRescaling_rescale B' hf isIncrDiffeo_id (mul_zero m) rfl).isBlackboard hB'bb
  -- the heights of the arcs, extended to increasing diffeomorphisms of the line
  set Z : Fin v.length → ℝ → ℝ := fun j t => (B.arc j t).2.2 with hZ
  have hZsm : ∀ j, ContDiff ℝ ∞ (Z j) := fun j =>
    contDiff_snd.comp (contDiff_snd.comp (B.arc_contDiff j))
  have hZd : ∀ j t, deriv (Z j) t = (deriv (B.arc j) t).2.2 := fun j t =>
    (Curve.deriv_snd_snd (hdiff j t)).symm
  have hZpos : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv (Z j) t := fun j t ht => by
    rw [hZd]
    exact hd j t ht
  have hZmono : ∀ j, StrictMonoOn (Z j) (Icc 0 1) := fun j =>
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) (hZsm j).continuous.continuousOn
      fun t ht => hZpos j t (interior_subset ht)
  choose g hg hgeq using fun j => IsIncrDiffeo.exists_extension zero_le_one isOpen_univ
    (subset_univ _) (hZsm j).contDiffOn (hZpos j)
  have hg0 : ∀ j, g j 0 = 0 := fun j => (hgeq j (left_mem_Icc.2 zero_le_one)).trans (h0 j)
  have hg1 : ∀ j, g j 1 = 1 := fun j => (hgeq j (right_mem_Icc.2 zero_le_one)).trans (h1 j)
  -- the vertical strands, with the heights of the arcs as parameters
  have hS : (FramedTangleB.strands v).IsReparamOf m 1
      (fun j t => ((1 / 2 + ((j : ℕ) : ℝ) : ℝ), (0 : ℝ), g j t)) (fun j => j.elim0)
      (fun _ _ => (0, -1, 0)) (fun j => j.elim0) := by
    refine ⟨Equiv.refl _, Equiv.refl _, g, fun j => j.elim0, rfl, rfl,
      fun i => ⟨hg i, hg0 i, hg1 i, fun t ht => ⟨?_, rfl⟩⟩, fun j => j.elim0⟩
    show _ = Curve.strand (1 / 2 + ((i : ℕ) : ℝ)) 1 (v.get i) (g i t)
    rw [hv i]
    simp [Curve.strand]
  set T₂ : FramedTangleB v.length 0 := FramedTangleB.mkOfReparam m 1 _ _ _ _
    (fun j => contDiff_const.prodMk (contDiff_const.prodMk (hg j).contDiff))
    (fun _ => contDiff_const) ⟨_, hS⟩ with hT₂
  have e4 : (FramedTangleB.strands v).IsReparam T₂ :=
    FramedTangleB.isReparam_mkOfReparam _ _ _ hS
  have hT₂bb : T₂.IsBlackboard := ⟨fun _ _ _ => rfl, fun j => j.elim0⟩
  -- the straight-line family
  have e3 : B₁.FreeEndIsotopic T₂ := by
    refine FramedTangleB.freeEndIsotopic_of_height_eq hB₁bb hT₂bb ?_ ?_ ?_ ?_ ?_
    · show m * B.width = m
      rw [hw, mul_one]
    · exact hh
    · intro i t ht
      exact (hgeq i ht).symm
    · intro i t ht h
      have e : (deriv (B₁.arc i) t).2.2 = deriv (Z i) t :=
        Curve.deriv_snd_snd (γ := B₁.arc i)
          (((B₁.arc_contDiff i).differentiable (by simp)) t)
      rw [e] at h
      exact absurd h (hZpos i t ht).ne'
    · intro i j t ht t' ht' hheight hne
      by_cases hij : i = j
      · subst hij
        rcases hne with h | h
        · exact absurd rfl h
        · exact absurd ((hZmono i).injOn ht ht' hheight) h
      · left
        show 0 < (m * (B.arc i t).1 - m * (B.arc j t').1) *
          ((1 / 2 + ((i : ℕ) : ℝ)) - (1 / 2 + ((j : ℕ) : ℝ)))
        rw [hfst i t ht, hfst j t' ht']
        rcases lt_or_gt_of_ne hij with h | h
        · have h2 : m * x i < m * x j := mul_lt_mul_of_pos_left (hx h) hmpos
          have h3 : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast h
          exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
        · have h2 : m * x j < m * x i := mul_lt_mul_of_pos_left (hx h) hmpos
          have h3 : ((j : ℕ) : ℝ) < ((i : ℕ) : ℝ) := by exact_mod_cast h
          exact mul_pos (by linarith) (by linarith)
  have e : B.FreeEndIsotopic (FramedTangleB.strands v) :=
    e1.isotopic.freeEndIsotopic.trans (e2.freeEndIsotopic.trans
      (e3.trans e4.symm.fixedEndIsotopic.isotopic.freeEndIsotopic))
  exact (boxValue_eq_of_freeEndIsotopic w b e s t).trans (boxValue_strands w b v s t hs)

/-! ### The functions of the box -/

/-- The derivative of the diffeomorphism `boxTanh` of the line onto `(-1, 1)` is positive. -/
private theorem exists_hasDerivAt_boxTanh (z : ℝ) : ∃ d : ℝ, 0 < d ∧ HasDerivAt boxTanh d z := by
  have hpos : 0 < 1 + z ^ 2 := by positivity
  have hsq : 0 < Real.sqrt (1 + z ^ 2) := Real.sqrt_pos.2 hpos
  have h1 : HasDerivAt (fun z : ℝ => 1 + z ^ 2) (2 * z) z := by
    simpa using ((hasDerivAt_id z).pow 2).const_add 1
  have h2 := (hasDerivAt_id z).div (h1.sqrt hpos.ne') hsq.ne'
  refine ⟨_, ?_, h2⟩
  have h3 : Real.sqrt (1 + z ^ 2) * Real.sqrt (1 + z ^ 2) = 1 + z ^ 2 :=
    Real.mul_self_sqrt hpos.le
  have h4 : 1 * Real.sqrt (1 + z ^ 2) - id z * (2 * z / (2 * Real.sqrt (1 + z ^ 2))) =
      1 / Real.sqrt (1 + z ^ 2) := by
    simp only [id]
    field_simp
    nlinarith [h3]
  rw [h4]
  positivity

/-! ### The collar of parallel bands -/

variable {k : ℕ}

/-- The collar of a clamped parallel band starts on the left edge. -/
theorem collarArc_clampArc_band_zero (hl hr : Fin k → ℝ) (δ θ : ℝ) (j : Fin k) :
    ((collarArc δ θ (clampArc (band hl hr) j) (0, 0)).1.1 : ℝ) = 0 := by
  have h := collarArc_endParam δ θ (clampArc (band hl hr) j) false
  have h' : collarArc δ θ (clampArc (band hl hr) j) (0, 0) = clampArc (band hl hr) j (0, 0) := h
  rw [h', clampArc_zero]
  exact path_fst_coe _ (left_mem_Icc.2 zero_le_one)

/-- The collar of a clamped parallel band ends on the right edge. -/
theorem collarArc_clampArc_band_one (hl hr : Fin k → ℝ) (δ θ : ℝ) (j : Fin k) :
    ((collarArc δ θ (clampArc (band hl hr) j) (1, 0)).1.1 : ℝ) = 1 := by
  have h := collarArc_endParam δ θ (clampArc (band hl hr) j) true
  have h' : collarArc δ θ (clampArc (band hl hr) j) (1, 0) = clampArc (band hl hr) j (1, 0) := h
  rw [h', clampArc_zero]
  exact path_fst_coe _ (right_mem_Icc.2 zero_le_one)

/-- **The value of the collar of parallel arcs.**  Let the `j`-th of `k` parallel bands across
the strip lie at the level `j` and at the height `j` at both ends.  If a framed tangle `B` in
the box is the image of a collar of these bands, clamped, then its value is `1` for equal states
on the two lines and `0` for different states: the arcs of `B` are upward strands over the
points `boxSigmoid j` of the bottom line, with framing vectors which are positive multiples of
`(0, -1, 0)`. -/
theorem boxValue_of_isBoxModel_band (w : Rˣ) (b : Bool) {hl hr : Fin k → ℝ}
    (hL : ∀ j, hl j = ((j : ℕ) : ℝ)) (hR : ∀ j, hr j = ((j : ℕ) : ℝ)) {δ θ : ℝ}
    {c : Fin 0 → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {B : FramedTangleB k 0}
    (hB : IsBoxModel c (fun j => collarArc δ θ (clampArc (band hl hr) j)) B)
    (s t : List ℤˣ) (hs : s.length = k) :
    boxValue (R := R) w b B s t = if s = t then 1 else 0 := by
  obtain ⟨hw, hh, harc, -⟩ := hB
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the heights of the collar
  have hheight : ∀ (j : Fin k) (t u : ℝ),
      (collarArc δ θ (clampArc (band hl hr) j) (t, u)).2 = ((j : ℕ) : ℝ) + 1 / 4 * bandClamp u := by
    intro j t u
    show hl j + (hr j - hl j) * collarParam δ θ t + 1 / 4 * bandClamp u = _
    rw [hL, hR, sub_self, zero_mul, add_zero]
  -- the arcs are graphs over their heights
  have hgraph : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, B.arc j t =
      (boxSigmoid ((j : ℕ) : ℝ), -((1 - boxCut (B.arc j t).2.2) * boxTanh ((j : ℕ) : ℝ)),
        (B.arc j t).2.2) := by
    intro j t ht
    have e := (harc j t ht).1
    have e3 : (B.arc j t).2.2 =
        ((collarArc δ θ (clampArc (band hl hr) j) (t, 0)).1.1 : ℝ) := by
      rw [e]
      rfl
    rw [e3, e]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · show (1 - boxCut _) * boxSigmoid ((j : ℕ) : ℝ) + boxCut _ * boxSigmoid _ = _
      rw [hheight, bandClamp_zero]
      ring_nf
    · show -((1 - boxCut _) * boxTanh _) = _
      rw [hheight, bandClamp_zero, mul_zero, add_zero]
  have hcut : Differentiable ℝ boxCut := contDiff_boxCut.differentiable (by simp)
  have h0 : ∀ j, (B.arc j 0).2.2 = 0 := fun j => by
    rw [(harc j 0 h0I).1]
    exact collarArc_clampArc_band_zero hl hr δ θ j
  have h1 : ∀ j, (B.arc j 1).2.2 = 1 := fun j => by
    rw [(harc j 1 h1I).1]
    exact collarArc_clampArc_band_one hl hr δ θ j
  refine boxValue_eq_of_upward w b B hw hh (x := fun j => boxSigmoid ((j : ℕ) : ℝ))
    (fun i j h => strictMono_boxSigmoid (Nat.cast_lt.2 (Fin.lt_def.1 h)))
    (fun j t ht => by rw [hgraph j t ht]) h0 h1 (fun j t ht => ?_) (fun j t ht => ?_) s t hs
  · refine deriv_arc_snd_snd_pos B.toTangleB j
      (ψ := fun z => (boxSigmoid ((j : ℕ) : ℝ), -((1 - boxCut z) * boxTanh ((j : ℕ) : ℝ)), z))
      ?_ (hgraph j) ?_ ht
    · exact (differentiable_const _).prodMk
        ((((differentiable_const _).sub hcut).mul (differentiable_const _)).neg.prodMk
          differentiable_id)
    · rw [h0 j, h1 j]
      exact zero_lt_one
  · obtain ⟨d, hd, hder⟩ := exists_hasDerivAt_boxTanh (((j : ℕ) : ℝ) + 1 / 4 * bandClamp 0)
    set X : ℝ := ((collarArc δ θ (clampArc (band hl hr) j) (t, 0)).1.1 : ℝ) with hX
    have hclamp : HasDerivAt bandClamp 1 0 :=
      (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq bandClamp_eventuallyEq
    have hin : HasDerivAt (fun u : ℝ => ((j : ℕ) : ℝ) + 1 / 4 * bandClamp u) (1 / 4 * 1) 0 :=
      (hclamp.const_mul (1 / 4)).const_add _
    have hcomp : HasDerivAt (fun u : ℝ => boxTanh (((j : ℕ) : ℝ) + 1 / 4 * bandClamp u))
        (d * (1 / 4 * 1)) 0 :=
      HasDerivAt.comp (h₂ := boxTanh) (h := fun u : ℝ => ((j : ℕ) : ℝ) + 1 / 4 * bandClamp u)
        (0 : ℝ) hder hin
    have hfun : (fun u : ℝ => boxStd (collarArc δ θ (clampArc (band hl hr) j) (t, u))) =
        fun u : ℝ => (boxSigmoid ((j : ℕ) : ℝ),
          -boxTanh (((j : ℕ) : ℝ) + 1 / 4 * bandClamp u), X) := by
      funext u
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      show -boxTanh _ = _
      rw [hheight]
    have hderiv : HasDerivAt
        (fun u : ℝ => boxStd (collarArc δ θ (clampArc (band hl hr) j) (t, u)))
        ((0 : ℝ), -(d * (1 / 4 * 1)), (0 : ℝ)) 0 := by
      rw [hfun]
      exact (hasDerivAt_const _ _).prodMk (hcomp.neg.prodMk (hasDerivAt_const _ _))
    obtain ⟨hc0, hc1⟩ := boxCut_mem_Icc X
    have hlpos : 0 < (1 - boxCut X) * (d / 4) + boxCut X := by
      rcases eq_or_lt_of_le hc0 with h | h
      · rw [← h]
        linarith
      · have : 0 ≤ (1 - boxCut X) * (d / 4) := mul_nonneg (by linarith) (by linarith)
        linarith
    refine ⟨(1 - boxCut X) * (d / 4) + boxCut X, hlpos, ?_⟩
    rw [(harc j t ht).2, boxFrame, hderiv.deriv]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
      ring
    · simp

/-! ### The words of the states of parallel bands -/

/-- An end of the parallel bands is on the left edge exactly when it is the end `t = 0`. -/
theorem isLeftEnd_band_iff (hl hr : Fin k → ℝ) (e : Fin k × Bool) :
    IsLeftEnd (band hl hr) e ↔ e.2 = false := by
  obtain ⟨j, b⟩ := e
  unfold IsLeftEnd
  cases b
  · have h : ((band hl hr j (endParam false, 0)).1.1 : ℝ) = 0 :=
      path_fst_coe _ (left_mem_Icc.2 zero_le_one)
    rw [h]
    simp
  · have h : ((band hl hr j (endParam true, 0)).1.1 : ℝ) = 1 :=
      path_fst_coe _ (right_mem_Icc.2 zero_le_one)
    rw [h]
    simp

/-- The height of the end `t = 0` of the `j`-th parallel band is `hl j`. -/
theorem endHeight_band_false (hl hr : Fin k → ℝ) (j : Fin k) :
    endHeight (band hl hr) (j, false) = hl j := by
  show hl j + (hr j - hl j) * 0 + 1 / 4 * 0 = hl j
  ring

/-- The ends on the left edge of parallel bands whose heights on the left increase with the
band: the ends `t = 0` of the bands, in the order of the bands. -/
theorem leftEnds_band {hl hr : Fin k → ℝ} (hl' : StrictMono hl) :
    leftEnds (band hl hr) = (List.finRange k).map fun j => (j, false) := by
  refine (eq_leftEnds (fun e => ?_) ?_).symm
  · rw [isLeftEnd_band_iff, List.mem_map]
    constructor
    · rintro ⟨j, -, rfl⟩
      rfl
    · intro h
      exact ⟨e.1, List.mem_finRange _, Prod.ext rfl h.symm⟩
  · rw [List.pairwise_map]
    refine (List.pairwise_lt_finRange k).imp fun {j j'} h => ?_
    rw [endHeight_band_false, endHeight_band_false]
    exact hl' h

/-- The word of the states on the left edge of parallel bands whose heights on the left increase
with the band: the states of the ends `t = 0`, in the order of the bands. -/
theorem leftWord_band {hl hr : Fin k → ℝ} (hl' : StrictMono hl) (σ : Fin k → Bool → ℤˣ) :
    leftWord (band hl hr) σ = List.ofFn fun j => σ j false := by
  rw [leftWord, leftEnds_band hl', List.map_map, List.ofFn_eq_map]
  rfl

/-- The word of the states on the right edge of parallel bands whose heights on the right
increase with the band: the states of the ends `t = 1`, in the order of the bands. -/
theorem rightWord_band {hl hr : Fin k → ℝ} {c : Fin 0 → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hpar : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c (band hl hr))
    (hr' : StrictMono hr) (σ : Fin k → Bool → ℤˣ) :
    rightWord (band hl hr) σ = List.ofFn fun j => σ j true := by
  rw [rightWord, rightEnds_band hpar hr', List.map_map, List.ofFn_eq_map]
  rfl

/-! ### The bracket of parallel arcs -/

/-- A bracket has the value `1` on parallel arcs with the same states on the
two edges and `0` on the others: the image in the box of a collar of the arcs is a tangle of
upward strands. -/
theorem IsBracket.arcs {w : Rˣ} {b : Bool}
    {kb : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) → R}
    (h : IsBracket w b kb) {k : ℕ} (η μ : Fin k → ℤˣ) :
    kb (arcs.tangle 1 η μ) = if η = μ then 1 else 0 := by
  set hl : Fin k → ℝ := fun j => (((1 : ℤˣ) : ℤ) : ℝ) * ((j : ℕ) : ℝ) with hhl
  set hr : Fin k → ℝ := fun j => ((j : ℕ) : ℝ) with hhr
  set σ : Fin k → Bool → ℤˣ := fun j e => bif e then μ j else η j with hσ
  have hpar := isTangleParam_band (hl := hl) (hr := hr)
    (fun _ _ h => one_le_abs_units_mul_sub 1 h) (fun _ _ h => one_le_abs_sub h)
    (fun i : Fin 0 => i.elim0)
  have hL : ∀ j, hl j = ((j : ℕ) : ℝ) := fun j => by simp [hhl]
  have hmono : StrictMono hr := fun j j' h => Nat.cast_lt.2 (Fin.lt_def.1 h)
  have hmonoL : StrictMono hl := fun j j' h => by
    rw [hL, hL]
    exact hmono h
  obtain ⟨h', hiso⟩ := hpar.exists_isotopicB_thinBand_clampArc σ (T := arcs.tangle 1 η μ) rfl
    (w := 1 / 2) (by norm_num) le_rfl
  obtain ⟨δ, B, -, hB, hv⟩ :=
    h.2 0 k _ _ σ (1 / 2) h' hpar.isTangleGerm_clampArc (by norm_num)
  rw [h.1 _ _ hiso, hv, (leftWord_clampArc _ σ).1, (leftWord_clampArc _ σ).2,
    leftWord_band hmonoL, rightWord_band hpar hmono,
    boxValue_of_isBoxModel_band w b hL (fun _ => rfl) hB _ _ (List.length_ofFn ..)]
  have e : (List.ofFn fun j => σ j false) = List.ofFn (fun j => σ j true) ↔ η = μ :=
    List.ofFn_inj
  simp only [e]

end Skein.Bigon
