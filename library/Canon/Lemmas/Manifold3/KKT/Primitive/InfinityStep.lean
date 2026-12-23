/-
The correction where both points tend to infinity.
-/
import Canon.Lemmas.Manifold3.KKT.Primitive.Contraction
import Canon.Lemmas.Manifold3.KKT.Primitive.Step
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The correction at the corner at infinity

On the pairs of points near infinity the dilations in the coordinates at infinity contract a
closed tame two-form onto the face where both points are at infinity.  So it is the exterior
derivative of a flat one-form there, and after a correction it vanishes near the corner.

## Main results

* `Manifold3.KKT.IsReducible.exists_infinityCorrection`: the correction.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT

open Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points of three-manifolds. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M]
  {e : E₃ → M} {r : ℝ} {n : ℕ}

/-- The dilation of both points in the coordinates at infinity. -/
def endContraction (e : E₃ → M) (p : (M × M) × ℝ) : M × M :=
  (e (Real.smoothTransition p.2 • endCoord e p.1.1),
    e (Real.smoothTransition p.2 • endCoord e p.1.2))

/-- The pairs of distinct finite points near infinity. -/
def endPairs (e : E₃ → M) (r : ℝ) : Set (M × M) :=
  finitePairs e ∩ (e '' ball 0 r) ×ˢ (e '' ball 0 r)

variable [T2Space M] {o : Orientation (𝓡 3) M} {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  (hs : IsStandardAtInfinity o e r τ)

/-- A tame form is flat along an exchanged polar map if its exchange is flat along the map. -/
theorem IsTame.isFlatAlong_swap {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {m : ℕ}
    {Q : P → M × M} {dom O : Set P} {depth : Fin m → P →L[ℝ] ℝ}
    {α : (p : M × M) → TangentSpace I₂ p [⋀^Fin n]→L[ℝ] ℝ} (h : IsTame e r α)
    (hQ : IsPolarMap e Q dom depth O)
    (hflat : IsFlatAlong I₂ (pullback I₂ I₂ Prod.swap α) Q dom depth) :
    IsFlatAlong I₂ α (Prod.swap ∘ Q) dom depth :=
  hQ.swap.isFlatAlong h.smooth fun q _ _ _ => hQ.isFlatAt_swap_iff.1 (hflat.isFlatAt q)

include hs

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] hs in
/-- The dilations of a vector stay below the radius. -/
theorem norm_dilation_lt (t : ℝ) {w : E₃} (hw : ‖w‖ < r) :
    ‖Real.smoothTransition t • w‖ < r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg t)]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg w) (Real.smoothTransition.le_one t)) hw

omit [T2Space M] in
/-- The dilation is smooth near infinity. -/
theorem contMDiffAt_endContraction {p : M × M} (hp : p ∈ (e '' ball 0 r) ×ˢ (e '' ball 0 r))
    (t : ℝ) : ContMDiffAt (I₂.prod 𝓘(ℝ)) I₂ ∞ (endContraction e) (p, t) := by
  have hl : ContMDiffAt (I₂.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun q : (M × M) × ℝ => Real.smoothTransition q.2) (p, t) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).contMDiff.contMDiffAt.comp _ contMDiffAt_snd
  have key : ∀ f : M × M → M, ContMDiffAt I₂ (𝓡 3) ∞ f p → f p ∈ e '' ball 0 r →
      ContMDiffAt (I₂.prod 𝓘(ℝ)) (𝓡 3) ∞
        (fun q : (M × M) × ℝ => e (Real.smoothTransition q.2 • endCoord e (f q.1))) (p, t) := by
    rintro f hf ⟨w, hw, hwe⟩
    have hwr := mem_ball_zero_iff.1 hw
    have hc : ContMDiffAt I₂ (𝓡 3) ∞ (fun x => endCoord e (f x)) p :=
      (hwe ▸ hs.1.contMDiffAt_endCoord (hs.mem_ball hwr)).comp p hf
    refine ContMDiffAt.comp (g := e) (p, t) ?_
      (hl.smul (ContMDiffAt.comp (g := fun x => endCoord e (f x)) (p, t) hc contMDiffAt_fst))
    refine hs.1.contMDiffAt (hs.mem_ball ?_)
    show ‖Real.smoothTransition t • endCoord e (f p)‖ < r
    rw [← hwe, hs.1.endCoord_apply (hs.mem_ball hwr)]
    exact norm_dilation_lt t hwr
  exact (key _ contMDiffAt_fst hp.1).prodMk (key _ contMDiffAt_snd hp.2)

omit [T2Space M] in
/-- At time one the dilation is the identity. -/
theorem endContraction_one {p : M × M} (hp : p ∈ (e '' ball 0 r) ×ˢ (e '' ball 0 r)) :
    endContraction e (p, 1) = p := by
  obtain ⟨⟨v, hv, hve⟩, ⟨w, hw, hwe⟩⟩ := hp
  obtain ⟨x, y⟩ := p
  obtain rfl : e v = x := hve
  obtain rfl : e w = y := hwe
  simp only [endContraction, Real.smoothTransition.one, one_smul,
    hs.1.endCoord_apply (hs.mem_ball (mem_ball_zero_iff.1 hv)),
    hs.1.endCoord_apply (hs.mem_ball (mem_ball_zero_iff.1 hw))]

omit [T2Space M] in
/-- At positive times it preserves the pairs of distinct finite points. -/
theorem endContraction_mem_finitePairs {p : M × M} (hp : p ∈ endPairs e r) {t : ℝ} (ht : 0 < t) :
    endContraction e (p, t) ∈ finitePairs e := by
  obtain ⟨⟨hne, h1, h2⟩, ⟨v, hv, hve⟩, ⟨w, hw, hwe⟩⟩ := hp
  obtain ⟨x, y⟩ := p
  obtain rfl : e v = x := hve
  obtain rfl : e w = y := hwe
  rw [mem_ball_zero_iff] at hv hw
  have hl : Real.smoothTransition t ≠ 0 := (Real.smoothTransition.pos_of_pos ht).ne'
  simp only [endContraction, hs.1.endCoord_apply (hs.mem_ball hv),
    hs.1.endCoord_apply (hs.mem_ball hw)]
  have hv' := norm_dilation_lt t hv
  have hw' := norm_dilation_lt t hw
  exact ⟨apply_ne_apply hs hv' hw' fun h => hne (congrArg e (smul_right_injective E₃ hl h)),
    apply_ne_infinity hs hv' (smul_ne_zero hl fun h => h1 (congrArg e h)),
    apply_ne_infinity hs hw' (smul_ne_zero hl fun h => h2 (congrArg e h))⟩

omit [T2Space M] in
/-- The open set of the pairs of distinct finite points near infinity. -/
theorem isOpen_endPairs [T2Space M] : IsOpen (endPairs e r) := by
  have h := hs.1.isOpen_image (isOpen_ball (x := (0 : E₃)) (ε := r))
    (ball_subset_ball hs.2.2.1)
  exact (isOpen_finitePairs e).inter (h.prod h)

variable {δ : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ}

/-- The dilations lift into the polar map where both points tend to infinity. -/
theorem hasLiftsFrom_endContraction (h : IsTame e r δ) :
    HasLiftsFrom I₂ (endContraction e) δ (endPairs e r) (ℝ × ℝ × E₃ × E₃) 2 := by
  intro p hp
  have hm := isPolarMap_infinity hs
  set φ := extChartAt I₂ p
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    ((continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p)
      (isOpen_endPairs hs)) (φ p)
    ⟨mem_extChartAt_target p, by rw [mem_preimage, extChartAt_to_inv]; exact hp⟩
  let a : E₃ × E₃ → E₃ := fun z => endCoord e (φ.symm z).1
  let b : E₃ × E₃ → E₃ := fun z => endCoord e (φ.symm z).2
  let R : (E₃ × E₃) × ℝ → ℝ × ℝ × E₃ × E₃ := fun y =>
    (Real.smoothTransition y.2, 1, a y.1, b y.1 - a y.1)
  have hab : ∀ z ∈ ball (φ p) ε, ‖a z‖ < r ∧ ‖b z‖ < r ∧ a z ≠ 0 ∧ b z ≠ 0 ∧ a z ≠ b z ∧
      e (a z) = (φ.symm z).1 ∧ e (b z) = (φ.symm z).2 ∧
      ContDiffAt ℝ ∞ a z ∧ ContDiffAt ℝ ∞ b z := by
    intro z hz
    obtain ⟨hzt, ⟨hne, h1, h2⟩, ⟨v, hv, hve⟩, ⟨w, hw, hwe⟩⟩ := hball hz
    rw [mem_ball_zero_iff] at hv hw
    have hz' : ContMDiffAt 𝓘(ℝ, E₃ × E₃) I₂ ∞ φ.symm z :=
      (contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds hzt)
    have hav : a z = v := by
      show endCoord e (φ.symm z).1 = v
      rw [← hve, hs.1.endCoord_apply (hs.mem_ball hv)]
    have hbw : b z = w := by
      show endCoord e (φ.symm z).2 = w
      rw [← hwe, hs.1.endCoord_apply (hs.mem_ball hw)]
    refine ⟨hav ▸ hv, hbw ▸ hw, ?_, ?_, ?_, by rw [hav, hve], by rw [hbw, hwe], ?_, ?_⟩
    · exact fun h' => h1 (hve.symm.trans (congrArg e (hav.symm.trans h')))
    · exact fun h' => h2 (hwe.symm.trans (congrArg e (hbw.symm.trans h')))
    · exact fun h' => hne (hve.symm.trans ((congrArg e (by rw [← hav, h', hbw])).trans hwe))
    · exact contMDiffAt_iff_contDiffAt.1
        ((hve ▸ hs.1.contMDiffAt_endCoord (hs.mem_ball hv)).comp z (hz'.fst))
    · exact contMDiffAt_iff_contDiffAt.1
        ((hwe ▸ hs.1.contMDiffAt_endCoord (hs.mem_ball hw)).comp z (hz'.snd))
  refine ⟨infinityMap e, infinityDomain r, twoDepths _, ball (φ p) ε, R,
    mem_ball_self hε, hball, h.isFlatAlong_infinity hs, hm.nonneg, hm.mdifferentiableAt,
    { isOpen := isOpen_ball
      convex := convex_ball _ _
      mem_dom_iff := fun z _ => ⟨fun _ i => i.elim0, fun _ => mem_univ z⟩
      smooth := fun y hy => ?_
      mapsTo := fun z hz _ t => ?_
      pos := fun z _ _ t ht j => ?_
      apply_eq := fun z hz _ t _ => ?_
      collapse := fun z _ _ t ht => ⟨0, Real.smoothTransition.zero_of_nonpos ht⟩
      face := fun i => i.elim0 }⟩
  · obtain ⟨-, -, -, -, -, -, -, ha, hb⟩ := hab y.1 hy.1
    exact (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).contDiffAt.comp y
      contDiffAt_snd).prodMk (contDiffAt_const.prodMk ((ha.comp y contDiffAt_fst).prodMk
        ((hb.comp y contDiffAt_fst).sub (ha.comp y contDiffAt_fst))))).contDiffWithinAt
  · obtain ⟨h1, h2, h3, h4, h5, -⟩ := hab z hz
    have hab' : a z + (1 : ℝ) • (b z - a z) = b z := by rw [one_smul, add_sub_cancel]
    refine ⟨Real.smoothTransition.nonneg t, zero_le_one, h3, sub_ne_zero.2 h5.symm, ?_,
      norm_dilation_lt t h1, ?_⟩
    · show a z + (1 : ℝ) • (b z - a z) ≠ 0
      rw [hab']
      exact h4
    · show ‖Real.smoothTransition t • (a z + (1 : ℝ) • (b z - a z))‖ < r
      rw [hab']
      exact norm_dilation_lt t h2
  · fin_cases j
    exacts [Real.smoothTransition.pos_of_pos ht, one_pos]
  · show (e (Real.smoothTransition t • a z),
      e (Real.smoothTransition t • (a z + (1 : ℝ) • (b z - a z)))) = endContraction e (φ.symm z, t)
    rw [one_smul, add_sub_cancel]
    rfl

omit [T2Space M] in
/-- The dilations lift into a polar map made of dilations of two vectors. -/
theorem isLift_endContraction {Q : ℝ × ℝ × E₃ × E₃ → M × M}
    {dom O U : Set (ℝ × ℝ × E₃ × E₃)} {f g : ℝ × E₃ × E₃ → E₃}
    (hQ : IsPolarMap e Q dom (twoDepths _) O)
    (hfg : Q = fun x => (e (x.1 • f x.2), e (x.1 • g x.2)))
    (hO : ∀ x ∈ O, ‖x.1 • f x.2‖ < r ∧ ‖x.1 • g x.2‖ < r)
    (hscale : ∀ x ∈ O, ∀ t : ℝ, (Real.smoothTransition t * x.1, x.2) ∈ O)
    (hU : IsOpen U) (hUc : Convex ℝ U) (hUO : U ⊆ O) :
    IsLift (endContraction e) Q dom (twoDepths _) Q dom (twoDepths _) U
      fun y => (Real.smoothTransition y.2 * y.1.1, y.1.2) := by
  refine
    { isOpen := hU
      convex := hUc
      mem_dom_iff := fun x hx => ⟨fun h => ((hQ.mem_iff x).1 h).2,
        fun h => (hQ.mem_iff x).2 ⟨hUO hx, h⟩⟩
      smooth := ?_
      mapsTo := fun x hx hd t => ?_
      pos := fun x _ hp t ht j => ?_
      apply_eq := fun x hx hp t _ => ?_
      collapse := fun x _ _ t ht => ⟨0, show Real.smoothTransition t * x.1 = 0 by
        rw [Real.smoothTransition.zero_of_nonpos ht, zero_mul]⟩
      face := fun i => ⟨i, fun x _ h0 t => ?_⟩ }
  · exact ((((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp contDiff_snd).mul
      contDiff_fst.fst).prodMk contDiff_fst.snd).contDiffOn
  · refine (hQ.mem_iff _).2 ⟨hscale x (hUO hx) t, fun j => ?_⟩
    fin_cases j
    · exact mul_nonneg (Real.smoothTransition.nonneg t) (hQ.nonneg x hd 0)
    · exact hQ.nonneg x hd 1
  · fin_cases j
    · exact mul_pos (Real.smoothTransition.pos_of_pos ht) (hp 0)
    · exact hp 1
  · obtain ⟨h1, h2⟩ := hO x (hUO hx)
    subst hfg
    simp only [endContraction, hs.1.endCoord_apply (hs.mem_ball h1),
      hs.1.endCoord_apply (hs.mem_ball h2), smul_smul]
  · fin_cases i
    · exact show Real.smoothTransition t * x.1 = 0 by rw [show x.1 = 0 from h0, mul_zero]
    · exact h0

/-- **The primitive near infinity is flat along the cone maps.** -/
theorem isFlatAt_endPrimitive (hδ : IsTame e r δ) {Q : ℝ × ℝ × E₃ × E₃ → M × M}
    {dom O : Set (ℝ × ℝ × E₃ × E₃)} {f g : ℝ × E₃ × E₃ → E₃}
    (hQ : IsPolarMap e Q dom (twoDepths _) O)
    (hfg : Q = fun x => (e (x.1 • f x.2), e (x.1 • g x.2)))
    (hO : ∀ x ∈ O, ‖x.1 • f x.2‖ < r ∧ ‖x.1 • g x.2‖ < r)
    (hscale : ∀ x ∈ O, ∀ t : ℝ, (Real.smoothTransition t * x.1, x.2) ∈ O)
    (hflat : IsFlatAlong I₂ δ Q dom (twoDepths _)) {q : ℝ × ℝ × E₃ × E₃} (hq : q ∈ dom) :
    IsFlatAt I₂ (contractionPrimitive I₂ (endContraction e) δ) Q dom (twoDepths _) q := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hQ.isOpen q ((hQ.mem_iff q).1 hq).1
  obtain ⟨v, hv⟩ := hQ.exists_inward
  have hH : ∀ x ∈ endPairs e r, ∀ t : ℝ,
      MDifferentiableAt (I₂.prod 𝓘(ℝ)) I₂ (endContraction e) (x, t) :=
    fun x hx t => (contMDiffAt_endContraction hs hx.2 t).mdifferentiableAt (by simp)
  have hlim : Tendsto (fun s : ℝ => q + s • v) (𝓝[>] 0) (𝓝 q) := by
    have hc : Continuous fun s : ℝ => q + s • v := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨s, hsb, hs0⟩ := ((hlim.eventually (ball_mem_nhds q hε)).and self_mem_nhdsWithin).exists
  refine isFlatAt_contractionPrimitive
    (isSmoothFormOn_contractedForm hH (hasLiftsFrom_endContraction hs hδ))
    (isLift_endContraction hs hQ hfg hO hscale isOpen_ball (convex_ball q ε) hball)
    hflat hQ.nonneg hQ.mdifferentiableAt hH (fun x hx hp => ⟨⟨hQ.mapsTo x (hball hx) hp, ?_⟩,
      (hQ.smooth x (hball hx)).mdifferentiableAt (by simp)⟩) (mem_ball_self hε)
    ⟨q + s • v, hsb, fun i => ?_⟩
  · obtain ⟨h1, h2⟩ := hO x (hball hx)
    subst hfg
    exact ⟨mem_image_of_mem e (mem_ball_zero_iff.2 h1), mem_image_of_mem e (mem_ball_zero_iff.2 h2)⟩
  · rw [map_add, map_smul, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (hQ.nonneg q hq i) (mul_pos hs0 (hv i))

/-- The primitive is flat along both maps at infinity, both ways. -/
theorem isFlatBothWays_endPrimitive (hδ : IsTame e r δ) :
    (∀ q ∈ infinityDomain r, IsFlatBothWays (contractionPrimitive I₂ (endContraction e) δ)
      (infinityMap e) (infinityDomain r) (twoDepths _) q) ∧
    ∀ q ∈ fasterDomain r, IsFlatBothWays (contractionPrimitive I₂ (endContraction e) δ)
      (fasterMap e) (fasterDomain r) (twoDepths _) q := by
  have hi := isPolarMap_infinity hs
  have hf := isPolarMap_faster hs
  have hl : ∀ {s : ℝ} {w : E₃} (t : ℝ), ‖s • w‖ < r → ‖(Real.smoothTransition t * s) • w‖ < r :=
    fun {s w} t h => by
      rw [← smul_smul]
      exact norm_dilation_lt t h
  have hsi : ∀ x ∈ infinityOpen r, ∀ t : ℝ,
      ((Real.smoothTransition t * x.1, x.2) : ℝ × ℝ × E₃ × E₃) ∈ infinityOpen r :=
    fun x hx t => ⟨hx.1, hl t hx.2.1, hl t hx.2.2⟩
  have hsf : ∀ x ∈ fasterOpen r, ∀ t : ℝ,
      ((Real.smoothTransition t * x.1, x.2) : ℝ × ℝ × E₃ × E₃) ∈ fasterOpen r := by
    refine fun x hx t => ⟨hx.1, ?_, hl t hx.2.2⟩
    show ‖(Real.smoothTransition t * x.1 * x.2.1) • x.2.2.1‖ < r
    rw [mul_assoc]
    exact hl t hx.2.1
  have hOf : ∀ x ∈ fasterOpen r, ‖x.1 • x.2.1 • x.2.2.1‖ < r ∧ ‖x.1 • x.2.2.2‖ < r :=
    fun x hx => ⟨by rw [smul_smul]; exact hx.2.1, hx.2.2⟩
  have hfe : fasterMap e = fun x => (e (x.1 • x.2.1 • x.2.2.1), e (x.1 • x.2.2.2)) := by
    funext x
    rw [smul_smul]
    rfl
  refine ⟨fun q hq => ⟨?_, ?_⟩, fun q hq => ⟨?_, ?_⟩⟩
  · exact isFlatAt_endPrimitive hs hδ hi (f := fun p => p.2.1) (g := fun p => p.2.1 + p.1 • p.2.2)
      rfl (fun x hx => hx.2) hsi (hδ.isFlatAlong_infinity hs) hq
  · exact isFlatAt_endPrimitive hs hδ hi.swap (f := fun p => p.2.1 + p.1 • p.2.2)
      (g := fun p => p.2.1) rfl (fun x hx => ⟨hx.2.2, hx.2.1⟩) hsi
      (hδ.isFlatAlong_swap hi ((hδ.swap hs).isFlatAlong_infinity hs)) hq
  · exact isFlatAt_endPrimitive hs hδ hf (f := fun p => p.1 • p.2.1) (g := fun p => p.2.2)
      hfe hOf hsf (hδ.isFlatAlong_faster hs) hq
  · exact isFlatAt_endPrimitive hs hδ hf.swap (f := fun p => p.2.2) (g := fun p => p.1 • p.2.1)
      (by rw [hfe]; rfl) (fun x hx => ⟨(hOf x hx).2, (hOf x hx).1⟩) hsf
      (hδ.isFlatAlong_swap hf ((hδ.swap hs).isFlatAlong_faster hs)) hq

/-- **The correction at the corner at infinity.** -/
theorem IsReducible.exists_infinityCorrection (h : IsReducible e r δ) :
    ∃ μ δ', IsCorrection e r δ μ δ' ∧
      ∀ p ∈ finitePairs e, p.1 ∈ e '' ball 0 (r / 4) → p.2 ∈ e '' ball 0 (r / 4) → δ' p = 0 := by
  have hr := hs.2.1
  set V := endPairs e r
  have hV : IsOpen V := isOpen_endPairs hs
  set B := e '' ball 0 r
  have hB : IsOpen B := hs.1.isOpen_image isOpen_ball (ball_subset_ball hs.2.2.1)
  have hHs : ∀ x ∈ V, ∀ t : ℝ, ContMDiffAt (I₂.prod 𝓘(ℝ)) I₂ ∞ (endContraction e) (x, t) :=
    fun x hx t => contMDiffAt_endContraction hs hx.2 t
  set μ₁ := contractionPrimitive I₂ (endContraction e) δ
  have hσ := isSmoothFormOn_contractedForm
    (fun x hx t => (hHs x hx t).mdifferentiableAt (by simp))
    (hasLiftsFrom_endContraction hs h.tame)
  have hμ : IsSmoothFormOn I₂ V μ₁ := isSmoothFormOn_contractionPrimitive hV hσ
  have hμd : ∀ p ∈ V, Manifold.extDeriv I₂ μ₁ p = δ p := fun p hp =>
    extDeriv_contractionPrimitive hV hHs (fun x hx => endContraction_one hs hx.2) hσ
      (extDeriv_contractedForm hV hHs (fun x hx t ht => endContraction_mem_finitePairs hs hx ht)
        h.tame.smooth h.closed hσ) hp
  let b : ContDiffBump (0 : E₃) := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hb : ∀ w ∈ ball (0 : E₃) 1, w ∉ closedBall (0 : E₃) (r / 2) → b w = 0 := fun w _ hw => by
    refine b.zero_of_le_dist ?_
    rw [mem_closedBall, not_le] at hw
    exact hw.le
  have hR : r / 2 < 1 := by linarith [hs.2.2.1]
  set ψ := endExtension e (fun w => b w)
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ := fun x =>
    hs.1.contMDiffAt_endExtension hR hb fun w _ _ => b.contDiffAt
  have hψ0 : ∀ x, x ∉ e '' closedBall 0 (r / 2) → ψ x = 0 := fun x hx =>
    (hs.1.endExtension_eventuallyEq_zero hR hb hx).self_of_nhds
  set χ : M × M → ℝ := fun p => ψ p.1 * ψ p.2
  have hχ : ContMDiff I₂ 𝓘(ℝ, ℝ) ∞ χ := (hψ.comp contMDiff_fst).mul (hψ.comp contMDiff_snd)
  have hsupp : tsupport χ ⊆ B ×ˢ B := by
    refine (closure_minimal (t := (e '' closedBall 0 (r / 2)) ×ˢ (e '' closedBall 0 (r / 2)))
      (fun p hp => ⟨?_, ?_⟩)
      ((hs.1.isClosed_image_closedBall hR).prod (hs.1.isClosed_image_closedBall hR))).trans
      (prod_mono (image_mono (closedBall_subset_ball (half_lt_self hr)))
        (image_mono (closedBall_subset_ball (half_lt_self hr))))
    · by_contra hc
      exact hp (show ψ p.1 * ψ p.2 = 0 by rw [hψ0 _ hc, zero_mul])
    · by_contra hc
      exact hp (show ψ p.1 * ψ p.2 = 0 by rw [hψ0 _ hc, mul_zero])
  set γ := fun p => χ p • μ₁ p
  have hγ : IsSmoothFormOn I₂ (finitePairs e) γ := hμ.fun_smul hχ hsupp
  obtain ⟨hi, hf⟩ := isFlatBothWays_endPrimitive hs h.tame
  have hcut : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {m : ℕ} {Q : P → M × M}
      {dom O : Set P} {depth : Fin m → P →L[ℝ] ℝ} {q : P}, IsPolarMap e Q dom depth O → q ∈ dom →
      (Q q ∈ B ×ˢ B → IsFlatBothWays μ₁ Q dom depth q) → IsFlatBothWays δ Q dom depth q →
      IsFlatBothWays γ Q dom depth q ∧
        IsFlatBothWays (Manifold.extDeriv I₂ γ) Q dom depth q := by
    intro P _ _ m Q dom O depth q hQ hq h1 h2
    have hev : ∀ {Q : P → M × M}, IsPolarMap e Q dom depth O → Q q ∈ tsupport χ →
        ∀ᶠ x in 𝓝 q, x ∈ dom → (∀ i, 0 < depth i x) → Q x ∈ V := fun {Q} hQ hmem =>
      ((hQ.eventually_smooth hq).self_of_nhds.continuousAt.eventually
        ((hB.prod hB).eventually_mem (hsupp hmem))).mono fun x hx hxd hp =>
          ⟨hQ.mapsTo x ((hQ.mem_iff x).1 hxd).1 hp, hx⟩
    have c1 := IsFlatAt.cutoff hχ hμ hμd (hQ.eventually_smooth hq) fun hmem =>
      ⟨(h1 (hsupp hmem)).1, h2.1, hev hQ hmem⟩
    have c2 := IsFlatAt.cutoff hχ hμ hμd (hQ.swap.eventually_smooth hq) fun hmem =>
      ⟨(h1 ⟨(hsupp hmem).2, (hsupp hmem).1⟩).2, h2.2, hev hQ.swap hmem⟩
    exact ⟨⟨c1.1, c2.1⟩, c1.2, c2.2⟩
  have hdiag : ∀ x₀ : M, ∀ q ∈ diagonalDomain e x₀, q.2.1 = 0 →
      diagonalMap x₀ q ∈ B ×ˢ B →
      IsFlatBothWays μ₁ (diagonalMap x₀) (diagonalDomain e x₀) diagonalDepth q := by
    rintro x₀ ⟨z, t, u⟩ hq (rfl : t = 0) ⟨⟨w, hw, hwe⟩, -⟩
    have hO := ((isPolarMap_diagonal e x₀).mem_iff _).1 hq
    exact ⟨isFlatAt_diagonal_of_infinity hs (ς := id) contMDiff_id hO.1 (mem_ball_zero_iff.1 hw)
        hwe.symm fun p hp => (hi p hp).1,
      isFlatAt_diagonal_of_infinity hs contMDiff_swap hO.1 (mem_ball_zero_iff.1 hw) hwe.symm
        fun p hp => (hi p hp).2⟩
  have hfirst : ∀ x₀ : M, ∀ q ∈ firstDomain e r x₀, q.1 = 0 →
      firstMap e x₀ q ∈ B ×ˢ B →
      IsFlatBothWays μ₁ (firstMap e x₀) (firstDomain e r x₀) (firstDepth _) q := by
    rintro x₀ ⟨s, α, z⟩ hq (rfl : s = 0) ⟨-, ⟨w, hw, hwe⟩⟩
    have hO := ((isPolarMap_first hs x₀).mem_iff _).1 hq
    exact ⟨isFlatAt_first_of_faster hs (ς := id) contMDiff_id hO.1 (mem_ball_zero_iff.1 hw)
        hwe.symm fun p hp => (hf p hp).1,
      isFlatAt_first_of_faster hs contMDiff_swap hO.1 (mem_ball_zero_iff.1 hw) hwe.symm
        fun p hp => (hf p hp).2⟩
  have hd := fun x₀ q hq h0 => hcut (isPolarMap_diagonal e x₀) hq (hdiag x₀ q hq h0)
    (h.tame.diagonal x₀ q hq h0)
  have h1 := fun x₀ q hq h0 => hcut (isPolarMap_first hs x₀) hq (hfirst x₀ q hq h0)
    (h.tame.first x₀ q hq h0)
  have h2 := fun q hq h0 => hcut (isPolarMap_infinity hs) hq (fun _ => hi q hq)
    (h.tame.infinity q hq h0)
  have h3 := fun q hq h0 => hcut (isPolarMap_faster hs) hq (fun _ => hf q hq)
    (h.tame.faster q hq h0)
  refine ⟨_, _, h.isCorrection_antisymmetrisation hs
    ⟨hγ, fun x q a b => (hd x q a b).1, fun x q a b => (h1 x q a b).1,
      fun q a b => (h2 q a b).1, fun q a b => (h3 q a b).1⟩
    ⟨hγ.extDeriv (isOpen_finitePairs e), fun x q a b => (hd x q a b).2,
      fun x q a b => (h1 x q a b).2, fun q a b => (h2 q a b).2, fun q a b => (h3 q a b).2⟩
    (1 / 2), ?_⟩
  set N := finitePairs e ∩ (e '' ball 0 (r / 4)) ×ˢ (e '' ball 0 (r / 4))
  have hB' : IsOpen (e '' ball 0 (r / 4)) :=
    hs.1.isOpen_image isOpen_ball (ball_subset_ball (by linarith [hs.2.2.1]))
  have hone : ∀ x ∈ e '' ball 0 (r / 4), ψ x = 1 := by
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_ball_zero_iff] at hw
    rw [show ψ (e w) = b w from hs.1.endExtension_apply _ (hs.mem_ball (hw.trans (by linarith)))]
    exact b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hw.le)
  have hdγ : ∀ p ∈ N, Manifold.extDeriv I₂ γ p = δ p := by
    intro p hp
    have hsub : ball (0 : E₃) (r / 4) ⊆ ball 0 r := ball_subset_ball (by linarith)
    rw [extDeriv_congr_of_eqOn ((isOpen_finitePairs e).inter (hB'.prod hB'))
      (fun y hy => show χ y • μ₁ y = μ₁ y by
        rw [show χ y = 1 by simp only [χ, hone _ hy.2.1, hone _ hy.2.2, mul_one], one_smul]) hp,
      hμd p ⟨hp.1, image_mono hsub hp.2.1, image_mono hsub hp.2.2⟩]
  intro p hp hp1 hp2
  have hswap : pullback I₂ I₂ Prod.swap (Manifold.extDeriv I₂ γ) p =
      pullback I₂ I₂ Prod.swap δ p := by
    refine ContinuousAlternatingMap.ext fun (v : Fin 2 → E₃ × E₃) => ?_
    rw [pullback_swap_apply, pullback_swap_apply, hdγ p.swap ⟨swap_mem_finitePairs hp, hp2, hp1⟩]
  simp only [Pi.sub_apply, Pi.smul_apply]
  rw [hswap, h.antisymm p hp, hdγ p ⟨hp, hp1, hp2⟩, sub_neg_eq_add]
  module

end Manifold3.KKT

end
