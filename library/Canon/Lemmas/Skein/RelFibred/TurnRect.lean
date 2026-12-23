/-
Turning a rectangle of a collared relative framed link about its centre line, away from the
collars: the turned rectangles.
-/
import Canon.Lemmas.Skein.RelFibred.TurnWindow
import Canon.Lemmas.Skein.Relative.IsoNarrow

/-!
# Turning a rectangle about its centre line: the turned rectangles

Let `b`, `a` parametrise a relative framed link in a fibred three-manifold over a surface, with
ends in standard position and collars of size `δ₀`, whose centre lines have regular shadows.
`Skein.RelFibred.exists_turn_window` turns a rectangle `a j`, narrowed to a small constant
width, over the window `δ₀ / 2 ≤ σ ≤ 1 - δ₀ / 2` of its centre line.  Here the turned pieces
are glued to the rest of the rectangle, narrowed by a taper which is the constant width on
`[5 δ₀ / 8, 1 - 5 δ₀ / 8]`: the result is a smooth family of maps of the rectangle which does
not move near the two ends, starts at the narrowed rectangle, keeps the centre line, is
immersed along the centre line and near the ends, and ends at a map whose twist function has
only simple zeros.

## Main results

* `Skein.RelFibred.twistDet_eq_mul_of_eventually_eq_narrow`,
  `Skein.RelFibred.deriv_twistDet_eq_mul_of_eventually_eq_narrow`: the twist function of a
  germ narrowed by a width function.
* `Skein.RelFibred.exists_turn_rect`: the family of turned rectangles.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred KRel SurfaceDiagram Diagram Reidemeister

section Narrow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {N N' : ℕ} {g : Fin N → ℝ × ℝ → M}
  {g' : Fin N' → ℝ × ℝ → M} {x : Fin N} {x' : Fin N'} {w : ℝ → ℝ} {σ : ℝ}

omit [TopologicalSpace M] in
/-- The twist function of a germ which near a parameter is another germ narrowed by a width
function is the width times the twist function of the other germ. -/
theorem twistDet_eq_mul_of_eventually_eq_narrow
    (hev : ∀ᶠ s in 𝓝 σ, ∀ᶠ t in 𝓝 (0 : ℝ), g x (s, t) = g' x' (s, w s * t)) :
    twistDet p e g x σ = w σ * twistDet p e g' x' σ := by
  have h1 : twistDet p e g x σ =
      twistDet p e (fun (_ : Fin 1) (q : ℝ × ℝ) => g' x' (q.1, w q.1 * q.2)) 0 σ :=
    twistDet_eq_of_eventually_eventually_eq
      (g := fun (_ : Fin 1) (q : ℝ × ℝ) => g' x' (q.1, w q.1 * q.2)) (i := 0) hev
  rw [h1]
  unfold twistDet
  simp only [mul_zero]
  rw [deriv_comp_mul_left (w σ) (fun t => e (p (g' x' (σ, t)))) 0, mul_zero, planeDet_smul_right]

omit [TopologicalSpace M] in
/-- The derivative of the twist function at a zero of a germ which near a parameter is another
germ narrowed by a width function. -/
theorem deriv_twistDet_eq_mul_of_eventually_eq_narrow (hw : DifferentiableAt ℝ w σ)
    (hw0 : w σ ≠ 0)
    (hev : ∀ᶠ s in 𝓝 σ, ∀ᶠ t in 𝓝 (0 : ℝ), g x (s, t) = g' x' (s, w s * t))
    (h0 : twistDet p e g' x' σ = 0) :
    deriv (twistDet p e g x) σ = w σ * deriv (twistDet p e g' x') σ := by
  have h1 : twistDet p e g x =ᶠ[𝓝 σ] fun s => w s * twistDet p e g' x' s := by
    filter_upwards [hev.eventually_nhds] with s hs
    exact twistDet_eq_mul_of_eventually_eq_narrow hs
  rw [h1.deriv_eq, deriv_mul_of_eq_zero hw hw0 h0]

end Narrow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanHalfSpace 2) F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {δ₀ : ℝ} {n m : ℕ}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- **Turning a rectangle about its centre line.**  Let `b`, `a` parametrise a relative framed
link with ends in standard position and collars of size `δ₀`, whose centre lines have regular
shadows, and let `a j` be one of its rectangles.  Then for every small `ε₁ > 0` and every taper
`w₁` which is `ε₁` on `[5 δ₀ / 8, 1 - 5 δ₀ / 8]` there is a family `A u` of maps of the
rectangle, jointly smooth in the time and the parameters, such that: outside
`(3 δ₀ / 4, 1 - 3 δ₀ / 4)`, and everywhere at the time `0`, it is the rectangle `a j` narrowed
by `w₁`; its centre line is the centre line of `a j` at all times; it is immersed along the
centre line and outside `[3 δ₀ / 4, 1 - 3 δ₀ / 4]`; and at the time `1` the zeros of its twist
function are simple, in every fibre chart. -/
theorem exists_turn_rect (hp : IsSmoothlyFibred o p) (hps : IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) (h : IsRelLinkParam I univ ξ b a) (hcol : IsCollared s χ δ₀ a)
    (hreg : IsRegularOverOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) univ)
    (j : Fin m) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε₁ ∈ Ioc 0 ε₀, ∀ w₁ : ℝ → ℝ, IsTaper 1 w₁ →
      (∀ σ ∈ Icc (5 * δ₀ / 8) (1 - 5 * δ₀ / 8), w₁ σ = ε₁) →
      ∃ A : ℝ → ℝ × ℝ → W,
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => A q.1 q.2)
          (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)) ∧
        (∀ u, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
          q.1 ∉ Ioo (3 * δ₀ / 4) (1 - 3 * δ₀ / 4) → A u q = a j (q.1, w₁ q.1 * q.2)) ∧
        (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, A 0 q = a j (q.1, w₁ q.1 * q.2)) ∧
        (∀ u, ∀ σ ∈ Icc (0 : ℝ) 1, A u (σ, 0) = a j (σ, 0)) ∧
        (∀ u, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
          q.2 = 0 ∨ q.1 < 3 * δ₀ / 4 ∨ 1 - 3 * δ₀ / 4 < q.1 →
          Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (A u) (Icc 0 1 ×ˢ Icc (-1) 1) q)) ∧
        ∀ e ψ, IsFibreChart o p e ψ → ∀ σ ∈ Icc (0 : ℝ) 1, p (a j (σ, 0)) ∈ e.source →
          twistDet p e (fun _ : Fin 1 => A 1) 0 σ = 0 →
          deriv (twistDet p e (fun _ : Fin 1 => A 1) 0) σ ≠ 0 := by
  classical
  obtain ⟨ε₀, hε₀, hwin⟩ := exists_turn_window hp hps hst h hcol hreg j
  refine ⟨ε₀, hε₀, fun ε₁ hε₁ w₁ ht₁ hw₁ => ?_⟩
  obtain ⟨Fw, hFwsm, hFwoff, hFw0, hFwcore, hFwimm, hFwtw⟩ := hwin ε₁ hε₁
  have hba : IsRelBandGerm I s χ δ₀ b a := h.isRelBandGerm hst hcol
  have hδ₀ : 0 < δ₀ := hcol.1
  have hδ₀' : δ₀ < 1 / 2 := hcol.2.1
  have hnar : IsRelLinkParam I univ ξ (thinBand 1 b) (narrowArc (fun _ => w₁) a) :=
    h.narrow_of_isTaper ht₁
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ → ℝ × ℝ → W, A = fun u q =>
      if q.1 ∈ Ioo (5 * δ₀ / 8) (1 - 5 * δ₀ / 8) then Fw (u, q)
      else a j (q.1, w₁ q.1 * q.2) := ⟨_, rfl⟩
  have hAin : ∀ u q, q.1 ∈ Ioo (5 * δ₀ / 8) (1 - 5 * δ₀ / 8) → A u q = Fw (u, q) := by
    intro u q hq
    rw [hAdef]
    exact if_pos hq
  have hAout : ∀ u q, q.1 ∉ Ioo (5 * δ₀ / 8) (1 - 5 * δ₀ / 8) →
      A u q = a j (q.1, w₁ q.1 * q.2) := by
    intro u q hq
    rw [hAdef]
    exact if_neg hq
  have hwinI : ∀ σ ∈ Ioo (5 * δ₀ / 8) (1 - 5 * δ₀ / 8), σ ∈ Ioo (δ₀ / 2) (1 - δ₀ / 2) :=
    fun σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hA2 : ∀ u, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      q.1 ∉ Ioo (3 * δ₀ / 4) (1 - 3 * δ₀ / 4) → A u q = a j (q.1, w₁ q.1 * q.2) := by
    intro u q hq hq'
    by_cases hin : q.1 ∈ Ioo (5 * δ₀ / 8) (1 - 5 * δ₀ / 8)
    · rw [hAin u q hin, hw₁ q.1 ⟨hin.1.le, hin.2.le⟩]
      exact hFwoff u q.1 (Ioo_subset_Icc_self (hwinI _ hin)) hq' q.2 hq.2
    · exact hAout u q hin
  have hA4 : ∀ u, ∀ σ ∈ Icc (0 : ℝ) 1, A u (σ, 0) = a j (σ, 0) := by
    intro u σ hσ
    by_cases hin : σ ∈ Ioo (5 * δ₀ / 8) (1 - 5 * δ₀ / 8)
    · rw [hAin u (σ, 0) hin]
      exact hFwcore u σ (Ioo_subset_Icc_self (hwinI _ hin))
    · rw [hAout u (σ, 0) hin, mul_zero]
  have hside : ∀ σ : ℝ, σ ∉ Ioo (5 * δ₀ / 8) (1 - 5 * δ₀ / 8) →
      σ < 3 * δ₀ / 4 ∨ 1 - 3 * δ₀ / 4 < σ := by
    intro σ hσ
    by_contra hc
    rw [not_or, not_lt, not_lt] at hc
    exact hσ ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hsideOpen : IsOpen {σ : ℝ | σ < 3 * δ₀ / 4 ∨ 1 - 3 * δ₀ / 4 < σ} :=
    isOpen_Iio.union isOpen_Ioi
  have hsideNot : ∀ σ : ℝ, σ < 3 * δ₀ / 4 ∨ 1 - 3 * δ₀ / 4 < σ →
      σ ∉ Ioo (3 * δ₀ / 4) (1 - 3 * δ₀ / 4) := by
    intro σ hσ hc
    rcases hσ with h1 | h1
    · linarith [hc.1]
    · linarith [hc.2]
  refine ⟨A, ?_, hA2, ?_, hA4, ?_, ?_⟩
  · -- smoothness
    intro x hx
    by_cases hin : x.2.1 ∈ Ioo (5 * δ₀ / 8) (1 - 5 * δ₀ / 8)
    · have hev : (fun q : ℝ × ℝ × ℝ => A q.1 q.2) =ᶠ[𝓝 x] Fw := by
        filter_upwards [(isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)).mem_nhds hin]
          with q hq
        exact hAin q.1 q.2 hq
      exact ((hFwsm x).congr_of_eventuallyEq hev).contMDiffWithinAt
    · have hnsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
          (fun q : ℝ × ℝ × ℝ => narrowArc (fun _ => w₁) a j q.2)
          (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
        (hnar.2.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2
      refine (hnsm x hx).congr_of_eventuallyEq ?_ (hA2 x.1 x.2 hx.2 (hsideNot _ (hside _ hin)))
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((hsideOpen.preimage
        (continuous_fst.comp continuous_snd)).mem_nhds (hside _ hin)), self_mem_nhdsWithin]
        with q hqU hq
      exact hA2 q.1 q.2 hq.2 (hsideNot _ hqU)
  · -- the time `0`
    intro q hq
    by_cases hin : q.1 ∈ Ioo (5 * δ₀ / 8) (1 - 5 * δ₀ / 8)
    · rw [hAin 0 q hin, hw₁ q.1 ⟨hin.1.le, hin.2.le⟩]
      exact hFw0 q.1 (Ioo_subset_Icc_self (hwinI _ hin)) q.2 hq.2
    · exact hAout 0 q hin
  · -- immersion
    intro u q hq hcase
    by_cases hU : q.1 < 3 * δ₀ / 4 ∨ 1 - 3 * δ₀ / 4 < q.1
    · have hev : A u =ᶠ[𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1] q] narrowArc (fun _ => w₁) a j := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds ((hsideOpen.preimage
          continuous_fst).mem_nhds hU), self_mem_nhdsWithin] with q' hqU hq'
        exact hA2 u q' hq' (hsideNot _ hqU)
      rw [hev.mfderivWithin_eq (hA2 u q hq (hsideNot _ hU))]
      exact hnar.2.2.2.1 j q hq
    · have hq2 : q.2 = 0 := hcase.resolve_right hU
      rw [not_or, not_lt, not_lt] at hU
      have hin : q.1 ∈ Ioo (5 * δ₀ / 8) (1 - 5 * δ₀ / 8) :=
        ⟨by linarith [hU.1], by linarith [hU.2]⟩
      obtain ⟨σ, t⟩ := q
      simp only at hq2 hin
      subst hq2
      have hev : A u =ᶠ[𝓝 ((σ, 0) : ℝ × ℝ)] fun q => Fw (u, q) := by
        filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds hin] with q' hq'
        exact hAin u q' hq'
      have hrect : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 ((σ, 0) : ℝ × ℝ) :=
        prod_mem_nhds (Icc_mem_nhds (by linarith [hin.1]) (by linarith [hin.2]))
          (Icc_mem_nhds (by norm_num) (by norm_num))
      rw [mfderivWithin_of_mem_nhds hrect, hev.mfderiv_eq]
      exact hFwimm u σ (hwinI _ hin)
  · -- the zeros of the twist function
    intro e ψ hch σ hσ hsrc h0
    have hσwin : σ ∈ window (relPer n m) (Fin.natAdd n j) := by
      rw [window_eq_Icc (relPer_natAdd j)]
      exact hσ
    have hsrc' : p (relGerm b a (Fin.natAdd n j) (σ, 0)) ∈ e.source := by
      rw [relGerm_natAdd]
      exact hsrc
    have hσo : σ ∈ Ioo (0 : ℝ) 1 := by
      rcases window_mem_nhds_iff.1
        (hba.window_mem_nhds_of_mem_source hps hst hch hσwin hsrc') with h1 | h1
      · rw [relPer_natAdd] at h1
        exact absurd h1 (by simp)
      · exact h1
    by_cases hin : σ ∈ Ioo (5 * δ₀ / 8) (1 - 5 * δ₀ / 8)
    · have hev : ∀ᶠ s in 𝓝 σ, ∀ᶠ t in 𝓝 (0 : ℝ), (fun _ : Fin 1 => A 1) 0 (s, t) =
          (fun (_ : Fin 1) (q : ℝ × ℝ) => Fw (1, q)) 0 (s, t) := by
        filter_upwards [isOpen_Ioo.mem_nhds hin] with s hs
        exact Eventually.of_forall fun t => hAin 1 (s, t) hs
      have hEq : twistDet p e (fun _ : Fin 1 => A 1) 0 =ᶠ[𝓝 σ]
          twistDet p e (fun (_ : Fin 1) (q : ℝ × ℝ) => Fw (1, q)) 0 := by
        filter_upwards [hev.eventually_nhds] with s hs
        exact twistDet_eq_of_eventually_eventually_eq hs
      rw [hEq.self_of_nhds] at h0
      rw [hEq.deriv_eq]
      exact hFwtw e ψ hch σ (hwinI _ hin) hsrc h0
    · exfalso
      have hσ' := hside σ hin
      have hcollar : σ ∈ Icc 0 δ₀ ∪ Icc (1 - δ₀) 1 := by
        rcases hσ' with h1 | h1
        · exact Or.inl ⟨hσ.1, by linarith⟩
        · exact Or.inr ⟨by linarith, hσ.2⟩
      have hev : ∀ᶠ s in 𝓝 σ, ∀ᶠ t in 𝓝 (0 : ℝ), (fun _ : Fin 1 => A 1) 0 (s, t) =
          relGerm b a (Fin.natAdd n j) (s, w₁ s * t) := by
        filter_upwards [(isOpen_Ioo.inter hsideOpen).mem_nhds ⟨hσo, hσ'⟩] with s hs
        filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
          with t ht
        rw [relGerm_natAdd]
        exact hA2 1 (s, t) ⟨Ioo_subset_Icc_self hs.1, ht⟩ (hsideNot _ hs.2)
      rw [twistDet_eq_mul_of_eventually_eq_narrow hev] at h0
      exact mul_ne_zero (ht₁.width_pos σ hσ).ne'
        (hba.deriv_ne_zero_and_twistDet_ne_zero_of_mem_collar hp hps hst hch (relPer_natAdd j)
          hcollar hsrc').2 h0

end Skein.RelFibred
