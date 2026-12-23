/-
Real functions on a manifold which are functions of the collar coordinate along a collar.
-/
import Canon.Lemmas.Manifold.CollarTwist

/-!
# Functions of the collar coordinate

A collar in a manifold `W` is an injective local diffeomorphism `c : [0, ∞) × N → W`.  A real
function `θ` which vanishes far out gives a real function on `W`: the value at the collar point
`c (t, x)` is `θ t`, and the value outside the collar is `0`.  Functions with prescribed behaviour
near the boundary of a manifold are made of such pieces.

## Main definitions

* `Manifold.collarFun c θ : W → ℝ`: the function described above.

## Main results

* `Manifold.collarFun_apply`, `Manifold.collarFun_of_notMem_range`: the values of the function on
  the collar and outside it.
* `Manifold.contMDiff_collarFun`: the function is smooth when `θ` is smooth and vanishes on
  `[R, ∞)`.
-/

open scoped ContDiff Topology Manifold
open Set Filter

noncomputable section

namespace Manifold

section Algebra

variable {N : Type*} {W : Type*} {c : EuclideanHalfSpace 1 × N → W} {θ : ℝ → ℝ}

open Classical in
/-- The real function on `W` which takes the value `θ t` at the point `c (t, x)` of the collar
`c`, and the value `0` outside the collar. -/
def collarFun (c : EuclideanHalfSpace 1 × N → W) (θ : ℝ → ℝ) (w : W) : ℝ :=
  if h : ∃ q, c q = w then θ (halfLineCoord h.choose.1) else 0

/-- On the collar, the function takes the value `θ t` at `c (t, x)`. -/
theorem collarFun_apply (hinj : Function.Injective c) (θ : ℝ → ℝ)
    (q : EuclideanHalfSpace 1 × N) : collarFun c θ (c q) = θ (halfLineCoord q.1) := by
  have h : ∃ q', c q' = c q := ⟨q, rfl⟩
  have hq : h.choose = q := hinj h.choose_spec
  unfold collarFun
  rw [dif_pos h, hq]

/-- Outside the collar, the function vanishes. -/
theorem collarFun_of_notMem_range {w : W} (hw : w ∉ range c) (θ : ℝ → ℝ) :
    collarFun c θ w = 0 := by
  unfold collarFun
  rw [dif_neg]
  rintro ⟨q, rfl⟩
  exact hw ⟨q, rfl⟩

/-- If `θ` vanishes on `[R, ∞)`, the function vanishes outside the part `c ({t ≤ R} × N)` of the
collar. -/
theorem collarFun_of_notMem_image (hinj : Function.Injective c) {R : ℝ}
    (hR : ∀ t, R ≤ t → θ t = 0) {w : W} (hw : w ∉ c '' {q | halfLineCoord q.1 ≤ R}) :
    collarFun c θ w = 0 := by
  by_cases h : w ∈ range c
  · obtain ⟨q, rfl⟩ := h
    rw [collarFun_apply hinj]
    apply hR
    by_contra hq
    exact hw ⟨q, (not_le.1 hq).le, rfl⟩
  · exact collarFun_of_notMem_range h θ

end Algebra

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {c : EuclideanHalfSpace 1 × N → W} {θ : ℝ → ℝ}

/-- The function made of a collar over a compact manifold and of a smooth function which vanishes
on `[R, ∞)` is smooth. -/
theorem contMDiff_collarFun [T2Space W] [CompactSpace N]
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hinj : Function.Injective c)
    (hθ : ContDiff ℝ ∞ θ) {R : ℝ} (hR : ∀ t, R ≤ t → θ t = 0) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (collarFun c θ) := by
  intro w
  by_cases hw : w ∈ range c
  · -- near a collar point the function is `θ ∘ halfLineCoord ∘ fst ∘ c⁻¹`
    obtain ⟨q, rfl⟩ := hw
    have hq := hc q
    have h1 : ContMDiffAt I ((𝓡∂ 1).prod J) ∞ hq.localInverse (c q) :=
      hq.localInverse_contMDiffAt
    have h2 : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) ∞
        (fun q : EuclideanHalfSpace 1 × N => θ (halfLineCoord q.1)) :=
      hθ.contMDiff.comp (contMDiff_halfLineCoord.comp contMDiff_fst)
    have h3 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        ((fun q : EuclideanHalfSpace 1 × N => θ (halfLineCoord q.1)) ∘ hq.localInverse) (c q) :=
      h2.contMDiffAt.comp (c q) h1
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [hq.localInverse.open_source.mem_nhds hq.localInverse_mem_source] with w' hw'
    have h4 : c (hq.localInverse w') = w' := hq.localInverse_right_inv hw'
    conv_lhs => rw [← h4]
    rw [collarFun_apply hinj]
    rfl
  · -- away from the collar the function vanishes
    have hcl : IsClosed (c '' {q | halfLineCoord q.1 ≤ R}) :=
      isClosed_image_halfLineCoord_le hc.contMDiff.continuous R
    have hw' : w ∉ c '' {q | halfLineCoord q.1 ≤ R} := fun ⟨q, _, h⟩ => hw ⟨q, h⟩
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds hw'] with w'' hw''
    exact collarFun_of_notMem_image hinj hR hw''

end Smooth

end Manifold
