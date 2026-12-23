/-
Collared parametrisations of the relative framed links over a surface with standard ends.
-/
import Canon.Lemmas.Skein.RelFibred.ThinClean
import Canon.Lemmas.Skein.Relative.EndNormal.AllCollared
import Canon.Lemmas.Skein.Relative.Rails.StandardEnds

/-!
# Collared parametrisations over standard ends

Let `p : W → F` be a bundle of intervals with zero section `s` over a surface with boundary and
let the framed points `ξ i` be in standard position with respect to half-plane charts `χ i` of
the surface, so small that the zero section over the domain of each `χ i` lies in the domain of
one chart of `W`, at `x₀ i`.  Then the collar band `Skein.RelFibred.collarBand s (χ i)` is the
collar map (`Skein.collarMap`) of the flat collar read in that chart, and the two ways of saying
that a rectangle is a collar near an end agree: `Skein.IsCollarEnd` for these collar maps, for
all the ends, and `Skein.RelFibred.IsCollared`.

## Main results

* `Skein.RelFibred.collarMap_flatCollar_eq_collarBand`: the collar map of the flat collar is
  the collar band.
* `Skein.RelFibred.isCollared_of_isCollarEnd`, `Skein.RelFibred.IsCollared.isCollarEnd`: the
  two ways of saying that the rectangles are collared.
* `Skein.RelFibred.exists_family_isCollared`: every parametrised relative framed link is joined
  to a collared one by a family of relative framed links.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RelFibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {n m : ℕ}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

omit [T2Space W] [IsManifold I ∞ W] [IsManifold (𝓡∂ 2) ∞ F] in
/-- **The collar map of the flat collar is the collar band.**  If the zero section over the
domain of the chart `χ i` of standard ends lies in the domain of the chart of `W` at `x₀`, then
on the rectangle `[0, 1] × [-1, 1]` the collar map of the flat collar of `χ i`, read in that
chart, is the collar band of `χ i`. -/
theorem collarMap_flatCollar_eq_collarBand (hst : IsStandardEnds s ξ χ) (i : Fin k) {x₀ : W}
    (hsrc : s '' (χ i).source ⊆ (chartAt H x₀).source) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    collarMap I x₀ (fun q => extChartAt I x₀ (flatCollar s (χ i) 1 q)) q =
      collarBand s (χ i) q := by
  rw [collarMap_extChartAt_flatCollar one_pos (c := -1) (d := 1) (fun σ hσ t ht => hsrc
    ⟨_, (χ i).map_target ?_, rfl⟩) hq]
  · simp [flatCollar, collarBand, halfPoint_eq_pt]
  · rw [← halfPoint_eq_pt]
    exact hst.halfPoint_mem_target_of_le i hσ.2 ((abs_le.2 ht).trans (by norm_num))

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **Rectangles all of whose ends are collars are collared.**  If every end of the rectangles
of a parametrised relative framed link, on the framed point `ξ i`, is the collar map of the flat
collar of `χ i` to the depth `ε`, then the rectangles are collared of size `min ε (1/4)`. -/
theorem isCollared_of_isCollarEnd (hst : IsStandardEnds s ξ χ) {x₀ : Fin k → W}
    (hsrc : ∀ i, s '' (χ i).source ⊆ (chartAt H (x₀ i)).source)
    (h : IsRelLinkParam I univ ξ b a) {ε : ℝ} (hε : 0 < ε)
    (hcol : ∀ (i : Fin k) (j : Fin m) (e : Bool),
      (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t) →
      IsCollarEnd (collarMap I (x₀ i) fun q => extChartAt I (x₀ i) (flatCollar s (χ i) 1 q))
        (-1) 1 ε (a j) e) :
    IsCollared s χ (min ε (1 / 4)) a := by
  refine ⟨lt_min hε (by norm_num), (min_le_right _ _).trans_lt (by norm_num), fun j => ?_⟩
  obtain ⟨i, hi⟩ := h.exists_endGerm_zero_eq j false
  obtain ⟨i', hi'⟩ := h.exists_endGerm_zero_eq j true
  refine ⟨i, i', fun σ hσ t ht => ?_⟩
  have hσ' : σ ∈ Icc (0 : ℝ) ε := ⟨hσ.1, hσ.2.trans (min_le_left _ _)⟩
  have hσ1 : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1, hσ.2.trans ((min_le_right _ _).trans (by norm_num))⟩
  have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  constructor
  · have e1 := hcol i j false hi σ hσ' (-t) ht'
    rw [endGerm_false, neg_neg] at e1
    rw [e1, collarMap_flatCollar_eq_collarBand hst i (hsrc i) ⟨hσ1, ht'⟩]
  · have e1 := hcol i' j true hi' σ hσ' t ht
    rw [endGerm_true] at e1
    rw [e1, collarMap_flatCollar_eq_collarBand hst i' (hsrc i') ⟨hσ1, ht⟩]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **The ends of collared rectangles are collars.**  If the rectangles are collared of size
`δ`, then every end of a rectangle, on the framed point `ξ i`, is the collar map of the flat
collar of `χ i` to the depth `δ`. -/
theorem IsCollared.isCollarEnd {δ : ℝ} (hcol : IsCollared s χ δ a)
    (hξ : IsFramedPoints I univ ξ) (hst : IsStandardEnds s ξ χ) {x₀ : Fin k → W}
    (hsrc : ∀ i, s '' (χ i).source ⊆ (chartAt H (x₀ i)).source) {i : Fin k} {j : Fin m}
    {e : Bool} (hje : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t) :
    IsCollarEnd (collarMap I (x₀ i) fun q => extChartAt I (x₀ i) (flatCollar s (χ i) 1 q))
      (-1) 1 δ (a j) e := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hδ0 : (0 : ℝ) ∈ Icc (0 : ℝ) δ := ⟨le_rfl, hcol.1.le⟩
  obtain ⟨i₁, i₂, hii⟩ := hcol.2.2 j
  intro σ hσ t ht
  have hσ1 : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1, hσ.2.trans (hcol.2.1.le.trans (by norm_num))⟩
  have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  cases e
  · -- the end `σ = 0`
    obtain rfl : i₁ = i := by
      have e1 := (hii 0 hδ0 0 h0).1
      have e2 := hje 0 h0
      rw [endGerm_false, neg_zero] at e2
      rw [neg_zero, ← hst.apply_eq i₁ 0 h0, e2] at e1
      exact (hξ.2.2.1 i i₁ 0 h0 0 h0 e1).1.symm
    rw [endGerm_false, (hii σ hσ (-t) ht').1, neg_neg,
      collarMap_flatCollar_eq_collarBand hst i₁ (hsrc i₁) ⟨hσ1, ht⟩]
  · -- the end `σ = 1`
    obtain rfl : i₂ = i := by
      have e1 := (hii 0 hδ0 0 h0).2
      have e2 := hje 0 h0
      rw [endGerm_true] at e2
      rw [← hst.apply_eq i₂ 0 h0, e2] at e1
      exact (hξ.2.2.1 i i₂ 0 h0 0 h0 e1).1.symm
    rw [endGerm_true, (hii σ hσ t ht).2,
      collarMap_flatCollar_eq_collarBand hst i₂ (hsrc i₂) ⟨hσ1, ht⟩]

/-- **Every parametrised relative link is joined to a collared one.**  Let the framed points be
in standard position, with charts `χ i` so small that the zero section over the domain of each
of them lies in the domain of one chart of `W`.  Then a parametrised relative framed link
`(b, a)` is the beginning of a family of relative framed links, with the closed bands `b`
throughout, which ends at collared rectangles. -/
theorem exists_family_isCollared (hE : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (hξ : IsFramedPoints I univ ξ) (hst : IsStandardEnds s ξ χ)
    (hsrc : ∀ i, ∃ x₀ : W, s '' (χ i).source ⊆ (chartAt H x₀).source)
    (h : IsRelLinkParam I univ ξ b a) :
    ∃ (δ : ℝ) (a' : ℝ → Fin m → ℝ × ℝ → W), IsRelFamily I univ ξ (fun _ => b) a' ∧
      (∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a' 0 j q = a j q) ∧
      IsCollared s χ δ (a' 1) := by
  choose x₀ hx₀ using hsrc
  obtain ⟨ε, a', hε, hfam, ha', hcol⟩ := h.exists_family_isCollarEnd hξ
    fun i => hst.isChartCollar_flatCollar hE i (hx₀ i)
  exact ⟨min ε (1 / 4), a', hfam, ha',
    isCollared_of_isCollarEnd hst hx₀ (hfam.2.2 1 ⟨zero_le_one, le_rfl⟩) hε hcol⟩

end Skein.RelFibred
