import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Squash
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Joining smooth curves inside an open connected set

In an open preconnected set two smooth curves on disjoint intervals are the two ends of one smooth
curve. The set of pairs of vectors of space that give, with the first coordinate vector, a
positive basis is such a set.

## Main results

* `exists_contDiff_join`: two smooth curves in an open preconnected set have a smooth join;
* `isPreconnected_positivePairs`: the positive pairs form a preconnected set.
-/

noncomputable section

open Set Filter Metric Real
open scoped Topology ContDiff

namespace Canon.GraphSplitting

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {O : Set V}

/-- A path followed by a short straight segment. -/
private theorem exists_contDiff_path_step {x y z : V} {r : ℝ} (hr : ball z r ⊆ O)
    (hyz : y ∈ ball z r) {w : V} (hw : w ∈ ball z r)
    (h : ∃ γ : ℝ → V, ContDiff ℝ ∞ γ ∧ (∀ t ≤ 0, γ t = x) ∧ (∀ t, 1 ≤ t → γ t = y) ∧
      ∀ t, γ t ∈ O) :
    ∃ γ : ℝ → V, ContDiff ℝ ∞ γ ∧ (∀ t ≤ 0, γ t = x) ∧ (∀ t, 1 ≤ t → γ t = w) ∧
      ∀ t, γ t ∈ O := by
  obtain ⟨γ, hγ, h0, h1, hO⟩ := h
  refine ⟨fun t => γ (2 * t) + smoothTransition (2 * t - 1) • (w - y),
    (hγ.comp (contDiff_const.mul contDiff_id)).add
      ((smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).smul
        contDiff_const), fun t ht => ?_, fun t ht => ?_, fun t => ?_⟩
  · simp [smoothTransition.zero_of_nonpos (show 2 * t - 1 ≤ 0 by linarith),
      h0 _ (by linarith : 2 * t ≤ 0)]
  · simp [smoothTransition.one_of_one_le (show 1 ≤ 2 * t - 1 by linarith),
      h1 _ (by linarith : 1 ≤ 2 * t)]
  · rcases le_or_gt (2 * t - 1) 0 with ht | ht
    · simpa [smoothTransition.zero_of_nonpos ht] using hO _
    · simp only [h1 _ (by linarith : 1 ≤ 2 * t)]
      exact hr ((convex_ball z r).add_smul_sub_mem hyz hw
        ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩)

/-- Two points of an open preconnected set are joined by a smooth path, constant near its ends. -/
theorem exists_contDiff_path (hO : IsOpen O) (hc : IsPreconnected O) {x y : V} (hx : x ∈ O)
    (hy : y ∈ O) : ∃ γ : ℝ → V, ContDiff ℝ ∞ γ ∧ (∀ t ≤ 0, γ t = x) ∧ (∀ t, 1 ≤ t → γ t = y) ∧
      ∀ t, γ t ∈ O := by
  set R := {y | ∃ γ : ℝ → V, ContDiff ℝ ∞ γ ∧ (∀ t ≤ 0, γ t = x) ∧ (∀ t, 1 ≤ t → γ t = y) ∧
    ∀ t, γ t ∈ O} with hR
  have hR₁ : IsOpen (O ∩ R) := isOpen_iff_mem_nhds.2 fun z hz => by
    obtain ⟨r, hr, hball⟩ := isOpen_iff.1 hO z hz.1
    exact mem_of_superset (ball_mem_nhds z hr) fun w hw =>
      ⟨hball hw, exists_contDiff_path_step hball (mem_ball_self hr) hw hz.2⟩
  have hR₂ : IsOpen (O \ R) := isOpen_iff_mem_nhds.2 fun z hz => by
    obtain ⟨r, hr, hball⟩ := isOpen_iff.1 hO z hz.1
    exact mem_of_superset (ball_mem_nhds z hr) fun w hw =>
      ⟨hball hw, fun h => hz.2 (exists_contDiff_path_step hball hw (mem_ball_self hr) h)⟩
  by_contra hn
  obtain ⟨z, -, hz₁, hz₂⟩ := hc _ _ hR₁ hR₂
    (fun z hz => (em (z ∈ R)).imp (And.intro hz) (And.intro hz))
    ⟨x, hx, hx, fun _ => x, contDiff_const, fun _ _ => rfl, fun _ _ => rfl, fun _ => hx⟩
    ⟨y, hy, hy, hn⟩
  exact hz₂.2 hz₁.2

/-- A curve bent to be constant on the right of a point, inside an open set. -/
private theorem exists_stop (hO : IsOpen O) {f : ℝ → V} {l a a' : ℝ} (hl : l < a') (ha : a' < a)
    (hf : ContDiffOn ℝ ∞ f (Ioo l a)) (hfO : MapsTo f (Ioo l a) O) :
    ∃ g : ℝ → V, ∃ m ∈ Ioo a' a, ∃ x ∈ O, (∀ t ≤ a', g t = f t) ∧ (∀ t, m ≤ t → g t = x) ∧
      (∀ h, ContDiffOn ℝ ∞ g (Ioo l h)) ∧ ∀ t, l < t → g t ∈ O := by
  set t₀ := (a' + a) / 2
  have ht₀ : t₀ ∈ Ioo l a := ⟨by simp only [t₀]; linarith, by simp only [t₀]; linarith⟩
  obtain ⟨r, hr, hball⟩ := isOpen_iff.1 hO _ (hfO ht₀)
  obtain ⟨δ, hδ, hδr⟩ := Metric.continuousAt_iff.1
    ((hf.continuousOn).continuousAt (Ioo_mem_nhds ht₀.1 ht₀.2)) r hr
  set m := t₀ + min (δ / 2) ((a - a') / 4)
  have hpos : 0 < m - t₀ := by
    simp only [m, add_sub_cancel_left]
    exact lt_min (by linarith) (by linarith)
  have hm : m ∈ Ioo a' a :=
    ⟨by simp only [t₀] at *; linarith, by
      have := min_le_right (δ / 2) ((a - a') / 4); simp only [m, t₀]; linarith⟩
  set S := fun t => smoothTransition ((t - t₀) / (m - t₀))
  set g := fun t => if t < a then f t + S t • (f t₀ - f t) else f t₀
  have hgm : ∀ t, m ≤ t → g t = f t₀ := fun t ht => by
    have : S t = 1 := smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ hpos]; linarith)
    simp [g, this]
  refine ⟨g, m, hm, f t₀, hfO ht₀, fun t ht => ?_, hgm, fun h t ht => ?_, fun t ht => ?_⟩
  · have : S t = 0 := smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by simp only [t₀]; linarith) hpos.le)
    simp [g, this, ht.trans_lt ha]
  · refine ContDiffAt.contDiffWithinAt ?_
    rcases lt_or_ge t a with hta | hta
    · have hft : ContDiffAt ℝ ∞ f t := hf.contDiffAt (Ioo_mem_nhds ht.1 hta)
      have hS : ContDiff ℝ ∞ S :=
        smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
      refine (hft.add
        (hS.contDiffAt.smul ((contDiffAt_const (c := f t₀)).sub hft))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hta] with s (hs : s < a)
      simp [g, hs]
    · refine (contDiffAt_const (c := f t₀)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (hm.2.trans_le hta)] with s (hs : m < s)
      exact hgm s hs.le
  · by_cases hta : t < a
    swap
    · simp [g, hta, hfO ht₀]
    rcases le_or_gt t t₀ with h0 | h0
    · have : S t = 0 := smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le)
      simpa [g, hta, this] using hfO ⟨ht, hta⟩
    rcases le_or_gt m t with hmt | hmt
    · rw [hgm t hmt]
      exact hfO ht₀
    · simp only [g, if_pos hta]
      refine hball ((convex_ball (f t₀) r).add_smul_sub_mem ?_ (mem_ball_self hr)
        ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩)
      refine hδr ?_
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      have := min_le_left (δ / 2) ((a - a') / 4)
      simp only [m] at hmt
      linarith

/-- Two smooth curves in an open preconnected set, on disjoint intervals, are the ends of one
smooth curve in it. -/
theorem exists_contDiff_join (hO : IsOpen O) (hc : IsPreconnected O) {f g : ℝ → V}
    {l a' a b b' h : ℝ} (hl : l < a') (ha : a' < a) (hab : a ≤ b) (hb : b < b') (hh : b' < h)
    (hf : ContDiffOn ℝ ∞ f (Ioo l a)) (hfO : MapsTo f (Ioo l a) O)
    (hg : ContDiffOn ℝ ∞ g (Ioo b h)) (hgO : MapsTo g (Ioo b h) O) :
    ∃ γ : ℝ → V, ContDiffOn ℝ ∞ γ (Ioo l h) ∧ MapsTo γ (Ioo l h) O ∧ (∀ t ≤ a', γ t = f t) ∧
      ∀ t, b' ≤ t → γ t = g t := by
  obtain ⟨f', m, hm, x, hx, hf₁, hf₂, hf₃, hf₄⟩ := exists_stop hO hl ha hf hfO
  obtain ⟨g', k, hk, y, hy, hg₁, hg₂, hg₃, hg₄⟩ := exists_stop (f := fun t => g (-t)) (l := -h)
    (a := -b) (a' := -b') hO (by linarith) (by linarith)
    (hg.comp contDiff_neg.contDiffOn fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    fun t ht => hgO ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨p, hp, hp₀, hp₁, hpO⟩ := exists_contDiff_path hO hc hx hy
  have hmk : m < -k := by linarith [hm.2, hk.2]
  set P := fun t => p ((t - m) / (-k - m))
  have hP : ContDiff ℝ ∞ P := hp.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hP₀ : ∀ t ≤ m, P t = x := fun t ht =>
    hp₀ _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hP₁ : ∀ t, -k ≤ t → P t = y := fun t ht =>
    hp₁ _ (by rw [le_div_iff₀ (by linarith)]; linarith)
  refine ⟨fun t => f' t + (P t - x) + (g' (-t) - y), ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · exact ((hf₃ h).add (hP.contDiffOn.sub contDiffOn_const)).add
      (((hg₃ (-l)).comp contDiff_neg.contDiffOn fun t ht =>
        ⟨by linarith [ht.2], by linarith [ht.1]⟩).sub contDiffOn_const)
  · rcases le_or_gt t m with h₁ | h₁
    · simpa [hP₀ t h₁, hg₂ (-t) (by linarith)] using hf₄ t ht.1
    rcases le_or_gt t (-k) with h₂ | h₂
    · simpa [hf₂ t h₁.le, hg₂ (-t) (by linarith)] using hpO _
    · simpa [hf₂ t h₁.le, hP₁ t h₂.le] using hg₄ (-t) (by linarith [ht.2])
  · simp [hf₁ t ht, hP₀ t (by linarith [hm.1]), hg₂ (-t) (by linarith [hm.1])]
  · simp [hf₂ t (by linarith [hk.1]), hP₁ t (by linarith [hk.1]), hg₁ (-t) (by linarith)]

/-- The determinant of the first coordinate vector and two further vectors. -/
def transDet (a : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  a.1 1 * a.2 2 - a.2 1 * a.1 2

/-- The pairs of vectors that give, after the first coordinate vector, a positive basis. -/
def positivePairs : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  {a | 0 < transDet a}

/-- Being a positive pair is an open condition. -/
theorem isOpen_positivePairs : IsOpen positivePairs := by
  refine isOpen_lt continuous_const ?_
  unfold transDet
  fun_prop

/-- The pair of the similarity of the plane given by a complex number. -/
def similarityPair (p : ℂ) : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (!₂[0, p.re, p.im], !₂[0, -p.im, p.re])

/-- The positive pairs form a preconnected set. -/
theorem isPreconnected_positivePairs : IsPreconnected positivePairs := by
  have hseg : ∀ {a b}, (∀ t ∈ Icc (0 : ℝ) 1, 0 < transDet (a + t • (b - a))) →
      JoinedIn positivePairs a b := fun {a b} h => by
    refine JoinedIn.ofLine (f := fun t : ℝ => a + t • (b - a)) (by fun_prop) (by simp) (by simp) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht
  have hsim : ∀ p q : ℂ, (∀ t ∈ Icc (0 : ℝ) 1, p + t • (q - p) ≠ 0) →
      JoinedIn positivePairs (similarityPair p) (similarityPair q) := fun p q h =>
        hseg fun t ht => by
    have := Complex.normSq_pos.2 (h t ht)
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im] at this
    simp [transDet, similarityPair]
    nlinarith
  refine IsPathConnected.isConnected ⟨similarityPair 1, ?_, fun {a} ha => ?_⟩ |>.isPreconnected
  · simp [positivePairs, transDet, similarityPair]
  set p : ℂ := ⟨(a.1 1 + a.2 2) / 2, (a.1 2 - a.2 1) / 2⟩
  have hp : JoinedIn positivePairs a (similarityPair p) := hseg fun t ht => by
    have ha' : 0 < a.1 1 * a.2 2 - a.2 1 * a.1 2 := ha
    simp [transDet, similarityPair, p]
    have h0 : 0 ≤ 2 * t - t * t := by nlinarith [ht.1, ht.2]
    nlinarith [mul_nonneg h0 (add_nonneg (sq_nonneg (a.1 1 - a.2 2)) (sq_nonneg (a.1 2 + a.2 1)))]
  have hp0 : p ≠ 0 := fun h => by
    have ha' : 0 < a.1 1 * a.2 2 - a.2 1 * a.1 2 := ha
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp [p] at h1 h2
    nlinarith [sq_nonneg (a.1 1 + a.2 2), sq_nonneg (a.1 2 - a.2 1), sq_nonneg (a.1 1 - a.2 2),
      sq_nonneg (a.1 2 + a.2 1)]
  refine (hp.trans ?_).symm
  have key : ∀ q : ℂ, q.im ≠ 0 → JoinedIn positivePairs (similarityPair q) (similarityPair 1) :=
    fun q hq => hsim _ _ fun t ht h => by
      have h2 := congrArg Complex.im h
      simp at h2
      rcases eq_or_lt_of_le ht.2 with rfl | h1
      · simp at h
      · exact hq (by nlinarith [h2, h1] : q.im = 0)
  by_cases him : p.im = 0
  · have hre : p.re ≠ 0 := fun h => hp0 (Complex.ext h him)
    refine (hsim p Complex.I fun t ht h => ?_).trans (key _ (by simp))
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp [him] at h1 h2
    subst h2
    simp at h1
    exact hre h1
  · exact key p him

end Canon.GraphSplitting

end
