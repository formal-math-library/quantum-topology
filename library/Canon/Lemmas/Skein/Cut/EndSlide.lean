/-
The slide of two strands ending on the boundary past each other.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Skein.Cut.CapPictures
import Canon.Lemmas.Skein.Wall.GraphStrandsLine
import Canon.Lemmas.Skein.Wall.IsotopicTrans

/-!
# Two strands ending on the boundary slide past each other

Two strands which end on the boundary with their ends in negative order (`Skein.endStrandsNeg`)
are moved, by an isotopy which slides the two ends along the boundary past each other at their
fixed heights, to two strands whose ends are in positive order and which cross once, the strand
with the higher end passing over the other.

## Main statement

* `Skein.KRel.exists_isotopicB_slideStrands`: the slide, for a general profile of the crossing.

The isotopy is made of three straight lines of pictures of two graph ribbons
(`Skein.KRel.exists_isotopicB_graphRibbons_of_line`): the first strand is lifted to the height `1`
where `x₀ ≤ 3/2`, then the two graphs are moved in the plane, where they meet only under the
lifted part, and last the heights of the new picture are taken.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} {L : Type}

/-- **The slide of two ends past each other.**  Let the stated tangle `T` be, inside the
half-ball of the chart `ψ × f`, the two strands `endStrandsNeg`: ribbons over the half-lines
`x₁ = 1` and `x₁ = -1`, the first ending at height `1` and the second at height `0`.  Let `g` and
`k` be smooth functions with `g 0 = -1`, `k 0 = 0`, `|g| ≤ 1` and `|k| ≤ 1` on `[0, 3]`, `g = 1`
and `k = 0` where `x₀ ≥ 2`, such that `g ≤ 0` only where `x₀ ≤ 3/2` and
`smoothTransition (1 - x₀) + 2 k (x₀) > 1/2` at the zeros of `g`.  Then `T` is isotopic to a
stated tangle `T₁` which inside the half-ball is the two ribbons over the graphs `x₁ = g (x₀)`,
at the heights `smoothTransition (1 - x₀) + k (x₀)`, and `x₁ = - g (x₀)`, at the heights
`- k (x₀)`, and which equals `T` outside: the two ends have slid along the boundary past each
other, to `upperEnd` and `lowerEnd`, and kept their labels, and the two ribbons cross at the
zeros of `g`, the first over the second.  The two new ribbons are end windows of a
parametrisation of `T₁`, run through at the speed `20` with the vertical transversals upwards. -/
theorem exists_isotopicB_slideStrands [T2Space S] (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) {g k : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k)
    (hg0 : g 0 = -1) (hgb : ∀ x ∈ Icc (0 : ℝ) 3, |g x| ≤ 1) (hg2 : ∀ x, 2 ≤ x → g x = 1)
    (hgneg : ∀ x ∈ Icc (0 : ℝ) 3, g x ≤ 0 → x ≤ 3 / 2)
    (hk0 : k 0 = 0) (hkb : ∀ x ∈ Icc (0 : ℝ) 3, |k x| ≤ 1) (hk2 : ∀ x, 2 ≤ x → k x = 0)
    (hcross : ∀ x ∈ Icc (0 : ℝ) 3, g x = 0 → 1 / 2 < Real.smoothTransition (1 - x) + 2 * k x)
    {T : StatedTangle I (I.boundary S) L}
    (hT : T.1.1 ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (endStrandsNeg ∩ standardHalfBall)) :
    ∃ T₁ : StatedTangle I (I.boundary S) L, T.IsotopicB T₁ ∧
      T₁.1.1 ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f ''
        ((graphRibbon g (fun x => Real.smoothTransition (1 - x) + k x) ∪
          graphRibbon (fun x => -g x) fun x => -k x) ∩ standardHalfBall) ∧
      T₁.1.1 \ Prod.map ψ f '' standardHalfBall = T.1.1 \ Prod.map ψ f '' standardHalfBall ∧
      (∀ (E : L → Set (S × ℝ)) (μ ν : L),
        (∀ l, Disjoint (E l) (Prod.map ψ f '' standardHalfBall)) →
        T.1.2 = addEnds E (Prod.map ψ f '' turnEndUpper 1) (Prod.map ψ f '' turnEndLower 1)
          μ ν →
        T₁.1.2 = addEnds E (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν) ∧
      ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a₁ : Fin m → ℝ × ℝ → S × ℝ)
        (σ : Fin m → Bool → L) (h₁ : IsTangleParam I (I.boundary S) c a₁) (j : Fin 2 → Fin m)
        (e : Fin 2 → Bool), T₁ = StatedTangle.ofParam h₁ σ ∧
        ∀ τ ∈ Icc (0 : ℝ) (1 / 8), ∀ s ∈ Icc (-1 : ℝ) 1,
          a₁ (j 0) (fromEnd (e 0) τ, s) = halfChart ψ f ((20 * τ, g (20 * τ)),
            Real.smoothTransition (1 - 20 * τ) + k (20 * τ) + s / 4) ∧
          a₁ (j 1) (fromEnd (e 1) τ, s) = halfChart ψ f ((20 * τ, -g (20 * τ)),
            -k (20 * τ) + s / 4) := by
  -- the four pictures
  set Y₀ : Fin 2 → ℝ → ℝ := ![fun _ => 1, fun _ => -1] with hY₀
  set Z₀ : Fin 2 → ℝ → ℝ := ![fun x => Real.smoothTransition (1 - x), fun _ => 0] with hZ₀
  set Z₁ : Fin 2 → ℝ → ℝ := ![fun x => Real.smoothTransition (4 - 2 * x), fun _ => 0] with hZ₁
  set Y₂ : Fin 2 → ℝ → ℝ := ![g, fun x => -g x] with hY₂
  set Z₃ : Fin 2 → ℝ → ℝ := ![fun x => Real.smoothTransition (1 - x) + k x, fun x => -k x]
    with hZ₃
  have hst : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition (1 - x) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hst' : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition (4 - 2 * x) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  have hcY₀ : ∀ i, ContDiff ℝ ∞ (Y₀ i) := by
    rw [Fin.forall_fin_two]
    exact ⟨contDiff_const, contDiff_const⟩
  have hcZ₀ : ∀ i, ContDiff ℝ ∞ (Z₀ i) := by
    rw [Fin.forall_fin_two]
    exact ⟨hst, contDiff_const⟩
  have hcZ₁ : ∀ i, ContDiff ℝ ∞ (Z₁ i) := by
    rw [Fin.forall_fin_two]
    exact ⟨hst', contDiff_const⟩
  have hcY₂ : ∀ i, ContDiff ℝ ∞ (Y₂ i) := by
    rw [Fin.forall_fin_two]
    exact ⟨hg, hg.neg⟩
  have hcZ₃ : ∀ i, ContDiff ℝ ∞ (Z₃ i) := by
    rw [Fin.forall_fin_two]
    exact ⟨hst.add hk, hk.neg⟩
  have hs01 : ∀ x : ℝ, |Real.smoothTransition x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg x)]
    exact Real.smoothTransition.le_one x
  have hhigh : ∀ x : ℝ, x ≤ 3 / 2 → Real.smoothTransition (4 - 2 * x) = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hlow : ∀ x : ℝ, 2 ≤ x → Real.smoothTransition (4 - 2 * x) = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hlow' : ∀ x : ℝ, 2 ≤ x → Real.smoothTransition (1 - x) = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hT₀ : T.1.1 ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f ''
      ((graphRibbon (Y₀ 0) (Z₀ 0) ∪ graphRibbon (Y₀ 1) (Z₀ 1)) ∩ standardHalfBall) := by
    rw [hT]
    congr 2
    ext p
    simp [hY₀, hZ₀, graphRibbon]
  -- phase 1: the heights of the first strand
  obtain ⟨T₁, hiso₁, hin₁, hout₁, hst₁, -⟩ :=
    exists_isotopicB_graphRibbons_of_line hψ hf hcY₀ hcZ₀ hcY₀ hcZ₁
      (by
        rw [Fin.forall_fin_two]
        refine ⟨fun x hx => ⟨rfl, ?_⟩, fun x hx => ⟨rfl, rfl⟩⟩
        simp [hZ₀, hZ₁, hlow x hx, hlow' x hx])
      (by
        rw [Fin.forall_fin_two]
        refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> simp [hY₀])
      (by
        rw [Fin.forall_fin_two]
        refine ⟨fun x hx => ?_, fun x hx => by simp [hZ₀, hZ₁]⟩
        simp only [hZ₀, hZ₁, Matrix.cons_val_zero]
        exact ⟨(hs01 _).trans_lt (by norm_num), (hs01 _).trans_lt (by norm_num)⟩)
      (by
        rw [Fin.forall_fin_two]
        refine ⟨?_, rfl⟩
        simp [hZ₀, hZ₁, Real.smoothTransition.one_of_one_le])
      (fun u hu x hx h => by
        simp only [hY₀, Matrix.cons_val_zero, Matrix.cons_val_one] at h
        linarith)
      hT₀
  -- phase 2: the slide in the plane
  obtain ⟨T₂, hiso₂, hin₂, hout₂, hst₂, -⟩ :=
    exists_isotopicB_graphRibbons_of_line hψ hf hcY₀ hcZ₁ hcY₂ hcZ₁
      (by
        rw [Fin.forall_fin_two]
        refine ⟨fun x hx => ⟨?_, rfl⟩, fun x hx => ⟨?_, rfl⟩⟩ <;> simp [hY₀, hY₂, hg2 x hx])
      (by
        rw [Fin.forall_fin_two]
        refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
          simp only [hY₀, hY₂, Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg, abs_one] <;>
          exact ⟨by norm_num, (hgb x hx).trans_lt (by norm_num)⟩)
      (by
        rw [Fin.forall_fin_two]
        refine ⟨fun x hx => ?_, fun x hx => by simp [hZ₁]⟩
        simp only [hZ₁, Matrix.cons_val_zero]
        exact ⟨(hs01 _).trans_lt (by norm_num), (hs01 _).trans_lt (by norm_num)⟩)
      (fun _ => rfl)
      (fun u hu x hx h => by
        simp only [hY₀, hY₂, hZ₁, Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢
        have hu0 : 0 < u := by
          rcases hu.1.eq_or_lt with h0 | h0
          · rw [← h0] at h
            norm_num at h
          · exact h0
        have hgx : g x ≤ 0 := by
          by_contra hcon
          nlinarith [mul_pos hu0 (not_le.1 hcon), hu.2]
        rw [hhigh x (hgneg x hx hgx)]
        norm_num)
      hin₁
  -- phase 3: the heights at the crossing
  obtain ⟨T₃, hiso₃, hin₃, hout₃, hst₃, n, m, c, a₁, σ, h₁, j, e, hT₃, hwin⟩ :=
    exists_isotopicB_graphRibbons_of_line hψ hf hcY₂ hcZ₁ hcY₂ hcZ₃
      (by
        rw [Fin.forall_fin_two]
        refine ⟨fun x hx => ⟨rfl, ?_⟩, fun x hx => ⟨rfl, ?_⟩⟩ <;>
          simp [hZ₁, hZ₃, hlow x hx, hlow' x hx, hk2 x hx])
      (by
        rw [Fin.forall_fin_two]
        refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
          simp only [hY₂, Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg] <;>
          exact ⟨(hgb x hx).trans_lt (by norm_num), (hgb x hx).trans_lt (by norm_num)⟩)
      (by
        rw [Fin.forall_fin_two]
        refine ⟨fun x hx => ?_, fun x hx => ?_⟩
        · simp only [hZ₁, hZ₃, Matrix.cons_val_zero]
          refine ⟨(hs01 _).trans_lt (by norm_num), ?_⟩
          have h1 := hs01 (1 - x)
          have h2 := hkb x hx
          rw [abs_le] at h1 h2
          rw [abs_lt]
          constructor <;> linarith
        · simp only [hZ₁, hZ₃, Matrix.cons_val_one, Matrix.cons_val_zero, abs_neg, abs_zero]
          exact ⟨by norm_num, (hkb x hx).trans_lt (by norm_num)⟩)
      (by
        rw [Fin.forall_fin_two]
        constructor <;> simp [hZ₁, hZ₃, hk0, Real.smoothTransition.one_of_one_le])
      (fun u hu x hx h => by
        simp only [hY₂, hZ₁, hZ₃, Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢
        have hgx : g x = 0 := by
          have h1 : (1 - u) * g x + u * g x = g x := by ring
          have h2 : (1 - u) * -g x + u * -g x = -g x := by ring
          linarith
        rw [hhigh x (hgneg x hx hgx.le)]
        have hc := hcross x hx hgx
        have : 1 / 2 < (1 - u) * 1 + u * (Real.smoothTransition (1 - x) + k x) -
            ((1 - u) * 0 + u * -k x) := by
          rcases hu.2.eq_or_lt with h1 | h1
          · rw [h1]
            linarith
          · nlinarith [mul_nonneg hu.1 (show 0 ≤ Real.smoothTransition (1 - x) + 2 * k x - 1 / 2
              by linarith)]
        exact this.trans_le (le_abs_self _))
      hin₂
  have hpic : graphRibbon (Y₂ 0) (Z₃ 0) ∪ graphRibbon (Y₂ 1) (Z₃ 1) =
      graphRibbon g (fun x => Real.smoothTransition (1 - x) + k x) ∪
        graphRibbon (fun x => -g x) fun x => -k x := by
    simp [hY₂, hZ₃]
  refine ⟨T₃, StatedTangle.IsotopicB.trans (StatedTangle.IsotopicB.trans hiso₁ hiso₂) hiso₃,
    by rw [hin₃, hpic],
    by rw [hout₃, hout₂, hout₁], fun E μ ν hE hTE => ?_, n, m, c, a₁, σ, h₁, j, e, hT₃,
    fun τ hτ s hs => ⟨?_, ?_⟩⟩
  · have e1 : graphRibbonEnd (Y₀ 0 0) (Z₀ 0 0) = turnEndUpper 1 := by
      ext p
      simp [hY₀, hZ₀, graphRibbonEnd, Real.smoothTransition.one]
    have e2 : graphRibbonEnd (Y₀ 1 0) (Z₀ 1 0) = turnEndLower 1 := by
      ext p
      simp [hY₀, hZ₀, graphRibbonEnd]
    have e3 : graphRibbonEnd (Y₂ 0 0) (Z₃ 0 0) = upperEnd := by
      ext p
      simp [hY₂, hZ₃, graphRibbonEnd, Real.smoothTransition.one, hg0, hk0]
    have e4 : graphRibbonEnd (Y₂ 1 0) (Z₃ 1 0) = lowerEnd := by
      ext p
      simp [hY₂, hZ₃, graphRibbonEnd, hg0, hk0]
    rw [← e1, ← e2] at hTE
    rw [← e3, ← e4]
    exact hst₃ E μ ν hE (hst₂ E μ ν hE (hst₁ E μ ν hE hTE))
  · have h := hwin 0 τ hτ s hs
    simpa [hY₂, hZ₃] using h
  · have h := hwin 1 τ hτ s hs
    simpa [hY₂, hZ₃] using h

end Skein.KRel
