/-
Two graph strands at the boundary moved along a straight line of pictures.
-/
import Canon.Lemmas.Skein.Wall.GraphStrandsMove

/-!
# Two graph strands moved along a straight line

The special case of `Skein.KRel.exists_isotopicB_graphRibbons` in which the family of pictures
is the straight line from the picture `(Y, Z)` to the picture `(Y', Z')`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} {L : Type}

/-- **Two graph strands moved along a straight line.**  The stated tangle `T` is the picture
`(Y, Z)` of two graph ribbons inside the half-ball; the picture `(Y', Z')` agrees with it where
`x₀ ≥ 2` and has the same heights of the two ends; both pictures lie strictly inside the box,
and at all times `u ∈ [0, 1]` the two ribbons of the picture
`((1 - u) Y + u Y', (1 - u) Z + u Z')` are disjoint.  Then `T` is isotopic to a stated tangle
`T₁` which is the picture `(Y', Z')` inside the half-ball and `T` outside, with the states of
`T`, and with the two new ribbons as end windows of a parametrisation. -/
theorem exists_isotopicB_graphRibbons_of_line [T2Space S] (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) {Y Z Y' Z' : Fin 2 → ℝ → ℝ} (hY : ∀ k, ContDiff ℝ ∞ (Y k))
    (hZ : ∀ k, ContDiff ℝ ∞ (Z k)) (hY' : ∀ k, ContDiff ℝ ∞ (Y' k))
    (hZ' : ∀ k, ContDiff ℝ ∞ (Z' k))
    (hfix : ∀ k x, 2 ≤ x → Y' k x = Y k x ∧ Z' k x = Z k x)
    (hYb : ∀ k, ∀ x ∈ Icc (0 : ℝ) 3, |Y k x| < 3 ∧ |Y' k x| < 3)
    (hZb : ∀ k, ∀ x ∈ Icc (0 : ℝ) 3, |Z k x| < 11 / 4 ∧ |Z' k x| < 11 / 4)
    (hZ0 : ∀ k, Z' k 0 = Z k 0)
    (hdisj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 3,
      (1 - u) * Y 0 x + u * Y' 0 x = (1 - u) * Y 1 x + u * Y' 1 x →
      1 / 2 < |(1 - u) * Z 0 x + u * Z' 0 x - ((1 - u) * Z 1 x + u * Z' 1 x)|)
    {T : StatedTangle I (I.boundary S) L}
    (hT : T.1.1 ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f ''
      ((graphRibbon (Y 0) (Z 0) ∪ graphRibbon (Y 1) (Z 1)) ∩ standardHalfBall)) :
    ∃ T₁ : StatedTangle I (I.boundary S) L, T.IsotopicB T₁ ∧
      T₁.1.1 ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f ''
        ((graphRibbon (Y' 0) (Z' 0) ∪ graphRibbon (Y' 1) (Z' 1)) ∩ standardHalfBall) ∧
      T₁.1.1 \ Prod.map ψ f '' standardHalfBall = T.1.1 \ Prod.map ψ f '' standardHalfBall ∧
      (∀ (E : L → Set (S × ℝ)) (μ ν : L),
        (∀ l, Disjoint (E l) (Prod.map ψ f '' standardHalfBall)) →
        T.1.2 = addEnds E (Prod.map ψ f '' graphRibbonEnd (Y 0 0) (Z 0 0))
          (Prod.map ψ f '' graphRibbonEnd (Y 1 0) (Z 1 0)) μ ν →
        T₁.1.2 = addEnds E (Prod.map ψ f '' graphRibbonEnd (Y' 0 0) (Z' 0 0))
          (Prod.map ψ f '' graphRibbonEnd (Y' 1 0) (Z' 1 0)) μ ν) ∧
      ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a₁ : Fin m → ℝ × ℝ → S × ℝ)
        (σ : Fin m → Bool → L) (h₁ : IsTangleParam I (I.boundary S) c a₁) (j : Fin 2 → Fin m)
        (e : Fin 2 → Bool), T₁ = StatedTangle.ofParam h₁ σ ∧
        ∀ k, ∀ τ ∈ Icc (0 : ℝ) (1 / 8), ∀ s ∈ Icc (-1 : ℝ) 1, a₁ (j k) (fromEnd (e k) τ, s) =
          halfChart ψ f ((20 * τ, Y' k (20 * τ)), Z' k (20 * τ) + s / 4) := by
  set Yf : Fin 2 → ℝ → ℝ → ℝ := fun k u x => (1 - u) * Y k x + u * Y' k x with hYf
  set Zf : Fin 2 → ℝ → ℝ → ℝ := fun k u x => (1 - u) * Z k x + u * Z' k x with hZf
  have hY0 : ∀ k, Yf k 0 = Y k := fun k => by
    funext x
    simp [hYf]
  have hY1 : ∀ k, Yf k 1 = Y' k := fun k => by
    funext x
    simp [hYf]
  have hZ0' : ∀ k, Zf k 0 = Z k := fun k => by
    funext x
    simp [hZf]
  have hZ1 : ∀ k, Zf k 1 = Z' k := fun k => by
    funext x
    simp [hZf]
  have hsm : ∀ {g g' : ℝ → ℝ}, ContDiff ℝ ∞ g → ContDiff ℝ ∞ g' →
      ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1) * g q.2 + q.1 * g' q.2 := fun hg hg' =>
    ((contDiff_const.sub contDiff_fst).mul (hg.comp contDiff_snd)).add
      (contDiff_fst.mul (hg'.comp contDiff_snd))
  have hconv : ∀ {u b p q : ℝ}, u ∈ Icc (0 : ℝ) 1 → |p| < b → |q| < b →
      |(1 - u) * p + u * q| < b := by
    intro u b p q hu hp hq
    rw [abs_lt] at hp hq ⊢
    rcases le_or_gt u (1 / 2) with h | h
    · constructor <;>
        nlinarith [mul_pos (show 0 < 1 - u by linarith) (show 0 < p + b by linarith),
          mul_nonneg hu.1 (show 0 ≤ q + b by linarith),
          mul_pos (show 0 < 1 - u by linarith) (show 0 < b - p by linarith),
          mul_nonneg hu.1 (show 0 ≤ b - q by linarith)]
    · constructor <;>
        nlinarith [mul_nonneg (show 0 ≤ 1 - u by linarith [hu.2]) (show 0 ≤ p + b by linarith),
          mul_pos (show 0 < u by linarith) (show 0 < q + b by linarith),
          mul_nonneg (show 0 ≤ 1 - u by linarith [hu.2]) (show 0 ≤ b - p by linarith),
          mul_pos (show 0 < u by linarith) (show 0 < b - q by linarith)]
  obtain ⟨T₁, hiso, hin, hout, hst, n, m, c, a₁, σ, h₁, j, e, hT₁, hwin⟩ :=
    exists_isotopicB_graphRibbons (Y := Yf) (Z := Zf) hψ hf (fun k => hsm (hY k) (hY' k))
      (fun k => hsm (hZ k) (hZ' k))
      (fun k u _ x hx => by
        simp only [hYf, hZf, (hfix k x hx).1, (hfix k x hx).2]
        constructor <;> ring)
      (fun k u hu x hx => hconv hu (hYb k x hx).1 (hYb k x hx).2)
      (fun k u hu x hx => hconv hu (hZb k x hx).1 (hZb k x hx).2)
      (fun k u _ => by
        simp only [hZf, hZ0 k]
        ring)
      hdisj (by rw [hY0, hY0, hZ0', hZ0']; exact hT)
  rw [hY1, hY1, hZ1, hZ1] at hin
  refine ⟨T₁, hiso, hin, hout, fun E μ ν hE hTE => ?_, n, m, c, a₁, σ, h₁, j, e, hT₁,
    fun k τ hτ s hs => ?_⟩
  · have h := hst E μ ν hE
    rw [hY0, hY0, hZ0', hZ0', hY1, hY1, hZ1, hZ1] at h
    exact h hTE
  · have h := hwin k τ hτ s hs
    rw [hY1, hZ1] at h
    exact h

end Skein.KRel
