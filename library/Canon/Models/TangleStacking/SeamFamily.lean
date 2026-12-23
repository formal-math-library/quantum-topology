import Canon.Models.TangleStacking.SeamSwitch
import Canon.Models.TangleStacking.SeamExact

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- A point of the side circle of an annulus of `R` that is a point of the lower factor `T` is
carried by the level map exactly to the point placed by the lower horizontal map `f`. -/
theorem side_circle_low_exact {R T T' TT : RibbonTangle Lab} {P f f' φ : ℝ × ℝ → ℝ} {η n : ℝ}
    (hP : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) P) (hPpos : ∀ p, 0 < fderiv ℝ P p (1, 0))
    (hη : 0 < η) (hη2 : 4 * η ≤ 1 / 2) (hTT : T.IsStacking T' TT) (hT : T.target = T'.source)
    (eTT : ∀ X, φ (P ((TT.toFun X).1, (TT.toFun X).2.2), (TT.toFun X).2.2) =
      seamBlend f f' n η ((TT.toFun X).1, (TT.toFun X).2.2))
    (hsubT : flagMap (lowPlace fun q => P (q.1, q.2 / 2)) '' ⋃ c, T.flagsOf c ⊆
      ⋃ c, R.flagsOf c)
    (hsubT' : flagMap (highPlace fun q => P (q.1, (1 + q.2) / 2)) '' ⋃ c, T'.flagsOf c ⊆
      ⋃ c, R.flagsOf c)
    (hεT : StraightAt T (4 * η)) (hεT' : StraightAt T' (4 * η))
    (hrow : ∀ h, 1 - 4 * η < h → h ≤ 1 → ∀ k : Fin T.target.length,
      f ((k : ℝ) - 1 / 4, h) = (k : ℝ) - 1 / 4 + n ∧ f ((k : ℝ) + 1 / 4, h) = (k : ℝ) + 1 / 4 + n)
    {j : Fin R.annuli} {z₀ : Circle} (W : (Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I))
    (he : R.toFun (.inr (j, z₀, 0)) = lowPlace (fun q => P (q.1, q.2 / 2)) (T.toFun W)) :
    levelMap φ (lowPlace (fun q => P (q.1, q.2 / 2)) (T.toFun W)) = lowPlace f (T.toFun W) := by
  have h1 := (T.mem_Icc W).2
  rcases le_or_gt (T.toFun W).2.2 (1 - 4 * η) with hlow | hhigh
  · exact levelMap_lowPlace_exact hTT eTT (fun x h hh => seamBlend_of_le f f' n hη hh x) W
      (by linarith)
  · have hend : ∃ k : Fin T.target.length, (T.toFun W).1 = (k : ℝ) - 1 / 4 ∨
        (T.toFun W).1 = (k : ℝ) + 1 / 4 := by
      rcases lt_or_eq_of_le h1 with hlt | heq
      · exact side_circle_top_edge (lowPlace_half_injective hP hPpos) hsubT hεT hη2 he hhigh hlt
      · exact side_circle_seam_edge hP hPpos hT hsubT hsubT' hεT hεT' hη2 he heq
    obtain ⟨k, hk⟩ := hend
    obtain ⟨hl, hr⟩ := hrow _ hhigh h1 k
    refine levelMap_lowPlace_of_fix hη hTT eTT W ?_
    rcases hk with hk | hk <;> rw [hk]
    · exact hl
    · exact hr

/-- A point of the side circle of an annulus of `R` that is a point of the upper factor `T'` is
carried by the level map exactly to the point placed by the upper horizontal map `f'`. -/
theorem side_circle_high_exact {R T T' TT : RibbonTangle Lab} {P f f' φ : ℝ × ℝ → ℝ} {η n : ℝ}
    (hP : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) P) (hPpos : ∀ p, 0 < fderiv ℝ P p (1, 0))
    (hη : 0 < η) (hη2 : 4 * η ≤ 1 / 2) (hTT : T.IsStacking T' TT) (hT : T.target = T'.source)
    (eTT : ∀ X, φ (P ((TT.toFun X).1, (TT.toFun X).2.2), (TT.toFun X).2.2) =
      seamBlend f f' n η ((TT.toFun X).1, (TT.toFun X).2.2))
    (hsubT : flagMap (lowPlace fun q => P (q.1, q.2 / 2)) '' ⋃ c, T.flagsOf c ⊆
      ⋃ c, R.flagsOf c)
    (hsubT' : flagMap (highPlace fun q => P (q.1, (1 + q.2) / 2)) '' ⋃ c, T'.flagsOf c ⊆
      ⋃ c, R.flagsOf c)
    (hεT : StraightAt T (4 * η)) (hεT' : StraightAt T' (4 * η))
    (hrow' : ∀ h, 0 ≤ h → h < 4 * η → ∀ k : Fin T'.source.length,
      f' ((k : ℝ) - 1 / 4, h) = (k : ℝ) - 1 / 4 + n ∧
        f' ((k : ℝ) + 1 / 4, h) = (k : ℝ) + 1 / 4 + n)
    {j : Fin R.annuli} {z₀ : Circle} (W : (Fin T'.bands × I × I) ⊕ (Fin T'.annuli × Circle × I))
    (he : R.toFun (.inr (j, z₀, 0)) =
      highPlace (fun q => P (q.1, (1 + q.2) / 2)) (T'.toFun W)) :
    levelMap φ (highPlace (fun q => P (q.1, (1 + q.2) / 2)) (T'.toFun W)) =
      highPlace f' (T'.toFun W) := by
  have h0 := (T'.mem_Icc W).1
  rcases le_or_gt (4 * η) (T'.toFun W).2.2 with hhigh | hlow
  · exact levelMap_highPlace_exact hTT eTT (fun x h hh => seamBlend_of_ge f f' n hη hh x) W
      (by linarith)
  · have hend : ∃ k : Fin T'.source.length, (T'.toFun W).1 = (k : ℝ) - 1 / 4 ∨
        (T'.toFun W).1 = (k : ℝ) + 1 / 4 := by
      rcases lt_or_eq_of_le h0 with hpos | heq
      · exact side_circle_bottom_edge (highPlace_half_injective hP hPpos) hsubT' hεT' hη2 he
          hlow hpos
      ·
        have hlen : T.target.length = T'.source.length := congrArg List.length hT
        obtain ⟨⟨k, hk⟩, hy⟩ := inRow_of_low hεT' hη2 W hlow
        obtain ⟨W₀, hW₀⟩ := exists_of_high hεT hη2 (Fin.cast hlen.symm k) hk
          (by linarith [hεT.1]) le_rfl
        have he₀ : R.toFun (.inr (j, z₀, 0)) =
            lowPlace (fun q => P (q.1, q.2 / 2)) (T.toFun W₀) := by
          rw [he, hW₀]
          have hW : T'.toFun W = ((T'.toFun W).1, 0, 0) :=
            Prod.ext rfl (Prod.ext hy heq.symm)
          rw [hW]
          simp only [lowPlace, highPlace]
          norm_num
        have h1 : (T.toFun W₀).2.2 = 1 := by rw [hW₀]
        obtain ⟨k₁, hk₁⟩ := side_circle_seam_edge hP hPpos hT hsubT hsubT' hεT hεT' hη2 he₀ h1
        refine ⟨Fin.cast hlen k₁, ?_⟩
        have hx : (T.toFun W₀).1 = (T'.toFun W).1 := by rw [hW₀]
        rw [← hx]
        exact hk₁
    obtain ⟨k, hk⟩ := hend
    obtain ⟨hl, hr⟩ := hrow' _ h0 hlow k
    refine levelMap_highPlace_of_fix hη hTT eTT W ?_
    rcases hk with hk | hk <;> rw [hk]
    · exact hl
    · exact hr

end TangleStacking
