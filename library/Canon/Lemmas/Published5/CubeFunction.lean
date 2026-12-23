/-
Framed functions on a cube.
-/
import Canon.Lemmas.Published5.CutHeight
import Canon.Lemmas.Published5.EmbeddedFraming
import Canon.Lemmas.Published5.SlideFunction

/-!
# Framed functions on a cube

The cube of the points with coordinates from `-2` to `2`, cut at the ends of every direction, is a
bordism.  The framed functions on `ℝ^(d+1)` that are the height on its sides and have its slices at
the two ends as level sets give framed functions on it.  Such are the functions `t + c χ t` of the
height `t`, for a function `χ` that vanishes near the ends and changes slowly and a function `c` of
the other coordinates that vanishes near the sides.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Published5

open HigherBord HigherTangle

variable {d l : ℕ} {s : ExtSimplex l}

/-- A framed function on `ℝ^(d+1)` gives one on the cube. -/
theorem exists_framedFunctionOn_cube
    (G : FramedFunction (𝓡 (d + 1)) (EuclideanSpace ℝ (Fin (d + 1)))) (s : ExtSimplex l) :
    ∃ F : FramedFunctionOn (d + 1) (fibre (cubeBord d l).M s),
      (∀ x h, F.toFun ⟨boxEquiv d x, h⟩ = G.toFun x) ∧
        ∀ x h, IsFramedCoordinateSystem F.toFun ⟨boxEquiv d x, h⟩ (F.frame ⟨boxEquiv d x, h⟩)
          (fun y => boxEquiv d (x + y)) (G.translate x) := by
  have hγ := isSmoothEmbedding_boxEquiv d
  obtain ⟨F, h1, h2⟩ := FramedFunctionOn.exists_of_framedFunction hγ G
    fun b hb => ⟨(boxEquiv d).surjective b, eventually_mem_fibre_cubeBord hb⟩
  exact ⟨F, h1, fun x h => FramedFunctionOn.isFramedCoordinateSystem_of_framedFunction hγ h1 h
    (eventually_mem_fibre_cubeBord h) (h2 x h)⟩

section Slide

variable {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ' : ∀ t, |deriv χ t| < 1)
  (hχ0 : ∀ t, 1 ≤ |t| → χ t = 0) {c : (Fin d → ℝ) → ℝ} (hc : ∀ y, |c y| ≤ 1)
  (hc0 : ∀ y i, 1 ≤ |y i| → c y = 0)

include hχ hχ' hχ0 hc hc0

/-- The function `t + c χ t` can be cut at the ends and at the sides of the cube. -/
theorem isCut_slide {f : fibre (cubeBord d l).M s → ℝ}
    (hf : ∀ b, f b = height b.1 + c (fun i => b.1 (Sum.inr i.castSucc)) * χ (height b.1)) :
    IsCut (cubeBord d l) s f := by
  have h1 : ∀ (i : Fin (d + 1)) (j : Fin 2) (t : ℝ),
      t ∈ Icc (((cubeBord d l).I i).a j s) (((cubeBord d l).I i).b j s) → 1 ≤ |t| := by
    intro i j t ht
    rw [le_abs]
    fin_cases j
    · exact Or.inr (le_neg_of_le_neg ht.2)
    · exact Or.inl ht.1
  refine ⟨fun b j t ht => ?_, fun b i j hb => ?_⟩
  · have h2 := hχ0 t (h1 _ j t ht)
    have hm := strictMono_slide hχ hχ' (hc fun i => b.1 (Sum.inr i.castSucc))
    have h3 := hm.lt_iff_lt (a := height b.1) (b := t)
    have h4 := hm.lt_iff_lt (a := t) (b := height b.1)
    simp only [h2, mul_zero, add_zero] at h3 h4
    rw [hf]
    exact ⟨h3, h4⟩
  · rw [hf, hc0 _ i (h1 _ j _ hb), zero_mul, add_zero]

/-- The function `t + c χ t` is a framed function on the cube. -/
theorem exists_slideFunction (hc' : ContDiff ℝ ∞ c) (s : ExtSimplex l) :
    ∃ F : BordFramedFunction (cubeBord d l) s,
      (∀ b, F.toFun b = height b.1 + c (fun i => b.1 (Sum.inr i.castSucc)) * χ (height b.1)) ∧
        F.IsTypical (-1) := by
  obtain ⟨G, hG, hG'⟩ := exists_framedFunction_slide hχ hχ' hc' hc
  obtain ⟨F, h1, h1'⟩ := exists_framedFunctionOn_cube G s
  have h2 : ∀ b, F.toFun b =
      height b.1 + c (fun i => b.1 (Sum.inr i.castSucc)) * χ (height b.1) := fun b => by
    obtain ⟨b, hb⟩ := b
    obtain ⟨x, rfl⟩ := (boxEquiv d).surjective b
    exact (h1 x hb).trans (hG x)
  refine ⟨.ofIsCut F (isCut_slide hχ hχ' hχ0 hc hc0 h2), h2, fun b => ?_⟩
  obtain ⟨b, hb⟩ := b
  obtain ⟨x, rfl⟩ := (boxEquiv d).surjective b
  have h3 : G.IsKTypical (-1) := fun y hy => (hy (hG' y)).elim
  exact ⟨_, _, h3.translate x, h1' x hb⟩

end Slide

end Published5
