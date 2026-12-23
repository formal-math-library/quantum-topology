import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Matched
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Height

/-!
# Heights with one order over every double point

Two choices of heights over one shadow that put the same branch above at every double point give
links that are isotopic component by component.

## Main results

* `Canon.Link.isIsotopicMatching_withHeight`
-/

noncomputable section

open scoped ContDiff
open Set Function

namespace Canon.Link

variable {L : Link}

/-- Heights that put the same branch above at every double point give links that are isotopic
component by component. -/
theorem isIsotopicMatching_withHeight (hg : L.IsGeneric) {f g : Fin L.numComponents → ℝ → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hpf : ∀ i, Periodic (f i) 1)
    (hsf : L.SeparatesDoublePoints f) (hgs : ∀ i, ContDiff ℝ ∞ (g i))
    (hpg : ∀ i, Periodic (g i) 1) (hsg : L.SeparatesDoublePoints g)
    (hord : ∀ p q : Fin L.numComponents × ℝ, p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 →
      L.shadow p.1 p.2 = L.shadow q.1 q.2 → f p.1 p.2 < f q.1 q.2 → g p.1 p.2 < g q.1 q.2) :
    (L.withHeight hg f hf hpf hsf).IsIsotopicMatching (L.withHeight hg g hgs hpg hsg) id id := by
  let F : ℝ → Fin L.numComponents → ℝ → ℝ := fun u i t => (1 - u) * f i t + u * g i t
  have hsep : ∀ u ∈ Icc (0 : ℝ) 1, L.SeparatesDoublePoints (F u) := fun u hu p q hp hq hs he => by
    simp only [F] at he
    by_contra hne
    have key : ∀ {a b c d : ℝ}, a < b → c < d → (1 - u) * a + u * c < (1 - u) * b + u * d :=
      fun {a b c d} hab hcd => by
        rcases hu.1.eq_or_lt with rfl | hu0
        · linarith
        · nlinarith [mul_le_mul_of_nonneg_left hab.le (sub_nonneg.2 hu.2),
            mul_lt_mul_of_pos_left hcd hu0]
    rcases lt_trichotomy (f p.1 p.2) (f q.1 q.2) with h | h | h
    · exact (key h (hord p q hp hq hs h)).ne he
    · exact hne (hsf p q hp hq hs h)
    · exact (key h (hord q p hq hp hs.symm h)).ne he.symm
  have hFs : ∀ u i, ContDiff ℝ ∞ (F u i) := fun u i =>
    (contDiff_const.mul (hf i)).add (contDiff_const.mul (hgs i))
  have hFp : ∀ u i, Periodic (F u i) 1 := fun u i t => by simp [F, hpf i t, hpg i t]
  refine isIsotopicMatching_of_family (n := L.numComponents) (a := 0) (b := 1)
    (H := fun i u t => !₂[L.curve i t 0, L.curve i t 1, F u i t]) (fun i => ?_)
    (fun u hu => ⟨L.withHeight hg (F u) (hFs u) (hFp u)
      (hsep u (by rwa [uIcc_of_le zero_le_one] at hu)), Equiv.refl _, fun i => rfl⟩)
    (La := L.withHeight hg f hf hpf hsf) (Lb := L.withHeight hg g hgs hpg hsg)
    (Equiv.refl _) (fun i => funext fun t => ?_) (Equiv.refl _) (fun i => funext fun t => ?_)
  · have hx := fun j => (contDiff_euclidean.1 (L.smooth i) j).comp
      (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ))
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp [uncurry, F]
    · exact hx 0
    · exact hx 1
    · exact ((contDiff_const.sub contDiff_fst).mul ((hf i).comp contDiff_snd)).add
        (contDiff_fst.mul ((hgs i).comp contDiff_snd))
  · show (!₂[L.curve i t 0, L.curve i t 1, f i t] : EuclideanSpace ℝ (Fin 3)) = _
    simp [F]
  · show (!₂[L.curve i t 0, L.curve i t 1, g i t] : EuclideanSpace ℝ (Fin 3)) = _
    simp [F]

end Canon.Link

end
