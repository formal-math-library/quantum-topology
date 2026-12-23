import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Labels
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Height

/-!
# Heights that keep the order of the branches

Over a projection, moving the heights linearly to new ones that keep the upper branch of every
double point upper is an isotopy.
-/

noncomputable section

open scoped ContDiff
open Set Function

namespace Canon.Link

variable {L : Link} {f : Fin L.numComponents → ℝ → ℝ}

/-- Heights that keep the order of the branches separate the double points. -/
theorem separatesDoublePoints_of_lt
    (hord : ∀ p q : Fin L.numComponents × ℝ, p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 →
      L.shadow p.1 p.2 = L.shadow q.1 q.2 → L.curve p.1 p.2 2 < L.curve q.1 q.2 2 →
        f p.1 p.2 < f q.1 q.2) :
    L.SeparatesDoublePoints f := by
  intro p q hp hq hs he
  by_contra hne
  have hz : L.curve p.1 p.2 2 ≠ L.curve q.1 q.2 2 := fun h0 => hne <| by
    refine L.eq_of_sameParam_of_mem hp hq (L.eq_imp _ _ _ _ ?_)
    simp only [shadow, Prod.mk.injEq] at hs
    ext j; fin_cases j; exacts [hs.1, hs.2, h0]
  rcases hz.lt_or_gt with h | h
  exacts [(hord p q hp hq hs h).ne he, (hord q p hq hp hs.symm h).ne he.symm]

/-- New heights that keep, over every double point, the order of the two branches are reached by
an ambient isotopy keeping components and parameters. -/
theorem exists_ambientIsotopy_withHeight (hg : L.IsGeneric) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hp : ∀ i, Periodic (f i) 1)
    (hord : ∀ p q : Fin L.numComponents × ℝ, p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 →
      L.shadow p.1 p.2 = L.shadow q.1 q.2 → L.curve p.1 p.2 2 < L.curve q.1 q.2 2 →
        f p.1 p.2 < f q.1 q.2) :
    ∃ ψ : AmbientIsotopy, ∀ i t,
      ψ.toFun 1 (L.curve i t) = !₂[L.curve i t 0, L.curve i t 1, f i t] := by
  let F : ℝ → Fin L.numComponents → ℝ → ℝ := fun u i t => (1 - u) * L.curve i t 2 + u * f i t
  have hsep : ∀ u ∈ Icc (0 : ℝ) 1, L.SeparatesDoublePoints (F u) := fun u hu =>
    separatesDoublePoints_of_lt fun p q hpI hqI hs h => by
      have := hord p q hpI hqI hs h
      rcases hu.1.eq_or_lt with rfl | hu0
      · simpa [F] using h
      · simp only [F]
        nlinarith [mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 hu.2)]
  have hFs : ∀ u i, ContDiff ℝ ∞ (F u i) := fun u i =>
    (contDiff_const.mul (contDiff_euclidean.1 (L.smooth i) 2)).add (contDiff_const.mul (hf i))
  have hFp : ∀ u i, Periodic (F u i) 1 := fun u i t => by simp [F, L.periodic i t, hp i t]
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_of_family (n := L.numComponents) (a := 0) (b := 1)
    (H := fun i u t => !₂[L.curve i t 0, L.curve i t 1, F u i t]) (fun i => by
      refine contDiff_euclidean.2 fun j => ?_
      have hx := fun j => (contDiff_euclidean.1 (L.smooth i) j).comp
        (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ))
      fin_cases j <;> simp [uncurry, F]
      · exact hx 0
      · exact hx 1
      · exact ((contDiff_const.sub contDiff_fst).mul (hx 2)).add
          (contDiff_fst.mul ((hf i).comp contDiff_snd)))
    (fun u hu => ⟨L.withHeight hg (F u) (hFs u) (hFp u)
      (hsep u (by rwa [uIcc_of_le zero_le_one] at hu)), Equiv.refl _, fun i => rfl⟩)
  refine ⟨ψ, fun i t => ?_⟩
  rw [show (!₂[L.curve i t 0, L.curve i t 1, f i t] : EuclideanSpace ℝ (Fin 3)) =
    !₂[L.curve i t 0, L.curve i t 1, F 1 i t] by simp [F], ← hψ i t]
  congr 1
  ext j
  fin_cases j <;> simp [F]

/-- New heights that keep, over every double point, the order of the two branches give an
isotopic link. -/
theorem isIsotopic_withHeight (hg : L.IsGeneric) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hp : ∀ i, Periodic (f i) 1)
    (hord : ∀ p q : Fin L.numComponents × ℝ, p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 →
      L.shadow p.1 p.2 = L.shadow q.1 q.2 → L.curve p.1 p.2 2 < L.curve q.1 q.2 2 →
        f p.1 p.2 < f q.1 q.2) :
    L.IsIsotopic (L.withHeight hg f hf hp (separatesDoublePoints_of_lt hord)) :=
  let ⟨ψ, hψ⟩ := exists_ambientIsotopy_withHeight hg hf hp hord
  ⟨Equiv.refl _, ψ, fun _ => .id, hψ⟩

end Canon.Link
