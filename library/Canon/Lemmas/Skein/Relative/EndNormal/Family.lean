/-
Families of relative framed links: their ends, and the slices of a two-parameter family.
-/
import Canon.Lemmas.Skein.Relative.EndNormal.Germ
import Canon.Lemmas.Skein.Relative.FamilyTrans

/-!
# Ends and slices of families of relative framed links

Along a family of parametrised relative framed links every end of every rectangle stays on the
framed point on which it begins (`Skein.IsRelFamily.endGerm_zero_eq`): the centre of the end
moves continuously in the finite set of the centres of the framed points.

A family of links together with a two-parameter family of rectangles, one of which is put in the
place of the rectangle `j`, gives a family of links along every smooth path of parameters
(`Skein.IsRelFamily.update_of_contMDiffOn`).

## Main results

* `Skein.arcSet_congr`: rectangles which agree on `[0, 1] × [-1, 1]` sweep out the same set.
* `Skein.IsRelLinkParam.exists_endGerm_zero_eq`: every end of a rectangle is a framed point.
* `Skein.IsRelLinkParam.exists_endGerm_eq`: every framed point is an end of a rectangle.
* `Skein.IsRelFamily.endGerm_zero_eq`: the framed point of an end is constant along a family.
* `Skein.IsRelFamily.update_of_contMDiffOn`: slices of a two-parameter family.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- Rectangles which agree on `[0, 1] × [-1, 1]` sweep out the same set. -/
theorem arcSet_congr {m : ℕ} {a a' : Fin m → ℝ × ℝ → W}
    (h : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j p = a' j p) : arcSet a = arcSet a' := by
  ext x
  constructor
  · rintro ⟨j, s, t, h0, h1, ht, rfl⟩
    exact ⟨j, s, t, h0, h1, ht, (h j (s, t) ⟨⟨h0, h1⟩, abs_le.1 ht⟩).symm⟩
  · rintro ⟨j, s, t, h0, h1, ht, rfl⟩
    exact ⟨j, s, t, h0, h1, ht, h j (s, t) ⟨⟨h0, h1⟩, abs_le.1 ht⟩⟩

variable [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}

/-- Every end of a rectangle of a relative framed link, read from that end, is a framed point
run through along its direction. -/
theorem IsRelLinkParam.exists_endGerm_zero_eq {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) (j : Fin m) (e : Bool) :
    ∃ i, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t := by
  obtain ⟨i, i', hi⟩ := h.2.2.2.2.2.2.2.1 j
  cases e
  · refine ⟨i, fun t ht => ?_⟩
    rw [endGerm_false, (hi (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).1, neg_neg]
  · refine ⟨i', fun t ht => ?_⟩
    rw [endGerm_true, sub_zero]
    exact (hi t ht).2

/-- Every framed point is the end of a rectangle of a parametrised relative framed link. -/
theorem IsRelLinkParam.exists_endGerm_eq {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (hp : IsRelLinkParam I N ξ b a) (hξ : IsFramedPoints I N ξ)
    (i : Fin k) :
    ∃ (j : Fin m) (e : Bool), ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t := by
  obtain ⟨j, hj⟩ := hp.2.2.2.2.2.2.2.2 i
  obtain ⟨i₀, i₁, hends⟩ := hp.2.2.2.2.2.2.2.1 j
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rcases hj with hj | hj
  · have hi : i₀ = i := by
      have h1 := (hends 0 h0).1
      rw [hj, neg_zero] at h1
      exact (hξ.2.2.1 i₀ i 0 h0 0 h0 h1.symm).1
    subst hi
    refine ⟨j, false, fun t ht => ?_⟩
    rw [endGerm_false, (hends (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).1, neg_neg]
  · have hi : i₁ = i := by
      have h1 := (hends 0 h0).2
      rw [hj] at h1
      exact (hξ.2.2.1 i₁ i 0 h0 0 h0 h1.symm).1
    subst hi
    refine ⟨j, true, fun t ht => ?_⟩
    rw [endGerm_true, sub_zero]
    exact (hends t ht).2

/-- **The ends are constant along a family.**  If at one time of a family of relative framed
links the end `e` of the rectangle `j` is the framed point `ξ i`, then it is this framed point
at all times. -/
theorem IsRelFamily.endGerm_zero_eq {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (hba : IsRelFamily I N ξ b a) (hξ : IsFramedPoints I N ξ) {u u' : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1) {j : Fin m} {e : Bool} {i : Fin k}
    (h : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a u j) e (0, t) = ξ i t) :
    ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a u' j) e (0, t) = ξ i t := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem : endFlip e (0, 0) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    endFlip_mem ⟨⟨le_rfl, zero_le_one⟩, h0⟩
  -- the centre of the end moves continuously in the finite set of the centres
  have hcont : ContinuousOn (fun w : ℝ => endGerm (a w j) e (0, 0)) (Icc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := (hba.2.1 j).continuousOn
    have h2 : Continuous fun w : ℝ => ((w, endFlip e (0, 0)) : ℝ × ℝ × ℝ) := by fun_prop
    refine (h1.comp h2.continuousOn fun w _ => ⟨mem_univ _, hmem⟩).congr fun w _ => ?_
    rw [endGerm_apply]
    rfl
  have hmaps : MapsTo (fun w : ℝ => endGerm (a w j) e (0, 0)) (Icc (0 : ℝ) 1)
      (range fun i' => ξ i' 0) := by
    intro w hw
    obtain ⟨i', hi'⟩ := (hba.2.2 w hw).exists_endGerm_zero_eq j e
    exact ⟨i', (hi' 0 h0).symm⟩
  have hconst := isPreconnected_Icc.constant_of_mapsTo (finite_range _).isDiscrete hcont hmaps
    hu' hu
  obtain ⟨i', hi'⟩ := (hba.2.2 u' hu').exists_endGerm_zero_eq j e
  have hii : i' = i := by
    refine (hξ.2.2.1 i' i 0 h0 0 h0 ?_).1
    rw [← hi' 0 h0, ← h 0 h0]
    exact hconst
  intro t ht
  rw [hi' t ht, hii]

/-- **Slices of a two-parameter family.**  Let `(b u, a u)` be a family of relative framed links
and `A v u` rectangles depending smoothly on two parameters.  If along a smooth path
`w ↦ (γ₁ w, γ₂ w)` of parameters the closed bands `b (γ₂ w)` and the rectangles `a (γ₂ w)`, with
`A (γ₁ w) (γ₂ w)` in the place of the rectangle `j`, parametrise a relative framed link for
every `w` in `[0, 1]`, then they are a family of relative framed links. -/
theorem IsRelFamily.update_of_contMDiffOn {b : ℝ → Fin n → ℝ × ℝ → W}
    {a : ℝ → Fin m → ℝ × ℝ → W} (hba : IsRelFamily I N ξ b a) (j : Fin m)
    {A : ℝ → ℝ → ℝ × ℝ → W}
    (hA : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ × ℝ => A q.1 q.2.1 q.2.2)
      (univ ×ˢ (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1))))
    {γ₁ γ₂ : ℝ → ℝ} (hγ₁ : ContDiff ℝ ∞ γ₁) (hγ₂ : ContDiff ℝ ∞ γ₂)
    (hp : ∀ w ∈ Icc (0 : ℝ) 1, IsRelLinkParam I N ξ (b (γ₂ w))
      (Function.update (a (γ₂ w)) j (A (γ₁ w) (γ₂ w)))) :
    IsRelFamily I N ξ (fun w => b (γ₂ w))
      fun w => Function.update (a (γ₂ w)) j (A (γ₁ w) (γ₂ w)) := by
  have hρ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      fun q : ℝ × ℝ × ℝ => ((γ₂ q.1, q.2) : ℝ × ℝ × ℝ) :=
    ((hγ₂.comp contDiff_fst).prodMk contDiff_snd).contMDiff
  have hρ' : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ∞
      fun q : ℝ × ℝ × ℝ => ((γ₁ q.1, γ₂ q.1, q.2) : ℝ × ℝ × ℝ × ℝ) :=
    ((hγ₁.comp contDiff_fst).prodMk ((hγ₂.comp contDiff_fst).prodMk contDiff_snd)).contMDiff
  refine ⟨fun i => (hba.1 i).comp hρ, fun j' => ?_, hp⟩
  by_cases hj : j' = j
  · subst hj
    simp only [Function.update_self]
    exact hA.comp hρ'.contMDiffOn fun q hq => ⟨mem_univ _, mem_univ _, hq.2⟩
  · simp only [Function.update_of_ne hj]
    exact (hba.2.1 j').comp hρ.contMDiffOn fun q hq => ⟨mem_univ _, hq.2⟩

end Skein
