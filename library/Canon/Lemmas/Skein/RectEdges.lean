/-
Two parametrisations of an embedded rectangle have the same pairs of long edges.
-/
import Canon.Lemmas.Skein.Wall.RectTransition

/-!
# The long edges of an embedded rectangle

Let `f` and `f'` be two parametrisations of one embedded rectangle of a manifold by the
rectangle `[0, 1] × [-1, 1]` (`Skein.bandRect`), both smooth with injective differential, whose
ends `t = 0` and `t = 1` are the points of the rectangle in a given set `B`; for a band of a
tangle `B` is the boundary of the manifold.  Then the two long edges `s = 1` and `s = -1` of `f'`
are the two long edges of `f`, in some order.  This file proves the part of this statement that is
used to show that a band has no parametrisation running upwards through both its ends: the long
edge `s = 1` of `f'` does not join the corner `f (0, 1)` to the corner `f (1, -1)`.

## Main results

* `Skein.false_of_edge_of_opposite_corners`: no long edge of one parametrisation of an embedded
  rectangle joins two corners on different long edges of another one.
-/

open Set
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- **A long edge of an embedded rectangle does not join opposite corners.**  Let `f` and `f'`
be injective maps of the rectangle `[0, 1] × [-1, 1]` into a manifold with the same image, smooth
on the rectangle with injective differential, and let the points of the image in a set `B` be
those of the two ends `t = 0` and `t = 1`, for both maps.  Then the long edge `s = 1` of `f'`
does not contain both the corner `f (0, 1)` and the corner `f (1, -1)`, which lie on different
long edges of `f`: between them it would pass through a point of the middle line `s = 0` of `f`,
an interior point of the rectangle, and the transition from `f` to `f'` sends interior points to
interior points. -/
theorem false_of_edge_of_opposite_corners {f f' : ℝ × ℝ → M} {B : Set M}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f bandRect)
    (hf' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f' bandRect)
    (hinj : InjOn f bandRect) (hinj' : InjOn f' bandRect)
    (himg : f '' bandRect = f' '' bandRect)
    (hd : ∀ p ∈ bandRect, Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f bandRect p))
    (hd' : ∀ p ∈ bandRect, Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f' bandRect p))
    (hB : ∀ p ∈ bandRect, f p ∈ B ↔ p.1 = 0 ∨ p.1 = 1)
    (hB' : ∀ p ∈ bandRect, f' p ∈ B ↔ p.1 = 0 ∨ p.1 = 1)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (ht₁ : t₁ ∈ Icc (0 : ℝ) 1)
    (h₀ : f' (t₀, 1) = f (0, 1)) (h₁ : f' (t₁, 1) = f (1, -1)) : False := by
  set θ := rectTransition f f' with hθ
  have hθc : ContinuousOn θ bandRect :=
    continuousOn_rectTransition hf'.continuousOn hf.continuousOn hinj himg.ge
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ((t, 1) : ℝ × ℝ) ∈ bandRect := fun t ht =>
    ⟨ht, by norm_num, le_rfl⟩
  have h01 : ((0, 1) : ℝ × ℝ) ∈ bandRect := hmem 0 ⟨le_rfl, zero_le_one⟩
  have h1m : ((1, -1) : ℝ × ℝ) ∈ bandRect := ⟨⟨zero_le_one, le_rfl⟩, le_rfl, by norm_num⟩
  have hg : ContinuousOn (fun t : ℝ => (θ (t, 1)).2) (Icc 0 1) :=
    continuous_snd.comp_continuousOn
      (hθc.comp (Continuous.prodMk_left (1 : ℝ)).continuousOn fun t ht => hmem t ht)
  have e₀ : θ (t₀, 1) = (0, 1) := rectTransition_eq hinj h01 h₀.symm
  have e₁ : θ (t₁, 1) = (1, -1) := rectTransition_eq hinj h1m h₁.symm
  -- the two corners lie on ends of `f'`
  have ht₀' : t₀ = 0 ∨ t₀ = 1 :=
    (hB' (t₀, 1) (hmem t₀ ht₀)).1 (h₀ ▸ (hB (0, 1) h01).2 (Or.inl rfl))
  have ht₁' : t₁ = 0 ∨ t₁ = 1 :=
    (hB' (t₁, 1) (hmem t₁ ht₁)).1 (h₁ ▸ (hB (1, -1) h1m).2 (Or.inr rfl))
  -- between them the edge passes through the middle line of `f`
  have hsub : uIcc t₀ t₁ ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc ht₀ ht₁
  obtain ⟨t, ht, hgt⟩ : (0 : ℝ) ∈ (fun t : ℝ => (θ (t, 1)).2) '' uIcc t₀ t₁ := by
    refine intermediate_value_uIcc (hg.mono hsub) ?_
    rw [e₀, e₁]
    exact ⟨by simp, by simp⟩
  replace hgt : (θ (t, 1)).2 = 0 := hgt
  have htI : t ∈ Icc (0 : ℝ) 1 := hsub ht
  have hne₀ : t ≠ t₀ := by
    rintro rfl
    rw [e₀] at hgt
    norm_num at hgt
  have hne₁ : t ≠ t₁ := by
    rintro rfl
    rw [e₁] at hgt
    norm_num at hgt
  have ht01 : ¬ (t = 0 ∨ t = 1) := by
    rcases ht₀' with rfl | rfl <;> rcases ht₁' with rfl | rfl
    · rw [uIcc_self, mem_singleton_iff] at ht
      exact absurd ht hne₀
    · rintro (h | h)
      · exact hne₀ h
      · exact hne₁ h
    · rintro (h | h)
      · exact hne₁ h
      · exact hne₀ h
    · rw [uIcc_self, mem_singleton_iff] at ht
      exact absurd ht hne₀
  -- the point of the middle line is an interior point of the rectangle of `f`
  have hp : θ (t, 1) ∈ bandRect := rectTransition_mem himg.ge (hmem t htI)
  have hfp : f (θ (t, 1)) = f' (t, 1) := apply_rectTransition himg.ge (hmem t htI)
  have hpB : ¬ ((θ (t, 1)).1 = 0 ∨ (θ (t, 1)).1 = 1) := fun h =>
    ht01 ((hB' (t, 1) (hmem t htI)).1 (hfp ▸ (hB _ hp).2 h))
  have hpint : θ (t, 1) ∈ interior bandRect := by
    rw [interior_bandRect]
    refine ⟨⟨lt_of_le_of_ne hp.1.1 fun h => hpB (Or.inl h.symm),
      lt_of_le_of_ne hp.1.2 fun h => hpB (Or.inr h)⟩, ?_⟩
    show (θ (t, 1)).2 ∈ Ioo (-1 : ℝ) 1
    rw [hgt]
    exact ⟨by norm_num, by norm_num⟩
  -- so the transition back sends it to an interior point, but it sends it to the edge
  have hint := rectTransition_mem_interior hf hf' hinj' himg.le hd' hpint (hd _ hp)
  rw [rectTransition_eq hinj' (hmem t htI) hfp.symm, interior_bandRect] at hint
  exact lt_irrefl _ hint.2.2

end Skein
