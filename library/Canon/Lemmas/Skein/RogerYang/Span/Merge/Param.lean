/-
Parametrisations of links under reversal of arcs and passage to subfamilies.
-/
import Canon.Lemmas.Skein.RogerYang.Span.Ends
import Canon.Lemmas.Skein.Relative.Narrow

/-!
# Reversing and selecting components of a parametrised link

An arc of a parametrised generalized framed link may be read from its other end, and a subfamily
of the components parametrises a link again.

## Main statements

* `Skein.RogerYang.IsLinkParam.comp_endFlip`, `bandSystemSet_comp_endFlip`.
* `Skein.RogerYang.IsLinkParam.comp_injective`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang

open Straighten

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}

theorem Straighten.endFlip_injective (e : Bool) : Function.Injective (endFlip e) :=
  Function.LeftInverse.injective (endFlip_endFlip e)

theorem Straighten.injective_fderiv_endFlip (e : Bool) (p : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (endFlip e) p) := by
  cases e
  · simp only [endFlip, fderiv_id]
    exact fun _ _ h => h
  · have h : HasFDerivAt (endFlip true)
        ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      (hasFDerivAt_fst.const_sub 1).prodMk hasFDerivAt_snd
    rw [h.fderiv]
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simpa using h

/-- Reading some arcs of a link from their other ends gives a parametrised link. -/
theorem IsLinkParam.comp_endFlip (h : IsLinkParam V c a) (r : Fin m → Bool) :
    IsLinkParam V c (fun j => a j ∘ endFlip (r j)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hset : arcBandSet (fun j => a j ∘ endFlip (r j)) = arcBandSet a :=
    iUnion_congr fun j => by rw [image_comp, image_endFlip]
  have hend : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∃ t' ∈ ({0, 1} : Set ℝ),
      ∀ s, endFlip (r j) (t, s) = (t', s) := fun j t ht => by
    cases r j
    · exact ⟨t, ht, fun s => rfl⟩
    · refine ⟨1 - t, ?_, fun s => rfl⟩
      rcases ht with rfl | rfl <;> simp
  refine ⟨h1, h2, fun j => ?_, fun j p hp => ?_, fun j j' p hp p' hp' e => ?_, fun j p hp => ?_,
    fun j t ht s hs => ?_, fun j t ht => ?_, hset ▸ h9⟩
  · exact (h3 j).comp (contDiff_endFlip (r j)).contMDiff.contMDiffOn (mapsTo_endFlip (r j))
  · exact KRel.injective_mfderivWithin_comp (h3 j)
      ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num)))
      (mapsTo_endFlip (r j)) hp ((contDiff_endFlip (r j)).differentiable (by simp) p)
      (injective_fderiv_endFlip (r j) p) (h4 j _ (mapsTo_endFlip (r j) hp))
  · obtain ⟨rfl, e'⟩ := h5 j j' _ (mapsTo_endFlip _ hp) _ (mapsTo_endFlip _ hp') e
    exact ⟨rfl, endFlip_injective _ e'⟩
  · refine (h6 j _ (mapsTo_endFlip _ hp)).trans ?_
    cases r j
    · exact Iff.rfl
    · simp only [endFlip, sub_eq_zero, sub_eq_self]
      exact ⟨fun h => h.elim (fun h => Or.inr h.symm) Or.inl,
        fun h => h.elim Or.inr fun h => Or.inl h.symm⟩
  · obtain ⟨t', ht', he⟩ := hend j t ht
    simpa [he] using h7 j t' ht' s hs
  · obtain ⟨t', ht', he⟩ := hend j t ht
    simpa [he] using h8 j t' ht'

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- Reading arcs from their other ends does not change the points of a band system. -/
theorem bandSystemSet_comp_endFlip (c : Fin n → ℝ × ℝ → Sbar × ℝ) (a : Fin m → ℝ × ℝ → Sbar × ℝ)
    (r : Fin m → Bool) :
    bandSystemSet c (fun j => a j ∘ endFlip (r j)) = bandSystemSet c a :=
  congrArg (bandSet c ∪ ·) (iUnion_congr fun j => by rw [image_comp, image_endFlip])

/-- A subfamily of the components of a link is a link. -/
theorem IsLinkParam.comp_injective (h : IsLinkParam V c a) {k : Fin m' → Fin m}
    (hk : Function.Injective k) : IsLinkParam V c (fun j => a (k j)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, fun j => h3 _, fun j => h4 _,
    fun j j' p hp p' hp' e => (h5 _ _ p hp p' hp' e).imp (fun e => hk e) id,
    fun j => h6 _, fun j => h7 _, fun j => h8 _,
    h9.mono_right (iUnion_subset fun j => subset_iUnion (fun j => a j '' bandRect) (k j))⟩

end Skein.RogerYang
