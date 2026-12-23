/-
The core and the dual map of an embedded annulus.
-/
import Canon.Lemmas.Surface.AnnulusExtension
import Canon.Lemmas.Surface.AnnulusTwist
import Mathlib.RingTheory.Finiteness.Prod

/-!
# The core and the dual map of an annulus

An embedded annulus in a surface has a core, the middle circle, and a dual map to the circle,
which winds once across the annulus and is one elsewhere.

* `Surface.core`: the core.
* `Surface.exists_dualMap`: the dual map.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface

/-- The core of an embedded annulus. -/
def core {X : Type*} [TopologicalSpace X] (e : C(Circle × Icc (0 : ℝ) 1, X)) : C(Circle, X) :=
  e.comp ⟨fun z => (z, ⟨1 / 2, by norm_num⟩), by fun_prop⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

open AnnulusTwist

omit [T2Space S] in
/-- The part of an immersed annulus strictly between two heights has open image. -/
theorem isOpen_image_annulus_band {e : Circle × Icc (0 : ℝ) 1 → S}
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e)
    (hbij : ∀ p, Function.Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I e p))
    {W : Set (Circle × Icc (0 : ℝ) 1)} (hW : IsOpen W)
    (hint : ∀ p ∈ W, 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1) : IsOpen (e '' W) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨Φ, hΦ, hEq⟩ := AnnulusExtension.isLocalDiffeomorphAt_of_isInteriorPoint hsm
    (AnnulusExtension.isInteriorPoint_annulus (hint p hp).1 (hint p hp).2) (hbij p)
  have hopen := Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (Φ.open_source.inter hW) inter_subset_left
  refine Filter.mem_of_superset (hopen.mem_nhds ⟨p, ⟨hΦ, hp⟩, (hEq hΦ).symm⟩) ?_
  rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
  exact ⟨q, hq2, hEq hq1⟩

/-- Two continuous data, one on an embedded annulus and a constant one elsewhere, which agree on
the bottom and the top quarter of the annulus make a continuous map. -/
theorem continuous_of_annulus {Z : Type*} [TopologicalSpace Z]
    {e : Circle × Icc (0 : ℝ) 1 → S} (he : Topology.IsEmbedding e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e)
    (hbij : ∀ p, Function.Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I e p))
    {F : S → Z} {z₀ : Z} (hin : Continuous fun p => F (e p))
    (hout : ∀ x, x ∉ e '' {p | 1 / 4 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 3 / 4} → F x = z₀) :
    Continuous F := by
  set W : Set (Circle × Icc (0 : ℝ) 1) := {p | 1 / 4 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 3 / 4}
  have hW : IsOpen W :=
    (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
  have hopen : IsOpen (e '' W) := isOpen_image_annulus_band hsm hbij hW
    fun p hp => ⟨lt_of_le_of_lt (by norm_num) hp.1, by linarith [hp.2]⟩
  have hcl : IsClosed (range e) := (isCompact_range he.continuous).isClosed
  rw [← continuousOn_univ, show (univ : Set S) = range e ∪ (e '' W)ᶜ from
    (Set.eq_univ_of_forall fun x => (em (x ∈ e '' W)).imp (image_subset_range e W ·) id).symm]
  refine ContinuousOn.union_of_isClosed ?_ (continuousOn_const.congr hout) hcl hopen.isClosed_compl
  rw [continuousOn_iff_continuous_domRestrict]
  refine (hin.comp he.toHomeomorph.symm.continuous).congr fun x => ?_
  obtain ⟨_, p, rfl⟩ := x
  exact congrArg (fun q => F (e q)) (he.toHomeomorph.symm_apply_apply p)

/-- **The dual map of an embedded annulus.**  It winds once across the annulus and is one
elsewhere. -/
theorem exists_dualMap {e : Circle × Icc (0 : ℝ) 1 → S} (he : Topology.IsEmbedding e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e)
    (hbij : ∀ p, Function.Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I e p)) :
    ∃ d : C(S, Circle), (∀ p, d (e p) = Circle.exp (2 * Real.pi * profile p.2)) ∧
      ∀ x, x ∉ range e → d x = 1 := by
  classical
  let F : S → Circle := fun x =>
    if h : x ∈ range e then Circle.exp (2 * Real.pi * profile h.choose.2) else 1
  have hF : ∀ p, F (e p) = Circle.exp (2 * Real.pi * profile p.2) := fun p => by
    have h : e p ∈ range e := mem_range_self p
    simp only [F, dif_pos h, he.injective h.choose_spec]
  have hout : ∀ x, x ∉ range e → F x = 1 := fun x hx => dif_neg hx
  refine ⟨⟨F, continuous_of_annulus he hsm hbij (z₀ := 1) ?_ fun x hx => ?_⟩, hF, hout⟩
  · simp only [hF]
    exact Circle.exp.continuous.comp (continuous_const.mul
      (contDiff_profile.continuous.comp (continuous_subtype_val.comp continuous_snd)))
  · by_cases h : x ∈ range e
    · obtain ⟨p, rfl⟩ := h
      rw [hF]
      rcases le_or_gt (p.2 : ℝ) (1 / 4) with hp | hp
      · rw [profile_of_le (hp.trans (by norm_num)), mul_zero, Circle.exp_zero]
      · rw [profile_of_ge, mul_one, Circle.exp_two_pi]
        by_contra hp'
        exact hx ⟨p, ⟨hp, by linarith [not_le.1 hp']⟩, rfl⟩
    · exact hout x h

end Surface
