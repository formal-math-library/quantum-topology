import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Crossings
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Homotopy

/-!
# Sliding a band and a point past two layers of motion

Some points go out and back while the others move in two layers. Where the moving points lie
below the first layer, their paths avoid it in the plan, and likewise where they lie above the
second before that is due, or below it afterwards. Then the band slides: the knot has the type
of the first layer followed by the second carried along the paths.

## Main definitions

* `Canon.PlaneMotion.carried` : tracks run at the far ends of loops of the points.

## Main results

* `Canon.PlaneMotion.MeetsInLines.isotopicNear_replace_band`
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.PlaneMotion

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {C S M : Set ℂ} {σ g g₁ g₂ : ℂ → ℝ → ℂ}

/-- The points go out along `σ`, run the tracks `g` at their places at the time `1 / 2` during
the middle third of the time, and come back along `σ`. -/
def carried (σ g : ℂ → ℝ → ℂ) (q : ℂ) (z : ℝ) : ℂ :=
  σ q z + (g (σ q (1 / 2)) (3 * z - 1) - σ q (1 / 2))

/-- Tracks carried along loops that stand still in the middle third are tracks. -/
theorem IsTracks.carried (hσ : IsTracks C S σ)
    (hwait : ∀ q ∈ S, ∀ z ∈ Icc (1 / 3 : ℝ) (2 / 3), σ q z = σ q (1 / 2))
    (hg : IsTracks C ((fun q => σ q (1 / 2)) '' S) g) :
    IsTracks C S (PlaneMotion.carried σ g) := by
  have hmem : ∀ q ∈ S, σ q (1 / 2) ∈ (fun q => σ q (1 / 2)) '' S := fun _ => mem_image_of_mem _
  have hin : ∀ q ∈ S, ∀ z ∈ Icc (1 / 3 : ℝ) (2 / 3),
      PlaneMotion.carried σ g q z = g (σ q (1 / 2)) (3 * z - 1) := fun q hq z hz => by
    rw [PlaneMotion.carried, hwait q hq z hz, add_sub_cancel]
  have hout : ∀ q ∈ S, ∀ z ∉ Ioo (1 / 3 : ℝ) (2 / 3), PlaneMotion.carried σ g q z = σ q z :=
    fun q hq z hz => by
      rw [PlaneMotion.carried, hg.ends _ (hmem q hq) _ fun h => hz
        ⟨by linarith [h.1], by linarith [h.2]⟩, sub_self, add_zero]
  refine ⟨fun q hq => (hσ.contDiff q hq).add (((hg.contDiff _ (hmem q hq)).comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub contDiff_const),
    fun q hq z hz => ?_, fun q hq z => ?_, fun q hq q' hq' z e => ?_⟩
  · rw [hout q hq z fun h => hz ⟨by linarith [h.1], by linarith [h.2]⟩, hσ.ends q hq z hz]
  · by_cases hz : z ∈ Ioo (1 / 3 : ℝ) (2 / 3)
    · exact hin q hq z (Ioo_subset_Icc_self hz) ▸ hg.mem _ (hmem q hq) _
    · exact hout q hq z hz ▸ hσ.mem q hq z
  · by_cases hz : z ∈ Ioo (1 / 3 : ℝ) (2 / 3)
    · rw [hin q hq z (Ioo_subset_Icc_self hz), hin q' hq' z (Ioo_subset_Icc_self hz)] at e
      exact hσ.injective q hq q' hq' _ (hg.injective _ (hmem q hq) _ (hmem q' hq') _ e)
    · rw [hout q hq z hz, hout q' hq' z hz] at e
      exact hσ.injective q hq q' hq' z e

namespace MeetsInLines

variable {K : Knot}

/-- The band slide. The points of `M` go out and back along `σ`, the others move by `g₁` and
`g₂` in the layers up to the height `φ (1 / 4)` and from `φ (1 / 2)` to `φ (3 / 4)`. Arcs over
this plan that order the crossings among the points of `M` as the times do, and that pass below
the first layer or on the wrong side of the second only over `P₁` and `P₂`, which these layers
avoid, give a knot that is isotopic near the slab to the one with `g₁` followed by `g₂` carried
along `σ`. -/
theorem isotopicNear_replace_band (h : MeetsInLines K C S) {A : ℂ → ℝ → V} (hA : IsArcs C S A)
    {P₁ P₂ : Set ℂ} {φ : ℝ → ℝ} (hσ : IsTracks C S σ)
    (hwait : ∀ q ∈ S, ∀ z ∈ Icc (1 / 3 : ℝ) (2 / 3), σ q z = σ q (1 / 2))
    (hrest : ∀ q ∈ S \ M, ∀ z, σ q z = q) (hg₁ : IsTracks C S g₁)
    (hfix₁ : ∀ q ∈ S ∩ M, ∀ z, g₁ q z = q)
    (hg₂ : IsTracks C ((fun q => σ q (1 / 2)) '' S) g₂)
    (hfix₂ : ∀ q ∈ S ∩ M, ∀ z, g₂ (σ q (1 / 2)) z = σ q (1 / 2))
    (havoid₁ : ∀ q ∈ S \ M, ∀ z, g₁ q z ∉ P₁) (havoid₂ : ∀ q ∈ S \ M, ∀ z, g₂ q z ∉ P₂)
    (hsh : ∀ q ∈ S, ∀ z ∈ Icc (0 : ℝ) 1,
      shadow (A q z) = concat (1 / 4) g₁ (PlaneMotion.carried σ g₂) q z)
    (hvert : ∀ q ∈ S, ∀ z ∈ Ioo (0 : ℝ) 1,
      deriv (concat (1 / 4) g₁ (PlaneMotion.carried σ g₂) q) z = 0 →
        0 < deriv (fun z => A q z 2) z)
    (hφ : StrictMonoOn φ (Icc 0 1))
    (hlevel : ∀ q ∈ S \ M, ∀ z ∈ Icc (0 : ℝ) 1, A q z 2 = φ z)
    (horder : ∀ q ∈ S ∩ M, ∀ q' ∈ S ∩ M, ∀ z ∈ Icc (0 : ℝ) 1, ∀ z' ∈ Icc (0 : ℝ) 1, z < z' →
      σ q ((z - 1 / 4) / (3 / 4)) = σ q' ((z' - 1 / 4) / (3 / 4)) → A q z 2 < A q' z' 2)
    (hlow : ∀ q ∈ S ∩ M, ∀ z ∈ Ioc (1 / 4 : ℝ) 1, A q z 2 ≤ φ (1 / 4) →
      σ q ((z - 1 / 4) / (3 / 4)) ∈ P₁)
    (hrise : ∀ q ∈ S ∩ M, ∀ z ∈ Ico (0 : ℝ) (1 / 2), φ (1 / 2) ≤ A q z 2 →
      σ q ((z - 1 / 4) / (3 / 4)) ∈ P₂)
    (hfall : ∀ q ∈ S ∩ M, ∀ z ∈ Ioc (3 / 4 : ℝ) 1, A q z 2 ≤ φ (3 / 4) →
      σ q ((z - 1 / 4) / (3 / 4)) ∈ P₂) :
    (h.replace hA).IsotopicNear (slab C)
      (h.insert (hg₁.concat (hσ.carried hwait hg₂) (a := 1 / 4) (by norm_num))) := by
  have ha : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hc := hσ.carried hwait hg₂
  have hτ := hg₁.concat hc ha
  set τ := concat (1 / 4) g₁ (PlaneMotion.carried σ g₂)
  have hu : ∀ z : ℝ, (z - 1 / 4) / (1 - 1 / 4) = (z - 1 / 4) / (3 / 4) := fun z => by norm_num
  -- a moving point follows the loop
  have hM : ∀ q ∈ S ∩ M, ∀ z, τ q z = σ q ((z - 1 / 4) / (3 / 4)) := fun q hq z => by
    simp only [τ, PlaneMotion.concat, PlaneMotion.carried, hfix₁ q hq, hfix₂ q hq, hu]
    ring
  -- the other points move in their layers only
  have hrest₂ : ∀ q ∈ S \ M, σ q (1 / 2) = q := fun q hq => hrest q hq _
  have hmem₂ : ∀ q ∈ S \ M, q ∈ (fun q => σ q (1 / 2)) '' S := fun q hq =>
    ⟨q, hq.1, hrest₂ q hq⟩
  have hlate : ∀ q ∈ S \ M, ∀ z, 1 / 4 ≤ z → τ q z = g₂ q (4 * z - 2) := fun q hq z hz => by
    simp only [τ, hg₁.concat_of_ge ha hq.1 hz, PlaneMotion.carried, hrest q hq, add_sub_cancel]
    ring_nf
  -- a moving point and another one cross as the times say
  have key : ∀ q ∈ S ∩ M, ∀ q' ∈ S \ M, ∀ z ∈ Icc (0 : ℝ) 1, ∀ z' ∈ Icc (0 : ℝ) 1,
      τ q z = τ q' z' → (z < z' → A q z 2 < φ z') ∧ (z' < z → φ z' < A q z 2) := by
    intro q hq q' hq' z hz z' hz' e
    have hne : q ≠ q' := fun hqq => hq'.2 (hqq ▸ hq.2)
    rw [hM q hq] at e
    rcases le_or_gt z' (1 / 4) with h₁ | h₁
    · rw [show τ q' z' = g₁ q' (z' / (1 / 4)) from hc.concat_of_le ha hq'.1 h₁] at e
      have hz₁ : 1 / 4 < z := by
        by_contra hle
        rw [hσ.ends q hq.1 _ fun hm => absurd hm.1 (not_lt.2
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)))] at e
        exact hne (hg₁.injective q hq.1 q' hq'.1 _ ((hfix₁ q hq _).trans e))
      refine ⟨fun hlt => by linarith, fun _ => ?_⟩
      have hhigh : φ (1 / 4) < A q z 2 := by
        by_contra hle
        exact havoid₁ q' hq' _ (e ▸ hlow q hq z ⟨hz₁, hz.2⟩ (not_lt.1 hle))
      exact (hφ.monotoneOn hz' ⟨by norm_num, by norm_num⟩ h₁).trans_lt hhigh
    rw [hlate q' hq' z' h₁.le] at e
    have hoff : z' ∈ Ioo (1 / 2 : ℝ) (3 / 4) := by
      by_contra hnot
      rw [hg₂.ends q' (hmem₂ q' hq') _ fun hm => hnot ⟨by linarith [hm.1], by linarith [hm.2]⟩,
        ← hrest q' hq' ((z - 1 / 4) / (3 / 4))] at e
      exact hne (hσ.injective q hq.1 q' hq'.1 _ e)
    rcases lt_or_ge z (1 / 2) with h₂ | h₂
    · refine ⟨fun _ => ?_, fun hlt => by linarith [hoff.1]⟩
      have hbelow : A q z 2 < φ (1 / 2) := by
        by_contra hle
        exact havoid₂ q' hq' _ (e ▸ hrise q hq z ⟨hz.1, h₂⟩ (not_lt.1 hle))
      exact hbelow.trans_le (hφ.monotoneOn ⟨by norm_num, by norm_num⟩ hz' hoff.1.le)
    rcases le_or_gt z (3 / 4) with h₃ | h₃
    · exfalso
      rw [hwait q hq.1 _ ⟨by rw [le_div_iff₀] <;> linarith, by rw [div_le_iff₀] <;> linarith⟩] at e
      exact hne (hσ.injective q hq.1 q' hq'.1 _ ((hg₂.injective _ (mem_image_of_mem _ hq.1) q'
        (hmem₂ q' hq') _ ((hfix₂ q hq _).trans e)).trans (hrest₂ q' hq').symm))
    · refine ⟨fun hlt => by linarith [hoff.2], fun _ => ?_⟩
      have habove : φ (3 / 4) < A q z 2 := by
        by_contra hle
        exact havoid₂ q' hq' _ (e ▸ hfall q hq z ⟨h₃, hz.2⟩ (not_lt.1 hle))
      exact (hφ.monotoneOn hz' ⟨by norm_num, by norm_num⟩ hoff.2.le).trans_lt habove
  refine h.isotopicNear_replace_insert hA hτ hsh hvert fun q hq q' hq' z hz z' hz' hlt e => ?_
  by_cases hqM : q ∈ M <;> by_cases hqM' : q' ∈ M
  · exact horder q ⟨hq, hqM⟩ q' ⟨hq', hqM'⟩ z hz z' hz' hlt
      (by rwa [← hM q ⟨hq, hqM⟩, ← hM q' ⟨hq', hqM'⟩])
  · rw [hlevel q' ⟨hq', hqM'⟩ z' hz']
    exact (key q ⟨hq, hqM⟩ q' ⟨hq', hqM'⟩ z hz z' hz' e).1 hlt
  · rw [hlevel q ⟨hq, hqM⟩ z hz]
    exact (key q' ⟨hq', hqM'⟩ q ⟨hq, hqM⟩ z' hz' z hz e.symm).2 hlt
  · rw [hlevel q ⟨hq, hqM⟩ z hz, hlevel q' ⟨hq', hqM'⟩ z' hz']
    exact hφ hz hz' hlt

end MeetsInLines

end Canon.PlaneMotion
