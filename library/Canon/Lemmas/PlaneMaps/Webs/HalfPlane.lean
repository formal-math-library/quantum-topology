/-
Homeomorphisms of the plane are changed far from a compact set.
-/
import Canon.Lemmas.FloerLinks.SameLink.Pin
import Canon.Lemmas.Topology.SphereFixInfty
import Canon.Lemmas.Topology.SphereMappingClass.Extension

/-!
# Homeomorphisms that fix a half plane

An isotopy of the sphere that keeps the point at infinity, and leaves a compact set in the lower
half plane, can be replaced by one that fixes the upper half plane.

## Main results

* `Homeomorph.exists_fixing_upper`
-/

open Set Filter Topology OnePoint
open scoped unitInterval

namespace Homeomorph

/-- A homeomorphism of the plane that keeps the abscissas and moves the upper half plane up. -/
theorem exists_lift (c B : ℝ) (hc : c < 0) : ∃ f : ℂ ≃ₜ ℂ, (∀ z, z.im ≤ c → f z = z) ∧
    ∀ z, 0 ≤ z.im → B ≤ ‖f z‖ := by
  let k := |B| / -c
  have hk : 0 ≤ k := div_nonneg (abs_nonneg B) (by linarith)
  let h : ℝ → ℝ := fun y => y + k * max 0 (y - c)
  have hm : StrictMono h := strictMono_id.add_monotone fun a b hab =>
    mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_right hab c)) hk
  have hs : Function.Surjective h := by
    refine Continuous.surjective (by fun_prop) ?_ ?_
    · exact tendsto_atTop_mono (fun y => le_add_of_nonneg_right (mul_nonneg hk (le_max_left _ _)))
        tendsto_id
    · refine (tendsto_congr' ?_).2 tendsto_id
      filter_upwards [eventually_le_atBot c] with y hy
      simp [h, max_eq_left (sub_nonpos.2 hy)]
  let e := (hm.orderIsoOfSurjective h hs).toHomeomorph
  have he : ∀ y, e y = y + k * max 0 (y - c) := fun y => rfl
  let P := Complex.equivRealProdCLM.toHomeomorph
  refine ⟨P.trans (((Homeomorph.refl ℝ).prodCongr e).trans P.symm), fun z hz => ?_, fun z hz => ?_⟩
  · refine Complex.ext rfl ((he z.im).trans ?_)
    rw [max_eq_left (sub_nonpos.2 hz), mul_zero, add_zero]
  · refine (le_abs_self B).trans (le_trans ?_ (Complex.abs_im_le_norm _))
    refine le_trans ?_ ((he z.im).symm.trans_le (le_abs_self (e z.im)))
    have h₁ : k * -c = |B| := div_mul_cancel₀ _ (by linarith)
    have h₂ := mul_le_mul_of_nonneg_left ((by linarith : -c ≤ z.im - c).trans (le_max_right 0 _)) hk
    linarith

/-- A deformation of the sphere that keeps the point at infinity is one of the plane. -/
theorem exists_isotopy_plane {Ψ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hΨ : (Homeomorph.refl _).IsotopicB Ψ)
    (h : Ψ ∞ = ∞) : ∃ F : I → ℂ ≃ₜ ℂ, Continuous (fun p : I × ℂ => F p.1 p.2) ∧ (∀ z, F 0 z = z) ∧
      (F 1).onePointCongr = Ψ := by
  obtain ⟨F, hF0, hF1, hF⟩ := isotopicThrough_iff.1 (isotopicThrough_fixing_infty hΨ.symm h)
  choose G hG hGF using hF
  choose g hg using fun t => exists_eq_onePointCongr (G t) (hG t ∞ rfl)
  have hgF : ∀ t (z : ℂ), (g t z : OnePoint ℂ) = F (t, z) := fun t z => by
    rw [← hGF, hg]
    rfl
  refine ⟨g, isOpenEmbedding_coe.isInducing.continuous_iff.2 ?_, fun z => coe_injective ?_, ?_⟩
  · refine (F.continuous.comp (continuous_fst.prodMk (continuous_coe.comp continuous_snd))).congr
      fun p => (hgF p.1 p.2).symm
  · exact (hgF 0 z).trans (hF0 z)
  · exact (hg 1).symm.trans (Homeomorph.ext fun x => (hGF 1 x).trans (hF1 x))

/-- **A deformation of the sphere that keeps the point at infinity** and leaves a compact set in the
lower half plane agrees there with a homeomorphism that fixes the upper half plane. -/
theorem exists_fixing_upper {Ψ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hΨ : (Homeomorph.refl _).IsotopicB Ψ)
    (h : Ψ ∞ = ∞) {A : Set ℂ} (hA : IsCompact A) (hA₁ : ∀ z ∈ A, z.im < 0)
    (hA₂ : ∀ z ∈ A, Ψ z ∈ ((↑) : ℂ → OnePoint ℂ) '' {w | w.im < 0}) :
    ∃ ψ : ℂ ≃ₜ ℂ, (∀ z, 0 ≤ z.im → ψ z = z) ∧ ∀ z ∈ A, (ψ z : OnePoint ℂ) = Ψ z := by
  obtain ⟨F, hF, hF0, hF1⟩ := exists_isotopy_plane hΨ h
  obtain ⟨g, hg, B, hB⟩ := FloerLinks.SameLink.exists_homeomorph_eqOn_fix_far (F 1) hF hF0
    (fun _ => rfl) hA
  have hgA : ∀ z ∈ A, (g z : OnePoint ℂ) = Ψ z := fun z hz => by
    rw [hg hz, ← hF1]
    rfl
  obtain ⟨c, hc, hcA⟩ : ∃ c < 0, ∀ z ∈ A ∪ g '' A, z.im ≤ c := by
    refine (hA.union (hA.image g.continuous)).exists_forall_le' (α := ℝᵒᵈ)
      Complex.continuous_im.continuousOn ?_
    rintro _ (hz | ⟨z, hz, rfl⟩)
    · exact hA₁ _ hz
    · obtain ⟨w, hw, e⟩ := hA₂ z hz
      exact coe_injective (e.trans (hgA z hz).symm) ▸ hw
  obtain ⟨f, hf, hf'⟩ := exists_lift c B hc
  refine ⟨f.trans (g.trans f.symm), fun z hz => ?_, fun z hz => ?_⟩
  · rw [trans_apply, trans_apply, hB _ (hf' z hz), symm_apply_apply]
  · rw [trans_apply, trans_apply, hf z (hcA z (.inl hz)), ← hgA z hz,
      f.symm_apply_eq.2 (hf _ (hcA _ (.inr (mem_image_of_mem g hz)))).symm]

end Homeomorph
