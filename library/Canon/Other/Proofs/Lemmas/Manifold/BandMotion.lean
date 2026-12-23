import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Band
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Motions supported in a band

A smooth family of injective immersions of the plane that commutes with the unit translation along
the first axis and is the identity far from that axis is carried by an annular band to a smooth
family of injective immersions of the surface, the identity outside the band.

## Main results

* `Canon.IsAnnularBand.exists_motion`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.IsAnnularBand

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : ℝ × ℝ → M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- A closed level strip of a band is compact. -/
lemma isCompact_image_strip (he : IsAnnularBand I e) (a : ℝ) :
    IsCompact (e '' {q | |q.2| ≤ a}) := by
  have h : e '' {q | |q.2| ≤ a} = e '' (Icc 0 1 ×ˢ Icc (-a) a) := by
    refine Subset.antisymm ?_ (image_mono fun q hq => abs_le.2 hq.2)
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨(Int.fract q.1, q.2), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, abs_le.1 hq⟩,
      by rw [← he.apply_add_int (Int.fract q.1) q.2 ⌊q.1⌋, Int.fract_add_floor]⟩
  rw [h]
  exact (isCompact_Icc.prod isCompact_Icc).image he.contMDiff.continuous

variable [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **Motions in a band.** A periodic family of injective immersions of the plane, the identity
off a strip, acts on the surface inside the band. -/
theorem exists_motion (he : IsAnnularBand I e) {g : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hg : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => g p.1 p.2)
    (hper : ∀ s x y, g s (x + 1, y) = g s (x, y) + (1, 0)) (hinj : ∀ s, Injective (g s))
    (hd : ∀ s q, Injective (fderiv ℝ (g s) q)) {a : ℝ}
    (hfix : ∀ s q, a < |q.2| → g s q = q) :
    ∃ Φ : ℝ → M → M, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
      (∀ s, Injective (Φ s)) ∧ (∀ s x, Injective (mfderiv I I (Φ s) x)) ∧
      (∀ s q, Φ s (e q) = e (g s q)) ∧ (∀ s x, x ∉ e '' {q | |q.2| ≤ a} → Φ s x = x) ∧
      ∀ s, g s = id → ∀ x, Φ s x = x := by
  have hshift : ∀ s x y (m : ℤ), g s (x + m, y) = g s (x, y) + ((m : ℝ), 0) := fun s x y m => by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Int.cast_add, Int.cast_one, ← add_assoc, hper, ih, add_assoc]
      simp
    | pred k ih =>
      have h := hper s (x + ((-(k : ℤ) - 1 : ℤ) : ℝ)) y
      rw [show x + ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = x + ((-(k : ℤ) : ℤ) : ℝ) by push_cast; ring,
        ih] at h
      rw [eq_sub_of_add_eq h.symm]
      ext <;> simp [add_sub_assoc]
  let Φ : ℝ → M → M := fun s => extend e (e ∘ g s) id
  have hin : ∀ s q, Φ s (e q) = e (g s q) := fun s q =>
    (he.factorsThrough (g := e ∘ g s) fun x y m => by
      show e (g s (x + m, y)) = e (g s (x, y))
      rw [hshift, Prod.add_def, he.apply_add_int, add_zero]).extend_apply _ q
  have hout : ∀ s x, x ∉ e '' {q | |q.2| ≤ a} → Φ s x = x := fun s x hx => by
    by_cases h : x ∈ range e
    · obtain ⟨q, rfl⟩ := h
      rw [hin, hfix s q (not_le.1 fun hq => hx ⟨q, hq, rfl⟩)]
    · exact extend_apply' _ _ _ h
  have hgs : ∀ s, ContDiff ℝ ∞ (g s) := fun s => hg.comp (contDiff_prodMk_right s)
  have hK := (he.isCompact_image_strip a).isClosed.isOpen_compl
  have hlocal := he.isLocalDiffeomorph
  have hsmooth : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => Φ p.1 p.2 := by
    rintro ⟨s, x⟩
    by_cases hx : x ∈ range e
    · obtain ⟨q, rfl⟩ := hx
      have hl : IsLocalDiffeomorphAt (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ).prod I) ∞
          (fun p : ℝ × (ℝ × ℝ) => (p.1, e p.2)) (s, q) :=
        ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph s).prodMap (hlocal q)
      refine hl.contMDiffAt_comp_iff_o.1 ?_
      refine (he.contMDiff.comp ((hg.contMDiff.comp ?_))).contMDiffAt.congr_of_eventuallyEq
        (.of_forall fun p => hin p.1 p.2)
      exact contMDiff_fst.prodMk_space contMDiff_snd
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually_mem
        (hK.mem_nhds fun h => hx (image_subset_range _ _ h))] with p hp
      exact hout p.1 p.2 hp
  have hs : ∀ s, ContMDiff I I ∞ (Φ s) := fun s =>
    hsmooth.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨Φ, hsmooth, fun s x y hxy => ?_, fun s x => ?_, hin, hout, fun s hid x => ?_⟩
  · by_cases hx : x ∈ range e <;> by_cases hy : y ∈ range e
    · obtain ⟨p, rfl⟩ := hx
      obtain ⟨q, rfl⟩ := hy
      rw [hin, hin] at hxy
      obtain ⟨h2, m, h1⟩ := he.injective_mod _ _ hxy
      have hq : q = (p.1 + m, p.2) := hinj s (by
        rw [hshift]
        exact Prod.ext h1 (h2.symm.trans (add_zero _).symm))
      rw [hq, he.apply_add_int]
    · obtain ⟨p, rfl⟩ := hx
      rw [hin, hout s y fun h => hy (image_subset_range _ _ h)] at hxy
      exact absurd ⟨_, hxy⟩ hy
    · obtain ⟨q, rfl⟩ := hy
      rw [hin, hout s x fun h => hx (image_subset_range _ _ h)] at hxy
      exact absurd ⟨_, hxy.symm⟩ hx
    · rwa [hout s x fun h => hx (image_subset_range _ _ h),
        hout s y fun h => hy (image_subset_range _ _ h)] at hxy
  · by_cases hx : x ∈ range e
    · obtain ⟨q, rfl⟩ := hx
      have e₁ := mfderiv_comp q ((hs s).mdifferentiableAt (by simp))
        (he.contMDiff.mdifferentiableAt (by simp))
      have e₂ := mfderiv_comp q (f := g s) (he.contMDiff.mdifferentiableAt (by simp))
        ((hgs s).contMDiff.mdifferentiableAt (by simp))
      rw [show Φ s ∘ e = e ∘ g s from funext (hin s)] at e₁
      refine (Injective.of_comp_iff' _ (he.bijective_mfderiv q)).1 ?_
      refine cast ?_ ((he.bijective_mfderiv (g s q)).1.comp (hd s q))
      refine congrArg Injective (funext fun v => ?_)
      rw [← mfderiv_eq_fderiv]
      exact (DFunLike.congr_fun (e₂.symm.trans e₁) v :)
    · have h : Φ s =ᶠ[𝓝 x] id := by
        filter_upwards [hK.mem_nhds fun h => hx (image_subset_range _ _ h)] with y hy
        exact hout s y hy
      rw [h.mfderiv_eq, mfderiv_id]
      exact injective_id
  · by_cases hx : x ∈ range e
    · obtain ⟨q, rfl⟩ := hx
      rw [hin, hid, id]
    · exact extend_apply' _ _ _ hx

end Canon.IsAnnularBand

end
