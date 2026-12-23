/-
Rectangles of relative framed links run through with given speeds at their ends.
-/
import Canon.Lemmas.Analysis.IncreasingExtend
import Canon.Lemmas.Skein.Relative.Subbands
import Canon.Lemmas.Skein.Relative.EndCollar

/-!
# Given speeds at the ends of rectangles

An increasing change of the unit interval may have any positive slopes at the two ends.  So the
rectangles of a relative framed link may be run through lengthwise with the ends at any speeds,
which changes neither the middle lines nor the transversals.

## Main results

* `Skein.exists_increasing_endSpeeds`: changes of the unit interval with given slopes at the ends.
* `Skein.IsRelLinkParam.exists_endSpeeds`: rectangles with given speeds at the ends.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Skein

/-- A smooth increasing function fixing `0` and `1` with given slopes near them. -/
theorem exists_increasing_endSpeeds {v : Bool → ℝ} (hv : ∀ e, 0 < v e) :
    ∃ (φ : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 / 4 ∧ ContDiff ℝ ∞ φ ∧ (∀ x, 0 < deriv φ x) ∧
      ∀ s, |s| ≤ δ → φ s = v false * s ∧ φ (1 - s) = 1 - v true * s := by
  obtain ⟨p, q, hp, hq, hvp, hvq⟩ : ∃ p q, 0 < p ∧ 0 < q ∧ v false = p ∧ v true = q :=
    ⟨_, _, hv false, hv true, rfl, rfl⟩
  obtain ⟨δ, hδ, hδ4, hδpq⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ δ * (p + q) < 1 :=
    ⟨min (1 / 4) (1 / (2 * (p + q))), lt_min (by norm_num) (by positivity), min_le_left _ _, by
      have := min_le_right (1 / 4 : ℝ) (1 / (2 * (p + q)))
      calc _ ≤ 1 / (2 * (p + q)) * (p + q) := mul_le_mul_of_nonneg_right this (by linarith)
        _ < 1 := by field_simp; linarith⟩
  have hd : ∀ (c d : ℝ) (t : ℝ), deriv (fun x : ℝ => c * x + d) t = c := fun c d t => by
    rw [deriv_add_const, deriv_const_mul_field, deriv_id'', mul_one]
  obtain ⟨φ, hφ, hφ', hl, hr⟩ := Real.exists_increasing_join (f := fun x => p * x + 0)
    (g := fun x => q * x + (1 - q)) (p := -1) (q := 1) (p' := 0) (q' := 2) (a₀ := -δ) (a := δ)
    (b := 1 - δ) (b₀ := 1 + δ) (by fun_prop) (fun t _ => by rw [hd]; exact hp) (by fun_prop)
    (fun t _ => by rw [hd]; exact hq) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨φ, δ, hδ, hδ4, hφ, hφ', fun s hs => ?_⟩
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  rw [hl s ⟨h1, h2⟩, hr (1 - s) ⟨by linarith, by linarith⟩, hvp, hvq]
  exact ⟨add_zero _, by ring⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W]
  {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- **Given speeds at the ends.**  The rectangles of a relative framed link, run through
lengthwise by increasing changes of the unit interval with given slopes at its ends, parametrise
a relative framed link with the same rectangles, middle lines and transversals. -/
theorem IsRelLinkParam.exists_endSpeeds (h : IsRelLinkParam I N ξ b a) {v : Fin m → Bool → ℝ}
    (hv : ∀ j e, 0 < v j e) :
    ∃ (φ : Fin m → ℝ → ℝ) (δ : ℝ), 0 < δ ∧ (∀ j, ContDiff ℝ ∞ (φ j)) ∧
      (∀ j x, 0 < deriv (φ j) x) ∧ (∀ j, φ j '' Icc 0 1 = Icc 0 1) ∧
      IsRelLinkParam I N ξ b (fun j p => a j (φ j p.1, p.2)) ∧
      arcSet (fun j p => a j (φ j p.1, p.2)) = arcSet a ∧
      ∀ j e, ∀ s ∈ Icc (0 : ℝ) δ, v j e * s ∈ Icc (0 : ℝ) 1 ∧ ∀ t,
        endGerm (fun p => a j (φ j p.1, p.2)) e (s, t) = endGerm (a j) e (v j e * s, t) := by
  choose φ δ hδ hδ4 hφ hφ' hval using fun j => exists_increasing_endSpeeds (hv j)
  have h0 : ∀ j, φ j 0 = 0 ∧ φ j 1 = 1 := fun j => by
    simpa using hval j 0 (by simpa using (hδ j).le)
  have hmono : ∀ j, StrictMono (φ j) := fun j => strictMono_of_deriv_pos (hφ' j)
  have himg : ∀ j, φ j '' Icc 0 1 = Icc 0 1 := fun j => by
    refine subset_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨(h0 j).1 ▸ (hmono j).monotone hx.1, (h0 j).2 ▸ (hmono j).monotone hx.2⟩
    · exact intermediate_value_Icc zero_le_one (hφ j).continuous.continuousOn
        (by rwa [(h0 j).1, (h0 j).2])
  have hmem : ∀ j, ∀ x ∈ Icc (0 : ℝ) 1, φ j x ∈ Icc (0 : ℝ) 1 := fun j x hx =>
    himg j ▸ mem_image_of_mem _ hx
  have hpar : IsRelLinkParam I N ξ b fun j p => a j (φ j p.1, p.2) := by
    refine ArcUnit.isRelLinkParam_of_rectMaps h (ρ := fun j p => (φ j p.1, p.2))
      (fun j => ((hφ j).comp contDiff_fst).prodMk contDiff_snd)
      (fun j p hp => ⟨hmem j _ hp.1, hp.2⟩) (fun j p _ p' _ hpp => ?_) (fun j p _ => ?_)
      (fun j p _ hp' => ?_) fun _ _ _ => rfl
    · obtain ⟨e1, e2⟩ := Prod.mk.inj hpp
      exact Prod.ext ((hmono j).injective e1) e2
    · have hd : HasFDerivAt (fun p : ℝ × ℝ => ((φ j p.1, p.2) : ℝ × ℝ))
          ((deriv (φ j) p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
        HasFDerivAt.prodMk
          (((hφ j).differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst)
          hasFDerivAt_snd
      rw [hd.fderiv]
      intro w w' hw
      have e1 := congrArg Prod.fst hw
      have e2 := congrArg Prod.snd hw
      simp only [ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at e1 e2
      exact Prod.ext (mul_left_cancel₀ (hφ' j p.1).ne' e1) e2
    · rcases hp' with e | e
      · exact Prod.ext (by simp [e, (h0 j).1]) rfl
      · exact Prod.ext (by simp [e, (h0 j).2]) rfl
  obtain ⟨δ', hδ', hδ'j, hδ'v⟩ : ∃ δ' : ℝ, 0 < δ' ∧ (∀ j, δ' ≤ δ j) ∧
      ∀ j e, v j e * δ' ≤ 1 := by
    obtain ⟨c, hc, hcl⟩ : ∃ c > (0 : ℝ), ∀ x : Fin m × Bool, c ≤ min (δ x.1) (1 / v x.1 x.2) :=
      ⟨Finset.univ.fold min 1 fun x : Fin m × Bool => min (δ x.1) (1 / v x.1 x.2),
        (Finset.lt_fold_min _).2 ⟨one_pos, fun x _ =>
          lt_min (hδ x.1) (one_div_pos.2 (hv _ _))⟩,
        fun x => (Finset.fold_min_le _).2 (Or.inr ⟨x, Finset.mem_univ _, le_rfl⟩)⟩
    refine ⟨c, hc, fun j => (hcl (j, false)).trans (min_le_left _ _), fun j e => ?_⟩
    have h1 := (hcl (j, e)).trans (min_le_right _ _)
    rw [le_div_iff₀ (hv j e)] at h1
    linarith
  refine ⟨φ, δ', hδ', hφ, hφ', himg, hpar, ?_, fun j e s hs => ?_⟩
  · ext x
    constructor
    · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
      exact ⟨j, φ j s, t, (hmem j s ⟨hs0, hs1⟩).1, (hmem j s ⟨hs0, hs1⟩).2, ht, rfl⟩
    · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
      obtain ⟨σ, hσ, hσs⟩ := (himg j).symm.subset (show s ∈ Icc (0 : ℝ) 1 from ⟨hs0, hs1⟩)
      exact ⟨j, σ, t, hσ.1, hσ.2, ht, by simp only [hσs]⟩
  · obtain ⟨e1, e2⟩ := hval j s (abs_le.2 ⟨by linarith [hs.1, hδ j], hs.2.trans (hδ'j j)⟩)
    refine ⟨⟨mul_nonneg (hv j e).le hs.1,
      (mul_le_mul_of_nonneg_left hs.2 (hv j e).le).trans (hδ'v j e)⟩, fun t => ?_⟩
    cases e <;> simp [endGerm, e1, e2]

end Skein

end
