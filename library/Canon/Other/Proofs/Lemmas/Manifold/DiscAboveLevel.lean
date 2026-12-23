import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.LevelRetraction

/-!
# A disc above a level

A disc in a level on a side is cut by a function that is positive inside, and at most the cut
critical on it nowhere, in a contractible set.

## Main results

* `Canon.contractibleSpace_inter_ge`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A disc is the part `0 ≤ h` of a level of `G` where `0 < ρ ≤ b`, transversally to `ρ` and to the
edge; if `ρ` is positive inside the disc, the part `b ≤ ρ` of it is contractible. -/
theorem contractibleSpace_inter_ge {ρ G h : M → ℝ} {W D : Set M} {b : ℝ} (hb : 0 < b)
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G)
    (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h) (hW : IsOpen W) {g : ℂ → M}
    (hg : ContinuousOn g (closedBall 0 1)) (hgi : InjOn g (closedBall 0 1))
    (hgD : g '' closedBall 0 1 = D) (hpos : ∀ w ∈ ball (0 : ℂ) 1, 0 < ρ (g w))
    (hDW : ∀ x ∈ D, ρ x ∈ Ioc 0 b → x ∈ W)
    (hDG : ∀ y ∈ W, ρ y ∈ Ioc 0 b → (y ∈ D ↔ 0 ≤ h y ∧ G y = 0))
    (hreg : ∀ x ∈ D, ρ x ∈ Ioc 0 b →
      Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) (fun y => (ρ y, G y)) x) ∧
        (h x = 0 → Surjective
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => ((ρ y, G y), h y)) x))) :
    ContractibleSpace ↥(D ∩ {x | b ≤ ρ x}) := by
  have hDc : IsCompact D := hgD ▸ (isCompact_closedBall 0 1).image_of_continuousOn hg
  set C := D ∩ {x | b ≤ ρ x}
  set K := closedBall (0 : ℂ) 1 ∩ g ⁻¹' {x | b ≤ ρ x}
  have hKc : IsCompact K := (isCompact_closedBall 0 1).of_isClosed_subset
    (hg.preimage_isClosed_of_isClosed isClosed_closedBall
      (isClosed_le continuous_const hρ.continuous)) inter_subset_left
  let c : ℝ × ℂ → ℂ := fun p => (1 - p.1) • p.2
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ closedBall (0 : ℂ) 1, c (t, w) ∈ closedBall (0 : ℂ) 1 ∧
      (0 < t → c (t, w) ∈ ball (0 : ℂ) 1) := fun t ht w hw => by
    rw [mem_closedBall_zero_iff] at hw ⊢
    rw [mem_ball_zero_iff, show ‖c (t, w)‖ = (1 - t) * ‖w‖ by
      simp only [c, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.2)]]
    exact ⟨by nlinarith [ht.1, ht.2, norm_nonneg w],
      fun h0 => by nlinarith [ht.2, norm_nonneg w]⟩
  have hcc : Continuous c := (continuous_const.sub continuous_fst).smul continuous_snd
  set S := insert (g 0) ((fun p => g (c p)) '' Icc (0 : ℝ) 1 ×ˢ K)
  have hSc : IsCompact S := ((isCompact_Icc.prod hKc).image_of_continuousOn
    (hg.comp hcc.continuousOn fun p hp => (hc p.1 hp.1 p.2 hp.2.1).1)).insert _
  have hS0 : ∀ x ∈ S, 0 < ρ x := by
    rintro x (rfl | ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩)
    · exact hpos 0 (mem_ball_self one_pos)
    rcases ht.1.eq_or_lt with h0 | h0
    · subst h0
      simpa [c] using hb.trans_le hw.2
    · exact hpos _ ((hc t ht w hw.1).2 h0)
  obtain ⟨z, hzS, hz⟩ := hSc.exists_isMinOn ⟨g 0, mem_insert _ _⟩ hρ.continuous.continuousOn
  set a := min (ρ z) b
  have ha : 0 < a := lt_min (hS0 z hzS) hb
  have hband : ∀ y, a ≤ ρ y → ρ y ≤ b → ρ y ∈ Ioc 0 b := fun y h1 h2 => ⟨ha.trans_le h1, h2⟩
  obtain ⟨Γ, hΓ, -, hfix, hin, h1, -⟩ := exists_halfLevelRetraction (a := a) (b := b) hρ hG hh
    hDc.isClosed hW (fun x hx => hDW x hx.1 (hband x hx.2.1 hx.2.2))
    (fun y hy h2 h3 => hDG y hy (hband y h2 h3))
    (hDc.inter_right (isClosed_Icc.preimage hρ.continuous))
    (fun x hx => (hreg x hx.1 (hband x hx.2.1 hx.2.2)).1)
    fun x hx => (hreg x hx.1 (hband x hx.2.1 hx.2.2)).2
  have hend : ∀ w ∈ closedBall (0 : ℂ) 1, g w ∈ S → Γ (1, g w) ∈ C := fun w hw hwS => by
    have hwD : g w ∈ D := hgD ▸ mem_image_of_mem g hw
    have haw : a ≤ ρ (g w) := (min_le_left _ _).trans (isMinOn_iff.1 hz _ hwS)
    exact ⟨(hin _ hwD haw 1 (right_mem_Icc.2 zero_le_one)).1, h1 _ hwD haw⟩
  let e : K → C := fun w => ⟨g w, hgD ▸ mem_image_of_mem g w.2.1, w.2.2⟩
  have he : Bijective e := by
    refine ⟨fun v w h => Subtype.ext (hgi v.2.1 w.2.1 (congrArg Subtype.val h)), fun x => ?_⟩
    obtain ⟨w, hw, hwx⟩ := hgD ▸ x.2.1
    exact ⟨⟨w, hw, show b ≤ ρ (g w) from hwx ▸ x.2.2⟩, Subtype.ext hwx⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have hec : Continuous e := (hg.comp_continuous continuous_subtype_val fun w => w.2.1).subtype_mk _
  let φ : K ≃ₜ C := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e he) hec
  have hmem : ∀ q : I × K,
      Γ (1, g (c (q.1, q.2))) ∈ C := fun q => hend _ (hc _ q.1.2 _ q.2.2.1).1
    (mem_insert_of_mem _ ⟨(q.1, q.2), ⟨q.1.2, q.2.2⟩, rfl⟩)
  have h0C : Γ (1, g 0) ∈ C :=
    hend 0 (mem_closedBall_self zero_le_one) (mem_insert _ _)
  have : ContractibleSpace K := (contractible_iff_id_nullhomotopic _).2
    ⟨φ.symm ⟨_, h0C⟩, ⟨{
      toFun := fun q => φ.symm ⟨_, hmem q⟩
      continuous_toFun := φ.symm.continuous.comp ((hΓ.comp (continuous_const.prodMk
        (hg.comp_continuous (hcc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))) fun q =>
            (hc _ q.1.2 _ q.2.2.1).1))).subtype_mk _)
      map_zero_left := fun w => by
        refine φ.symm_apply_eq.2 (Subtype.ext ?_)
        show Γ (1, g (c (0, w))) = g w
        simp only [c, sub_zero, one_smul]
        exact hfix _ w.2.2 1
      map_one_left := fun w => by
        refine congrArg φ.symm (Subtype.ext ?_)
        show Γ (1, g (c (1, w))) = _
        simp [c] }⟩⟩
  exact φ.symm.contractibleSpace

end Canon

end
