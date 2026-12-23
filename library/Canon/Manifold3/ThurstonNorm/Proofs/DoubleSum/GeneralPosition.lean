/-
Two sheets in a side are brought to cross by a small turn of one of them.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Band
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Sheet

/-!
# General position of two sheets in a side

By Sard's theorem, applied to the turn of the second map read along a smooth retraction to the
first sheet and along one to the edge of that sheet, almost every parallel of the second sheet
crosses the first, also on the edge.

## Main results

* `Manifold3.DoubleSum.IsSideSheet.exists_parallel`: small parallels of a sheet are sheets.
* `Manifold3.DoubleSum.IsSideSheet.exists_isCrossing`
-/

noncomputable section

open Set Filter Topology Function MeasureTheory
open scoped Manifold ContDiff

namespace Manifold3.DoubleSum

open Canon Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {h : N → ℝ} {φ ψ : N → ℂ}

/-- A small turn of a sheet is a sheet homeomorphic to it. -/
theorem IsSideSheet.exists_parallel (hψ : IsSideSheet h ψ) :
    ∃ ε > (0 : ℝ), ∀ w, |w| < ε → IsSideSheet h (turn ψ fun _ => w) ∧
      Nonempty (sheet h ψ ≃ₜ sheet h (turn ψ fun _ => w)) := by
  have hne : ∀ x, x ∉ sheet h (fun _ : N => (-1 : ℂ)) := fun x hx => by
    have h1 : (-1 : ℂ) = 1 := hx.2
    norm_num at h1
  have h₀ : IsSideSheet h fun _ : N => (-1 : ℂ) :=
    ⟨hψ.isCompactSide, contMDiff_const, fun _ => by simp, fun x hx => (hne x hx).elim,
      fun x hx => (hne x hx).elim⟩
  obtain ⟨ε, hε, hp⟩ := IsCrossing.exists_parallel
    ⟨h₀, hψ, fun x hx => (hne x hx.1).elim, fun x hx => (hne x hx.1).elim⟩
  exact ⟨ε, hε, fun w hw => ⟨(hp w hw).1.right, (hp w hw).2.1⟩⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- Where a composite with a map to a level is not critical, a vector keeps the functions that are
constant along the map and moves the composed one. -/
theorem exists_vector_of_comp {f : N → N} {g : N → ℝ} {x : N}
    (hf : MDifferentiableAt (𝓡 3) (𝓡 3) f x) (hx : f x = x)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x)
    (hne : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (g ∘ f) x ≠ 0) :
    ∃ v, mvfderiv (𝓡 3) g x v ≠ 0 ∧ ∀ k : N → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k x →
      (∀ᶠ y in 𝓝 x, k (f y) = k x) → mvfderiv (𝓡 3) k x v = 0 := by
  have hcomp : ∀ k : N → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k x → ∀ u,
      mvfderiv (𝓡 3) (k ∘ f) x u = mvfderiv (𝓡 3) k x (mfderiv (𝓡 3) (𝓡 3) f x u) := by
    intro k hk u
    have h1 := ((hx.symm ▸ hk.hasMFDerivAt :
      HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) k (f x) (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x))).comp x hf.hasMFDerivAt
    exact DFunLike.congr_fun h1.mfderiv u
  obtain ⟨u, hu⟩ := exists_vector_ne_zero hne
  refine ⟨mfderiv (𝓡 3) (𝓡 3) f x u, by rwa [← hcomp g hg], fun k hk he => ?_⟩
  rw [← hcomp k hk]
  have h0 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (k ∘ f) x = 0 :=
    ((hasMFDerivAt_const (k x) x).congr_of_eventuallyEq he).mfderiv
  exact DFunLike.congr_fun h0 u

variable [SigmaCompactSpace N]

/-- **General position.**  Some arbitrarily small turn of the second sheet crosses the first and
is homeomorphic to the second. -/
theorem IsSideSheet.exists_isCrossing (hφ : IsSideSheet h φ) (hψ : IsSideSheet h ψ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ w, |w| < δ ∧ IsCrossing h φ (turn ψ fun _ => w) ∧
      Nonempty (sheet h ψ ≃ₜ sheet h (turn ψ fun _ => w)) := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hh := hφ.isCompactSide
  have hG := hφ.contMDiff_nearTurn
  have hH := hψ.contMDiff_nearTurn
  obtain ⟨ε, hε, hpar⟩ := hψ.exists_parallel
  obtain ⟨b⟩ := nonempty_sideBand hφ.isLevelPart (Θ := fun _ => (0 : ℝ)) contMDiff_const
    isClosed_empty isClosed_empty (empty_subset (interior (∅ : Set N))) (fun _ _ h => h.elim)
    fun _ _ h => h.elim
  obtain ⟨η, r, c, hη, hc, hr, hrc, hmid⟩ := hh.exists_slab_retraction
  set O : Set N := range c ∩ r ⁻¹' b.band
  have hO : IsOpen O := hr.continuousOn.isOpen_inter_preimage hc.isOpen_range b.isOpen_band
  set F₁ : N → ℝ := fun y => nearTurn (ψ (b.foot y))
  set F₂ : N → ℝ := fun y => nearTurn (ψ (b.foot (r y)))
  have hfoot := b.contMDiff_foot hG
  have hF₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F₁ := hH.comp hfoot
  have hF₂ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ F₂ O :=
    hF₁.comp_contMDiffOn (hr.mono inter_subset_left)
  set Z₁ := F₁ '' {x ∈ b.band | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F₁ x = 0}
  set Z₂ := F₂ '' {x ∈ O | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F₂ x = 0}
  set ρ := min (min δ ε) (1 / 40)
  have hρ : 0 < ρ := lt_min (lt_min hδ hε) (by norm_num)
  obtain ⟨s, hs, hsZ⟩ := not_subset.1 fun hsub : Ioo (-ρ) ρ ⊆ Z₁ ∪ Z₂ => by
    have := measure_mono_null hsub (measure_union_null
      (volume_image_critical_manifold_eq_zero b.isOpen_band hF₁.contMDiffOn)
      (volume_image_critical_manifold_eq_zero hO hF₂))
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
    linarith
  have hw : |-s| < ρ := by rw [abs_neg]; exact abs_lt.2 hs
  obtain ⟨hψ', hhom⟩ := hpar (-s) (hw.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  refine ⟨-s, hw.trans_le ((min_le_left _ _).trans (min_le_left _ _)), ?_, hhom⟩
  set ψ' := turn ψ fun _ => -s
  have hw4 : |-s| < 1 / 40 := hw.trans_le (min_le_right _ _)
  have hval : ∀ x ∈ sheet h ψ', nearTurn (ψ x) = s ∧
      ∀ v, mvfderiv (𝓡 3) (fun y => nearTurn (ψ' y)) x v =
        mvfderiv (𝓡 3) (fun y => nearTurn (ψ y)) x v := fun x hx =>
    ⟨by rw [((mem_sheet_turn_iff hψ hw4).1 hx).2, neg_neg],
      (mfderiv_eq_of_shift ((hH x).mdifferentiableAt hd)
        (nearTurn_turn_eventuallyEq hψ hw4 hx)).2⟩
  have hd' := fun {g : N → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) x => (hg x).mdifferentiableAt hd
  refine ⟨hφ, hψ', fun x hx => ?_, fun x hx h0 => ?_⟩
  · obtain ⟨hxb, hx0, hxf⟩ := b.mem_band_self hx.1
    obtain ⟨hxs, hsh⟩ := hval x hx.2
    obtain ⟨v, hv, hvk⟩ := exists_vector_of_comp (g := fun y => nearTurn (ψ y))
      ((hfoot x).mdifferentiableAt hd) hxf (hd' hH x) fun he =>
        hsZ (Or.inl ⟨x, ⟨hxb, he⟩, show nearTurn (ψ (b.foot x)) = s by rw [hxf, hxs]⟩)
    have hv0 := hvk _ (hd' hG x) ((b.isOpen_band.eventually_mem hxb).mono fun y hy =>
      (b.foot_level y hy).trans hx0.symm)
    obtain ⟨u, hu⟩ := exists_vector_ne_zero (hφ.regular x hx.1)
    have hp := surjective_pair_of_vectors (hd' (hψ'.contMDiff_nearTurn) x) (hd' hG x)
      (v := v) (w := u) (by rwa [hsh]) hv0 hu
    refine (surjective_mfderiv_pair_iff (hd' hG x) (hd' hψ'.contMDiff_nearTurn x)).2 fun a b => ?_
    obtain ⟨z, hz1, hz2⟩ := exists_pair_vector (hd' hψ'.contMDiff_nearTurn x) (hd' hG x) hp b a
    exact ⟨z, hz2, hz1⟩
  · obtain ⟨hxb, hx0, hxf⟩ := b.mem_band_self hx.1
    obtain ⟨hxs, hsh⟩ := hval x hx.2
    have hxc : x ∈ range c := ⟨(⟨x, h0⟩, ⟨0, by simp⟩), hmid ⟨x, h0⟩⟩
    have hr0 : ∀ y ∈ range c, h (r y) = 0 := by
      rintro _ ⟨⟨p, t⟩, rfl⟩
      rw [(hrc p t).1]
      exact p.2
    have hxr : r x = x := by
      have := (hrc ⟨x, h0⟩ ⟨0, by simp⟩).1
      rwa [hmid ⟨x, h0⟩] at this
    have hxO : x ∈ O := ⟨hxc, show r x ∈ b.band by rw [hxr]; exact hxb⟩
    have hfr : MDifferentiableAt (𝓡 3) (𝓡 3) (fun y => b.foot (r y)) x :=
      ((hfoot _).comp x
        ((hr x hxc).contMDiffAt (hc.isOpen_range.mem_nhds hxc))).mdifferentiableAt hd
    obtain ⟨v, hv, hvk⟩ := exists_vector_of_comp (g := fun y => nearTurn (ψ y))
      hfr (by rw [hxr, hxf]) (hd' hH x) fun he =>
        hsZ (Or.inr ⟨x, ⟨hxO, he⟩, show nearTurn (ψ (b.foot (r x))) = s by rw [hxr, hxf, hxs]⟩)
    have hvG := hvk _ (hd' hG x) ((hO.eventually_mem hxO).mono fun y hy =>
      (b.foot_level _ hy.2).trans hx0.symm)
    have hvh := hvk _ (hd' hh.contMDiff x) ((hO.eventually_mem hxO).mono fun y hy =>
      (((b.sign_iff _ hy.2).1).1 (hr0 y hy.1)).trans h0.symm)
    refine (surjective_mfderiv_triple_iff (hd' hG x) (hd' hψ'.contMDiff_nearTurn x)
      (hd' hh.contMDiff x)).2 fun a b c => ?_
    obtain ⟨z, hza, hzc⟩ := exists_pair_vector (hd' hG x) (hd' hh.contMDiff x)
      (hφ.transverse x hx.1 h0) a c
    refine ⟨z + ((b - mvfderiv (𝓡 3) (fun y => nearTurn (ψ' y)) x z) /
      mvfderiv (𝓡 3) (fun y => nearTurn (ψ y)) x v) • v, ?_, ?_, ?_⟩
    · rw [map_add, map_smul, hvG, smul_zero, add_zero, hza]
    · rw [map_add, map_smul, hsh v, smul_eq_mul, div_mul_cancel₀ _ hv]
      ring
    · rw [map_add, map_smul, hvh, smul_zero, add_zero, hzc]

end Manifold3.DoubleSum

end
