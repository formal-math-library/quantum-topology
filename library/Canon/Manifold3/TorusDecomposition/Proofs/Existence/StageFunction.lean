/-
The pieces of a family of bands as compact sides in the interior.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.BandFamily
import Canon.Other.Proofs.Lemmas.Manifold.Compressing.SlabHeight
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Pieces as compact sides

A piece of a family of smooth bands that does not meet the boundary is, in the interior seen as a
manifold without boundary, the nonnegative part of a smooth function with no critical zero, whose
zeros are the ends of the bands in the piece.

## Main results

* `NormalSurfaces.TorusUniqueness.BandFamily.exists_stageFunction`
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace NormalSurfaces.TorusUniqueness

set_option quotPrecheck false in
open Classical in
/-- A smooth height on a line that is nonnegative exactly on the outer half lines that are
selected, with regular zeros, and constant far out. -/
private theorem exists_profile (A B : Prop) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
    (∀ t, 3 / 2 ≤ |t| → g t = if (0 < t ∧ A) ∨ (t < 0 ∧ B) then 1 else -1) ∧
    (∀ t, 0 ≤ g t ↔ 1 ≤ |t| ∧ ((0 < t ∧ A) ∨ (t < 0 ∧ B))) ∧
    (∀ t, g t = 0 ↔ |t| = 1 ∧ ((0 < t ∧ A) ∨ (t < 0 ∧ B))) ∧
    ∀ t, g t = 0 → deriv g t ≠ 0 := by
  obtain ⟨ψ, hψ, hψ1, hψ0, hψn, hψd⟩ := Canon.exists_slabProfile
  let α : ℝ := if A then 1 else 0
  let β : ℝ := if B then 1 else 0
  let χ : ℝ → ℝ := fun t => Real.smoothTransition (2 * t)
  let m : ℝ → ℝ := fun t => α * χ t + β * χ (-t)
  let g : ℝ → ℝ := fun t => -1 + (ψ (t / 2) + 1) * m t
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hg : ContDiff ℝ ∞ g := contDiff_const.add (((hψ.comp (contDiff_id.div_const 2)).add
    contDiff_const).mul ((contDiff_const.mul hχ).add (contDiff_const.mul (hχ.comp contDiff_neg))))
  -- the factor far out
  have hm : ∀ t : ℝ, 1 / 2 ≤ |t| → m t = if (0 < t ∧ A) ∨ (t < 0 ∧ B) then 1 else 0 :=
      fun t ht => by
    rcases le_abs.1 ht with h | h
    · have h1 : χ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      have h2 : χ (-t) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [m, α, h1, h2, show 0 < t by linarith, show ¬ t < 0 by linarith]
    · have h1 : χ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      have h2 : χ (-t) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      simp [m, β, h1, h2, show t < 0 by linarith, show ¬ 0 < t by linarith]
  have hfar : ∀ t, 1 / 2 ≤ |t| →
      g t = if (0 < t ∧ A) ∨ (t < 0 ∧ B) then ψ (t / 2) else -1 := fun t ht => by
    simp only [g, hm t ht]
    split_ifs <;> ring
  -- the sign near the middle
  have hnear : ∀ t : ℝ, |t| < 1 → g t < 0 := fun t ht => by
    have hn : ψ (t / 2) < 0 := not_le.1 fun h => by
      have := (hψn _).1 h
      rw [abs_div, abs_two] at this
      linarith
    have hαβ : 0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ β ∧ β ≤ 1 := by
      simp only [α, β]; split_ifs <;> norm_num
    obtain ⟨hα0, hα1, hβ0, hβ1⟩ := hαβ
    have hχ0 : ∀ u, 0 ≤ χ u ∧ χ u ≤ 1 := fun u =>
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hm1 : 0 ≤ m t ∧ m t ≤ 1 := by
      refine ⟨add_nonneg (mul_nonneg hα0 (hχ0 t).1) (mul_nonneg hβ0 (hχ0 (-t)).1), ?_⟩
      rcases le_total t 0 with h | h
      · have h0 : χ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        simp only [m, h0, mul_zero, zero_add]
        exact mul_le_one₀ hβ1 (hχ0 _).1 (hχ0 _).2
      · have h0 : χ (-t) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        simp only [m, h0, mul_zero, add_zero]
        exact mul_le_one₀ hα1 (hχ0 _).1 (hχ0 _).2
    show -1 + (ψ (t / 2) + 1) * m t < 0
    rcases hm1.1.eq_or_lt with h | h
    · simp [← h]
    · nlinarith [mul_neg_of_neg_of_pos hn h, hm1.2]
  have habs : ∀ t : ℝ, |t / 2| = |t| / 2 := fun t => by rw [abs_div, abs_two]
  refine ⟨g, hg, fun t ht => ?_, fun t => ?_, fun t => ?_, fun t ht => ?_⟩
  · rw [hfar t (by linarith), hψ1 _ (by rw [habs]; linarith)]
  · rcases lt_or_ge |t| 1 with ht | ht
    · exact iff_of_false (hnear t ht).not_ge fun h => h.1.not_gt ht
    · rw [hfar t (by linarith)]
      split_ifs with h
      · rw [hψn, habs]
        exact iff_of_true (by linarith) ⟨ht, h⟩
      · exact iff_of_false (by norm_num) fun hh => h hh.2
  · rcases lt_or_ge |t| 1 with ht | ht
    · exact iff_of_false (hnear t ht).ne fun h => ht.ne h.1
    · rw [hfar t (by linarith)]
      split_ifs with h
      · rw [hψ0, habs]
        exact ⟨fun he => ⟨by linarith, h⟩, fun he => by rw [he.1]⟩
      · exact iff_of_false (by norm_num) fun hh => h hh.2
  · have h1 : 1 ≤ |t| := not_lt.1 fun h => (hnear t h).ne ht
    have hd := ht
    rw [hfar t (by linarith)] at hd
    split_ifs at hd with hA
    swap
    · norm_num at hd
    have hev : g =ᶠ[𝓝 t] fun u => ψ (u / 2) := by
      rcases hA with ⟨h0, hA⟩ | ⟨h0, hB⟩
      · filter_upwards [isOpen_Ioi.mem_nhds (show 1 / 2 < t by
          rw [abs_of_pos h0] at h1; linarith)] with u hu
        rw [hfar u (le_trans (le_of_lt hu) (le_abs_self u)),
          if_pos (.inl ⟨by linarith [show 1 / 2 < u from hu], hA⟩)]
      · filter_upwards [isOpen_Iio.mem_nhds (show t < -(1 / 2) by
          rw [abs_of_neg h0] at h1; linarith)] with u hu
        rw [hfar u (le_trans (by linarith [show u < -(1 / 2) from hu]) (neg_le_abs u)),
          if_pos (.inr ⟨by linarith [show u < -(1 / 2) from hu], hB⟩)]
    rw [hev.deriv_eq]
    have hc : HasDerivAt (fun u => ψ (u / 2)) (deriv ψ (t / 2) * (1 / 2)) t :=
      ((hψ.differentiable (by simp) _).hasDerivAt).comp t ((hasDerivAt_id t).div_const 2)
    rw [hc.deriv]
    exact mul_ne_zero (hψd _ hd) (by norm_num)

namespace BandFamily

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  (S : BandFamily M)

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
/-- The piece on one side of a band. -/
theorem band_mem_piece_iff {i : Fin S.n} {x : M} {k k' : (Circle × Circle)} {t t' : ℝ}
    (ht : 1 ≤ |t|)
    (ht' : 1 ≤ |t'|) (hsign : 0 < t * t') :
    S.band i (k, t) ∈ S.piece x ↔ S.band i (k', t') ∈ S.piece x := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  suffices ∀ {k k' : (Circle × Circle)} {t t' : ℝ}, 1 ≤ |t| → 1 ≤ |t'| → 0 < t * t' →
      S.band i (k, t) ∈ S.piece x → S.band i (k', t') ∈ S.piece x from
    ⟨this ht ht' hsign, this ht' ht (by rwa [mul_comm])⟩
  intro k k' t t' ht ht' hsign h
  have hI : ∀ u ∈ uIcc t t', 1 ≤ |u| := fun u hu => by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos h1] at ht; rw [abs_of_pos h2] at ht'
      exact le_trans (le_min ht ht') (le_trans hu.1 (le_abs_self u))
    · rw [abs_of_neg h1] at ht; rw [abs_of_neg h2] at ht'
      have h3 : u ≤ max t t' := hu.2
      have h4 : max t t' ≤ -1 := max_le (by linarith) (by linarith)
      exact le_trans (by linarith) (neg_le_abs u)
  have hconn : IsPreconnected (S.band i '' (univ ×ˢ uIcc t t')) :=
    (isPreconnected_univ.prod isPreconnected_uIcc).image _
      (S.isOpenEmbedding i).continuous.continuousOn
  rw [S.piece_eq h]
  exact hconn.subset_connectedComponentIn ⟨(k, t), ⟨trivial, left_mem_uIcc⟩, rfl⟩
    (by rintro _ ⟨p, hp, rfl⟩; exact S.band_mem_cut (hI _ hp.2))
    ⟨(k', t'), ⟨trivial, right_mem_uIcc⟩, rfl⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {κ : N → M}

omit [IsManifold (𝓡 3) ∞ N] in
/-- **A piece off the boundary is a compact side** of the interior, with edge the ends in it. -/
theorem exists_stageFunction (hκd : IsLocalDiffeomorph (𝓡 3) (𝓡∂ 3) ∞ κ)
    (hκo : IsOpenEmbedding κ) (hκr : range κ = (𝓡∂ 3).interior M) {x : M} (hx : x ∈ S.cut)
    (hP : S.piece x ⊆ (𝓡∂ 3).interior M) :
    ∃ h : N → ℝ, Canon.Chartwise.IsCompactSide h ∧ {z | 0 ≤ h z} = κ ⁻¹' S.piece x ∧
      {z | h z = 0} = κ ⁻¹' (S.piece x ∩ S.ends) := by
  classical
  set P := S.piece x
  choose g hg hgfar hgP hg0 hgd using fun i : Fin S.n =>
    exists_profile (S.band i (1, 1) ∈ P) (S.band i (1, -1) ∈ P)
  -- the selected sides are those of the piece
  have hside : ∀ i (p : (Circle × Circle) × ℝ), 1 ≤ |p.2| →
      ((0 < p.2 ∧ S.band i (1, 1) ∈ P) ∨ (p.2 < 0 ∧ S.band i (1, -1) ∈ P) ↔
        S.band i p ∈ P) := fun i p hp => by
    rcases lt_trichotomy p.2 0 with h | h | h
    · have := S.band_mem_piece_iff (i := i) (x := x) (k := p.1) (k' := 1) (t' := -1) hp
        (by simp) (by simpa using h)
      simp [h, h.not_gt, P, this]
    · norm_num [h] at hp
    · have := S.band_mem_piece_iff (i := i) (x := x) (k := p.1) (k' := 1) (t' := 1) hp
        (by simp) (by simpa using h)
      simp [h, h.not_gt, P, this]
  let G : M → ℝ := fun y => if hy : ∃ i p, S.band i p = y then g hy.choose hy.choose_spec.choose.2
    else if y ∈ P then 1 else -1
  have hGb : ∀ i p, G (S.band i p) = g i p.2 := fun i p => by
    have hy : ∃ j q, S.band j q = S.band i p := ⟨i, p, rfl⟩
    simp only [G, dif_pos hy]
    obtain ⟨h1, h2⟩ := S.eq_of_band_eq hy.choose_spec.choose_spec
    exact congrArg₂ (fun j (q : (Circle × Circle) × ℝ) => g j q.2) h1 h2
  have hGP : ∀ y, 0 ≤ G y ↔ y ∈ P := fun y => by
    by_cases hy : ∃ i p, S.band i p = y
    · obtain ⟨i, p, rfl⟩ := hy
      rw [hGb, hgP]
      exact ⟨fun h => (hside i p h.1).1 h.2, fun h =>
        have h1 := S.mem_cut_iff.1 (S.piece_subset x h) i p rfl
        ⟨h1, (hside i p h1).2 h⟩⟩
    · simp only [G, dif_neg hy]
      split_ifs with h
      · simp [h]
      · exact iff_of_false (by norm_num) h
  have hG0 : ∀ y, G y = 0 ↔ y ∈ P ∩ S.ends := fun y => by
    by_cases hy : ∃ i p, S.band i p = y
    · obtain ⟨i, p, rfl⟩ := hy
      rw [hGb, hg0]
      refine ⟨fun h => ⟨(hside i p h.1.ge).1 h.2,
        mem_iUnion.2 ⟨i, p, (abs_eq zero_le_one).1 h.1, rfl⟩⟩, fun h => ?_⟩
      obtain ⟨j, q, hq, hqe⟩ := mem_iUnion.1 h.2
      obtain ⟨-, rfl⟩ := S.eq_of_band_eq hqe
      have h1 : |q.2| = 1 := by rcases hq with e | e <;> simp [e]
      exact ⟨h1, (hside i q h1.ge).2 h.1⟩
    · simp only [G, dif_neg hy]
      refine ⟨fun h => by split_ifs at h <;> norm_num at h, fun h => ?_⟩
      obtain ⟨j, q, -, hqe⟩ := mem_iUnion.1 h.2
      exact absurd ⟨j, q, hqe⟩ hy
  have hGs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G := fun y => by
    by_cases hy : ∃ i p, |p.2| ≤ 3 / 2 ∧ S.band i p = y
    · obtain ⟨i, p, -, rfl⟩ := hy
      refine (S.isLocalDiffeomorphAt i p).contMDiffAt_comp_iff_o.1 ?_
      rw [show G ∘ S.band i = fun q => g i q.2 from funext (hGb i)]
      exact ((hg i).contMDiff _).comp p contMDiffAt_snd
    · let K : Set M := ⋃ i, S.band i '' (univ ×ˢ Icc (-(3 / 2) : ℝ) (3 / 2))
      have hK : IsClosed K := isClosed_iUnion_of_finite fun i =>
        ((isCompact_univ.prod isCompact_Icc).image (S.isOpenEmbedding i).continuous).isClosed
      have hyK : y ∉ K := fun h => by
        obtain ⟨i, p, hp, hpy⟩ := mem_iUnion.1 h
        exact hy ⟨i, p, abs_le.2 hp.2, hpy⟩
      have hval : ∀ z ∉ K, G z = if z ∈ P then 1 else -1 := fun z hz => by
        by_cases hzb : ∃ i p, S.band i p = z
        · obtain ⟨i, p, rfl⟩ := hzb
          have hp : 3 / 2 ≤ |p.2| := le_of_lt <| not_le.1 fun h =>
            hz (mem_iUnion.2 ⟨i, p, ⟨trivial, abs_le.1 h⟩, rfl⟩)
          rw [hGb, hgfar i p.2 hp]
          simp only [hside i p (by linarith)]
        · simp only [G, dif_neg hzb]
      have hye : y ∉ S.ends := fun h => by
        obtain ⟨i, p, hp, hpy⟩ := mem_iUnion.1 h
        refine hy ⟨i, p, ?_, hpy⟩
        rcases hp with e | e <;> norm_num [e]
      have hloc : ∀ᶠ z in 𝓝 y, (z ∈ P ↔ y ∈ P) := by
        by_cases hyP : y ∈ P
        · filter_upwards [S.mem_nhds_piece hx hyP hye] with z hz
          exact iff_of_true hz hyP
        · filter_upwards [(S.isClosed_piece hx).isOpen_compl.mem_nhds hyP] with z hz
          exact iff_of_false hz hyP
      refine (contMDiffAt_const (c := G y)).congr_of_eventuallyEq ?_
      filter_upwards [hK.isOpen_compl.mem_nhds hyK, hloc] with z hz hzP
      rw [hval z hz, hval y hyK]
      exact if_congr hzP rfl rfl
  refine ⟨G ∘ κ, ⟨hGs.comp hκd.contMDiff, fun z hz h0 => ?_, ?_⟩,
    ext fun z => hGP (κ z), ext fun z => hG0 (κ z)⟩
  · obtain ⟨i, p, hp, hpz⟩ := mem_iUnion.1 ((hG0 (κ z)).1 hz).2
    have hGd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) G (κ z) := (hGs _).mdifferentiableAt (by simp)
    have hd0 : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G (κ z) = 0 := ContinuousLinearMap.ext fun v => by
      obtain ⟨u, rfl⟩ := ((hκd z).mfderivToContinuousLinearEquiv (by simp)).surjective v
      exact (hκd.mfderiv_comp_eq hGd u).symm.trans (DFunLike.congr_fun h0 u)
    have hline : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun t => S.band i (p.1, t)) p.2 :=
      ((S.isLocalDiffeomorphAt i p).contMDiffAt.comp p.2
        (f := fun t : ℝ => (p.1, t)) (I' := (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)))
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    have hcomp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (g i) p.2 = 0 := by
      rw [show g i = G ∘ fun t => S.band i (p.1, t) from funext fun t => (hGb i (p.1, t)).symm,
        mfderiv_comp p.2 (hpz.symm ▸ hGd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) G (S.band i p))
          hline, show S.band i (p.1, p.2) = κ z from hpz, hd0]
      exact ContinuousLinearMap.zero_comp _
    have hg0' : g i p.2 = 0 := (hGb i p).symm.trans ((congrArg G hpz).trans hz)
    refine hgd i p.2 hg0' ?_
    rw [mfderiv_eq_fderiv] at hcomp
    rw [← fderiv_apply_one_eq_deriv, show fderiv ℝ (g i) p.2 = 0 from hcomp]
    rfl
  · rw [show {z | 0 ≤ (G ∘ κ) z} = κ ⁻¹' P from ext fun z => hGP (κ z)]
    exact hκo.isInducing.isCompact_preimage' (S.isClosed_piece hx).isCompact (hκr ▸ hP)

end BandFamily

end NormalSurfaces.TorusUniqueness

end
