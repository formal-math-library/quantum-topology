/-
Twists along bands pushed to one side of their core.
-/
import Canon.Lemmas.Port.Manifold.Surface.DehnTwist.BandClass
import Canon.Lemmas.Port.Manifold.Surface.Twists.BandTools
import Canon.Lemmas.Port.Manifold.Surface.Twists.BandTransition
import Canon.Lemmas.Port.Manifold.Surface.Twists.CompactIsotopy

/-!
# Twists along bands pushed off their cores

The twist along a band is isotopic, inside any set holding the band, to the twist along a band
squeezed into a chosen strip on one side of the core.  Conjugates of isotopies inside a set by
diffeomorphisms fixing its complement are such isotopies.

## Main results

* `FarTopology.ConformalBlocks.exists_twistDiffeo`: a twist as a diffeomorphism.
* `FarTopology.ConformalBlocks.twist_comp_neg`: reversing both parameters keeps the twist.
* `FarTopology.ConformalBlocks.twist_eq_self_of_notMem`: the support of a twist.
* `FarTopology.ConformalBlocks.exists_sideBand`: the band on one side and the isotopy.
* `FarTopology.ConformalBlocks.isIsotopicToIdIn_conj`: conjugates.
-/

open Set Function Filter Topology
open Port (IsAnnularBand IsIsotopicToIdIn squeezeLine)
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {e : ℝ × ℝ → F}

omit [IsManifold (𝓡 2) ∞ F] in
/-- The twist along a band is a diffeomorphism, with the opposite twist as inverse. -/
theorem exists_twistDiffeo (he : IsAnnularBand (𝓡 2) e) (n : ℤ) :
    ∃ T : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, ⇑T = Port.Band.twist e n ∧ ⇑T.symm = Port.Band.twist e (-n) :=
  ⟨⟨⟨Port.Band.twist e n, Port.Band.twist e (-n),
    fun x => by rw [← Port.Band.twist_add he, neg_add_cancel, Port.Band.twist_zero he],
    fun x => by rw [← Port.Band.twist_add he, add_neg_cancel, Port.Band.twist_zero he]⟩,
    Port.Band.contMDiff_twist he n, Port.Band.contMDiff_twist he (-n)⟩, rfl, rfl⟩

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A band with both parameters reversed is a band. -/
theorem isAnnularBand_comp_neg (he : IsAnnularBand (𝓡 2) e) :
    IsAnnularBand (𝓡 2) fun q : ℝ × ℝ => e (-q) where
  contMDiff := he.contMDiff.comp contDiff_neg.contMDiff
  periodic x s := by
    show e (-(x + 1, s)) = e (-(x, s))
    rw [Prod.neg_mk, Prod.neg_mk, ← he.periodic (-(x + 1)) (-s)]
    ring_nf
  injective_mod p q h := by
    obtain ⟨h₂, m, hm⟩ := he.injective_mod _ _ h
    refine ⟨neg_injective h₂, -m, ?_⟩
    simp only [Prod.fst_neg] at hm
    push_cast
    linarith
  bijective_mfderiv q := by
    let N : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.neg ℝ (M := ℝ × ℝ)
    rw [show (fun q : ℝ × ℝ => e (-q)) = e ∘ N from rfl,
      mfderiv_comp q (he.contMDiff.mdifferentiableAt (by simp))
        N.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, N.fderiv]
    exact (he.bijective_mfderiv _).comp N.bijective

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- Reversing both parameters of a band keeps its twist. -/
theorem twist_comp_neg (he : IsAnnularBand (𝓡 2) e) (n : ℤ) :
    Port.Band.twist (fun q : ℝ × ℝ => e (-q)) n = Port.Band.twist e n := by
  funext x
  by_cases hx : x ∈ range e
  · obtain ⟨q, rfl⟩ := hx
    conv_lhs => rw [show e q = (fun q : ℝ × ℝ => e (-q)) (-q) by simp]
    rw [Port.Band.twist_apply (isAnnularBand_comp_neg he), Port.Band.twist_apply he]
    show e (-(-q.1 + n * Port.Band.step (-q.2), -q.2)) = e (q.1 + n * Port.Band.step q.2, q.2)
    rw [Port.Band.step_neg, Prod.neg_mk, neg_neg,
      ← he.apply_add_int (-(-q.1 + n * (1 - Port.Band.step q.2))) q.2 n]
    ring_nf
  · rw [Port.Band.twist_of_notMem hx, Port.Band.twist_of_notMem]
    rintro ⟨q, hq⟩
    exact hx ⟨-q, hq⟩

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- Changing the height of a band by an increasing function keeps it a band. -/
theorem isAnnularBand_comp_height (he : IsAnnularBand (𝓡 2) e) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hσ' : ∀ s, 0 < deriv σ s) :
    IsAnnularBand (𝓡 2) fun q : ℝ × ℝ => e (q.1, σ q.2) := by
  refine he.comp_planeMap (contDiff_fst.prodMk (hσ.comp contDiff_snd))
    (fun q => by ext <;> simp)
    (fun p q h => Prod.ext (Prod.ext_iff.1 h).1
      ((strictMono_of_deriv_pos hσ').injective (Prod.ext_iff.1 h).2)) fun q => ?_
  have hd : HasFDerivAt (fun q : ℝ × ℝ => (q.1, σ q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (deriv σ q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    hasFDerivAt_fst.prodMk
      (((hσ.differentiable (by simp) q.2).hasDerivAt).comp_hasFDerivAt q hasFDerivAt_snd)
  rw [hd.fderiv]
  exact ⟨fun u v h => by
    simp [(hσ' q.2).ne', Prod.ext_iff] at h
    exact Prod.ext h.1 h.2, fun w => ⟨(w.1, w.2 / deriv σ q.2), by
      ext <;> simp [mul_div_cancel₀ _ (hσ' q.2).ne']⟩⟩

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A twist moves only points of the band of height at most one half. -/
theorem twist_eq_self_of_notMem (he : IsAnnularBand (𝓡 2) e) (n : ℤ) {x : F}
    (hx : x ∉ e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) :
    Port.Band.twist e n x = x := by
  by_cases hxr : x ∈ range e
  · obtain ⟨⟨a, s⟩, rfl⟩ := hxr
    refine Port.Band.twist_apply_of_notMem_Icc he n fun hs => hx
      ⟨(Int.fract a, s), ⟨⟨Int.fract_nonneg a, (Int.fract_lt_one a).le⟩, hs⟩, ?_⟩
    exact he.apply_fract a s
  · exact Port.Band.twist_of_notMem hxr n

omit [IsManifold (𝓡 2) ∞ F] in
/-- **The twist along a band is isotopic to one supported on one side**: squeezed into the strip
of heights between `c - w` and `c + w`. -/
theorem exists_sideBand {U : Set F} (he : IsAnnularBand (𝓡 2) e) (heU : range e ⊆ U) (c : ℝ)
    {w : ℝ} (hw : 0 < w) :
    ∃ f : ℝ × ℝ → F, IsAnnularBand (𝓡 2) f ∧
      (∀ q, ∃ s, |s - c| < w ∧ f q = e (q.1, s)) ∧
      ∀ n : ℤ, IsIsotopicToIdIn (𝓡 2) U (Port.Band.twist f n ∘ Port.Band.twist e (-n)) := by
  have hsq : ∀ s, HasDerivAt (squeezeLine w) (w * (2 / Real.pi) * (1 / (1 + s ^ 2))) s :=
    fun s => (Real.hasDerivAt_arctan s).const_mul _
  let σ : ℝ → ℝ → ℝ := fun u s => (1 - u) * s + u * (c + squeezeLine w s)
  have hσd : ∀ u s, HasDerivAt (σ u)
      ((1 - u) * 1 + u * (w * (2 / Real.pi) * (1 / (1 + s ^ 2)))) s := fun u s =>
    ((hasDerivAt_id' s).const_mul (1 - u)).add (((hsq s).const_add c).const_mul u)
  have hσpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, 0 < deriv (σ u) s := fun u hu s => by
    rw [(hσd u s).deriv]
    have : 0 < w * (2 / Real.pi) * (1 / (1 + s ^ 2)) := by positivity
    rcases eq_or_lt_of_le hu.1 with h | h
    · simp [← h]
    · nlinarith [hu.2, mul_pos h this]
  have hσs : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 p.2 :=
    ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul (contDiff_const.add ((Port.contDiff_squeezeLine w).comp contDiff_snd)))
  let τ : ℝ → ℝ := Real.smoothTransition
  have hτ : ∀ t, τ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  let band : ℝ → ℝ × ℝ → F := fun u q => e (q.1, σ u q.2)
  have hband : ∀ u ∈ Icc (0 : ℝ) 1, IsAnnularBand (𝓡 2) (band u) := fun u hu =>
    isAnnularBand_comp_height he (hσs.comp (contDiff_const.prodMk contDiff_id)) (hσpos u hu)
  have hfam : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 2) ∞
      fun p : ℝ × (ℝ × ℝ) => band (τ p.1) p.2 := by
    have hG : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => (z.2.1, σ (τ z.1) z.2.2) :=
      (contDiff_fst.comp contDiff_snd).prodMk (hσs.comp
        ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
          (contDiff_snd.comp contDiff_snd)))
    exact he.contMDiff.comp (hG.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd))
  refine ⟨band 1, hband 1 ⟨zero_le_one, le_rfl⟩, fun q => ⟨σ 1 q.2, ?_, rfl⟩, fun n => ?_⟩
  · simp only [σ, sub_self, zero_mul, zero_add, one_mul, add_sub_cancel_left]
    exact Port.abs_squeezeLine_lt hw q.2
  obtain ⟨T, hT, hT'⟩ := exists_twistDiffeo he n
  choose D hD hD' using fun t => exists_twistDiffeo (hband (τ t) (hτ t)) n
  have hband0 : band 0 = e := funext fun q => by simp [band, σ]
  refine ⟨fun t => T.symm.trans (D t), ?_, ?_, fun x => ?_, ?_, ?_⟩
  · refine ((Port.Band.contMDiff_twist_family hfam (fun t => hband _ (hτ t)) n).comp
      (contMDiff_fst.prodMk (T.symm.contMDiff.comp contMDiff_snd))).congr fun p => ?_
    show D p.1 (T.symm p.2) = _
    rw [hD]
    rfl
  · refine (T.contMDiff.comp
      (Port.Band.contMDiff_twist_family hfam (fun t => hband _ (hτ t)) (-n))).congr fun p => ?_
    show T ((D p.1).symm p.2) = _
    rw [hD']
    rfl
  · show D 0 (T.symm x) = x
    rw [hD, hT', show τ 0 = 0 from Real.smoothTransition.zero_of_nonpos le_rfl, hband0,
      ← Port.Band.twist_add he, add_neg_cancel, Port.Band.twist_zero he]
  · funext x
    show D 1 (T.symm x) = _
    rw [hD, hT', show τ 1 = 1 from Real.smoothTransition.one_of_one_le le_rfl]
    rfl
  refine ⟨(fun z : ℝ × (ℝ × ℝ) => band z.1 z.2) ''
    (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))),
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
      (he.contMDiff.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        (hσs.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))),
    (image_subset_range _ _).trans (range_subset_iff.2 fun z => heU ⟨_, rfl⟩), fun t x hx => ?_⟩
  have hout : ∀ u ∈ Icc (0 : ℝ) 1, ∀ m : ℤ, Port.Band.twist (band u) m x = x := fun u hu m =>
    twist_eq_self_of_notMem (hband u hu) m fun ⟨z, hz, hzx⟩ => hx ⟨(u, z), ⟨hu, hz⟩, hzx⟩
  show D t (T.symm x) = x
  have h0 := hout 0 ⟨le_rfl, zero_le_one⟩ (-n)
  rw [hband0] at h0
  rw [hT', h0, hD, hout (τ t) (hτ t)]

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A conjugate of an isotopy inside a set by a diffeomorphism fixing the complement is one. -/
theorem isIsotopicToIdIn_conj {U : Set F} {h : F → F} (hh : IsIsotopicToIdIn (𝓡 2) U h)
    (T : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) (hT : ∀ x ∉ U, T x = x) :
    IsIsotopicToIdIn (𝓡 2) U (T.symm ∘ h ∘ T) := by
  obtain ⟨Φ, hΦ, hΦ', hΦ0, rfl, K, hK, hKU, hΦK⟩ := hh
  refine ⟨fun t => (T.trans (Φ t)).trans T.symm,
    T.symm.contMDiff.comp (hΦ.comp (contMDiff_fst.prodMk (T.contMDiff.comp contMDiff_snd))),
    T.symm.contMDiff.comp (hΦ'.comp (contMDiff_fst.prodMk (T.contMDiff.comp contMDiff_snd))),
    fun x => ?_, rfl, T.symm '' K, hK.image T.symm.contMDiff.continuous, ?_, fun t x hx => ?_⟩
  · show T.symm (Φ 0 (T x)) = x
    rw [hΦ0, T.symm_apply_apply]
  · rintro _ ⟨x, hx, rfl⟩
    by_contra hn
    have h1 := hT _ hn
    rw [T.apply_symm_apply] at h1
    exact hn (h1 ▸ hKU hx)
  · show T.symm (Φ t (T x)) = x
    rw [hΦK t (T x) fun h => hx ⟨_, h, T.symm_apply_apply x⟩, T.symm_apply_apply]

end FarTopology.ConformalBlocks

end
