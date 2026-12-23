import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Tube
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.PushForward
import Canon.Other.Proofs.Lemmas.Skein.ThreadedBasis.IsotopyExtension

/-!
# Isotopies of curves are carried by isotopies of the surface

A smooth family of simple closed curves on an oriented surface is followed by diffeomorphisms that
are isotopic to the identity with compact support. For a nearby parameter the diffeomorphism is
supported in a band about the curve, where it adds a small cut off displacement to the
coordinates.

## Main results

* `Canon.SimpleClosedCurve.exists_isCompactlyIsotopicToId_of_family`: isotopy extension.
-/

noncomputable section

open Set Function Filter Module Topology
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {e : ℝ × ℝ → M}

/-- An annular band is a smooth band of every width. -/
theorem IsAnnularBand.isSmoothBand (he : IsAnnularBand I e) {δ : ℝ} (hδ : 0 < δ) :
    IsSmoothBand I e δ where
  width_pos := hδ
  smooth := he.contMDiff
  periodic s x := he.periodic x s
  injective t t' s s' _ _ h := he.injective_mod (t, s) (t', s') h
  immersion t s _ := (he.bijective_mfderiv (t, s)).injective

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]

variable [T2Space M]

/-- A curve near the core of a band in a smooth family is its image by a diffeomorphism isotopic
to the identity, which fixes the fibres at the parameters where the two curves agree. -/
theorem IsAnnularBand.eventually_exists_isotopy (hE : finrank ℝ E = 2) (he : IsAnnularBand I e)
    {Φ : ℝ × ℝ → M} (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ Φ)
    (hper : ∀ u t, Φ (u, t + 1) = Φ (u, t)) {u₀ : ℝ} (hmid : ∀ t, Φ (u₀, t) = e (t, 0)) :
    ∀ᶠ u in 𝓝 u₀, ∃ h, IsIsotopicToIdIn I (range e) h ∧ (∀ t, h (Φ (u₀, t)) = Φ (u, t)) ∧
      ∀ t s, Φ (u, t) = Φ (u₀, t) → h (e (t, s)) = e (t, s) := by
  obtain ⟨U, l, hU, hu₀, hl, hprop, hl₀⟩ :=
    (he.isSmoothBand one_pos).exists_lift hE hΦ hper hmid
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let D : ℝ × ℝ × ℝ → ℝ × ℝ := fun z => χ z.2.2 • (l (z.1, z.2.1) - (z.2.1, 0))
  have hopen : IsOpen (U ×ˢ (univ : Set (ℝ × ℝ))) := hU.prod isOpen_univ
  have hD : ContDiffOn ℝ ∞ D (U ×ˢ univ) :=
    (χ.contDiff.comp (contDiff_snd.comp contDiff_snd)).contDiffOn.smul
      ((hl.comp ((contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn)
        fun z hz => ⟨hz.1, trivial⟩).sub
        ((contDiff_fst.comp contDiff_snd).prodMk contDiff_const).contDiffOn)
  have hopen' : ∀ t : ℝ, U ×ˢ (univ : Set ℝ) ∈ 𝓝 (u₀, t) := fun t =>
    (hU.prod isOpen_univ).mem_nhds ⟨hu₀, trivial⟩
  have hzero : ∀ u (x : ℝ × ℝ), 1 / 2 ≤ |x.2| → D (u, x) = 0 := fun u x hx => by
    show χ x.2 • _ = _
    rw [χ.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero]), zero_smul]
  have hDsm : ∀ u ∈ U, ContDiff ℝ ∞ fun x => D (u, x) := fun u hu =>
    hD.comp_contDiff (contDiff_const.prodMk contDiff_id) fun x => ⟨hu, trivial⟩
  have hd : ∀ u ∈ U, ∀ x, fderiv ℝ (fun y => D (u, y)) x =
      (fderiv ℝ D (u, x)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) := fun u hu x =>
    (((hD.differentiableOn (by simp)).differentiableAt
      (hopen.mem_nhds ⟨hu, trivial⟩)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right u x)).fderiv
  have hev : ∀ᶠ u in 𝓝 u₀, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ‖(fderiv ℝ D (u, x)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))‖ < 1 / 2 := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun x _ => ?_
    have h0 : (fderiv ℝ D (u₀, x)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) = 0 := by
      rw [← hd u₀ hu₀ x]
      simp [D, hl₀]
    exact ((((hD.continuousOn_fderiv_of_isOpen hopen (by simp)).continuousAt
      (hopen.mem_nhds ⟨hu₀, trivial⟩))).clm_comp continuousAt_const).norm.eventually_lt
      continuousAt_const (by show ‖_‖ < (1 / 2 : ℝ); rw [h0, norm_zero]; norm_num)
  have hlift : ∀ᶠ u in 𝓝 u₀, ∀ t ∈ Icc (0 : ℝ) 1, |(l (u, t)).1 - t| < 1 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    exact (((hl.continuousOn.continuousAt (hopen' t)).fst.sub continuousAt_snd).abs).eventually_lt
      continuousAt_const (by simp [hl₀])
  filter_upwards [hev, hlift, hU.mem_nhds hu₀] with u hsmall hclose hu
  have hDint : ∀ (k : ℤ) (x : ℝ × ℝ), D (u, x + ((k : ℝ), 0)) = D (u, x) := fun k x => by
    have h1 : Periodic (fun x : ℝ × ℝ => D (u, x)) ((1 : ℝ), (0 : ℝ)) := fun x => by
      show χ (x + ((1 : ℝ), 0)).2 • _ = χ x.2 • _
      simp only [Prod.fst_add, Prod.snd_add, add_zero, (hprop u hu x.1).2.2]
      congr 1
      ext <;> simp
    simpa using h1.zsmul k x
  have hbound : ∀ x, ‖fderiv ℝ (fun y => D (u, y)) x‖₊ ≤ 1 / 2 := fun x => by
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    push_cast
    by_cases hx : |x.2| ≤ 1
    · have hx' := hsmall (x + (((-⌊x.1⌋ : ℤ) : ℝ), 0)) ⟨by
        rw [Prod.fst_add, Int.cast_neg, ← sub_eq_add_neg]
        exact ⟨Int.fract_nonneg x.1, (Int.fract_lt_one x.1).le⟩,
        by simpa using abs_le.1 hx⟩
      rw [← hd u hu _, ← fderiv_comp_add_right,
        show (fun y => D (u, y + (((-⌊x.1⌋ : ℤ) : ℝ), 0))) = fun y => D (u, y) from
          funext (hDint _)] at hx'
      exact hx'.le
    · have : (fun y => D (u, y)) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(continuous_snd.abs.tendsto x).eventually_const_lt
          (show (1 / 2 : ℝ) < |x.2| by linarith [not_le.1 hx])] with y hy
        exact hzero u y hy.le
      rw [this.fderiv_eq, fderiv_fun_const]
      simp
  obtain ⟨T, S, hT, hS, hST, hTS, hT0, hT1, hTX⟩ := exists_displacement_isotopy (hDsm u hu) hbound
  have hTint : ∀ τ (k : ℤ) q, T τ (q + ((k : ℝ), 0)) = T τ q + ((k : ℝ), 0) := fun τ k q => by
    obtain ⟨c, hc⟩ := hTX τ
    rw [hc, hc, hDint, add_right_comm]
  have hSint : ∀ τ (k : ℤ) q, S τ (q + ((k : ℝ), 0)) = S τ q + ((k : ℝ), 0) := fun τ k q => by
    conv_lhs => rw [← hTS τ q, ← hTint, hST]
  have hcompat : ∀ f : ℝ → ℝ × ℝ → ℝ × ℝ,
      (∀ τ (k : ℤ) q, f τ (q + ((k : ℝ), 0)) = f τ q + ((k : ℝ), 0)) →
      ∀ τ a b, e a = e b → e (f τ a) = e (f τ b) := fun f hf τ a b hab => by
    obtain ⟨h₂, m, hm⟩ := he.injective_mod a b hab
    rw [show b = a + ((m : ℝ), 0) by ext <;> simp [hm, h₂], hf,
      show f τ a + ((m : ℝ), 0) = ((f τ a).1 + m, (f τ a).2) by ext <;> simp, he.apply_add_int]
  have hnear : ∀ t, |(l (u, t)).1 - t| < 1 := fun t => by
    have hp : Periodic (fun t => (l (u, t)).1 - t) 1 := fun t => by
      simp only [(hprop u hu t).2.2, Prod.fst_add]
      ring
    obtain ⟨t', ht', e'⟩ := hp.exists_mem_Ico₀ one_pos t
    rw [e']
    exact hclose t' (Ico_subset_Icc_self ht')
  let C : Set (ℝ × ℝ) := univ ×ˢ Icc (-1) 1
  have hC : IsCompact (e '' C) := by
    have : e '' C = e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
      refine subset_antisymm ?_ (image_mono (prod_mono (subset_univ _) subset_rfl))
      rintro _ ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩
      refine ⟨(Int.fract x, s), ⟨⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, hs⟩, ?_⟩
      rw [← he.apply_add_int (Int.fract x) s ⌊x⌋, Int.fract_add_floor]
    rw [this]
    exact (isCompact_Icc.prod isCompact_Icc).image he.contMDiff.continuous
  refine ⟨_, isIsotopicToIdIn_extendById he.isLocalDiffeomorph hC hT hS hST hTS hT0
    (hcompat T hTint) (hcompat S hSint) (fun τ q hq => ?_) (image_subset_range e C), fun t => ?_,
    fun t s hts => ?_⟩
  · obtain ⟨c, hc⟩ := hTX τ
    rw [mem_prod, not_and_or] at hq
    rcases hq with hq | hq
    · exact absurd trivial hq
    · rw [mem_Icc, ← abs_le, not_le] at hq
      rw [hc, hzero u q (by linarith), smul_zero, add_zero]
  · rw [hmid, extendById_apply_of_compatible (hcompat T hTint), hT1]
    show e ((t, 0) + χ 0 • (l (u, t) - (t, 0))) = _
    rw [χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le), one_smul,
      add_sub_cancel, (hprop u hu t).2.1]
  · rw [hmid, ← (hprop u hu t).2.1] at hts
    obtain ⟨h₂, m, h₁⟩ := he.injective_mod _ _ hts.symm
    simp only at h₁ h₂
    have hm : |(m : ℝ)| < 1 := by
      rw [show (m : ℝ) = (l (u, t)).1 - t by linarith]
      exact hnear t
    obtain rfl : m = 0 := by
      obtain ⟨hm₁, hm₂⟩ := abs_lt.1 hm
      have : -1 < m ∧ m < 1 := ⟨by exact_mod_cast hm₁, by exact_mod_cast hm₂⟩
      omega
    have hlt : l (u, t) = (t, 0) := Prod.ext (by simpa using h₁) h₂.symm
    rw [extendById_apply_of_compatible (hcompat T hTint), hT1]
    show e ((t, s) + χ s • (l (u, t) - (t, 0))) = _
    rw [hlt, sub_self, smul_zero, add_zero]

/-- A smooth family of simple closed curves on an oriented surface is followed by diffeomorphisms
isotopic to the identity with compact support. -/
theorem SimpleClosedCurve.exists_isCompactlyIsotopicToId_of_family {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fact (finrank ℝ E = 2)] {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] (o : ManifoldOrientation 𝓘(ℝ, E) M)
    {Φ : ℝ → SimpleClosedCurve 𝓘(ℝ, E) M}
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ fun p : ℝ × ℝ => Φ p.1 p.2) (u : ℝ) :
    ∃ h, IsCompactlyIsotopicToId 𝓘(ℝ, E) h ∧ ∀ t, h (Φ 0 t) = Φ u t := by
  let R : ℝ → ℝ → Prop := fun a b =>
    ∃ h, IsIsotopicToIdIn 𝓘(ℝ, E) univ h ∧ ∀ t, h (Φ a t) = Φ b t
  have hsymm : ∀ {a b}, R a b → R b a := fun ⟨h, hh, hab⟩ => by
    obtain ⟨g, hg, hgh, -⟩ := hh.exists_inverse
    exact ⟨g, hg, fun t => by rw [← hab, hgh]⟩
  have htrans : ∀ {a b c}, R a b → R b c → R a c := fun ⟨h, hh, hab⟩ ⟨g, hg, hbc⟩ =>
    ⟨g ∘ h, hg.comp hh, fun t => by rw [comp_apply, hab, hbc]⟩
  have hnear : ∀ a, ∀ᶠ b in 𝓝 a, R a b := fun a => by
    obtain ⟨e, he, hmid, -⟩ := (Φ a).exists_band o (Module.finBasis ℝ (ℝ × ℝ)).orientation
    filter_upwards [he.eventually_exists_isotopy Fact.out
      (Φ := fun p : ℝ × ℝ => Φ p.1 p.2)
      (hs.comp (contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff))
      (fun b t => (Φ b).periodic t) (u₀ := a) fun t => (hmid t).symm] with b ⟨h, hh, hab, _⟩
    exact ⟨h, hh.mono (subset_univ _), hab⟩
  have hopen : IsOpen {b | R 0 b} := isOpen_iff_mem_nhds.2 fun b hb =>
    (hnear b).mono fun b' hb' => htrans hb hb'
  have hclopen : IsClopen {b | R 0 b} := ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun b hb =>
    (hnear b).mono fun b' hb' hc => hb (htrans hc (hsymm hb'))), hopen⟩
  obtain ⟨h, hh, hab⟩ :=
    (Set.eq_univ_iff_forall.1 (hclopen.eq_univ ⟨0, (hnear 0).self_of_nhds⟩) u :)
  exact ⟨h, hh.isCompactlyIsotopicToId, hab⟩

end Canon
