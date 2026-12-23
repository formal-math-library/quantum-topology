/-
The parity of the crossings of a slide over a pillar.
-/
import Canon.Lemmas.Skein.PillarSlide
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Topology.SqrtCrossing
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# A slide over a pillar changes a parity

In the pierced slab of `Skein.PillarSlide` with the pillar as handle, let `η` be any parametrisation
of the handle.  Reading the points of the handle in the two first coordinates of `η`, and the
other points of the slab through their projection to the attaching annulus, gives a continuous
complex function on the slab with the handle whose zeros form the cocore.  A slide crosses the
cocore once and transversely, so this function winds an odd number of times along the boundary of
the square swept by the sliding centre line.  It follows that no band slides to itself.

## Main results

* `Skein.PillarSlide.not_isArcSlide_band_self`: the statement above.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function SqrtSection

noncomputable section

namespace Skein.PillarSlide

open SlabBand BallStandard

/-- The two first coordinates of a point of `ℝ³`, as a complex number. -/
def planeCoord : E3 →L[ℝ] ℂ :=
  (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).smulRight Complex.I

/-- The two first coordinates vanish exactly on the third axis. -/
theorem planeCoord_eq_zero_iff {p : E3} : planeCoord p = 0 ↔ p 0 = 0 ∧ p 1 = 0 := by
  simp [planeCoord, Complex.ext_iff]

/-- The pillar is closed. -/
theorem isClosed_pillar : IsClosed (standardBall ∩ standardCylinder) :=
  isCompact_standardBall.isClosed.inter (isClosed_le
    (((SlabBand.continuous_apply 0).mul (SlabBand.continuous_apply 0)).add
      ((SlabBand.continuous_apply 1).mul (SlabBand.continuous_apply 1))) continuous_const)

/-- The pierced slab is closed. -/
theorem isClosed_piercedSlab : IsClosed pierced :=
  (isClosed_le (SlabBand.continuous_apply 0).abs continuous_const).inter
    (isClosed_le continuous_const (((SlabBand.continuous_apply 0).mul
      (SlabBand.continuous_apply 0)).add
      ((SlabBand.continuous_apply 1).mul (SlabBand.continuous_apply 1))))

/-- The projection of the pierced slab to the annulus where it meets the pillar. -/
def toWall (q : E3) : E3 :=
  !₂[q 0 / (2 * √(q 0 * q 0 + q 1 * q 1)), q 1 / (2 * √(q 0 * q 0 + q 1 * q 1)),
    max (-3) (min 3 (q 2))]

/-- The projection to the attaching annulus is continuous on the pierced slab, takes it into the
annulus and fixes the points of the annulus. -/
theorem toWall_spec :
    ContinuousOn toWall pierced ∧
      MapsTo toWall pierced (standardBall ∩ standardCylinder ∩ pierced) ∧
      ∀ q ∈ standardBall ∩ standardCylinder ∩ pierced, toWall q = q := by
  have hk : ∀ k : Fin 3, Continuous fun q : E3 => q k := SlabBand.continuous_apply
  refine ⟨?_, fun q hq => ?_, fun q hq => ?_⟩
  · have h0 : ∀ k : Fin 3, ContinuousOn (fun q : E3 => q k / (2 * √(q 0 * q 0 + q 1 * q 1)))
        pierced := fun k => (hk k).continuousOn.div
      (continuous_const.mul (((hk 0).mul (hk 0)).add ((hk 1).mul (hk 1))).sqrt).continuousOn
      fun q hq => (mul_pos two_pos (Real.sqrt_pos.2 (by linarith [hq.2]))).ne'
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    fin_cases i
    · exact h0 0
    · exact h0 1
    · exact (continuous_const.max (continuous_const.min (hk 2))).continuousOn
  · set r := √(q 0 * q 0 + q 1 * q 1)
    have hr : r * r = q 0 * q 0 + q 1 * q 1 := Real.mul_self_sqrt (by linarith [hq.2])
    have hr0 : 0 < r := Real.sqrt_pos.2 (by linarith [hq.2])
    have h14 : toWall q 0 * toWall q 0 + toWall q 1 * toWall q 1 = 1 / 4 := by
      simp only [toWall, Matrix.cons_val_zero, Matrix.cons_val_one]
      show q 0 / (2 * r) * (q 0 / (2 * r)) + q 1 / (2 * r) * (q 1 / (2 * r)) = 1 / 4
      field_simp
      linear_combination -4 * hr
    have hz : |toWall q 2| ≤ 3 := by
      simp [toWall, abs_le]
    have h3 : ∀ k : Fin 2, |toWall q k.castSucc| ≤ 1 / 2 := by
      intro k
      refine abs_le.2 ?_
      fin_cases k <;> constructor <;> simp <;>
        nlinarith [mul_self_nonneg (toWall q 0), mul_self_nonneg (toWall q 1)]
    refine ⟨⟨(mem_standardBall_iff _).2 ⟨(h3 0).trans (by norm_num), (h3 1).trans (by norm_num),
      hz⟩, h14.le⟩, (h3 0).trans (by norm_num), h14.ge⟩
  · have h14 : q 0 * q 0 + q 1 * q 1 = 1 / 4 := le_antisymm hq.1.2 hq.2.2
    have hz := abs_le.1 ((mem_standardBall_iff q).1 hq.1.1).2.2
    have hs : √(q 0 * q 0 + q 1 * q 1) = 1 / 2 := by
      rw [h14, show (1 / 4 : ℝ) = 1 / 2 * (1 / 2) by norm_num,
        Real.sqrt_mul_self (by norm_num)]
    ext i
    fin_cases i <;> simp [toWall, hs, hz.1, hz.2]

/-- No band that goes round the pillar slides over it to itself: an isotopy which starts and
ends with this band crosses the cocore an even number of times. -/
theorem not_isArcSlide_band_self (ε : ℝ) :
    ¬ IsArcSlide (Manifold.Orientation.euclidean 3) pierced (standardBall ∩ standardCylinder)
      {p | p 0 * p 0 + p 1 * p 1 = 1 / 4 ∧ p 2 = 0} points
      (SlabBand.band fun x => ε * plateau x) (SlabBand.band fun x => ε * plateau x) := by
  rintro ⟨-, hL, -, η, hη, n, m, b, a, hbs, has, hp, hL0, hL1, -, u₀, hu₀, hdis, ⟨x₀, hone⟩,
    hcross⟩
  choose! δ _ hp using fun u hu => (hp u hu).1
  set f : ℝ → ℝ := fun x => ε * plateau x
  set M : Set E3 := pierced ∪ standardBall ∩ standardCylinder
  obtain ⟨hηs, hηi, hηinj, hh, hA, -⟩ := hη
  -- the band is connected, so there is no closed band
  have hz : ∀ x : ℝ, 2 ≤ x * x → f x = 0 := fun x hx => by
    simp only [f, plateau_eq_zero hx, mul_zero]
  have hband : SlabBand.band f = slabBand f '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (image_slabBand f).symm
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hend : ∀ i : Fin 2, points i 0 ∈ SlabBand.band f := by
    intro i
    rw [hband]
    fin_cases i
    · refine ⟨(0, 0), ⟨h0mem, by norm_num⟩, ?_⟩
      rw [slabBand_zero_left (hz _ (by norm_num))]
      simp [points]
    · exact ⟨(1, 0), ⟨by norm_num, by norm_num⟩, slabBand_one_right (hz _ (by norm_num)) 0⟩
  have hn : n = 0 := by
    by_contra hn
    have hp0 := hp 0 h0mem
    have hc : IsPreconnected (SlabBand.band f) := by
      rw [hband]
      exact (isPreconnected_Icc.prod isPreconnected_Icc).image _
        (contDiff_slabBand (contDiff_const.mul contDiff_plateau)).continuous.continuousOn
    have hcb : IsClosed (bandSet (b 0)) := by
      rw [bandSet_eq_iUnion]
      exact isClosed_iUnion_of_finite fun i => (hp0.1.isCompact_band i).isClosed
    have hca : IsClosed (arcSet (a 0)) := by
      have he : arcSet (a 0) = ⋃ j, a 0 j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
        ext x
        simp only [arcSet, mem_ofPred_eq, mem_iUnion, mem_image, Prod.exists, mem_prod, mem_Icc,
          abs_le, and_assoc]
      rw [he]
      exact isClosed_iUnion_of_finite fun j =>
        ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (hp0.2.2.1 j).continuousOn).isClosed
    have hdisj : bandSet (b 0) ∩ arcSet (a 0) = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨⟨i, s, t, ht, rfl⟩, ⟨j, s', t', h0, h1, ht', he⟩⟩
      exact hp0.2.2.2.2.2.1 i j s t ht (s', t') ⟨⟨h0, h1⟩, abs_le.1 ht'⟩ he.symm
    obtain ⟨j, hj⟩ := hp0.2.2.2.2.2.2.2.2 0
    have hne : (SlabBand.band f ∩ arcSet (a 0)).Nonempty := by
      refine ⟨points 0 0, hend 0, ?_⟩
      rcases hj with hj | hj
      · exact ⟨j, 0, 0, le_rfl, zero_le_one, by simp, by simpa using hj⟩
      · exact ⟨j, 1, 0, zero_le_one, le_rfl, by simp, by simpa using hj⟩
    have hb0 : b 0 ⟨0, Nat.pos_of_ne_zero hn⟩ (0, 0) ∈ bandSet (b 0) :=
      ⟨_, 0, 0, by simp, rfl⟩
    obtain ⟨y, -, hy⟩ :=
      isPreconnected_closed_iff.1 hc (bandSet (b 0)) (arcSet (a 0)) hcb hca hL0.subset
      ⟨_, hL0 ▸ Or.inl hb0, hb0⟩ hne
    exact (eq_empty_iff_forall_notMem.1 hdisj y) hy
  subst hn
  obtain ⟨i, -⟩ | ⟨j, s₀, hs₀, p, hpc, hpq, hli⟩ := hcross
  · exact i.elim0
  -- the function on the region with the handle
  set g : E3 → E3 := invFunOn η standardHandle
  have hgη : ∀ x ∈ standardHandle, g (η x) = x := hηinj.leftInvOn_invFunOn
  have hgmem : ∀ q ∈ standardBall ∩ standardCylinder, g q ∈ standardHandle ∧ η (g q) = q :=
    fun q hq => by
      rw [hh] at hq
      exact ⟨invFunOn_mem hq, invFunOn_eq hq⟩
  have hgc : ContinuousOn g (standardBall ∩ standardCylinder) := by
    rw [hh]
    exact continuousOn_image_of_comp isCompact_standardHandle hηs.continuousOn
      (continuousOn_id.congr hgη)
  classical
  set w : E3 → ℂ := (standardBall ∩ standardCylinder).piecewise (fun q => planeCoord (g q))
    fun q => planeCoord (g (toWall q))
  obtain ⟨hwc, hwm, hwfix⟩ := toWall_spec
  have hin : EqOn w (fun q => planeCoord (g q)) (standardBall ∩ standardCylinder) :=
    piecewise_eqOn _ _ _
  have hout : EqOn w (fun q => planeCoord (g (toWall q))) pierced := fun q hq => by
    by_cases hc : q ∈ standardBall ∩ standardCylinder
    · simpa only [hwfix q ⟨hc, hq⟩] using hin hc
    · exact piecewise_eq_of_notMem _ _ _ hc
  have hw : ContinuousOn w M :=
    ((planeCoord.continuous.comp_continuousOn (hgc.comp hwc fun q hq => (hwm hq).1)).congr
      hout).union_of_isClosed ((planeCoord.continuous.comp_continuousOn hgc).congr hin)
      isClosed_piercedSlab isClosed_pillar
  have hwall : ∀ q ∈ standardBall ∩ standardCylinder ∩ pierced, planeCoord (g q) ≠ 0 := by
    intro q hq h0
    rw [planeCoord_eq_zero_iff] at h0
    rw [hA] at hq
    obtain ⟨p', ⟨hp', hp'2⟩, rfl⟩ := hq
    rw [hgη p' ⟨hp'.le, hp'2⟩] at h0
    rw [h0.1, h0.2] at hp'
    norm_num at hp'
  have hne : ∀ q ∈ pierced, w q ≠ 0 := fun q hq => by
    rw [hout hq]
    exact hwall _ (hwm hq)
  have hzero : ∀ q ∈ M, w q = 0 → q ∈ η '' standardCocore := by
    intro q hq h0
    rcases hq with hq | hq
    · exact absurd h0 (hne q hq)
    · rw [hin hq, planeCoord_eq_zero_iff] at h0
      exact ⟨g q, ⟨h0.1, h0.2, (hgmem q hq).1.2⟩, (hgmem q hq).2⟩
  -- the moving centre line
  set c : ℝ × ℝ → E3 := fun x => a x.1 j (x.2, 0)
  set F : ℝ × ℝ → ℂ := fun x => w (c x)
  have h01 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hcM : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, c x ∈ M := fun x hx =>
    ((hp x.1 hx.1).2.2.2.2.2.2.1 j (x.2, 0) ⟨hx.2, h01⟩).1
  have hcs : ContDiffOn ℝ ∞ c (univ ×ˢ Icc (0 : ℝ) 1) :=
    (contMDiffOn_iff_contDiffOn.1 (has j)).comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      fun x hx => ⟨trivial, hx.2, h01⟩
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ univ ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono (subset_univ _) subset_rfl
  have hFc : ContinuousOn F (Icc 0 1 ×ˢ Icc 0 1) := hw.comp (hcs.continuousOn.mono hsub) hcM
  have hq₀ : c (u₀, s₀) = η p := hpq.symm
  have hp₀ : p ∈ standardHandle := standardCocore_subset hpc
  have hqh : η p ∈ standardBall ∩ standardCylinder := hh ▸ mem_image_of_mem η hp₀
  have hqN : η p ∉ pierced := fun hN => hwall _ ⟨hqh, hN⟩ <| by
    rw [hgη p hp₀, planeCoord_eq_zero_iff]
    exact ⟨hpc.1, hpc.2.1⟩
  have hmem : ((u₀, s₀) : ℝ × ℝ) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := ⟨hu₀, hs₀⟩
  have hnhd : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∈ 𝓝 (u₀, s₀) :=
    prod_mem_nhds (Icc_mem_nhds hu₀.1 hu₀.2) (Icc_mem_nhds hs₀.1 hs₀.2)
  have hF0 : F (u₀, s₀) = 0 := by
    show w (c (u₀, s₀)) = 0
    rw [hq₀, hin hqh]
    show planeCoord (g (η p)) = 0
    rw [hgη p hp₀, planeCoord_eq_zero_iff]
    exact ⟨hpc.1, hpc.2.1⟩
  have huniq : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, F x = 0 → x = (u₀, s₀) := by
    intro x hx h0
    have hcoc := hzero _ (hcM x hx) h0
    have hcore : c x ∈ relCoreSet (b x.1) (a x.1) := Or.inr ⟨j, x.2, hx.2.1, hx.2.2, rfl⟩
    by_cases hu : x.1 = u₀
    · have h1 : c x = x₀ := (hone ▸ ⟨hu ▸ hcore, hcoc⟩ : c x ∈ ({x₀} : Set E3))
      have h2 : c (u₀, s₀) = x₀ :=
        (hone ▸ ⟨Or.inr ⟨j, s₀, hs₀.1.le, hs₀.2.le, rfl⟩, hq₀ ▸ mem_image_of_mem η hpc⟩ :
          c (u₀, s₀) ∈ ({x₀} : Set E3))
      have h3 := (hp u₀ (Ioo_subset_Icc_self hu₀)).2.2.2.2.1 j j (x.2, 0) ⟨hx.2, h01⟩ (s₀, 0)
        ⟨Ioo_subset_Icc_self hs₀, h01⟩
        (by simpa only [c, hu] using h1.trans h2.symm)
      exact Prod.ext hu (congrArg Prod.fst h3.2)
    · exact absurd hcoc (disjoint_left.1 (hdis x.1 hx.1 hu) hcore)
  -- its differential at the crossing
  have hcd : HasFDerivAt c (fderiv ℝ c (u₀, s₀)) (u₀, s₀) :=
    ((hcs.mono hsub).contDiffAt hnhd).differentiableAt (by simp) |>.hasFDerivAt
  set L : E3 →L[ℝ] E3 := fderivWithin ℝ η standardHandle p
  have hηd : HasFDerivWithinAt η L standardHandle p :=
    ((contMDiffOn_iff_contDiffOn.1 hηs).differentiableOn (by simp) p hp₀).hasFDerivWithinAt
  have hLi : Injective L := by
    have := hηi p hp₀
    rwa [mfderivWithin_eq_fderivWithin] at this
  let Le : E3 ≃L[ℝ] E3 :=
    (LinearEquiv.ofInjectiveEndo L.toLinearMap hLi).toContinuousLinearEquiv
  have hgd : HasFDerivWithinAt g (Le.symm : E3 →L[ℝ] E3) (standardBall ∩ standardCylinder)
      (η p) := by
    refine HasFDerivWithinAt.of_local_left_inverse (f := η) (t := standardHandle) ?_ ?_ hqh ?_
    · exact tendsto_nhdsWithin_iff.2 ⟨(hgc _ hqh).tendsto,
        eventually_mem_nhdsWithin.mono fun q hq => (hgmem q hq).1⟩
    · rw [hgη p hp₀]
      exact hηd
    · exact eventually_mem_nhdsWithin.mono fun q hq => (hgmem q hq).2
  have hev : ∀ᶠ x in 𝓝 (u₀, s₀), c x ∈ standardBall ∩ standardCylinder := by
    have h1 : ∀ᶠ x in 𝓝 (u₀, s₀), c x ∉ pierced :=
      hcd.continuousAt.preimage_mem_nhds (isClosed_piercedSlab.isOpen_compl.mem_nhds (hq₀ ▸ hqN))
    filter_upwards [h1, hnhd] with x hx1 hx2
    exact (hcM x hx2).resolve_left hx1
  have hFd : HasFDerivAt F
      ((planeCoord.comp (Le.symm : E3 →L[ℝ] E3)).comp (fderiv ℝ c (u₀, s₀))) (u₀, s₀) := by
    have h1 := (planeCoord.hasFDerivAt.comp_hasFDerivWithinAt (η p) hgd)
    have h2 : HasFDerivAt (fun x => planeCoord (g (c x)))
        ((planeCoord.comp (Le.symm : E3 →L[ℝ] E3)).comp (fderiv ℝ c (u₀, s₀))) (u₀, s₀) :=
      ((hq₀ ▸ h1).comp (u₀, s₀) hcd.hasFDerivWithinAt
        (fun x (hx : x ∈ c ⁻¹' (standardBall ∩ standardCylinder)) => hx)).hasFDerivAt hev
    exact h2.congr_of_eventuallyEq (hev.mono fun x hx => hin hx)
  have hT : Injective
      ((planeCoord.comp (Le.symm : E3 →L[ℝ] E3)).comp (fderiv ℝ c (u₀, s₀))) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    set e₂ : E3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    set v' : E3 := Le.symm (fderiv ℝ c (u₀, s₀) v)
    have hv' : planeCoord v' = 0 := hv
    rw [planeCoord_eq_zero_iff] at hv'
    have he : v' = v' 2 • e₂ := by
      ext k
      fin_cases k <;> simp [e₂, hv'.1, hv'.2]
    have hDv : fderiv ℝ c (u₀, s₀) v = v' 2 • L e₂ := by
      rw [← Le.apply_symm_apply (fderiv ℝ c (u₀, s₀) v)]
      show Le v' = _
      rw [he, map_smul]
      simp [Le, e₂]
    rw [mfderiv_eq_fderiv, mfderivWithin_eq_fderivWithin] at hli
    have hsplit : fderiv ℝ c (u₀, s₀) v =
        v.1 • fderiv ℝ c (u₀, s₀) (1, 0) + v.2 • fderiv ℝ c (u₀, s₀) (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    have hcoef := Fintype.linearIndependent_iff.1 hli ![v.1, v.2, -v' 2] <| by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, neg_smul]
      show v.1 • fderiv ℝ c (u₀, s₀) (1, 0) + v.2 • fderiv ℝ c (u₀, s₀) (0, 1) +
        -(v' 2 • L e₂) = 0
      rw [← hsplit, hDv, add_neg_cancel]
    exact Prod.ext (hcoef 0) (hcoef 1)
  -- the boundary of the square is carried into the band
  refine not_hasSqrtOn_boundary_of_simple_zero hmem hFc huniq hF0 hT hFd ?_
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul contDiff_plateau
  have hbN : SlabBand.band f ⊆ pierced := by
    obtain ⟨n', m', b', a', ⟨⟨_, -, hp'⟩, -⟩, he⟩ := hL
    rw [he]
    rintro _ (⟨i, s, t, ht, rfl⟩ | ⟨j', s, t, h0, h1, ht, rfl⟩)
    · exact interior_subset (hp'.2.1 i s t ht)
    · exact (hp'.2.2.2.2.2.2.1 j' (s, t) ⟨⟨h0, h1⟩, abs_le.1 ht⟩).1
  have hbc : ContinuousOn (fun z => w (slabBand f z)) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    hw.comp (contDiff_slabBand hf).continuous.continuousOn
      fun z hz => Or.inl (hbN (hband ▸ mem_image_of_mem _ hz))
  obtain ⟨G, hG, hG2⟩ := hasSqrtOn_Icc_prod_Icc zero_le_one (by norm_num : (-1 : ℝ) ≤ 1) hbc
    fun z hz => hne _ (hbN (hband ▸ mem_image_of_mem _ hz))
  have hbound : ∀ x ∈ squareBoundary, c x ∈ SlabBand.band f := by
    rintro ⟨u, s⟩ ⟨⟨hu, hs⟩, h⟩
    obtain ⟨i, i', hii⟩ := (hp u hu).2.2.2.2.2.2.2.1 j
    rcases h with h | h | h | h
    · obtain rfl : u = 0 := h
      exact hL0 ▸ Or.inr ⟨j, s, 0, hs.1, hs.2, by simp, rfl⟩
    · obtain rfl : u = 1 := h
      exact hL1 ▸ Or.inr ⟨j, s, 0, hs.1, hs.2, by simp, rfl⟩
    · obtain rfl : s = 0 := h
      show a u j (0, 0) ∈ _
      simpa [(hii 0 h01).1] using hend i
    · obtain rfl : s = 1 := h
      show a u j (1, 0) ∈ _
      simpa [(hii 0 h01).2] using hend i'
  refine ⟨fun x => G (slabBandInv f (c x)), hG.comp
    ((contDiff_slabBandInv hf).continuous.comp_continuousOn
      (hcs.continuousOn.mono fun x hx => hsub hx.1)) fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨z, hz, hze⟩ := hband ▸ hbound x hx
    rw [← hze, slabBandInv_slabBand]
    exact hz
  · obtain ⟨z, hz, hze⟩ := hband ▸ hbound x hx
    show G (slabBandInv f (c x)) ^ 2 = w (c x)
    rw [← hze, slabBandInv_slabBand, hG2 z hz]

end Skein.PillarSlide
