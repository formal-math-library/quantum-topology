/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.GeneralPosition
import Canon.Lemmas.Skein.SLnCut.Transverse

/-!
# The ends of a lift over the two sides of the cut

When a web transverse to the wall is cut along it, every crossing gives two ends of each lift, one
at each of the two points over it; they have the same state, and one of them is a tail and the
other a head, because near the two points the cut surface lies on the two sides of the wall.

## Main statements

* `Skein.IsCutMap.snd_ne_of_mem_lifts`: the two ends over a crossing.
* `Skein.IsCutMap.sum_ends_eq`: a sum over the ends over one side is one over the other side.
-/

open scoped Manifold ContDiff Topology
open Set Filter

universe u

noncomputable section

namespace Skein

/-- A function with a positive derivative is negative before its zero and positive after it. -/
theorem eventually_sign_of_hasDerivWithinAt {g : ℝ → ℝ} {s : Set ℝ} {t d : ℝ}
    (h : HasDerivWithinAt g d s t) (h0 : g t = 0) (hd : 0 < d) :
    (∀ᶠ r in 𝓝[s] t, t < r → 0 < g r) ∧ ∀ᶠ r in 𝓝[s] t, r < t → g r < 0 := by
  have h1 := (h.isLittleO.def (half_pos hd))
  constructor <;> filter_upwards [h1] with r hr hrt <;>
    rw [Real.norm_eq_abs, Real.norm_eq_abs, h0, smul_eq_mul, sub_zero] at hr
  · rw [abs_of_pos (sub_pos.2 hrt)] at hr
    nlinarith [(abs_le.1 hr).1, mul_pos (sub_pos.2 hrt) hd]
  · rw [abs_of_neg (sub_neg.2 hrt)] at hr
    nlinarith [(abs_le.1 hr).2, mul_pos (sub_pos.2 hrt) hd]

namespace IsCutMap

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {pr : S₀ → S} {A : Set S} {n : ℕ}
  {W : FramedWeb (𝓡∂ 2) S n} {U : FramedWeb (𝓡∂ 2) S₀ n}

/-- **The two ends over a crossing.**  In a parametrisation of a lift of a transverse web, an end
over the wall and an end at another point over the same crossing have the same state, and one is
a tail and the other a head. -/
theorem snd_ne_of_mem_lifts (hj : IsCutMap pr A) (hW : W.IsTransverse A) (hU : U ∈ W.lifts pr)
    {nC nE : ℕ} {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)}
    {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)} {s : Fin nE → Bool → Fin n}
    (hp : IsWebParam n c e) (hf : U.frames = webFrames c e) (hs : U.states = webStates e s)
    {x y : Fin nE × Bool} (hne : (endFrame e x).proj.1 ≠ (endFrame e y).proj.1)
    (hxy : Prod.map pr id (endFrame e x).proj = Prod.map pr id (endFrame e y).proj)
    (hx : pr (endFrame e x).proj.1 ∈ A) :
    s x.1 x.2 = s y.1 y.2 ∧ x.2 ≠ y.2 := by
  classical
  obtain ⟨mC, mE, cW, eW, sW, hpW, hfW, -, -, hT⟩ := hW
  have hpr1 : pr (endFrame e x).proj.1 = pr (endFrame e y).proj.1 := congrArg Prod.fst hxy
  have hxb : (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary S₀ := (hj.mem_boundary_iff _).2 (Or.inr hx)
  have hyb : (endFrame e y).proj.1 ∈ (𝓡∂ 2).boundary S₀ :=
    (hj.mem_boundary_iff _).2 (Or.inr (hpr1 ▸ hx))
  constructor
  · have h1 : (endFrame e x).proj ∈ U.states (s x.1 x.2) := by
      rw [hs]; exact ⟨hxb, x, rfl, rfl⟩
    have h2 := (hU.2.2.2 (s x.1 x.2) (endFrame e x).proj.1 (endFrame e y).proj.1
      (endFrame e x).proj.2 hpr1).1 h1
    rw [show (endFrame e x).proj.2 = (endFrame e y).proj.2 from (congrArg Prod.snd hxy :)] at h2
    rw [hs] at h2
    obtain ⟨-, z, hz, hzs⟩ := h2
    obtain rfl : z = y := hp.2.2.2.2.2.2.1 z y (by rw [hz]; exact hyb) hyb (by rw [hz]) (by rw [hz])
    exact hzs.symm
  intro hbool
  have hend : ∀ z, (endFrame eW z).proj ≠ Prod.map pr id (endFrame e x).proj := fun z hz =>
    hT.end_notMem z (by rw [hz]; exact hx)
  obtain ⟨v, f, hrep, hvc, hve⟩ := SLnCut.exists_velocity_framing hpW hend
    ((FramedWeb.mem_carrier_iff_of_frames_eq hfW).1
      ((hj.mem_carrier_of_mem_lifts hU).1 (FramedWeb.endFrame_mem_carrier hf x)))
  -- a curve of the web through the crossing, with transverse velocity
  obtain ⟨F, D, t, hD, hFc, hFp, hFv, O, hO, φ, hφ, hAO, d, hd0, hd⟩ : ∃ F D t, D ∈ 𝓝 t ∧
      IsFramedCurve F D ∧
      (F t).proj = Prod.map pr id (endFrame e x).proj ∧
      @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (curveVelocity F D t) v ∧
      IsTransverseAtB (𝓡∂ 2) A (fun r => (F r).proj.1) t := by
    rcases hrep with ⟨i, t, h1, h2, -⟩ | ⟨j, t, ht, h1, h2, -⟩
    · exact ⟨cW i, univ, t, univ_mem, (hpW.1 i).1, h1, h2,
        (hT.circle i t (by rw [h1]; exact hx)).1⟩
    · exact ⟨eW j, Icc 0 1, t, Icc_mem_nhds ht.1 ht.2, (hpW.2.1 j).1, h1, h2,
        (hT.edge j t ht (by rw [h1]; exact hx)).1⟩
  have hFt : (F t).proj.1 = pr (endFrame e x).proj.1 := congrArg Prod.fst hFp
  -- orient the equation of the wall so that it increases along the curve
  obtain ⟨φ, hφ, hAO, d, hd0, hd⟩ : ∃ φ' : S → ℝ, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ) ∞ φ' O ∧
      A ∩ O = {z ∈ O | φ' z = 0} ∧ ∃ d, 0 < d ∧
        HasDerivAt (φ' ∘ fun r => (F r).proj.1) d t := by
    rcases lt_or_gt_of_ne hd0 with h | h
    · refine ⟨fun z => -φ z, hφ.neg, ?_, -d, neg_pos.2 h, hd.neg⟩
      rw [hAO]
      exact Set.ext fun z => and_congr_right fun _ => neg_eq_zero.symm
    · exact ⟨φ, hφ, hAO, d, h, hd⟩
  have hO' : O ∈ 𝓝 (pr (endFrame e x).proj.1) := hFt ▸ hO
  have hφd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ) φ (pr (endFrame e x).proj.1) :=
    (hφ.contMDiffAt hO').mdifferentiableAt (by simp)
  have hφ0 : φ (pr (endFrame e x).proj.1) = 0 :=
    ((Set.ext_iff.1 hAO _).1 ⟨hx, mem_of_mem_nhds hO'⟩).2
  have hdv : (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ) φ (pr (endFrame e x).proj.1) v.1) = d := by
    have h := hasDerivAt_comp_velocity hD (hFt ▸ hφd) hFc.1
    rw [hFv] at h
    rw [← hFt]
    exact h.unique hd
  -- near an end over the crossing the sign is given by the direction
  have hsign : ∀ z : Fin nE × Bool,
      Prod.map pr id (endFrame e z).proj = Prod.map pr id (endFrame e x).proj →
      ∀ᶠ r in 𝓝[Ioo 0 1] endTime z.2,
        bif z.2 then φ (pr (e z.1 r).proj.1) < 0 else 0 < φ (pr (e z.1 r).proj.1) := by
    intro z hz
    have ht : endTime z.2 ∈ Icc (0 : ℝ) 1 := endTime_mem_Icc z.2
    let ve : EuclideanSpace ℝ (Fin 2) × ℝ := curveVelocity (e z.1) (Icc 0 1) (endTime z.2)
    let we : EuclideanSpace ℝ (Fin 2) × ℝ := (endFrame e z).2
    have hm : (⟨(endFrame e z).proj, ve, we⟩ :
        TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)) ∈ webFrames c e :=
      Or.inr (mem_iUnion.2 ⟨z.1, endTime z.2, ht, 1, 1, 0, one_pos, one_pos,
        tangentPair_ext rfl (one_smul ℝ ve).symm
          (show we = (1 : ℝ) • we + (0 : ℝ) • ve by simp)⟩)
    rw [← hf, hU.1, mem_preimage, hfW] at hm
    have hdir : ∃ a : ℝ, 0 < a ∧
        @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
          ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map pr (id : ℝ → ℝ)) (endFrame e z).proj ve) (a • v) := by
      rcases hm with hm | hm <;> obtain ⟨i, t', ht', a, b, g, ha, -, he⟩ := mem_iUnion.1 hm
      · exact ⟨a, ha, (congrArg (fun w : TangentPair _ _ =>
          (show EuclideanSpace ℝ (Fin 2) × ℝ from w.2.1)) he :).trans
            (congrArg (a • ·) (hvc i t' ((congrArg Sigma.fst he).symm.trans hz)).1)⟩
      · exact ⟨a, ha, (congrArg (fun w : TangentPair _ _ =>
          (show EuclideanSpace ℝ (Fin 2) × ℝ from w.2.1)) he :).trans
            (congrArg (a • ·) (hve i t' ht' ((congrArg Sigma.fst he).symm.trans hz)).1)⟩
    obtain ⟨a, ha, hav⟩ := hdir
    have hz1 : pr (endFrame e z).proj.1 = pr (endFrame e x).proj.1 := congrArg Prod.fst hz
    have hpd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) pr (endFrame e z).proj.1 :=
      hj.contMDiff.mdifferentiableAt (by simp)
    have hφz : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ) φ (pr (endFrame e z).proj.1) := hz1 ▸ hφd
    have hed : MDifferentiableWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (fun r => (e z.1 r).proj) (Icc 0 1) (endTime z.2) :=
      ((hp.2.1 z.1).1.1 _ ht).mdifferentiableWithinAt (by simp)
    have h1 := ((hφz.comp _ hpd).hasMFDerivAt.comp _
      (hasMFDerivAt_fst (endFrame e z).proj)).comp_hasMFDerivWithinAt (endTime z.2)
        hed.hasMFDerivWithinAt
    have h2 : ∀ L : ℝ →L[ℝ] ℝ, HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (((φ ∘ pr) ∘ Prod.fst) ∘ fun r => (e z.1 r).proj) (Icc 0 1) (endTime z.2) L →
        HasDerivWithinAt (fun r => φ (pr (e z.1 r).proj.1)) (L 1) (Icc 0 1) (endTime z.2) :=
      fun L hL => by
        have h4 : HasFDerivWithinAt (fun r => φ (pr (e z.1 r).proj.1)) L (Icc 0 1)
            (endTime z.2) := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 hL
        exact h4.hasDerivWithinAt
    have h3 : HasDerivWithinAt (fun r => φ (pr (e z.1 r).proj.1)) (a * d) (Icc 0 1)
        (endTime z.2) := by
      refine (h2 _ h1).congr_deriv ?_
      have h5 : @Eq (EuclideanSpace ℝ (Fin 2)) (mfderiv (𝓡∂ 2) (𝓡∂ 2) pr
          (endFrame e z).proj.1 ve.1) (a • v.1) := by
        have h6 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) × ℝ => w.1) hav
        rw [mfderiv_prodMap hpd mdifferentiableAt_id] at h6
        exact h6
      show (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ) (φ ∘ pr) (endFrame e z).proj.1 ve.1) = a * d
      rw [mfderiv_comp _ hφz hpd, ← hdv]
      show (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ) φ (pr (endFrame e z).proj.1)
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) pr (endFrame e z).proj.1 ve.1)) = _
      rw [hz1]
      let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
        mfderiv (𝓡∂ 2) 𝓘(ℝ) φ (pr (endFrame e x).proj.1)
      show L (mfderiv (𝓡∂ 2) (𝓡∂ 2) pr (endFrame e z).proj.1 ve.1) = a * L v.1
      exact (congrArg L h5).trans ((map_smul L a v.1).trans (smul_eq_mul a (L v.1)))
    obtain ⟨hpos, hneg⟩ := eventually_sign_of_hasDerivWithinAt h3
      (show φ (pr (endFrame e z).proj.1) = 0 by rw [hz1]; exact hφ0) (mul_pos ha hd0)
    have hle : 𝓝[Ioo (0 : ℝ) 1] endTime z.2 ≤ 𝓝[Icc 0 1] endTime z.2 :=
      nhdsWithin_mono _ Ioo_subset_Icc_self
    obtain ⟨j, b⟩ := z
    cases b
    · filter_upwards [hpos.filter_mono hle, self_mem_nhdsWithin] with r hr hr' using hr hr'.1
    · filter_upwards [hneg.filter_mono hle, self_mem_nhdsWithin] with r hr hr' using hr hr'.2
  -- the signs near the two points
  have hside : ∀ z : Fin nE × Bool,
      Prod.map pr id (endFrame e z).proj = Prod.map pr id (endFrame e x).proj →
      ∃ V ∈ 𝓝 (endFrame e z).proj.1, ∀ w ∈ V, w ∉ (𝓡∂ 2).boundary S₀ →
        bif z.2 then ¬ 0 < φ (pr w) else ¬ φ (pr w) < 0 := by
    intro z hz
    have hz1 : pr (endFrame e z).proj.1 = pr (endFrame e x).proj.1 := congrArg Prod.fst hz
    obtain ⟨V, hV, hVs⟩ := hj.exists_nhds_forall_not_pos_neg (endFrame e z).proj.1
      (hz1 ▸ hO') hφ.continuousOn hAO
    have : (𝓝[Ioo (0 : ℝ) 1] endTime z.2).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1
        (by rw [closure_Ioo zero_ne_one]; exact endTime_mem_Icc z.2)
    have hcont : ContinuousWithinAt (fun r => (e z.1 r).proj.1) (Ioo 0 1) (endTime z.2) :=
      (continuous_fst.continuousAt.comp_continuousWithinAt
        ((hp.2.1 z.1).1.1.continuousOn _ (endTime_mem_Icc z.2))).mono Ioo_subset_Icc_self
    obtain ⟨r, hr, hrV, hr'⟩ :=
      ((hsign z hz).and ((hcont.eventually_mem hV).and self_mem_nhdsWithin)).exists
    have hrb : (e z.1 r).proj.1 ∉ (𝓡∂ 2).boundary S₀ := by
      rw [← (𝓡∂ 2).compl_interior, mem_compl_iff, not_not]
      exact (hp.2.1 z.1).2 r hr'
    refine ⟨V, hV, fun w hw hwb => ?_⟩
    obtain ⟨j, b⟩ := z
    cases b
    · exact fun hwn => hVs _ hrV w hw hrb hwb hr hwn
    · exact fun hwp => hVs w hw _ hrV hwb hrb hwp hr
  obtain ⟨V, hV, hVs⟩ := hside x rfl
  obtain ⟨V', hV', hVs'⟩ := hside y hxy.symm
  rw [← hbool] at hVs'
  -- the points over a neighbourhood of the crossing are near the two ends
  have hfib : pr ⁻¹' {pr (endFrame e x).proj.1} ⊆ interior V ∪ interior V' := by
    intro w hw
    rcases hj.fibre_le_two w (endFrame e x).proj.1 (endFrame e y).proj.1 hw hpr1 with h | h | h
    · exact Or.inl (h ▸ mem_interior_iff_mem_nhds.2 hV)
    · exact absurd h hne
    · exact Or.inr (h ▸ mem_interior_iff_mem_nhds.2 hV')
  have hN : (pr '' (interior V ∪ interior V')ᶜ)ᶜ ∈ 𝓝 (pr (endFrame e x).proj.1) :=
    ((hj.isClosedMap _ (isOpen_interior.union isOpen_interior).isClosed_compl).isOpen_compl
      ).mem_nhds fun ⟨w, hw, hwe⟩ => hw (hfib hwe)
  have hFcont : ContinuousAt (fun r => (F r).proj.1) t :=
    continuous_fst.continuousAt.comp
      ((hFc.1.continuousOn _ (mem_of_mem_nhds hD)).continuousAt hD)
  have hsg := eventually_sign_of_hasDerivWithinAt (s := univ) hd.hasDerivWithinAt
    (show φ (F t).proj.1 = 0 by rw [hFt]; exact hφ0) hd0
  simp only [nhdsWithin_univ, Function.comp_apply] at hsg
  have hnear : ∀ᶠ r in 𝓝 t, (F r).proj.1 ∈ O ∧
      (F r).proj.1 ∈ (pr '' (interior V ∪ interior V')ᶜ)ᶜ ∧ (F r).proj.1 ∈ (𝓡∂ 2).interior S := by
    refine (hFcont.eventually_mem hO).and ((hFcont.eventually_mem ?_).and
      (hFcont.eventually_mem
        (((𝓡∂ 2).isOpen_interior (M := S) (n := ∞) (by simp)).mem_nhds ?_)))
    · rw [hFt]; exact hN
    · rw [hFt, ← (𝓡∂ 2).compl_boundary]
      exact fun hb => disjoint_left.1 hj.disjoint_wall_boundary hx hb
  have hsolve : ∀ r, ((F r).proj.1 ∈ O ∧
      (F r).proj.1 ∈ (pr '' (interior V ∪ interior V')ᶜ)ᶜ ∧ (F r).proj.1 ∈ (𝓡∂ 2).interior S) →
      φ (F r).proj.1 ≠ 0 →
      ∃ w, (w ∈ V ∨ w ∈ V') ∧ w ∉ (𝓡∂ 2).boundary S₀ ∧ pr w = (F r).proj.1 := by
    rintro r ⟨hrO, hrN, hri⟩ hne0
    obtain ⟨w, hw⟩ := hj.surjective (F r).proj.1
    refine ⟨w, ?_, ?_, hw⟩
    · by_contra hcon
      exact hrN ⟨w, fun hwV => hcon (hwV.imp (fun h => interior_subset h)
        fun h => interior_subset h), hw⟩
    · intro hwb
      rcases (hj.mem_boundary_iff w).1 hwb with hb | hA
      · rw [hw] at hb
        exact disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := S)) hri hb
      · rw [hw] at hA
        exact hne0 ((Set.ext_iff.1 hAO _).1 ⟨hA, hrO⟩).2
  cases hxb2 : x.2 <;> rw [hxb2] at hVs hVs'
  · -- two tails: there are no negative values
    obtain ⟨r, ⟨hr, hnr⟩, hrt⟩ := (((hsg.2.and hnear).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio t))).exists
    obtain ⟨w, hwV, hwb, hw⟩ := hsolve r hnr (hr hrt).ne
    rcases hwV with hwV | hwV
    · exact hVs w hwV hwb (hw ▸ hr hrt)
    · exact hVs' w hwV hwb (hw ▸ hr hrt)
  · -- two heads: there are no positive values
    obtain ⟨r, ⟨hr, hnr⟩, hrt⟩ := (((hsg.1.and hnear).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi t))).exists
    obtain ⟨w, hwV, hwb, hw⟩ := hsolve r hnr (hr hrt).ne'
    rcases hwV with hwV | hwV
    · exact hVs w hwV hwb (hw ▸ hr hrt)
    · exact hVs' w hwV hwb (hw ▸ hr hrt)

open Classical in
/-- **Exchange of the two sides.**  Let the wall have the two injective preimages `a` and `b`.
A sum over the ends of a lift over `a`, of a term given by state and direction, is the sum over
the ends over `b` of the term at the opposite direction. -/
theorem sum_ends_eq (hj : IsCutMap pr A) (hW : W.IsTransverse A) (hU : U ∈ W.lifts pr)
    {nC nE : ℕ} {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)}
    {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)} {s : Fin nE → Bool → Fin n}
    (hp : IsWebParam n c e) (hf : U.frames = webFrames c e) (hs : U.states = webStates e s)
    {a b : Set S₀} (hab : Disjoint a b) (ha : pr '' a = A) (hb : pr '' b = A) (hia : InjOn pr a)
    (hib : InjOn pr b) {M : Type*} [AddCommMonoid M] (G : Fin n → Bool → M) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin nE × Bool => (endFrame e x).proj.1 ∈ a),
        G (s x.1 x.2) x.2 =
      ∑ x ∈ Finset.univ.filter (fun x : Fin nE × Bool => (endFrame e x).proj.1 ∈ b),
        G (s x.1 x.2) !x.2 := by
  have hex : ∀ {a b : Set S₀}, pr '' a = A → pr '' b = A → ∀ x : Fin nE × Bool,
      (endFrame e x).proj.1 ∈ a → ∃ y : Fin nE × Bool, (endFrame e y).proj.1 ∈ b ∧
        Prod.map pr id (endFrame e y).proj = Prod.map pr id (endFrame e x).proj := by
    intro a b ha hb x hx
    have hxA : pr (endFrame e x).proj.1 ∈ A := ha ▸ mem_image_of_mem pr hx
    obtain ⟨p, hp', hpe⟩ := hb.symm ▸ hxA
    have hpc : (p, (endFrame e x).proj.2) ∈ U.carrier := by
      rw [hj.mem_carrier_of_mem_lifts hU]
      have hxc := (hj.mem_carrier_of_mem_lifts hU).1 (FramedWeb.endFrame_mem_carrier hf x)
      simpa [Prod.map, hpe] using hxc
    obtain ⟨y, hy⟩ := FramedWeb.exists_endFrame_eq hp hf hpc
      ((hj.mem_boundary_iff p).2 (Or.inr (hpe ▸ hxA)))
    exact ⟨y, by rw [hy]; exact hp', by rw [hy]; exact Prod.ext hpe rfl⟩
  have hend : ∀ {a : Set S₀}, pr '' a = A → InjOn pr a → ∀ {x y : Fin nE × Bool},
      (endFrame e x).proj.1 ∈ a → (endFrame e y).proj.1 ∈ a →
      Prod.map pr id (endFrame e x).proj = Prod.map pr id (endFrame e y).proj → x = y := by
    intro a ha hia x y hx hy hxy
    have h1 : (endFrame e x).proj.1 = (endFrame e y).proj.1 := hia hx hy (congrArg Prod.fst hxy)
    have hbd : ∀ {z : S₀}, z ∈ a → z ∈ (𝓡∂ 2).boundary S₀ := fun hz =>
      (hj.mem_boundary_iff _).2 (Or.inr (ha ▸ mem_image_of_mem pr hz))
    exact hp.2.2.2.2.2.2.1 x y (hbd hx) (hbd hy) (by rw [h1]) (congrArg Prod.snd hxy :)
  refine Finset.sum_bij (fun x hx => (hex ha hb x (Finset.mem_filter.1 hx).2).choose)
    (fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (hex ha hb x (Finset.mem_filter.1 hx).2).choose_spec.1⟩)
    (fun x hx x' hx' he => hend ha hia (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hx').2 ?_)
    (fun y hy => ?_) fun x hx => ?_
  · rw [← (hex ha hb x (Finset.mem_filter.1 hx).2).choose_spec.2,
      ← (hex ha hb x' (Finset.mem_filter.1 hx').2).choose_spec.2]
    exact congrArg (fun z => Prod.map pr id (endFrame e z).proj) he
  · obtain ⟨x, hx, hxe⟩ := hex hb ha y (Finset.mem_filter.1 hy).2
    refine ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, ?_⟩
    exact hend hb hib (hex ha hb x hx).choose_spec.1 (Finset.mem_filter.1 hy).2
      ((hex ha hb x hx).choose_spec.2.trans hxe)
  · have hx' := (Finset.mem_filter.1 hx).2
    obtain ⟨hy, hye⟩ := (hex ha hb x hx').choose_spec
    obtain ⟨h1, h2⟩ := hj.snd_ne_of_mem_lifts hW hU hp hf hs
      (fun he => disjoint_left.1 hab hx' (by rw [he]; exact hy)) hye.symm
      (ha ▸ mem_image_of_mem pr hx')
    rw [← h1, Bool.eq_not_of_ne h2]

end IsCutMap

end Skein
