/-
The rest of a propagator with readings near the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.AbsoluteReading
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.HalfReadingSums
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.RestExtension

/-!
# The rest of a propagator with readings near the seam

Let a propagator have, continued to the seam, readings of less than half the orders near it.  The
charge and the image at the absolute heights have such readings too, so the rest, their sum off the
diagonal, has them; it is regular along the seam.  It vanishes on the parts of the boundary if the
propagator and the charge do.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.exists_rest`: the rest.
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.vanishesOnParts_rest`: on the boundary.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {n N : ℕ} {P : PolarisedManifold (n + 1)} {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N}
  {es : P.M → EuclideanSpace ℝ (Fin N)} {ν : EuclideanSpace ℝ (Fin N)} {χ ψ : P.M × P.M → ℝ}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) S]
  [IsManifold (𝓡 (n + 1)) ∞ S] [CompactSpace S] {seam : S → P.M} {V : Set P.M}
  {B : S × ℝ → P.M} {p : P.M → S} {t : P.M → ℝ} {δ : ℝ} {η E : P.PairForm (n + 1)}
  {C T : P.PairForm (n + 2)} (hC : IsSeamCollar (k := n + 1) seam V B p t δ)

omit [IsManifold (𝓡 (n + 1)) ∞ S] [CompactSpace S] in
include hC in
/-- A point of height zero in the collar is on the seam. -/
theorem IsSeamCollar.mem_range_of_height_eq_zero {x : P.M} (hx : x ∈ V) (h0 : t x = 0) :
    x ∈ range seam :=
  ⟨p x, (hC.param_zero (p x)).symm.trans (h0 ▸ (hC.param_inverse x hx).2)⟩

omit [IsManifold (𝓡 (n + 1)) ∞ S] in
include hC in
/-- The seam is closed. -/
theorem IsSeamCollar.isClosed_range : IsClosed (range seam) := by
  have hsub : range seam = (fun s => B (s, 0)) '' univ := by
    rw [image_univ]
    exact congrArg range (funext fun s => (hC.param_zero s).symm)
  rw [hsub]
  exact (isCompact_univ.image_of_continuousOn (hC.contMDiffOn_param.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn
    fun s _ => ⟨trivial, by linarith [hC.pos], hC.pos⟩)).isClosed

variable (hfr : IsSeamFrame A es t ν V) (hes : ∀ s, es (seam s) = A.e (seam s))
  (hχ : ContMDiff ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) 𝓘(ℝ) ∞ χ)
  (hχV : tsupport χ ⊆ V ×ˢ V)
  (hsep : ∀ q ∈ tsupport χ, q.1 ≠ q.2 →
    A.proj q.2 (A.e q.1 - A.e q.2) ≠ 0 ∧ A.proj q.1 (A.e q.2 - A.e q.1) ≠ 0)

omit [IsManifold (𝓡 (n + 1)) ∞ S] [CompactSpace S] in
include hC hes hsep in
/-- **The image is smooth at two points of the seam with heights zero**, unless they coincide. -/
theorem IsSeamCollar.mem_nonNormalHeights_seam {s s' : S} (hne : s ≠ s')
    (hs : (seam s, seam s') ∈ tsupport χ) :
    ((seam s, seam s'), ((0 : ℝ), (0 : ℝ))) ∈ nonNormalHeights A es ν := by
  have hne' : seam s ≠ seam s' := fun h =>
    hne (by rw [← (hC.retraction_height_seam s).1, h, (hC.retraction_height_seam s').1])
  simpa [nonNormalHeights, heightDifference, hes] using hsep _ hs hne'

omit [IsManifold (𝓡 (n + 1)) ∞ S] [CompactSpace S] in
include hC hfr hes hχV hsep in
/-- **At the absolute heights every pair is in the domain of the image.** -/
theorem IsSeamCollar.mem_imageDomain_absHeights
    (hχ1 : ∀ x ∈ range seam, ∀ᶠ y in 𝓝 (x, x), χ y = 1) (x : P.M × P.M) :
    (x, (|t x.1|, |t x.2|)) ∈ imageDomain A es ν χ := by
  by_cases hx : x ∈ tsupport χ
  swap
  · exact Or.inl hx
  rcases ne_or_eq (|t x.1| + |t x.2|) 0 with h | h
  · exact Or.inr (Or.inr (hfr.mem_nonNormalHeights (hχV hx) h))
  obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _)).1 h
  obtain ⟨s, hs⟩ := hC.mem_range_of_height_eq_zero (hχV hx).1 (abs_eq_zero.1 h₁)
  obtain ⟨s', hs'⟩ := hC.mem_range_of_height_eq_zero (hχV hx).2 (abs_eq_zero.1 h₂)
  obtain rfl : x = (seam s, seam s') := Prod.ext hs.symm hs'.symm
  rcases eq_or_ne s s' with rfl | hne
  · exact Or.inr (Or.inl (hχ1 _ (mem_range_self s)))
  · rw [show (|t (seam s, seam s').1|, |t (seam s, seam s').2|) = ((0 : ℝ), (0 : ℝ)) from
      Prod.ext h₁ h₂]
    exact Or.inr (Or.inr (hC.mem_nonNormalHeights_seam hes hsep hne hx))

variable (hψ : ContMDiff ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) 𝓘(ℝ) ∞ ψ)
  (hψZ : ∀ x : P.M × P.M, x.1 ∈ range seam ∨ x.2 ∈ range seam → ∀ᶠ y in 𝓝 x, ψ y = 0)
  (hsum : ∀ x : P.M, ∀ᶠ y in 𝓝 (x, x), χ y + ψ y = 1)
  {U : Set P.M} (hU : IsOpen U) (hUb : ∀ y, (𝓡∂ (n + 2)).IsBoundaryPoint y → y ∈ U)
  (hχψ : ∀ a ∈ U, ∀ b ∈ V, χ (a, b) = 0 ∧ χ (b, a) = 0 ∧ ψ (a, b) = 0 ∧ ψ (b, a) = 0)
  (hη : IsSmoothOnTwoPointsIn P ((range seam)ᶜ ×ˢ (range seam)ᶜ) η)
  (hgerm : ∀ x, x ∉ range seam → (x, x) ∈ tsupport χ →
    ∃ (O : Set (P.M × P.M)) (D : P.PairForm (n + 1)), IsOpen O ∧ (x, x) ∈ O ∧
      Manifold.IsSmoothFormOn ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) O D ∧
      ∀ q ∈ O, q.1 ≠ q.2 → η q = meanPullback A A.e A.e q + D q)
  (hE : ∀ x ∈ (range seam)ᶜ ×ˢ (range seam)ᶜ, E x = η x)
  (hER : HasHalfReadings seam p t E C)
  (hCs : Manifold.IsSmoothFormOn ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
    ((range seam)ᶜ ×ˢ (range seam)ᶜ) C)
  (hdη : ∀ x ∈ (range seam)ᶜ ×ˢ (range seam)ᶜ, x.1 ≠ x.2 →
    Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) η x = C x)
  (hT : Manifold.IsSmoothForm ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) T)
  (hTd : ∀ x, x.1 ≠ x.2 →
    Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (chargePart A χ ψ η) x = T x)
  (hTV : ∀ a ∈ U, ∀ b ∈ V, T (a, b) = 0 ∧ T (b, a) = 0)

include hC hfr hes hχ hχV hsep hψ hψZ hsum hU hUb hχψ hη hgerm hE hER hCs hdη hT hTd hTV in
/-- **The rest of a propagator with readings near the seam**: off the diagonal, and at the seam, it
is the propagator less the charge plus the image at the absolute heights; it has readings of less
than half the orders, is regular along the seam and has the differential of the rest. -/
theorem IsSeamCollar.exists_rest :
    ∃ R : P.PairForm (n + 1),
      (∀ x, x.1 ≠ x.2 ∨ x.1 ∈ range seam →
        R x = E x - chargePart A χ ψ η x + absolutePullback t (imageHeightForm A es ν χ) x) ∧
      HasHalfReadings seam p t R (restDifferential t C T (imageDifferential A es ν χ)) ∧
      IsSeamRegular seam t R (restDifferential t C T (imageDifferential A es ν χ)) := by
  obtain ⟨-, hGs, -, hG0, -, hGd⟩ := hfr.imageDifferential_properties hχ hχV
  obtain ⟨hO, hHs, hHd⟩ := hfr.isSmoothFormOn_imageHeightForm hχ
  have hZ := hC.isClosed_range
  obtain ⟨R, hR, hRs, hRd⟩ := exists_restExtension hfr hZ
    (fun x hx => hC.mem_range_of_height_eq_zero hx) hχV hχ hsep hψ hψZ hsum hgerm hη hE hCs hdη hT
    hTd hGs hGd hG0
  refine ⟨R, hR, ?_⟩
  suffices hr : HasHalfReadings seam p t R (restDifferential t C T (imageDifferential A es ν χ))
    from ⟨hr, hr.isSeamRegular hRs hRd⟩
  have hne : IsOpen {q : P.M × P.M | q.1 ≠ q.2} := isOpen_ne_fun continuous_fst continuous_snd
  have hcs : Manifold.IsSmoothFormOn ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
      {q : P.M × P.M | q.1 ≠ q.2} (chargePart A χ ψ η) := fun q hq =>
    (isSmoothOnTwoPoints_chargePart hZ hχ hsep hψ hψZ hη).contDiffWithinAt q hq
  have hcd : ∀ q ∈ {q : P.M × P.M | q.1 ≠ q.2},
      Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (chargePart A χ ψ η) q = T q :=
    fun q hq => hTd q hq
  have hd' : ∀ z ∈ Prod.fst ⁻¹' (tsupport χ)ᶜ ∪ nonNormalHeights A es ν,
      Manifold.extDeriv (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ))
        (imageHeightForm A es ν χ) z = imageDifferential A es ν χ z := fun z hz =>
    (hHd z hz).symm
  -- away from the support of the cut-off the image is absent
  have hzero : ∀ x : P.M × P.M, x ∉ tsupport χ → ∀ᶠ z in 𝓝 x, ∀ a,
      imageHeightForm A es ν χ (z, a) = 0 ∧ imageDifferential A es ν χ (z, a) = 0 := fun x hx => by
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with z hz a
    exact ⟨by rw [imageHeightForm, image_eq_zero_of_notMem_tsupport hz, zero_smul],
      hG0 (z, a) hz⟩
  -- at a point of the boundary and one in the collar the charge is absent
  have hzero' : ∀ x : P.M × P.M, x.1 ∈ U ∧ x.2 ∈ V ∨ x.1 ∈ V ∧ x.2 ∈ U →
      ∀ᶠ z in 𝓝 x, chargePart A χ ψ η z = 0 ∧ T z = 0 := fun x hx => by
    filter_upwards [((hU.prod hC.isOpen).union (hC.isOpen.prod hU)).mem_nhds hx] with z hz
    obtain ⟨⟨e₁, e₂⟩, e₃⟩ : (χ z = 0 ∧ ψ z = 0) ∧ T z = 0 := by
      rcases hz with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact ⟨⟨(hχψ _ ha _ hb).1, (hχψ _ ha _ hb).2.2.1⟩, (hTV _ ha _ hb).1⟩
      · exact ⟨⟨(hχψ _ ha _ hb).2.1, (hχψ _ ha _ hb).2.2.2⟩, (hTV _ ha _ hb).2⟩
    refine ⟨?_, e₃⟩
    rw [chargePart]
    split_ifs
    · rfl
    · rw [e₁, e₂, zero_smul, zero_smul, add_zero]
  -- near a pair of distinct points the rest is the sum
  have key : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {Y : Type} {foot : P.M × P.M → Y}
      {h : ι → P.M × P.M → ℝ} {x₀ : P.M × P.M}, x₀.1 ≠ x₀.2 →
      (∀ i, ContMDiff ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) 𝓘(ℝ) ∞ (h i)) →
      IsHalfReading ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) foot E C x₀ h →
      IsHalfReading ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) foot (chargePart A χ ψ η) T x₀ h →
      IsHalfReading ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) foot
        (absolutePullback t (imageHeightForm A es ν χ))
        (absolutePullback t (imageDifferential A es ν χ)) x₀ h →
      IsHalfReading ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) foot R
        (restDifferential t C T (imageDifferential A es ν χ)) x₀ h :=
    fun {ι} _ _ {Y foot h x₀} hx₀ hh r₁ r₂ r₃ => by
    refine ((r₁.add hh (r₂.const_smul (-1))).add hh r₃).congr ?_ (Eventually.of_forall fun y => ?_)
    · filter_upwards [hne.mem_nhds hx₀] with y hy
      rw [hR y (Or.inl hy)]
      simp [sub_eq_add_neg]
    · simp [restDifferential, sub_eq_add_neg]
  have ht := hC.contMDiff_height
  have ht' : ∀ i : Fin 2, ContMDiff ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) 𝓘(ℝ) ∞
      ((![fun x => t x.1, fun x => t x.2] : Fin 2 → P.M × P.M → ℝ) i) := fun i => by
    fin_cases i
    exacts [ht.comp contMDiff_fst, ht.comp contMDiff_snd]
  have hsU : ∀ s, seam s ∈ V := fun s => hC.range_subset (mem_range_self s)
  refine ⟨fun s s' hss => ?_, fun s y hy => ?_, fun x s hx => ?_⟩
  · have hne' : seam s ≠ seam s' := fun h =>
      hss (by rw [← (hC.retraction_height_seam s).1, h, (hC.retraction_height_seam s').1])
    exact key hne' ht' (hER.both s s' hss)
      (hC.isHalfReading_both_of_isSmoothFormOn hne hcs hcd s s' hne')
      (hC.isHalfReading_absolutePullback_both hO hHs hd' s s'
        ((em ((seam s, seam s') ∈ tsupport χ)).symm.imp id
          (hC.mem_nonNormalHeights_seam hes hsep hss)))
  · have hsy : seam s ≠ y := fun h => hy ⟨s, h⟩
    refine key hsy (fun _ => ht.comp contMDiff_fst) (hER.fst s y hy)
      (hC.isHalfReading_fst_of_isSmoothFormOn hne hcs hcd s y ?_)
      (hC.isHalfReading_absolutePullback_fst hO hHs hd' s y ?_)
    · by_cases hyi : (𝓡∂ (n + 2)).IsInteriorPoint y
      · exact Or.inl ⟨hyi, hsy⟩
      · exact Or.inr (hzero' _ (Or.inr ⟨hsU s,
          hUb y (((𝓡∂ (n + 2)).isBoundaryPoint_iff_not_isInteriorPoint y).2 hyi)⟩))
    · by_cases hys : (seam s, y) ∈ tsupport χ
      · have hyV : y ∈ V := (hχV hys).2
        have ht0 : t y ≠ 0 := fun h => hy (hC.mem_range_of_height_eq_zero hyV h)
        exact Or.inl ⟨hC.isInteriorPoint y hyV, ht0, Or.inr (hfr.mem_nonNormalHeights (hχV hys)
          (by simpa using ht0))⟩
      · exact Or.inr (hzero _ hys)
  · have hxs : x ≠ seam s := fun h => hx ⟨s, h.symm⟩
    refine key hxs (fun _ => ht.comp contMDiff_snd) (hER.snd x s hx)
      (hC.isHalfReading_snd_of_isSmoothFormOn hne hcs hcd x s ?_)
      (hC.isHalfReading_absolutePullback_snd hO hHs hd' x s ?_)
    · by_cases hxi : (𝓡∂ (n + 2)).IsInteriorPoint x
      · exact Or.inl ⟨hxi, hxs⟩
      · exact Or.inr (hzero' _ (Or.inl
          ⟨hUb x (((𝓡∂ (n + 2)).isBoundaryPoint_iff_not_isInteriorPoint x).2 hxi), hsU s⟩))
    · by_cases hxs' : (x, seam s) ∈ tsupport χ
      · have hxV : x ∈ V := (hχV hxs').1
        have ht0 : t x ≠ 0 := fun h => hx (hC.mem_range_of_height_eq_zero hxV h)
        exact Or.inl ⟨hC.isInteriorPoint x hxV, ht0, Or.inr (hfr.mem_nonNormalHeights (hχV hxs')
          (by simpa using ht0))⟩
      · exact Or.inr (hzero _ hxs')

omit [IsManifold (𝓡 (n + 1)) ∞ S] [CompactSpace S] in
include hC hχV in
/-- **The rest vanishes on the parts of the boundary** if the propagator and the charge do. -/
theorem IsSeamCollar.vanishesOnParts_rest {R : P.PairForm (n + 1)}
    (hR : ∀ x, x.1 ≠ x.2 ∨ x.1 ∈ range seam →
      R x = E x - chargePart A χ ψ η x + absolutePullback t (imageHeightForm A es ν χ) x)
    (hEparts : VanishesOnParts P univ E)
    (hchargeparts : VanishesOnParts P univ (chargePart A χ ψ η)) :
    VanishesOnParts P univ R := by
  have hb : ∀ z : P.N, P.incl z ∉ V := fun z hz =>
    ((𝓡∂ (n + 2)).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hC.isInteriorPoint _ hz)
      (isBoundaryPoint_incl P z)
  have hval : ∀ x : P.M × P.M, x.1 ≠ x.2 → x.1 ∉ V ∨ x.2 ∉ V →
      R x = E x - chargePart A χ ψ η x := fun x hne hx => by
    rw [hR x (Or.inl hne), absolutePullback_eq_zero, add_zero]
    have : x ∉ tsupport χ := fun h => hx.elim (fun h' => h' (hχV h).1) fun h' => h' (hχV h).2
    rw [imageHeightForm, image_eq_zero_of_notMem_tsupport this, zero_smul]
  constructor
  · intro z hz y hne hy
    have h₁ := DFunLike.congr_fun (hEparts.1 z hz y hne hy)
    have h₂ := DFunLike.congr_fun (hchargeparts.1 z hz y hne hy)
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp only [Manifold.pullback_apply] at h₁ h₂ ⊢
    rw [show R (Prod.map P.incl id (z, y)) = _ from hval (P.incl z, y) hne (Or.inl (hb z))]
    exact (congrArg₂ (· - ·) (h₁ v) (h₂ v)).trans (sub_zero 0)
  · intro z hz x hne hx
    have h₁ := DFunLike.congr_fun (hEparts.2 z hz x hne hx)
    have h₂ := DFunLike.congr_fun (hchargeparts.2 z hz x hne hx)
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp only [Manifold.pullback_apply] at h₁ h₂ ⊢
    rw [show R (Prod.map id P.incl (x, z)) = _ from hval (x, P.incl z) hne (Or.inr (hb z))]
    exact (congrArg₂ (· - ·) (h₁ v) (h₂ v)).trans (sub_zero 0)

end QuantisationTheory.BVBFV.SeamRegularisation

end
