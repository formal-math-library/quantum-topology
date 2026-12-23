/-
The integrals along the squashing are smooth, with the change of the form as differential.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.RegularPropagator

/-!
# The integrals along the squashing

The integral of a closed form along a smooth homotopy of pairs is smooth, with differential the
change of the pulled-back form, if near the pairs with a point on the boundary the integrand
vanishes and the two ends agree.  This applies to the squashing and to the squashing with the
heights of the images.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.pairHomotopy_properties`: the general statement.
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.contMDiff_squashPairPath`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.eventually_squashShift_eq_zero`,
  `eventually_imagePairPath_eq_zero`: uniformly in the width
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.squashShift_boundary`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.imageShift_boundary`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.squashShift_properties`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.imageShift_properties`
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

section Homotopy

variable {k q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
  [IsManifold (𝓡∂ (k + 1)) ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N] {F : (M × M) × ℝ → N} {Ω : Set N}
  {T : (x : N) → TangentSpace J x [⋀^Fin (q + 1)]→L[ℝ] ℝ}

/-- The pairs of interior points. -/
theorem isOpen_interiorPairs : IsOpen {x : M × M |
    (𝓡∂ (k + 1)).IsInteriorPoint x.1 ∧ (𝓡∂ (k + 1)).IsInteriorPoint x.2} :=
  (((𝓡∂ (k + 1)).isOpen_interior (n := ∞) (by simp)).preimage continuous_fst).inter
    (((𝓡∂ (k + 1)).isOpen_interior (n := ∞) (by simp)).preimage continuous_snd)

/-- **The integral of a closed form along a homotopy of pairs** which near the pairs with a point
on the boundary has vanishing integrand and equal ends. -/
theorem pairHomotopy_properties
    (hF : ContMDiff (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ)) J ∞ F)
    (hFΩ : ∀ x : M × M, (𝓡∂ (k + 1)).IsInteriorPoint x.1 → (𝓡∂ (k + 1)).IsInteriorPoint x.2 →
      ∀ s, F (x, s) ∈ Ω)
    (hT : IsSmoothFormOn J Ω T) (hTd : ∀ z ∈ Ω, extDeriv J T z = 0)
    (hbd : ∀ x : M × M,
      ¬((𝓡∂ (k + 1)).IsInteriorPoint x.1 ∧ (𝓡∂ (k + 1)).IsInteriorPoint x.2) →
      (∀ᶠ y in 𝓝 x, timeIntegral (pullback (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ)) J F T)
        0 1 y = 0) ∧
      pullback ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) J (fun y => F (y, 1)) T x =
        pullback ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) J (fun y => F (y, 0)) T x) :
    IsSmoothForm ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1)))
        (timeIntegral (pullback (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ)) J F T) 0 1) ∧
      Manifold.extDeriv ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1)))
          (timeIntegral (pullback (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ)) J F T) 0 1) =
        pullback ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) J (fun y => F (y, 1)) T -
          pullback ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) J (fun y => F (y, 0)) T := by
  set II := (𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))
  set σ := pullback (II.prod 𝓘(ℝ)) J F T
  set U : Set (M × M) :=
    {x | (𝓡∂ (k + 1)).IsInteriorPoint x.1 ∧ (𝓡∂ (k + 1)).IsInteriorPoint x.2}
  have hU : IsOpen U := isOpen_interiorPairs
  have hUi : ∀ x ∈ U, II.IsInteriorPoint x := fun x hx => by
    show x ∈ II.interior (M × M)
    rw [ModelWithCorners.interior_prod]
    exact hx
  have hUo : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  have hmaps : MapsTo F (U ×ˢ univ) Ω := fun z hz => hFΩ z.1 hz.1.1 hz.1.2 z.2
  have hσ : IsSmoothFormOn (II.prod 𝓘(ℝ)) (U ×ˢ univ) σ :=
    hT.pullback hUo (fun z _ => hF z) hmaps
  have hslice : ∀ a : ℝ, ContMDiff II (II.prod 𝓘(ℝ)) ∞ fun y : M × M => (y, a) :=
    fun _ => contMDiff_id.prodMk contMDiff_const
  refine ⟨IsSmoothFormOn.isSmoothForm fun x _ => ?_, funext fun x => ?_⟩
  · by_cases hx : x ∈ U
    · exact isSmoothFormOn_timeIntegral hU hUi hσ 0 1 x hx
    · obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 (hbd x hx).1
      have h0 : IsSmoothFormOn II O (0 : (x : M × M) → TangentSpace II x [⋀^Fin q]→L[ℝ] ℝ) :=
        isSmoothFormOn_zero
      exact h0.congr hOo hO x hxO
  · rw [Pi.sub_apply]
    by_cases hx : x ∈ U
    · have key := extDeriv_timeIntegral_add (a := (0 : ℝ)) (b := 1) hU hUi hσ hx
      have hline : ∀ s : ℝ, Manifold.extDeriv (II.prod 𝓘(ℝ)) σ (x, s) = 0 := fun s => by
        have hxs : (x, s) ∈ U ×ˢ (univ : Set ℝ) := ⟨hx, mem_univ s⟩
        have e := hT.extDeriv_pullback hUo (fun z _ => hF z) hmaps hxs
        have e0 : pullback (II.prod 𝓘(ℝ)) J F (Manifold.extDeriv J T) (x, s) = 0 :=
          ContinuousAlternatingMap.ext fun v => (pullback_apply _ _ _ _).trans
            (DFunLike.congr_fun (hTd _ (hmaps hxs)) _)
        exact e.trans e0
      have hd0 : timeIntegral (Manifold.extDeriv (II.prod 𝓘(ℝ)) σ) 0 1 x = 0 :=
        timeIntegral_eq_zero fun s _ => hline s
      rw [hd0, add_zero] at key
      have hcomp : ∀ a : ℝ, pullback II (II.prod 𝓘(ℝ)) (fun y : M × M => (y, a)) σ x =
          pullback II J (fun y => F (y, a)) T x := fun a =>
        pullback_pullback_at (g := fun y : M × M => (y, a)) (h := F)
          ((hF _).mdifferentiableAt (by simp)) ((hslice a x).mdifferentiableAt (by simp)) T
      rw [hcomp 1, hcomp 0] at key
      exact key
    · rw [(hbd x hx).2, sub_self, Manifold.extDeriv_congr_of_eventuallyEq
        (η' := (0 : (x : M × M) → TangentSpace II x [⋀^Fin q]→L[ℝ] ℝ)) (hbd x hx).1]
      exact LocalCohomology.extDeriv_zero_apply x

end Homotopy

variable {k q : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  [CompactSpace S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) M] [T2Space M]
  {seam : S → M} {V : Set M} {B : S × ℝ → M} {p : M → S} {t : M → ℝ} {δ ε : ℝ}
  (h : IsSeamCollar (k := k) seam V B p t δ) (hε : ε ∈ Ioo 0 (δ / 8))

omit [CompactSpace S] [T2Space M] in
include h hε in
/-- Outside the middle of the collar the squashing is the identity at all times. -/
theorem IsSeamCollar.squashPath_of_notMem {y : M}
    (hy : y ∉ B '' (univ ×ˢ Icc (-(δ / 2)) (δ / 2))) (s : ℝ) :
    squashPath V B p t ε (y, s) = y := by
  by_cases hV : y ∈ V
  · refine squashPath_of_le_abs h.param_inverse hε.1 (not_lt.1 fun hlt => hy ?_) s
    exact ⟨(p y, t y), ⟨trivial, abs_le.1 (by linarith [hε.1, hε.2])⟩, (h.param_inverse y hV).2⟩
  · exact if_neg hV

omit [CompactSpace S] [T2Space M] in
include h hε in
/-- In the collar the squashing keeps the foot and moves the height along its segment. -/
theorem IsSeamCollar.squashPath_coordinates {y : M} (hy : y ∈ V) (s : ℝ) :
    squashPath V B p t ε (y, s) ∈ V ∧ p (squashPath V B p t ε (y, s)) = p y ∧
      t (squashPath V B p t ε (y, s)) =
        t y + (signedSquash ε (t y) - t y) * Real.smoothTransition s := by
  rw [squashPath, if_pos hy]
  refine h.param_mem (p y, _) ⟨mem_univ _, abs_lt.1 (abs_move_lt (h.param_inverse y hy).1
    (abs_signedSquash_lt hε.1 (by linarith [hε.2]) (h.param_inverse y hy).1) s)⟩

include h hε in
/-- The squashing of one point along the segments is smooth. -/
theorem IsSeamCollar.contMDiff_squashPath :
    ContMDiff ((𝓡∂ (k + 1)).prod 𝓘(ℝ)) (𝓡∂ (k + 1)) ∞ (squashPath V B p t ε) := by
  intro z
  obtain ⟨hK, hKV, -, -⟩ := h.middle_properties
  by_cases hV : z.1 ∈ V
  · have ht : ContMDiffAt ((𝓡∂ (k + 1)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun z : M × ℝ => t z.1) z :=
      (h.contMDiff_height _).comp z contMDiffAt_fst
    have hσ : ContDiff ℝ ∞ fun w : ℝ × ℝ =>
        w.1 + (signedSquash ε w.1 - w.1) * Real.smoothTransition w.2 :=
      contDiff_fst.add (((contDiffOn_signedSquash.comp_contDiff
        (contDiff_const.prodMk contDiff_fst) fun w => ⟨hε.1, mem_univ _⟩).sub contDiff_fst).mul
          (Real.smoothTransition.contDiff.comp contDiff_snd))
    have hb := h.contMDiffOn_param.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show (p z.1, t z.1 + (signedSquash ε (t z.1) - t z.1) * Real.smoothTransition z.2) ∈
          (univ : Set S) ×ˢ Ioo (-δ) δ from
        ⟨mem_univ _, abs_lt.1 (abs_move_lt (h.param_inverse _ hV).1 (abs_signedSquash_lt hε.1
          (by linarith [hε.2]) (h.param_inverse _ hV).1) z.2)⟩))
    refine (hb.comp z (((h.contMDiffOn_retraction.contMDiffAt (h.isOpen.mem_nhds hV)).comp z
      contMDiffAt_fst).prodMk
        (hσ.contMDiff.contMDiffAt.comp z (ht.prodMk_space contMDiffAt_snd)))).congr_of_eventuallyEq
      ?_
    filter_upwards [continuousAt_fst.eventually (h.isOpen.mem_nhds hV)] with w hw
    exact if_pos hw
  · refine contMDiffAt_fst.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually
      (hK.isOpen_compl.mem_nhds fun hz => hV (hKV hz))] with w hw
    exact h.squashPath_of_notMem hε hw w.2

include h hε in
/-- **The squashing of pairs along the segments is smooth.** -/
theorem IsSeamCollar.contMDiff_squashPairPath :
    ContMDiff (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ))
      ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) ∞ (squashPairPath V B p t ε) :=
  ((h.contMDiff_squashPath hε).comp ((contMDiff_fst.comp contMDiff_fst).prodMk
      contMDiff_snd)).prodMk
    ((h.contMDiff_squashPath hε).comp ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd))

include h hε in
/-- With the heights of the images it is smooth. -/
theorem IsSeamCollar.contMDiff_imagePairPath :
    ContMDiff (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ))
      (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ, ℝ × ℝ)) ∞ (imagePairPath V B p t ε) := by
  have hsq : ContDiff ℝ ∞ fun a : ℝ => squashHeight ε a 0 :=
    isFlat_squashHeight.1.comp_contDiff (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
      fun _ => hε.1
  have hh : ContDiff ℝ ∞ fun w : ℝ × ℝ => profile ε w.1 +
      (squashHeight ε w.1 0 + squashHeight ε (-w.1) 0 - profile ε w.1) *
        Real.smoothTransition w.2 :=
    ((contDiff_profile ε).comp contDiff_fst).add ((((hsq.comp contDiff_fst).add
      (hsq.comp contDiff_fst.neg)).sub ((contDiff_profile ε).comp contDiff_fst)).mul
        (Real.smoothTransition.contDiff.comp contDiff_snd))
  have hat : ∀ {f : (M × M) × ℝ → M},
      ContMDiff (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ)) (𝓡∂ (k + 1)) ∞ f →
      ContMDiff (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        fun z => imageHeightPath t ε (f z, z.2) := fun hf =>
    hh.contMDiff.comp ((h.contMDiff_height.comp hf).prodMk_space contMDiff_snd)
  exact (h.contMDiff_squashPairPath hε).prodMk
    ((hat (contMDiff_fst.comp contMDiff_fst)).prodMk_space
      (hat (contMDiff_snd.comp contMDiff_fst)))

omit [CompactSpace S] [T2Space M] in
include h in
/-- The ends of the squashing are the identity and the squashing. -/
theorem IsSeamCollar.squashPairPath_ends :
    (fun y => squashPairPath V B p t ε (y, 0)) = id ∧
      (fun y => squashPairPath V B p t ε (y, 1)) = squashPair V B p t ε := by
  have hone : ∀ y : M, squashPath V B p t ε (y, 0) = y ∧
      squashPath V B p t ε (y, 1) = seamSquash V B p t ε y := fun y => by
    by_cases hy : y ∈ V
    · simp [squashPath, seamSquash, hy, (h.param_inverse y hy).2]
    · simp [squashPath, seamSquash, hy]
  exact ⟨funext fun y => Prod.ext (hone y.1).1 (hone y.2).1,
    funext fun y => Prod.ext (hone y.1).2 (hone y.2).2⟩

section Boundary

variable {U : Set M} (hU : IsOpen U) (hUb : ∀ y, (𝓡∂ (k + 1)).IsBoundaryPoint y → y ∈ U)

include h hU hUb in
/-- Near a pair with a point on the boundary both points are outside the middle of the collar, or
one is, near the boundary, and the other is in the collar. -/
theorem IsSeamCollar.eventually_boundary_cases {x : M × M}
    (hx : ¬((𝓡∂ (k + 1)).IsInteriorPoint x.1 ∧ (𝓡∂ (k + 1)).IsInteriorPoint x.2)) :
    let K := B '' (univ ×ˢ Icc (-(δ / 2)) (δ / 2))
    ∀ᶠ y in 𝓝 x, (y.1 ∉ K ∧ y.2 ∉ K) ∨ (y.1 ∉ K ∧ y.1 ∈ U ∧ y.2 ∈ V) ∨
      (y.2 ∉ K ∧ y.2 ∈ U ∧ y.1 ∈ V) := by
  obtain ⟨hK, hKV, -, -⟩ := h.middle_properties
  intro K
  have hbV : ∀ {y : M}, ¬(𝓡∂ (k + 1)).IsInteriorPoint y → y ∈ U ∧ y ∉ K := fun {y} hy =>
    ⟨hUb y (((𝓡∂ (k + 1)).isInteriorPoint_or_isBoundaryPoint y).resolve_left hy),
      fun hK' => hy (h.isInteriorPoint y (hKV hK'))⟩
  have hoff : ∀ {f : M × M → M}, Continuous f → f x ∉ K → ∀ᶠ y in 𝓝 x, f y ∉ K :=
    fun hf hK' => hf.continuousAt.eventually (hK.isOpen_compl.mem_nhds hK')
  by_cases h1 : (𝓡∂ (k + 1)).IsInteriorPoint x.1
  · obtain ⟨hu, hk⟩ := hbV fun h2 => hx ⟨h1, h2⟩
    by_cases hxK : x.1 ∈ K
    · filter_upwards [hoff continuous_snd hk, continuous_snd.continuousAt.eventually
        (hU.mem_nhds hu), continuous_fst.continuousAt.eventually
        (h.isOpen.mem_nhds (hKV hxK))] with y a b c
      exact Or.inr (Or.inr ⟨a, b, c⟩)
    · filter_upwards [hoff continuous_fst hxK, hoff continuous_snd hk] with y a b
      exact Or.inl ⟨a, b⟩
  · obtain ⟨hu, hk⟩ := hbV h1
    by_cases hxK : x.2 ∈ K
    · filter_upwards [hoff continuous_fst hk, continuous_fst.continuousAt.eventually
        (hU.mem_nhds hu), continuous_snd.continuousAt.eventually
        (h.isOpen.mem_nhds (hKV hxK))] with y a b c
      exact Or.inr (Or.inl ⟨a, b, c⟩)
    · filter_upwards [hoff continuous_fst hk, hoff continuous_snd hxK] with y a b
      exact Or.inl ⟨a, b⟩

include h hU hUb in
/-- **Near such a pair a shift vanishes at all small widths**, if the form vanishes at the pairs
of a point near the boundary with a point of the collar. -/
theorem IsSeamCollar.eventually_squashShift_eq_zero
    {T : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hTV : ∀ a ∈ U, ∀ b ∈ V, T (a, b) = 0 ∧ T (b, a) = 0) {x : M × M}
    (hx : ¬((𝓡∂ (k + 1)).IsInteriorPoint x.1 ∧ (𝓡∂ (k + 1)).IsInteriorPoint x.2)) :
    ∀ᶠ y in 𝓝 x, ∀ ε ∈ Ioo 0 (δ / 8), squashShift V B p t T ε y = 0 := by
  obtain ⟨hK, -, -, -⟩ := h.middle_properties
  filter_upwards [h.eventually_boundary_cases hU hUb hx] with y hy ε hε
  refine timeIntegral_eq_zero_of_insertion fun s _ => ContinuousAlternatingMap.ext fun v => ?_
  rw [timeInsertion_apply]
  refine (pullback_apply _ _ _ _).trans ?_
  have hmoved : ∀ {a : M}, a ∉ B '' (univ ×ˢ Icc (-(δ / 2)) (δ / 2)) →
      squashPath V B p t ε (a, s) = a := fun ha => h.squashPath_of_notMem hε ha s
  rcases hy with ⟨a, b⟩ | hT0
  · refine ContinuousAlternatingMap.map_coord_zero _ (0 : Fin (q + 1)) ?_
    have hev : squashPairPath V B p t ε =ᶠ[𝓝 (y, s)] Prod.fst := by
      filter_upwards [(continuous_fst.comp continuous_fst).continuousAt.eventually
          (hK.isOpen_compl.mem_nhds a),
        (continuous_snd.comp continuous_fst).continuousAt.eventually
          (hK.isOpen_compl.mem_nhds b)] with z h1 h2
      exact Prod.ext (h.squashPath_of_notMem hε h1 z.2) (h.squashPath_of_notMem hε h2 z.2)
    rw [hev.mfderiv_eq, mfderiv_fst]
    rfl
  · rw [show T (squashPairPath V B p t ε (y, s)) = 0 by
      rcases hT0 with ⟨a, b, c⟩ | ⟨a, b, c⟩
      · show T (squashPath V B p t ε (y.1, s), squashPath V B p t ε (y.2, s)) = 0
        rw [hmoved a]
        exact (hTV _ b _ (h.squashPath_coordinates hε c s).1).1
      · show T (squashPath V B p t ε (y.1, s), squashPath V B p t ε (y.2, s)) = 0
        rw [hmoved a]
        exact (hTV _ b _ (h.squashPath_coordinates hε c s).1).2]
    rfl

include h hU hUb in
/-- Near such a pair the moved points meet only zeros of a form vanishing near the boundary. -/
theorem IsSeamCollar.eventually_imagePairPath_eq_zero
    {G : (x : (M × M) × (ℝ × ℝ)) →
      TangentSpace (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ, ℝ × ℝ)) x
        [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hG0 : ∀ z, z.1.1 ∈ U ∨ z.1.2 ∈ U → G z = 0) {x : M × M}
    (hx : ¬((𝓡∂ (k + 1)).IsInteriorPoint x.1 ∧ (𝓡∂ (k + 1)).IsInteriorPoint x.2)) :
    ∀ᶠ y in 𝓝 x, ∀ ε ∈ Ioo 0 (δ / 8), ∀ s, G (imagePairPath V B p t ε (y, s)) = 0 := by
  obtain ⟨hK, hKV, -, -⟩ := h.middle_properties
  have hc : ∀ {f : M × M → M}, Continuous f → ¬(𝓡∂ (k + 1)).IsInteriorPoint (f x) →
      ∀ᶠ y in 𝓝 x, ∀ ε ∈ Ioo 0 (δ / 8), ∀ s, squashPath V B p t ε (f y, s) ∈ U := fun {f} hf hb => by
    filter_upwards [hf.continuousAt.eventually (hK.isOpen_compl.mem_nhds
        fun hK' => hb (h.isInteriorPoint _ (hKV hK'))), hf.continuousAt.eventually
      (hU.mem_nhds (hUb _ (((𝓡∂ (k + 1)).isInteriorPoint_or_isBoundaryPoint (f x)).resolve_left hb)))]
      with y h1 h2 ε hε s
    rwa [h.squashPath_of_notMem hε h1 s]
  rcases not_and_or.1 hx with hb | hb
  · filter_upwards [hc continuous_fst hb] with y hy ε hε s
    exact hG0 _ (Or.inl (hy ε hε s))
  · filter_upwards [hc continuous_snd hb] with y hy ε hε s
    exact hG0 _ (Or.inr (hy ε hε s))

end Boundary

variable [IsManifold (𝓡∂ (k + 1)) ∞ M]

omit [IsManifold (𝓡∂ (k + 1)) ∞ M] in
include h hε in
/-- Near a pair with a point on the boundary the shift is zero and the two ends agree, if the form
vanishes at the pairs of a point near the boundary with a point of the collar. -/
theorem IsSeamCollar.squashShift_boundary
    {T : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    {U : Set M} (hU : IsOpen U) (hUb : ∀ y, (𝓡∂ (k + 1)).IsBoundaryPoint y → y ∈ U)
    (hTV : ∀ a ∈ U, ∀ b ∈ V, T (a, b) = 0 ∧ T (b, a) = 0) (x : M × M)
    (hx : ¬((𝓡∂ (k + 1)).IsInteriorPoint x.1 ∧ (𝓡∂ (k + 1)).IsInteriorPoint x.2)) :
    (∀ᶠ y in 𝓝 x, squashShift V B p t T ε y = 0) ∧
      pullback ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) _ (fun y => squashPairPath V B p t ε (y, 1)) T x =
        pullback ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) _
          (fun y => squashPairPath V B p t ε (y, 0)) T x := by
  obtain ⟨hK, -, -, -⟩ := h.middle_properties
  refine ⟨(h.eventually_squashShift_eq_zero hU hUb hTV hx).mono fun y hy => hy ε hε, ?_⟩
  rcases (h.eventually_boundary_cases hU hUb hx).self_of_nhds with ⟨a, b⟩ | hT0
  · refine Manifold.pullback_eq_of_eventuallyEq T ?_
    filter_upwards [continuous_fst.continuousAt.eventually (hK.isOpen_compl.mem_nhds a),
      continuous_snd.continuousAt.eventually (hK.isOpen_compl.mem_nhds b)] with z h1 h2
    exact (Prod.ext (h.squashPath_of_notMem hε h1 1) (h.squashPath_of_notMem hε h2 1)).trans
      (Prod.ext (h.squashPath_of_notMem hε h1 0) (h.squashPath_of_notMem hε h2 0)).symm
  · have hzero : ∀ s, T (squashPairPath V B p t ε (x, s)) = 0 := fun s => by
      rcases hT0 with ⟨a, b, c⟩ | ⟨a, b, c⟩
      · show T (squashPath V B p t ε (x.1, s), squashPath V B p t ε (x.2, s)) = 0
        rw [h.squashPath_of_notMem hε a s]
        exact (hTV _ b _ (h.squashPath_coordinates hε c s).1).1
      · show T (squashPath V B p t ε (x.1, s), squashPath V B p t ε (x.2, s)) = 0
        rw [h.squashPath_of_notMem hε a s]
        exact (hTV _ b _ (h.squashPath_coordinates hε c s).1).2
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply, pullback_apply, hzero 1, hzero 0]
    rfl

include h hε in
/-- **The shift of a closed form** which vanishes at the pairs of a point near the boundary with a
point of the collar. -/
theorem IsSeamCollar.squashShift_properties
    {T : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hT : IsSmoothForm ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) T)
    (hTd : Manifold.extDeriv ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) T = 0)
    {U : Set M} (hU : IsOpen U) (hUb : ∀ y, (𝓡∂ (k + 1)).IsBoundaryPoint y → y ∈ U)
    (hTV : ∀ a ∈ U, ∀ b ∈ V, T (a, b) = 0 ∧ T (b, a) = 0) :
    IsSmoothForm ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (squashShift V B p t T ε) ∧
      Manifold.extDeriv ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (squashShift V B p t T ε) =
        pullback _ _ (squashPair V B p t ε) T - T := by
  obtain ⟨he0, he1⟩ := h.squashPairPath_ends (ε := ε)
  have key := pairHomotopy_properties (h.contMDiff_squashPairPath hε)
    (fun _ _ _ _ => mem_univ _) (hT.isSmoothFormOn _) (fun z _ => congrFun hTd z)
    (h.squashShift_boundary hε hU hUb hTV)
  refine ⟨key.1, key.2.trans ?_⟩
  rw [he0, he1]
  simp only [show pullback ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) id T
    = T from funext fun y => pullback_id_at T y]

omit [IsManifold (𝓡∂ (k + 1)) ∞ M] in
include h hε in
/-- Near a pair with a point on the boundary the shift of the heights is zero and the two ends
agree, if the form vanishes where a point is near the boundary. -/
theorem IsSeamCollar.imageShift_boundary
    {G : (x : (M × M) × (ℝ × ℝ)) →
      TangentSpace (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ, ℝ × ℝ)) x
        [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    {U : Set M} (hU : IsOpen U) (hUb : ∀ y, (𝓡∂ (k + 1)).IsBoundaryPoint y → y ∈ U)
    (hG0 : ∀ z, z.1.1 ∈ U ∨ z.1.2 ∈ U → G z = 0) (x : M × M)
    (hx : ¬((𝓡∂ (k + 1)).IsInteriorPoint x.1 ∧ (𝓡∂ (k + 1)).IsInteriorPoint x.2)) :
    (∀ᶠ y in 𝓝 x, imageShift V B p t G ε y = 0) ∧
      pullback ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) _ (fun y => imagePairPath V B p t ε (y, 1)) G x =
        pullback ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) _
          (fun y => imagePairPath V B p t ε (y, 0)) G x := by
  have hz : ∀ᶠ y in 𝓝 x, ∀ s, G (imagePairPath V B p t ε (y, s)) = 0 :=
    (h.eventually_imagePairPath_eq_zero hU hUb hG0 hx).mono fun y hy => hy ε hε
  refine ⟨hz.mono fun y hy => timeIntegral_eq_zero fun s _ =>
    ContinuousAlternatingMap.ext fun v => ?_, ContinuousAlternatingMap.ext fun v => ?_⟩
  · rw [pullback_apply, hy s]
    rfl
  · rw [pullback_apply, pullback_apply, hz.self_of_nhds 1, hz.self_of_nhds 0]
    rfl

include h hε in
/-- **The shift of the heights of the images.**  The form is smooth and closed at the moved
points and heights and vanishes where a point is near the boundary. -/
theorem IsSeamCollar.imageShift_properties
    {G : (x : (M × M) × (ℝ × ℝ)) →
      TangentSpace (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ, ℝ × ℝ)) x
        [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    {Ω : Set ((M × M) × (ℝ × ℝ))}
    (hG : IsSmoothFormOn (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ, ℝ × ℝ)) Ω G)
    (hGd : ∀ z ∈ Ω, Manifold.extDeriv (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ, ℝ × ℝ)) G z = 0)
    (hpath : ∀ z, imagePairPath V B p t ε z ∈ Ω) {U : Set M} (hU : IsOpen U)
    (hUb : ∀ y, (𝓡∂ (k + 1)).IsBoundaryPoint y → y ∈ U)
    (hG0 : ∀ z, z.1.1 ∈ U ∨ z.1.2 ∈ U → G z = 0) :
    IsSmoothForm ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (imageShift V B p t G ε) ∧
      Manifold.extDeriv ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (imageShift V B p t G ε) =
        pullback _ _ (fun y => imagePairPath V B p t ε (y, 1)) G -
          pullback _ _ (fun y => imagePairPath V B p t ε (y, 0)) G := by
  exact pairHomotopy_properties (h.contMDiff_imagePairPath hε) (fun x _ _ s => hpath (x, s))
    hG hGd (h.imageShift_boundary hε hU hUb hG0)

end QuantisationTheory.BVBFV.SeamRegularisation
