import Canon.Lemmas.BordismPresentation.Signature.FourBound.Interior
import Canon.Lemmas.FurtherNotions.ColouredCylinder.RoundedHandlebody

/-!
# A closed surface around a thickened punctured surface

Let `S` be a connected closed surface and `M` a finite set of its points, not empty.  The thickened
punctured surface `(S ∖ M) × ℝ` is the inside of a compact 3-manifold whose boundary `T` is the
double of `S ∖ M`.  So `S ∖ M` embeds in `T` as the upper sheet, and the thickening `T × ℝ` embeds
in `(S ∖ M) × ℝ` as a collar of the boundary.

## Main results

* `Published3.Links.DoubledSurface.exists_sheet`: the upper sheet.
* `Published3.Links.DoubledSurface.exists_closedSurface`: the two embeddings.
-/

open scoped Manifold ContDiff Topology
open BordismB Function Manifold Set Skein
open FurtherNotions.ColouredCylinder QuantumRep

noncomputable section

namespace Published3.Links.DoubledSurface

section Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- A local diffeomorphism of a connected manifold preserves or reverses the orientation. -/
theorem preserves_or_neg [ConnectedSpace M] (o : Manifold.Orientation I M)
    (o' : Manifold.Orientation J N) {f : M → N} (hf : IsLocalDiffeomorph I J ∞ f) :
    o.Preserves o' f ∨ o.Preserves (-o') f := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  exact (Manifold.Orientation.preservesAt_or_neg o o'
    ((hf x₀).mfderivToContinuousLinearEquiv (by simp)).bijective).imp
    (fun h x => h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun y _ => hf y) (mem_univ _) (mem_univ x))
    fun h x => h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun y _ => hf y) (mem_univ _) (mem_univ x)

end Orientation

variable {S : ClosedOrientedManifold 2} {u : S.carrier → ℝ} {T : ClosedOrientedManifold 2}
  {H : BordismB (ClosedOrientedManifold.empty 2) T} {j : H.carrier → (cylinder S).carrier}

/-- **The upper sheet.**  The surface `0 < u` lies in the boundary of the rounded piece over it. -/
theorem exists_sheet (hu : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ u) (h1 : ∀ x, u x ≤ 1)
    (h : IsOutgoingRegion (cylinder S).orientation {z | 0 ≤ roundHeight S u z} H j)
    (hint : ∀ w, 0 < roundHeight S u (j w) ↔ w ∈ (𝓡∂ (2 + 1)).interior H.carrier)
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
    [IsManifold (𝓡 2) ∞ N] {r : N → S.carrier} (hr : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ r)
    (hri : Injective r) (hpos : ∀ x, 0 < u (r x)) :
    ∃ e : N → T.carrier, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e ∧ Injective e ∧
      ∀ x, j (H.outCollar (halfLineMk 0, e x)) = roundSweep S u (r x, 1) := by
  have hz : ∀ x, roundHeight S u (roundSweep S u (r x, 1)) = 0 := fun x => by
    rw [roundHeight_roundSweep h1 (hpos x).le (by simp)]
    simp
  have hmem : ∀ x, ∃ w, j w = roundSweep S u (r x, 1) := fun x => by
    have h2 : roundSweep S u (r x, 1) ∈ range j := h.range_eq.ge (hz x).ge
    exact h2
  choose s hs using hmem
  have hb : ∀ x, ∃ y, s x = H.outCollar (halfLineMk 0, y) := fun x => by
    refine IsOutgoingRegion.exists_eq_outCollar_zero ?_
    rw [IsOutgoingRegion.mem_outEnd_iff_isBoundaryPoint, ← ModelWithCorners.compl_interior]
    exact fun hi => ((hint _).2 hi).ne' (by rw [hs, hz])
  choose e he using hb
  -- the sheet in the thickened surface
  let C : S.carrier × ℝ → (cylinder S).carrier := fun q => CGP.cylinderPoint S q.2 q.1
  let R : N → S.carrier × ℝ := fun x => (r x, (2 + √(u (r x)) * 1) / 4)
  have hjs : j ∘ s = C ∘ R := funext hs
  have hlev : ∀ x, (R x).2 ∈ Ioo (0 : ℝ) 1 := fun x => by
    have h2 : √(u (r x)) ≤ 1 := Real.sqrt_le_one.2 (h1 _)
    have h3 := Real.sqrt_nonneg (u (r x))
    constructor <;> simp only [R] <;> linarith
  have hR : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ R := fun x => by
    have h2 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x => √(u (r x))) x :=
      (Real.contDiffAt_sqrt (hpos x).ne').contMDiffAt.comp x ((hu.comp hr.contMDiff) x)
    have h4 : ContDiff ℝ ∞ fun s : ℝ => (2 + s * 1) / 4 :=
      (contDiff_const.add (contDiff_id.mul contDiff_const)).div_const 4
    exact (hr.contMDiff x).prodMk (h4.contMDiff.contMDiffAt.comp x h2)
  have hss : ContMDiff (𝓡 2) (𝓡∂ (2 + 1)) ∞ s := fun x => by
    refine h.contMDiffAt_of_comp ?_
    rw [hjs]
    exact (preservesAt_cylinderPoint (hlev x)).1.comp x (hR x)
  have hes : ContMDiff (𝓡 2) (𝓡 2) ∞ e := fun x => by
    have hc := H.isLocalDiffeomorph_outCollar (halfLineMk 0, e x)
    have h2 : ContMDiffAt (𝓡 2) ((𝓡∂ 1).prod (𝓡 2)) ∞ (fun y => hc.localInverse (s y)) x := by
      refine ContMDiffAt.comp x ?_ (hss x)
      rw [he x]
      exact hc.localInverse_contMDiffAt
    refine (contMDiff_snd.contMDiffAt.comp x h2).congr_of_eventuallyEq ?_
    have h3 := hc.localInverse_eventuallyEq_right
    rw [← he x] at h3
    filter_upwards [(hss x).continuousAt.eventually h3] with y hy
    exact (congrArg Prod.snd (H.injective_outCollar (hy.trans (he y)))).symm
  refine ⟨e, fun x => ?_, fun x y hxy => ?_, fun x => (congrArg j (he x)).symm.trans (hs x)⟩
  · let G : T.carrier → (cylinder S).carrier := fun y => j (H.outCollar (halfLineMk 0, y))
    have hG : ContMDiff (𝓡 2) (𝓡∂ (2 + 1)) ∞ G := h.contMDiff.comp
      (H.isLocalDiffeomorph_outCollar.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
    have hGe : G ∘ e = C ∘ R := (funext fun x => (congrArg j (he x)).symm).trans hjs
    have hinj : Injective (mfderiv (𝓡 2) (𝓡 2) e x) :=
      (injective_iff_map_eq_zero _).2 fun v hv => by
        have h2 : mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (C ∘ R) x v = 0 := by
          rw [← hGe, mfderiv_comp x (hG.mdifferentiableAt (by simp))
            (hes.mdifferentiableAt (by simp))]
          exact (congrArg (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) G (e x)) hv).trans (map_zero _)
        rw [mfderiv_comp x ((preservesAt_cylinderPoint (hlev x)).1.mdifferentiableAt
          (by simp)) (hR.mdifferentiableAt (by simp))] at h2
        have h3 : mfderiv (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) R x v = 0 :=
          (preservesAt_cylinderPoint (hlev x)).2.bijective_mfderiv.injective
            (h2.trans (map_zero _).symm)
        have h4 : mfderiv (𝓡 2) (𝓡 2) (Prod.fst ∘ R) x v = 0 := by
          rw [mfderiv_comp x mdifferentiableAt_fst (hR.mdifferentiableAt (by simp))]
          exact (congrArg (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 2) Prod.fst (R x)) h3).trans
            (map_zero _)
        exact ((hr x).mfderivToContinuousLinearEquiv (by simp)).injective
          (h4.trans (map_zero _).symm)
    have : FiniteDimensional ℝ (TangentSpace (𝓡 2) x) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
    exact isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall hes)
      ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  · have h2 := (hs x).symm.trans ((congrArg j ((he x).trans
      ((congrArg (fun z => H.outCollar (halfLineMk 0, z)) hxy).trans (he y).symm))).trans (hs y))
    exact hri (CGP.cylinderPoint_inj S (Ioo_subset_Icc_self (hlev x))
      (Ioo_subset_Icc_self (hlev y)) h2).2

/-- The part of the collar off the boundary, as a map to the inside of the bordism. -/
theorem exists_collar_inside {P : Type*} [TopologicalSpace P] {E K : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace K] {I : ModelWithCorners ℝ E K} [ChartedSpace K P]
    [IsManifold I ∞ P] {o : Manifold.Orientation I P} {ι : P → H.carrier}
    (hι : IsInside o H ι) :
    ∃ k : T.carrier × ℝ → P, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) I ∞ k ∧ Injective k ∧
      ∀ q, ι (k q) = H.outCollar (halfLineMk (Real.exp (-q.2)), q.1) := by
  let c : T.carrier × ℝ → H.carrier := fun q => H.outCollar (halfLineMk (Real.exp (-q.2)), q.1)
  have hcoord : ∀ t : ℝ, halfLineCoord (halfLineMk (Real.exp t)) = Real.exp t := fun t =>
    halfLineCoord_mk_of_nonneg (Real.exp_pos t).le
  have hc : ∀ q, (𝓡∂ (2 + 1)).IsInteriorPoint (c q) := fun q => by
    rw [isInteriorPoint_iff_notMem_outCollar]
    rintro ⟨p, hp, hpq⟩
    have h : halfLineCoord p.1 = 0 := hp
    rw [H.injective_outCollar hpq, hcoord] at h
    exact (Real.exp_pos _).ne' h
  choose k hk using fun q => hι.range_eq.ge (hc q)
  refine ⟨k, fun q => ?_, fun q q' h => ?_, hk⟩
  · have : Nonempty P := ⟨k q⟩
    have hkc : k = fun q => invFun ι (c q) :=
      funext fun q => hι.injective ((hk q).trans (invFun_eq ⟨k q, hk q⟩).symm)
    have h1 := (Diffeomorph.prodComm (𝓡 2) 𝓘(ℝ, ℝ) T.carrier ℝ ∞).isLocalDiffeomorph q
    have h2 := h1.comp _ _ (BordismPresentation.Signature.isLocalDiffeomorph_prod_halfLineMk_exp_neg
      (I := 𝓡 2) (N := T.carrier) (q.2, q.1))
    exact hkc ▸ (h2.comp _ _ (H.isLocalDiffeomorph_outCollar _)).comp _ _
      (hι.isLocalDiffeomorphAt_invFun (hc q))
  · have h1 := H.injective_outCollar ((hk q).symm.trans ((congrArg ι h).trans (hk q')))
    have h2 := congrArg (fun p => halfLineCoord p.1) h1
    simp only [hcoord] at h2
    exact Prod.ext (congrArg Prod.snd h1 :) (neg_injective (Real.exp_injective h2))

/-- Turning the heights upside down reverses the orientation. -/
theorem preserves_neg_flip (o : Manifold.Orientation (𝓡 2) T.carrier) :
    (thickenedOrientation o).Preserves (-thickenedOrientation o)
      (Prod.map id Neg.neg : T.carrier × ℝ → T.carrier × ℝ) := by
  rw [thickenedOrientation, ← Manifold.Orientation.prod_neg]
  exact Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id o)
    (fun t => Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg (hasDerivAt_neg t)
      (by norm_num) _) mdifferentiable_id (contDiff_neg.contMDiff.mdifferentiable one_ne_zero)

/-- **A closed surface around a punctured surface.**  The punctured surface embeds in a connected
closed surface whose thickening embeds in that of the punctured surface, and the composite of the
two embeddings covers everything that is high enough over a compact set. -/
theorem exists_closedSurface (S : ClosedOrientedManifold 2) [ConnectedSpace S.carrier]
    {M : Set S.carrier} (hM : M.Finite) (hMn : M.Nonempty) :
    ∃ (T : ClosedOrientedManifold 2) (e : punctured M → T.carrier)
      (k : T.carrier × ℝ → punctured M × ℝ), ConnectedSpace T.carrier ∧
      ContMDiff (𝓡 2) (𝓡 2) ∞ e ∧ Injective e ∧
      (S.orientation.restrictOpens (punctured M)).Preserves T.orientation e ∧
      ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ k ∧ Injective k ∧
      (thickenedOrientation T.orientation).Preserves
        (thickenedOrientation (S.orientation.restrictOpens (punctured M))) k ∧
      ∀ Q : Set (punctured M), IsCompact Q → ∃ c : ℝ, Q ×ˢ Ici c ⊆ k '' (range e ×ˢ univ) := by
  obtain ⟨D⟩ := nonempty_planeSystem S hM
  have hu := D.contMDiff_height hM
  obtain ⟨T, H, j, hj, hint⟩ := exists_isOutgoingRegion_round hu D.height_le_one
    fun x hx => D.not_isCriticalPoint_height hx
  obtain ⟨r, hrd, hro, hri, hrr, -, hrf⟩ := D.exists_shrink hM
  have hmem : ∀ x : punctured M, (x : S.carrier) ∉ M := fun x hx => x.2 (subset_closure hx)
  have hval : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (Subtype.val : punctured M → S.carrier) :=
    isLocalDiffeomorph_subtype_val _
  have hrs : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ fun x : punctured M => r x := fun x =>
    IsLocalDiffeomorphAt.comp (𝓡 2) S.carrier (hval x) (hrd x (hmem x))
  have hri' : Injective fun x : punctured M => r x := fun x y e =>
    Subtype.ext (hri (hmem x) (hmem y) e)
  have hrr' : (range fun x : punctured M => r x) = {x | 0 < D.height x} := by
    rw [← hrr]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, hmem x, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, fun h => hx (hM.isClosed.closure_eq ▸ h)⟩, rfl⟩
  obtain ⟨ι, hι, hιi, hιo, hιr, hιj⟩ := exists_thickening_round hu D.height_le_one hj hint
    (N := punctured M) (o := S.orientation.restrictOpens (punctured M))
    (r := fun x => r x) hrs.contMDiff hri'
    (fun x => (hro x (hmem x)).comp (S.orientation.restrictOpens_preserves _ x)
      ((hrd x (hmem x)).mdifferentiableAt (by simp)) ((hval x).mdifferentiableAt (by simp))) hrr'
  obtain ⟨hHc, hTc⟩ := connectedSpace_round hu.continuous D.height_le_one hj hint
    (D.isPreconnected_height hM) (D.exists_height_eq_zero hMn)
  obtain ⟨e, he, hei, hej⟩ := exists_sheet hu D.height_le_one hj hint hrs hri'
    fun x => hrr'.le (mem_range_self x)
  have hI : IsInside (thickenedOrientation (S.orientation.restrictOpens (punctured M))) H ι :=
    ⟨hι, hιi, hιo, hιr⟩
  obtain ⟨k, hk, hki, hkι⟩ := exists_collar_inside hI
  have hN : ConnectedSpace (punctured M) := by
    have h1 : IsPreconnected (univ \ M) := isPreconnected_diff_finite (I := 𝓡 2) (by
      rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
      simp) isOpen_univ isPreconnected_univ (fun _ _ => BoundarylessManifold.isInteriorPoint) hM
    rw [← compl_eq_univ_sdiff, ← hM.isClosed.closure_eq] at h1
    exact isConnected_iff_connectedSpace.1 ⟨⟨_, (k (Classical.arbitrary T.carrier, 0)).1.2⟩, h1⟩
  have hcov : ∀ Q : Set (punctured M), IsCompact Q →
      ∃ c : ℝ, Q ×ˢ Ici c ⊆ k '' (range e ×ˢ univ) := fun Q hQ => by
    -- the collar over the image of `e` is open, and contains the upper sheet
    have hV : IsOpen (H.outCollar '' (univ ×ˢ range e)) :=
      H.isLocalDiffeomorph_outCollar.isOpenMap _ (isOpen_univ.prod he.isOpenMap.isOpen_range)
    obtain ⟨V, hVo, hVeq⟩ := hj.isClosedEmbedding.isInducing.isOpen_iff.1 hV
    have hW : IsOpen {q : punctured M × ℝ | roundSweep S D.height (r q.1, q.2) ∈ V} :=
      hVo.preimage ((continuous_roundSweep hu.continuous).comp
        ((hrs.contMDiff.continuous.comp continuous_fst).prodMk continuous_snd))
    obtain ⟨U, v, -, hv, hQU, h1v, hUv⟩ := generalized_tube_lemma hQ
      (isCompact_singleton (x := (1 : ℝ))) hW (by
        rintro ⟨x, t⟩ ⟨-, rfl⟩
        have h : H.outCollar (halfLineMk 0, e x) ∈ j ⁻¹' V :=
          hVeq.ge ⟨_, ⟨mem_univ _, mem_range_self x⟩, rfl⟩
        rwa [mem_preimage, hej] at h)
    have hlim : Filter.Tendsto (fun t => 2 * Real.sigmoid t - 1) Filter.atTop (𝓝 1) := by
      have h := (Real.tendsto_sigmoid_atTop.const_mul 2).sub_const 1
      norm_num at h
      exact h
    obtain ⟨c, hc⟩ := Filter.eventually_atTop.1
      (hlim.eventually (hv.mem_nhds (h1v (mem_singleton 1))))
    refine ⟨c, ?_⟩
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have h1 : ι (x, t) ∈ j ⁻¹' V := by
      rw [mem_preimage, hιj]
      exact hUv (a := (x, 2 * Real.sigmoid t - 1)) ⟨hQU hx, hc t ht⟩
    obtain ⟨⟨h, y⟩, ⟨-, hy⟩, hp⟩ := hVeq.le h1
    have hpos : 0 < halfLineCoord h := (halfLineCoord_nonneg h).lt_of_ne fun h0 =>
      (isInteriorPoint_iff_notMem_outCollar H _).1 (hI.isInteriorPoint (x, t)) ⟨_, h0.symm, hp⟩
    refine ⟨(y, -Real.log (halfLineCoord h)), ⟨hy, mem_univ _⟩, hιi ((hkι _).trans ?_)⟩
    rw [← hp]
    simp only [neg_neg, Real.exp_log hpos, halfLineMk_coord]
  obtain ⟨o', ho'⟩ : ∃ o' : Manifold.Orientation (𝓡 2) T.carrier,
      (S.orientation.restrictOpens (punctured M)).Preserves o' e :=
    (preserves_or_neg _ T.orientation he).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  rcases preserves_or_neg (thickenedOrientation o')
    (thickenedOrientation (S.orientation.restrictOpens (punctured M))) hk with h | h
  · exact ⟨{ T with orientation := o' }, e, k, hTc, he.contMDiff, hei, ho', hk.contMDiff, hki, h,
      hcov⟩
  · refine ⟨{ T with orientation := o' }, e, k ∘ Prod.map id Neg.neg, hTc, he.contMDiff, hei, ho',
      hk.contMDiff.comp (contMDiff_id.prodMap contDiff_neg.contMDiff),
      hki.comp (injective_id.prodMap neg_injective), ?_, fun Q hQ => (hcov Q hQ).imp
        fun c hc => hc.trans ?_⟩
    · exact Manifold.Orientation.Preserves.comp (Manifold.Orientation.neg_preserves_iff.2 h)
        (preserves_neg_flip o') (hk.contMDiff.mdifferentiable (by simp))
        ((contMDiff_id.prodMap contDiff_neg.contMDiff).mdifferentiable one_ne_zero)
    · rintro _ ⟨⟨y, s⟩, ⟨hy, -⟩, rfl⟩
      exact ⟨(y, -s), ⟨hy, mem_univ _⟩, congrArg k (Prod.ext rfl (neg_neg s))⟩

end Published3.Links.DoubledSurface
