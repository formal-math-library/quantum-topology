/-
The numbers of points of closed curves on the members of a family of hypersurfaces with boundary.
-/
import Canon.Lemmas.Manifold.HypersurfaceClass
import Canon.Lemmas.Manifold.IntersectionMember
import Canon.Lemmas.Manifold.Orientation.OpensMap

/-!
# Families of hypersurfaces with boundary

Let `φ` be a family of maps over a vector space `P`, from a manifold with boundary to a manifold `M`
of one dimension more.  On the points `(m, s)` of `M × P` off the boundary of the member at `s` the
numbers of points of closed curves on the members are given by one homomorphism on the first
homology group.

## Main results

* `Manifold.intersectionSign_opens_target`: the signs of maps to an open part.
* `Manifold.exists_hom_of_family`: the homomorphism.
-/

open Module Set Function Filter AlgebraicTopology
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace Manifold

section Opens

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [FiniteDimensional ℝ EB']
  {HB' : Type*} [TopologicalSpace HB'] {IB' : ModelWithCorners ℝ EB' HB'}
  {B' : Type*} [TopologicalSpace B'] [ChartedSpace HB' B'] [IsManifold IB' ∞ B']
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {U : TopologicalSpace.Opens N} {f : A → U} {g : B → U} {a : A} {b : B}

omit [FiniteDimensional ℝ EA] [IsManifold IA ∞ A] [FiniteDimensional ℝ EB] [IsManifold IB ∞ B]
  [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] in
/-- The differentials of maps to an open part. -/
theorem sumDeriv_opens_target (hf : MDifferentiableAt IA IN f a)
    (hg : MDifferentiableAt IB IN g b) :
    sumDeriv IA IB IN (fun x => (f x : N)) (fun x => (g x : N)) a b =
      sumDeriv IA IB IN f g a b := by
  have hv (x : U) : MDifferentiableAt IN IN (Subtype.val : U → N) x :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have h1 : mfderiv IA IN (fun x => (f x : N)) a = mfderiv IA IN f a := by
    refine (mfderiv_comp a (hv _) hf).trans ?_
    rw [mfderiv_opens_subtype_val]
    exact ContinuousLinearMap.id_comp _
  have h2 : mfderiv IB IN (fun x => (g x : N)) b = mfderiv IB IN g b := by
    refine (mfderiv_comp b (hv _) hg).trans ?_
    rw [mfderiv_opens_subtype_val]
    exact ContinuousLinearMap.id_comp _
  unfold sumDeriv
  rw [h1, h2]

omit [FiniteDimensional ℝ EN] in
/-- **The signs of maps to an open part** of a manifold. -/
theorem intersectionSign_opens_target (oA : Orientation IA A) (oB : Orientation IB B)
    (oN : Orientation IN N) (hf : MDifferentiableAt IA IN f a) (hg : MDifferentiableAt IB IN g b) :
    intersectionSign oA oB oN (fun x => (f x : N)) (fun x => (g x : N)) a b =
      intersectionSign oA oB (oN.restrictOpens U) f g a b := by
  have h := sumDeriv_opens_target hf hg
  classical
  by_cases h' : f a = g b ∧ Bijective (sumDeriv IA IB IN f g a b)
  · have h'' : (f a : N) = g b ∧
        Bijective (sumDeriv IA IB IN (fun x => (f x : N)) (fun x => (g x : N)) a b) :=
      ⟨congrArg Subtype.val h'.1, by rw [h]; exact h'.2⟩
    have he : LinearEquiv.ofBijective _ h''.2 = LinearEquiv.ofBijective _ h'.2 :=
      LinearEquiv.toLinearMap_injective h
    rw [intersectionSign, intersectionSign, dif_pos h', dif_pos h'']
    exact congrArg (fun e : (EA × EB) ≃ₗ[ℝ] EN => if _root_.Orientation.congr e
      (_root_.Orientation.prod (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun a)
        (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun b)) =
      (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (f a))
        then (1 : ℤ) else -1) he
  · rw [intersectionSign, intersectionSign, dif_neg h', dif_neg fun h'' => h'
      ⟨Subtype.ext h''.1, h ▸ h''.2⟩]

end Opens

/-- A proper map stays proper over an open part. -/
theorem isProperMap_of_isEmbedding {Y S N : Type*} [TopologicalSpace Y] [TopologicalSpace S]
    [TopologicalSpace N] [T2Space N] [LocallyCompactSpace N] {U : Set N} (hU : IsOpen U) {J : Y → S}
    (hJ : Topology.IsEmbedding J) {g : S → N} (hg : IsProperMap g)
    (hJr : ∀ q, g q ∈ U → q ∈ range J) {g' : Y → U}
    (hg' : ∀ y, (g' y : N) = g (J y)) : IsProperMap g' := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  have hc : Continuous g' := Topology.IsInducing.subtypeVal.continuous_iff.2
    ((hg.continuous.comp hJ.continuous).congr fun y => (hg' y).symm)
  refine isProperMap_iff_isCompact_preimage.2 ⟨hc, fun K hK => ?_⟩
  have h1 := hg.isCompact_preimage (hK.image continuous_subtype_val)
  have h2 : g' ⁻¹' K = J ⁻¹' (g ⁻¹' (Subtype.val '' K)) := by
    ext b
    refine ⟨fun h => ⟨g' b, h, hg' b⟩, fun ⟨x, hx, h⟩ => ?_⟩
    have h3 : x = g' b := Subtype.ext (h.trans (hg' b).symm)
    rwa [h3] at hx
  rw [h2]
  refine (hJ.isInducing.isCompact_preimage_iff ?_).2 h1
  rintro q ⟨x, -, h⟩
  exact hJr q (h ▸ x.2)

variable {n : ℕ} [NeZero n] {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace n) S]
  [IsManifold (𝓡∂ n) ∞ S] [T2Space S]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {φ : S × P → M} {G : Type*} [AddCommGroup G] {κ : S → G} {N : TopologicalSpace.Opens (M × P)}

/-- **One homomorphism for the members of a family** of hypersurfaces: on the points off their
boundaries it gives the numbers of points of closed curves on them. -/
theorem exists_hom_of_family (oS : Orientation (𝓡∂ n) S) (oM : Orientation IM M)
    (hdim : 1 + n = finrank ℝ EM) (hφ : ContMDiff ((𝓡∂ n).prod 𝓘(ℝ, P)) IM ∞ φ)
    (hφp : IsProperMap fun q : S × P => (φ q, q.2)) (hκ : IsLocallyConstant κ)
    (hN : ∀ b ∈ (𝓡∂ n).boundary S, ∀ s, (φ (b, s), s) ∉ N) :
    ∃ K : (singularChainComplexB ℤ N).homology 1 →+ G, ∀ (c : C(Circle, N)) (s : P) (v : ℝ → M)
      (hv : ∀ θ, (v θ, s) ∈ N), IsCurveOf (IM.prod 𝓘(ℝ, P)) c (fun θ => ⟨(v θ, s), hv θ⟩) →
      Transverse 𝓘(ℝ, ℝ) (𝓡∂ n) IM v (fun p => φ (p, s)) →
      K (cycleClass ℤ (singularChainComplexB ℤ N) 1
        ((singularChainLinearEquivFinsupp ℤ N 1).symm (loopChain c))) =
      ∑ᶠ q ∈ Ico (0 : ℝ) 1 ×ˢ (univ : Set S),
        intersectionSign lineOrientation oS oM v (fun p => φ (p, s)) q.1 q.2 • κ q.2 := by
  let U : TopologicalSpace.Opens S := ⟨(𝓡∂ n).interior S, (𝓡∂ n).isOpen_interior one_ne_zero⟩
  have : BoundarylessManifold (𝓡∂ n) U := boundarylessManifold_of_subset_interior n U subset_rfl
  let j : OverEuclidean n U → S := partInclusion n U
  have hj : ContMDiff (𝓡 n) (𝓡∂ n) ∞ j := contMDiff_partInclusion n U
  have hjr : range j = (𝓡∂ n).interior S := range_partInclusion n U
  have hje : Topology.IsEmbedding j := isEmbedding_partInclusion n U
  let i : OverEuclidean n U × P → S × P := Prod.map j id
  have hi : ContMDiff ((𝓡 n).prod 𝓘(ℝ, P)) ((𝓡∂ n).prod 𝓘(ℝ, P)) ∞ i := hj.prodMap contMDiff_id
  let Φ : S × P → M × P := fun q => (φ q, q.2)
  have hΦ : ContMDiff ((𝓡∂ n).prod 𝓘(ℝ, P)) (IM.prod 𝓘(ℝ, P)) ∞ Φ := hφ.prodMk contMDiff_snd
  let Y : TopologicalSpace.Opens (OverEuclidean n U × P) :=
    ⟨{q | Φ (i q) ∈ N}, N.isOpen.preimage (hΦ.continuous.comp hi.continuous)⟩
  let J : Y → S × P := fun y => i y
  have hJ : ContMDiff ((𝓡 n).prod 𝓘(ℝ, P)) ((𝓡∂ n).prod 𝓘(ℝ, P)) ∞ J :=
    hi.comp contMDiff_subtype_val
  have hJd (y : Y) : Bijective (mfderiv ((𝓡 n).prod 𝓘(ℝ, P)) ((𝓡∂ n).prod 𝓘(ℝ, P)) J y) := by
    have h1 := mfderiv_comp y (hi.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1) (I := (𝓡 n).prod 𝓘(ℝ, P)) (U := Y)).mdifferentiableAt
        one_ne_zero (x := y))
    rw [mfderiv_opens_subtype_val] at h1
    have h2 : mfderiv ((𝓡 n).prod 𝓘(ℝ, P)) ((𝓡∂ n).prod 𝓘(ℝ, P)) i y =
        (mfderiv (𝓡 n) (𝓡∂ n) j y.1.1).prodMap (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, P) id y.1.2) :=
      mfderiv_prodMap (hj.mdifferentiableAt (by simp)) mdifferentiableAt_id
    have h3 : Bijective ((mfderiv (𝓡 n) (𝓡∂ n) j y.1.1).prodMap
        (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, P) id y.1.2)) := by
      rw [mfderiv_id]
      exact (bijective_mfderiv_partInclusion n U y.1.1).prodMap bijective_id
    rw [← h2] at h3
    have h4 : mfderiv ((𝓡 n).prod 𝓘(ℝ, P)) ((𝓡∂ n).prod 𝓘(ℝ, P)) J y =
        mfderiv ((𝓡 n).prod 𝓘(ℝ, P)) ((𝓡∂ n).prod 𝓘(ℝ, P)) i y :=
      h1.trans (ContinuousLinearMap.comp_id _)
    rw [h4]
    exact h3
  have hJe : Topology.IsEmbedding J :=
    (hje.prodMap Topology.IsEmbedding.id).comp Topology.IsEmbedding.subtypeVal
  have hJr (q : S × P) : q ∈ range J ↔ Φ q ∈ N := by
    refine ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ?_⟩
    have h1 : q.1 ∈ range j := by
      rw [hjr]
      by_contra hb
      exact hN q.1 (((𝓡∂ n).isBoundaryPoint_iff_not_isInteriorPoint _).2 hb) q.2 h
    obtain ⟨p, hp⟩ := h1
    have h2 : i (p, q.2) = q := Prod.ext hp rfl
    exact ⟨⟨(p, q.2), show Φ (i (p, q.2)) ∈ N by rwa [h2]⟩, h2⟩
  let g : Y → N := fun y => ⟨Φ (J y), y.2⟩
  have hg : ContMDiff ((𝓡 n).prod 𝓘(ℝ, P)) (IM.prod 𝓘(ℝ, P)) ∞ g :=
    contMDiff_opens_iff.2 (hΦ.comp hJ)
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional IM
  have hgp : IsProperMap g :=
    isProperMap_of_isEmbedding N.isOpen hJe hφp (fun q => (hJr q).2) fun _ => rfl
  let oP : Orientation 𝓘(ℝ, P) P := Orientation.ofModel 𝓘(ℝ, P) (Module.finBasis ℝ P).orientation
  let oY := (oS.prod oP).comap J (hJ.of_le (by simp)) hJd
  obtain ⟨K, hK⟩ := exists_hom_loopCount (κ := fun y : Y => κ (J y).1) oY
    ((oM.prod oP).restrictOpens N) (by
      rw [finrank_prod, finrank_prod, finrank_euclideanSpace_fin, ← hdim, add_assoc]) hg hgp
    (hκ.comp_continuous hJe.continuous.fst)
  refine ⟨K, fun c s v hv hc ht => ?_⟩
  have hvs : ContMDiff 𝓘(ℝ, ℝ) IM ∞ v := contMDiff_fst.comp (contMDiff_opens_iff.1 hc.contMDiff)
  have hvd (θ : ℝ) := hc.contMDiff.mdifferentiableAt (x := θ) (by simp)
  have hgd (y : Y) := hg.mdifferentiableAt (x := y) (by simp)
  -- the signs
  have hsign (θ : ℝ) (y : Y) : intersectionSign lineOrientation oY ((oM.prod oP).restrictOpens N)
      (fun θ => (⟨(v θ, s), hv θ⟩ : N)) g θ y =
      intersectionSign lineOrientation (oS.prod oP) (oM.prod oP) (fun θ => (v θ, s)) Φ θ (J y) := by
    rw [← intersectionSign_opens_target _ _ _ (hvd θ) (hgd y)]
    exact DiscEmbedding.intersectionSign_comp (σ := id) (τ := J) (oM.prod oP)
      (lineOrientation.preservesAt_id θ) (Orientation.preserves_comap (oS.prod oP) J _ _ y)
      mdifferentiableAt_id (hJ.mdifferentiableAt (by simp))
      ((contMDiff_opens_iff.1 hc.contMDiff).mdifferentiableAt (by simp))
      (hΦ.mdifferentiableAt (by simp))
  have hmem (θ : ℝ) (b : S) := surjective_sumDeriv_member_iff (a := θ) (b := b) (s := s) (φ := φ)
    (hvs.mdifferentiableAt (by simp)) (hφ.mdifferentiableAt (by simp))
  have htr : Transverse 𝓘(ℝ, ℝ) ((𝓡 n).prod 𝓘(ℝ, P)) (IM.prod 𝓘(ℝ, P))
      (fun θ => (⟨(v θ, s), hv θ⟩ : N)) g := fun θ y he => by
    have he' : (v θ, s) = Φ (J y) := congrArg Subtype.val he
    obtain ⟨b, hb⟩ : ∃ b, J y = (b, s) := ⟨(J y).1, Prod.ext rfl (congrArg Prod.snd he').symm⟩
    have h1 : Surjective (sumDeriv 𝓘(ℝ, ℝ) ((𝓡∂ n).prod 𝓘(ℝ, P)) (IM.prod 𝓘(ℝ, P))
        (fun θ => (v θ, s)) Φ θ (J y)) := by
      rw [hb]
      exact (hmem θ b).2 (ht θ b ((congrArg Prod.fst he').trans (congrArg φ hb)))
    rw [← sumDeriv_opens_target (hvd θ) (hgd y)]
    intro x
    obtain ⟨⟨u, w⟩, hx⟩ := h1 x
    obtain ⟨w', hw'⟩ := (hJd y).2 w
    have h2 := mfderiv_comp y (hΦ.mdifferentiableAt (x := J y) (by simp))
      (hJ.mdifferentiableAt (by simp))
    refine ⟨(u, w'), Eq.trans ?_ hx⟩
    exact congrArg ((show EM × P from mfderiv 𝓘(ℝ, ℝ) (IM.prod 𝓘(ℝ, P)) (fun θ => (v θ, s)) θ u)
      + ·) ((DFunLike.congr_fun h2 w').trans
        (congrArg (mfderiv ((𝓡∂ n).prod 𝓘(ℝ, P)) (IM.prod 𝓘(ℝ, P)) Φ (J y)) hw'))
  rw [hK c _ hc htr]
  -- the points of the family at the other times do not count
  let F (q : ℝ × S × P) : G := intersectionSign lineOrientation (oS.prod oP) (oM.prod oP)
    (fun θ => (v θ, s)) Φ q.1 q.2 • κ q.2.1
  have e1 : loopCount g (fun y : Y => κ (J y).1) oY ((oM.prod oP).restrictOpens N)
      (fun θ => ⟨(v θ, s), hv θ⟩) = ∑ᶠ q ∈ Ico (0 : ℝ) 1 ×ˢ range J, F q :=
    finsum_mem_eq_of_bijOn (Prod.map id J) ((bijOn_id _).prodMap
      ⟨fun y _ => mem_range_self y, hJe.injective.injOn, fun q ⟨y, hy⟩ => ⟨y, trivial, hy⟩⟩)
      fun q _ => congrArg (· • κ (J q.2).1) (hsign q.1 q.2)
  have e2 : ∑ᶠ q ∈ Ico (0 : ℝ) 1 ×ˢ (univ : Set S),
      intersectionSign lineOrientation oS oM v (fun p => φ (p, s)) q.1 q.2 • κ q.2 =
      ∑ᶠ q ∈ Ico (0 : ℝ) 1 ×ˢ range (fun b : S => (b, s)), F q :=
    finsum_mem_eq_of_bijOn (Prod.map id fun b : S => (b, s)) ((bijOn_id _).prodMap
      ⟨fun y _ => mem_range_self y, fun b _ b' _ h => congrArg Prod.fst h,
        fun q ⟨y, hy⟩ => ⟨y, trivial, hy⟩⟩)
      fun q _ => congrArg (· • κ q.2) (intersectionSign_member _ _ _ _
        (hvs.mdifferentiableAt (by simp)) (hφ.mdifferentiableAt (by simp))).symm
  rw [e1, e2]
  refine finsum_mem_inter_support_eq _ _ _ (Set.ext fun q => and_congr_left fun hq => ?_)
  have h0 : intersectionSign lineOrientation (oS.prod oP) (oM.prod oP) (fun θ => (v θ, s)) Φ q.1
      q.2 ≠ 0 := fun h0 => hq (by simp only [F, h0, zero_smul])
  have he : (v q.1, s) = Φ q.2 := (intersectionSign_ne_zero_iff.1 h0).1
  have hs : s = q.2.2 := congrArg Prod.snd he
  exact and_congr_right fun _ => iff_of_true ((hJr _).2 (he ▸ hv q.1)) ⟨q.2.1, Prod.ext rfl hs⟩

end Manifold
