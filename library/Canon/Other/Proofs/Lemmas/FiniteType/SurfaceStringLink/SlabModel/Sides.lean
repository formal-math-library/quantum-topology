import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.StackTangle

/-!
# The two sides of a slab map

A slab map whose image follows a half plane with bands has a squeeze of the bottom and one of the
top half of the cylinder into its image, each the end of an isotopy of the slab off the lines.
Gluing into them composes string links on either side.

## Main results

* `Canon.SlabMap.exists_slabSides`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function
open Real (smoothTransition)

namespace Canon

open SurfaceStringLink (cylinderPoint cylinderPoint_height cylinderPoint_fst cylinderPoint_coe
  IsShift heightShift heightShift_height heightDomain IsLinkFamily stackArc lowerHalf upperHalf
  lowerHalf_eq upperHalf_eq)

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

namespace SurfaceStringLink

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- An affine change of the heights alone is a shift over interior points. -/
theorem isShift_affine {W : Set S} (hW : IsOpen W) (hi : ∀ p ∈ W, I.IsInteriorPoint p) {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 < d) (hcd : c + d ≤ 1) :
    IsShift I W ∅ id (fun _ => c) (fun _ => d) where
  isOpen := hW
  isOpen_fixed := isOpen_empty
  fixed_subset := empty_subset _
  interior p hp := ⟨hi p hp, hi p hp⟩
  smooth := contMDiffOn_id
  smooth_start := contMDiffOn_const
  smooth_factor := contMDiffOn_const
  injOn := injOn_id _
  differential p _ := by rw [mfderiv_id]; exact injective_id
  start_nonneg _ _ := hc
  factor_pos _ _ := hd
  add_le_one _ _ := hcd
  fixed p hp := hp.elim

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- The squeeze into the lower half changes heights affinely. -/
lemma lowerHalf_eq_heightShift (q : S × unitInterval) :
    lowerHalf q = heightShift id (fun _ => 0) (fun _ => 1 / 2) q := by
  rw [lowerHalf_eq, heightShift]
  congr 1
  ring

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- The squeeze into the upper half changes heights affinely. -/
lemma upperHalf_eq_heightShift (q : S × unitInterval) :
    upperHalf q = heightShift id (fun _ => 1 / 2) (fun _ => 1 / 2) q := by
  rw [upperHalf_eq, heightShift]
  congr 1
  ring

end SurfaceStringLink

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {n : ℕ}
  {o : ManifoldOrientation (surfaceCylinderModel I) (S × unitInterval)} {x : Fin n → S}
  {B : BandSurface I x} {F : SlabMap o x B.numBands}
  (hT : B.IsBandImage (F.toFun '' slabDomain n B.numBands))

namespace SlabMap

include hT in
/-- The squeeze of the cylinder to the heights from `k` to `k + 1 / 2`, followed by a squeeze into
the image of the slab, is the end of an isotopy of the slab off the lines onto a part of it. -/
theorem exists_side (R : B.Squeeze) {k : ℝ} (hk : k ∈ Icc (0 : ℝ) (1 / 2)) :
    ∃ s : SlabSide n B.numBands, s.lo = k ∧ s.hi = k + 1 / 2 ∧
      ∀ p ∈ slabDomain n B.numBands, F.toFun (s.toFun 1 p) =
        R.move 1 (heightShift id (fun _ => k) (fun _ => 1 / 2) (F.toFun p)) := by
  set U := slabDomain n B.numBands
  set T := F.toFun '' U with hTdef
  set G := invFunOn F.toFun U
  set c : ℝ → ℝ := fun u => smoothTransition (2 * u - 1) * k
  set d : ℝ → ℝ := fun u => 1 - smoothTransition (2 * u - 1) / 2
  have hint : ∀ p ∈ B.domain, I.IsInteriorPoint p := fun p hp => B.isInteriorPoint_of_mem_domain hp
  have hhalf : ∀ u, IsShift I B.domain ∅ id (fun _ => c u) (fun _ => d u) := fun u => by
    have h0 := smoothTransition.nonneg (2 * u - 1)
    have h1 := smoothTransition.le_one (2 * u - 1)
    exact SurfaceStringLink.isShift_affine B.isOpen_domain hint (mul_nonneg h0 hk.1)
      (by simp only [d]; linarith) (by simp only [c, d]; nlinarith [hk.2])
  set half : ℝ → S × unitInterval → S × unitInterval := fun u =>
    heightShift id (fun _ => c u) (fun _ => d u)
  have hopen : ∀ u, MapsTo (half u) B.openCylinder B.openCylinder := fun u q hq =>
    ⟨hq.1, (hhalf u).height_mem hq.1 hq.2⟩
  have hTo : T ⊆ B.openCylinder := hT.subset_openCylinder
  set A : ℝ → S × unitInterval → S × unitInterval := fun u q =>
    R.move (smoothTransition (2 * u)) (half u q)
  have hA : ∀ u, MapsTo (A u) T T := fun u q hq => by
    rcases le_or_gt u (1 / 2) with hu | hu
    · have h0 : smoothTransition (2 * u - 1) = 0 := smoothTransition.zero_of_nonpos (by linarith)
      have he : half u q = q := by
        simp only [half, heightShift, c, d, h0, zero_mul, zero_add, zero_div, sub_zero, one_mul,
          id_eq, cylinderPoint_coe]
      show R.move _ _ ∈ T
      rw [he]
      exact R.invariant hT _ hq
    · show R.move _ _ ∈ T
      rw [smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 * u by linarith)]
      exact R.finish hT (hopen u (hTo hq))
  have hAinj : ∀ u, InjOn (A u) B.openCylinder := fun u a ha b hb e =>
    (hhalf u).isMoveOn.injOn (BandSurface.openCylinder_subset_heightDomain _ ha)
      (BandSurface.openCylinder_subset_heightDomain _ hb)
      (R.injOn_move _ (hopen u ha) (hopen u hb) e)
  have hAd : ∀ u, ∀ q ∈ B.openCylinder, Injective
      (mfderiv (surfaceCylinderModel I) (surfaceCylinderModel I) (A u) q) := fun u q hq => by
    have hh := (hhalf u).isMoveOn (I := I)
    have hR : IsMoveOn (surfaceCylinderModel I) (heightDomain B.domain R.fixed)
        (R.move (smoothTransition (2 * u))) := (R.isShift _).isMoveOn
    rw [show A u = R.move (smoothTransition (2 * u)) ∘ half u from rfl, mfderiv_comp q
      (hR.mdifferentiableAt (BandSurface.openCylinder_subset_heightDomain _ (hopen u hq)))
      (hh.mdifferentiableAt (BandSurface.openCylinder_subset_heightDomain _ hq))]
    exact (hR.injective_mfderiv _ (BandSurface.openCylinder_subset_heightDomain _
      (hopen u hq))).comp (hh.injective_mfderiv _ (BandSurface.openCylinder_subset_heightDomain _
        hq))
  have hσ : ∀ a b : ℝ, ContDiff ℝ ∞ fun u : ℝ => smoothTransition (a * u - b) := fun a b =>
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hhs : ContMDiffOn (𝓘(ℝ).prod (surfaceCylinderModel I)) (surfaceCylinderModel I) ∞
      (fun q : ℝ × (S × unitInterval) => half q.1 q.2) (univ ×ˢ (Prod.fst ⁻¹' B.domain)) :=
    SurfaceStringLink.contMDiffOn_heightShift hhalf contMDiff_snd.contMDiffOn
      ((((hσ 2 1).mul contDiff_const).contMDiff).comp contMDiff_fst).contMDiffOn
      (((contDiff_const.sub ((hσ 2 1).div_const 2)).contMDiff).comp contMDiff_fst).contMDiffOn
  have hAs : ContMDiffOn (𝓘(ℝ).prod (surfaceCylinderModel I)) (surfaceCylinderModel I) ∞
      (fun q : ℝ × (S × unitInterval) => A q.1 q.2) (univ ×ˢ (Prod.fst ⁻¹' B.domain)) :=
    R.contMDiffOn_move.comp
      ((((smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).contMDiff).comp
        contMDiff_fst).contMDiffOn.prodMk hhs) fun q hq => ⟨trivial, hq.2⟩
  have hG : ContMDiffOn (surfaceCylinderModel I) (𝓡 3) ∞ G T := fun y hy =>
    (F.contMDiffAt_symm hy).contMDiffWithinAt
  have hF : ContMDiffOn (𝓡 3) (surfaceCylinderModel I) ∞ F.toFun U :=
    F.isPositiveEmbeddingOn.2.1
  have hFs : ContMDiffOn 𝓘(ℝ, ℝ × V) (𝓘(ℝ).prod (surfaceCylinderModel I)) ∞
      (fun a : ℝ × V => (a.1, F.toFun a.2)) (univ ×ˢ U) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      (hF.comp contDiff_snd.contMDiff.contMDiffOn fun a ha => ha.2)
  set θ : ℝ → V → V := fun u p => G (A u (F.toFun p))
  have hθ : ∀ u, ∀ p ∈ U, θ u p ∈ U ∧ F.toFun (θ u p) = A u (F.toFun p) := fun u p hp =>
    ⟨invFunOn_mem (hA u ⟨p, hp, rfl⟩), invFunOn_eq (hA u ⟨p, hp, rfl⟩)⟩
  have hsm : ContDiffOn ℝ ∞ (fun a : ℝ × V => θ a.1 a.2) (univ ×ˢ U) := by
    refine contMDiffOn_iff_contDiffOn.1 (hG.comp (hAs.comp hFs fun a ha =>
      ⟨trivial, (hTo ⟨a.2, ha.2, rfl⟩).1⟩) fun a ha => hA a.1 ⟨a.2, ha.2, rfl⟩)
  refine ⟨{
    toFun := θ
    lo := k
    hi := k + 1 / 2
    zero_le_lo := hk.1
    lo_lt_hi := by linarith
    hi_le_one := by linarith [hk.2]
    smooth := hsm
    mapsTo := fun u p hp => (hθ u p hp).1
    injOn := fun u p hp p' hp' e => F.isOpenPush.injOn hp hp'
      (hAinj u (hTo ⟨p, hp, rfl⟩) (hTo ⟨p', hp', rfl⟩)
        (by rw [← (hθ u p hp).2, ← (hθ u p' hp').2, e]))
    differential := fun u p hp => ?_
    zero := fun p hp => ?_ }, rfl, rfl, fun p hp => ?_⟩
  · have hUn : U ∈ 𝓝 p := (isOpen_slabDomain n _).mem_nhds hp
    have hev : F.toFun ∘ θ u =ᶠ[𝓝 p] A u ∘ F.toFun := by
      filter_upwards [hUn] with a ha using (hθ u a ha).2
    have hd : DifferentiableAt ℝ (θ u) p := ((hsm.comp
      ((contDiff_const (c := u)).prodMk contDiff_id).contDiffOn (s := U)
        fun a ha => ⟨trivial, ha⟩).contDiffAt hUn).differentiableAt (by simp)
    have hFd : ∀ {a}, a ∈ U → MDifferentiableAt (𝓡 3) (surfaceCylinderModel I) F.toFun a :=
      fun {a} ha => ((hF.contMDiffAt ((isOpen_slabDomain n _).mem_nhds ha))).mdifferentiableAt
        (by simp)
    have hAm : MDifferentiableAt (surfaceCylinderModel I) (surfaceCylinderModel I) (A u)
        (F.toFun p) := by
      have hh := (hhalf u).isMoveOn (I := I)
      have hR : IsMoveOn (surfaceCylinderModel I) (heightDomain B.domain R.fixed)
          (R.move (smoothTransition (2 * u))) := (R.isShift _).isMoveOn
      exact (hR.mdifferentiableAt (BandSurface.openCylinder_subset_heightDomain _
        (hopen u (hTo ⟨p, hp, rfl⟩)))).comp _ (hh.mdifferentiableAt
          (BandSurface.openCylinder_subset_heightDomain _ (hTo ⟨p, hp, rfl⟩)))
    have e := hev.mfderiv_eq (I := 𝓡 3) (I' := surfaceCylinderModel I)
    rw [mfderiv_comp p (hFd (hθ u p hp).1) hd.mdifferentiableAt, mfderiv_comp p hAm (hFd hp),
      mfderiv_eq_fderiv] at e
    have hb : Bijective (mfderiv (𝓡 3) (surfaceCylinderModel I) F.toFun p) :=
      PreservesOrientation.bijective (E := V) (F := V)
        (F.isPositiveEmbeddingOn.preservesOrientationAt hp)
    intro v w hvw
    exact ((hAd u _ (hTo ⟨p, hp, rfl⟩)).comp hb.1) ((DFunLike.congr_fun e v).symm.trans
      ((congrArg (mfderiv (𝓡 3) (surfaceCylinderModel I) F.toFun (θ u p)) hvw).trans
        (DFunLike.congr_fun e w)))
  · have h0 : smoothTransition ((2 : ℝ) * 0 - 1) = 0 :=
      smoothTransition.zero_of_nonpos (by norm_num)
    refine F.isOpenPush.injOn (hθ 0 p hp).1 hp ((hθ 0 p hp).2.trans ?_)
    show R.move _ _ = _
    simp only [half, heightShift, c, d]
    rw [h0]
    simp only [zero_mul, zero_add, zero_div, sub_zero, one_mul, id_eq, cylinderPoint_coe,
      mul_zero, smoothTransition.zero]
    exact R.move_zero (hTo ⟨p, hp, rfl⟩).1
  · refine (hθ 1 p hp).2.trans ?_
    have h1 : smoothTransition ((2 : ℝ) * 1 - 1) = 1 := smoothTransition.one_of_one_le (by norm_num)
    show R.move _ _ = _
    rw [smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 * 1 by norm_num)]
    simp only [half, c, d, h1]
    norm_num

include hT in
/-- Tangles whose images are squeezed stacks that run as the glued tangle during the interval and
do not depend on it otherwise form a gluing. -/
theorem isGlue_of_stack (R : B.Squeeze) {s : SlabSide n B.numBands} {k : ℝ} (hlo : s.lo = k)
    (hhi : s.hi = k + 1 / 2)
    (hone : ∀ p ∈ slabDomain n B.numBands, F.toFun (s.toFun 1 p) =
      R.move 1 (heightShift id (fun _ => k) (fun _ => 1 / 2) (F.toFun p)))
    {G : SlabTangle n B.numBands → SlabTangle n B.numBands}
    {K : SlabTangle n B.numBands → Fin n → ℝ → S × unitInterval}
    (hG : ∀ δ i, ∀ t ∈ Icc (0 : ℝ) 1, F.toFun ((G δ).toFun i t) = R.move 1 (K δ i t))
    (hK : ∀ δ i, ∀ t ∈ Ioo (0 : ℝ) 1, K δ i t ∈ B.openCylinder)
    (hin : ∀ δ i, ∀ t ∈ Ioo k (k + 1 / 2),
      K δ i t = heightShift id (fun _ => k) (fun _ => 1 / 2) (F.imageArc δ i (2 * (t - k))))
    (hout : ∀ δ δ' i, ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ Ioo k (k + 1 / 2) →
      K δ i t = K δ' i t ∧ ((K δ i t).2 : ℝ) ∉ Ioo k (k + 1 / 2)) : s.IsGlue G := by
  have h0 := s.zero_le_lo
  have h1 := s.hi_le_one
  rw [hlo] at h0
  rw [hhi] at h1
  refine ⟨fun δ i t ht => ?_, fun δ δ' i t ht hne => ?_⟩
  · have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hp := δ.mem_slabDomain i (s.time_mem ht)
    have htime : s.time t = 2 * (t - k) := by
      rw [SlabSide.time, hlo, hhi, add_sub_cancel_left, div_div_eq_mul_div, div_one, mul_comm]
    refine F.isOpenPush.injOn ((G δ).mem_slabDomain i ht01) (s.mapsTo 1 hp) ?_
    rw [hone _ hp, hG δ i t (Ioo_subset_Icc_self ht01), htime,
      hin δ i t (by rwa [hlo, hhi] at ht)]
    rfl
  · rw [hlo, hhi] at hne
    by_cases htI : t ∈ Ioo (0 : ℝ) 1
    · obtain ⟨e, hh⟩ := hout δ δ' i t htI hne
      refine ⟨F.eq_of_apply_eq ht ht (by rw [hG δ i t ht, hG δ' i t ht, e]), ?_⟩
      rintro ⟨p, hp, hpe⟩
      have hFp : F.toFun p ∈ B.openCylinder := hT.subset_openCylinder ⟨p, hp, rfl⟩
      have hsh : IsShift I B.domain ∅ id (fun _ => k) (fun _ => (1 / 2 : ℝ)) :=
        SurfaceStringLink.isShift_affine B.isOpen_domain
          (fun q hq => B.isInteriorPoint_of_mem_domain hq) h0 (by norm_num) h1
      have heq : K δ i t = heightShift id (fun _ => k) (fun _ => 1 / 2) (F.toFun p) :=
        R.injOn_move 1 (hK δ i t htI) ⟨hFp.1, hsh.height_mem hFp.1 hFp.2⟩
          (by rw [← hG δ i t ht, ← hone p hp, hpe])
      rw [heq, heightShift_height id _ h0 (by norm_num) h1] at hh
      exact hh ⟨by linarith [hFp.2.1], by linarith [hFp.2.2]⟩
    · obtain ⟨η, hη, hv⟩ := (G δ).vertical
      obtain ⟨η', hη', hv'⟩ := (G δ').vertical
      simp only [mem_Ioo, not_and_or, not_lt] at htI
      have hend : ∀ η > (0 : ℝ), t < η ∨ 1 - η < t := fun η hη =>
        htI.imp (fun a => a.trans_lt hη) fun a => by linarith
      refine ⟨(hv i t (hend η hη)).trans (hv' i t (hend η' hη')).symm, ?_⟩
      rintro ⟨p, hp, hpe⟩
      have := (s.mapsTo 1 hp).1
      rw [hpe, hv i t (hend η hη)] at this
      rcases htI with a | a <;> simp at this <;> linarith [this.1, this.2]

include hT in
/-- A slab map whose image follows a half plane with disjoint bands, and which moves the lines of
the end points along the axis, has two sides through which tangles are composed on the right and
on the left. -/
theorem exists_slabSides (R : B.Squeeze) {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hmono : ∀ u, StrictMono fun a => ψ (a, u))
    (hid : ∀ a u, u ∉ Ioo (1 / 16 : ℝ) (15 / 16) → ψ (a, u) = a)
    (hline : ∀ (i : Fin n) (t : ℝ), F.toFun !₂[(i : ℝ) + 1, 0, t] =
      cylinderPoint (B.disc (ψ ((i : ℝ) + 1, t))) t) :
    ∃ top bot : SlabSide n B.numBands, F.Realises top (fun L C L' => L.IsComposite C L') ∧
      F.Realises bot fun L C L' => C.IsComposite L L' := by
  obtain ⟨e, he, hstr⟩ := F.exists_lineTangle hT hψ hmono hid hline
  choose St hSt hStK hStC using F.exists_stackTangle hT R
  obtain ⟨top, htlo, hthi, htone⟩ := F.exists_side hT R (k := 1 / 2) ⟨by norm_num, le_rfl⟩
  obtain ⟨bot, hblo, hbhi, hbone⟩ := F.exists_side hT R (k := 0) ⟨le_rfl, by norm_num⟩
  have hx := F.isInteriorPoint_end
  -- the images of stacks with the tangle of the trivial link
  have hlink : ∀ γ L, F.IsImage γ L → ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      F.imageArc γ i t = L.arcs i t := fun γ L hL i t ht => (hL i t ht).symm
  refine ⟨top, bot, fun γ => ?_, fun γ => ?_⟩
  · have hglue : top.IsGlue (St γ) := by
      refine F.isGlue_of_stack hT R htlo hthi htone (K := fun δ => stackArc (F.imageArc γ)
        (F.imageArc δ)) (hSt γ) (hStK γ) (fun δ i t ht => ?_) fun δ δ' i t ht hne => ?_
      · simp only [SurfaceStringLink.stackArc, if_neg (not_le.2 ht.1)]
        rw [SurfaceStringLink.upperHalf_eq_heightShift, show 2 * t - 1 = 2 * (t - 1 / 2) by ring]
      · have h2 : t ≤ 1 / 2 := not_lt.1 fun h => hne ⟨h, by linarith [ht.2]⟩
        simp only [SurfaceStringLink.stackArc, if_pos h2, SurfaceStringLink.lowerHalf_height,
          true_and]
        exact fun h => by linarith [h.1, (F.imageArc γ i (2 * t)).2.2.2]
    refine ⟨St γ, hglue, fun δ hδ => (hglue.isIsotopic top (hstr δ hδ)).trans _ _ _ (.symm _ _ ?_),
      fun δ L C hL hC => hStC γ δ L C hL hC⟩
    obtain ⟨L, hL⟩ := F.exists_isImage γ
    obtain ⟨Φ, η, hΦ, hη, -, hs, hfst, h0, h1⟩ := SurfaceStringLink.exists_heightSqueeze hx L
      hL.isStraightNearEnds (k := 0) ⟨le_rfl, by norm_num⟩
    refine F.isIsotopic_of_image_eq_heightSqueeze hT R hL hΦ hη hs hfst h0 fun i => ?_
    rw [h1 i, SurfaceStringLink.image_heightSqueeze_lower, image_image]
    refine image_congr fun t ht => (hSt γ e i t ht).trans (congrArg (R.move 1) ?_)
    unfold SurfaceStringLink.stackArc
    split_ifs with h2
    · exact congrArg lowerHalf (hlink γ L hL i (2 * t) ⟨by linarith [ht.1], by linarith⟩)
    · exact congrArg upperHalf (he i (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩)
  · have hglue : bot.IsGlue fun δ => St δ γ := by
      refine F.isGlue_of_stack hT R hblo hbhi hbone (K := fun δ => stackArc (F.imageArc δ)
        (F.imageArc γ)) (fun δ => hSt δ γ) (fun δ => hStK δ γ) (fun δ i t ht => ?_)
        fun δ δ' i t ht hne => ?_
      · simp only [SurfaceStringLink.stackArc, if_pos (show t ≤ 1 / 2 by linarith [ht.2])]
        rw [SurfaceStringLink.lowerHalf_eq_heightShift, sub_zero]
      · rcases eq_or_lt_of_le (show (1 / 2 : ℝ) ≤ t from
          not_lt.1 fun h => hne ⟨ht.1, by linarith⟩) with rfl | h2
        · have hend : ∀ δ : SlabTangle n B.numBands, F.imageArc δ i 1 = (x i, 1) := fun δ => by
            obtain ⟨L, hL⟩ := F.exists_isImage δ
            exact (hlink δ L hL i 1 ⟨zero_le_one, le_rfl⟩).trans (L.arc_one i)
          simp only [SurfaceStringLink.stackArc, if_pos le_rfl,
            show (2 : ℝ) * (1 / 2) = 1 by norm_num, hend, SurfaceStringLink.lowerHalf_height,
            true_and]
          simp
        · simp only [SurfaceStringLink.stackArc, if_neg (not_le.2 h2),
            SurfaceStringLink.upperHalf_height, true_and]
          exact fun h => by linarith [h.2, (F.imageArc γ i (2 * t - 1)).2.2.1]
    refine ⟨fun δ => St δ γ, hglue,
      fun δ hδ => (hglue.isIsotopic bot (hstr δ hδ)).trans _ _ _ (.symm _ _ ?_),
      fun δ L C hL hC => hStC δ γ C L hC hL⟩
    obtain ⟨L, hL⟩ := F.exists_isImage γ
    obtain ⟨Φ, η, hΦ, hη, -, hs, hfst, h0, h1⟩ := SurfaceStringLink.exists_heightSqueeze hx L
      hL.isStraightNearEnds (k := 1 / 2) ⟨by norm_num, le_rfl⟩
    refine F.isIsotopic_of_image_eq_heightSqueeze hT R hL hΦ hη hs hfst h0 fun i => ?_
    rw [h1 i, SurfaceStringLink.image_heightSqueeze_upper, image_image]
    refine image_congr fun t ht => (hSt e γ i t ht).trans (congrArg (R.move 1) ?_)
    unfold SurfaceStringLink.stackArc
    split_ifs with h2
    · exact congrArg lowerHalf (he i (2 * t) ⟨by linarith [ht.1], by linarith⟩)
    · exact congrArg upperHalf (hlink γ L hL i (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩)

end SlabMap

end Canon
