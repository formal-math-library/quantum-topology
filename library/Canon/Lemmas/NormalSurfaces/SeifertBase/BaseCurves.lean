/-
Closed curves over the parts of a cut space of fibres.
-/
import Canon.Lemmas.NormalSurfaces.SeifertBase.FibrePower
import Canon.Lemmas.NormalSurfaces.SeifertBase.HalfDisc
import Canon.Lemmas.Topology.TrivialPullback

/-!
# Closed curves over the parts of a cut space of fibres

An open half plane of the space of fibres holds the exceptional points as the points over the
centres of half discs.  The half circles round them cut the space into the half discs and one
region off the exceptional points.  The closed curves over a half disc, over a half circle, and
over the outer region with a projection that bounds, have powers in the class of the fibre.  Over
the bands across the half circles the fibration is trivial.

## Main results

* `NormalSurfaces.SeifertBase.isFibrePower_of_mem_inner`
* `NormalSurfaces.SeifertBase.isFibrePower_of_mem_outer`
* `NormalSurfaces.SeifertBase.isFibrePower_of_mem_middle`
* `NormalSurfaces.SeifertBase.exists_push`: the push of the space of fibres.
* `NormalSurfaces.SeifertBase.exists_bandEmbedding`

This file contains auxiliary lemmas only.
-/

open Set Topology Bundle Manifold3
open scoped unitInterval
open FundamentalGroup (circleClass)

noncomputable section

namespace NormalSurfaces.SeifertBase

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}
  {j : HalfPlane → Quotient S.fibres}

/-- A closed curve whose projection shrinks to a point off the exceptional points has a power in
the class of the fibre. -/
theorem isFibrePower_of_null [LocallyPathConnectedSpace M] (γ : C(Circle, M))
    (H : C(Circle × I, Quotient S.fibres)) (h0 : ∀ s, H (s, 0) = S.fibreMk (γ s))
    (hH : ∀ q, H q ∉ exceptional S) {c : Quotient S.fibres} (h1 : ∀ s, H (s, 1) = c) :
    IsFibrePower S (circleClass γ) := by
  have := S.t2Space_fibreSpace
  obtain ⟨D, hD⟩ := exists_discChart S c
  exact isFibrePower_of_shrinks D γ H h0 (ContinuousMap.const _ 1)
    (fun s h => absurd rfl h) (fun s _ t => hH (s, t)) fun s => (h1 s).symm ▸ hD

variable {r : ℕ} (hj : IsOpenEmbedding j) (hE : exceptional S = range (j ∘ cone (r := r)))

include hj hE

/-- The exceptional points lie in the half discs only. -/
theorem notMem_exceptional_of_notMem_inner {z : HalfPlane}
    (hz : ∀ k : Fin r, z ≠ cone k) : j z ∉ exceptional S := by
  rw [hE]
  rintro ⟨k, hk⟩
  exact hz k (hj.injective hk).symm

/-- Over a half disc a projection shrinks into any disc chart at the centre, resting there. -/
theorem exists_shrink_into_discChart (γ : C(Circle, M)) {k : Fin r}
    (h : ∀ s, S.fibreMk (γ s) ∈ j '' inner k) (D : DiscChart S)
    (hD : j (cone k) ∈ interior (range D.disc)) :
    ∃ (χ : C(Circle, I)) (H : C(Circle × I, Quotient S.fibres)),
      (∀ s, H (s, 0) = S.fibreMk (γ s)) ∧ (∀ s, χ s ≠ 1 → ∀ t, H (s, t) = H (s, 0)) ∧
      (∀ s, χ s ≠ 0 → ∀ t, H (s, t) ∉ exceptional S) ∧
      (∀ s, H (s, 1) ∈ interior (range D.disc)) ∧
      ∀ s, S.fibreMk (γ s) = j (cone k) → χ s = 0 := by
  have := S.t2Space_fibreSpace
  choose z hz hzs using h
  have hzc : Continuous z := by
    refine hj.isInducing.continuous_iff.2 ?_
    exact (S.continuous_fibreMk.comp γ.continuous).congr fun s => (hzs s).symm
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage hj.continuous) (cone k) hD
  obtain ⟨η, hη, hηδ⟩ : ∃ η, 0 < η ∧ η < δ := ⟨δ / 2, by linarith, by linarith⟩
  let d : Circle → ℝ := fun s => ‖(z s : ℂ) - cone k‖
  have hd : Continuous d := ((continuous_subtype_val.comp hzc).sub continuous_const).norm
  let χ : C(Circle, I) := ⟨fun s => projIcc 0 1 zero_le_one (2 * d s / η - 1),
    continuous_projIcc.comp (((continuous_const.mul hd).div_const η).sub continuous_const)⟩
  let H : C(Circle × I, Quotient S.fibres) := ⟨fun q => j (shrink k hη (q.2, z q.1)),
    hj.continuous.comp ((continuous_shrink k hη).comp
      (continuous_snd.prodMk (hzc.comp continuous_fst)))⟩
  refine ⟨χ, H, fun s => ?_, fun s hs t => ?_, fun s hs t => ?_, fun s => ?_, fun s hs => ?_⟩
  · exact (congrArg j (shrink_zero k hη _)).trans (hzs s)
  · have hlt : d s ≤ η := by
      by_contra hle
      refine hs (projIcc_of_right_le zero_le_one ?_)
      rw [le_sub_iff_add_le, le_div_iff₀ hη]
      linarith [not_le.1 hle]
    have key : ∀ t, shrink k hη (t, z s) = z s := fun t => by
      obtain ⟨μ, -, -, he, h1, -⟩ := shrink_sub_cone k hη (t, z s)
      rw [h1 hlt, Complex.ofReal_one, one_mul, sub_left_inj] at he
      exact Subtype.ext he
    exact congrArg j ((key t).trans (key 0).symm)
  · refine notMem_exceptional_of_notMem_inner hj hE fun l he => ?_
    have hl : l = k := by
      by_contra hl
      exact (disjoint_inner hl).le_bot
        ⟨show radius l (cone l) < 3 / 8 by rw [radius_cone]; norm_num,
          he ▸ shrink_mem_inner k hη (q := (t, z s)) (hz s)⟩
    rw [hl] at he
    obtain ⟨μ, h0, -, hμ, -⟩ := shrink_sub_cone k hη (t, z s)
    rw [he, sub_self, eq_comm, mul_eq_zero, Complex.ofReal_eq_zero] at hμ
    refine hs (projIcc_of_le_left zero_le_one ?_)
    have : d s = 0 := by simp [d, hμ.resolve_left h0.ne']
    simp [this]
  · obtain ⟨μ, h0, -, he, -, h1⟩ := shrink_sub_cone k hη (1, z s)
    refine hball ?_
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, he, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg h0.le]
    exact (h1 rfl).trans_lt hηδ
  · have hz0 : z s = cone k := hj.injective ((hzs s).trans hs)
    exact projIcc_of_le_left zero_le_one (by simp [d, hz0])

/-- Over a half disc a projection shrinks into a disc chart at the centre, resting there. -/
theorem exists_shrink_of_mem_inner (γ : C(Circle, M)) {k : Fin r}
    (h : ∀ s, S.fibreMk (γ s) ∈ j '' inner k) :
    ∃ (D : DiscChart S) (χ : C(Circle, I)) (H : C(Circle × I, Quotient S.fibres)),
      (∀ s, H (s, 0) = S.fibreMk (γ s)) ∧ (∀ s, χ s ≠ 1 → ∀ t, H (s, t) = H (s, 0)) ∧
      (∀ s, χ s ≠ 0 → ∀ t, H (s, t) ∉ exceptional S) ∧
      (∀ s, H (s, 1) ∈ interior (range D.disc)) ∧
      ∀ s, S.fibreMk (γ s) = j (cone k) → χ s = 0 := by
  obtain ⟨D, hD⟩ := exists_discChart S (j (cone k))
  exact ⟨D, exists_shrink_into_discChart hj hE γ h D hD⟩

/-- **Closed curves over a half disc.** -/
theorem isFibrePower_of_mem_inner [LocallyPathConnectedSpace M] (γ : C(Circle, M)) {k : Fin r}
    (h : ∀ s, S.fibreMk (γ s) ∈ j '' inner k) : IsFibrePower S (circleClass γ) := by
  obtain ⟨D, χ, H, h0, hχ, hU, h1, -⟩ := exists_shrink_of_mem_inner hj hE γ h
  exact isFibrePower_of_shrinks D γ H h0 χ hχ hU h1

omit hE in
/-- The outer region of the space of fibres is open. -/
theorem isOpen_outerRegion :
    IsOpen (j '' {z | ∃ k : Fin r, radius k z ≤ 3 / 8})ᶜ := by
  have := S.t2Space_fibreSpace
  refine ((IsCompact.of_isClosed_subset (isCompact_closedInner (r := r)) ?_ ?_).image
    hj.continuous).isClosed.isOpen_compl
  · simp only [ofPred_exists]
    exact isClosed_iUnion_of_finite fun k => isClosed_le (continuous_radius k) continuous_const
  · rintro z ⟨k, hk⟩
    exact ⟨k, hk.trans (by norm_num)⟩

omit hE in
/-- The image of a point of the half plane in the outer region comes from its outer region. -/
theorem mem_outerRegion_iff {z : HalfPlane} :
    j z ∈ (j '' {z | ∃ k : Fin r, radius k z ≤ 3 / 8})ᶜ ↔ z ∈ outer r := by
  rw [mem_compl_iff, hj.injective.mem_set_image]
  simp only [mem_ofPred_eq, not_exists, not_le, outer]

omit hj in
/-- The outer region has no exceptional point. -/
theorem notMem_exceptional_of_mem_outerRegion {c : Quotient S.fibres}
    (hc : c ∈ (j '' {z | ∃ k : Fin r, radius k z ≤ 3 / 8})ᶜ) : c ∉ exceptional S := by
  rw [hE]
  rintro ⟨k, rfl⟩
  exact hc ⟨cone k, ⟨k, by rw [radius_cone]; norm_num⟩, rfl⟩

omit hE in
/-- **The push of the space of fibres**: it is the push of the half plane in the chart and fixes
everything else. -/
theorem exists_push : ∃ L : C(I × Quotient S.fibres, Quotient S.fibres),
    (∀ c, L (0, c) = c) ∧ (∀ t z, L (t, j z) = j (lift r (t, z))) ∧
      ∀ t c, c ∉ range j → L (t, c) = c := by
  classical
  have := S.t2Space_fibreSpace
  have : Nonempty HalfPlane := ⟨⟨0, le_rfl⟩⟩
  let back := (hj.toOpenPartialHomeomorph j).symm
  have hback : ∀ z, back (j z) = z := fun z => hj.toOpenPartialHomeomorph_left_inv
  let L : I × Quotient S.fibres → Quotient S.fibres := fun q =>
    if q.2 ∈ range j then j (lift r (q.1, back q.2)) else q.2
  have hLj : ∀ t z, L (t, j z) = j (lift r (t, z)) := fun t z => by
    simp only [L, if_pos (mem_range_self z), hback]
  have hL : Continuous L := by
    set K := j '' {z | ∃ k : Fin r, radius k z ≤ 7 / 16}
    have hK : IsClosed K := (isCompact_closedInner.image hj.continuous).isClosed
    have hout : ∀ q : I × Quotient S.fibres, q.2 ∉ K → L q = q.2 := by
      rintro ⟨t, c⟩ hc
      by_cases hcj : c ∈ range j
      · obtain ⟨z, rfl⟩ := hcj
        rw [hLj, lift_eq_self fun k => le_of_not_ge fun hk => hc ⟨z, ⟨k, hk⟩, rfl⟩]
      · exact if_neg hcj
    refine continuous_iff_continuousAt.2 fun q => ?_
    by_cases hq : q.2 ∈ K
    · have hU : IsOpen (Prod.snd ⁻¹' range j : Set (I × Quotient S.fibres)) :=
        hj.isOpen_range.preimage continuous_snd
      refine ContinuousOn.continuousAt ?_ (hU.mem_nhds (image_subset_range _ _ hq))
      refine ContinuousOn.congr ?_ fun p hp => if_pos hp
      refine (hj.continuous.comp continuous_lift).comp_continuousOn
        (continuous_fst.continuousOn.prodMk
          (back.continuousOn.comp continuous_snd.continuousOn fun p hp => ?_))
      simpa [back] using hp
    · exact continuous_snd.continuousAt.congr (Filter.eventually_of_mem
        ((hK.isOpen_compl.preimage continuous_snd).mem_nhds hq) fun p hp => (hout p hp).symm)
  refine ⟨⟨L, hL⟩, fun c => ?_, hLj, fun t c hc => if_neg hc⟩
  by_cases hc : c ∈ range j
  · obtain ⟨z, rfl⟩ := hc
    exact (hLj 0 z).trans (by rw [lift_zero])
  · exact if_neg hc

/-- Over the outer region a projection that bounds shrinks to a point off the exceptional
points. -/
theorem exists_homotopy_const_of_mem_outer (γ : C(Circle, M))
    (h : ∀ s, S.fibreMk (γ s) ∈ (j '' {z | ∃ k : Fin r, radius k z ≤ 3 / 8})ᶜ)
    (hnull : ContinuousMap.Nullhomotopic
      ((⟨S.fibreMk, S.continuous_fibreMk⟩ : C(M, Quotient S.fibres)).comp γ)) :
    ∃ H : C(Circle × I, Quotient S.fibres), (∀ s, H (s, 0) = S.fibreMk (γ s)) ∧
      (∀ q, H q ∉ exceptional S) ∧ ∃ c, ∀ s, H (s, 1) = c := by
  have := S.t2Space_fibreSpace
  set O := (j '' {z | ∃ k : Fin r, radius k z ≤ 3 / 8})ᶜ
  obtain ⟨L, hL0, hLj, hLout⟩ := exists_push (r := r) hj
  have hL : Continuous L := L.continuous
  have hLO : ∀ t, ∀ c ∈ O, L (t, c) ∈ O := fun t c hc => by
    by_cases hcj : c ∈ range j
    · obtain ⟨z, rfl⟩ := hcj
      rw [hLj, mem_outerRegion_iff hj]
      exact lift_mem_outer (q := (t, z)) ((mem_outerRegion_iff hj).1 hc)
    · rwa [hLout t c hcj]
  have hL1 : ∀ c, L (1, c) ∈ O := fun c => by
    by_cases hcj : c ∈ range j
    · obtain ⟨z, rfl⟩ := hcj
      rw [hLj, mem_outerRegion_iff hj]
      exact lift_one_mem_outer z
    · rw [hLout 1 c hcj]
      exact fun hc => hcj (image_subset_range _ _ hc)
  -- inside the region the projection is homotopic to a constant curve
  let c₀ : C(Circle, O) := ⟨fun s => ⟨S.fibreMk (γ s), h s⟩,
    (S.continuous_fibreMk.comp γ.continuous).subtype_mk _⟩
  let push : C(Quotient S.fibres, O) := ⟨fun c => ⟨L (1, c), hL1 c⟩,
    (hL.comp (Continuous.prodMk_right 1)).subtype_mk _⟩
  obtain ⟨c, hc⟩ := hnull
  have h1 : c₀.Homotopic (push.comp
      ((⟨S.fibreMk, S.continuous_fibreMk⟩ : C(M, Quotient S.fibres)).comp γ)) :=
    ⟨{ toFun := fun q => ⟨L (q.1, c₀ q.2), hLO _ _ (c₀ q.2).2⟩
       continuous_toFun := (hL.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp (c₀.continuous.comp continuous_snd)))).subtype_mk _
       map_zero_left := fun s => Subtype.ext (hL0 _)
       map_one_left := fun s => rfl }⟩
  obtain ⟨F⟩ := h1.trans ((ContinuousMap.Homotopic.refl push).comp hc)
  let H : C(Circle × I, Quotient S.fibres) := ⟨fun q => (F (q.2, q.1) : O),
    continuous_subtype_val.comp (F.continuous.comp (continuous_snd.prodMk continuous_fst))⟩
  refine ⟨H, fun s => ?_,
    fun q => notMem_exceptional_of_mem_outerRegion hE (F (q.2, q.1)).2,
    (push c : Quotient S.fibres), fun s => ?_⟩
  · show ((F (0, s) : O) : Quotient S.fibres) = _
    rw [F.apply_zero]
    rfl
  · show ((F (1, s) : O) : Quotient S.fibres) = _
    rw [F.apply_one]
    rfl

/-- **Closed curves over the outer region.** -/
theorem isFibrePower_of_mem_outer [LocallyPathConnectedSpace M] (γ : C(Circle, M))
    (h : ∀ s, S.fibreMk (γ s) ∈ (j '' {z | ∃ k : Fin r, radius k z ≤ 3 / 8})ᶜ)
    (hnull : ContinuousMap.Nullhomotopic
      ((⟨S.fibreMk, S.continuous_fibreMk⟩ : C(M, Quotient S.fibres)).comp γ)) :
    IsFibrePower S (circleClass γ) := by
  obtain ⟨H, h0, hH, _, h1⟩ := exists_homotopy_const_of_mem_outer hj hE γ h hnull
  exact isFibrePower_of_null γ H h0 hH h1

omit hj hE in
/-- The bands reach no point over a centre. -/
theorem bands_ne_cone (q : (Fin r × Icc (-1 : ℝ) 1) × ℝ) (k : Fin r) :
    bands r q ≠ cone k := by
  intro e
  obtain ⟨l, hl⟩ : bands r q ∈ {z | ∃ l : Fin r, radius l z ∈ Ioo (1 / 4 : ℝ) (1 / 2)} :=
    isOpenEmbedding_bands.2 ▸ mem_range_self q
  have hk : radius k (bands r q) = 1 / 8 := by rw [e, radius_cone]
  obtain rfl : k = l := eq_of_radius_lt (by rw [hk]; norm_num) hl.2
  rw [hk] at hl
  linarith [hl.1]

/-- Over the half circles a projection shrinks to a point off the exceptional points. -/
theorem exists_homotopy_const_of_mem_middle (γ : C(Circle, M))
    (h : ∀ s, S.fibreMk (γ s) ∈ range fun a => j (bands r (a, 0))) :
    ∃ H : C(Circle × I, Quotient S.fibres), (∀ s, H (s, 0) = S.fibreMk (γ s)) ∧
      (∀ q, H q ∉ exceptional S) ∧ ∃ c, ∀ s, H (s, 1) = c := by
  have := S.t2Space_fibreSpace
  choose a ha using h
  have hf : IsEmbedding fun a : Fin r × Icc (-1 : ℝ) 1 => j (bands r (a, 0)) :=
    hj.isEmbedding.comp (isOpenEmbedding_bands.1.isEmbedding.comp (isEmbedding_prodMkLeft _))
  have hac : Continuous a := hf.isInducing.continuous_iff.2
    ((S.continuous_fibreMk.comp γ.continuous).congr fun s => (ha s).symm)
  let u : Circle × I → Icc (-1 : ℝ) 1 := fun q => ⟨(1 - (q.2 : ℝ)) * (a q.1).2, by
    have h1 := (a q.1).2.2.1
    have h2 := (a q.1).2.2.2
    have h3 := q.2.2.1
    have h4 := q.2.2.2
    constructor <;> nlinarith⟩
  have hu : Continuous u := Continuous.subtype_mk (((continuous_const.sub
    (continuous_subtype_val.comp continuous_snd))).mul
      (continuous_subtype_val.comp (continuous_snd.comp (hac.comp continuous_fst)))) _
  let H : C(Circle × I, Quotient S.fibres) :=
    ⟨fun q => j (bands r (((a q.1).1, u q), 0)), hj.continuous.comp
      (isOpenEmbedding_bands.1.continuous.comp
        (((continuous_fst.comp (hac.comp continuous_fst)).prodMk hu).prodMk continuous_const))⟩
  refine ⟨H, fun s => ?_, fun q => notMem_exceptional_of_notMem_inner hj hE (bands_ne_cone _),
    j (bands r (((a 1).1, ⟨0, by norm_num⟩), 0)), fun s => ?_⟩
  · refine (congrArg (fun p => j (bands r (p, 0)))
      (show ((a s).1, u (s, 0)) = a s from Prod.ext rfl (Subtype.ext ?_))).trans (ha s)
    simp [u]
  · refine congrArg (fun p => j (bands r (p, 0))) (Prod.ext ?_ (Subtype.ext ?_))
    · exact PreconnectedSpace.constant inferInstance (f := fun s => (a s).1)
        (continuous_fst.comp hac)
    · simp [u]

/-- **Closed curves over the half circles.** -/
theorem isFibrePower_of_mem_middle [LocallyPathConnectedSpace M] (γ : C(Circle, M))
    (h : ∀ s, S.fibreMk (γ s) ∈ range fun a => j (bands r (a, 0))) :
    IsFibrePower S (circleClass γ) := by
  obtain ⟨H, h0, hH, _, h1⟩ := exists_homotopy_const_of_mem_middle hj hE γ h
  exact isFibrePower_of_null γ H h0 hH h1

/-- **The fibration over the bands is trivial.** -/
theorem exists_bandEmbedding :
    ∃ e : ((Fin r × Icc (-1 : ℝ) 1) × ℝ) × Circle → M, IsOpenEmbedding e ∧
      range e = S.fibreMk ⁻¹' range (j ∘ bands r) ∧
        ∀ q, S.fibreMk (e q) = j (bands r q.1) := by
  have := S.isOrientableManifold.t2Space
  let f : Fin r → ℝ × ℝ → Quotient S.fibres := fun k p =>
    j (bands r ((k, projIcc (-1) 1 (by norm_num) p.1), p.2))
  have hf : ∀ k, Continuous (f k) := fun k => hj.continuous.comp
    (isOpenEmbedding_bands.1.continuous.comp
      ((continuous_const.prodMk (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd))
  have key : ∀ k, ∃ (Φ : M × (ℝ × ℝ) → Circle) (Ψ : (ℝ × ℝ) × Circle → M),
      IsTrivialPullback S.fibreMk (f k) univ Φ Ψ := fun k => by
    refine exists_isTrivialPullback_univ fun b => ?_
    obtain ⟨t, ht⟩ := exists_trivializations S
      ⟨f k b, notMem_exceptional_of_notMem_inner hj hE (bands_ne_cone _)⟩
    refine ⟨f k ⁻¹' t.baseSet, (t.open_baseSet.preimage (hf k)).mem_nhds ht,
      fun x => (t x.1).2, fun q => t.invFun (f k q.1, q.2), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · exact continuous_snd.comp_continuousOn (t.continuousOn_toFun.comp continuous_fst.continuousOn
        (fun x hx => t.mem_source.2 (hx.2.symm ▸ hx.1) :
          MapsTo Prod.fst {x : M × (ℝ × ℝ) | x.2 ∈ f k ⁻¹' t.baseSet ∧
            S.fibreMk x.1 = f k x.2} t.source))
    · exact t.continuousOn_invFun.comp
        (((hf k).comp continuous_fst).prodMk continuous_snd).continuousOn
        fun q hq => t.mem_target.2 hq.1
    · exact fun b hb v => t.proj_symm_apply' hb
    · exact fun b hb v => by
        show (t (t.invFun (f k b, v))).2 = v
        rw [show t (t.invFun (f k b, v)) = (f k b, v) from t.apply_symm_apply' hb]
    · intro x b hb hx
      show t.invFun (f k b, (t x).2) = x
      rw [← hx]
      exact t.symm_apply_mk_proj (t.mem_source.2 (hx ▸ hb))
  choose Φ Ψ hΨ using key
  let e : ((Fin r × Icc (-1 : ℝ) 1) × ℝ) × Circle → M := fun q =>
    Ψ q.1.1.1 (((q.1.1.2 : ℝ), q.1.2), q.2)
  have hfk : ∀ q : (Fin r × Icc (-1 : ℝ) 1) × ℝ,
      f q.1.1 ((q.1.2 : ℝ), q.2) = j (bands r q) := fun q => by
    simp only [f, projIcc_val]
  have hΨc : Continuous fun p : Fin r × ((ℝ × ℝ) × Circle) => Ψ p.1 p.2 :=
    continuous_prod_of_discrete_left.2 fun k => by
      simpa [continuousOn_univ] using (hΨ k).continuousOn_param
  have he : Continuous e := hΨc.comp (g := fun p : Fin r × ((ℝ × ℝ) × Circle) => Ψ p.1 p.2)
    (f := fun q : ((Fin r × Icc (-1 : ℝ) 1) × ℝ) × Circle =>
      (q.1.1.1, (((q.1.1.2 : ℝ), q.1.2), q.2))) (by fun_prop)
  have hp : ∀ q, S.fibreMk (e q) = j (bands r q.1) := fun q =>
    ((hΨ _).proj_param _ (mem_univ _) _).trans (hfk q.1)
  obtain ⟨h1, h2⟩ := isOpenEmbedding_of_comp_eq S.continuous_fibreMk
    (hj.comp isOpenEmbedding_bands.1) he hp
    (fun q v v' hv => by
      rw [← (hΨ q.1.1).coord_param _ (mem_univ _) v, ← (hΨ q.1.1).coord_param _ (mem_univ _) v']
      exact congrArg (fun x => Φ q.1.1 (x, _)) hv)
    fun q x hx => ⟨Φ q.1.1 (x, ((q.1.2 : ℝ), q.2)),
      (hΨ q.1.1).param_coord x _ (mem_univ _) (hx.trans (hfk q).symm)⟩
  exact ⟨e, h1, h2, hp⟩

end NormalSurfaces.SeifertBase
