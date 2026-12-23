import Canon.Lemmas.Port.Knot.Alexander.DefiningFunction
import Canon.Lemmas.Port.Manifold.GenericHeight
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# A generic height on a compact surface in space

For almost every linear change of the height of `ℂ × ℝ` a compact surface given by a defining
function has finitely many critical points of the height, at different heights.

## Main results

* `Port.Alexander.exists_linearEquiv_generic`
-/

noncomputable section

open Set Filter Function Module MeasureTheory Port.GenericHeight
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Port.Alexander

/-- The space with the inner product of the coordinates. -/
private abbrev G := WithLp 2 (ℂ × ℝ)

/-- The change to the coordinates with an inner product. -/
private abbrev toInner : (ℂ × ℝ) →L[ℝ] G :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).symm : (ℂ × ℝ) →L[ℝ] G)

namespace DefiningFunction

variable {S : Set (ℂ × ℝ)} (u : DefiningFunction S)

/-- Near each of its points the surface is parametrised by the kernel of the differential there,
and a linear projection inverts the parametrisation. -/
lemma exists_parametrisation {x : ℂ × ℝ} (hx : x ∈ S) :
    ∃ (π : (ℂ × ℝ) →L[ℝ] (fderiv ℝ u.toFun x).ker) (W : (fderiv ℝ u.toFun x).ker → ℂ × ℝ)
      (O : Set (fderiv ℝ u.toFun x).ker) (N : Set (ℂ × ℝ)),
      IsOpen O ∧ IsOpen N ∧ x ∈ N ∧ ContDiffOn ℝ 2 W O ∧
      (∀ y ∈ O, W y ∈ S ∧ Injective (fderiv ℝ W y)) ∧
      ∀ p ∈ S ∩ N, π p ∈ O ∧ W (π p) = p := by
  have hd : HasFDerivAt u.toFun (fderiv ℝ u.toFun x) x :=
    ((u.contDiffAt (u.subset_dom hx)).differentiableAt (by simp)).hasFDerivAt
  set L := fderiv ℝ u.toFun x
  obtain ⟨v₀, hv₀⟩ : ∃ v, L v = 1 := by
    obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
      by_contra! h
      exact u.fderiv_ne_zero x hx (ContinuousLinearMap.ext fun v => h v)
    exact ⟨(L v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩
  let π : (ℂ × ℝ) →L[ℝ] L.ker :=
    (ContinuousLinearMap.id ℝ _ - L.smulRight v₀).codRestrict L.ker
      fun p => by simp [LinearMap.mem_ker, hv₀]
  have hπ : ∀ p, (π p : ℂ × ℝ) = p - L p • v₀ := fun p => rfl
  have hLk : ∀ k : L.ker, L (k : ℂ × ℝ) = 0 := fun k => k.2
  let e : (ℂ × ℝ) ≃L[ℝ] (L.ker × ℝ) :=
    ContinuousLinearEquiv.equivOfInverse (π.prod L)
      ((Submodule.subtypeL L.ker).comp (ContinuousLinearMap.fst ℝ _ _) +
        (ContinuousLinearMap.snd ℝ _ _).smulRight v₀)
      (fun p => by simp [hπ])
      (fun q => by
        refine Prod.ext (Subtype.ext ?_) ?_ <;> simp [hπ, hLk, hv₀])
  let Ψ : ℂ × ℝ → L.ker × ℝ := fun p => (π p, u.toFun p)
  have hΨ : ContDiffAt ℝ ∞ Ψ x :=
    π.contDiff.contDiffAt.prodMk (u.contDiffAt (u.subset_dom hx))
  have hd' : HasFDerivAt Ψ (e : (ℂ × ℝ) →L[ℝ] (L.ker × ℝ)) x := π.hasFDerivAt.prodMk hd
  let P := hΨ.toOpenPartialHomeomorph Ψ hd' (by simp)
  have hxP : x ∈ P.source := hΨ.mem_toOpenPartialHomeomorph_source hd' (by simp)
  have hinv : ContDiffAt ℝ ∞ P.symm (Ψ x) := hΨ.to_localInverse hd' (by simp)
  obtain ⟨V, hVsub, hV, hxV⟩ := _root_.mem_nhds_iff.1 ((hinv.of_le (WithTop.coe_le_coe.2 le_top : (2 : WithTop ℕ∞) ≤ ∞)).eventually (by simp))
  let T : Set (L.ker × ℝ) := (P.target ∩ P.symm ⁻¹' u.dom) ∩ V
  have hT : IsOpen T := (P.isOpen_inter_preimage_symm u.isOpen_dom).inter hV
  let O : Set L.ker := (fun k => (k, (0 : ℝ))) ⁻¹' T
  let W : L.ker → ℂ × ℝ := fun k => P.symm (k, 0)
  have hO : IsOpen O := hT.preimage (by fun_prop)
  have hW : ContDiffOn ℝ 2 W O := fun k hk => by
    refine (ContDiffAt.comp k ?_ (contDiff_id.prodMk contDiff_const).contDiffAt).contDiffWithinAt
    simpa using hVsub hk.2
  have hxT : Ψ x ∈ T := ⟨⟨hΨ.image_mem_toOpenPartialHomeomorph_target hd' (by simp),
    show P.symm (Ψ x) ∈ u.dom from (P.left_inv hxP).symm ▸ u.subset_dom hx⟩, hxV⟩
  refine ⟨π, W, O, (P.source ∩ Ψ ⁻¹' T) ∩ u.dom, hO,
    (P.isOpen_inter_preimage hT).inter u.isOpen_dom, ⟨⟨hxP, hxT⟩, u.subset_dom hx⟩, hW,
    fun y hy => ?_, fun p hp => ?_⟩
  · have hP : Ψ (W y) = (y, 0) := P.right_inv hy.1.1
    refine ⟨(u.mem_iff _ hy.1.2).2 (congrArg Prod.snd hP), ?_⟩
    have hπW : (fun z => π (W z)) =ᶠ[𝓝 y] id :=
      eventually_of_mem (hO.mem_nhds hy) fun z hz => congrArg Prod.fst (P.right_inv hz.1.1)
    have h1 : HasFDerivAt (fun z => π (W z)) (π.comp (fderiv ℝ W y)) y :=
      π.hasFDerivAt.comp y
        ((hW.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hy)).hasFDerivAt
    have h2 := h1.unique ((hasFDerivAt_id y).congr_of_eventuallyEq hπW)
    refine fun a b h => ?_
    simpa using (DFunLike.congr_fun h2 a).symm.trans
      ((congrArg π h).trans (DFunLike.congr_fun h2 b))
  · obtain ⟨hpS, ⟨hpP, hpT⟩, hpdom⟩ := hp
    have hP : Ψ p = (π p, 0) := Prod.ext rfl ((u.mem_iff p hpdom).1 hpS)
    refine ⟨show (π p, (0 : ℝ)) ∈ T from hP ▸ hpT, ?_⟩
    show P.symm (π p, 0) = p
    rw [← hP]
    exact P.left_inv hpP

end DefiningFunction

/-- The height plus the linear function of a vector. -/
def tiltedHeight (b : G) : (ℂ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ ℂ ℝ + (innerSL ℝ b).comp toInner

variable {S : Set (ℂ × ℝ)}

/-- A linear change of the height of a compact surface makes its critical points finitely many,
at different heights. -/
theorem exists_linearEquiv_generic (u : DefiningFunction S) (hS : IsCompact S) :
    ∃ Φ : (ℂ × ℝ) ≃L[ℝ] (ℂ × ℝ),
      {x ∈ Φ.toDiffeomorph '' S | (u.map Φ.toDiffeomorph).IsCritical x}.Finite ∧
      ∀ x ∈ Φ.toDiffeomorph '' S, ∀ y ∈ Φ.toDiffeomorph '' S, x.2 = y.2 →
        (u.map Φ.toDiffeomorph).IsCritical x → (u.map Φ.toDiffeomorph).IsCritical y → x = y := by
  choose! π W O N hO hN hxN hW hWS hcov using fun x (hx : x ∈ S) => u.exists_parametrisation hx
  obtain ⟨t, htS, htfin, hcovS⟩ := hS.elim_finite_subcover_image hN
    fun x hx => mem_iUnion₂.2 ⟨x, hx, hxN x hx⟩
  have htS' : ∀ i : t, (i : ℂ × ℝ) ∈ S := fun i => htS i.2
  have := htfin.to_subtype
  borelize G
  let μ : Measure G := (stdOrthonormalBasis ℝ G).toBasis.addHaar
  let h₀ : ∀ i : t, (fderiv ℝ u.toFun (i : ℂ × ℝ)).ker → ℝ := fun i y => (W i y).2
  let E : ∀ i : t, (fderiv ℝ u.toFun (i : ℂ × ℝ)).ker → G := fun i y => toInner (W i y)
  have hWi : ∀ i : t, ContDiffOn ℝ 2 (W i) (O i) := fun i => hW i (htS' i)
  have hU : ∀ i : t, ContDiffOn ℝ 2 (h₀ i) (O i) := fun i =>
    contDiff_snd.comp_contDiffOn (hWi i)
  have hE : ∀ i : t, ContDiffOn ℝ 2 (E i) (O i) := fun i =>
    (toInner : (ℂ × ℝ) →L[ℝ] G).contDiff.comp_contDiffOn (hWi i)
  have hdW : ∀ i : t, ∀ y ∈ O i, HasFDerivAt (W i) (fderiv ℝ (W i) y) y := fun i y hy =>
    (((hWi i).differentiableOn two_ne_zero).differentiableAt
      ((hO i (htS' i)).mem_nhds hy)).hasFDerivAt
  have hinj : ∀ i : t, ∀ y ∈ O i, Injective (fderiv ℝ (E i) y) := fun i y hy => by
    have hd : HasFDerivAt (E i) ((toInner : (ℂ × ℝ) →L[ℝ] G).comp (fderiv ℝ (W i) y)) y :=
      (toInner : (ℂ × ℝ) →L[ℝ] G).hasFDerivAt.comp y (hdW i y hy)
    rw [hd.fderiv]
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).symm.injective.comp (hWS i (htS' i) y hy).2
  let B₁ : t → Set G := fun i => {b | ∃ y ∈ O i, diff (h₀ i) (E i) b y = 0 ∧
    ¬ Injective (fderiv ℝ (diff (h₀ i) (E i) b) y)}
  let B₂ : t → t → Set G := fun i j => {b | ∃ y ∈ O i, ∃ y' ∈ O j, E i y ≠ E j y' ∧
    diff (h₀ i) (E i) b y = 0 ∧ Injective (fderiv ℝ (diff (h₀ i) (E i) b) y) ∧
    diff (h₀ j) (E j) b y' = 0 ∧ Injective (fderiv ℝ (diff (h₀ j) (E j) b) y') ∧
    height (h₀ i) (E i) b y = height (h₀ j) (E j) b y'}
  have hnull : μ ((⋃ i, B₁ i) ∪ ⋃ i, ⋃ j, B₂ i j) = 0 := measure_union_null
    (measure_iUnion_null fun i => null_degenerate μ (hO i (htS' i)) (hU i) (hE i) (hinj i))
    (measure_iUnion_null fun i => measure_iUnion_null fun j =>
      null_equal_values μ (hO i (htS' i)) (hU i) (hE i) (hinj i) (hO j (htS' j)) (hU j) (hE j)
        (hinj j))
  have hopen : IsOpen {b : G | tiltedHeight b (0, 1) ≠ 0} :=
    isOpen_ne_fun (by simp only [tiltedHeight]; fun_prop) continuous_const
  obtain ⟨b, hb, hgood⟩ := Skein.exists_mem_notMem_of_null μ hopen
    ⟨0, by simp [tiltedHeight]⟩ hnull
  simp only [mem_union, mem_iUnion, not_or, not_exists] at hgood
  set l := tiltedHeight b
  let c := l (0, 1)
  have hc : c ≠ 0 := hb
  have hl : ∀ p : ℂ × ℝ, l p = l (p.1, 0) + p.2 * c := fun p => by
    conv_lhs => rw [show p = (p.1, 0) + p.2 • ((0 : ℂ), (1 : ℝ)) by simp]
    rw [map_add, map_smul, smul_eq_mul]
  let Φ : (ℂ × ℝ) ≃L[ℝ] (ℂ × ℝ) :=
    ContinuousLinearEquiv.equivOfInverse ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod l)
      ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod (c⁻¹ • (ContinuousLinearMap.snd ℝ ℂ ℝ -
        l.comp ((ContinuousLinearMap.inl ℝ ℂ ℝ).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)))))
      (fun p => by
        refine Prod.ext rfl ?_
        simp [hl p]
        field_simp)
      (fun p => by
        refine Prod.ext rfl ?_
        simp only [ContinuousLinearMap.prod_apply]
        rw [hl]
        simp
        field_simp
        ring)
  have hΦ : ∀ p, (Φ p).2 = l p := fun p => rfl
  have hcrit : ∀ x ∈ S, (u.map Φ.toDiffeomorph).IsCritical (Φ x) →
      ∀ v, fderiv ℝ u.toFun x v = 0 → l v = 0 := by
    intro x hx h v hv
    have hd : HasFDerivAt (fun y => u.toFun (Φ.symm y))
        ((fderiv ℝ u.toFun x).comp (Φ.symm : (ℂ × ℝ) →L[ℝ] ℂ × ℝ)) (Φ x) := by
      refine HasFDerivAt.comp (Φ x) ?_ Φ.symm.hasFDerivAt
      rw [Φ.symm_apply_apply]
      exact ((u.contDiffAt (u.subset_dom hx)).differentiableAt (by simp)).hasFDerivAt
    have h' : ∀ a : ℂ, fderiv ℝ u.toFun x (Φ.symm (a, 0)) = 0 := fun a => by
      have := h a
      rwa [show (u.map Φ.toDiffeomorph).toFun = fun y => u.toFun (Φ.symm y) from rfl,
        hd.fderiv] at this
    by_contra hlv
    refine u.fderiv_ne_zero x hx (ContinuousLinearMap.ext fun w => ?_)
    have e : fderiv ℝ u.toFun x (w - (l w / l v) • v) = 0 := by
      have := h' (Φ (w - (l w / l v) • v)).1
      rwa [show ((Φ (w - (l w / l v) • v)).1, (0 : ℝ)) = Φ (w - (l w / l v) • v) from
        Prod.ext rfl (by simp [hΦ, hlv]), Φ.symm_apply_apply] at this
    simpa [hv] using e
  -- at a critical point the differential in every chart vanishes
  have hdiff : ∀ i : t, ∀ y ∈ O i, (u.map Φ.toDiffeomorph).IsCritical (Φ (W i y)) →
      diff (h₀ i) (E i) b y = 0 := fun i y hy h => by
    refine ContinuousLinearMap.ext fun v => ?_
    have hk : fderiv ℝ u.toFun (W i y) (fderiv ℝ (W i) y v) = 0 := by
      have h1 := ((u.contDiffAt (u.subset_dom (hWS i (htS' i) y hy).1)).differentiableAt
        (by simp)).hasFDerivAt.comp y (hdW i y hy)
      have h2 : u.toFun ∘ W i =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
        eventually_of_mem ((hO i (htS' i)).mem_nhds hy) fun z hz =>
          (u.mem_iff _ (u.subset_dom (hWS i (htS' i) z hz).1)).1 (hWS i (htS' i) z hz).1
      exact DFunLike.congr_fun (h1.unique ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq h2)) v
    have := hcrit _ (hWS i (htS' i) y hy).1 h _ hk
    have hd₁ : HasFDerivAt (E i) ((toInner : (ℂ × ℝ) →L[ℝ] G).comp (fderiv ℝ (W i) y)) y :=
      (toInner : (ℂ × ℝ) →L[ℝ] G).hasFDerivAt.comp y (hdW i y hy)
    have hd₂ : HasFDerivAt (h₀ i) ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp (fderiv ℝ (W i) y)) y :=
      (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp y (hdW i y hy)
    rw [diff, _root_.add_apply, pairing_apply, hd₁.fderiv, hd₂.fderiv]
    simpa [l, tiltedHeight] using this
  have hnd : ∀ i : t, ∀ y ∈ O i, diff (h₀ i) (E i) b y = 0 →
      Injective (fderiv ℝ (diff (h₀ i) (E i) b) y) := fun i y hy h => by
    by_contra hn
    exact hgood.1 i ⟨y, hy, h, hn⟩
  have hheight : ∀ i : t, ∀ y, height (h₀ i) (E i) b y = (Φ (W i y)).2 := fun i y => rfl
  refine ⟨Φ, ?_, ?_⟩
  · have hloc : ∀ x ∈ S, ∃ V ∈ 𝓝[S] x, ∀ p ∈ V,
        (u.map Φ.toDiffeomorph).IsCritical (Φ p) → p = x := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcovS hx)
      obtain ⟨hy₀, hWy⟩ := hcov i (htS hi) x ⟨hx, hxi⟩
      have hC : ContDiffOn ℝ 1 (diff (h₀ ⟨i, hi⟩) (E ⟨i, hi⟩) b) (O i) :=
        ((hU ⟨i, hi⟩).fderiv_of_isOpen (hO i (htS hi)) le_rfl).add
          ((pairing b).contDiff.comp_contDiffOn
            ((hE ⟨i, hi⟩).fderiv_of_isOpen (hO i (htS hi)) le_rfl))
      have hCat := hC.contDiffAt ((hO i (htS hi)).mem_nhds hy₀)
      have hev : ∀ᶠ y in 𝓝[≠] (π i x), diff (h₀ ⟨i, hi⟩) (E ⟨i, hi⟩) b y ≠ 0 := by
        rcases eq_or_ne (diff (h₀ ⟨i, hi⟩) (E ⟨i, hi⟩) b (π i x)) 0 with h0 | h0
        · obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith
            (fderiv ℝ (diff (h₀ ⟨i, hi⟩) (E ⟨i, hi⟩) b) (π i x)).toLinearMap
            (LinearMap.ker_eq_bot.2 (hnd ⟨i, hi⟩ _ hy₀ h0))
          exact (hCat.differentiableAt (by simp)).hasFDerivAt.eventually_ne ⟨K, hK⟩
        · exact (hCat.continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds
      rw [eventually_nhdsWithin_iff] at hev
      refine ⟨{p | p ∈ S ∩ N i ∧ (π i p ≠ π i x → diff (h₀ ⟨i, hi⟩) (E ⟨i, hi⟩) b (π i p) ≠ 0)},
        ?_, fun p hp hcr => ?_⟩
      · filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds ((hN i (htS hi)).mem_nhds hxi),
          ((π i).continuous.tendsto x).mono_left nhdsWithin_le_nhds |>.eventually hev]
          with p h1 h2 h3
        exact ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨hpO, hpW⟩ := hcov i (htS hi) p hp.1
      by_contra hne
      refine hp.2 (fun e => hne (by rw [← hpW, e, hWy])) (hdiff ⟨i, hi⟩ _ hpO ?_)
      simpa [hpW] using hcr
    choose! V hV hVx using hloc
    obtain ⟨s, hs, hscov⟩ := hS.elim_nhdsWithin_subcover V hV
    refine (s.finite_toSet.image Φ).subset ?_
    rintro _ ⟨⟨p, hp, rfl⟩, hpc⟩
    obtain ⟨x, hxs, hpx⟩ := mem_iUnion₂.1 (hscov hp)
    exact ⟨x, hxs, congrArg Φ (hVx x (hs x hxs) p hpx hpc).symm⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he hcx hcy
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcovS hx)
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 (hcovS hy)
    obtain ⟨hyO, hyW⟩ := hcov j (htS hj) y ⟨hy, hyj⟩
    obtain ⟨hxO, hxW⟩ := hcov i (htS hi) x ⟨hx, hxi⟩
    have dx := hdiff ⟨i, hi⟩ _ hxO (by simpa [hxW] using hcx)
    have dy := hdiff ⟨j, hj⟩ _ hyO (by simpa [hyW] using hcy)
    by_contra hne
    refine hgood.2 ⟨i, hi⟩ ⟨j, hj⟩ ⟨π i x, hxO, π j y, hyO, fun hEq => hne ?_, dx,
      hnd ⟨i, hi⟩ _ hxO dx, dy, hnd ⟨j, hj⟩ _ hyO dy, ?_⟩
    · simp only [E, hxW, hyW] at hEq
      exact congrArg Φ ((WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).symm.injective hEq)
    · rw [hheight, hheight, hxW, hyW]
      exact he

end Port.Alexander

end
