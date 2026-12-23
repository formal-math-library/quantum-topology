import Canon.Lemmas.Links3.Proofs.Skein.TangleThickening
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.Germs
import Canon.Lemmas.Skein.Wall.FramingHomotopy
import Canon.Lemmas.Skein.Wall.FramingSide
import Canon.Lemmas.Skein.Wall.GermOfTangle
import Canon.Lemmas.Skein.Wall.ReparamParam
import Canon.Lemmas.Skein.Wall.ThinIsotopic

/-!
# Thickenings of framed tangles

Framed loops and arcs of a thickened surface, the arcs with vertical framing at their ends, are the
cores of embedded annuli and rectangles which point in the direction of the framing.  All these
bands are isotopic, and bands along isotopic framed tangles are isotopic.

## Main results

* `Published3.Links.Tangles.IsFramedTangle.exists_isAlong`,
  `Published3.Links.Tangles.exists_isThickening`: framed tangles have thickenings.
* `Published3.Links.Tangles.isotopicB_of_isAlong`,
  `Published3.Links.Tangles.IsThickening.isotopicB`: all thickenings of one tangle are isotopic.
* `Published3.Links.Tangles.isotopicB_of_family`,
  `Published3.Links.Tangles.IsThickening.isotopicB_of_isotopyStep`: isotopies thicken.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Canon.Skein Skein.KRel

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {X : Set F} {L : Type*} {n m : ℕ} {loop : Fin n → ℝ → FramedPoint F}
  {arc : Fin m → ℝ → FramedPoint F} {c c' : Fin n → ℝ × ℝ → F × ℝ} {a a' : Fin m → ℝ × ℝ → F × ℝ}

/-- The cores of the annuli along framed loops are the loops. -/
theorem IsAlong.loop_core (h : IsAlong loop arc c a) (i : Fin n) (t : ℝ) :
    c i (t, 0) = (loop i t).proj := by
  obtain ⟨κ, -, h⟩ := h.loop i t
  exact congrArg Bundle.TotalSpace.proj h

/-- The cores of the rectangles along framed arcs are the arcs. -/
theorem IsAlong.arc_core (h : IsAlong loop arc c a) (j : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    a j (t, 0) = (arc j t).proj := by
  obtain ⟨κ, -, h⟩ := h.arc j t ht
  exact congrArg Bundle.TotalSpace.proj h

/-- Running along framed loops and arcs depends on the arcs on `[0, 1]` only. -/
theorem IsAlong.congr {loop' : Fin n → ℝ → FramedPoint F} {arc' : Fin m → ℝ → FramedPoint F}
    (h : IsAlong loop arc c a) (hl : ∀ i t, loop' i t = loop i t)
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, arc' j t = arc j t) : IsAlong loop' arc' c a :=
  ⟨fun i t => (hl i t).symm ▸ h.loop i t, fun j t ht => (ha j t ht).symm ▸ h.arc j t ht⟩

/-- A linear map of the plane whose values across a core are multiples of one vector. -/
theorem pos_of_combination {E : Type*} [AddCommGroup E] [Module ℝ E] {A A' : ℝ × ℝ →ₗ[ℝ] E}
    (hA : Injective A) {κ κ' : ℝ} (hκ : 0 < κ) (hκ' : 0 < κ') (h : A (0, κ) = A' (0, κ')) {α β : ℝ}
    (e : A' (0, 1) = α • A (1, 0) + β • A (0, 1)) : 0 < β := by
  have h1 : A (κ' * α, κ' * β) = A (0, κ) := by
    have e1 : A' (0, κ') = κ' • A' (0, 1) := by rw [← map_smul]; simp
    rw [h, e1, e, ← map_smul, ← map_smul, ← map_add, ← map_smul]
    simp
  have h2 : κ' * β = κ := congrArg Prod.snd (hA h1)
  exact pos_of_mul_pos_right (h2 ▸ hκ) hκ'.le

/-- Clamping the variable across a rectangle does not change its differential along the core. -/
theorem mfderivWithin_clampArc (a : Fin m → ℝ × ℝ → F × ℝ) (j : Fin m) (t : ℝ) :
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (clampArc a j) (Icc 0 1 ×ˢ univ) (t, 0) :
      ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ) =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (a j) Skein.bandRect (t, 0) := by
  rw [← mfderivWithin_bandRect_eq_strip]
  refine Filter.EventuallyEq.mfderivWithin_eq ?_ (clampArc_zero a j t)
  refine eventually_nhdsWithin_of_eventually_nhds ?_
  have h : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, 0), |p.2| < 1 / 2 :=
    (continuous_snd.abs.tendsto ((t, 0) : ℝ × ℝ)).eventually_lt_const (by norm_num)
  filter_upwards [h] with p hp
  exact clampArc_of_abs_le a j p.1 hp.le

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- Two thickenings of the same framed loops and arcs are joined by a homotopy of framings. -/
theorem framingHomotopic_of_isAlong (h : Skein.IsTangleParam (𝓡∂ 2) X c a)
    (h' : Skein.IsTangleParam (𝓡∂ 2) X c' a') (hal : IsAlong loop arc c a)
    (hal' : IsAlong loop arc c' a') :
    FramingHomotopic (𝓡∂ 2) X c c' (clampArc a) (clampArc a') := by
  have hg := h.isTangleGerm_clampArc
  have hg' := h'.isTangleGerm_clampArc
  refine framingHomotopic_of_not_opposite hg hg' (fun k t ht => ?_) (fun i t α β e => ?_)
    fun j t ht α β e => ?_
  · rcases k with i | j
    · exact (hal.loop_core i t).trans (hal'.loop_core i t).symm
    · show clampArc a j (t, 0) = clampArc a' j (t, 0)
      rw [clampArc_zero, clampArc_zero]
      exact (hal.arc_core j ht).trans (hal'.arc_core j ht).symm
  · obtain ⟨κ, hκ, e1⟩ := hal.loop i t
    obtain ⟨κ', hκ', e2⟩ := hal'.loop i t
    let A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (c i) (t, 0)
    let A' : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (c' i) (t, 0)
    exact pos_of_combination (A := A.toLinearMap) (A' := A'.toLinearMap) (hg.closed.2.2.1 i t) hκ
      hκ' (congrArg FramedPoint.vector (e1.trans e2.symm)) e
  · obtain ⟨κ, hκ, e1⟩ := hal.arc j t ht
    obtain ⟨κ', hκ', e2⟩ := hal'.arc j t ht
    let A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (clampArc a j) (Icc 0 1 ×ˢ univ) (t, 0)
    let A' : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (clampArc a' j) (Icc 0 1 ×ˢ univ) (t, 0)
    refine pos_of_combination (A := A.toLinearMap) (A' := A'.toLinearMap)
      (hg.injective_mfderivWithin j t ht) hκ hκ' ?_ e
    exact (DFunLike.congr_fun (mfderivWithin_clampArc a j t) _).trans
      ((congrArg FramedPoint.vector (e1.trans e2.symm)).trans
        (DFunLike.congr_fun (mfderivWithin_clampArc a' j t) _).symm)

variable [T2Space F]

/-- **All thickenings of framed loops and arcs are isotopic.** -/
theorem isotopicB_of_isAlong (h : Skein.IsTangleParam (𝓡∂ 2) X c a)
    (h' : Skein.IsTangleParam (𝓡∂ 2) X c' a') (hal : IsAlong loop arc c a)
    (hal' : IsAlong loop arc c' a') (σ : Fin m → Bool → L) {T T' : Skein.StatedTangle (𝓡∂ 2) X L}
    (hT : T.1 = (Skein.bandSystemSet c a, Skein.bandEnds a σ))
    (hT' : T'.1 = (Skein.bandSystemSet c' a', Skein.bandEnds a' σ)) : T.IsotopicB T' := by
  obtain ⟨w₀, hw₀, hw⟩ := (framingHomotopic_of_isAlong h h' hal hal').thinIsotopic (L := L)
  have hpos : 0 < min w₀ (1 / 2) := lt_min hw₀ (by norm_num)
  obtain ⟨h₁, e₁⟩ := h.exists_isotopicB_thinBand_clampArc σ hT hpos (min_le_right _ _)
  obtain ⟨h₂, e₂⟩ := h'.exists_isotopicB_thinBand_clampArc σ hT' hpos (min_le_right _ _)
  exact (e₁.trans (hw _ hpos (min_le_left _ _) σ _ _ rfl rfl)).trans e₂.symm


omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- The thin bands of a germ along framed loops and arcs run along them. -/
theorem IsGermAlong.isAlong_thinBand (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (c i))
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (a j) (Icc 0 1 ×ˢ univ))
    (h : IsGermAlong loop arc c a) {w : ℝ} (hw : 0 < w) :
    IsAlong loop arc (Skein.thinBand w c) (Skein.thinBand w a) := by
  have hT : ∀ t : ℝ, HasFDerivAt (Skein.widthAffine 0 w) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (w • ContinuousLinearMap.snd ℝ ℝ ℝ)) (t, 0) := fun t => Skein.hasFDerivAt_widthAffine 0 w _
  have hT0 : ∀ t : ℝ, Skein.widthAffine 0 w (t, 0) = (t, 0) := fun t => by simp
  refine ⟨fun i t => ⟨w⁻¹, inv_pos.2 hw, ?_⟩, fun j t ht => ⟨w⁻¹, inv_pos.2 hw, ?_⟩⟩
  · rw [← h.loop i t]
    refine Bundle.TotalSpace.ext (congrArg (c i) (hT0 t)) (heq_of_eq ?_)
    have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) thickeningModel (c i) (Skein.widthAffine 0 w (t, 0))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (c i) (t, 0)) := by
      rw [hT0]
      exact ((hc i).mdifferentiableAt (by simp)).hasMFDerivAt
    have e := (HasMFDerivAt.comp (g := c i) (f := Skein.widthAffine 0 w) ((t, 0) : ℝ × ℝ) hd
      (hT t).hasMFDerivAt).mfderiv
    refine (DFunLike.congr_fun e ((0 : ℝ), w⁻¹)).trans ?_
    exact congrArg (fun v : ℝ × ℝ => (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (c i) (t, 0) :
      ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ) v) (Prod.ext rfl (mul_inv_cancel₀ hw.ne'))
  · rw [← h.arc j t ht]
    refine Bundle.TotalSpace.ext (congrArg (a j) (hT0 t)) (heq_of_eq ?_)
    have hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) thickeningModel (a j) (Icc 0 1 ×ˢ univ)
        (Skein.widthAffine 0 w (t, 0))
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (a j) (Icc 0 1 ×ˢ univ) (t, 0)) := by
      rw [hT0]
      exact ((ha j _ ⟨ht, mem_univ _⟩).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have e := (HasMFDerivWithinAt.comp (g := a j) (f := Skein.widthAffine 0 w) (s := Skein.bandRect)
      ((t, 0) : ℝ × ℝ) hd (hT t).hasFDerivWithinAt.hasMFDerivWithinAt
      fun p hp => ⟨hp.1, mem_univ _⟩).mfderivWithin
      (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) (t, 0)
        ⟨ht, by norm_num, by norm_num⟩).uniqueMDiffWithinAt
    refine (DFunLike.congr_fun e ((0 : ℝ), w⁻¹)).trans ?_
    exact congrArg (fun v : ℝ × ℝ => (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (a j)
      (Icc 0 1 ×ˢ univ) (t, 0) : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ) v)
      (Prod.ext rfl (mul_inv_cancel₀ hw.ne'))


/-- **Isotopies of framed tangles thicken.**  Thickenings of the two ends of a smooth family of
framed tangles are isotopic. -/
theorem isotopicB_of_family {Φ : Fin n → ℝ × ℝ → FramedPoint F} {Ψ : Fin m → ℝ × ℝ → FramedPoint F}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Φ i))
    (hΨ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Ψ j) (Icc 0 1 ×ˢ Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsFramedTangle X (fun i t => Φ i (u, t)) fun j t => Ψ j (u, t))
    (h₀ : Skein.IsTangleParam (𝓡∂ 2) X c a)
    (hal₀ : IsAlong (fun i t => Φ i (0, t)) (fun j t => Ψ j (0, t)) c a)
    (h₁ : Skein.IsTangleParam (𝓡∂ 2) X c' a')
    (hal₁ : IsAlong (fun i t => Φ i (1, t)) (fun j t => Ψ j (1, t)) c' a')
    (σ : Fin m → Bool → L) {T T' : Skein.StatedTangle (𝓡∂ 2) X L}
    (hT : T.1 = (Skein.bandSystemSet c a, Skein.bandEnds a σ))
    (hT' : T'.1 = (Skein.bandSystemSet c' a', Skein.bandEnds a' σ)) : T.IsotopicB T' := by
  obtain ⟨C, A, hfam, hgerm⟩ := exists_isTangleGermFamily hΦ hΨ h
  obtain ⟨ε, hε, hthin⟩ := hfam.exists_pos_forall_isTangleParam_thinBand
  obtain ⟨w₀, hw₀, hw⟩ := hfam.thinIsotopic (L := L)
  have hpos : 0 < min w₀ ε := lt_min hw₀ hε
  have hsm : ∀ u, (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (C u i)) ∧
      ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (A u j) (Icc 0 1 ×ˢ univ) := fun u =>
    ⟨fun i => (hfam.contMDiff i).comp (contDiff_prodMk_right u).contMDiff,
      fun j => (hfam.contMDiffOn j).comp (contDiff_prodMk_right u).contMDiff.contMDiffOn
        fun q hq => ⟨mem_univ _, hq⟩⟩
  have hg : ∀ u, IsAlong (fun i t => Φ i (Real.smoothTransition u, t))
      (fun j t => Ψ j (Real.smoothTransition u, t)) (Skein.thinBand (min w₀ ε) (C u))
      (Skein.thinBand (min w₀ ε) (A u)) := fun u =>
    (hgerm u).isAlong_thinBand (hsm u).1 (hsm u).2 hpos
  have p₀ := hthin 0 (left_mem_Icc.2 zero_le_one) _ hpos (min_le_right _ _)
  have p₁ := hthin 1 (right_mem_Icc.2 zero_le_one) _ hpos (min_le_right _ _)
  have g₀ := hg 0
  have g₁ := hg 1
  rw [Real.smoothTransition.zero] at g₀
  rw [Real.smoothTransition.one] at g₁
  exact ((isotopicB_of_isAlong h₀ p₀ hal₀ g₀ σ hT
    (T' := Skein.StatedTangle.ofParam p₀ σ) rfl).trans
    (hw _ hpos (min_le_left _ _) σ _ (Skein.StatedTangle.ofParam p₁ σ) rfl rfl)).trans
    (isotopicB_of_isAlong p₁ h₁ g₁ hal₁ σ rfl hT')

/-- **Framed tangles have thickenings.** -/
theorem IsFramedTangle.exists_isAlong (h : IsFramedTangle X loop arc) :
    ∃ (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ),
      Skein.IsTangleParam (𝓡∂ 2) X c a ∧ IsAlong loop arc c a := by
  obtain ⟨C, A, hfam, hgerm⟩ := exists_isTangleGermFamily (Φ := fun i p => loop i p.2)
    (Ψ := fun j p => arc j p.2) (X := X) (fun i => (h.loops.smooth i).comp contDiff_snd.contMDiff)
    (fun j => (h.smooth j).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2) fun _ _ => h
  obtain ⟨ε, hε, hthin⟩ := hfam.exists_pos_forall_isTangleParam_thinBand
  refine ⟨_, _, hthin 0 (left_mem_Icc.2 zero_le_one) ε hε le_rfl, (hgerm 0).isAlong_thinBand
    (fun i => (hfam.contMDiff i).comp (contDiff_prodMk_right 0).contMDiff)
    (fun j => (hfam.contMDiffOn j).comp (contDiff_prodMk_right 0).contMDiff.contMDiffOn
        fun q hq => ⟨mem_univ _, hq⟩) hε⟩


omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- Bands along framed loops and arcs, renumbered and read with other parameters along the cores,
run along the loops and arcs with the other parameters. -/
theorem IsAlong.reparam {n' m' : ℕ} (h : Skein.IsTangleParam (𝓡∂ 2) X c a)
    (hal : IsAlong loop arc c a) (e : Fin n' → Fin n) (e' : Fin m' → Fin m) {ρ : Fin n' → ℝ → ℝ}
    {κ : Fin m' → ℝ → ℝ} (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (hκ : ∀ j, ContDiff ℝ ∞ (κ j))
    (hκI : ∀ j, MapsTo (κ j) (Icc 0 1) (Icc 0 1)) :
    IsAlong (fun i t => loop (e i) (ρ i t)) (fun j t => arc (e' j) (κ j t))
      (fun i p => c (e i) (ρ i p.1, p.2)) fun j p => a (e' j) (κ j p.1, p.2) := by
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ t : ℝ, HasFDerivAt (fun p : ℝ × ℝ => (f p.1, p.2))
      (((deriv f t) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
      ((t, 0) : ℝ × ℝ) := by
    intro f hf t
    have h1 : HasDerivAt f (deriv f t) ((t, 0) : ℝ × ℝ).1 :=
      ((hf.differentiable (by simp)) t).hasDerivAt
    exact (h1.comp_hasFDerivAt _ hasFDerivAt_fst).prodMk hasFDerivAt_snd
  refine ⟨fun i t => ?_, fun j t ht => ?_⟩
  · obtain ⟨w, hw, e1⟩ := hal.loop (e i) (ρ i t)
    refine ⟨w, hw, Eq.trans ?_ e1⟩
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    have e2 := (HasMFDerivAt.comp (g := c (e i)) (f := fun p : ℝ × ℝ => (ρ i p.1, p.2))
      ((t, 0) : ℝ × ℝ) ((h.1.1.1 (e i)).mdifferentiableAt (by simp)).hasMFDerivAt
      (hd (hρ i) t).hasMFDerivAt).mfderiv
    refine (DFunLike.congr_fun e2 ((0 : ℝ), w)).trans ?_
    exact congrArg (fun v : ℝ × ℝ => (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (c (e i)) (ρ i t, 0) :
      ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ) v) (Prod.ext (mul_zero _) rfl)
  · obtain ⟨w, hw, e1⟩ := hal.arc (e' j) (κ j t) (hκI j ht)
    refine ⟨w, hw, Eq.trans ?_ e1⟩
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    have hm : ∀ t ∈ Icc (0 : ℝ) 1, ((t, 0) : ℝ × ℝ) ∈ Skein.bandRect := fun t ht =>
      ⟨ht, by norm_num, by norm_num⟩
    have e2 := (HasMFDerivWithinAt.comp (g := a (e' j)) (f := fun p : ℝ × ℝ => (κ j p.1, p.2))
      (s := Skein.bandRect) (u := Skein.bandRect) ((t, 0) : ℝ × ℝ)
      ((h.1.2.1 (e' j) _ (hm _ (hκI j ht))).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
      (hd (hκ j) t).hasFDerivWithinAt.hasMFDerivWithinAt
      fun p hp => ⟨hκI j hp.1, hp.2⟩).mfderivWithin
      (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) (t, 0)
        (hm t ht)).uniqueMDiffWithinAt
    refine (DFunLike.congr_fun e2 ((0 : ℝ), w)).trans ?_
    exact congrArg (fun v : ℝ × ℝ => (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (a (e' j))
      Skein.bandRect (κ j t, 0) : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ) v)
      (Prod.ext (mul_zero _) rfl)


omit [T2Space F] in
/-- The tangles over `F` are the framed tangles with ends over the whole boundary and heights in
the unit interval. -/
theorem isFramedTangle_of_isTangleBand (h : IsTangleBand loop arc) :
    IsFramedTangle ((𝓡∂ 2).boundary F) loop arc where
  loops := h.loops
  smooth := h.smooth
  injective := h.injective
  disjoint := h.disjoint
  loop_interior := h.loop_interior
  arc_interior := h.arc_interior
  end_boundary := h.end_boundary
  end_mem := h.end_boundary
  transverse := h.transverse
  independent := h.independent
  vertical := h.vertical
  end_height p q hpq hh := by
    by_contra hne
    refine h.heights_ne p q hne ?_ hh
    show _ ∈ connectedComponentIn _ _
    rw [hpq]
    exact mem_connectedComponentIn (h.end_boundary q.1 q.2)

section Stated

variable {α β : Canon.Skein.StatedTangle F}
  {T T' : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ}

/-- **Every stated tangle has a thickening.** -/
theorem exists_isThickening (α : Canon.Skein.StatedTangle F) :
    ∃ T : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ, IsThickening α T := by
  obtain ⟨c, a, h, hal⟩ := (isFramedTangle_of_isTangleBand α.isTangleBand).exists_isAlong
  exact ⟨Skein.StatedTangle.ofParam h fun j b => α.state (j, b), c, a, h, rfl, hal⟩

/-- All thickenings of a stated tangle are isotopic. -/
theorem IsThickening.isotopicB (h : IsThickening α T) (h' : IsThickening α T') :
    T.IsotopicB T' := by
  obtain ⟨c, a, hp, hT, hal⟩ := h
  obtain ⟨c', a', hp', hT', hal'⟩ := h'
  exact isotopicB_of_isAlong hp hp' hal hal' _ hT hT'

/-- Thickenings of stated tangles which are one step of isotopy apart are isotopic. -/
theorem IsThickening.isotopicB_of_isotopyStep (h : IsThickening α T) (h' : IsThickening β T')
    (hαβ : Canon.Skein.StatedTangle.IsotopyStep α β) : T.IsotopicB T' := by
  obtain ⟨c, a, hp, hT, hal⟩ := h
  obtain ⟨c', a', hp', hT', hal'⟩ := h'
  obtain ⟨e, r, ⟨e', r', Φ, Ψ, hΦ, hΨ, hband, h0, h0', h1, h1'⟩, hst⟩ := hαβ
  set ρ : Fin α.numLoops → ℝ → ℝ := fun i t => if r' i then -t else t with hρ
  set κ : Fin α.numArcs → ℝ → ℝ := fun j t => if r j then 1 - t else t with hκ
  have hρ' : ∀ i, ρ i = (fun t => -t) ∨ ρ i = fun t => t := fun i => by
    by_cases hi : r' i
    · exact .inl (funext fun t => by simp [hρ, hi])
    · exact .inr (funext fun t => by simp [hρ, hi])
  have hκ' : ∀ j, (r j = true ∧ κ j = fun t => 1 - t) ∨ (r j = false ∧ κ j = fun t => t) :=
    fun j => by
      by_cases hj : r j
      · exact .inl ⟨hj, funext fun t => by simp [hκ, hj]⟩
      · exact .inr ⟨by simpa using hj, funext fun t => by simp [hκ, hj]⟩
  have hρs : ∀ i, ContDiff ℝ ∞ (ρ i) ∧ (∀ s, deriv (ρ i) s ≠ 0) ∧
      ((∀ s, ρ i (s + 1) = ρ i s + 1) ∨ ∀ s, ρ i (s + 1) = ρ i s - 1) := fun i => by
    rcases hρ' i with hi | hi <;> rw [hi]
    · exact ⟨by fun_prop, fun s => by simp, .inr fun s => by ring⟩
    · exact ⟨by fun_prop, fun s => by simp, .inl fun s => rfl⟩
  have hκs : ∀ j, ContDiff ℝ ∞ (κ j) ∧ (∀ t, deriv (κ j) t ≠ 0) ∧ κ j '' Icc 0 1 = Icc 0 1 :=
    fun j => by
      rcases hκ' j with ⟨-, hj⟩ | ⟨-, hj⟩ <;> rw [hj]
      · exact ⟨by fun_prop, fun s => by simp, by simp⟩
      · exact ⟨by fun_prop, fun s => by simp, by simp⟩
  obtain ⟨q1, q2, q3⟩ := hp'.reparam e' e hρs hκs
  have hal₁ := hal'.reparam hp' e' e (fun i => (hρs i).1) (fun j => (hκs j).1)
    fun j t ht => (hκs j).2.2 ▸ mem_image_of_mem _ ht
  have hst' : (fun (j : Fin α.numArcs) b =>
      β.state (e j, decide (κ j (cond b 1 0) = 1))) = fun j b => α.state (j, b) := by
    funext j b
    rw [← hst]
    rcases hκ' j with ⟨hj, hj'⟩ | ⟨hj, hj'⟩ <;> rw [hj, hj'] <;> cases b <;> simp
  refine isotopicB_of_family hΦ (fun j => (hΨ j).mono (prod_mono_left (subset_univ _)))
    (fun u _ => isFramedTangle_of_isTangleBand (hband u)) hp ?_ q1 ?_ (fun j b => α.state (j, b))
    hT ?_
  · exact hal.congr h0 h0'
  · exact hal₁.congr h1 h1'
  · rw [hT', ← q2, ← q3 fun j b => β.state (j, b), ← hst']

end Stated

end Published3.Links.Tangles
