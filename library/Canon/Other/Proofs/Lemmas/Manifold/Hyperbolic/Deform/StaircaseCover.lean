import Canon.Other.Proofs.Lemmas.Analysis.PoincareLemma
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CoverGeometry
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.StaircaseForm

/-!
# The staircase on a core cover

A partition of unity on a core cover is adapted to the cells in coordinates, so an equivariant
cocycle gives an equivariant two-form. On a convex set covered by convex sets every cocycle of
degree two is a coboundary, by the staircase and the Poincaré lemma. In the frame of a horoball
this applies to the strip below it.

## Main results

* `Canon.CoreCover.IsPartition.isAdapted`
* `Canon.CoreCover.IsPartition.isEquivariant_twoForm`
* `Canon.CoreCover.IsPartition.exists_eq_alternatingSum_endStrip`
-/

noncomputable section

open Set Topology ContinuousAlternatingMap Filter
open scoped MatrixGroups ContDiff

-- for the norm on maps into alternating maps
set_option maxSynthPendingDepth 3

namespace Canon

open UpperHalfSpace3

namespace EquivariantForm

/-- The preimage in coordinates of a set of points under an isometry. -/
theorem inter_preimage_chartMap (A : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)
    (C : Set UpperHalfSpace3) :
    upperHalf ∩ chartMap A ⁻¹' (toEuclidean '' C) = (fun p => (A.symm p).toEuclidean) '' C := by
  ext v
  constructor
  · rintro ⟨hv, p, hp, hpv⟩
    obtain ⟨q, rfl⟩ := exists_toEuclidean_eq hv
    rw [chartMap_toEuclidean] at hpv
    exact ⟨p, hp, congrArg toEuclidean ((A.symm_apply_eq).2 (toEuclidean_injective hpv))⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨toEuclidean_mem_upperHalf _, p, hp, by simp [chartMap_toEuclidean]⟩

variable {X : Type*} {χ : X → Space → ℝ} {U : X → Set Space} {W : Set Space}

namespace IsAdapted

variable (hA : IsAdapted χ U W)

include hA

/-- An adapted family is adapted to an open subset. -/
theorem restrict {S : Set Space} (hS : IsOpen S) (hSW : S ⊆ W) :
    IsAdapted χ (fun x => U x ∩ S) S where
  contDiff := hA.contDiff
  exists_finite := hA.exists_finite
  isOpen := hS
  subset_upperHalf := hSW.trans hA.subset_upperHalf
  isOpen_apply x := (hA.isOpen_apply x).inter hS
  apply_subset _ := inter_subset_right
  mem_of_mem_tsupport x v hv hx := ⟨hA.mem_of_mem_tsupport x v (hSW hv) hx, hv⟩
  finsum_eq_one v hv := hA.finsum_eq_one v (hSW hv)

/-- An adapted family with compact supports in the half-space, in the coordinates moved by an
isometry. -/
theorem comp_chartMap (hc : ∀ x, HasCompactSupport (χ x))
    (hs : ∀ x, tsupport (χ x) ⊆ upperHalf) (A : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :
    IsAdapted (fun x => upperHalf.indicator (χ x ∘ chartMap A))
      (fun x => upperHalf ∩ chartMap A ⁻¹' U x) (upperHalf ∩ chartMap A ⁻¹' W) := by
  have hcont : ∀ B : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3, ContinuousOn (chartMap B) upperHalf :=
    fun B => (contDiffOn_chartMap B).continuousOn
  have hsupp : ∀ x, tsupport (upperHalf.indicator (χ x ∘ chartMap A)) ⊆
      upperHalf ∩ chartMap A ⁻¹' tsupport (χ x) := by
    intro x
    refine (closure_minimal (fun v hv => ?_)
      (((hc x).image_of_continuousOn ((hcont A⁻¹).mono (hs x))).isClosed)).trans ?_
    · rw [Function.mem_support, indicator_apply_ne_zero] at hv
      exact ⟨chartMap A v, subset_tsupport _ hv.2,
        by rw [← chartMap_mul, inv_mul_cancel, chartMap_one hv.1]⟩
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨mapsTo_chartMap _ (hs x hw), ?_⟩
      rwa [mem_preimage, ← chartMap_mul, mul_inv_cancel, chartMap_one (hs x hw)]
  refine ⟨fun x => contDiff_iff_contDiffAt.2 fun v => ?_, fun v hv => ?_,
    (hcont A).isOpen_inter_preimage isOpen_upperHalf hA.isOpen, inter_subset_left,
    fun x => (hcont A).isOpen_inter_preimage isOpen_upperHalf (hA.isOpen_apply x),
    fun x => inter_subset_inter_right _ (preimage_mono (hA.apply_subset x)),
    fun x v hv hx => ⟨hv.1, hA.mem_of_mem_tsupport x _ hv.2 (hsupp x hx).2⟩, fun v hv => ?_⟩
  · by_cases hx : v ∈ tsupport (upperHalf.indicator (χ x ∘ chartMap A))
    · have hv := isOpen_upperHalf.mem_nhds (hsupp x hx).1
      exact ((hA.contDiff x).contDiffAt.comp v
        ((contDiffOn_chartMap A).contDiffAt hv)).congr_of_eventuallyEq
          (Filter.mem_of_superset hv fun w hw => indicator_of_mem hw _)
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hx)
  · obtain ⟨N, hN, hfin⟩ := hA.exists_finite _ (mapsTo_chartMap A hv)
    refine ⟨chartMap A ⁻¹' N,
      ((hcont A).continuousAt (isOpen_upperHalf.mem_nhds hv)).preimage_mem_nhds hN,
      hfin.subset ?_⟩
    rintro x ⟨w, hw, hwN⟩
    exact ⟨_, (hsupp x hw).2, hwN⟩
  · simpa [indicator_of_mem hv.1] using hA.finsum_eq_one _ hv.2

/-- On a convex set covered by convex sets a cocycle of degree two is a coboundary. -/
theorem exists_eq_alternatingSum_of_convex (hW : Convex ℝ W) (hU : ∀ x, Convex ℝ (U x))
    {c : (Fin 3 → X) → Sl2}
    (hc : ∀ s : Fin 4 → X, ∀ v, (∀ j, v ∈ U (s j)) → alternatingSum c s = 0) :
    ∃ e : (Fin 2 → X) → Sl2, ∀ s : Fin 3 → X, ∀ v, (∀ j, v ∈ U (s j)) →
      c s = alternatingSum e s := by
  rcases W.eq_empty_or_nonempty with hW0 | ⟨a, ha⟩
  · exact ⟨0, fun s v hv => absurd (hA.apply_subset _ (hv 0)) (hW0 ▸ notMem_empty v)⟩
  obtain ⟨β, hβ, hdβ⟩ := exists_extDeriv_eq hA.isOpen (hW.starConvex ha)
    (hA.contDiffOn_twoForm.mono hA.subset_upperHalf) fun v hv => hA.extDeriv_twoForm hc hv
  have hg : ∀ x, ∃ g : Form 0, ContDiffOn ℝ ∞ g (U x) ∧
      ∀ v ∈ U x, extDeriv g v + β v = homotopy χ (step χ (constForm c)) ![x] v := by
    intro x
    rcases (U x).eq_empty_or_nonempty with hx0 | ⟨b, hb⟩
    · exact ⟨fun _ => 0, contDiffOn_const, fun v hv => absurd hv (hx0 ▸ notMem_empty v)⟩
    have hsub : U x ⊆ upperHalf := (hA.apply_subset x).trans hA.subset_upperHalf
    have hζ : ContDiffOn ℝ ∞ (homotopy χ (step χ (constForm c)) ![x]) (U x) :=
      (hA.contDiffOn_homotopy (hA.contDiffOn_step fun s => contDiffOn_constForm c s _) _).mono
        hsub
    have hβx : ContDiffOn ℝ ∞ β (U x) := hβ.mono (hA.apply_subset x)
    obtain ⟨g, hg, hdg⟩ := exists_extDeriv_eq (hA.isOpen_apply x) ((hU x).starConvex hb)
      (hζ.add (hβx.const_smul (-1 : ℝ))) fun v hv => by
        have dζ := (hζ.differentiableOn (by simp)).differentiableAt
          ((hA.isOpen_apply x).mem_nhds hv)
        have dβ := (hβx.differentiableOn (by simp)).differentiableAt
          ((hA.isOpen_apply x).mem_nhds hv)
        rw [extDeriv_fun_add dζ (dβ.fun_const_smul _),
          show (fun w => (-1 : ℝ) • β w) = (-1 : ℝ) • β from rfl, extDeriv_smul,
          hdβ v (hA.apply_subset x hv), hA.twoForm_eq hc hv, neg_one_smul]
        exact add_neg_cancel _
    exact ⟨g, hg, fun v hv => by rw [hdg v hv, neg_one_smul, neg_add_cancel_right]⟩
  choose g hg hgd using hg
  obtain ⟨e, -, he⟩ := hA.exists_eq_coboundary hc
    (fun x y => ((hU x).inter (hU y)).isPreconnected) hg hgd
  exact ⟨e, he⟩

end IsAdapted

end EquivariantForm

namespace CoreCover

open EquivariantForm

variable {ι V : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)}
  {h : ι → ℝ} {c : V → UpperHalfSpace3} {r : ℝ}

/-- Cells with a common point in coordinates meet. -/
theorem meets_of_mem_image {n : ℕ} {s : Fin (n + 1) → Γ × V} {v : Space}
    (hv : ∀ j, v ∈ toEuclidean '' cell g h c r (s j)) : Meets g h c r s := by
  obtain ⟨p, -, rfl⟩ := hv 0
  exact ⟨p, mem_iInter.2 fun j => toEuclidean_injective.mem_set_image.1 (hv j)⟩

/-- A cochain without coboundary has no alternating sums on the meeting cells. -/
theorem alternatingSum_eq_zero_of_coboundary_eq_zero {n : ℕ}
    {y : (Fin (n + 1) → Γ × V) → Sl2} (hy : coboundary g h c r n y = 0)
    {s : Fin (n + 2) → Γ × V} {v : Space} (hv : ∀ j, v ∈ toEuclidean '' cell g h c r (s j)) :
    alternatingSum y s = 0 :=
  (if_pos (meets_of_mem_image hv)).symm.trans (congrFun hy s)

namespace IsPartition

variable {χ : Γ × V → Space → ℝ} (hχ : IsPartition g h c r χ)

include hχ

/-- A partition of unity on a core cover is adapted to the cells in coordinates. -/
theorem isAdapted [Finite ι] {m l : ι → Γ} {τ : ι → ℂ} (hD : IsCuspData Γ g h m l τ) :
    IsAdapted χ (fun x => toEuclidean '' cell g h c r x) (toEuclidean '' coreRegion Γ g h) where
  contDiff := hχ.contDiff
  exists_finite v hv := by
    obtain ⟨K, hK, hKu, hKc⟩ := local_compact_nhds (isOpen_upperHalf.mem_nhds hv)
    exact ⟨K, hK, hχ.finite_meeting K hKc hKu⟩
  isOpen := isOpenEmbedding_toEuclidean.isOpenMap _ hD.isOpen_coreRegion
  subset_upperHalf := image_subset_iff.2 fun p _ => toEuclidean_mem_upperHalf p
  isOpen_apply x := isOpenEmbedding_toEuclidean.isOpenMap _
    (Metric.isOpen_ball.inter hD.isOpen_coreRegion)
  apply_subset _ := image_mono inter_subset_right
  mem_of_mem_tsupport x v := by
    rintro ⟨p, hp, rfl⟩ hx
    exact mem_image_of_mem _
      ⟨toEuclidean_injective.mem_set_image.1 (hχ.tsupport_subset x hx), hp⟩
  finsum_eq_one := by
    rintro v ⟨p, hp, rfl⟩
    exact hχ.finsum_eq_one p (coreRegion_subset_closedCoreRegion hp)

/-- The two-form of an equivariant cochain is equivariant. -/
theorem isEquivariant_twoForm [Finite ι] {m l : ι → Γ} {τ : ι → ℂ}
    (hD : IsCuspData Γ g h m l τ) {y : (Fin 3 → Γ × V) → Sl2}
    (hy : y ∈ cochains g h c r 2) : IsEquivariant Γ (twoForm χ y) := fun γ v hv u =>
  (hχ.isAdapted hD).twoForm_equivariant (σ := (Equiv.mulLeft γ).prodCongr (Equiv.refl V))
    (fun x w hw => by
      obtain ⟨p, rfl⟩ := exists_toEuclidean_eq hw
      rw [chartMap_toEuclidean]
      exact hχ.translate γ x p)
    (fun s => hy.2 γ s) hv u

/-- The two-form of a cocycle is closed on the core. -/
theorem extDeriv_twoForm [Finite ι] {m l : ι → Γ} {τ : ι → ℂ}
    (hD : IsCuspData Γ g h m l τ) {y : (Fin 3 → Γ × V) → Sl2}
    (hy : coboundary g h c r 2 y = 0) {v : Space} (hv : v ∈ toEuclidean '' coreRegion Γ g h) :
    extDeriv (twoForm χ y) v = 0 :=
  (hχ.isAdapted hD).extDeriv_twoForm
    (fun _ _ hs => alternatingSum_eq_zero_of_coboundary_eq_zero hy hs) hv

/-- On the strip below a horoball every cocycle of degree two is a coboundary, which need not be
equivariant. -/
theorem exists_eq_alternatingSum_endStrip [Finite ι] {m l : ι → Γ} {τ : ι → ℂ}
    (hD : IsCuspData Γ g h m l τ) (hC : IsCoreCover Γ g h c r) (i : ι)
    {y : (Fin 3 → Γ × V) → Sl2}
    (hy : ∀ s : Fin 4 → Γ × V, ((⋂ j, cell g h c r (s j)) ∩ endStrip g h r i).Nonempty →
      alternatingSum y s = 0) :
    ∃ e : (Fin 2 → Γ × V) → Sl2, ∀ s : Fin 3 → Γ × V,
      ((⋂ j, cell g h c r (s j)) ∩ endStrip g h r i).Nonempty → y s = alternatingSum e s := by
  set A : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3 := toIsometryEquiv (g i)
  have hS : IsOpen (toEuclidean '' endStrip g h r i) := isOpenEmbedding_toEuclidean.isOpenMap _
    ((isOpen_lt continuous_const (continuous_height.comp (continuous_const_smul _))).inter
      (isOpen_lt (continuous_height.comp (continuous_const_smul _)) continuous_const))
  have hA := ((hχ.isAdapted hD).restrict hS
    (image_mono (hC.endStrip_subset_coreRegion i))).comp_chartMap hχ.hasCompactSupport
      (fun x v hv => by
        obtain ⟨p, -, rfl⟩ := hχ.tsupport_subset x hv
        exact toEuclidean_mem_upperHalf p) A
  have hsymm : ∀ p, A.symm p = (g i)⁻¹ • p := fun p =>
    (A.symm_apply_eq).2 (smul_inv_smul (g i) p).symm
  have hU : ∀ x : Γ × V, upperHalf ∩ chartMap A ⁻¹'
      (toEuclidean '' cell g h c r x ∩ toEuclidean '' endStrip g h r i) =
      (fun p => ((g i)⁻¹ • p).toEuclidean) '' (cell g h c r x ∩ endStrip g h r i) := fun x => by
    rw [← image_inter toEuclidean_injective, inter_preimage_chartMap]
    simp only [hsymm]
  have hW : upperHalf ∩ chartMap A ⁻¹' (toEuclidean '' endStrip g h r i) =
      (fun p => ((g i)⁻¹ • p).toEuclidean) '' endStrip g h r i := by
    rw [inter_preimage_chartMap]
    simp only [hsymm]
  have hWc : Convex ℝ ((fun p => ((g i)⁻¹ • p).toEuclidean) '' endStrip g h r i) := by
    have : (fun p => ((g i)⁻¹ • p).toEuclidean) '' endStrip g h r i =
        {v | max (h i * Real.exp (-r)) 0 < v 2} ∩ {v | v 2 < h i} := by
      ext v
      constructor
      · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
        exact ⟨max_lt h1 ((g i)⁻¹ • p).height_pos, h2⟩
      · rintro ⟨hv1, hv2⟩
        obtain ⟨q, rfl⟩ := exists_toEuclidean_eq ((le_max_right _ _).trans_lt hv1 : 0 < v 2)
        exact ⟨g i • q, by
          rw [endStrip, mem_ofPred_eq, inv_smul_smul]
          exact ⟨(le_max_left _ _).trans_lt hv1, hv2⟩,
          congrArg toEuclidean (inv_smul_smul (g i) q)⟩
    rw [this]
    exact (convex_halfSpace_gt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _).inter
      (convex_halfSpace_lt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _)
  simp only [hU, hW] at hA
  have mem : ∀ {k : ℕ} {s : Fin (k + 1) → Γ × V} {v : Space},
      (∀ j, v ∈ (fun p => ((g i)⁻¹ • p).toEuclidean) ''
        (cell g h c r (s j) ∩ endStrip g h r i)) →
      ((⋂ j, cell g h c r (s j)) ∩ endStrip g h r i).Nonempty := fun {k s v} hv => by
    obtain ⟨p, hp, rfl⟩ := hv 0
    have hinj : Function.Injective fun p : UpperHalfSpace3 => ((g i)⁻¹ • p).toEuclidean :=
      toEuclidean_injective.comp (MulAction.injective (g i)⁻¹)
    exact ⟨p, mem_iInter.2 fun j => (hinj.mem_set_image.1 (hv j)).1, hp.2⟩
  obtain ⟨e, he⟩ := hA.exists_eq_alternatingSum_of_convex hWc
    (fun x => by simpa [iInter_const] using hC.convex_iInter_cell_endStrip (fun _ : Unit => x) i)
    (c := y) fun s v hv => hy s (mem hv)
  refine ⟨e, fun s ⟨p, hp, hpi⟩ => he s ((g i)⁻¹ • p).toEuclidean fun j => ?_⟩
  exact mem_image_of_mem _ ⟨mem_iInter.1 hp j, hpi⟩

end IsPartition

end CoreCover

end Canon

end
