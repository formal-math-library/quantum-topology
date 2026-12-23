import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.CuspEmbedding
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.FilledSpace
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.TruncatedQuotient
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Torus
import Canon.Other.Proofs.Manifold.Hyperbolic.Cusped

/-!
# A truncation is a cusped hyperbolic manifold

The compact core left by disjoint horoballs is a manifold with boundary whose boundary is the
parametrised tori and whose interior is the whole quotient, which has finite volume; it is
orientable when the group preserves orientation.

## Main results

* `Canon.IsHoroballTruncationBy.hasTorusCusps`
* `Canon.IsHoroballTruncationBy.isCuspedHyperbolicManifold`
-/

noncomputable section

open Set Topology Filter MeasureTheory
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3

/-- The coordinates `(c - t, Re z, Im z)`, in which height at most `c` is a half-space. -/
def cutAtHeight (c : ℝ) : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun v := !₂[c - v 2, v 0, v 1]
  invFun v := !₂[v 1, v 2, c - v 0]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {ι M : Type*} [TopologicalSpace M] [Finite ι]

/-- Compact sets have finite hyperbolic measure. -/
theorem UpperHalfSpace3.hyperbolicMeasure_ne_top_of_isCompact {K : Set UpperHalfSpace3}
    (hK : IsCompact K) : hyperbolicMeasure K ≠ ⊤ := by
  have : IsFiniteMeasureOnCompacts
      (Measure.comap UpperHalfSpace3.toEuclidean (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :=
    ⟨fun L hL => by
      rw [measurableEmbedding_toEuclidean.comap_apply]
      exact (hL.image continuous_toEuclidean).measure_lt_top⟩
  have : IsLocallyFiniteMeasure hyperbolicMeasure :=
    IsLocallyFiniteMeasure.withDensity_ofReal ((continuous_height.pow 3).inv₀
      fun p => pow_ne_zero 3 p.height_pos.ne')
  exact hK.measure_lt_top.ne

namespace IsHoroballTruncationBy

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)} {h : ι → ℝ}
  {a b : ι → ℂ} {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M}
  (H : IsHoroballTruncationBy Γ g h a b j e)

/-- The part of the quotient strictly below the heights of truncation. -/
def openCore (h : ι → ℝ) (E : ι → Torus × ℝ → MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :
    Set (MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
  (⋃ i, E i '' {p | h i ≤ p.2})ᶜ

variable {η : ι → ℝ} {E : ι → Torus × ℝ → MulAction.orbitRel.Quotient Γ UpperHalfSpace3}
  (hE : IsCuspEnds g h a b j e η E)

include hE in
/-- The part below the heights of truncation is open. -/
theorem isOpen_openCore : IsOpen (openCore h E) :=
  (isClosed_iUnion_of_finite fun i => hE.isClosed_image i _ (hE.eta_lt i)).isOpen_compl

omit [Finite ι] in
include hE in
/-- The core consists of the part below the heights of truncation and the tori. -/
theorem range_eq_openCore_union :
    range j = openCore h E ∪ ⋃ i, j '' range (e i) := by
  rw [hE.range_eq]
  ext y
  simp only [openCore, mem_compl_iff, mem_iUnion, mem_union, mem_image, mem_range, not_exists,
    not_and, mem_ofPred_eq]
  constructor
  · intro hy
    by_cases hy' : ∀ i p, h i ≤ p.2 → E i p ≠ y
    · exact .inl hy'
    · simp only [not_forall, not_not] at hy'
      obtain ⟨i, ⟨z, t⟩, hp, rfl⟩ := hy'
      obtain rfl : t = h i := le_antisymm (not_lt.1 fun hlt => hy i (z, t) hlt rfl) hp
      exact .inr ⟨i, _, ⟨z, rfl⟩, hE.apply_torus i z⟩
  · rintro (hy | ⟨i, _, ⟨z, rfl⟩, rfl⟩) k p hp hpy
    · exact hy k p hp.le hpy
    · rw [hE.apply_torus] at hpy
      have := hE.isOpenEmbedding.injective (a₁ := ⟨k, p, (hE.eta_lt k).trans hp⟩)
        (a₂ := ⟨i, (z, h i), hE.eta_lt i⟩) hpy
      cases this
      exact lt_irrefl _ hp

omit [Finite ι] in
include hE in
/-- An end point is below the height of truncation exactly when its height is. -/
theorem cuspEnd_mem_openCore_iff {i : ι} {p : Torus × ℝ} (hp : η i < p.2) :
    E i p ∈ openCore h E ↔ p.2 < h i := by
  simp only [openCore, mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and, mem_ofPred_eq]
  refine ⟨fun hn => lt_of_not_ge fun hle => hn i p hle rfl, fun hlt k q hq hqp => ?_⟩
  have := hE.isOpenEmbedding.injective (a₁ := ⟨k, q, (hE.eta_lt k).trans_le hq⟩)
    (a₂ := ⟨i, p, hp⟩) hqp
  cases this
  exact absurd hlt (not_lt.2 hq)

include hE in
/-- The part below the heights of truncation is the whole quotient with the ends compressed, by a
homeomorphism homotopic to the inclusion. -/
theorem exists_openCore_homeomorph :
    ∃ Φ : openCore h E ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3,
      (Φ : C(openCore h E, MulAction.orbitRel.Quotient Γ UpperHalfSpace3)).Homotopic
        ⟨Subtype.val, continuous_subtype_val⟩ := by
  set c : ι → ℝ := fun i => (η i + h i) / 2 with hc
  have hc1 : ∀ i, η i < c i := fun i => by simp only [hc]; linarith [hE.eta_lt i]
  have hc2 : ∀ i, c i < h i := fun i => by simp only [hc]; linarith [hE.eta_lt i]
  set lo : ι → ℝ → ℝ := fun i => lowerHeight (c i) (h i)
  set up : ι → ℝ → ℝ := fun i => raiseHeight (c i) (h i)
  have hlo : ∀ i t, η i < t → η i < lo i t := fun i t ht => by
    rcases le_total t (c i) with h1 | h1
    · simp only [lo, lowerHeight_of_le (hc2 i) h1]; exact ht
    · exact (hc1 i).trans_le ((lowerHeight_mem (hc2 i) t).2 h1)
  have hup : ∀ i t, η i < t → t < h i → η i < up i t := fun i t ht hth => by
    rcases le_total t (c i) with h1 | h1
    · simp only [up, raiseHeight_of_le (hc2 i) h1]; exact ht
    · exact (hc1 i).trans_le (le_raiseHeight (hc2 i) h1 hth)
  have hinj := hE.isOpenEmbedding.injective
  have hcl : ∀ i, IsClosed (E i '' {p | c i ≤ p.2}) := fun i => hE.isClosed_image i _ (hc1 i)
  have hmaps : ∀ y, changeHeight η E lo y ∈ openCore h E := fun y => by
    by_cases hy : ∃ i p, η i < p.2 ∧ E i p = y
    · obtain ⟨i, p, hp, rfl⟩ := hy
      rw [changeHeight_apply lo hinj hp]
      exact (cuspEnd_mem_openCore_iff hE (p := (p.1, lo i p.2)) (hlo i _ hp)).2
        (lowerHeight_mem (hc2 i) _).1
    · simp only [not_exists, not_and] at hy
      rw [changeHeight_of_notMem lo hy]
      simp only [openCore, mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and]
      exact fun i p hp => hy i p ((hE.eta_lt i).trans_le hp)
  refine ⟨{
    toFun := fun y => changeHeight η E up y
    invFun := fun y => ⟨changeHeight η E lo y, hmaps y⟩
    left_inv := fun ⟨y, hy⟩ => Subtype.ext (changeHeight_comp hinj
      (fun i p hp hpy => hup i _ hp ((cuspEnd_mem_openCore_iff hE hp).1 (hpy.symm ▸ hy)))
      fun i p hp hpy => lowerHeight_raiseHeight (hc2 i)
        ((cuspEnd_mem_openCore_iff hE hp).1 (hpy.symm ▸ hy)))
    right_inv := fun y => changeHeight_comp hinj (fun i p hp _ => hlo i _ hp)
      fun i p _ _ => raiseHeight_lowerHeight (hc2 i) _
    continuous_toFun := ?_
    continuous_invFun := Continuous.subtype_mk ?_ _ }, ?_⟩
  · exact (continuousOn_changeHeight hE.isOpenEmbedding hc1 hcl
      (fun i t _ ht => raiseHeight_of_le (hc2 i) ht) (S := openCore h E)
      (fun i p hp hS => continuousAt_raiseHeight (hc2 i) ((cuspEnd_mem_openCore_iff hE hp).1 hS))
      fun i p hp hS => hup i _ hp ((cuspEnd_mem_openCore_iff hE hp).1 hS)).domRestrict
  · rw [← continuousOn_univ]
    exact continuousOn_changeHeight hE.isOpenEmbedding hc1 hcl
      (fun i t _ ht => lowerHeight_of_le (hc2 i) ht)
      (fun i p _ _ => (continuous_lowerHeight (hc2 i)).continuousAt) fun i p hp _ => hlo i _ hp
  · -- the ends are stretched gradually
    set fs : ℝ → ι → ℝ → ℝ := fun s i t => s * t + (1 - s) * up i t
    have hcont : ContinuousOn (fun x : ℝ × _ => changeHeight η E (fs x.1) x.2)
        (Icc (0 : ℝ) 1 ×ˢ openCore h E) := continuousOn_changeHeight_family hE.isOpenEmbedding hc1
      hcl (fun s i t _ ht => by simp only [fs, up, raiseHeight_of_le (hc2 i) ht]; ring)
      (fun s i p hp hS => by
        have h1 : ContinuousAt (fun x : ℝ × ℝ => up i x.2) (s, p.2) :=
          ContinuousAt.comp (f := Prod.snd) (x := (s, p.2))
            (continuousAt_raiseHeight (hc2 i) ((cuspEnd_mem_openCore_iff hE hp).1 hS.2))
            continuous_snd.continuousAt
        exact (continuous_fst.mul continuous_snd).continuousAt.add
          ((continuous_const.sub continuous_fst).continuousAt.mul h1))
      (fun s i p hp hS => convex_Ioi (η i) hp
        (hup i _ hp ((cuspEnd_mem_openCore_iff hE hp).1 hS.2)) hS.1.1 (sub_nonneg.2 hS.1.2)
        (by ring))
    refine ⟨{
      toFun := fun x =>
        changeHeight η E (fs x.1) (x.2 : MulAction.orbitRel.Quotient Γ UpperHalfSpace3)
      continuous_toFun := hcont.comp_continuous
        (f := fun x : unitInterval × openCore h E =>
          ((x.1 : ℝ), (x.2 : MulAction.orbitRel.Quotient Γ UpperHalfSpace3)))
        (by fun_prop) fun x => ⟨x.1.2, x.2.2⟩
      map_zero_left := fun y => ?_
      map_one_left := fun y => ?_ }⟩
    · show changeHeight η E (fs (0 : ℝ)) y.1 = changeHeight η E up y.1
      rw [show fs 0 = up by funext i t; simp [fs]]
    · show changeHeight η E (fs (1 : ℝ)) y.1 = y.1
      by_cases hy : ∃ i p, η i < p.2 ∧ E i p = y.1
      · obtain ⟨i, p, hp, hpy⟩ := hy
        rw [← hpy, changeHeight_apply (fs 1) hinj hp]
        simp [fs]
      · simp only [not_exists, not_and] at hy
        exact changeHeight_of_notMem (fs 1) hy

include H in
omit [Finite ι] in
/-- A truncation is not empty. -/
theorem nonempty : Nonempty M := by
  cases isEmpty_or_nonempty ι with
  | inl hι =>
    obtain ⟨x, -⟩ : H.proj default ∈ range j := (H.proj_mem_range_iff).2 fun i => hι.elim i
    exact ⟨x⟩
  | inr hι => exact ⟨e hι.some (1, 1)⟩

include H hE in
/-- The core is included in the quotient, as an open piece below the heights of truncation. -/
theorem exists_coreInclusion :
    ∃ φ : OpenPartialHomeomorph M (MulAction.orbitRel.Quotient Γ UpperHalfSpace3),
      φ.source = j ⁻¹' openCore h E ∧ φ.target = openCore h E ∧ ⇑φ = j := by
  have := H.nonempty
  have hS : openCore h E ⊆ range j := (range_eq_openCore_union hE).symm ▸ subset_union_left
  refine ⟨{
    toFun := j
    invFun := Function.invFun j
    source := j ⁻¹' openCore h E
    target := openCore h E
    map_source' := fun _ hx => hx
    map_target' := fun y hy => by
      rw [mem_preimage, Function.invFun_eq (hS hy)]
      exact hy
    left_inv' := fun x _ => Function.leftInverse_invFun H.isEmbedding.injective x
    right_inv' := fun y hy => Function.invFun_eq (hS hy)
    open_source := (isOpen_openCore hE).preimage H.isEmbedding.continuous
    open_target := isOpen_openCore hE
    continuousOn_toFun := H.isEmbedding.continuous.continuousOn
    continuousOn_invFun := H.isEmbedding.isInducing.continuousOn_iff.2 <|
      continuousOn_id.congr fun y hy => Function.invFun_eq (hS hy) }, rfl, rfl, rfl⟩

include H hE in
/-- Near a torus the core is a half-space, with the torus on the boundary plane. -/
theorem exists_chart_torus (i : ι) (z : Torus) :
    ∃ c : OpenPartialHomeomorph M (EuclideanHalfSpace 3),
      e i z ∈ c.source ∧ (c (e i z)).val 0 = 0 := by
  have := H.isUniformizingGroup.properlyDiscontinuous
  obtain ⟨v, hv⟩ := Gaussian.isOpenQuotientMap_torusExp.surjective z
  have : IsCancelSMul Γ UpperHalfSpace3 :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 H.isUniformizingGroup.eq_one_of_smul_eq
  have hcov : IsQuotientCoveringMap H.proj Γ :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  set p := H.spherePoint i v
  have hjp : j (e i z) = H.proj p := hv ▸ H.apply_spherePoint i v
  have hp : ((g i)⁻¹ • p).height = h i := by simp [p, spherePoint]
  obtain ⟨u, hu, hpu⟩ := hcov.isCoveringMap.isLocalHomeomorph p
  set V := {q : UpperHalfSpace3 | η i < ((g i)⁻¹ • q).height}
  have hV : IsOpen V :=
    isOpen_lt continuous_const (continuous_height.comp (continuous_const_smul _))
  set u' := u.restrOpen V hV
  have hp' : p ∈ u'.source := ⟨hu, show η i < _ by rw [hp]; exact hE.eta_lt i⟩
  set φ := (u'.symm.trans (Homeomorph.smul (g i)⁻¹).toOpenPartialHomeomorph).trans
    ((isOpenEmbedding_toEuclidean.toOpenPartialHomeomorph _).trans
      (cutAtHeight (h i)).toOpenPartialHomeomorph)
  have hmem : ∀ q ∈ u'.source, (H.proj q ∈ range j ↔ ((g i)⁻¹ • q).height ≤ h i) := by
    intro q hq
    obtain ⟨x, hx, -⟩ := H.existsUnique_coordinates i ((g i)⁻¹ • q).base
    have heq : E i ((Circle.exp (2 * Real.pi * x.1), Circle.exp (2 * Real.pi * x.2)),
        ((g i)⁻¹ • q).height) = H.proj q := by
      rw [hE.apply_eq i x.1 x.2 _ hq.2 hx, smul_inv_smul]
      rfl
    rw [← heq, hE.range_eq, mem_compl_iff, mem_iUnion, not_exists]
    refine ⟨fun hn => not_lt.1 fun hlt => hn i ⟨_, hlt, rfl⟩, fun hle k ⟨r, hr, hrq⟩ => ?_⟩
    have := hE.isOpenEmbedding.injective (a₁ := ⟨k, r, (hE.eta_lt k).trans hr⟩)
      (a₂ := ⟨i, (_, ((g i)⁻¹ • q).height), hq.2⟩) hrq
    cases this
    exact absurd hle (not_le.2 hr)
  have hS : ∀ y ∈ φ.source, y ∈ range j ↔ 0 ≤ φ y 0 := by
    intro y hy
    simp [φ] at hy
    obtain ⟨q, hq, rfl⟩ : ∃ q ∈ u'.source, H.proj q = y :=
      ⟨u'.symm y, u'.map_target hy, by rw [hpu]; exact u'.right_inv hy⟩
    have h' : u'.symm (H.proj q) = q := by rw [hpu]; exact u'.left_inv hq
    rw [hmem q hq]
    simp [φ, h', cutAtHeight, UpperHalfSpace3.toEuclidean]
  have hsrc : j (e i z) ∈ φ.source := by
    rw [hjp, hpu]
    change u' p ∈ _
    simp [φ, u'.map_source hp']
  have hφ0 : φ (j (e i z)) 0 = 0 := by
    have : u'.symm (H.proj p) = p := by rw [hpu]; exact u'.left_inv hp'
    simp [φ, hjp, this, cutAtHeight, UpperHalfSpace3.toEuclidean, hp]
  obtain ⟨c, hc, hcv⟩ := exists_subtype_halfSpace_chart φ hS
    (x := ⟨j (e i z), mem_range_self _⟩) hsrc
  refine ⟨H.isEmbedding.toHomeomorph.toOpenPartialHomeomorph.trans c, ?_, ?_⟩
  · exact ⟨trivial, hc⟩
  · show (c ⟨j (e i z), mem_range_self _⟩).val 0 = 0
    rw [hcv]
    exact hφ0

include H in
/-- Fundamental domains of the group have finite volume. -/
theorem hyperbolicMeasure_ne_top {s : Set UpperHalfSpace3}
    (hs : IsFundamentalDomain Γ s hyperbolicMeasure) : hyperbolicMeasure s ≠ ⊤ := by
  have hU := H.isUniformizingGroup
  obtain ⟨K, hK, hKmeet⟩ := H.exists_isCompact_forall_exists_smul_mem
  obtain ⟨R, hR⟩ : ∃ R, ∀ i, ‖a i‖ + ‖b i‖ ≤ R :=
    ⟨_, fun i => le_ciSup (f := fun i => ‖a i‖ + ‖b i‖) (Set.finite_range _).bddAbove i⟩
  let box : ι → Set UpperHalfSpace3 := fun i =>
    toIsometryEquiv (g i)⁻¹ ⁻¹' cuspBox (-R) R (-R) R (h i)
  have hcover : ∀ p, ∃ γ : Γ, γ • p ∈ K ∪ ⋃ i, box i := by
    intro p
    by_cases hp : H.proj p ∈ range j
    · obtain ⟨γ, hγ⟩ := hKmeet p hp
      exact ⟨γ, .inl hγ⟩
    · rw [H.proj_mem_range_iff] at hp
      simp only [not_forall, not_not] at hp
      obtain ⟨i, γ, hγ⟩ := hp
      obtain ⟨x, hx, -⟩ := H.existsUnique_coordinates i ((g i)⁻¹ • γ • p).base
      refine ⟨H.translation i (-⌊x.1⌋) (-⌊x.2⌋) * γ, .inr (mem_iUnion.2 ⟨i, ?_⟩)⟩
      show (g i)⁻¹ • (H.translation i _ _ * γ) • p ∈ cuspBox _ _ _ _ _
      rw [mul_smul, H.translation_smul, inv_smul_smul]
      set w := translationMatrix ((-⌊x.1⌋ : ℤ) * a i + (-⌊x.2⌋ : ℤ) * b i) • (g i)⁻¹ • γ • p
      have hw : ‖w.base‖ ≤ R := by
        refine le_trans ?_ (hR i)
        simp only [w, translationMatrix_smul_base, hx]
        calc _ = ‖((Int.fract x.1 : ℝ) : ℂ) * a i + ((Int.fract x.2 : ℝ) : ℂ) * b i‖ := by
              congr 1
              simp only [Int.fract]
              push_cast
              ring
          _ ≤ _ := (norm_add_le _ _).trans (add_le_add
              (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Int.abs_fract]
                  exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le)
              (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Int.abs_fract]
                  exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le))
      refine ⟨?_, ?_, ?_⟩
      · exact abs_le.1 ((Complex.abs_re_le_norm _).trans hw)
      · exact abs_le.1 ((Complex.abs_im_le_norm _).trans hw)
      · simp only [w, translationMatrix_smul_height]
        exact (mem_horoball.1 hγ).le
  refine ne_top_of_le_ne_top ?_ ((hU.measure_le hs hcover).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_iUnion_le _))))
  have := Fintype.ofFinite ι
  refine ENNReal.add_ne_top.2 ⟨hyperbolicMeasure_ne_top_of_isCompact hK, ?_⟩
  rw [tsum_fintype]
  refine ENNReal.sum_ne_top.2 fun i _ => ?_
  rw [(measurePreserving_isometryEquiv _).measure_preimage
    (isClosed_cuspBox _ _ _ _ _).measurableSet.nullMeasurableSet,
    hyperbolicMeasure_cuspBox (H.height_pos i)]
  finiteness

include H in
/-- The volume of the quotient is finite. -/
theorem isFiniteVolume_quotient :
    IsFiniteVolumeHyperbolicThreeManifold (MulAction.orbitRel.Quotient Γ UpperHalfSpace3) := by
  obtain ⟨s, -, hs⟩ := H.isUniformizingGroup.exists_isFundamentalDomain
  exact H.isUniformizingGroup.hasHyperbolicVolume_or_measure_eq_top.resolve_right
    fun htop => H.hyperbolicMeasure_ne_top hs (htop s hs)

include H hE in
/-- The core is a manifold with boundary whose interior is the part below the heights of
truncation and whose boundary is the tori. -/
theorem isManifold_and_manifoldInterior_eq :
    IsTopologicalManifoldWithBoundary 3 M ∧ manifoldInterior 3 M = j ⁻¹' openCore h E ∧
      ⋃ i, range (e i) = manifoldBoundary 3 M := by
  obtain ⟨φ, hφs, hφt, hφj⟩ := H.exists_coreInclusion hE
  have hU := H.isUniformizingGroup
  have := hU.properlyDiscontinuous
  have : SecondCountableTopology (MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    ContinuousConstSMul.secondCountableTopology
  have : T2Space (MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    t2Space_of_properlyDiscontinuousSMul_of_t2Space
  have hcases : ∀ x, j x ∈ openCore h E ∨ ∃ i z, e i z = x := fun x => by
    rcases (range_eq_openCore_union hE).subset (mem_range_self x) with hx | hx
    · exact .inl hx
    · simp only [mem_iUnion, mem_image, mem_range] at hx
      obtain ⟨i, _, ⟨z, rfl⟩, hz⟩ := hx
      exact .inr ⟨i, z, H.isEmbedding.injective hz⟩
  have hin : ∀ x, j x ∈ openCore h E → x ∈ manifoldInterior 3 M := fun x hx =>
    (OpenPartialHomeomorph.mem_manifoldInterior_iff φ (hφs ▸ hx)).2
      (hU.manifoldInterior_eq_univ ▸ mem_univ _)
  have hman : IsTopologicalManifoldWithBoundary 3 M := by
    refine ⟨H.isEmbedding.t2Space, H.isEmbedding.isInducing.secondCountableTopology, fun x => ?_⟩
    rcases hcases x with hx | ⟨i, z, rfl⟩
    · exact exists_halfSpace_chart_of_mem_manifoldInterior (hin x hx)
    · obtain ⟨c, hc, -⟩ := H.exists_chart_torus hE i z
      exact ⟨c, hc⟩
  have hbd : ∀ i z, e i z ∈ manifoldBoundary 3 M := fun i z =>
    hman.mem_manifoldBoundary_iff.2 (H.exists_chart_torus hE i z)
  have hint : manifoldInterior 3 M = j ⁻¹' openCore h E := by
    refine subset_antisymm (fun x hx => ?_) hin
    rcases hcases x with hx' | ⟨i, z, rfl⟩
    · exact hx'
    · exact absurd hx (hbd i z)
  refine ⟨hman, hint,
    subset_antisymm (iUnion_subset fun i => range_subset_iff.2 (hbd i)) fun x hx => ?_⟩
  rcases hcases x with hx' | ⟨i, z, rfl⟩
  · exact absurd (hin x hx') hx
  · exact mem_iUnion.2 ⟨i, z, rfl⟩

include H in
/-- The interior of the core of a horoball truncation, orientable or not, is a hyperbolic manifold
of finite volume with the tori as cusps. -/
theorem hasTorusCusps : HasTorusCusps M e := by
  obtain ⟨η, E, hE⟩ := H.exists_cuspEnds
  obtain ⟨φ, hφs, hφt, -⟩ := H.exists_coreInclusion hE
  obtain ⟨hman, hint, hbd⟩ := H.isManifold_and_manifoldInterior_eq hE
  obtain ⟨Φ, -⟩ := exists_openCore_homeomorph hE
  have hhomeo : manifoldInterior 3 M ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3 :=
    ((Homeomorph.setCongr (hint.trans hφs.symm)).trans
      (φ.toHomeomorphSourceTarget.trans (Homeomorph.setCongr hφt))).trans Φ
  refine ⟨hman, H.compactSpace, fun i => H.isEmbedding_torus.comp IsEmbedding.sigmaMk,
    fun i k hik => Set.disjoint_left.2 ?_, hbd, ?_⟩
  · rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    exact hik (congrArg Sigma.fst
      (H.isEmbedding_torus.injective (a₁ := ⟨i, z⟩) (a₂ := ⟨k, w⟩) hw.symm))
  · obtain ⟨v, hv⟩ := H.isFiniteVolume_quotient
    exact ⟨v, hv.congr hhomeo.symm⟩

include H in
/-- The core of a horoball truncation is a cusped hyperbolic manifold, orientable, when every
element of the group is a Poincaré extension. -/
theorem isCuspedHyperbolicManifold
    (hΓ : ∀ γ : Γ, ∃ A : SL(2, ℂ), ∀ p : UpperHalfSpace3, γ • p = A • p) :
    IsCuspedHyperbolicManifold M e := by
  obtain ⟨η, E, hE⟩ := H.exists_cuspEnds
  obtain ⟨φ, hφs, -, -⟩ := H.exists_coreInclusion hE
  obtain ⟨hman, hint, -⟩ := H.isManifold_and_manifoldInterior_eq hE
  have hU := H.isUniformizingGroup
  have := hU.properlyDiscontinuous
  refine ⟨H.hasTorusCusps, ?_⟩
  have hor : IsOrientableManifold 3 (MulAction.orbitRel.Quotient Γ UpperHalfSpace3) := by
    have : IsCancelSMul Γ UpperHalfSpace3 :=
      isCancelSMul_iff_eq_one_of_smul_eq.2 hU.eq_one_of_smul_eq
    have hcov : IsQuotientCoveringMap H.proj Γ :=
      isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    refine isOrientableManifold_of_forall_smul hcov.isCoveringMap.isLocalHomeomorph
      H.proj_surjective fun p p' hpp => ?_
    obtain ⟨γ, hγ⟩ := H.proj_eq_proj.1 hpp
    obtain ⟨A, hA⟩ := hΓ γ
    exact ⟨A, by rw [← hA, hγ], fun y => H.proj_eq_proj.2 ⟨γ, hA y⟩⟩
  exact isOrientableManifold_of_partialHomeomorph hman hor φ (by rw [hint, hφs])

end IsHoroballTruncationBy

end Canon

end
