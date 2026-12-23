/-
The fundamental cycle of a compact complex orbifold.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.ChartDuality
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Detection
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The fundamental cycle of a compact orbifold atlas

Compatible charts agree near densely many points of their overlaps through maps with invertible
complex derivative: a holomorphic transition with vanishing Jacobian would have an image of
measure zero.  With the detection at points this shows that the classes `q_* / |G|` of the charts
agree, and they glue, over a finite cover by compact sets, to one integral cycle which on every
chart is a fixed multiple of `q_* / |G|`.

## Main results

* `StableMappingClass.Moduli.OrbifoldChart.exists_regular_transition`: regular transition points.
* `StableMappingClass.Moduli.IsOrbifoldAtlas.exists_fundamentalCycle`: the fundamental cycle.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology MeasureTheory

noncomputable section

namespace StableMappingClass.Moduli

variable {d : ℕ} {X : Type} [TopologicalSpace X]

namespace OrbifoldChart

/-- **Regular transition points.**  In an open subset of the overlap of compatible charts some
point has a transition map with invertible complex derivative. -/
theorem exists_regular_transition {c c' : OrbifoldChart d X} (h : c.IsCompatible c')
    {U : Set (Fin d → ℂ)} (hU : U ⊆ c.source) (hUo : IsOpen U) (hUne : U.Nonempty)
    (hUc : MapsTo c.toFun U c'.target) :
    ∃ w ∈ U, ∃ (W : Set (Fin d → ℂ)) (φ : (Fin d → ℂ) → (Fin d → ℂ))
      (A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)), IsOpen W ∧ w ∈ W ∧ HasFDerivAt φ A w ∧
        LinearMap.det (A : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) ≠ 0 ∧ ContinuousOn φ W ∧
        MapsTo φ W c'.source ∧ EqOn (c'.toFun ∘ φ) c.toFun W := by
  obtain ⟨W, hWU, hWo, hWne, φ, hφ, -, hφc, heq⟩ := h U hU hUo hUne hUc
  suffices H : ∃ w ∈ W, LinearMap.det
      (fderiv ℂ φ w : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) ≠ 0 by
    obtain ⟨w, hw, hdet⟩ := H
    exact ⟨w, hWU hw, W, φ, fderiv ℂ φ w, hWo, hw,
      ((hφ w hw).differentiableAt (hWo.mem_nhds hw)).hasFDerivAt, hdet, hφ.continuousOn, hφc, heq⟩
  by_contra hall
  push Not at hall
  -- every translate of the image of the transition has measure zero
  have hzero : ∀ γ : c'.G, volume ((fun x => c'.act γ (φ x)) '' W) = 0 := fun γ => by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun w => ((c'.act γ : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)).comp
        (fderiv ℂ φ w)).restrictScalars ℝ) (fun w hw => ?_) fun w hw => ?_
    · exact ((((c'.act γ).toContinuousLinearMap.hasFDerivAt).comp w
        ((hφ w hw).differentiableAt (hWo.mem_nhds hw)).hasFDerivAt).restrictScalars ℝ
        ).hasFDerivWithinAt
    · change LinearMap.det ((((c'.act γ : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)).comp
        (fderiv ℂ φ w) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) : (Fin d → ℂ) →ₗ[ℂ]
        (Fin d → ℂ)).restrictScalars ℝ) = 0
      rw [LinearMap.det_restrictScalars, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
        hall w hw, mul_zero, Algebra.norm_zero]
  -- but they cover a non-empty open set
  have hopen : IsOpen (c'.source ∩ c'.toFun ⁻¹' (c.toFun '' W)) :=
    c'.continuousOn.isOpen_inter_preimage c'.isOpen_source
      (c.isOpen_image W (hWU.trans hU) hWo)
  obtain ⟨w₀, hw₀⟩ := hWne
  refine (hopen.measure_pos volume ⟨φ w₀, hφc hw₀,
    mem_image_of_mem _ hw₀ |> fun h => by rwa [mem_preimage, show c'.toFun (φ w₀) = c.toFun w₀
      from heq hw₀]⟩).ne' (measure_mono_null ?_ (measure_iUnion_null hzero))
  rintro x ⟨hx, w, hw, hwx⟩
  obtain ⟨γ, hγ⟩ := (c'.eq_iff _ (hφc hw) x hx).1 (((heq hw)).trans hwx)
  exact mem_iUnion.2 ⟨γ, w, hw, hγ⟩

variable [T2Space X]

/-- The classes `q_* / |G|` of two compatible charts with equal stabilisers agree relative to the
complement of a compact subset of both targets. -/
theorem exists_homologousRel_of_isCompatible {c c' : OrbifoldChart d X} (h : c.IsCompatible c')
    (hstab : ∀ v ∈ c.source, ∀ v' ∈ c'.source, c.toFun v = c'.toFun v' →
      c.stabilizerCard v = c'.stabilizerCard v')
    {K : Set X} (hK : IsCompact K) (hKc : K ⊆ c.target) (hKc' : K ⊆ c'.target)
    {b : singularChain c.source (2 * d)} {b' : singularChain c'.source (2 * d)}
    (hb : IsOrientedFundamentalChain c.orientation (c.map ⁻¹' K) b)
    (hb' : IsOrientedFundamentalChain c'.orientation (c'.map ⁻¹' K) b') :
    ∃ N : ℤ, N ≠ 0 ∧ HomologousRel Kᶜ
      ((N * Nat.card c'.G) • singularChainPush (2 * d) c.map b)
      ((N * Nat.card c.G) • singularChainPush (2 * d) c'.map b') := by
  have hO := c.isOrientation_orientation
  have hO' := c'.isOrientation_orientation
  -- enlarge `K` to a compact neighbourhood, so that both chains are fundamental near `K`
  have hloc : LocallyCompactSpace c.source := c.isOpen_source.locallyCompactSpace
  obtain ⟨L, hL, hKL, hLsub⟩ := exists_compact_between (c.isCompact_preimage hK hKc)
    (c'.isOpen_target.preimage c.map.continuous) (preimage_mono hKc')
  have hL' : IsCompact (c.map '' L) := hL.image c.map.continuous
  have hL'c : c.map '' L ⊆ c.target := by
    rw [← c.range_map]
    exact image_subset_range _ _
  have hL'c' : c.map '' L ⊆ c'.target := image_subset_iff.2 hLsub
  have hKL' : K ⊆ c.map '' L := fun x hx => by
    obtain ⟨v, rfl⟩ := c.range_map.symm.subset (hKc hx)
    exact mem_image_of_mem _ (interior_subset (hKL hx))
  obtain ⟨B, hB⟩ := exists_isOrientedFundamentalChain hO (c.isCompact_preimage hL' hL'c)
  obtain ⟨B', hB'⟩ := exists_isOrientedFundamentalChain hO' (c'.isCompact_preimage hL' hL'c')
  have hbB := homologousRel_push c.map (T := Kᶜ) (fun _ hx => hx)
    (hb.homologousRel hO (c.isCompact_preimage hK hKc) (hB.mono (preimage_mono hKL')))
  have hb'B := homologousRel_push c'.map (T := Kᶜ) (fun _ hx => hx)
    (hb'.homologousRel hO' (c'.isCompact_preimage hK hKc') (hB'.mono (preimage_mono hKL')))
  set D := (Nat.card c'.G : ℤ) • singularChainPush (2 * d) c.map B -
    (Nat.card c.G : ℤ) • singularChainPush (2 * d) c'.map B' with hD
  have hdD : singularChainBoundary X (2 * d) D ∈ singularChainsIn X Kᶜ (2 * d - 1) := by
    rw [hD, map_sub, map_zsmul, map_zsmul, singularChainBoundary_singularChainPush,
      singularChainBoundary_singularChainPush]
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (singularChainPush_mem_singularChainsIn _ c.map
        (S := (c.map ⁻¹' (c.map '' L))ᶜ) (T := Kᶜ) (fun v hv hv' => hv (hKL' hv')) hB.1))
      (Submodule.smul_mem _ _ (singularChainPush_mem_singularChainsIn _ c'.map
        (S := (c'.map ⁻¹' (c.map '' L))ᶜ) (T := Kᶜ) (fun v hv hv' => hv (hKL' hv')) hB'.1))
  obtain ⟨N, hN, hND⟩ := c.exists_zsmul_homologousRel_zero hK hKc hdD fun O hO' hOK => by
    obtain ⟨v, hvO, hvK⟩ := hOK
    obtain ⟨w, ⟨w', ⟨hw'O, hw'L⟩, rfl⟩, W, φ, A, hWo, hwW, hA, hdet, hφc, hφW, heq⟩ :=
      exists_regular_transition h (U := Subtype.val '' (O ∩ interior L))
        (Subtype.coe_image_subset _ _)
        (c.isOpen_source.isOpenMap_subtype_val _ (hO'.inter isOpen_interior))
        ⟨_, mem_image_of_mem _ ⟨hvO, hKL hvK⟩⟩
        (by rintro _ ⟨x, hx, rfl⟩; exact hLsub (interior_subset hx.2))
    have hy : c.map w' ∈ c.map '' L := mem_image_of_mem _ (interior_subset hw'L)
    have hs : c.stabilizerCard (w' : Fin d → ℂ) = c'.stabilizerCard (φ w') :=
      hstab _ w'.2 _ (hφW hwW) (heq hwW).symm
    have hne : Nonempty {γ : c.G // c.act γ (w' : Fin d → ℂ) = w'} := ⟨⟨1, by rw [map_one]; rfl⟩⟩
    refine ⟨w', hw'O, c.stabilizerCard (w' : Fin d → ℂ), Int.natCast_ne_zero.2
      (Nat.card_pos (α := {γ : c.G // c.act γ (w' : Fin d → ℂ) = w'}) ).ne', ?_⟩
    have h1 := homologousRel_of_hasFDerivAt c c' (v := ⟨φ w', hφW hwW⟩) hA hdet rfl hWo hwW hφc
      heq hs (hB.mono (preimage_mono (singleton_subset_iff.2 hy)))
      (hB'.mono (preimage_mono (singleton_subset_iff.2 hy)))
    have h2 := h1.add (HomologousRel.refl _
      (-((c.stabilizerCard (w' : Fin d → ℂ) * Nat.card c.G : ℤ) •
        singularChainPush (2 * d) c'.map B')))
    rw [add_neg_cancel, ← sub_eq_add_neg] at h2
    rwa [smul_sub, smul_smul, smul_smul]
  refine ⟨N, hN, (hbB.zsmul _).trans (HomologousRel.trans ?_ (hb'B.zsmul _).symm)⟩
  have h3 := hND.add
    (HomologousRel.refl _ ((N * Nat.card c.G) • singularChainPush (2 * d) c'.map B'))
  rwa [zero_add, hD, smul_sub, smul_smul, smul_smul, sub_add_cancel] at h3

end OrbifoldChart

variable [T2Space X] {weight : X → ℕ} {chart : X → OrbifoldChart d X}

/-- The cycle `z` has, at the points of `P` and on every chart, the class `L q_* / |G|`. -/
def IsClassOn (chart : X → OrbifoldChart d X) (z : singularChain X (2 * d)) (L : ℤ) (P : Set X) :
    Prop :=
  ∀ (x : X), ∀ y ∈ P, y ∈ (chart x).target → ∀ b : singularChain (chart x).source (2 * d),
    IsOrientedFundamentalChain (chart x).orientation ((chart x).map ⁻¹' {y}) b →
    ∃ N : ℤ, N ≠ 0 ∧ HomologousRel {y}ᶜ ((N * Nat.card (chart x).G) • z)
      ((N * L) • singularChainPush (2 * d) (chart x).map b)

/-- From points to compact subsets of a target. -/
theorem IsClassOn.exists_homologousRel {z : singularChain X (2 * d)} {L : ℤ} {P : Set X}
    (h : IsClassOn chart z L P) (x : X) {K : Set X} (hK : IsCompact K) (hKP : K ⊆ P)
    (hKc : K ⊆ (chart x).target)
    (hz : singularChainBoundary X (2 * d) z ∈ singularChainsIn X Kᶜ (2 * d - 1))
    {b : singularChain (chart x).source (2 * d)}
    (hb : IsOrientedFundamentalChain (chart x).orientation ((chart x).map ⁻¹' K) b) :
    ∃ N : ℤ, N ≠ 0 ∧ HomologousRel Kᶜ ((N * Nat.card (chart x).G) • z)
      ((N * L) • singularChainPush (2 * d) (chart x).map b) := by
  set D := (Nat.card (chart x).G : ℤ) • z - L • singularChainPush (2 * d) (chart x).map b with hD
  have hdD : singularChainBoundary X (2 * d) D ∈ singularChainsIn X Kᶜ (2 * d - 1) := by
    rw [hD, map_sub, map_zsmul, map_zsmul, singularChainBoundary_singularChainPush]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hz)
      (Submodule.smul_mem _ _ (singularChainPush_mem_singularChainsIn _ (chart x).map
        (fun _ hv => hv) hb.1))
  obtain ⟨N, hN, hND⟩ := (chart x).exists_zsmul_homologousRel_zero hK hKc hdD fun O _ hO => by
    obtain ⟨v, hvO, hv⟩ := hO
    obtain ⟨N, hN, hNv⟩ := h x _ (hKP hv) (hKc hv) b
      (hb.mono (preimage_mono (singleton_subset_iff.2 hv)))
    refine ⟨v, hvO, N, hN, ?_⟩
    have h2 := hNv.add (HomologousRel.refl _
      (-((N * L) • singularChainPush (2 * d) (chart x).map b)))
    rw [add_neg_cancel, ← sub_eq_add_neg] at h2
    rwa [hD, smul_sub, smul_smul, smul_smul]
  refine ⟨N, hN, ?_⟩
  have h3 := hND.add (HomologousRel.refl _
    ((N * L) • singularChainPush (2 * d) (chart x).map b))
  rwa [zero_add, hD, smul_sub, smul_smul, smul_smul, sub_add_cancel] at h3

omit [T2Space X] in
/-- The charts of an atlas have equal stabilisers over a point. -/
theorem IsOrbifoldAtlas.stabilizerCard_eq (h : IsOrbifoldAtlas weight chart) (x x' : X) :
    ∀ v ∈ (chart x).source, ∀ v' ∈ (chart x').source, (chart x).toFun v = (chart x').toFun v' →
      (chart x).stabilizerCard v = (chart x').stabilizerCard v' := fun v hv v' hv' e => by
  rw [← h.weight_eq x v hv, ← h.weight_eq x' v' hv', e]

/-- **The fundamental cycle** of a compact complex orbifold: an integral cycle which on every
chart is a fixed non-zero multiple of the class `q_* / |G|`. -/
theorem IsOrbifoldAtlas.exists_fundamentalCycle [CompactSpace X]
    (h : IsOrbifoldAtlas weight chart) :
    ∃ (z : singularChain X (2 * d)) (L : ℤ), L ≠ 0 ∧ singularChainBoundary X (2 * d) z = 0 ∧
      ∀ x, (chart x).IsChartClass z L := by
  classical
  have hnhds : ∀ x : X, ∃ P : Set X, IsCompact P ∧ x ∈ interior P ∧ P ⊆ (chart x).target := by
    intro x
    obtain ⟨P, hP, hxP, hPc⟩ := exists_compact_subset (chart x).isOpen_target
      (show x ∈ (chart x).target from ⟨0, (chart x).zero_mem, h.apply_zero x⟩)
    exact ⟨P, hP, hxP, hPc⟩
  choose P hP hxP hPc using hnhds
  suffices H : ∀ s : Finset X, ∃ (z : singularChain X (2 * d)) (L : ℤ), L ≠ 0 ∧
      singularChainBoundary X (2 * d) z ∈
        singularChainsIn X (⋃ x ∈ s, P x)ᶜ (2 * d - 1) ∧ IsClassOn chart z L (⋃ x ∈ s, P x) by
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (P x))
      (fun x => isOpen_interior) fun x _ => mem_iUnion.2 ⟨x, hxP x⟩
    have hcov : (⋃ x ∈ s, P x) = univ :=
      univ_subset_iff.1 (hs.trans (iUnion₂_mono fun x _ => interior_subset))
    obtain ⟨z, L, hL, hz, hcl⟩ := H s
    rw [hcov, compl_univ] at hz
    rw [hcov] at hcl
    have hz0 : singularChainBoundary X (2 * d) z = 0 :=
      Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun σ hσ =>
        (mem_singularChainsIn_iff _).1 hz σ hσ (Classical.arbitrary _))
    exact ⟨z, L, hL, hz0, fun x K hK hKc b hb =>
      hcl.exists_homologousRel x hK (subset_univ K) hKc
        (by rw [hz0]; exact Submodule.zero_mem _) hb⟩
  intro s
  induction s using Finset.induction with
  | empty =>
    refine ⟨0, 1, one_ne_zero, by rw [map_zero]; exact Submodule.zero_mem _,
      fun x y hy => ?_⟩
    simp at hy
  | insert a s _ ih =>
    obtain ⟨zA, LA, hLA, hzA, hA⟩ := ih
    have hAc : IsClosed (⋃ x ∈ s, P x) :=
      (s.finite_toSet.isCompact_biUnion fun x _ => hP x).isClosed
    obtain ⟨b₀, hb₀⟩ := exists_isOrientedFundamentalChain (chart a).isOrientation_orientation
      ((chart a).isCompact_preimage (hP a) (hPc a))
    set zB := singularChainPush (2 * d) (chart a).map b₀ with hzB'
    have hzB : singularChainBoundary X (2 * d) zB ∈ singularChainsIn X (P a)ᶜ (2 * d - 1) := by
      rw [hzB', singularChainBoundary_singularChainPush]
      exact singularChainPush_mem_singularChainsIn _ (chart a).map (fun _ hv => hv) hb₀.1
    obtain ⟨N, hN, hAB⟩ := hA.exists_homologousRel a
      (K := (⋃ x ∈ s, P x) ∩ P a) ((hP a).inter_left hAc) inter_subset_left
      (inter_subset_right.trans (hPc a))
      (singularChainsIn_mono (compl_subset_compl.2 inter_subset_left) _ hzA)
      (hb₀.mono (preimage_mono inter_subset_right))
    obtain ⟨z, hz, hzAz, hzBz⟩ := exists_homologousRel_union hAc (hP a).isClosed
      (by rw [map_zsmul]; exact Submodule.smul_mem _ _ hzA)
      (by rw [map_zsmul]; exact Submodule.smul_mem _ _ hzB) hAB
    have hG : (Nat.card (chart a).G : ℤ) ≠ 0 := Int.natCast_ne_zero.2 Nat.card_pos.ne'
    rw [Finset.set_biUnion_insert, union_comm]
    refine ⟨z, N * Nat.card (chart a).G * LA, mul_ne_zero (mul_ne_zero hN hG) hLA, hz,
      fun x y hy hyx b hb => ?_⟩
    rcases hy with hy | hy
    · obtain ⟨M, hM, hMy⟩ := hA x y hy hyx b hb
      refine ⟨M, hM, ((hzAz.mono (compl_subset_compl.2 (singleton_subset_iff.2 hy))).zsmul _).symm
        |>.trans ?_⟩
      have h1 := hMy.zsmul (N * Nat.card (chart a).G)
      rw [smul_smul, smul_smul] at h1
      rw [smul_smul]
      convert h1 using 2 <;> ring
    · obtain ⟨M, hM, hMy⟩ := OrbifoldChart.exists_homologousRel_of_isCompatible
        (h.compatible a x) (h.stabilizerCard_eq a x) (K := {y}) isCompact_singleton
        (singleton_subset_iff.2 (hPc a hy)) (singleton_subset_iff.2 hyx)
        (hb₀.mono (preimage_mono (singleton_subset_iff.2 hy))) hb
      refine ⟨M, hM, ((hzBz.mono (compl_subset_compl.2 (singleton_subset_iff.2 hy))).zsmul _).symm
        |>.trans ?_⟩
      have h1 := hMy.zsmul (N * LA)
      rw [smul_smul, smul_smul] at h1
      rw [smul_smul]
      convert h1 using 2 <;> ring

end StableMappingClass.Moduli
