/-
A manifold cut along a hypersurface with a bicollar.
-/
import Canon.Lemmas.Manifold.BicollarMap
import Canon.Lemmas.Manifold.CutAlongModel.FoldFunction
import Canon.Lemmas.Manifold.RegularCut
import Canon.Manifold.CutAlong

/-!
# Cutting along a hypersurface with a bicollar

A compact hypersurface `Y` in the interior of a manifold `X` has the bicollar `B : Y × ℝ → X`.
Without the part `Y × (-1, 1)` of the bicollar, `X` is a manifold with two more pieces of boundary,
and the rest of the bicollar can be drawn out over the removed part, so that both of these pieces
go onto the hypersurface.  This is `X` cut along `Y`.

## Main definition

* `Manifold.bicollarCompl B`: the manifold without the inner part of the bicollar.

## Main results

* `Manifold.exists_isCutAlong_of_bicollar`: the cut.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {Y X : Type*} {B : Y × ℝ → X}

/-- The manifold without the inner part of the bicollar. -/
def bicollarCompl (B : Y × ℝ → X) : Set X :=
  (B '' {q | |q.2| < 1})ᶜ

/-- The points of the bicollar that are left. -/
theorem apply_mem_bicollarCompl (hinj : Injective B) {q : Y × ℝ} :
    B q ∈ bicollarCompl B ↔ 1 ≤ |q.2| := by
  rw [bicollarCompl, mem_compl_iff, hinj.mem_set_image, mem_ofPred_eq, not_lt]

/-- The points off the bicollar are left. -/
theorem mem_bicollarCompl_of_notMem {x : X} (hx : x ∉ range B) : x ∈ bicollarCompl B :=
  fun ⟨q, _, h⟩ => hx ⟨q, h⟩

variable {n : ℕ} [NeZero n] [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace n) X]
  {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {J : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y]

/-- What is left is closed. -/
theorem isClosed_bicollarCompl (hB : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (𝓡∂ n) ∞ B) :
    IsClosed (bicollarCompl B) :=
  (hB.isOpenMap _ (isOpen_lt (continuous_snd.abs) continuous_const)).isClosed_compl

/-- Away from the two ends, what is left is a neighbourhood of each of its points. -/
theorem bicollarCompl_mem_nhds [T2Space X] [CompactSpace Y]
    (hB : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (𝓡∂ n) ∞ B) {x : X}
    (hx : x ∉ B '' (univ ×ˢ Icc (-1) 1)) : bicollarCompl B ∈ 𝓝 x :=
  mem_of_superset ((isClosed_image_bicollar hB.contMDiff.continuous 1).isOpen_compl.mem_nhds hx)
    fun _ hy ⟨q, hq, h⟩ => hy ⟨q, ⟨mem_univ _, (abs_lt.1 hq).1.le, (abs_lt.1 hq).2.le⟩, h⟩

/-- At the two ends it is not a neighbourhood. -/
theorem bicollarCompl_notMem_nhds (hB : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (𝓡∂ n) ∞ B)
    (hinj : Injective B) {q : Y × ℝ} (hq : |q.2| = 1) : bicollarCompl B ∉ 𝓝 (B q) := fun h => by
  have hc : ContinuousAt (fun s : ℝ => B (q.1, s * q.2)) 1 :=
    (hB.contMDiff.continuous.comp (by fun_prop)).continuousAt
  have h1 : ∀ᶠ s : ℝ in 𝓝 1, B (q.1, s * q.2) ∈ bicollarCompl B :=
    hc.eventually_mem (by rwa [one_mul])
  obtain ⟨s, hs, h0, h2⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
  rw [apply_mem_bicollarCompl hinj, abs_mul, hq, mul_one, abs_of_pos h0] at hs
  exact h2.not_ge hs

/-- At the two ends what is left is cut out by a regular inequality. -/
theorem exists_regular_bicollarCompl (hB : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (𝓡∂ n) ∞ B)
    (hinj : Injective B) {q : Y × ℝ} (hq : |q.2| = 1) : ∃ (h : X → ℝ) (O : Set X), O ∈ 𝓝 (B q) ∧
      ContMDiffOn (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ h O ∧ h (B q) = 0 ∧ mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) h (B q) ≠ 0 ∧
      ∀ y ∈ O, y ∈ bicollarCompl B ↔ 0 ≤ h y := by
  have hqq : q.2 * q.2 = 1 := by rw [← abs_mul_abs_self, hq, one_mul]
  have hi := hB q
  set g := hi.localInverse with hg
  have hgB : g (B q) = q := hi.localInverse_left_inv hi.localInverse_mem_target
  set h : X → ℝ := fun x => q.2 * (g x).2 - 1 with hh
  have hsm : ContMDiffOn (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ h g.source :=
    (((contDiff_const (c := q.2)).mul contDiff_id).sub (contDiff_const (c := (1 : ℝ)))
      (n := ∞)).contMDiff.comp_contMDiffOn fun x hx => (hi.localInverse_contMDiffOn x hx).snd
  have hnhds : g.source ∈ 𝓝 (B q) := g.open_source.mem_nhds hi.localInverse_mem_source
  have hat := hsm.contMDiffAt hnhds
  refine ⟨h, g.source ∩ {x | 0 < q.2 * (g x).2}, inter_mem hnhds ?_, hsm.mono inter_subset_left,
    ?_, fun h0 => ?_, ?_⟩
  · have hc : ContinuousAt (fun x => q.2 * (g x).2) (B q) :=
      (continuousAt_const (y := q.2)).mul
        ((hi.localInverse_contMDiffOn.continuousOn.continuousAt hnhds).snd)
    refine hc.eventually (lt_mem_nhds ?_)
    show 0 < q.2 * (g (B q)).2
    rw [hgB, hqq]
    exact one_pos
  · simp only [hh, hgB, hqq, sub_self]
  · -- the function is `q.2 * s - 1` on the bicollar
    have hev : h ∘ B =ᶠ[𝓝 q] fun p => q.2 * p.2 - 1 := by
      filter_upwards [hi.localInverse_eventuallyEq_left] with p hp
      simp only [hh, comp_apply]
      rw [show g (B p) = p from hp]
    have h1 := mfderiv_comp q (hat.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
    rw [h0, ContinuousLinearMap.zero_comp, hev.mfderiv_eq] at h1
    have h2 : HasMFDerivAt (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun p : Y × ℝ => q.2 * p.2 - 1) q
        ((fderiv ℝ (fun s : ℝ => q.2 * s - 1) q.2).comp (ContinuousLinearMap.snd ℝ EY ℝ)) :=
      HasMFDerivAt.comp (g := fun s : ℝ => q.2 * s - 1) q
        (DifferentiableAt.hasFDerivAt (by fun_prop)).hasMFDerivAt (hasMFDerivAt_snd q)
    rw [h2.mfderiv] at h1
    have h3 := DFunLike.congr_fun h1 ((0 : EY), (1 : ℝ))
    have h4 : fderiv ℝ (fun s : ℝ => q.2 * s - 1) q.2 (1 : ℝ) = q.2 := by
      rw [fderiv_apply_one_eq_deriv]
      simp
    have h5 : q.2 = 0 := h4.symm.trans h3
    rw [h5, abs_zero] at hq
    exact zero_ne_one hq
  · rintro y ⟨hy, hpos⟩
    have hy' : B (g y) = y := hi.localInverse_right_inv hy
    have habs : |(g y).2| = q.2 * (g y).2 := by
      rw [← one_mul |(g y).2|, ← hq, ← abs_mul, abs_of_pos hpos]
    rw [← hy', apply_mem_bicollarCompl hinj, habs, hy', sub_nonneg]

/-- The levels of the bicollar are embedded hypersurfaces. -/
theorem isEmbedding_level [T2Space X] [CompactSpace Y]
    (hB : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (𝓡∂ n) ∞ B) (hinj : Injective B) (t : ℝ) :
    ContMDiff J (𝓡∂ n) ∞ (fun y => B (y, t)) ∧ IsEmbedding (fun y => B (y, t)) ∧
      ∀ y, Injective (mfderiv J (𝓡∂ n) (fun y => B (y, t)) y) := by
  have hs : ContMDiff J (J.prod 𝓘(ℝ, ℝ)) ∞ fun y : Y => (y, t) :=
    contMDiff_id.prodMk contMDiff_const
  have hc := hB.contMDiff.comp hs
  refine ⟨hc, (hc.continuous.isClosedEmbedding fun y z h => congrArg Prod.fst (hinj h)).isEmbedding,
    fun y => ?_⟩
  have h1 := mfderiv_comp y ((hB (y, t)).mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (x := y) (by simp))
  have h2 : HasMFDerivAt J (J.prod 𝓘(ℝ, ℝ)) (fun y : Y => (y, t)) y
      (ContinuousLinearMap.inl ℝ EY ℝ) := (hasMFDerivAt_id y).prodMk (hasMFDerivAt_const t y)
  have h3 : mfderiv J (𝓡∂ n) (fun y => B (y, t)) y =
      (mfderiv (J.prod 𝓘(ℝ, ℝ)) (𝓡∂ n) B (y, t)).comp (ContinuousLinearMap.inl ℝ EY ℝ) := by
    rw [← h2.mfderiv]
    exact h1
  rw [h3]
  exact ((hB (y, t)).mfderivToContinuousLinearEquiv (by simp)).injective.comp
    (LinearMap.inl_injective (R := ℝ) (M := EY) (M₂ := ℝ))

/-- Where the fold rises, drawing out the bicollar is a local diffeomorphism. -/
theorem bijective_mfderiv_bicollarMap_lineFold [T2Space X] [CompactSpace Y]
    (hB : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (𝓡∂ n) ∞ B) (hinj : Injective B) {x : X}
    (hx : x ∈ bicollarCompl B) :
    Bijective (mfderiv (𝓡∂ n) (𝓡∂ n) (bicollarMap B lineFold) x) := by
  have hsm : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ (bicollarMap B lineFold) :=
    contMDiff_bicollarMap hB hinj contDiff_lineFold fun _ => lineFold_of_two_le
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ n) (bicollarMap B lineFold x)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  suffices h : Injective (mfderiv (𝓡∂ n) (𝓡∂ n) (bicollarMap B lineFold) x) from
    ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv (𝓡∂ n) (𝓡∂ n) (bicollarMap B lineFold) x).toLinearMap) rfl).1 h⟩
  by_cases hr : x ∈ range B
  · obtain ⟨q, rfl⟩ := hr
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hd := contDiff_lineFold.differentiable (by simp)
    have e1 := mfderiv_comp q (hsm.mdifferentiableAt (x := B q) hn) ((hB q).mdifferentiableAt hn)
    have e2 := mfderiv_comp (f := Prod.map (id : Y → Y) lineFold) q ((hB _).mdifferentiableAt hn)
      (mdifferentiableAt_id.prodMap' (hd q.2).mdifferentiableAt)
    rw [bicollarMap_comp hinj, e2] at e1
    have h3 := injective_mfderiv_prodMap_id (J := J) (S := Y) hd
      (deriv_lineFold_pos ((apply_mem_bicollarCompl hinj).1 hx)).ne'
    intro v w hvw
    obtain ⟨v, rfl⟩ := ((hB q).mfderivToContinuousLinearEquiv hn).surjective v
    obtain ⟨w, rfl⟩ := ((hB q).mfderivToContinuousLinearEquiv hn).surjective w
    refine congrArg _ (h3 (((hB _).mfderivToContinuousLinearEquiv hn).injective ?_))
    exact (DFunLike.congr_fun e1 v).trans (hvw.trans (DFunLike.congr_fun e1 w).symm)
  · have hev : bicollarMap B lineFold =ᶠ[𝓝 x] id := by
      filter_upwards [(isClosed_image_bicollar hB.contMDiff.continuous 2).isOpen_compl.mem_nhds
        fun ⟨q, _, h⟩ => hr ⟨q, h⟩] with y hy
      exact bicollarMap_of_notMem_image hinj (fun _ => lineFold_of_two_le) hy
    rw [hev.mfderiv_eq, mfderiv_id]
    exact injective_id

/-- Drawing out the bicollar is a proper map. -/
theorem isProperMap_bicollarMap_lineFold [T2Space X] [CompactSpace Y]
    (hB : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (𝓡∂ n) ∞ B) (hinj : Injective B) :
    IsProperMap (bicollarMap B lineFold) := by
  have hc : Continuous (bicollarMap B lineFold) :=
    (contMDiff_bicollarMap hB hinj contDiff_lineFold fun _ => lineFold_of_two_le).continuous
  -- the space is a compact part of the bicollar and a closed set which rests
  set C := B '' (univ ×ˢ Icc (-2 : ℝ) 2) with hC
  have hCc : IsCompact C := (isCompact_univ.prod isCompact_Icc).image hB.contMDiff.continuous
  set D := (B '' {q | |q.2| < 2})ᶜ with hD
  have hDc : IsClosed D :=
    (hB.isOpenMap _ (isOpen_lt continuous_snd.abs continuous_const)).isClosed_compl
  have hCD : ∀ x, x ∈ C ∪ D := fun x => by
    by_contra h
    rw [mem_union, not_or, hD, notMem_compl_iff] at h
    obtain ⟨h1, q, hq, rfl⟩ := h
    exact h1 ⟨q, ⟨mem_univ _, (abs_lt.1 hq).1.le, (abs_lt.1 hq).2.le⟩, rfl⟩
  have hid : ∀ x ∈ D, bicollarMap B lineFold x = x := fun x hx => by
    by_cases hr : x ∈ range B
    · obtain ⟨q, rfl⟩ := hr
      exact bicollarMap_apply_of_eq hinj (lineFold_of_two_le (not_lt.1 fun h => hx ⟨q, h, rfl⟩))
    · exact bicollarMap_of_notMem_range hr _
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨hc, fun Z hZ => ?_, fun y => ?_⟩
  · have h : bicollarMap B lineFold '' Z = bicollarMap B lineFold '' (C ∩ Z) ∪ D ∩ Z := by
      refine subset_antisymm ?_ (union_subset (image_mono inter_subset_right) ?_)
      · rintro _ ⟨x, hx, rfl⟩
        rcases hCD x with h | h
        · exact Or.inl ⟨x, ⟨h, hx⟩, rfl⟩
        · exact Or.inr ((hid x h).symm ▸ ⟨h, hx⟩)
      · exact fun x hx => ⟨x, hx.2, hid x hx.1⟩
    rw [h]
    exact ((hCc.inter_right hZ).image hc).isClosed.union (hDc.inter hZ)
  · have h : bicollarMap B lineFold ⁻¹' {y} = C ∩ bicollarMap B lineFold ⁻¹' {y} ∪ D ∩ {y} := by
      refine subset_antisymm (fun x hx => ?_) (union_subset inter_subset_right ?_)
      · rcases hCD x with h | h
        · exact Or.inl ⟨h, hx⟩
        · exact Or.inr ⟨h, (hid x h).symm.trans hx⟩
      · exact fun x hx => (hid x hx.1).trans hx.2
    rw [h]
    exact (hCc.inter_right (isClosed_singleton.preimage hc)).union
      ((finite_singleton y).subset inter_subset_right).isCompact

/-- **Cutting along a hypersurface with a bicollar.**  Without its inner part `Y × (-1, 1)`, and
with the rest of the bicollar drawn out over it, the manifold is cut along the hypersurface. -/
theorem exists_isCutAlong_of_bicollar {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace n) X] [IsManifold (𝓡∂ n) ∞ X] {EY HY Y : Type}
    [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY] {J : ModelWithCorners ℝ EY HY}
    [J.Boundaryless] [TopologicalSpace Y] [CompactSpace Y] [ChartedSpace HY Y] {B : Y × ℝ → X}
    (hB : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (𝓡∂ n) ∞ B) (hinj : Injective B)
    (hd : Module.finrank ℝ EY + 1 = n) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace n) (bicollarCompl B))
      (_ : IsManifold (𝓡∂ n) ∞ (bicollarCompl B)) (jp jm : Y → bicollarCompl B),
      (∀ y, jp y = B (y, -1)) ∧ (∀ y, jm y = B (y, 1)) ∧
      ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ (Subtype.val : bicollarCompl B → X) ∧
      (∀ x, Bijective (mfderiv (𝓡∂ n) (𝓡∂ n) (Subtype.val : bicollarCompl B → X) x)) ∧
      (∀ {E' H' Z : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
        {K : ModelWithCorners ℝ E' H'} [TopologicalSpace Z] [ChartedSpace H' Z]
        {f : Z → bicollarCompl B}, ContMDiff K (𝓡∂ n) ∞ (Subtype.val ∘ f) →
          ContMDiff K (𝓡∂ n) ∞ f) ∧
      IsCutAlong (𝓡∂ n) (𝓡∂ n) J (fun y => B (y, 0)) (bicollarMap B lineFold ∘ Subtype.val)
        jp jm := by
  have hint : ∀ q, (𝓡∂ n).IsInteriorPoint (B q) := fun q =>
    ((hB q).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  obtain ⟨cs, im, hval, hbij, hbd, hsmooth⟩ := exists_manifold_cut (K := bicollarCompl B)
    fun x hx => by
      by_cases hx' : x ∈ B '' (univ ×ˢ Icc (-1) 1)
      · obtain ⟨q, hq, rfl⟩ := hx'
        exact Or.inr ⟨hint q, exists_regular_bicollarCompl hB hinj
          ((abs_le.2 hq.2).antisymm ((apply_mem_bicollarCompl hinj).1 hx))⟩
      · exact Or.inl (bicollarCompl_mem_nhds hB hx')
  have hmem : ∀ (t : ℝ), |t| = 1 → ∀ y : Y, B (y, t) ∈ bicollarCompl B := fun t ht y =>
    (apply_mem_bicollarCompl hinj).2 ht.ge
  -- the two copies of the hypersurface
  have hcopy : ∀ (t : ℝ) (ht : |t| = 1),
      let j : Y → bicollarCompl B := fun y => ⟨B (y, t), hmem t ht y⟩
      ContMDiff J (𝓡∂ n) ∞ j ∧ IsEmbedding j ∧ ∀ y, Injective (mfderiv J (𝓡∂ n) j y) := by
    intro t ht j
    obtain ⟨h1, h2, h3⟩ := isEmbedding_level hB hinj t
    have hj : ContMDiff J (𝓡∂ n) ∞ j := fun y => hsmooth (f := j) (s := univ) (h1 y)
    refine ⟨hj, .of_comp hj.continuous continuous_subtype_val h2, fun y v w hvw => h3 y ?_⟩
    have h4 := mfderiv_comp y (hval.mdifferentiableAt (x := j y) (by simp))
      (hj.mdifferentiableAt (by simp))
    exact (DFunLike.congr_fun h4 v).trans ((congrArg _ hvw).trans (DFunLike.congr_fun h4 w).symm)
  have h1 : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  refine ⟨cs, im, fun y => ⟨B (y, -1), hmem _ h1 y⟩, fun y => ⟨B (y, 1), hmem _ abs_one y⟩,
    fun _ => rfl, fun _ => rfl, hval, hbij, fun hf x => hsmooth (s := univ) (hf x), ?_, ?_,
    hcopy _ h1, hcopy _ abs_one, ?_, ?_, ?_, ?_⟩
  · rw [finrank_euclideanSpace_fin, hd]
  · obtain ⟨h2, h3, h4⟩ := isEmbedding_level hB hinj 0
    exact ⟨h2, h3, h4, range_subset_iff.2 fun y => hint _⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
    have h := congrArg Prod.snd (hinj (congrArg Subtype.val hz))
    norm_num at h
  · have hsm : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ (bicollarMap B lineFold) :=
      contMDiff_bicollarMap hB hinj contDiff_lineFold fun _ => lineFold_of_two_le
    refine ⟨hsm.comp hval, (isProperMap_bicollarMap_lineFold hB hinj).comp
      (isClosed_bicollarCompl hB).isClosedEmbedding_subtypeVal.isProperMap, fun x => ?_,
      fun x => ?_⟩
    · by_cases hr : x ∈ range B
      · obtain ⟨⟨y, u⟩, rfl⟩ := hr
        obtain ⟨t, ht, rfl⟩ := exists_lineFold_eq u
        exact ⟨⟨B (y, t), (apply_mem_bicollarCompl hinj).2 ht⟩, bicollarMap_apply hinj _ _⟩
      · exact ⟨⟨x, mem_bicollarCompl_of_notMem hr⟩, bicollarMap_of_notMem_range hr _⟩
    · rw [mfderiv_comp x (hsm.mdifferentiableAt (by simp)) (hval.mdifferentiableAt (by simp))]
      exact (bijective_mfderiv_bicollarMap_lineFold hB hinj x.2).comp (hbij x)
  · refine ⟨funext fun y => ?_, funext fun y => ?_, Set.ext fun x => ⟨fun ⟨z, hz⟩ => ?_, ?_⟩,
      fun x hx x' _ h => Subtype.ext ?_⟩
    · exact (bicollarMap_apply hinj _ _).trans (by rw [(lineFold_eq_zero_iff h1.ge).2 h1])
    · exact (bicollarMap_apply hinj _ _).trans (by rw [lineFold_one])
    · obtain ⟨x, hx⟩ := x
      by_cases hr : x ∈ range B
      · obtain ⟨⟨y, t⟩, rfl⟩ := hr
        have ht := (apply_mem_bicollarCompl hinj).1 hx
        have h := congrArg Prod.snd (hinj (hz.trans (bicollarMap_apply hinj _ _)))
        rcases eq_or_eq_neg_of_abs_eq ((lineFold_eq_zero_iff ht).1 h.symm) with rfl | rfl
        · exact Or.inr ⟨y, rfl⟩
        · exact Or.inl ⟨y, rfl⟩
      · exact absurd ⟨_, hz.trans (bicollarMap_of_notMem_range hr _)⟩ hr
    · rintro (⟨y, rfl⟩ | ⟨y, rfl⟩)
      · exact ⟨y, ((bicollarMap_apply hinj _ _).trans
          (by rw [(lineFold_eq_zero_iff h1.ge).2 h1])).symm⟩
      · exact ⟨y, ((bicollarMap_apply hinj _ _).trans (by rw [lineFold_one])).symm⟩
    · obtain ⟨x, hxK⟩ := x
      obtain ⟨x', hxK'⟩ := x'
      replace h : bicollarMap B lineFold x = bicollarMap B lineFold x' := h
      by_cases hr : x ∈ range B <;> by_cases hr' : x' ∈ range B
      · obtain ⟨⟨y, t⟩, rfl⟩ := hr
        obtain ⟨⟨y', t'⟩, rfl⟩ := hr'
        rw [bicollarMap_apply hinj, bicollarMap_apply hinj] at h
        obtain ⟨rfl, ht⟩ := Prod.mk.inj (hinj h)
        rcases eq_or_of_lineFold_eq ((apply_mem_bicollarCompl hinj).1 hxK)
          ((apply_mem_bicollarCompl hinj).1 hxK') ht with rfl | h0
        · rfl
        · exact absurd ⟨y, ((bicollarMap_apply hinj _ _).trans (by rw [h0])).symm⟩ hx
      · obtain ⟨q, rfl⟩ := hr
        rw [bicollarMap_apply hinj, bicollarMap_of_notMem_range hr'] at h
        exact absurd ⟨_, h⟩ hr'
      · obtain ⟨q, rfl⟩ := hr'
        rw [bicollarMap_apply hinj, bicollarMap_of_notMem_range hr] at h
        exact absurd ⟨_, h.symm⟩ hr
      · rwa [bicollarMap_of_notMem_range hr, bicollarMap_of_notMem_range hr'] at h
  · ext x
    refine (hbd x).trans ?_
    obtain ⟨x, hx⟩ := x
    by_cases hr : x ∈ range B
    · obtain ⟨⟨y, t⟩, rfl⟩ := hr
      have hb : ∀ q, ¬(𝓡∂ n).IsBoundaryPoint (B q) := fun q =>
        ((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint q)
      have h2 : ¬(𝓡∂ n).IsBoundaryPoint (bicollarMap B lineFold (B (y, t))) := by
        rw [bicollarMap_apply hinj]
        exact hb _
      refine (or_iff_right (hb _)).trans (Iff.trans ?_ (or_iff_right h2).symm)
      refine ⟨fun h => ?_, ?_⟩
      · have ht : |t| = 1 := by
          refine le_antisymm (not_lt.1 fun h' => h (bicollarCompl_mem_nhds hB ?_))
            ((apply_mem_bicollarCompl hinj).1 hx)
          rintro ⟨q, hq, e⟩
          obtain rfl := hinj e
          exact h'.not_ge (abs_le.2 hq.2)
        rcases eq_or_eq_neg_of_abs_eq ht with rfl | rfl
        · exact Or.inr ⟨y, rfl⟩
        · exact Or.inl ⟨y, rfl⟩
      · rintro (⟨z, hz⟩ | ⟨z, hz⟩) <;> rw [← congrArg Subtype.val hz]
        · exact bicollarCompl_notMem_nhds hB hinj h1
        · exact bicollarCompl_notMem_nhds hB hinj abs_one
    · have h2 : bicollarCompl B ∈ 𝓝 x := bicollarCompl_mem_nhds hB fun ⟨q, _, h⟩ => hr ⟨q, h⟩
      refine (or_iff_left (not_not_intro h2)).trans (Iff.trans ?_ (or_iff_left ?_).symm)
      · show _ ↔ (𝓡∂ n).IsBoundaryPoint (bicollarMap B lineFold x)
        rw [bicollarMap_of_notMem_range hr]
      · rintro (⟨y, h⟩ | ⟨y, h⟩) <;> exact hr ⟨_, congrArg Subtype.val h⟩

end Manifold

end
