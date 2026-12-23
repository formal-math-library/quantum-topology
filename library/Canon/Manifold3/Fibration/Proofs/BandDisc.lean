/-
The complement of a system of half bands of a bordered surface.
-/
import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody
import Canon.Other.Proofs.Lemmas.Manifold.LocalAgreement
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SimplyConnectedClassification
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Topology.BandInjective
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Canon.Other.Proofs.Lemmas.Topology.RadialExtension

/-!
# The complement of half bands in a bordered surface

A compact connected surface with boundary has disjoint bands across it, open inside, such that the
complement of their middles is path connected and has no loop that is essential in the surface.
The complement of the open half bands is then a closed disc, so two such surfaces are homeomorphic
by a map with given values on the bands and on the boundary as soon as these values agree.

## Main results

* `Manifold3.exists_bandCore_disc`: the complement of the half bands is a disc.
* `Manifold3.exists_homeomorph_of_bands`: the homeomorphism.
-/

noncomputable section

open Set Function Topology Metric Canon
open scoped Manifold

namespace Manifold3

/-- Bands across a surface, numbered by `Fin k`. -/
private abbrev Band (k : ℕ) : Type := (Fin k × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1

/-- The closed rectangle a corner of which models a point on a face of a half band. -/
private def cornerRect : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Icc (-1 : ℝ) 1 ∧ y 1 ∈ Icc (1 / 2 : ℝ) 1}

private theorem continuous_coord (i : Fin 2) :
    Continuous fun y : EuclideanSpace ℝ (Fin 2) => y i :=
  PiLp.continuous_apply 2 _ i

private theorem isClosed_cornerRect : IsClosed cornerRect :=
  (isClosed_Icc.preimage (continuous_coord 0)).inter (isClosed_Icc.preimage (continuous_coord 1))

private theorem convex_cornerRect : Convex ℝ cornerRect :=
  ((convex_Icc _ _).linear_preimage
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap).inter
    ((convex_Icc _ _).linear_preimage
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap)

private theorem mem_interior_cornerRect {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ interior cornerRect ↔ y 0 ∈ Ioo (-1 : ℝ) 1 ∧ y 1 ∈ Ioo (1 / 2 : ℝ) 1 := by
  let π₂ : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    (PiLp.homeomorph 2 fun _ : Fin 2 ↦ ℝ).trans Homeomorph.finTwoArrow
  rw [show cornerRect = π₂ ⁻¹' (Icc (-1 : ℝ) 1 ×ˢ Icc (1 / 2 : ℝ) 1) from rfl,
    ← π₂.preimage_interior, interior_prod_eq, interior_Icc, interior_Icc]
  rfl

private theorem nonempty_interior_cornerRect : (interior cornerRect).Nonempty :=
  ⟨!₂[0, 3 / 4], mem_interior_cornerRect.2 ⟨by norm_num, by norm_num⟩⟩

/-- The rim of a disc read on the circle. -/
private def rimCircle {Q : Type*} [TopologicalSpace Q] {K R : Set Q}
    (f : ↥K ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (hRK : R ⊆ K)
    (hf : ∀ z : K, ‖(f z : EuclideanSpace ℝ (Fin 2))‖ = 1 ↔ (z : Q) ∈ R) :
    sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ ↥R where
  toFun θ := ⟨f.symm ⟨θ, sphere_subset_closedBall θ.2⟩, (hf _).1 (by
    rw [f.apply_symm_apply]; exact mem_sphere_zero_iff_norm.1 θ.2)⟩
  invFun z := ⟨f ⟨z, hRK z.2⟩, mem_sphere_zero_iff_norm.2 ((hf _).2 z.2)⟩
  left_inv θ :=
    Subtype.ext (congrArg Subtype.val (f.apply_symm_apply ⟨θ, sphere_subset_closedBall θ.2⟩) :)
  right_inv z := Subtype.ext (congrArg Subtype.val (f.symm_apply_apply ⟨z, hRK z.2⟩) :)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {P : Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P]
  [ChartedSpace (EuclideanHalfSpace 2) P] {k : ℕ} {β : Band k → P}

omit [CompactSpace P] [ChartedSpace (EuclideanHalfSpace 2) P] in
private theorem isClosed_image (hβ : IsEmbedding β) {V : Set (Band k)} (hV : IsClosed V) :
    IsClosed (β '' V) :=
  (hV.isCompact.image hβ.continuous).isClosed

omit [CompactSpace P] [ChartedSpace (EuclideanHalfSpace 2) P] in
private theorem isOpen_image (hβ : IsEmbedding β) (hopen : IsOpen (β '' {q | |(q.2 : ℝ)| < 1}))
    {V : Set (Band k)} (hV : IsOpen V) (hV1 : ∀ q ∈ V, |(q.2 : ℝ)| < 1) : IsOpen (β '' V) := by
  convert hopen.sdiff (isClosed_image hβ hV.isClosed_compl) using 1
  rw [← image_sdiff hβ.injective]
  congr 1
  ext q
  exact ⟨fun h => ⟨hV1 q h, not_not.2 h⟩, fun h => not_not.1 h.2⟩

variable (hβ : IsEmbedding β) (hopen : IsOpen (β '' {q | |(q.2 : ℝ)| < 1}))
  (hmem : ∀ q, β q ∈ (𝓡∂ 2).boundary P ↔ |(q.1.2 : ℝ)| = 1)

/-- The complement of the open half bands. -/
private abbrev core (β : Band k → P) : Set P := (β '' {q | |(q.2 : ℝ)| < 1 / 2})ᶜ

/-- The rim of the complement of the open half bands. -/
private abbrev coreRim (β : Band k → P) : Set P :=
  {z | z ∈ core β ∧ (z ∈ (𝓡∂ 2).boundary P ∨ ∃ q, |(q.2 : ℝ)| = 1 / 2 ∧ β q = z)}

include hβ in
omit [CompactSpace P] [ChartedSpace (EuclideanHalfSpace 2) P] [T2Space P] in
private theorem mem_core_iff (q : Band k) : β q ∈ core β ↔ 1 / 2 ≤ |(q.2 : ℝ)| := by
  rw [mem_compl_iff, hβ.injective.mem_set_image, mem_ofPred_eq, not_lt]

include hβ hopen in
omit [CompactSpace P] [ChartedSpace (EuclideanHalfSpace 2) P] in
private theorem isClosed_core : IsClosed (core β) :=
  (isOpen_image hβ hopen (isOpen_lt (by fun_prop) continuous_const)
    fun _ h => lt_trans (mem_ofPred.1 h) (by norm_num)).isClosed_compl

include hβ hopen in
/-- The complement of the open half bands is a surface with boundary its rim. -/
private theorem isManifold_core :
    IsTopologicalManifoldWithBoundary 2 (core β) ∧
      Subtype.val '' manifoldBoundary 2 (core β) = coreRim β := by
  have : SecondCountableTopology P :=
    have := (𝓡∂ 2).secondCountableTopology
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) P
  have hP : IsTopologicalManifoldWithBoundary 2 P :=
    isTopologicalManifoldWithBoundary_of_chartedSpace
  have key : ∀ x : core β,
      (∃ e : OpenPartialHomeomorph (core β) (EuclideanHalfSpace 2), x ∈ e.source) ∧
        (x ∈ manifoldBoundary 2 (core β) ↔
          (x : P) ∈ (𝓡∂ 2).boundary P ∨ ∃ q, |(q.2 : ℝ)| = 1 / 2 ∧ β q = x) := by
    rintro ⟨x, hx⟩
    by_cases h : ∃ q, |(q.2 : ℝ)| = 1 / 2 ∧ β q = x
    · obtain ⟨⟨⟨j, a⟩, t⟩, ht, rfl⟩ := h
      simp only at ht
      set s : ℝ := 2 * t with hs
      have hs1 : |s| = 1 := by rw [hs, abs_mul, ht]; norm_num
      have hss : s * s = 1 := by rw [← abs_mul_abs_self, hs1, one_mul]
      let D : Set cornerRect := {y | (y : EuclideanSpace ℝ (Fin 2)) 1 < 1}
      have hD : IsOpen D :=
        isOpen_lt ((continuous_coord 1).comp continuous_subtype_val) continuous_const
      let ι : D → Band k := fun y => ((j, ⟨_, y.1.2.1⟩), ⟨s * y.1.1 1, abs_le.1 (by
        rw [abs_mul, hs1, one_mul, abs_of_nonneg (by linarith [y.1.2.2.1] : (0 : ℝ) ≤ y.1.1 1)]
        exact y.1.2.2.2)⟩)
      have hιc : Continuous ι := by fun_prop
      have hιr : range ι = {q | q.1.1 = j ∧ 1 / 2 ≤ s * q.2 ∧ s * q.2 < 1} := by
        refine Subset.antisymm (range_subset_iff.2 fun y => ?_) fun q hq => ?_
        · show j = j ∧ 1 / 2 ≤ s * (s * y.1.1 1) ∧ s * (s * y.1.1 1) < 1
          rw [← mul_assoc, hss, one_mul]
          exact ⟨rfl, y.1.2.2.1, y.2⟩
        · refine ⟨⟨⟨!₂[(q.1.2 : ℝ), s * q.2], ?_, ?_⟩, ?_⟩, ?_⟩
          · simp
          · exact ⟨by simpa using hq.2.1, by simpa using hq.2.2.le⟩
          · show (!₂[(q.1.2 : ℝ), s * q.2] : EuclideanSpace ℝ (Fin 2)) 1 < 1
            simpa using hq.2.2
          · refine Prod.ext (Prod.ext hq.1.symm (Subtype.ext (by simp [ι]))) (Subtype.ext ?_)
            simp [ι, ← mul_assoc, hss]
      have hιe : IsEmbedding ι := by
        refine IsEmbedding.of_comp hιc
          (g := fun q : Band k => (!₂[(q.1.2 : ℝ), s * q.2] : EuclideanSpace ℝ (Fin 2)))
          (by fun_prop) ?_
        convert (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal :
          IsEmbedding fun y : D => ((y : cornerRect) : EuclideanSpace ℝ (Fin 2))) using 1
        funext y
        ext i
        fin_cases i <;> simp [ι, ← mul_assoc, hss]
      let ψ : D → core β := fun y => ⟨β (ι y), (mem_core_iff hβ _).2 (by
        show 1 / 2 ≤ |s * y.1.1 1|
        rw [abs_mul, hs1, one_mul]
        exact y.1.2.2.1.trans (le_abs_self _))⟩
      have hψ : IsOpenEmbedding ψ := by
        refine ⟨(hβ.comp hιe).codRestrict _ _, ?_⟩
        have hW := isOpen_image hβ hopen
          (V := {q | q.1.1 = j ∧ 0 < s * q.2 ∧ |(q.2 : ℝ)| < 1})
          (((isOpen_discrete {j}).preimage (continuous_fst.comp continuous_fst)).inter
            ((isOpen_lt continuous_const
              (continuous_const.mul (continuous_subtype_val.comp continuous_snd))).inter
              (isOpen_lt (continuous_subtype_val.comp continuous_snd).abs continuous_const)))
          fun q hq => hq.2.2
        convert hW.preimage continuous_subtype_val using 1
        ext ⟨z, hz⟩
        constructor
        · rintro ⟨y, hy⟩
          have := hιr.subset (mem_range_self y)
          refine ⟨ι y, ⟨this.1, by linarith [this.2.1], ?_⟩, congrArg Subtype.val hy⟩
          have e := abs_mul s ((ι y).2 : ℝ)
          rw [hs1, one_mul, abs_of_pos (by linarith [this.2.1])] at e
          exact e ▸ this.2.2
        · rintro ⟨q, ⟨hq1, hq2, hq3⟩, rfl⟩
          have h1 : s * q.2 = |(q.2 : ℝ)| := by
            rw [← abs_of_pos hq2, abs_mul, hs1, one_mul]
          obtain ⟨y, rfl⟩ := hιr.superset
            ⟨hq1, h1 ▸ (mem_core_iff hβ q).1 hz, h1 ▸ hq3⟩
          exact ⟨y, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y, ι y = ((j, a), t) := by
        refine hιr.superset ⟨rfl, ?_, ?_⟩ <;> show _ <;>
          rw [show s * (t : ℝ) = 2 * (|(t : ℝ)| * |(t : ℝ)|) by rw [abs_mul_abs_self, hs]; ring,
            ht] <;> norm_num
      have hyx : ψ y = ⟨β ((j, a), t), hx⟩ := Subtype.ext (congrArg β hy)
      have : Nonempty D := ⟨y⟩
      have hC := isTopologicalManifoldWithBoundary_of_convex convex_cornerRect isClosed_cornerRect
        nonempty_interior_cornerRect ((isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2)))
          (r := 2)).subset fun z hz => by
            rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num),
              Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
            nlinarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2])
      obtain ⟨c, hc⟩ := (hC.of_isOpenEmbedding hD.isOpenEmbedding_subtypeVal).exists_chart y
      rw [← hyx]
      refine ⟨⟨(hψ.toOpenPartialHomeomorph ψ).symm.trans c, ⟨⟨y, mem_univ _, rfl⟩, ?_⟩⟩,
        iff_of_true ?_ (.inr ⟨ι y, ?_, rfl⟩)⟩
      · show (hψ.toOpenPartialHomeomorph ψ).symm (ψ y) ∈ c.source
        rw [hψ.toOpenPartialHomeomorph_left_inv]
        exact hc
      · rw [mem_manifoldBoundary_iff_of_isOpenEmbedding hψ,
          ← mem_manifoldBoundary_iff_of_isOpenEmbedding hD.isOpenEmbedding_subtypeVal,
          mem_manifoldBoundary_convex_iff convex_cornerRect isClosed_cornerRect
            nonempty_interior_cornerRect, isClosed_cornerRect.frontier_eq]
        refine ⟨y.1.2, fun h => ?_⟩
        have h1 := (mem_interior_cornerRect.1 h).2.1
        have h2 : s * y.1.1 1 = t := congrArg (fun q : Band k => (q.2 : ℝ)) hy
        have h3 : |s * y.1.1 1| = 1 / 2 := by rw [h2, ht]
        rw [abs_mul, hs1, one_mul, abs_of_pos (by linarith)] at h3
        linarith
      · rw [hy]; exact ht
    · rw [or_iff_left h]
      let O : Set P := (β '' {q | |(q.2 : ℝ)| ≤ 1 / 2})ᶜ
      have hO : IsOpen O :=
        (isClosed_image hβ (isClosed_le (by fun_prop) continuous_const)).isOpen_compl
      have hxO : x ∈ O := by
        rintro ⟨q, hq, rfl⟩
        exact h ⟨q, le_antisymm (mem_ofPred.1 hq) ((mem_core_iff hβ q).1 hx), rfl⟩
      have hOK : O ⊆ core β := compl_subset_compl.2 (image_mono fun q hq => (mem_ofPred.1 hq).le)
      have hj : IsOpenEmbedding (inclusion hOK) := by
        refine ⟨.inclusion hOK, ?_⟩
        rw [range_inclusion]
        exact hO.preimage continuous_subtype_val
      have : Nonempty O := ⟨⟨x, hxO⟩⟩
      obtain ⟨c, hc⟩ :=
        (hP.of_isOpenEmbedding hO.isOpenEmbedding_subtypeVal).exists_chart ⟨x, hxO⟩
      refine ⟨⟨(hj.toOpenPartialHomeomorph _).symm.trans c,
        ⟨⟨⟨x, hxO⟩, mem_univ _, rfl⟩, ?_⟩⟩, ?_⟩
      · show (hj.toOpenPartialHomeomorph _).symm (inclusion hOK ⟨x, hxO⟩) ∈ c.source
        rw [hj.toOpenPartialHomeomorph_left_inv]
        exact hc
      · rw [show (⟨x, hx⟩ : core β) = inclusion hOK ⟨x, hxO⟩ from rfl,
          mem_manifoldBoundary_iff_of_isOpenEmbedding hj,
          ← mem_manifoldBoundary_iff_of_isOpenEmbedding hO.isOpenEmbedding_subtypeVal,
          manifoldBoundary_eq_boundary]
  refine ⟨⟨inferInstance, inferInstance, fun x => (key x).1⟩, Set.ext fun z => ?_⟩
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, (key x).2.1 hx⟩,
    fun hz => ⟨⟨z, hz.1⟩, (key ⟨z, hz.1⟩).2.2 hz.2, rfl⟩⟩

variable (hbd : ((𝓡∂ 2).boundary P).Nonempty)
  (hconn : IsPathConnected (range fun a => β (a, ⟨0, by norm_num⟩))ᶜ)
  (hnull : ∀ (x : P) (l : Path x x), (∀ t, l t ∉ range fun a => β (a, ⟨0, by norm_num⟩)) →
    l.Homotopic (Path.refl x))

include hβ hopen hconn hnull in
omit [CompactSpace P] in
/-- The complement of the open half bands is simply connected. -/
private theorem simplyConnectedSpace_core : SimplyConnectedSpace (core β) := by
  have : LocallyPathConnectedSpace P := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2)
  have hnice : ∀ x : P, ∀ O ∈ 𝓝 x,
      ∃ N : Set P, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N := fun x O hO => by
    obtain ⟨N, hNO, hN, hxN, hs⟩ := exists_isOpen_isSimplyConnected_subset (𝓡∂ 2) x O hO
    exact ⟨N, hN, hxN, hNO, hs.simplyConnectedSpace⟩
  set S : Set P := range fun a => β (a, ⟨0, by norm_num⟩)
  let e : Fin k × Icc (-1 : ℝ) 1 ≃ₜ ↥S :=
    (hβ.comp (isEmbedding_prodMkLeft (⟨0, by norm_num⟩ : Icc (-1 : ℝ) 1))).toHomeomorph
  have he : ∀ x : S, β (e.symm x, ⟨0, by norm_num⟩) = x := fun x =>
    congrArg Subtype.val (e.apply_symm_apply x)
  let band : ↥S × Icc (-2 : ℝ) 2 → P := fun p => β (e.symm p.1, ⟨(p.2 : ℝ) / 2,
    by linarith [p.2.2.1], by linarith [p.2.2.2]⟩)
  have hbc : Continuous band := by fun_prop
  have : CompactSpace ↥S := e.compactSpace
  have hbi : Injective band := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hβ.injective h)
    exact Prod.ext (e.symm.injective h1) (Subtype.ext (by
      have := congrArg Subtype.val h2
      simp only at this
      linarith))
  have himage : ∀ r : ℝ, band '' {p | |(p.2 : ℝ)| < r} = β '' {q | |(q.2 : ℝ)| < r / 2} := by
    intro r
    refine Subset.antisymm (image_subset_iff.2 fun p hp => ⟨_, ?_, rfl⟩) ?_
    · show |(p.2 : ℝ) / 2| < r / 2
      rw [abs_div, abs_two]
      linarith [mem_ofPred.1 hp]
    · rintro _ ⟨⟨a, t⟩, ht, rfl⟩
      refine ⟨(e a, ⟨2 * t, by linarith [t.2.1], by linarith [t.2.2]⟩), ?_, ?_⟩
      · show |2 * (t : ℝ)| < r
        rw [abs_mul, abs_two]
        linarith [show |(t : ℝ)| < r / 2 from ht]
      · exact congrArg β (Prod.ext (e.symm_apply_apply a) (Subtype.ext (by simp)))
  let u : SurfaceBand (∅ : Set P) S :=
    { band := band
      isClosedEmbedding := hbc.isClosedEmbedding hbi
      isOpen_inside := by rw [himage, show (2 : ℝ) / 2 = 1 by norm_num]; exact hopen
      band_zero := fun x =>
        (congrArg (fun t => β (e.symm x, t)) (Subtype.ext (by simp))).trans (he x)
      band_mem_iff := fun _ => Iff.rfl }
  have hu : u.core = core β := by
    show (band '' {p | |(p.2 : ℝ)| < 1})ᶜ = _
    rw [himage]
  -- loops of the middles die in them
  have hinj : ∀ x : S, Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, P)) x) := fun x => by
    have hsub : Subsingleton (FundamentalGroup (Fin k × Icc (-1 : ℝ) 1) (e.symm x)) := by
      refine ⟨fun l l' => ?_⟩
      have h1 : ∀ l : Path (e.symm x) (e.symm x), l.Homotopic (Path.refl _) := fun l => by
        have hfst : ∀ t, (l t).1 = (e.symm x).1 := fun t => by
          have := ((isPreconnected_range l.continuous).image Prod.fst continuous_fst.continuousOn)
          exact this.subsingleton (mem_image_of_mem _ (mem_range_self t))
            (mem_image_of_mem _ ⟨0, l.source⟩)
        have : ContractibleSpace (Icc (-1 : ℝ) 1) :=
          (convex_Icc _ _).contractibleSpace ⟨0, by norm_num⟩
        obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (l.map continuous_snd)
          (Path.refl (e.symm x).2)
        exact ⟨(H.map ⟨fun a => ((e.symm x).1, a), by fun_prop⟩).cast
          (Path.ext (funext fun t => Prod.ext (hfst t).symm rfl)) rfl⟩
      induction l using Path.Homotopic.Quotient.ind with | mk l => ?_
      induction l' using Path.Homotopic.Quotient.ind with | mk l' => ?_
      exact Path.Homotopic.Quotient.eq.2 ((h1 l).trans (h1 l').symm)
    have : Subsingleton (FundamentalGroup S x) := by
      have hb := bijective_fundamentalGroup_map_homeomorph e (e.symm x)
      rw [show x = e (e.symm x) from (e.apply_symm_apply x).symm]
      exact hb.2.subsingleton
    exact injective_of_subsingleton _
  rw [← hu]
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨?_, fun x l => ?_⟩
  · obtain ⟨z, hz, hjoin⟩ := hconn
    refine ⟨?_, fun x y => ?_⟩
    · exact ⟨⟨_, u.slide_pushOut_one_mem_core z⟩⟩
    · obtain ⟨η, hη⟩ := (hjoin (u.core_subset_compl x.2)).symm.trans
        (hjoin (u.core_subset_compl y.2))
      obtain ⟨η', hη', -⟩ := u.exists_path_core x.2 y.2 η hη
      exact ⟨⟨fun t => ⟨η' t, hη' t⟩, η'.continuous.subtype_mk _⟩, Subtype.ext η'.source,
        Subtype.ext η'.target⟩
  · refine Path.Homotopic.Quotient.eq.1 (u.injective_map_core hnice hinj x x ?_)
    exact Path.Homotopic.Quotient.eq.2
      (hnull x (l.map continuous_subtype_val) fun t => u.core_subset_compl (l t).2)

include hβ hopen hbd hconn hnull in
/-- **The complement of the open half bands is a disc**, its rim going to the circle. -/
theorem exists_bandCore_disc :
    ∃ φ : ↥(β '' {q | |(q.2 : ℝ)| < 1 / 2})ᶜ ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ z, ‖(φ z : EuclideanSpace ℝ (Fin 2))‖ = 1 ↔
        (z : P) ∈ (𝓡∂ 2).boundary P ∨ ∃ q, |(q.2 : ℝ)| = 1 / 2 ∧ β q = z := by
  obtain ⟨hK, hKb⟩ := isManifold_core hβ hopen
  have : SimplyConnectedSpace (core β) := simplyConnectedSpace_core hβ hopen hconn hnull
  have : CompactSpace (core β) :=
    isCompact_iff_compactSpace.1 (isClosed_core hβ hopen).isCompact
  have hne : (coreRim β).Nonempty := by
    obtain ⟨p, hp⟩ := hbd
    by_cases hpK : p ∈ core β
    · exact ⟨p, hpK, .inl hp⟩
    · obtain ⟨q, -, rfl⟩ := not_not.1 hpK
      let q' : Band k := (q.1, ⟨1 / 2, by norm_num⟩)
      exact ⟨β q', (mem_core_iff hβ q').2 (le_of_eq (by simp [q'])),
        .inr ⟨q', by simp [q'], rfl⟩⟩
  obtain ⟨φ⟩ := nonempty_homeomorph_closedBall_of_simplyConnected hK
    (by obtain ⟨z, hz⟩ := hne; obtain ⟨x, hx, -⟩ := hKb.superset hz; exact ⟨x, hx⟩)
  let r : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z ↦ by simp
  refine ⟨φ.trans r, fun z => ?_⟩
  rw [← mem_manifoldBoundary_closedBall_iff, ← image_manifoldBoundary (φ.trans r),
    (φ.trans r).injective.mem_set_image]
  constructor
  · intro hz
    exact (hKb.subset (mem_image_of_mem _ hz)).2
  · intro hz
    obtain ⟨x, hx, hxz⟩ := hKb.superset (show (z : P) ∈ coreRim β from ⟨z.2, hz⟩)
    rwa [← Subtype.ext hxz]

include hβ hopen hmem hbd hconn hnull in
/-- **Surfaces cut into discs by bands.**  A homeomorphism between the boundaries that agrees
with two systems of bands on the boundary extends to one of the surfaces that agrees with them on
the half bands. -/
theorem exists_homeomorph_of_bands {P' : Type*} [TopologicalSpace P'] [T2Space P']
    [CompactSpace P'] [ChartedSpace (EuclideanHalfSpace 2) P']
    {β' : Band k → P'} (hβ' : IsEmbedding β') (hopen' : IsOpen (β' '' {q | |(q.2 : ℝ)| < 1}))
    (hmem' : ∀ q, β' q ∈ (𝓡∂ 2).boundary P' ↔ |(q.1.2 : ℝ)| = 1)
    (hconn' : IsPathConnected (range fun a => β' (a, ⟨0, by norm_num⟩))ᶜ)
    (hnull' : ∀ (x : P') (l : Path x x),
      (∀ t, l t ∉ range fun a => β' (a, ⟨0, by norm_num⟩)) → l.Homotopic (Path.refl x))
    (μ : (𝓡∂ 2).boundary P ≃ₜ (𝓡∂ 2).boundary P')
    (hμ : ∀ q (h : β q ∈ (𝓡∂ 2).boundary P), (μ ⟨β q, h⟩ : P') = β' q) :
    ∃ g : P ≃ₜ P', (∀ q, |(q.2 : ℝ)| ≤ 1 / 2 → g (β q) = β' q) ∧
      ∀ p : (𝓡∂ 2).boundary P, g p = μ p := by
  classical
  have hbd' : ((𝓡∂ 2).boundary P').Nonempty := by
    obtain ⟨p, hp⟩ := hbd
    exact ⟨_, (μ ⟨p, hp⟩).2⟩
  obtain ⟨φ, hφ⟩ := exists_bandCore_disc hβ hopen hbd hconn hnull
  obtain ⟨φ', hφ'⟩ := exists_bandCore_disc hβ' hopen' hbd' hconn' hnull'
  -- the values prescribed on the bands and on the boundary
  let B : P → Set P' := fun z =>
    {w | (∃ q, β q = z ∧ β' q = w) ∨ ∃ h : z ∈ (𝓡∂ 2).boundary P, (μ ⟨z, h⟩ : P') = w}
  have huniq : ∀ {z w w'}, w ∈ B z → w' ∈ B z → w = w' := by
    rintro z w w' (⟨q, rfl, rfl⟩ | ⟨hz, rfl⟩) (⟨q', hq', rfl⟩ | ⟨hz', rfl⟩)
    · rw [hβ.injective hq']
    · exact (hμ q hz').symm
    · subst hq'; exact hμ q' hz
    · rfl
  have hinj : ∀ {z z' w}, w ∈ B z → w ∈ B z' → z = z' := by
    rintro z z' w (⟨q, rfl, rfl⟩ | ⟨hz, rfl⟩) (⟨q', hq', e⟩ | ⟨hz', e⟩)
    · rw [← hq', hβ'.injective e]
    · have hb : β q ∈ (𝓡∂ 2).boundary P := (hmem q).2 ((hmem' q).1 (e ▸ (μ ⟨z', hz'⟩).2))
      exact congrArg Subtype.val (μ.injective (Subtype.ext ((hμ q hb).trans e.symm)) :
        (⟨β q, hb⟩ : (𝓡∂ 2).boundary P) = ⟨z', hz'⟩)
    · have hb : β q' ∈ (𝓡∂ 2).boundary P := (hmem q').2 ((hmem' q').1 (e ▸ (μ ⟨z, hz⟩).2))
      rw [← hq']
      exact (congrArg Subtype.val (μ.injective (Subtype.ext ((hμ q' hb).trans e)) :
        (⟨β q', hb⟩ : (𝓡∂ 2).boundary P) = ⟨z, hz⟩)).symm
    · exact congrArg Subtype.val (μ.injective (Subtype.ext e.symm) :
        (⟨z, hz⟩ : (𝓡∂ 2).boundary P) = ⟨z', hz'⟩)
  have hrim : ∀ z ∈ coreRim β, ∃ w ∈ coreRim β', w ∈ B z := by
    rintro z ⟨hzK, hz | ⟨q, hq, rfl⟩⟩
    · refine ⟨μ ⟨z, hz⟩, ⟨?_, .inl (μ _).2⟩, .inr ⟨hz, rfl⟩⟩
      rintro ⟨q, hq, e⟩
      refine hzK ⟨q, hq, hinj (.inl ⟨q, rfl, rfl⟩) (.inr ⟨hz, e.symm⟩)⟩
    · exact ⟨β' q, ⟨(mem_core_iff hβ' q).2 hq.ge, .inr ⟨q, hq, rfl⟩⟩, .inl ⟨q, rfl, rfl⟩⟩
  choose m hm hmB using fun z : ↥(coreRim β) => hrim z z.2
  let m' : ↥(coreRim β) → ↥(coreRim β') := fun z => ⟨m z, hm z⟩
  have hbc : IsClosed ((𝓡∂ 2).boundary P) := by
    rw [← manifoldBoundary_eq_boundary]
    exact isClosed_manifoldBoundary
  have hclosed : IsClosed (coreRim β) := by
    refine (isClosed_core hβ hopen).inter (IsClosed.union ?_ ?_)
    · exact hbc
    · show IsClosed (β '' {q | |(q.2 : ℝ)| = 1 / 2})
      exact isClosed_image hβ (isClosed_eq (continuous_subtype_val.comp continuous_snd).abs
        continuous_const)
  have : CompactSpace ↥(coreRim β) := isCompact_iff_compactSpace.1 hclosed.isCompact
  have hmc : Continuous m' := by
    refine Continuous.subtype_mk ?_ _
    have hcov : (univ : Set ↥(coreRim β)) =
        Subtype.val ⁻¹' ((𝓡∂ 2).boundary P) ∪ Subtype.val ⁻¹' range β :=
      (eq_univ_of_forall fun z => z.2.2.imp id fun ⟨q, _, e⟩ => ⟨q, e⟩).symm
    rw [← continuousOn_univ, hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (hbc.preimage continuous_subtype_val)
      ((isCompact_range hβ.continuous).isClosed.preimage continuous_subtype_val)
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp (μ.continuous.comp (Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_subtype_val) fun z => z.2))).congr fun z => ?_
      exact huniq (.inr ⟨z.2, rfl⟩) (hmB z.1)
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (hβ'.continuous.comp (hβ.toHomeomorph.symm.continuous.comp (Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_subtype_val) fun z => z.2))).congr fun z => ?_
      exact huniq (.inl ⟨_, congrArg Subtype.val
        (hβ.toHomeomorph.apply_symm_apply ⟨_, z.2⟩), rfl⟩) (hmB z.1)
  have hmb : Bijective m' := by
    refine ⟨fun z z' h => Subtype.ext (hinj (hmB z) ?_), fun w => ?_⟩
    · rw [show m z = m z' from congrArg Subtype.val h]
      exact hmB z'
    · obtain ⟨hwK, hw | ⟨q, hq, hqw⟩⟩ := w.2
      · refine ⟨⟨μ.symm ⟨w, hw⟩, ?_, .inl (μ.symm _).2⟩, Subtype.ext (huniq (hmB _)
          (.inr ⟨(μ.symm ⟨_, hw⟩).2, congrArg Subtype.val (μ.apply_symm_apply _)⟩))⟩
        rintro ⟨q, hq, e⟩
        refine hwK ⟨q, hq, huniq (z := β q) (.inl ⟨q, rfl, rfl⟩) (.inr ⟨e ▸ (μ.symm _).2, ?_⟩)⟩
        rw [show (⟨β q, e ▸ (μ.symm ⟨_, hw⟩).2⟩ : (𝓡∂ 2).boundary P) = μ.symm ⟨_, hw⟩ from
          Subtype.ext e, μ.apply_symm_apply]
      · exact ⟨⟨β q, (mem_core_iff hβ q).2 hq.ge, .inr ⟨q, hq, rfl⟩⟩,
          Subtype.ext ((huniq (hmB _) (.inl ⟨q, rfl, rfl⟩)).trans hqw)⟩
  -- the two rims as the circle
  let c := rimCircle (R := coreRim β) φ (fun z hz => hz.1)
    fun z => (hφ z).trans (and_iff_right z.2).symm
  let c' := rimCircle (R := coreRim β') φ' (fun z hz => hz.1)
    fun z => (hφ' z).trans (and_iff_right z.2).symm
  let σ := c.trans ((hmc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective m' hmb)).trans c'.symm)
  let Gk : ↥(core β) ≃ₜ ↥(core β') :=
    φ.trans (((radialHomeomorph σ).subtype fun x => by simp).trans φ'.symm)
  have hGk : ∀ z : ↥(coreRim β), (Gk ⟨z, z.2.1⟩ : P') = m z := fun z => by
    have h1 : radialHomeomorph σ (c.symm z : EuclideanSpace ℝ (Fin 2)) = σ (c.symm z) :=
      radialHomeomorph_coe σ _
    have h2 : σ (c.symm z) = c'.symm (m' z) := by
      show c'.symm (m' (c (c.symm z))) = _
      rw [c.apply_symm_apply]
    have h3 : ((radialHomeomorph σ).subtype fun x => by simp :
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ _) (φ ⟨z, z.2.1⟩) =
        φ' ⟨m z, (hm z).1⟩ := Subtype.ext (h1.trans (congrArg Subtype.val h2))
    exact (congrArg (fun w => (φ'.symm w : P')) h3).trans
      (congrArg Subtype.val (φ'.symm_apply_apply ⟨m z, (hm z).1⟩))
  -- glue it with the half bands
  let half : Set P := β '' {q | |(q.2 : ℝ)| ≤ 1 / 2}
  have hhalf : ∀ {z}, z ∉ core β → z ∈ half := fun {z} h => by
    obtain ⟨q, hq, rfl⟩ := not_not.1 h
    exact ⟨q, (mem_ofPred.1 hq).le, rfl⟩
  let G : P → P' := fun z => if h : z ∈ core β then (Gk ⟨z, h⟩ : P') else
    β' (hβ.toHomeomorph.symm ⟨z, image_subset_range _ _ (hhalf h)⟩)
  have hG : ∀ q, |(q.2 : ℝ)| ≤ 1 / 2 → G (β q) = β' q := fun q hq => by
    by_cases h : β q ∈ core β
    · let z : ↥(coreRim β) :=
        ⟨β q, h, .inr ⟨q, le_antisymm hq ((mem_core_iff hβ q).1 h), rfl⟩⟩
      simp only [G, dif_pos h]
      exact (hGk z).trans (huniq (hmB z) (.inl ⟨q, rfl, rfl⟩))
    · simp only [G, dif_neg h]
      exact congrArg β' (hβ.toHomeomorph.symm_apply_eq.2 (Subtype.ext rfl))
  have hGc : Continuous G := by
    have hcov : (univ : Set P) = core β ∪ half :=
      (eq_univ_of_forall fun z => (em (z ∈ core β)).imp id hhalf).symm
    rw [← continuousOn_univ, hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_core hβ hopen)
      (isClosed_image hβ (isClosed_le (by fun_prop) continuous_const))
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp Gk.continuous).congr fun z => ?_
      show _ = G z
      simp only [G]
      rw [dif_pos z.2]
      rfl
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (hβ'.continuous.comp (hβ.toHomeomorph.symm.continuous.comp (Continuous.subtype_mk
        continuous_subtype_val fun z : half => image_subset_range _ _ z.2))).congr fun z => ?_
      obtain ⟨_, q, hq, rfl⟩ := z
      exact (congrArg β' (hβ.toHomeomorph.symm_apply_eq.2 (Subtype.ext rfl))).trans (hG q hq).symm
  have hGb : Bijective G := by
    refine ⟨fun z z' h => ?_, fun w => ?_⟩
    · by_cases h1 : z ∈ core β
      · by_cases h2 : z' ∈ core β
        · simp only [G, dif_pos h1, dif_pos h2] at h
          exact congrArg Subtype.val (Gk.injective (Subtype.ext h))
        · obtain ⟨q, hq, rfl⟩ := not_not.1 h2
          rw [hG q (mem_ofPred.1 hq).le] at h
          simp only [G, dif_pos h1] at h
          exact absurd ⟨q, hq, rfl⟩ (h ▸ (Gk ⟨z, h1⟩).2)
      · obtain ⟨q, hq, rfl⟩ := not_not.1 h1
        rw [hG q (mem_ofPred.1 hq).le] at h
        by_cases h2 : z' ∈ core β
        · simp only [G, dif_pos h2] at h
          exact absurd ⟨q, hq, h⟩ (Gk ⟨z', h2⟩).2
        · obtain ⟨q', hq', rfl⟩ := not_not.1 h2
          rw [hG q' (mem_ofPred.1 hq').le] at h
          rw [hβ'.injective h]
    · by_cases h : w ∈ core β'
      · refine ⟨Gk.symm ⟨w, h⟩, ?_⟩
        simp only [G]
        rw [dif_pos (Gk.symm ⟨w, h⟩).2]
        exact congrArg Subtype.val (Gk.apply_symm_apply ⟨w, h⟩)
      · obtain ⟨q, hq, rfl⟩ := not_not.1 h
        exact ⟨β q, hG q (mem_ofPred.1 hq).le⟩
  refine ⟨hGc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G hGb), hG, fun p => ?_⟩
  show G p = μ p
  by_cases h : (p : P) ∈ core β
  · simp only [G, dif_pos h]
    exact (hGk ⟨p, h, .inl p.2⟩).trans (huniq (hmB _) (.inr ⟨p.2, rfl⟩))
  · obtain ⟨q, hq, e⟩ := not_not.1 h
    rw [← e, hG q (mem_ofPred.1 hq).le]
    exact huniq (z := p) (.inl ⟨q, e, rfl⟩) (.inr ⟨p.2, rfl⟩)

end Manifold3
