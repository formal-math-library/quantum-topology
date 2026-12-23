import Canon.Other.Proofs.Lemmas.Manifold.PL.BoundaryTriangles
import Canon.Other.Proofs.Lemmas.Manifold.PL.LevelFlow
import Canon.Other.Proofs.Lemmas.Manifold.PL.LoopInterior
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Exists
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.OffBoundary
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.SeparatingSurface
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.SideLoop

/-!
# The side of a separating surface on which it compresses

If a separating surface is not injective on fundamental groups into the manifold then, on one of
its two sides, a parallel copy carries a loop which is not null-homotopic in it and bounds a
singular disc off the slab between the copy and its mirror image.
-/

open Set Topology
open scoped Manifold unitInterval Classical

namespace Canon.SphereTheorem

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- A map into the interior which is injective on fundamental groups is so into the manifold. -/
theorem fundamentalGroup_map_injective_of_interior [T2Space M] {A : Type*} [TopologicalSpace A]
    {g : C(A, (𝓡∂ 3).interior M)} {f : C(A, M)} (hgf : ∀ a, (g a : M) = f a) {a : A}
    (hg : Function.Injective (FundamentalGroup.map g a)) :
    Function.Injective (FundamentalGroup.map f a) := by
  obtain rfl : f = (⟨Subtype.val, continuous_subtype_val⟩ : C(_, M)).comp g :=
    ContinuousMap.ext fun a ↦ (hgf a).symm
  rw [fundamentalGroup_map_injective_iff]
  intro q hq
  induction q using Path.Homotopic.Quotient.ind with | mk γ =>
  obtain ⟨H⟩ := Path.Homotopic.Quotient.eq.1 hq
  obtain ⟨F, hF, hF1⟩ := exists_push_interior (isCompact_range H.continuous)
  let push : C((𝓡∂ 3).interior M, (𝓡∂ 3).interior M) :=
    ⟨fun z ↦ ⟨F (1, z), hF.mem_interior 1 z.2⟩, Continuous.subtype_mk (by fun_prop) _⟩
  have hpush : g.Homotopic (push.comp g) := ⟨{
    toFun := fun z ↦ ⟨F (z.1, g z.2), hF.mem_interior z.1 (g z.2).2⟩
    continuous_toFun := Continuous.subtype_mk (by fun_prop) _
    map_zero_left := fun z ↦ Subtype.ext (hF.apply_zero _)
    map_one_left := fun z ↦ rfl }⟩
  have hinj := fundamentalGroup_map_injective_of_homotopic hpush hg
  refine (fundamentalGroup_map_injective_iff _ _).1 hinj _ (Path.Homotopic.Quotient.eq.2 ⟨{
    toFun := fun z ↦ ⟨F (1, H z), hF1 _ (mem_range_self z)⟩
    continuous_toFun := Continuous.subtype_mk (by fun_prop) _
    map_zero_left := fun t ↦ Subtype.ext (congrArg (fun w ↦ F (1, w)) (H.map_zero_left t))
    map_one_left := fun t ↦ Subtype.ext (congrArg (fun w ↦ F (1, w)) (H.map_one_left t))
    prop' := fun s t ht ↦ Subtype.ext (congrArg (fun w ↦ F (1, w)) (H.prop' s t ht)) }⟩)

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {p : X → M} {K : Geometry.SimplicialComplex ℝ E} {ρ : E → M} {P : E → ℝ}
  {S : Set E} {h : X → ℝ} {η : ℝ}

namespace IsSeparatingSurface

variable (hS : IsSeparatingSurface p K ρ P S h)

omit [FiniteDimensional ℝ E] in
/-- The surface lies in the level zero. -/
theorem mem_level (hS : IsSeparatingSurface p K ρ P S h) {y : E} (hy : y ∈ S) :
    y ∈ K.space ∧ vertexMap K P y = 0 := by
  obtain ⟨U, -, hSU⟩ := hS.exists_isOpen
  exact (hSU.subset hy).2

omit [FiniteDimensional ℝ E] in
include hS in
/-- A set open in the polyhedron and off its boundary has open image. -/
theorem isOpen_image [T2Space M] {O : Set E} (hO : ∃ U, IsOpen U ∧ O = U ∩ K.space)
    (hOb : Disjoint O (plBoundary 3 K.space)) : IsOpen (ρ '' O) := by
  obtain ⟨U, hU, rfl⟩ := hO
  have hKc : IsCompact K.space := hS.finite.isCompact_biUnion fun s _ ↦
    s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hrest : IsClosed (ρ '' (K.space \ U)) :=
    ((hKc.diff hU).image_of_continuousOn (hS.isPLMapOn.1.mono sdiff_subset)).isClosed
  convert hS.isOpen_interior.sdiff hrest using 1
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨⟨y, ⟨hy.2, disjoint_left.1 hOb hy⟩, rfl⟩, fun ⟨w, hw, e⟩ ↦ hw.2 ?_⟩
    rw [hS.injOn hw.1 hy.2 e]
    exact hy.1
  · rintro ⟨⟨y, hy, rfl⟩, hn⟩
    exact ⟨y, ⟨not_not.1 fun h' ↦ hn ⟨y, ⟨hy.1, h'⟩, rfl⟩, hy.1⟩, rfl⟩

include hS in
/-- The band of the surface is open in the polyhedron and off its boundary. -/
theorem levelBand_spec (hP : ∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |P v|) :
    (∃ U, IsOpen U ∧ levelBand K P η S = U ∩ K.space) ∧
      Disjoint (levelBand K P η S) (plBoundary 3 K.space) := by
  obtain ⟨U, hU, hSU⟩ := hS.exists_isOpen
  set D := {y | y ∈ K.space ∧ |vertexMap K P y| < η}
  obtain ⟨O₁, hO₁, hO₁eq⟩ := continuousOn_iff'.1
    ((isPiecewiseAffineOn_vertexMap hS.finite P).1.abs) (Iio η) isOpen_Iio
  obtain ⟨O₂, hO₂, hO₂eq⟩ := continuousOn_iff'.1
    (show ContinuousOn (fun y ↦ levelFlow K P y 0) D from
      (continuousOn_levelFlow hP hS.finite).comp (continuousOn_id.prodMk continuousOn_const)
        fun z hz ↦ ⟨hz, trivial⟩) U hU
  have h0 : ∀ {y}, y ∈ D → |(0 : ℝ)| < η := fun {y} hy ↦ by
    simpa using (abs_nonneg _).trans_lt hy.2
  refine ⟨⟨O₁ ∩ O₂, hO₁.inter hO₂, Subset.antisymm (fun y hy ↦ ?_) fun y hy ↦ ?_⟩, ?_⟩
  · exact ⟨⟨(hO₁eq.subset ⟨hy.2.1, hy.1⟩).1,
      (hO₂eq.subset ⟨(hSU.subset hy.2.2).1, hy.1, hy.2.1⟩).1⟩, hy.1⟩
  · have hyD : y ∈ D := ⟨hy.2, (hO₁eq.superset ⟨hy.1.1, hy.2⟩).1⟩
    exact ⟨hyD.1, hyD.2, hSU.superset ⟨(hO₂eq.superset ⟨hy.1.2, hyD⟩).1,
      levelFlow_mem hP hyD.1 hyD.2 (h0 hyD), (levelFlow_spec hP hyD.1 hyD.2 (h0 hyD)).2.1⟩⟩
  · refine disjoint_left.2 fun y hy hyb ↦ ?_
    obtain ⟨s, hs, hys⟩ := exists_face_mem_openFace K hy.1
    obtain ⟨u, hu, hsu⟩ := exists_boundaryTriangle_superset hS.finite hS.manifold hs hys hyb
    refine disjoint_left.1 hS.subset_interior hy.2.2
      (convexHull_subset_plBoundary hS.finite hS.manifold hu ?_)
    exact convexHull_mono (Finset.coe_subset.2 hsu) (openFace_subset_convexHull s
      ((levelFlow_spec hP hy.1 hy.2.1 (h0 (y := y) ⟨hy.1, hy.2.1⟩)).1 s hs hys))

include hS in
/-- The band is carried into the interior of the manifold. -/
theorem map_levelBand_mem_interior (hP : ∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |P v|) {y : E}
    (hy : y ∈ levelBand K P η S) : ρ y ∈ (𝓡∂ 3).interior M := by
  rw [← ModelWithCorners.compl_boundary]
  exact disjoint_left.1 hS.interior_off_boundary
    ⟨y, ⟨hy.1, disjoint_left.1 (hS.levelBand_spec hP).2 hy⟩, rfl⟩

include hS in
/-- If the surface is not injective on fundamental groups, a parallel copy on one side carries an
essential loop which bounds a singular disc in the interior off the slab. -/
theorem exists_side_disc [IsPLManifold (𝓡∂ 3) M] (hη : 0 < η)
    (hP : ∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |P v|) {ι : C(S, M)} (hι : ∀ y : S, ι y = ρ y) {x : S}
    (hx : ¬ Function.Injective (FundamentalGroup.map ι x)) :
    ∃ (ε : ℝ) (f : (Fin 2 → ℝ) → M) (γ : C(plSphere 1, S)),
      |ε| = 1 ∧ Continuous f ∧
      (∀ w, f w ∈ (𝓡∂ 3).interior M ∧
        f w ∉ ρ '' {y | y ∈ levelBand K P η S ∧ |vertexMap K P y| < η / 2}) ∧
      (∀ w : plSphere 1, f w = ρ (levelFlow K P (γ w) (ε * (η / 2)))) ∧ ¬ γ.Nullhomotopic := by
  have hlev : ∀ y ∈ S, y ∈ K.space ∧ vertexMap K P y = 0 := fun y hy ↦ hS.mem_level hy
  set W := levelBand K P η S
  have hWint : ∀ y ∈ W, ρ y ∈ (𝓡∂ 3).interior M := fun y hy ↦ hS.map_levelBand_mem_interior hP hy
  let T := ↥(ρ '' S)
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  have hSK : S ⊆ K.space := fun y hy ↦ (hlev y hy).1
  let eT : S ≃ₜ T := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn ρ S (hS.injOn.mono hSK))
    ((hS.isPLMapOn.1.comp_continuous continuous_subtype_val fun y ↦ hSK y.2).subtype_mk _)
  have heT : ∀ y : S, (eT y : M) = ρ y := fun y ↦ rfl
  have hη' : ∀ s : Ioo (-1 : ℝ) 1, |(s : ℝ) * η| < η := fun s ↦ by
    rw [abs_mul, abs_of_pos hη]
    exact mul_lt_of_lt_one_left hη (abs_lt.2 s.2)
  have hflow : ∀ (z : T) (s : Ioo (-1 : ℝ) 1),
      levelFlow K P (eT.symm z) (s * η) ∈ W ∧
        vertexMap K P (levelFlow K P (eT.symm z) (s * η)) = s * η ∧
        levelFlow K P (levelFlow K P (eT.symm z) (s * η)) 0 = eT.symm z := by
    intro z s
    obtain ⟨hy, hy0⟩ := hlev _ (eT.symm z).2
    have hy' : |vertexMap K P (eT.symm z : E)| < η := by rwa [hy0, abs_zero]
    refine ⟨levelFlow_mem_levelBand hP (eT.symm z).2 hy hy0 (hη' s),
      (levelFlow_spec hP hy hy' (hη' s)).2.1, ?_⟩
    rw [levelFlow_levelFlow hP hy hy' (hη' s)]
    conv_rhs => rw [← levelFlow_self (K := K) (P := P) (x := (eT.symm z : E)), hy0]
  let c : T × Ioo (-1 : ℝ) 1 → (𝓡∂ 3).interior M := fun z ↦
    ⟨ρ (levelFlow K P (eT.symm z.1) (z.2 * η)), hWint _ (hflow z.1 z.2).1⟩
  have hK0 : ∀ {y}, y ∈ W → |(0 : ℝ)| < η := fun _ ↦ by rwa [abs_zero]
  have hinvmem : ∀ {y}, y ∈ W → vertexMap K P y / η ∈ Ioo (-1 : ℝ) 1 := fun {y} hy ↦
    ⟨by rw [lt_div_iff₀ hη]; linarith [(abs_lt.1 hy.2.1).1],
      by rw [div_lt_iff₀ hη]; linarith [(abs_lt.1 hy.2.1).2]⟩
  -- the band is the product of the surface and an interval
  let e : T × Ioo (-1 : ℝ) 1 ≃ₜ W :=
    { toFun := fun z ↦ ⟨levelFlow K P (eT.symm z.1) (z.2 * η), (hflow z.1 z.2).1⟩
      invFun := fun y ↦ (eT ⟨levelFlow K P y 0, y.2.2.2⟩, ⟨vertexMap K P y / η, hinvmem y.2⟩)
      left_inv := fun z ↦ by
        obtain ⟨-, h₂, h₃⟩ := hflow z.1 z.2
        refine Prod.ext ?_ (Subtype.ext ?_)
        · simp only [h₃, Subtype.coe_eta, Homeomorph.apply_symm_apply]
        · show _ / η = _
          rw [h₂, mul_div_assoc, div_self hη.ne', mul_one]
      right_inv := fun y ↦ Subtype.ext <| by
        show levelFlow K P (eT.symm (eT _) : E) _ = y.1
        rw [Homeomorph.symm_apply_apply, div_mul_cancel₀ _ hη.ne',
          levelFlow_levelFlow hP y.2.1 y.2.2.1 (hK0 y.2), levelFlow_self]
      continuous_toFun :=
        Continuous.subtype_mk ((continuousOn_levelFlow hP hS.finite).comp_continuous
        (f := fun z : T × Ioo (-1 : ℝ) 1 ↦ ((eT.symm z.1 : E), (z.2 : ℝ) * η)) (by fun_prop)
        fun z ↦ ⟨⟨(hlev _ (eT.symm z.1).2).1, by rwa [(hlev _ (eT.symm z.1).2).2, abs_zero]⟩,
          trivial⟩) _
      continuous_invFun := by
        refine (eT.continuous.comp (Continuous.subtype_mk ?_ _)).prodMk (Continuous.subtype_mk ?_ _)
        · exact (continuousOn_levelFlow hP hS.finite).comp_continuous
            (f := fun y : W ↦ ((y : E), (0 : ℝ))) (by fun_prop)
            fun y ↦ ⟨⟨y.2.1, y.2.2.1⟩, trivial⟩
        · exact ((isPiecewiseAffineOn_vertexMap hS.finite P).1.comp_continuous
            continuous_subtype_val fun y ↦ y.2.1).div_const η }
  obtain ⟨UW, hUW, hWeq⟩ := (hS.levelBand_spec hP).1
  have hρW : IsOpenEmbedding fun y : W ↦ (⟨ρ y, hWint _ y.2⟩ : (𝓡∂ 3).interior M) := by
    refine .of_continuous_injective_isOpenMap ((hS.isPLMapOn.1.comp_continuous
      continuous_subtype_val fun y ↦ y.2.1).subtype_mk _) (fun a b hab ↦ Subtype.ext
        (hS.injOn a.2.1 b.2.1 (congrArg Subtype.val hab))) fun O hO ↦ ?_
    obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 hO
    have := hS.isOpen_image
      (O := U ∩ W) ⟨U ∩ UW, hU.inter hUW, by rw [show W = UW ∩ K.space from hWeq, inter_assoc]⟩
      ((hS.levelBand_spec hP).2.mono_left inter_subset_right)
    refine isOpen_induced_iff.2 ⟨_, this, ?_⟩
    ext z
    exact ⟨fun ⟨y, hy, he⟩ ↦ ⟨⟨y, hy.2⟩, hy.1, Subtype.ext he⟩,
      fun ⟨y, hy, he⟩ ↦ ⟨y, ⟨hy, y.2⟩, congrArg Subtype.val he⟩⟩
  have hc : IsOpenEmbedding c := hρW.comp e.isOpenEmbedding
  have himg : ∀ {r : ℝ} (z : (𝓡∂ 3).interior M), r ≤ 1 →
      ((∃ w, |(w.2 : ℝ)| < r ∧ c w = z) ↔ ∃ y ∈ W, |vertexMap K P y| < r * η ∧ ρ y = z) := by
    intro r z _
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨_, (hflow w.1 w.2).1, ?_, rfl⟩
      rw [(hflow w.1 w.2).2.1, abs_mul, abs_of_pos hη]
      exact mul_lt_mul_of_pos_right hw hη
    · rintro ⟨y, hy, hyr, hyz⟩
      refine ⟨e.symm ⟨y, hy⟩, ?_, Subtype.ext ?_⟩
      · show |vertexMap K P y / η| < r
        rwa [abs_div, abs_of_pos hη, div_lt_iff₀ hη]
      · show ρ ((e (e.symm ⟨y, hy⟩)) : E) = _
        rw [e.apply_symm_apply]
        exact hyz
  have hcl : IsClosed (c '' {z | |(z.2 : ℝ)| ≤ 1 / 2}) := by
    have hcpt : IsCompact (Subtype.val ⁻¹' Icc (-(1 / 2)) (1 / 2) : Set (Ioo (-1 : ℝ) 1)) :=
      Subtype.isCompact_iff.2 (by
        rw [Subtype.image_preimage_coe, inter_eq_right.2
          (Icc_subset_Ioo (by norm_num) (by norm_num))]
        exact isCompact_Icc)
    have : CompactSpace T := eT.compactSpace
    rw [show {z : T × Ioo (-1 : ℝ) 1 | |(z.2 : ℝ)| ≤ 1 / 2} =
      univ ×ˢ (Subtype.val ⁻¹' Icc (-(1 / 2)) (1 / 2)) by ext z; simp [abs_le]]
    exact ((isCompact_univ.prod hcpt).image hc.continuous).isClosed
  let F : C(T, (𝓡∂ 3).interior M) := ⟨fun z ↦ c (z, ⟨0, by norm_num⟩),
    hc.continuous.comp (by fun_prop)⟩
  have hF : ∀ z : T, (F z : M) = z := fun z ↦ by
    show ρ (levelFlow K P (eT.symm z : E) ((0 : ℝ) * η)) = _
    rw [zero_mul, ← (hlev _ (eT.symm z).2).2, levelFlow_self, ← heT, eT.apply_symm_apply]
  have hFx : ¬ Function.Injective (FundamentalGroup.map F (eT x)) := fun hinj ↦ hx <| by
    have h₁ : Function.Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(T, M)) (eT x)) :=
      fundamentalGroup_map_injective_of_interior hF hinj
    have h₂ : Function.Injective (FundamentalGroup.map (eT : C(S, T)) x) := by
      refine fundamentalGroup_map_injective_of_comp (g := (eT.symm : C(T, S))) ?_
      rw [show (eT.symm : C(T, S)).comp (eT : C(S, T)) = ContinuousMap.id S from
        ContinuousMap.ext eT.symm_apply_apply]
      exact fundamentalGroup_map_id_injective x
    obtain rfl : ι = (⟨Subtype.val, continuous_subtype_val⟩ : C(T, M)).comp (eT : C(S, T)) :=
      ContinuousMap.ext hι
    rw [fundamentalGroup_map_injective_iff] at h₁ h₂ ⊢
    intro q hq
    rw [Path.Homotopic.Quotient.map_comp] at hq
    exact h₂ q (h₁ _ hq)
  have hI : IsOpen ((𝓡∂ 3).interior M) := by
    rw [← ModelWithCorners.compl_boundary]
    exact isClosed_boundary.isOpen_compl
  obtain ⟨y, ε, hε, hy⟩ := Canon.exists_side_not_injective hc hcl
    (fun z _ hO ↦ exists_simplyConnected_nhds_subtype hI z hO) F (fun _ ↦ rfl) hFx
  have hεε : ε * (ε / 2) = 1 / 2 := by
    rw [← mul_div_assoc, ← abs_mul_abs_self ε, hε, one_mul]
  let t : Ioo (-1 : ℝ) 1 := ⟨ε / 2, abs_lt.1 (by rw [abs_div, hε, abs_two]; norm_num)⟩
  have ht : |(t : ℝ)| = 1 / 2 := by simp [t, abs_div, hε]
  let Pt : C(T, ↥(c '' {z | |(z.2 : ℝ)| < |(t : ℝ)|})ᶜ) :=
    ⟨fun z ↦ ⟨c (z, t), fun ⟨w, hw, e⟩ ↦ (lt_irrefl |(t : ℝ)|) (by
      rwa [hc.injective e] at hw)⟩, (hc.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hbad := hy t (by rw [hεε]; norm_num) hεε.le Pt fun z ↦ rfl
  rw [fundamentalGroup_map_injective_iff] at hbad
  push Not at hbad
  obtain ⟨q, hq, hq1⟩ := hbad
  induction q using Path.Homotopic.Quotient.ind with | mk l =>
  obtain ⟨f, γ, hfγ, hγ, -, -⟩ := exists_square_of_map_homotopic_refl (P := Pt) (q := l)
    (Path.Homotopic.Quotient.eq.1 hq) fun h' ↦ hq1 (Path.Homotopic.Quotient.eq.2 h')
  refine ⟨ε, fun w ↦ ((f w).1 : M), (eT.symm : C(T, S)).comp γ, hε,
    continuous_subtype_val.comp (continuous_subtype_val.comp f.continuous),
    fun w ↦ ⟨(f w).1.2, fun ⟨z, hz, e⟩ ↦ (f w).2 ?_⟩, fun w ↦ ?_, fun h' ↦ hγ ?_⟩
  · obtain ⟨w', hw', e'⟩ := (himg (r := 1 / 2) (f w).1 (by norm_num)).2
      ⟨z, hz.1, by linarith [hz.2], e⟩
    exact ⟨w', show |(w'.2 : ℝ)| < |(t : ℝ)| by rwa [ht], e'⟩
  · show ((f w).1 : M) = ρ (levelFlow K P (eT.symm (γ w) : E) _)
    rw [hfγ w, ← mul_div_assoc, mul_div_right_comm]
    rfl
  · have hn := h'.comp_right (eT : C(S, T))
    rwa [← ContinuousMap.comp_assoc, show (eT : C(S, T)).comp (eT.symm : C(T, S)) =
      ContinuousMap.id T from ContinuousMap.ext eT.apply_symm_apply, ContinuousMap.id_comp] at hn

end IsSeparatingSurface

end Canon.SphereTheorem
