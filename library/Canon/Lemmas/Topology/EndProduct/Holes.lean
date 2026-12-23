/-
Surfaces without the insides of finitely many discs.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.Lemmas.TopManifold.FlatSide
import Canon.Lemmas.TopManifold.OpenEmbedding

/-!
# Surfaces with holes

The open unit discs of a finite family of disjoint discs are removed from a surface.  What is left
is a surface, bounded by the old boundary and by the unit circles, and a retract of the surface
without the centres.

## Main definitions

* `EndProduct.holed φ`: the surface without the discs `φ`.

## Main results

* `EndProduct.exists_retraction_holed`: the retraction along the radii.
* `EndProduct.isTopologicalManifold_holed`: the surface with holes and its boundary.
* `EndProduct.connectedSpace_holed`: it is connected.
* `EndProduct.exists_discs`: finitely many interior points are the centres of small discs.
-/

open Set Function Topology TopManifold Metric
open scoped Manifold

namespace EndProduct

section Retraction

variable {ι E P : Type*} [TopologicalSpace ι] [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ProperSpace E] [TopologicalSpace P] {φ : ι × E → P}

omit [Finite ι] [ProperSpace E] [NormedSpace ℝ E] [TopologicalSpace ι] [TopologicalSpace P] in
/-- What is left when the open unit discs of a family are removed. -/
def holed (φ : ι × E → P) : Set P := (φ '' {p | ‖p.2‖ < 1})ᶜ

omit [Finite ι] [ProperSpace E] [NormedSpace ℝ E] in
theorem isClosed_holed (hφ : IsOpenEmbedding φ) : IsClosed (holed φ) :=
  (hφ.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl

omit [Finite ι] [ProperSpace E] [NormedSpace ℝ E] [TopologicalSpace ι] [TopologicalSpace P] in
theorem apply_mem_holed (hφ : Injective φ) (p : ι × E) : φ p ∈ holed φ ↔ 1 ≤ ‖p.2‖ := by
  refine ⟨fun h => not_lt.1 fun h' => h ⟨p, h', rfl⟩, ?_⟩
  rintro h ⟨q, hq, e⟩
  obtain rfl := hφ e
  exact h.not_gt hq

omit [NormedSpace ℝ E] in
/-- The closed unit discs are closed. -/
theorem isClosed_image_norm_le [T2Space P] (hφ : Continuous φ) :
    IsClosed (φ '' {p | ‖p.2‖ ≤ 1}) := by
  have : {p : ι × E | ‖p.2‖ ≤ 1} = univ ×ˢ closedBall 0 1 := by ext; simp
  rw [this]
  exact ((isCompact_univ.prod (isCompact_closedBall _ _)).image hφ).isClosed

/-- **What is left is a retract of the space without the centres of the discs**, along the radii. -/
theorem exists_retraction_holed [T2Space P] (hφ : IsOpenEmbedding φ) :
    ∃ ρ : P → P, ContinuousOn ρ (φ '' {p | p.2 = 0})ᶜ ∧
      MapsTo ρ (φ '' {p | p.2 = 0})ᶜ (holed φ) ∧ (∀ x ∈ holed φ, ρ x = x) ∧
      ∀ i v, v ≠ 0 → ‖v‖ ≤ 1 → ρ (φ (i, v)) = φ (i, ‖v‖⁻¹ • v) := by
  let ρ : P → P := extend φ (fun p => φ (p.1, max 1 ‖p.2‖⁻¹ • p.2)) id
  have hρ : ∀ p, ρ (φ p) = φ (p.1, max 1 ‖p.2‖⁻¹ • p.2) := hφ.injective.extend_apply _ _
  have hρ' : ∀ x ∈ (φ '' {p | ‖p.2‖ < 1})ᶜ, ρ x = x := fun x hx => by
    by_cases h : ∃ p, φ p = x
    · obtain ⟨p, rfl⟩ := h
      have h1 : 1 ≤ ‖p.2‖ := (apply_mem_holed hφ.injective p).1 hx
      rw [hρ, max_eq_left (inv_le_one_of_one_le₀ h1), one_smul]
    · exact extend_apply' _ _ _ h
  have hρ'' : ∀ i v, v ≠ 0 → ‖v‖ ≤ 1 → ρ (φ (i, v)) = φ (i, ‖v‖⁻¹ • v) := fun i v hv h => by
    rw [hρ, max_eq_right ((one_le_inv₀ (norm_pos_iff.2 hv)).2 h)]
  refine ⟨ρ, fun x hx => ContinuousAt.continuousWithinAt ?_, fun x hx => ?_, hρ', hρ''⟩
  · by_cases h : ∃ p, φ p = x
    · obtain ⟨p, rfl⟩ := h
      have hp : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.2 fun h => hx ⟨p, h, rfl⟩
      rw [← hφ.continuousAt_iff, show ρ ∘ φ = _ from funext hρ]
      refine hφ.continuous.continuousAt.comp (ContinuousAt.prodMk continuousAt_fst ?_)
      exact (continuousAt_const.max (continuousAt_snd.norm.inv₀ hp)).smul continuousAt_snd
    · refine continuousAt_id.congr ?_
      filter_upwards [(isClosed_image_norm_le hφ.continuous).isOpen_compl.mem_nhds
        fun ⟨p, _, hp⟩ => h ⟨p, hp⟩] with y hy
      exact (hρ' y fun ⟨p, hp, e⟩ => hy ⟨p, (show ‖p.2‖ < 1 from hp).le, e⟩).symm
  · by_cases h : x ∈ holed φ
    · rwa [hρ' x h]
    · obtain ⟨⟨i, v⟩, hv, rfl⟩ := not_not.1 h
      have hv0 : v ≠ 0 := fun h => hx ⟨_, h, rfl⟩
      rw [hρ'' i v hv0 (show ‖v‖ < 1 from hv).le, apply_mem_holed hφ.injective, norm_smul, norm_inv,
        norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]

end Retraction

section Surface

variable {ι P : Type*} [TopologicalSpace ι] [Finite ι] [DiscreteTopology ι] [TopologicalSpace P]
  {φ : ι × EuclideanSpace ℝ (Fin 2) → P}

/-- A surface without finitely many points is connected. -/
theorem isPreconnected_compl_finite [CompactSpace P] [ConnectedSpace P]
    (hP : IsTopologicalManifold 2 P) {B : Set P} (hB : B.Finite) : IsPreconnected Bᶜ := by
  have := hP.t2Space
  let S := ↥(TopManifold.boundary 2 P)ᶜ
  have hSo : IsOpen (TopManifold.boundary 2 P)ᶜ :=
    (isClosed_boundary_of_forall_exists_chart hP.exists_halfSpace_chart).isOpen_compl
  have hSd := dense_compl_boundary_of_forall_exists_chart hP.exists_halfSpace_chart
  have : PreconnectedSpace S :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_compl_boundary hP)
  have hch : ∀ x : S, ∃ Ψ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), x ∈ Ψ.source :=
    fun x => ((hP.of_isOpen hSo).exists_chart x).resolve_right fun h => x.2
      ((mem_boundary_iff_of_isOpenEmbedding hSo.isOpenEmbedding_subtypeVal x).2 h)
  choose Ψ hΨ using hch
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S :=
    { atlas := range Ψ, chartAt := Ψ, mem_chart_source := hΨ, chart_mem_atlas := mem_range_self }
  have h := Manifold.isPreconnected_diff_finite (I := 𝓡 2) (M := S)
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) isOpen_univ
    isPreconnected_univ (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (hB.preimage Subtype.val_injective.injOn)
  have h' := h.image _ continuous_subtype_val.continuousOn
  refine h'.subset_closure ?_ fun x hx => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  · refine closure_mono ?_ (hSd.open_subset_closure_inter hB.isClosed.isOpen_compl hx)
    rintro y ⟨hy, hy'⟩
    exact ⟨⟨y, hy'⟩, ⟨trivial, hy⟩, rfl⟩

omit [Finite ι] in
/-- Each disc is embedded. -/
theorem isOpenEmbedding_apply (hφ : IsOpenEmbedding φ) (i : ι) :
    IsOpenEmbedding fun v => φ (i, v) := by
  refine hφ.comp ⟨isEmbedding_prodMkRight i, ?_⟩
  convert (isOpen_discrete {i}).prod isOpen_univ using 1
  ext ⟨i', v⟩
  simp [eq_comm]

omit [Finite ι] in
/-- The discs lie in the interior. -/
theorem apply_notMem_boundary (hφ : IsOpenEmbedding φ) (p : ι × EuclideanSpace ℝ (Fin 2)) :
    φ p ∉ TopManifold.boundary 2 P := fun h => by
  have h := (mem_boundary_iff_of_isOpenEmbedding (isOpenEmbedding_apply hφ p.1) p.2).1 h
  rwa [boundary_euclideanSpace] at h

/-- **A surface with holes is a surface**, whose boundary is made of the old one and of the unit
circles. -/
theorem isTopologicalManifold_holed (hP : IsTopologicalManifold 2 P) (hφ : IsOpenEmbedding φ) :
    IsTopologicalManifold 2 (holed φ) ∧ ∀ x : holed φ, x ∈ TopManifold.boundary 2 (holed φ) ↔
      x.1 ∈ TopManifold.boundary 2 P ∨ x.1 ∈ φ '' {p | ‖p.2‖ = 1} := by
  have := hP.t2Space
  have := hP.secondCountableTopology
  have hB := isFlatSideAt_compl_ball 1
  have hch : ∀ x : EuclideanSpace ℝ (Fin 2), ∃ Ψ : OpenPartialHomeomorph
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)), x ∈ Ψ.source :=
    fun x => ⟨.refl _, trivial⟩
  have hBm : IsTopologicalManifold 2 ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ :=
    isTopologicalManifold_of_flatSide hch hB
  have hBb : ∀ v : ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ, ‖(v : EuclideanSpace ℝ (Fin 2))‖ = 1 →
      v ∈ TopManifold.boundary 2 ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := fun v hv => by
    refine (Set.ext_iff.1 (boundary_of_flatSide hch hB) v).2 ?_
    rw [mem_preimage, frontier_compl, frontier_ball _ one_ne_zero]
    exact mem_sphere_zero_iff_norm.2 hv
  -- the outside of the unit disc
  have hf : ∀ i, ∃ f : ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ → holed φ, IsOpenEmbedding f ∧
      ∀ v, (f v : P) = φ (i, v) := fun i => by
    have hi := isOpenEmbedding_apply hφ i
    refine ⟨fun v => ⟨φ (i, v), (apply_mem_holed hφ.injective _).2
        (not_lt.1 fun h => v.2 (mem_ball_zero_iff.2 h))⟩,
      ⟨.of_comp (by have := hφ.continuous; fun_prop) continuous_subtype_val
        (hi.isEmbedding.comp .subtypeVal), ?_⟩, fun _ => rfl⟩
    convert hi.isOpen_range.preimage (continuous_subtype_val (p := (· ∈ holed φ))) using 1
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨v, e⟩
      exact ⟨_, congrArg Subtype.val e⟩
    · rintro ⟨v, rfl⟩
      exact ⟨⟨v, by simpa using (apply_mem_holed hφ.injective _).1 hx⟩, rfl⟩
  have hU := (isClosed_image_norm_le hφ.continuous).isOpen_compl
  have hUs : (φ '' {p | ‖p.2‖ ≤ 1})ᶜ ⊆ holed φ :=
    compl_subset_compl.2 (image_mono fun p (hp : ‖p.2‖ < 1) => hp.le)
  have hg : IsOpenEmbedding (Set.inclusion hUs) :=
    .of_continuous_injective_isOpenMap (_root_.continuous_inclusion _) (Set.inclusion_injective _)
      (hU.isOpenMap_inclusion _)
  refine ⟨isTopologicalManifold_of_forall_exists_chart fun x => ?_, fun x => ?_⟩
  · by_cases hx : x.1 ∈ φ '' {p | ‖p.2‖ ≤ 1}
    · obtain ⟨⟨i, v⟩, -, hp⟩ := hx
      obtain ⟨f, hf, hf'⟩ := hf i
      have hv : 1 ≤ ‖v‖ := (apply_mem_holed hφ.injective (i, v)).1 (hp ▸ x.2)
      have := hBm.exists_halfSpace_chart_apply hf ⟨v, by simpa using hv⟩
      rwa [show f _ = x from Subtype.ext ((hf' _).trans hp)] at this
    · exact (hP.of_isOpen hU).exists_halfSpace_chart_apply hg ⟨x.1, hx⟩
  · by_cases hx : x.1 ∈ φ '' {p | ‖p.2‖ ≤ 1}
    · obtain ⟨⟨i, v⟩, hv', hp⟩ := hx
      obtain ⟨f, hf, hf'⟩ := hf i
      have hv : 1 ≤ ‖v‖ := (apply_mem_holed hφ.injective (i, v)).1 (hp ▸ x.2)
      have h1 : ‖v‖ = 1 := le_antisymm hv' hv
      refine iff_of_true ?_ (.inr ⟨(i, v), h1, hp⟩)
      have := (mem_boundary_iff_of_isOpenEmbedding (n := 2) hf _).2
        (hBb ⟨v, by simpa using hv⟩ h1)
      rwa [show f _ = x from Subtype.ext ((hf' _).trans hp)] at this
    · have h := (mem_boundary_iff_of_isOpenEmbedding (n := 2) hg ⟨x.1, hx⟩).trans
        (mem_boundary_iff_of_isOpenEmbedding (n := 2) hU.isOpenEmbedding_subtypeVal _).symm
      exact h.trans (or_iff_left fun ⟨p, hp, e⟩ => hx ⟨p, (show ‖p.2‖ = 1 from hp).le, e⟩).symm

omit [DiscreteTopology ι] in
/-- A connected surface with holes is connected. -/
theorem connectedSpace_holed [CompactSpace P] [ConnectedSpace P] (hP : IsTopologicalManifold 2 P)
    (hφ : IsOpenEmbedding φ) : ConnectedSpace (holed φ) := by
  have := hP.t2Space
  obtain ⟨ρ, hρ, hm, hρ', -⟩ := exists_retraction_holed hφ
  have hF : (φ '' {p | p.2 = 0}).Finite := by
    refine Finite.image _ ((finite_univ.prod (finite_singleton 0)).subset fun p hp => ⟨trivial, hp⟩)
  have h := (isPreconnected_compl_finite hP hF).image ρ hρ
  have hi : ρ '' (φ '' {p | p.2 = 0})ᶜ = holed φ := by
    refine hm.image_subset.antisymm fun x hx => ⟨x, fun ⟨p, hp, e⟩ => hx ⟨p, ?_, e⟩, hρ' x hx⟩
    simp [show p.2 = 0 from hp]
  rw [hi] at h
  refine isConnected_iff_connectedSpace.1 ⟨?_, h⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty P)
  by_cases hx : x ∈ holed φ
  · exact ⟨x, hx⟩
  · obtain ⟨p, -, -⟩ := not_not.1 hx
    exact ⟨φ (p.1, EuclideanSpace.single 0 1), (apply_mem_holed hφ.injective _).2 (by simp)⟩

/-- The interior of a surface with holes is open in the interior of the surface. -/
theorem exists_isOpenEmbedding_compl_boundary_holed (hP : IsTopologicalManifold 2 P)
    (hφ : IsOpenEmbedding φ) : ∃ f : ↥(TopManifold.boundary 2 (holed φ))ᶜ →
      ↥(TopManifold.boundary 2 P)ᶜ, IsOpenEmbedding f := by
  have := hP.t2Space
  have hb := (isTopologicalManifold_holed hP hφ).2
  have he : IsEmbedding fun x : ↥(TopManifold.boundary 2 (holed φ))ᶜ => x.1.1 :=
    IsEmbedding.subtypeVal.comp .subtypeVal
  refine ⟨fun x => ⟨x.1.1, fun h => x.2 ((hb _).2 (.inl h))⟩, .of_comp (by fun_prop)
    continuous_subtype_val he, ?_⟩
  convert (isClosed_image_norm_le hφ.continuous).isOpen_compl.preimage
    (continuous_subtype_val (p := (· ∈ (TopManifold.boundary 2 P)ᶜ))) using 1
  ext x
  constructor
  · rintro ⟨y, rfl⟩ ⟨p, hp, e⟩
    have h1 : 1 ≤ ‖p.2‖ := (apply_mem_holed hφ.injective p).1 (e ▸ y.1.2)
    exact y.2 ((hb _).2 (.inr ⟨p, le_antisymm hp h1, e⟩))
  · intro hx
    refine ⟨⟨⟨x.1, fun ⟨p, hp, e⟩ => hx ⟨p, (show ‖p.2‖ < 1 from hp).le, e⟩⟩, fun h => ?_⟩, rfl⟩
    exact ((hb _).1 h).elim x.2 fun ⟨p, hp, e⟩ => hx ⟨p, (show ‖p.2‖ = 1 from hp).le, e⟩

/-- Finitely many interior points of a surface are the centres of disjoint small discs. -/
theorem exists_discs (hP : IsTopologicalManifold 2 P) {B : Set P} (hB : B.Finite)
    (hBb : Disjoint B (TopManifold.boundary 2 P)) {V : Set P} (hV : ∀ b ∈ B, V ∈ 𝓝 b) :
    ∃ φ : ↥B × EuclideanSpace ℝ (Fin 2) → P, IsOpenEmbedding φ ∧ (∀ b, φ (b, 0) = b) ∧
      range φ ⊆ V := by
  have := hP.t2Space
  have : Finite B := hB
  obtain ⟨U, hU, hd⟩ := hB.t2_separation
  have h : ∀ b : B, ∃ f : EuclideanSpace ℝ (Fin 2) → P, IsOpenEmbedding f ∧ f 0 = b ∧
      range f ⊆ U b ∩ V := fun b => by
    obtain ⟨Ψ, hΨ⟩ := (hP.exists_chart b.1).resolve_right fun h => disjoint_left.1 hBb b.2 h
    let e := Ψ.restrOpen (U b ∩ interior V) ((hU b).2.inter isOpen_interior)
    have hb : b.1 ∈ e.source := ⟨hΨ, (hU b).1, mem_interior_iff_mem_nhds.2 (hV b b.2)⟩
    obtain ⟨ε, hε, hεe⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hb)
    let u := OpenPartialHomeomorph.univBall (e b) ε
    have hu : ∀ v, u v ∈ e.target := fun v => hεe (by
      rw [← OpenPartialHomeomorph.univBall_target _ hε]
      exact u.map_source (by simp [u]))
    refine ⟨u.trans e.symm, (u.trans e.symm).isOpenEmbedding ?_, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      exact eq_univ_of_forall fun v => ⟨by simp [u], hu v⟩
    · exact (congrArg e.symm (OpenPartialHomeomorph.univBall_apply_zero _ _)).trans (e.left_inv hb)
    · rintro _ ⟨v, rfl⟩
      have h := (e.map_target (hu v)).2
      exact ⟨h.1, interior_subset h.2⟩
  choose f hf hf0 hfU using h
  refine ⟨fun p => f p.1 p.2, .of_continuous_injective_isOpenMap ?_ ?_ ?_, hf0, ?_⟩
  · exact continuous_prod_of_discrete_left.2 fun b => (hf b).continuous
  · rintro ⟨b, v⟩ ⟨b', v'⟩ e
    have h : b = b' := by_contra fun h => disjoint_left.1
      (hd b.2 b'.2 (Subtype.coe_injective.ne h)) (hfU b ⟨v, rfl⟩).1 (hfU b' ⟨v', e.symm⟩).1
    subst h
    exact Prod.ext rfl ((hf b).injective e)
  · exact isOpenMap_prod_of_discrete_left.2 fun b => (hf b).isOpenMap
  · rintro _ ⟨p, rfl⟩
    exact (hfU p.1 ⟨p.2, rfl⟩).2

end Surface

end EndProduct
