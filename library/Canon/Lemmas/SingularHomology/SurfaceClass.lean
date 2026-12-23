/-
Basic properties of the homology classes carried by closed surfaces.
-/
import Canon.AlgebraicTopology.SurfaceClass
import Canon.Lemmas.SingularHomology.CellAttachment
import Canon.Lemmas.SingularHomology.ChainFunctional
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homeomorph.Lemmas
import Canon.Lemmas.SingularHomology.SurfaceClass.Basic

/-!
# Properties of `AlgebraicTopology.IsSurfaceClass`

* `exists_planeChart_of_homeomorph`, `exists_planeChart_of_isOpenEmbedding`: charts into the
  plane are carried along homeomorphisms and open embeddings.
* `IsSurfaceClass.of_fintype`, `exists_isSurfaceClass_of_d_eq_zero`: triangulations indexed by any
  finite type; a signed sum of triangles with vanishing boundary carries a class.
* `IsSurfaceClass.neg`, `IsSurfaceClass.union`, `IsSurfaceClass.map`: the opposite class, disjoint
  unions, images under embeddings.
* `isSurfaceClass_empty_iff`: the empty set carries exactly the class `0`.
* `IsSurfaceClass.isCompact`, `IsSurfaceClass.exists_isEmbedding_of_nonempty`: a set carrying a
  class is compact and, unless empty, contains an embedded triangle.
* `not_isSurfaceClass_closedBall`: a closed disc of the plane, a surface with boundary, carries no
  class.
* `not_exists_planeChart_of_inter_eq_singleton`, `not_isSurfaceClass_sphere_union_sphere_neg`: a
  set pinched at a point has no chart into the plane there; two spheres that touch at a point
  carry no class.
* `relativeHomology.fromAbsolute_cycleClass_sum_ofSimplex`: in the local homology at an interior
  point of one of its simplices, a cycle of simplices has the class of its simplex through the
  point.
* `IsSurfaceClass.eq_one_or_eq_neg_one_of_univ`, `IsSurfaceClass.ne_zero_of_univ`: a non-empty
  closed surface that is the whole space carries only primitive classes, so not the class `0`.
-/

universe u

open CategoryTheory

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {Y : Type u} [TopologicalSpace Y]

/-- Charts into the plane are carried along a homeomorphism. -/
theorem exists_planeChart_of_homeomorph {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (h : A ≃ₜ B)
    (hA : ∀ a : A, ∃ e : OpenPartialHomeomorph A (EuclideanSpace ℝ (Fin 2)), a ∈ e.source)
    (b : B) : ∃ e : OpenPartialHomeomorph B (EuclideanSpace ℝ (Fin 2)), b ∈ e.source := by
  obtain ⟨e, he⟩ := hA (h.symm b)
  exact ⟨h.symm.toOpenPartialHomeomorph.trans e, by simpa using he⟩

/-- A chart into the plane at a point is carried along an open embedding. -/
theorem exists_planeChart_of_isOpenEmbedding {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {f : A → B} (hf : Topology.IsOpenEmbedding f) {a : A}
    (ha : ∃ e : OpenPartialHomeomorph A (EuclideanSpace ℝ (Fin 2)), a ∈ e.source) :
    ∃ e : OpenPartialHomeomorph B (EuclideanSpace ℝ (Fin 2)), f a ∈ e.source := by
  obtain ⟨e, he⟩ := ha
  have : Nonempty A := ⟨a⟩
  refine ⟨(hf.toOpenPartialHomeomorph f).symm.trans e, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨?_, ?_⟩
  · rw [OpenPartialHomeomorph.symm_source, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact Set.mem_range_self a
  · show (hf.toOpenPartialHomeomorph f).symm (f a) ∈ e.source
    rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    exact he

/-- A triangulation indexed by an arbitrary finite type, instead of an initial segment of the
natural numbers, exhibits a class carried by a surface. -/
theorem IsSurfaceClass.of_fintype {ι : Type*} [Fintype ι] {S : Set X}
    {α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (hT2 : T2Space S)
    (hchart : ∀ x : S, ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), x ∈ e.source)
    (σ : ι → C(stdSimplex ℝ (Fin 3), X)) (ε : ι → ℤˣ)
    (hemb : ∀ i, Topology.IsEmbedding (σ i)) (hS : (⋃ i, Set.range (σ i)) = S)
    (hint : ∀ i j, i ≠ j → Disjoint (σ i '' {x | ∀ a, x.1 a ≠ 0}) (Set.range (σ j)))
    (hedge : ∀ (i j : ι) (a b : Fin 3), (σ i).comp (stdFace a) = (σ j).comp (stdFace b) ∨
      Disjoint ((σ i).comp (stdFace a) '' {y | ∀ c, y.1 c ≠ 0})
        (Set.range ((σ j).comp (stdFace b))))
    (z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 2)
    (hz : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 2).hom z =
          ∑ i, ((ε i : ℤˣ) : ℤ) • simplexChain (σ i))
    (hα : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 2).hom z = α) :
    IsSurfaceClass S α := by
  let e := Fintype.equivFin ι
  refine ⟨hT2, hchart, Fintype.card ι, fun i => σ (e.symm i), fun i => ε (e.symm i),
    fun i => hemb _, ?_, ?_, fun i j a b => hedge _ _ a b, z, ?_, hα⟩
  · rw [← hS]
    exact e.symm.surjective.iUnion_comp fun i => Set.range (σ i)
  · intro i j hij
    exact hint _ _ (fun h => hij (e.symm.injective h))
  · rw [hz]
    exact (Equiv.sum_comp e.symm fun i => ((ε i : ℤˣ) : ℤ) • simplexChain (σ i)).symm

/-- A signed sum of embedded triangles whose boundary vanishes carries a homology class on the
union of the triangles, if this union is a surface and the triangles meet only along common
edges and vertices. -/
theorem exists_isSurfaceClass_of_d_eq_zero {ι : Type*} [Fintype ι] {S : Set X}
    (hT2 : T2Space S)
    (hchart : ∀ x : S, ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), x ∈ e.source)
    (σ : ι → C(stdSimplex ℝ (Fin 3), X)) (ε : ι → ℤˣ)
    (hemb : ∀ i, Topology.IsEmbedding (σ i)) (hS : (⋃ i, Set.range (σ i)) = S)
    (hint : ∀ i j, i ≠ j → Disjoint (σ i '' {x | ∀ a, x.1 a ≠ 0}) (Set.range (σ j)))
    (hedge : ∀ (i j : ι) (a b : Fin 3), (σ i).comp (stdFace a) = (σ j).comp (stdFace b) ∨
      Disjoint ((σ i).comp (stdFace a) '' {y | ∀ c, y.1 c ≠ 0})
        (Set.range ((σ j).comp (stdFace b))))
    (hd : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom
          (∑ i, ((ε i : ℤˣ) : ℤ) • simplexChain (σ i)) = 0) :
    ∃ α, IsSurfaceClass S α := by
  obtain ⟨z, hz⟩ := exists_cycles_of_d_eq_zero _ hd
  exact ⟨_, IsSurfaceClass.of_fintype hT2 hchart σ ε hemb hS hint hedge z hz rfl⟩

/-- A set that carries a class carries the opposite class as well: reverse every triangle. -/
theorem IsSurfaceClass.neg {S : Set X}
    {α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (h : IsSurfaceClass S α) : IsSurfaceClass S (-α) := by
  obtain ⟨hT2, hc, k, σ, ε, hemb, hS, hint, hedge, z, hz, hα⟩ := h
  refine ⟨hT2, hc, k, σ, fun i => -ε i, hemb, hS, hint, hedge, -z, ?_, ?_⟩
  · simp [hz, Finset.sum_neg_distrib]
  · rw [map_neg, hα]; rfl

/-- A set carries a class if and only if it carries the opposite class. -/
theorem isSurfaceClass_neg_iff {S : Set X}
    {α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)} :
    IsSurfaceClass S (-α) ↔ IsSurfaceClass S α :=
  ⟨fun h => by simpa using h.neg, fun h => h.neg⟩

/-- A set that carries a class is compact. -/
theorem IsSurfaceClass.isCompact {S : Set X}
    {α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (h : IsSurfaceClass S α) : IsCompact S := by
  obtain ⟨-, -, k, σ, ε, -, hS, -⟩ := h
  rw [← hS]
  exact isCompact_iUnion fun i => isCompact_range (σ i).continuous

/-- A non-empty set that carries a class contains an embedded triangle. -/
theorem IsSurfaceClass.exists_isEmbedding_of_nonempty {S : Set X}
    {α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (h : IsSurfaceClass S α) (hne : S.Nonempty) :
    ∃ σ : C(stdSimplex ℝ (Fin 3), X), Topology.IsEmbedding σ ∧ Set.range σ ⊆ S := by
  obtain ⟨-, -, k, σ, ε, hemb, hS, -⟩ := h
  obtain ⟨x, hx⟩ := hne
  rw [← hS, Set.mem_iUnion] at hx
  obtain ⟨i, -⟩ := hx
  exact ⟨σ i, hemb i, hS ▸ Set.subset_iUnion (fun i => Set.range (σ i)) i⟩

/-- The empty set carries the class `0` and no other class. -/
theorem isSurfaceClass_empty_iff
    {α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)} :
    IsSurfaceClass (∅ : Set X) α ↔ α = 0 := by
  constructor
  · rintro ⟨-, -, k, σ, ε, -, hS, -, -, z, hz, hα⟩
    have hk : k = 0 := by
      by_contra hk
      have hne : (Set.range (σ ⟨0, Nat.pos_of_ne_zero hk⟩)).Nonempty := Set.range_nonempty _
      have hsub : Set.range (σ ⟨0, Nat.pos_of_ne_zero hk⟩) ⊆ ∅ := by
        rw [← hS]; exact Set.subset_iUnion (fun i => Set.range (σ i)) _
      exact (hne.mono hsub).ne_empty rfl
    subst hk
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hz
    have hz0 : z = 0 := by
      have hmono := (ModuleCat.mono_iff_injective
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 2)).1 inferInstance
      exact hmono (by rw [hz, map_zero])
    rw [← hα, hz0, map_zero]; rfl
  · rintro rfl
    refine ⟨inferInstance, fun x => absurd x.2 (Set.notMem_empty _), 0, Fin.elim0, Fin.elim0,
      fun i => i.elim0, ?_, fun i => i.elim0, fun i => i.elim0, 0, by simp, ?_⟩
    · simp
    · rw [map_zero]; rfl

/-- An embedding carries a surface with its class to the image surface with the image class. -/
theorem IsSurfaceClass.map {S : Set X}
    {α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (h : IsSurfaceClass S α) (f : C(X, Y)) (hf : Topology.IsEmbedding f) :
    IsSurfaceClass (f '' S) ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)).hom α) := by
  obtain ⟨hT2, hc, k, σ, ε, hemb, hS, hint, hedge, z, hz, hα⟩ := h
  refine ⟨(hf.homeomorphImage S).t2Space,
    exists_planeChart_of_homeomorph (hf.homeomorphImage S) hc, k,
    fun i => f.comp (σ i), ε, fun i => hf.comp (hemb i), ?_, ?_, ?_,
    (HomologicalComplex.cyclesMap (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)) 2).hom z, ?_, ?_⟩
  · rw [← hS, Set.image_iUnion]
    refine Set.iUnion_congr fun i => ?_
    simp [Set.range_comp]
  · intro i j hij
    have := hint i j hij
    simp only [ContinuousMap.coe_comp, Set.image_comp, Set.range_comp]
    exact (Set.disjoint_image_iff hf.injective).2 this
  · intro i j a b
    rcases hedge i j a b with h | h
    · left
      rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, h]
    · right
      rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc]
      simp only [ContinuousMap.coe_comp, Set.image_comp, Set.range_comp] at h ⊢
      exact (Set.disjoint_image_iff hf.injective).2 h
  · have h1 := congrArg (fun g => g.hom z) (HomologicalComplex.cyclesMap_i
      (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)) 2)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    rw [h1, hz, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_simplexChain]
  · have h1 := congrArg (fun g => g.hom z) (HomologicalComplex.homologyπ_naturality
      (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)) 2)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    rw [← hα]
    exact h1.symm

/-- In a Hausdorff space, the union of two disjoint surfaces carrying classes carries the sum of
the classes. -/
theorem IsSurfaceClass.union [T2Space X] {S₁ S₂ : Set X}
    {α₁ α₂ : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (h₁ : IsSurfaceClass S₁ α₁) (h₂ : IsSurfaceClass S₂ α₂) (hd : Disjoint S₁ S₂) :
    IsSurfaceClass (S₁ ∪ S₂) (α₁ + α₂) := by
  have hcl₁ : IsClosed S₁ := h₁.isCompact.isClosed
  have hcl₂ : IsClosed S₂ := h₂.isCompact.isClosed
  obtain ⟨-, hc₁, k₁, σ₁, ε₁, hemb₁, hS₁, hint₁, hedge₁, z₁, hz₁, hα₁⟩ := h₁
  obtain ⟨-, hc₂, k₂, σ₂, ε₂, hemb₂, hS₂, hint₂, hedge₂, z₂, hz₂, hα₂⟩ := h₂
  have hopen₁ : Topology.IsOpenEmbedding (Set.inclusion (Set.subset_union_left (s := S₁)
      (t := S₂))) := by
    refine ⟨Topology.IsEmbedding.inclusion _, ?_⟩
    have : Set.range (Set.inclusion (Set.subset_union_left (s := S₁) (t := S₂))) =
        Subtype.val ⁻¹' S₂ᶜ := by
      ext ⟨x, hx⟩
      simp only [Set.range_inclusion, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff]
      exact ⟨fun h1 h2 => Set.disjoint_left.1 hd h1 h2, fun h2 => hx.resolve_right h2⟩
    rw [this]
    exact hcl₂.isOpen_compl.preimage continuous_subtype_val
  have hopen₂ : Topology.IsOpenEmbedding (Set.inclusion (Set.subset_union_right (s := S₁)
      (t := S₂))) := by
    refine ⟨Topology.IsEmbedding.inclusion _, ?_⟩
    have : Set.range (Set.inclusion (Set.subset_union_right (s := S₁) (t := S₂))) =
        Subtype.val ⁻¹' S₁ᶜ := by
      ext ⟨x, hx⟩
      simp only [Set.range_inclusion, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff]
      exact ⟨fun h2 h1 => Set.disjoint_left.1 hd h1 h2, fun h1 => hx.resolve_left h1⟩
    rw [this]
    exact hcl₁.isOpen_compl.preimage continuous_subtype_val
  have hsub₁ : ∀ i, Set.range (σ₁ i) ⊆ S₁ := fun i =>
    hS₁ ▸ Set.subset_iUnion (fun i => Set.range (σ₁ i)) i
  have hsub₂ : ∀ i, Set.range (σ₂ i) ⊆ S₂ := fun i =>
    hS₂ ▸ Set.subset_iUnion (fun i => Set.range (σ₂ i)) i
  have hface₁ : ∀ i (a : Fin 3), Set.range ((σ₁ i).comp (stdFace a)) ⊆ S₁ := fun i a => by
    rw [ContinuousMap.coe_comp]
    exact (Set.range_comp_subset_range _ _).trans (hsub₁ i)
  have hface₂ : ∀ i (a : Fin 3), Set.range ((σ₂ i).comp (stdFace a)) ⊆ S₂ := fun i a => by
    rw [ContinuousMap.coe_comp]
    exact (Set.range_comp_subset_range _ _).trans (hsub₂ i)
  refine IsSurfaceClass.of_fintype (ι := Fin k₁ ⊕ Fin k₂) inferInstance ?_ (Sum.elim σ₁ σ₂)
    (Sum.elim ε₁ ε₂) ?_ ?_ ?_ ?_ (z₁ + z₂) ?_ ?_
  · rintro ⟨x, hx | hx⟩
    · exact exists_planeChart_of_isOpenEmbedding hopen₁ (hc₁ ⟨x, hx⟩)
    · exact exists_planeChart_of_isOpenEmbedding hopen₂ (hc₂ ⟨x, hx⟩)
  · rintro (i | i)
    · exact hemb₁ i
    · exact hemb₂ i
  · rw [Set.iUnion_sum, ← hS₁, ← hS₂]
    rfl
  · rintro (i | i) (j | j) hij
    · exact hint₁ i j (fun h => hij (congrArg Sum.inl h))
    · exact hd.mono ((Set.image_subset_range _ _).trans (hsub₁ i)) (hsub₂ j)
    · exact hd.symm.mono ((Set.image_subset_range _ _).trans (hsub₂ i)) (hsub₁ j)
    · exact hint₂ i j (fun h => hij (congrArg Sum.inr h))
  · rintro (i | i) (j | j) a b
    · exact hedge₁ i j a b
    · exact Or.inr (hd.mono ((Set.image_subset_range _ _).trans (hface₁ i a)) (hface₂ j b))
    · exact Or.inr (hd.symm.mono ((Set.image_subset_range _ _).trans (hface₂ i a)) (hface₁ j b))
    · exact hedge₂ i j a b
  · rw [map_add, hz₁, hz₂, Fintype.sum_sum_type]
    rfl
  · rw [map_add, hα₁, hα₂]
    rfl

/-- A closed disc of the plane is a surface with boundary and not a closed surface: it has no
chart into the plane at a point of its boundary circle, so it carries no class. -/
theorem not_isSurfaceClass_closedBall
    (α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ℂ)) :
    ¬ IsSurfaceClass (Metric.closedBall (0 : ℂ) 1) α := by
  intro h
  obtain ⟨e, he⟩ := h.2.1 ⟨1, by simp⟩
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hopen : IsOpen ((fun v => ((e.symm v : Metric.closedBall (0 : ℂ) 1) : ℂ)) '' e.target) :=
    isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two hfin Complex.finrank_real_complex
      e.open_target (continuous_subtype_val.comp_continuousOn e.continuousOn_symm)
      (fun v hv w hw hvw => e.symm.injOn hv hw (Subtype.ext hvw))
  have h1 : (1 : ℂ) ∈ (fun v => ((e.symm v : Metric.closedBall (0 : ℂ) 1) : ℂ)) '' e.target :=
    ⟨e ⟨1, by simp⟩, e.map_source he, congrArg Subtype.val (e.left_inv he)⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen 1 h1
  have h2 : (1 + (r / 2 : ℝ) : ℂ) ∈ Metric.ball (1 : ℂ) r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  obtain ⟨v, -, hv⟩ := hball h2
  have h3 : ‖(1 + (r / 2 : ℝ) : ℂ)‖ ≤ 1 := by
    rw [← hv]
    have := (e.symm v).2
    rwa [mem_closedBall_zero_iff] at this
  have h4 : (1 + (r / 2 : ℝ) : ℂ) = ((1 + r / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h4, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at h3
  linarith

open Set in
/-- In a `T₁` space a point of a preconnected set with at least one other point is not isolated
in the set. -/
theorem mem_closure_diff_singleton_of_isPreconnected {X : Type*} [TopologicalSpace X] [T1Space X]
    {s : Set X} (hs : IsPreconnected s) {p q : X} (hp : p ∈ s) (hq : q ∈ s) (hpq : q ≠ p) :
    p ∈ closure (s \ {p}) := by
  rw [mem_closure_iff]
  intro U hU hpU
  obtain ⟨x, hxs, hxU, hxp⟩ := hs U {p}ᶜ hU isOpen_compl_singleton
    (fun x _ => (em (x = p)).elim (fun h => Or.inl (h ▸ hpU)) Or.inr) ⟨p, hp, hpU⟩ ⟨q, hq, hpq⟩
  exact ⟨x, hxU, hxs, hxp⟩

open Set in
/-- A set that is pinched at a point is not a surface there: if two closed sets `A` and `B` have
the single common point `p`, which is isolated neither in `A` nor in `B`, then `A ∪ B` has no
chart into the plane at `p`.  Removing `p` disconnects every small neighbourhood of `p` in
`A ∪ B`, but not a disc of the plane. -/
theorem not_exists_planeChart_of_inter_eq_singleton {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) {p : X} (hAB : A ∩ B = {p})
    (hpA : p ∈ closure (A \ {p})) (hpB : p ∈ closure (B \ {p})) (hp : p ∈ A ∪ B) :
    ¬ ∃ e : OpenPartialHomeomorph ↥(A ∪ B) (EuclideanSpace ℝ (Fin 2)),
      (⟨p, hp⟩ : ↥(A ∪ B)) ∈ e.source := by
  rintro ⟨e, he⟩
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
    simp only [Fintype.card_fin]
    exact_mod_cast (by norm_num : 1 < 2)
  set c := e ⟨p, hp⟩ with hc
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_target c (e.map_source he)
  set φ := OpenPartialHomeomorph.univBall (E := EuclideanSpace ℝ (Fin 2)) c r with hφ
  -- the punctured disc
  set T : Set (EuclideanSpace ℝ (Fin 2)) := φ '' {0}ᶜ with hT
  have hTconn : IsPreconnected T :=
    (isConnected_compl_singleton_of_one_lt_rank hrank 0).isPreconnected.image _
      (OpenPartialHomeomorph.continuous_univBall c r).continuousOn
  have hTball : T ∪ {c} = Metric.ball c r := by
    rw [← OpenPartialHomeomorph.univBall_target c hr, ← hφ, ← φ.image_source_eq_target,
      OpenPartialHomeomorph.univBall_source, ← compl_union_self ({0} : Set _), image_union,
      image_singleton, OpenPartialHomeomorph.univBall_apply_zero]
  have hcT : c ∉ T := by
    rintro ⟨x, hx, hxc⟩
    have h0 : φ 0 = c := OpenPartialHomeomorph.univBall_apply_zero c r
    have hinj := φ.injOn (x₁ := x) (x₂ := 0)
      (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
      (by rw [OpenPartialHomeomorph.univBall_source]; trivial) (hxc.trans h0.symm)
    exact hx hinj
  have hTsub : T ⊆ e.target := fun x hx => hball (hTball ▸ Or.inl hx)
  -- its image in the set
  set M : Set ↥(A ∪ B) := e.symm '' T with hM
  have hMconn : IsPreconnected M := hTconn.image _ (e.continuousOn_symm.mono hTsub)
  have hpM : (⟨p, hp⟩ : ↥(A ∪ B)) ∉ M := by
    rintro ⟨x, hx, hxp⟩
    have h1 : e (e.symm x) = x := e.right_inv (hTsub hx)
    rw [hxp] at h1
    have h2 : c = x := h1
    exact hcT (h2 ▸ hx)
  have hMnhds : M ∪ {⟨p, hp⟩} ∈ nhds (⟨p, hp⟩ : ↥(A ∪ B)) := by
    have h1 : e.source ∩ e ⁻¹' Metric.ball c r ∈ nhds (⟨p, hp⟩ : ↥(A ∪ B)) :=
      (e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds ⟨he, Metric.mem_ball_self hr⟩
    refine Filter.mem_of_superset h1 ?_
    rintro x ⟨hxs, hxb⟩
    rw [mem_preimage, ← hTball] at hxb
    rcases hxb with hxT | hxc
    · exact Or.inl ⟨e x, hxT, e.left_inv hxs⟩
    · exact Or.inr (e.injOn hxs he hxc)
  -- the two sides
  have hUA : IsOpen (Subtype.val ⁻¹' Bᶜ : Set ↥(A ∪ B)) :=
    hB.isOpen_compl.preimage continuous_subtype_val
  have hUB : IsOpen (Subtype.val ⁻¹' Aᶜ : Set ↥(A ∪ B)) :=
    hA.isOpen_compl.preimage continuous_subtype_val
  have hcover : M ⊆ (Subtype.val ⁻¹' Bᶜ) ∪ (Subtype.val ⁻¹' Aᶜ) := by
    intro x hx
    by_contra hcon
    simp only [mem_union, mem_preimage, mem_compl_iff, not_or, not_not] at hcon
    have : (x : X) ∈ A ∩ B := ⟨hcon.2, hcon.1⟩
    rw [hAB] at this
    exact hpM ((Subtype.ext this : x = ⟨p, hp⟩) ▸ hx)
  have hmeet : ∀ {C D : Set X}, C ∩ D = {p} → C ⊆ A ∪ B → p ∈ closure (C \ {p}) →
      (M ∩ (Subtype.val ⁻¹' Dᶜ)).Nonempty := by
    intro C D hCD hCsub hpC
    have h1 : (⟨p, hp⟩ : ↥(A ∪ B)) ∈ closure (Subtype.val ⁻¹' (C \ {p}) : Set ↥(A ∪ B)) := by
      rw [closure_subtype]
      refine closure_mono ?_ hpC
      intro x hx
      exact ⟨⟨x, hCsub hx.1⟩, hx, rfl⟩
    obtain ⟨x, hxM, hxC⟩ := mem_closure_iff_nhds.1 h1 _ hMnhds
    rcases hxM with hxM | hxp
    · refine ⟨x, hxM, fun hxD => hxC.2 ?_⟩
      have : (x : X) ∈ C ∩ D := ⟨hxC.1, hxD⟩
      rwa [hCD] at this
    · exact absurd (congrArg Subtype.val hxp) hxC.2
  obtain ⟨x, -, hxB, hxA⟩ := hMconn _ _ hUA hUB hcover (hmeet hAB subset_union_left hpA)
    (hmeet (inter_comm A B ▸ hAB) subset_union_right hpB)
  exact (x.2.elim hxA hxB)

open Set in
/-- Two unit spheres of `ℝ³` that touch at a point form a pinched surface: the union has no
chart into the plane at the common point, so it carries no class. -/
theorem not_isSurfaceClass_sphere_union_sphere_neg {a : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1)
    (α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (EuclideanSpace ℝ (Fin 3)))) :
    ¬ IsSurfaceClass (Metric.sphere a 1 ∪ Metric.sphere (-a) 1) α := by
  intro h
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    simp only [Fintype.card_fin]
    exact_mod_cast (by norm_num : 1 < 3)
  have ha0 : a ≠ 0 := fun h0 => by rw [h0, norm_zero] at ha; exact zero_ne_one ha
  have key : ∀ b : EuclideanSpace ℝ (Fin 3), ‖b‖ = 1 →
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ Metric.sphere b 1 ∧
        (0 : EuclideanSpace ℝ (Fin 3)) ∈ closure (Metric.sphere b 1 \ {0}) := by
    intro b hb
    have hb0 : b ≠ 0 := fun h0 => by rw [h0, norm_zero] at hb; exact zero_ne_one hb
    have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ Metric.sphere b 1 := by
      rw [mem_sphere_iff_norm, zero_sub, norm_neg, hb]
    have h2 : (2 : ℝ) • b ∈ Metric.sphere b 1 := by
      rw [mem_sphere_iff_norm, two_smul, add_sub_cancel_right, hb]
    exact ⟨h0, mem_closure_diff_singleton_of_isPreconnected (isPreconnected_sphere hrank b 1) h0 h2
      (smul_ne_zero two_ne_zero hb0)⟩
  have hAB : Metric.sphere a 1 ∩ Metric.sphere (-a) 1 = {(0 : EuclideanSpace ℝ (Fin 3))} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨(key a ha).1, (key (-a) (by
      rw [norm_neg, ha])).1⟩)
    rintro x ⟨hx1, hx2⟩
    rw [mem_sphere_iff_norm] at hx1 hx2
    rw [sub_neg_eq_add] at hx2
    have hp := parallelogram_law_with_norm ℝ x a
    rw [hx1, hx2, ha] at hp
    have hx0 : ‖x‖ = 0 := by nlinarith [norm_nonneg x]
    exact norm_eq_zero.1 hx0
  exact not_exists_planeChart_of_inter_eq_singleton Metric.isClosed_sphere Metric.isClosed_sphere
    hAB (key a ha).2 (key (-a) (by rw [norm_neg, ha])).2 (Or.inl (key a ha).1) (h.2.1 _)

/-- **The local class of a cycle of simplices.**  Let `∑ i, c i • σ i` be a cycle of singular
simplices of dimension `d + 1` of a space `X`, and `p` a point that lies on no face of the
simplex `σ i₀` and on no other simplex of the family.  In the relative homology of `X` modulo
the complement of `p`, the class of the cycle is `c i₀` times the class of `σ i₀`. -/
theorem relativeHomology.fromAbsolute_cycleClass_sum_ofSimplex {d k : ℕ}
    (σ : Fin k → C(stdSimplex ℝ (Fin (d + 2)), X)) (c : Fin k → ℤ)
    (hc : IsCycle ℤ (singularChainComplexB ℤ X) (d + 1)
      (∑ i, c i • singularChainComplexB.ofSimplex ℤ (d + 1) (σ i)))
    (i₀ : Fin k) (p : X) (hface : ∀ a x, σ i₀ (stdFace a x) ≠ p)
    (hp : ∀ j, j ≠ i₀ → p ∉ Set.range (σ j)) :
    (relativeHomology.fromAbsolute ℤ Set.univ {p}ᶜ (Set.subset_univ _) (d + 1)).hom
        ((HomologicalComplex.homologyMap (singularChainMap ℤ
          (corestrict (ContinuousMap.id X) Set.univ fun _ => Set.mem_univ _)) (d + 1)).hom
            (cycleClass ℤ (singularChainComplexB ℤ X) (d + 1)
              (∑ i, c i • singularChainComplexB.ofSimplex ℤ (d + 1) (σ i)))) =
      c i₀ • relativeHomology.ofSimplex ℤ Set.univ {p}ᶜ (Set.subset_univ _) (d + 1) (σ i₀) := by
  classical
  have hcyc := isCycle_toRelativeChainComplex_ofSimplex ℤ Set.univ {p}ᶜ
    (Set.subset_univ _) d (σ i₀) (fun _ => Set.mem_univ _) hface
  rw [homologyMap_cycleClass ℤ _ _ _ hc,
    relativeHomology.fromAbsolute_cycleClass ℤ _ _ _ _ _ (isCycle_map ℤ _ _ _ hc),
    relativeHomology.ofSimplex_of_mem ℤ _ _ _ _ (σ i₀) (fun _ => Set.mem_univ _)]
  refine Eq.trans ?_ ((cycleClass_smul ℤ _ _ _ hcyc).trans (int_smul_eq_zsmul _ _ _))
  congr 1
  rw [map_sum, map_sum, Finset.sum_eq_single i₀]
  · rw [map_zsmul, map_zsmul, singularChainComplexB.map_ofSimplex]
    exact (int_smul_eq_zsmul _ _ _).symm
  · intro j _ hj
    have hmem : ∀ y, σ j y ∈ ({p}ᶜ : Set X) := fun y hy => hp j hj ⟨y, hy⟩
    rw [map_zsmul, map_zsmul, singularChainComplexB.map_ofSimplex]
    have h2 := toRelativeChainComplex_inclusionChainMap_apply ℤ Set.univ {p}ᶜ
      (Set.subset_univ _) (d + 1)
      (singularChainComplexB.ofSimplex ℤ (d + 1) (corestrict (σ j) _ hmem))
    rw [inclusionChainMap_ofSimplex ℤ Set.univ {p}ᶜ (Set.subset_univ _)
      (d + 1) (σ j) hmem] at h2
    have h3 : ((toRelativeChainComplex ℤ Set.univ {p}ᶜ (Set.subset_univ _)).f
        (d + 1)).hom (singularChainComplexB.ofSimplex ℤ (d + 1)
          ((corestrict (ContinuousMap.id X) Set.univ fun _ => Set.mem_univ _).comp
            (σ j))) = 0 := h2
    rw [h3, zsmul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The element of the module of cycles of a chain complex of modules gives a cycle, whose class
is the image of the element in homology. -/
theorem cycleClass_iCycles (K : ChainComplex (ModuleCat.{u} ℤ) ℕ) (n : ℕ) (z : K.cycles n) :
    IsCycle ℤ K n ((K.iCycles n).hom z) ∧
      cycleClass ℤ K n ((K.iCycles n).hom z) = (K.homologyπ n).hom z := by
  have hx : IsCycle ℤ K n ((K.iCycles n).hom z) := by
    have h := K.iCycles_d n ((ComplexShape.down ℕ).next n)
    exact congrArg (fun f => f.hom z) h
  refine ⟨hx, ?_⟩
  rw [cycleClass_of_isCycle ℤ n _ hx]
  congr 1
  apply (ModuleCat.mono_iff_injective (K.iCycles n)).1 inferInstance
  rw [iCycles_moduleCatCyclesIso_inv]

/-- **A closed surface that is the whole space carries only primitive classes.**  If the
non-empty space `X` is itself a closed surface carrying the class `α`, and `α` is `n` times a
class, then `n = ±1`: in the local homology at an interior point of a triangle, which is
infinite cyclic, the class `α` becomes a generator.  In particular `α ≠ 0`. -/
theorem IsSurfaceClass.eq_one_or_eq_neg_one_of_univ [Nonempty X]
    {α β : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (h : IsSurfaceClass (Set.univ : Set X) α) {n : ℤ} (hn : α = n • β) : n = 1 ∨ n = -1 := by
  obtain ⟨hT2, -, k, σ, ε, hemb, hS, hint, -, z, hz, hα⟩ := h
  have : T2Space X := (Homeomorph.Set.univ X).t2Space
  obtain ⟨b, hb, hloc⟩ := relativeHomology.exists_bijective_smul_ofSimplex_of_mem_nhds.{u} 1
  -- a triangle, which is a neighbourhood of its interior point `σ i₀ b`
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨i₀, -⟩ := Set.mem_iUnion.1 (hS ▸ Set.mem_univ x₀ : x₀ ∈ ⋃ i, Set.range (σ i))
  have hp : ∀ j, j ≠ i₀ → σ i₀ b ∉ Set.range (σ j) := fun j hj hmem =>
    Set.disjoint_left.1 (hint i₀ j (Ne.symm hj)) ⟨b, hb, rfl⟩ hmem
  have hnhds : Set.range (σ i₀) ∈ nhds (σ i₀ b) := by
    have hcl : IsClosed (⋃ j ∈ {j | j ≠ i₀}, Set.range (σ j)) :=
      (Set.toFinite _).isClosed_biUnion fun j _ => (isCompact_range (σ j).continuous).isClosed
    refine Filter.mem_of_superset (hcl.isOpen_compl.mem_nhds ?_) ?_
    · simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      exact fun j hj => hp j hj
    · intro y hy
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hS ▸ Set.mem_univ y : y ∈ ⋃ i, Set.range (σ i))
      by_cases hji : j = i₀
      · exact hji ▸ hj
      · exact absurd (Set.mem_iUnion₂.2 ⟨j, hji, hj⟩) hy
  have hbij := hloc (σ i₀) (hemb i₀) hnhds
  have hface : ∀ a x, σ i₀ (stdFace a x) ≠ σ i₀ b := fun a x hx =>
    hb a ((congrArg (fun y : stdSimplex ℝ (Fin 3) => y a) ((hemb i₀).injective hx)).symm.trans
      (stdFace_apply_self a x))
  -- the class `α` is the class of the cycle of the triangles
  obtain ⟨hc, hcl⟩ := cycleClass_iCycles (singularChainComplexB ℤ X) 2 z
  rw [hz] at hc hcl
  let L : ↥((singularChainComplexB ℤ X).homology 2) →ₗ[ℤ]
      ↥(relativeHomology ℤ Set.univ {σ i₀ b}ᶜ (Set.subset_univ _) 2) :=
    (relativeHomology.fromAbsolute ℤ Set.univ {σ i₀ b}ᶜ (Set.subset_univ _) 2).hom ∘ₗ
      (HomologicalComplex.homologyMap (singularChainMap ℤ
        (corestrict (ContinuousMap.id X) Set.univ fun _ => Set.mem_univ _)) 2).hom
  have h1 : L α = ((ε i₀ : ℤˣ) : ℤ) •
      relativeHomology.ofSimplex ℤ Set.univ {σ i₀ b}ᶜ (Set.subset_univ _) 2 (σ i₀) := by
    rw [← hα, ← hcl]
    exact relativeHomology.fromAbsolute_cycleClass_sum_ofSimplex σ (fun i => ((ε i : ℤˣ) : ℤ))
      hc i₀ (σ i₀ b) hface hp
  -- in the infinite cyclic local homology group, a generator is `n` times a class
  obtain ⟨m, hm⟩ := hbij.2 (L β)
  have h2 : L α = (n * m) •
      relativeHomology.ofSimplex ℤ Set.univ {σ i₀ b}ᶜ (Set.subset_univ _) 2 (σ i₀) := by
    rw [mul_smul]
    exact ((congrArg L hn).trans (map_zsmul L n β)).trans (congrArg (n • ·) hm.symm)
  exact Int.isUnit_iff.1 (isUnit_of_dvd_unit ⟨m, hbij.1 (h1.symm.trans h2)⟩ (ε i₀).isUnit)

/-- A non-empty closed surface that is the whole space does not carry the class `0`. -/
theorem IsSurfaceClass.ne_zero_of_univ [Nonempty X]
    {α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (h : IsSurfaceClass (Set.univ : Set X) α) : α ≠ 0 := fun h0 => by
  rcases h.eq_one_or_eq_neg_one_of_univ (β := 0) (n := 0) (by rw [h0, zero_smul]) with h1 | h1
  · exact absurd h1 (by norm_num)
  · exact absurd h1 (by norm_num)

end AlgebraicTopology
