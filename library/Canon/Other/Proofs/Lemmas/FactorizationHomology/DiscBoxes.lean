import Canon.Other.Proofs.Lemmas.FactorizationHomology.Discs
import Canon.Other.Proofs.Lemmas.Topology.LocalSystem
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Homotopy.Product

/-!
# Boxes of discs in powers of a manifold

In a Hausdorff space which is locally `ℝⁿ` every finite set lies in arbitrarily small unions of
discs, so the products of components of unions of discs form a directed cover of a finite power of
the space. Inside a component, and so inside a box, paths with the same ends are homotopic.
-/

open TopologicalSpace Topology Set

noncomputable section

namespace Canon

universe u w w'

variable {n : ℕ} {M : Type u} [TopologicalSpace M]

namespace DiscOpens

variable (U : DiscOpens n M)

/-- A component of a union of discs is the image of one of the copies of `ℝⁿ`. -/
theorem exists_embedding_range_eq (c : ConnectedComponents (U.toOpens : Set M)) :
    ∃ φ : EuclideanSpace ℝ (Fin n) → M, IsOpenEmbedding φ ∧
      range φ = Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}) := by
  obtain ⟨r, ⟨e⟩⟩ := U.2
  obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
  refine ⟨fun v ↦ (e.symm ((e a).1, v)).1, ?_, ?_⟩
  · exact (U.toOpens.2.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding).comp
      ⟨isEmbedding_prodMkRight _, by
        rw [show range (Prod.mk (e a).1) =
          Prod.fst ⁻¹' ({(e a).1} : Set (Fin r)) by ext ⟨i, v⟩; simp [eq_comm]]
        exact (isOpen_discrete _).preimage continuous_fst⟩
  · rw [connectedComponents_preimage_singleton]
    refine subset_antisymm ?_ ?_
    · rintro - ⟨v, rfl⟩
      refine ⟨e.symm ((e a).1, v), (isPreconnected_range (f := fun w ↦ e.symm ((e a).1, w))
        ?_).subset_connectedComponent ⟨(e a).2, ?_⟩ ⟨v, rfl⟩, rfl⟩
      · exact e.symm.continuous.comp (continuous_const.prodMk continuous_id)
      · exact e.symm_apply_apply a
    · rintro - ⟨b, hb, rfl⟩
      have : (e b).1 = (e a).1 :=
        isPreconnected_connectedComponent.constant
          (continuous_fst.comp e.continuous).continuousOn hb mem_connectedComponent
      exact ⟨(e b).2, congrArg Subtype.val ((congrArg e.symm
        (show ((e a).1, (e b).2) = e b from Prod.ext this.symm rfl)).trans (e.symm_apply_apply b))⟩

/-- A component of a union of discs as an open set. -/
def component (c : ConnectedComponents (U.toOpens : Set M)) : Opens M :=
  ⟨Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}), by
    obtain ⟨φ, hφ, hr⟩ := U.exists_embedding_range_eq c
    exact hr ▸ hφ.isOpen_range⟩

variable {U} {c : ConnectedComponents (U.toOpens : Set M)} {x y : M}

/-- A point lies in a component when its class is that component. -/
theorem mem_component_iff :
    x ∈ U.component c ↔ ∃ h : x ∈ U.toOpens, ConnectedComponents.mk ⟨x, h⟩ = c :=
  ⟨fun ⟨⟨_, h⟩, ha, hx⟩ ↦ hx ▸ ⟨h, ha⟩, fun ⟨h, hx⟩ ↦ ⟨⟨x, h⟩, hx, rfl⟩⟩

/-- A component lies in the union of discs. -/
theorem component_le : U.component c ≤ U.toOpens :=
  fun _ hx ↦ (mem_component_iff.mp hx).1

/-- A point of a union of discs lies in its component. -/
theorem mem_component_mk (h : x ∈ U.toOpens) :
    x ∈ U.component (ConnectedComponents.mk ⟨x, h⟩) :=
  mem_component_iff.mpr ⟨h, rfl⟩

/-- The component of a point in a component is that component. -/
theorem eq_of_mem_component {c' : ConnectedComponents (U.toOpens : Set M)}
    (h : x ∈ U.component c) (h' : x ∈ U.component c') : c = c' :=
  (mem_component_iff.mp h).2.symm.trans (mem_component_iff.mp h').2

/-- An inclusion sends a component into its image. -/
theorem component_le_componentsMap {V : DiscOpens n M} (h : U ≤ V) :
    U.component c ≤ V.component (componentsMap h c) := by
  intro x hx
  obtain ⟨hxU, rfl⟩ := mem_component_iff.mp hx
  exact mem_component_mk (h hxU)

/-- A component of a union of discs is simply connected. -/
theorem isSimplyConnected_component : IsSimplyConnected (U.component c : Set M) := by
  obtain ⟨φ, hφ, hr⟩ := U.exists_embedding_range_eq c
  exact ((hφ.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)).symm.toHomotopyEquiv
    ).simplyConnectedSpace

/-- Two points of a component are joined by a path inside it. -/
theorem exists_path_mem_component (hx : x ∈ U.component c) (hy : y ∈ U.component c) :
    ∃ p : Path x y, ∀ t, p t ∈ U.component c :=
  ⟨(isSimplyConnected_component.isPathConnected.joinedIn x hx y hy).somePath,
    (isSimplyConnected_component.isPathConnected.joinedIn x hx y hy).somePath_mem⟩

/-- The class of the paths between two points inside a component. -/
def pathIn (hx : x ∈ U.component c) (hy : y ∈ U.component c) : Path.Homotopic.Quotient x y :=
  Path.Homotopic.Quotient.mk (exists_path_mem_component hx hy).choose

/-- All paths inside a component with given ends have the same class. -/
theorem mk_eq_pathIn (p : Path x y) (hp : ∀ t, p t ∈ U.component c)
    (hx : x ∈ U.component c) (hy : y ∈ U.component c) :
    Path.Homotopic.Quotient.mk p = pathIn hx hy :=
  PathClass.eq_of_range_subset isSimplyConnected_component (range_subset_iff.mpr hp)
    (range_subset_iff.mpr (exists_path_mem_component hx hy).choose_spec)

end DiscOpens

/-- In a Hausdorff space which is locally `ℝⁿ` a finite subset of an open set lies in a union of
discs inside the open set. -/
theorem exists_discOpens_subset [T2Space M]
    (hM : ∀ x : M, ∃ A : Opens M, x ∈ A ∧ Nonempty ((A : Set M) ≃ₜ EuclideanSpace ℝ (Fin n)))
    {S : Set M} (hS : S.Finite) {O : Opens M} (hSO : S ⊆ O) :
    ∃ W : DiscOpens n M, S ⊆ W.toOpens ∧ W.toOpens ≤ O := by
  obtain ⟨V, hV, hdisj⟩ := hS.t2_separation
  have key : ∀ x ∈ S, ∃ ψ : EuclideanSpace ℝ (Fin n) → M,
      IsOpenEmbedding ψ ∧ x ∈ range ψ ∧ range ψ ⊆ V x ∩ O := by
    intro x hx
    obtain ⟨A, hxA, ⟨φ⟩⟩ := hM x
    let χ : EuclideanSpace ℝ (Fin n) → M := Subtype.val ∘ φ.symm
    have hχ : IsOpenEmbedding χ := A.2.isOpenEmbedding_subtypeVal.comp φ.symm.isOpenEmbedding
    have hc : χ (φ ⟨x, hxA⟩) = x := congrArg Subtype.val (φ.symm_apply_apply _)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      (((hV x).2.inter O.2).preimage hχ.continuous |>.mem_nhds
        (show φ ⟨x, hxA⟩ ∈ χ ⁻¹' (V x ∩ O) by
          rw [mem_preimage, hc]; exact ⟨(hV x).1, hSO hx⟩))
    let β : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
      OpenPartialHomeomorph.univBall (φ ⟨x, hxA⟩) ε
    refine ⟨χ ∘ β, hχ.comp
      (β.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)),
      ⟨0, by simp [β, hc]⟩, ?_⟩
    rintro - ⟨v, rfl⟩
    refine hball ?_
    rw [← OpenPartialHomeomorph.univBall_target _ hε]
    exact β.map_source (by simp [β])
  choose! ψ hψ hmem hsub using key
  obtain ⟨r, ⟨σ⟩⟩ := @Finite.exists_equiv_fin _ hS.to_subtype
  let Φ : Fin r × EuclideanSpace ℝ (Fin n) → M := fun q ↦ ψ (σ.symm q.1).1 q.2
  have hcont : Continuous Φ :=
    continuous_prod_of_discrete_left.mpr fun i ↦ (hψ _ (σ.symm i).2).continuous
  have hinj : Function.Injective Φ := by
    rintro ⟨i, v⟩ ⟨j, w⟩ h
    obtain rfl : i = j := by
      by_contra hne
      have hne' : (σ.symm i).1 ≠ (σ.symm j).1 :=
        fun h' ↦ hne (σ.symm.injective (Subtype.ext h'))
      exact Set.disjoint_left.mp (hdisj (σ.symm i).2 (σ.symm j).2 hne')
        (hsub _ (σ.symm i).2 ⟨v, rfl⟩).1 (hsub _ (σ.symm j).2 ⟨w, h.symm⟩).1
    exact Prod.ext rfl ((hψ _ (σ.symm i).2).injective h)
  have hopen : IsOpenMap Φ := by
    intro s hs
    have : Φ '' s = ⋃ i, ψ (σ.symm i).1 '' (Prod.mk i ⁻¹' s) := by
      ext z
      simp [Φ]
    rw [this]
    exact isOpen_iUnion fun i ↦ (hψ _ (σ.symm i).2).isOpenMap _
      (hs.preimage (continuous_const.prodMk continuous_id))
  have hΦ : IsOpenEmbedding Φ := .of_continuous_injective_isOpenMap hcont hinj hopen
  refine ⟨⟨⟨range Φ, hΦ.isOpen_range⟩, r, ⟨hΦ.isEmbedding.toHomeomorph.symm⟩⟩,
    fun x hx ↦ ?_, ?_⟩
  · obtain ⟨v, hv⟩ := hmem x hx
    exact ⟨(σ ⟨x, hx⟩, v), by simp [Φ, hv]⟩
  · rintro - ⟨⟨i, v⟩, rfl⟩
    exact (hsub _ (σ.symm i).2 ⟨v, rfl⟩).2

/-- A union of discs with a choice of one of its components for each index. -/
structure DiscBox (n : ℕ) (M : Type u) [TopologicalSpace M] (I : Type w) where
  /-- the union of discs -/
  disc : DiscOpens n M
  /-- the component of each index -/
  index : I → ConnectedComponents (disc.toOpens : Set M)

namespace DiscBox

variable {I : Type w} {J : Type w'}

instance : Preorder (DiscBox n M I) where
  le a b := ∃ h : a.disc ≤ b.disc, DiscOpens.componentsMap h ∘ a.index = b.index
  le_refl a := ⟨le_rfl, by rw [DiscOpens.componentsMap_id]; rfl⟩
  le_trans a b c := fun ⟨h, hi⟩ ⟨h', hi'⟩ ↦
    ⟨h.trans h', by rw [DiscOpens.componentsMap_comp h h', Function.comp_assoc, hi, hi']⟩

/-- A smaller box has a smaller union of discs. -/
theorem disc_le_of_le {a b : DiscBox n M I} (h : a ≤ b) : a.disc ≤ b.disc :=
  h.1

/-- The components of a smaller box are sent to those of the larger one. -/
theorem componentsMap_index {a b : DiscBox n M I} (h : a ≤ b) :
    DiscOpens.componentsMap (disc_le_of_le h) ∘ a.index = b.index :=
  h.2

/-- The boxes of the functions with a reindexed domain. -/
def reindex (f : J → I) : DiscBox n M I →o DiscBox n M J where
  toFun b := ⟨b.disc, b.index ∘ f⟩
  monotone' a b := fun ⟨h, hi⟩ ↦ ⟨h, by rw [← Function.comp_assoc, hi]⟩

/-- The union of discs of a point of a finite power, with the components of its coordinates. -/
def ofMem (U : DiscOpens n M) (y : I → M) (hy : ∀ i, y i ∈ U.toOpens) : DiscBox n M I :=
  ⟨U, fun i ↦ ConnectedComponents.mk ⟨y i, hy i⟩⟩

variable [Finite I]

/-- The open set of functions with each value in its component. -/
def box (b : DiscBox n M I) : Opens (I → M) :=
  ⟨univ.pi fun i ↦ (b.disc.component (b.index i) : Set M),
    isOpen_set_pi finite_univ fun i _ ↦ (b.disc.component (b.index i)).2⟩

/-- Membership of a box is membership of each component. -/
theorem mem_box {b : DiscBox n M I} {y : I → M} :
    y ∈ b.box ↔ ∀ i, y i ∈ b.disc.component (b.index i) :=
  ⟨fun h i ↦ h i (mem_univ i), fun h i _ ↦ h i⟩

/-- A point lies in the box of its components. -/
theorem mem_box_ofMem (U : DiscOpens n M) (y : I → M) (hy : ∀ i, y i ∈ U.toOpens) :
    y ∈ (ofMem U y hy).box :=
  mem_box.mpr fun i ↦ DiscOpens.mem_component_mk (hy i)

/-- A smaller box is contained in the larger one. -/
theorem box_mono {a b : DiscBox n M I} (h : a ≤ b) : a.box ≤ b.box := fun _ hy ↦
  mem_box.mpr fun i ↦ congrFun (componentsMap_index h) i ▸
    DiscOpens.component_le_componentsMap (disc_le_of_le h) (mem_box.mp hy i)

/-- A box is below another when its union of discs is and the two have a common point. -/
theorem le_of_mem {a b : DiscBox n M I} {y : I → M} (ha : y ∈ a.box) (hb : y ∈ b.box)
    (h : a.disc ≤ b.disc) : a ≤ b :=
  ⟨h, funext fun i ↦ DiscOpens.eq_of_mem_component
    (DiscOpens.component_le_componentsMap h (mem_box.mp ha i)) (mem_box.mp hb i)⟩

/-- Precomposition with a map of index sets sends a box into its reindexing. -/
theorem mem_box_reindex [Finite J] (f : J → I) {b : DiscBox n M I} {y : I → M} (hy : y ∈ b.box) :
    y ∘ f ∈ (reindex f b).box :=
  mem_box.mpr fun j ↦ mem_box.mp hy (f j)

/-- In a Hausdorff space which is locally `ℝⁿ` the boxes cover a finite power and are directed
downwards at every point. -/
theorem isDownDirectedCover [T2Space M]
    (hM : ∀ x : M, ∃ A : Opens M, x ∈ A ∧ Nonempty ((A : Set M) ≃ₜ EuclideanSpace ℝ (Fin n))) :
    IsDownDirectedCover (box : DiscBox n M I → Opens (I → M)) where
  covers y := by
    obtain ⟨W, hW, -⟩ := exists_discOpens_subset hM (finite_range y) (O := ⊤) (subset_univ _)
    exact ⟨_, mem_box_ofMem W y fun i ↦ hW ⟨i, rfl⟩⟩
  directed a b y ha hb := by
    obtain ⟨W, hW, hWle⟩ := exists_discOpens_subset hM (finite_range y)
      (O := a.disc.toOpens ⊓ b.disc.toOpens) (range_subset_iff.mpr fun i ↦
        ⟨DiscOpens.component_le (mem_box.mp ha i), DiscOpens.component_le (mem_box.mp hb i)⟩)
    have hy := mem_box_ofMem W y fun i ↦ hW ⟨i, rfl⟩
    exact ⟨_, le_of_mem hy ha (hWle.trans inf_le_left), le_of_mem hy hb (hWle.trans inf_le_right),
      hy⟩

/-- Two points of a box are joined by a path inside it. -/
theorem exists_path_mem_box {b : DiscBox n M I} {y z : I → M} (hy : y ∈ b.box) (hz : z ∈ b.box) :
    ∃ p : Path y z, ∀ t, p t ∈ b.box :=
  ⟨Path.pi fun i ↦ (DiscOpens.exists_path_mem_component (mem_box.mp hy i) (mem_box.mp hz i)).choose,
    fun t ↦ mem_box.mpr fun i ↦
      (DiscOpens.exists_path_mem_component (mem_box.mp hy i) (mem_box.mp hz i)).choose_spec t⟩

end DiscBox

end Canon

end
