import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Supergeometry.ReducedManifold
import Canon.Supergeometry.EuclideanLine.Bordism

/-!
# The cores of objects and bordisms of dimension `1|1`

Near its points the core of an object is the place where the time has the value zero, so that it is
mapped to the parameters by a local homeomorphism.  The boundary of the core of a bordism consists
of the cores of its two objects.

## Main results

* `Supermanifold.LineObject.exists_mem_core_iff`, `Supermanifold.LineObject.isLocalHomeomorph_core`
* `Supermanifold.LineBordism.frontier_core`, `Supermanifold.LineBordism.isOpenMap_core`
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

variable {S : Supermanifold.{u}}

/-- A family is mapped to its parameters by an open map. -/
theorem LineFamily.isOpenMap_proj (Y : LineFamily S) : IsOpenMap Y.proj := by
  refine isOpenMap_iff_nhds_le.2 fun y => ?_
  obtain ⟨c, hc, hy⟩ := Y.exists_chart y
  exact ((isOpenMap_fst.comp (Y.isOpenEmbedding c hc).1.isOpenMap).nhds_le ⟨y, hy⟩).trans
    (c.domain.isOpenEmbedding'.map_nhds_eq ⟨y, hy⟩ ▸ le_rfl)

/-- In every chart the time has the value zero on the core of an object. -/
theorem LineObject.evalAt_time (Y : LineObject S) {c : LineChart Y.total} (hc : c ∈ Y.atlas)
    {y : Y.core.space} (hy : Y.incl y ∈ c.domain) :
    Y.total.evalAt ⟨Y.incl y, hy⟩ c.coords.time = 0 := by
  refine (evalAt_pullback Y.incl c.coords.time ⟨y, hy⟩).symm.trans ?_
  rw [Y.time_eq_zero c hc, map_zero]

/-- The germ of a map of objects is the germ of an isometry. -/
theorem LineObject.Map.isIsometric {S' : Supermanifold.{u}} {f : Hom S' S} {Y' : LineObject S'}
    {Y : LineObject S} (φ : Map f Y' Y) :
    LineFamily.IsIsometricGerm f Y'.toLineFamily Y.toLineFamily φ.germ :=
  φ.exists_isMap.imp fun _ h => ⟨h.1, h.2.1⟩

/-- The part of the core of an object in a chart is mapped to the parameters by an open map. -/
theorem LineObject.isOpenEmbedding_core (Y : LineObject S) {c : LineChart Y.total}
    (hc : c ∈ Y.atlas) : Topology.IsOpenEmbedding fun y : Opens.comap Y.incl.toContinuousMap
      c.domain => Y.proj (Y.incl y) := by
  let := Y.core.chartedSpace
  let := S.chartedSpace
  have hf : Continuous fun y : Opens.comap Y.incl.toContinuousMap c.domain =>
      Y.proj (Y.incl y) :=
    (Y.proj.comp Y.incl).toContinuousMap.continuous.comp continuous_subtype_val
  have hi : Function.Injective fun y : Opens.comap Y.incl.toContinuousMap c.domain =>
      Y.proj (Y.incl y) := fun x x' h => by
    have h' := (Y.isOpenEmbedding c hc).1.injective (a₁ := ⟨Y.incl x, x.2⟩)
      (a₂ := ⟨Y.incl x', x'.2⟩)
      (Prod.ext h ((Y.evalAt_time hc x.2).trans (Y.evalAt_time hc x'.2).symm))
    exact Subtype.ext (Y.isEmbedding_incl.1.injective (congrArg Subtype.val h'))
  exact .of_continuous_injective_isOpenMap hf hi (Brouwer.isOpenMap_of_continuous_of_injective
    (E := EuclideanSpace ℝ (Fin Y.core.evenDim)) (F := EuclideanSpace ℝ (Fin S.evenDim))
    (by simp [Y.evenDim_core]) continuous_id Function.injective_id
    (fun x => ⟨chartAt _ x, mem_chart_source _ x⟩) (fun x => ⟨chartAt _ x, mem_chart_source _ x⟩)
    hf hi)

/-- The core of an object is mapped to the parameters by a local homeomorphism. -/
theorem LineObject.isLocalHomeomorph_core (Y : LineObject S) :
    IsLocalHomeomorph (Y.proj.comp Y.incl) := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun y => ?_
  obtain ⟨c, hc, hy⟩ := Y.exists_chart (Y.incl y)
  exact ⟨_, (Opens.comap Y.incl.toContinuousMap c.domain).2.mem_nhds hy, Y.isOpenEmbedding_core hc⟩

/-- Near a point of the core of an object the core consists of the points at which the time has the
value zero. -/
theorem LineObject.exists_mem_core_iff (Y : LineObject S) {c : LineChart Y.total} (hc : c ∈ Y.atlas)
    {y : Y.total.space} (hy : y ∈ range Y.incl) (hyc : y ∈ c.domain) :
    ∃ (W : Opens Y.total.space) (h : W ≤ c.domain), y ∈ W ∧ ∀ x : W,
      x.1 ∈ range Y.incl ↔ Y.total.evalAt ⟨x.1, h x.2⟩ c.coords.time = 0 := by
  let F := fun y : Opens.comap Y.incl.toContinuousMap c.domain => Y.proj (Y.incl y)
  obtain ⟨y, rfl⟩ := hy
  refine ⟨c.domain ⊓ Opens.comap Y.proj.toContinuousMap
    ⟨range F, (Y.isOpenEmbedding_core hc).isOpen_range⟩, inf_le_left, ⟨hyc, ⟨y, hyc⟩, rfl⟩, ?_⟩
  rintro ⟨x, hx, y', h⟩
  constructor
  · rintro ⟨y, rfl⟩
    exact Y.evalAt_time hc hx
  · exact fun h' => ⟨y', congrArg Subtype.val ((Y.isOpenEmbedding c hc).1.injective
      (a₁ := ⟨Y.incl y', y'.2⟩) (a₂ := ⟨x, hx⟩)
      (Prod.ext h ((Y.evalAt_time hc y'.2).trans h'.symm)))⟩

/-- An isometry that is defined near the core of an object maps the core by a proper map. -/
theorem LineObject.isProperMap_image (Y : LineObject S) {Z : LineFamily S}
    {φ : LocalHom Y.total Z.total}
    (hφ : LineFamily.IsIsometry (.id S) Y.toLineFamily Z φ)
    (h : range Y.incl ⊆ φ.domain) :
    IsProperMap fun y : Y.core.space => φ.map ⟨Y.incl y, h ⟨y, rfl⟩⟩ :=
  isProperMap_of_comp_of_t2
    (φ.map.comp (Y.incl.lift fun y => h ⟨y, rfl⟩)).toContinuousMap.continuous
    Z.proj.toContinuousMap.continuous ((funext fun _ => hφ.proj_apply _ :
      (Z.proj ∘ fun y : Y.core.space => φ.map ⟨Y.incl y, h ⟨y, rfl⟩⟩) = Y.proj.comp Y.incl) ▸
        Y.isProperMap_core)

/-- An isometry that is defined near the core of an object maps the core to a closed set. -/
theorem LineObject.isClosed_image_core (Y : LineObject S) {Z : LineFamily S}
    {φ : LocalHom Y.total Z.total}
    (hφ : LineFamily.IsIsometry (.id S) Y.toLineFamily Z φ)
    (h : range Y.incl ⊆ φ.domain) : IsClosed (φ.image (range Y.incl)) := by
  have e' : φ.image (range Y.incl) =
      range fun y : Y.core.space => φ.map ⟨Y.incl y, h ⟨y, rfl⟩⟩ := by
    ext x
    constructor
    · rintro ⟨⟨_, hy⟩, ⟨y, rfl⟩, rfl⟩
      exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, ⟨y, rfl⟩, rfl⟩
  exact e' ▸ (Y.isProperMap_image hφ h).isClosedMap.isClosed_range

theorem LineObject.image_core_subset_closure (Y : LineObject S) {M : Supermanifold.{u}}
    (φ : LocalHom Y.total M) :
    φ.image (range Y.incl) ⊆ closure (φ.image Y.plus) ∩ closure (φ.image Y.minus) := by
  rintro _ ⟨y, hy, rfl⟩
  have e := φ.domain.isOpenEmbedding'.isOpenMap.preimage_closure_eq_closure_preimage
    continuous_subtype_val
  have h := Y.core_subset_closure hy
  have hφ {s} := image_closure_subset_closure_image (s := s) φ.map.toContinuousMap.continuous
  exact ⟨hφ ⟨y, (e Y.plus).subset h.1, rfl⟩, hφ ⟨y, (e Y.minus).subset h.2, rfl⟩⟩

theorem LineObject.exists_compl_image_mem_nhds (Y : LineObject S) {Z : LineFamily S}
    {φ : LocalHom Y.total Z.total}
    (hφ : LineFamily.IsIsometry (.id S) Y.toLineFamily Z φ)
    (h : range Y.incl ⊆ φ.domain) {x : Z.total.space} (hx : x ∉ φ.image (range Y.incl)) :
    ∃ V : Opens Y.total.space, range Y.incl ⊆ V ∧ (φ.image V)ᶜ ∈ nhds x := by
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.disjoint_iff.1
    (RegularSpace.regular (Y.isClosed_image_core hφ h) hx)
  obtain ⟨U, hU, hKU, hUs⟩ := mem_nhdsSet_iff_exists.1 hs
  refine ⟨subImage (Opens.comap φ.map.toContinuousMap ⟨U, hU⟩), fun y hy =>
    ⟨⟨y, h hy⟩, hKU ⟨_, hy, rfl⟩, rfl⟩, Filter.mem_of_superset ht ?_⟩
  rintro _ hz ⟨y, ⟨y', hy', e⟩, rfl⟩
  obtain rfl : y' = y := Subtype.ext e
  exact disjoint_left.1 hst (hUs hy') hz

namespace LineBordism

variable {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁)

theorem isClosed_core : IsClosed B.core :=
  ((B.isIsometry_source.isOpenMap _ (Y₀.plus.2.preimage continuous_subtype_val)).union
    B.isOpen_image_minus).isClosed_compl

variable {B} in
/-- The core of a bordism contains a neighbourhood of each of its points outside the images of the
cores of its objects. -/
theorem mem_interior_core {x : B.family.total.space} (hx : x ∈ B.core)
    (h₀ : x ∉ B.source.image (range Y₀.incl)) (h₁ : x ∉ B.target.image (range Y₁.incl)) :
    x ∈ interior B.core := by
  obtain ⟨V₀, hV₀, h₀⟩ :=
    Y₀.exists_compl_image_mem_nhds B.isIsometry_source B.core_subset_source h₀
  obtain ⟨V₁, hV₁, h₁⟩ :=
    Y₁.exists_compl_image_mem_nhds B.isIsometry_target B.core_subset_target h₁
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [h₀, h₁, mem_interior_iff_mem_nhds.1 (B.isThickening V₀ V₁ hV₀ hV₁ hx)]
    with z hz₀ hz₁ hz
  rcases hz with (hz | hz) | hz
  · exact hz
  · exact (hz₀ (B.source.image_mono inter_subset_left hz)).elim
  · exact (hz₁ (B.target.image_mono inter_subset_left hz)).elim

/-- The boundary of the core of a bordism consists of the images of the cores of its objects. -/
theorem frontier_core :
    frontier B.core = B.source.image (range Y₀.incl) ∪ B.target.image (range Y₁.incl) := by
  have h {s : Set B.family.total.space} (hs : s ⊆ B.coreᶜ) : closure s ⊆ (interior B.core)ᶜ :=
    closure_compl (s := B.core) ▸ closure_mono hs
  have h' : B.source.image Y₀.plus ∪ B.target.image Y₁.minus ⊆ B.coreᶜ := (compl_compl _).superset
  rw [B.isClosed_core.frontier_eq]
  refine subset_antisymm (fun x hx => ?_) (union_subset (fun x hx => ?_) fun x hx => ?_)
  · by_contra hn
    exact hx.2 (mem_interior_core hx.1 (fun h => hn (.inl h)) fun h => hn (.inr h))
  · exact ⟨B.image_source_core_subset hx,
      h (subset_union_left.trans h') (Y₀.image_core_subset_closure _ hx).1⟩
  · exact ⟨B.image_target_core_subset hx,
      h (subset_union_right.trans h') (Y₁.image_core_subset_closure _ hx).2⟩

/-- The core of a bordism is mapped to the parameters by an open map. -/
theorem isOpenMap_core : IsOpenMap fun x : B.core => B.family.proj x.1 := by
  have key {X : Type u} [TopologicalSpace X] {k : X → B.core} (hk : Continuous k)
      (h : IsOpenMap fun x => B.family.proj (k x).1) (x : X) : nhds (B.family.proj (k x).1) ≤
        (nhds (k x)).map fun x : B.core => B.family.proj x.1 :=
    (h.nhds_le x).trans (Filter.map_map.symm.trans_le (Filter.map_mono hk.continuousAt))
  have key' (Y : LineObject S) {φ : LocalHom Y.total B.family.total}
      (hφ : LineFamily.IsIsometry (.id S) Y.toLineFamily B.family φ)
      (h : range Y.incl ⊆ φ.domain) (h' : φ.image (range Y.incl) ⊆ B.core) {x : B.core}
      (hx : x.1 ∈ φ.image (range Y.incl)) : nhds (B.family.proj x.1) ≤
        (nhds x).map fun x : B.core => B.family.proj x.1 := by
    obtain ⟨_, _⟩ := x
    obtain ⟨⟨_, _⟩, ⟨y, rfl⟩, rfl⟩ := hx
    have e : (fun y => B.family.proj (φ.map ⟨Y.incl y, h ⟨y, rfl⟩⟩)) = Y.proj.comp Y.incl :=
      funext fun y => hφ.proj_apply _
    exact key (k := fun y => ⟨φ.map ⟨Y.incl y, h ⟨y, rfl⟩⟩, h' ⟨_, ⟨y, rfl⟩, rfl⟩⟩)
      ((φ.map.comp (Y.incl.lift fun y => h ⟨y, rfl⟩)).toContinuousMap.continuous.subtype_mk _)
        (e ▸ Y.isLocalHomeomorph_core.isOpenMap) y
  refine isOpenMap_iff_nhds_le.2 fun x => ?_
  by_cases h₀ : x.1 ∈ B.source.image (range Y₀.incl)
  · exact key' Y₀ B.isIsometry_source B.core_subset_source B.image_source_core_subset h₀
  by_cases h₁ : x.1 ∈ B.target.image (range Y₁.incl)
  · exact key' Y₁ B.isIsometry_target B.core_subset_target B.image_target_core_subset h₁
  exact key (k := fun x : interior B.core => ⟨x.1, interior_subset x.2⟩) (by fun_prop)
    (B.family.isOpenMap_proj.comp isOpen_interior.isOpenMap_subtype_val)
      ⟨x.1, mem_interior_core x.2 h₀ h₁⟩

end LineBordism

end Supermanifold

end
