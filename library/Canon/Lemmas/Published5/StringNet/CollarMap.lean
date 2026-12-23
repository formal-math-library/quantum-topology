import Canon.Lemmas.Published5.StringNet.Pieces
import Canon.Lemmas.Published5.StringNet.SurfaceEmbedding

/-!
# Maps of a surface with collars

Maps of the cylinder that move only points near and below the height zero move the points of a
surface along its collars.

## Main definitions

* `Published5.StringNet.Collars.extend`: the map of the surface.
* `Published5.StringNet.Collars.shift`: the map that changes the height on all collars.

## Main results

* `Published5.StringNet.Collars.isSurfaceEmbedding_extend`: it is an embedding.
-/

open Set Topology Function Filter
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open scoped Manifold

universe s

namespace Published5.StringNet.Collars

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] {σ : SurfaceOrientation S} {A : Type}
  (c : Collars σ A)

/-- A point on a collar is in one place of one collar. -/
theorem eq_of_map_eq {a b : A} {x y : Cylinder} (h : c.map a x = c.map b y) : a = b ∧ x = y := by
  obtain rfl : a = b := by
    by_contra hab
    exact disjoint_left.1 (c.disjoint hab) ⟨x, rfl⟩ ⟨y, h.symm⟩
  exact ⟨rfl, (c.isSurfaceEmbedding a).injective h⟩

/-- The points of the surface on a collar are those above the circle. -/
theorem map_mem_interior (a : A) (y : Cylinder) : c.map a y ∈ c.interior ↔ 0 < y.2 := by
  rw [interior, mem_compl_iff, mem_iUnion, not_exists, ← not_le]
  refine ⟨fun h h' => h a ⟨y, h', rfl⟩, fun h b ⟨z, hz, e⟩ => h ?_⟩
  obtain ⟨-, rfl⟩ := c.eq_of_map_eq e
  exact hz

open scoped Classical in
/-- Maps of the cylinder carried to the surface along the collars; all other points stay. -/
noncomputable def extend (f : A → Cylinder → Cylinder) (x : S) : S :=
  if h : ∃ y : A × Cylinder, c.map y.1 y.2 = x then c.map h.choose.1 (f h.choose.1 h.choose.2)
  else x

theorem extend_map (f : A → Cylinder → Cylinder) (a : A) (y : Cylinder) :
    c.extend f (c.map a y) = c.map a (f a y) := by
  have h : ∃ z : A × Cylinder, c.map z.1 z.2 = c.map a y := ⟨(a, y), rfl⟩
  obtain ⟨h₁, h₂⟩ := c.eq_of_map_eq h.choose_spec
  rw [extend, dif_pos h, h₁, h₂]

theorem extend_of_forall (f : A → Cylinder → Cylinder) {x : S} (h : ∀ a, x ∉ range (c.map a)) :
    c.extend f x = x :=
  dif_neg fun ⟨y, hy⟩ => h y.1 ⟨y.2, hy⟩

/-- The points that are on a collar or not. -/
theorem exists_or_forall (x : S) : (∃ a y, c.map a y = x) ∨ ∀ a, x ∉ range (c.map a) := by
  by_cases h : ∃ a y, c.map a y = x
  exacts [.inl h, .inr fun a ⟨y, hy⟩ => h ⟨a, y, hy⟩]

/-- The parts of the collars below a height are closed. -/
theorem isClosed_below [Finite A] {m : ℝ} (hm : 0 ≤ m) :
    IsClosed (⋃ a, c.map a '' {x | x.2 ≤ m}) := by
  have := σ.t2Space
  have e : {x : Cylinder | x.2 ≤ m} = {x | x.2 ≤ 0} ∪ {x | x.2 ∈ Icc 0 m} := by
    ext x
    exact ⟨fun h => (le_total x.2 0).imp_right fun h' => ⟨h', h⟩, fun h =>
      h.elim (fun h => le_trans h hm) fun h => h.2⟩
  simp_rw [e, image_union, iUnion_union_distrib]
  exact c.isClosed.union (isClosed_iUnion_of_finite fun a =>
    ((isCompact_annulus 0 m).image (c.isSurfaceEmbedding a).continuous).isClosed)

variable [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]

/-- **Maps along the collars are embeddings.** -/
theorem isSurfaceEmbedding_extend [Finite A] {f : A → Cylinder → Cylinder}
    (hf : ∀ a, IsSurfaceEmbedding orientation orientation (f a))
    (h1 : ∀ a y, 1 ≤ y.2 → f a y = y) :
    IsSurfaceEmbedding σ σ (c.extend f) := by
  have hO : ∀ a, IsOpenEmbedding (c.map a) := fun a =>
    .of_continuous_injective_isOpenMap (c.isSurfaceEmbedding a).continuous
      (c.isSurfaceEmbedding a).injective (c.isSurfaceEmbedding a).isOpenMap
  have hid : ∀ x, (∀ a, x ∉ range (c.map a)) → c.extend f =ᶠ[𝓝 x] id := fun x hx => by
    filter_upwards [(c.isClosed_below zero_le_one).isOpen_compl.mem_nhds fun h => by
      obtain ⟨a, y, -, h⟩ := mem_iUnion.1 h
      exact hx a ⟨y, h⟩] with x' hx'
    rcases c.exists_or_forall x' with ⟨a, y, rfl⟩ | h
    · rw [c.extend_map, h1 a y (le_of_not_ge fun h => hx' (mem_iUnion.2 ⟨a, y, h, rfl⟩))]
      rfl
    · exact c.extend_of_forall f h
  refine ⟨continuous_iff_continuousAt.2 fun x => ?_, fun x x' h => ?_,
    fun e he e' he' x hx hx' => ?_⟩
  · rcases c.exists_or_forall x with ⟨a, y, rfl⟩ | h
    · rw [← (hO a).continuousAt_iff, show c.extend f ∘ c.map a = c.map a ∘ f a from
        funext (c.extend_map f a)]
      exact ((c.isSurfaceEmbedding a).continuous.comp (hf a).continuous).continuousAt
    · exact continuousAt_id.congr (hid x h).symm
  · rcases c.exists_or_forall x with ⟨a, y, rfl⟩ | hx <;>
      rcases c.exists_or_forall x' with ⟨b, z, rfl⟩ | hx'
    · rw [c.extend_map, c.extend_map] at h
      obtain ⟨rfl, hyz⟩ := c.eq_of_map_eq h
      rw [(hf a).injective hyz]
    · rw [c.extend_map, c.extend_of_forall f hx'] at h
      exact (hx' a ⟨_, h⟩).elim
    · rw [c.extend_map, c.extend_of_forall f hx] at h
      exact (hx b ⟨_, h.symm⟩).elim
    · rwa [c.extend_of_forall f hx, c.extend_of_forall f hx'] at h
  · rcases c.exists_or_forall x with ⟨a, y, rfl⟩ | h
    · obtain ⟨e₀, he₀, hy⟩ := orientation.exists_chart y
      refine (c.isSurfaceEmbedding a).positive_of_comp he₀ hy ?_ he hx
      have := ((c.isSurfaceEmbedding a).comp (hf a)).positive e₀ he₀ e' he' y hy
        (by rwa [c.extend_map] at hx')
      rwa [Function.comp_assoc, show c.extend f ∘ c.map a = c.map a ∘ f a from
        funext (c.extend_map f a)]
    · rw [c.extend_of_forall f h] at hx'
      obtain ⟨u, hu, B, hB, hs⟩ := σ.compatible e he e' he' x ⟨hx, hx'⟩
      refine ⟨_, inter_mem (inter_mem (e.continuousAt hx hu) (e.open_source.mem_nhds hx)) (hid x h),
        B, hB, fun y hy => ?_⟩
      obtain ⟨b, hb, eb⟩ := hs _ hy.1.1
      refine ⟨b, hb, Eq.trans ?_ eb⟩
      rw [Function.comp_apply, Function.comp_apply, e.left_inv hy.1.2]
      exact congrArg e' hy.2

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- The change of the height on all collars. -/
noncomputable abbrev shift (f : ℝ ≃o ℝ) : S → S :=
  c.extend fun _ => heightMap f

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
theorem shift_map (f : ℝ ≃o ℝ) (a : A) (y : Cylinder) :
    c.shift f (c.map a y) = c.map a (heightMap f y) :=
  c.extend_map _ a y

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
theorem shift_of_forall (f : ℝ ≃o ℝ) {x : S} (h : ∀ a, x ∉ range (c.map a)) : c.shift f x = x :=
  c.extend_of_forall _ h

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- The points that are moved to a place on a collar. -/
theorem shift_eq_map_iff {f : ℝ ≃o ℝ} {x : S} {a : A} {y : Cylinder} :
    c.shift f x = c.map a y ↔ x = c.map a (heightMap f.symm y) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases c.exists_or_forall x with ⟨b, z, rfl⟩ | hx
    · rw [c.shift_map] at h
      obtain ⟨rfl, rfl⟩ := c.eq_of_map_eq h
      exact congrArg (c.map b) (Prod.ext rfl (f.symm_apply_apply z.2).symm)
    · rw [c.shift_of_forall _ hx] at h
      exact (hx a ⟨y, h.symm⟩).elim
  · rw [h, c.shift_map]
    exact congrArg (c.map a) (Prod.ext rfl (f.apply_symm_apply y.2))

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- A change of the height upwards keeps the interior of the surface. -/
theorem mapsTo_shift {f : ℝ ≃o ℝ} (hf : ∀ y, y ≤ f y) :
    MapsTo (c.shift f) c.interior c.interior := fun x hx => by
  rcases c.exists_or_forall x with ⟨a, y, rfl⟩ | h
  · rw [c.shift_map]
    exact (c.map_mem_interior a _).2 (((c.map_mem_interior a y).1 hx).trans_le (hf y.2))
  · rwa [c.shift_of_forall _ h]

theorem isSurfaceEmbedding_shift [Finite A] {f : ℝ ≃o ℝ} (hf : IsCollarChange f) :
    IsSurfaceEmbedding σ σ (c.shift f) :=
  c.isSurfaceEmbedding_extend (fun _ => isSurfaceEmbedding_heightMap hf.hasPieces) fun _ y hy =>
    Prod.ext rfl (hf.apply_of_le y.2 hy)

end Published5.StringNet.Collars
