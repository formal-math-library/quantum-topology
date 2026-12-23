import Canon.Lemmas.Supergeometry.Line.Arcs
import Canon.Lemmas.Supergeometry.Line.DisjointUnion
import Canon.Lemmas.Supergeometry.Line.Transition
import Canon.Lemmas.Supergeometry.DisjointUnion
import Canon.Lemmas.Topology.ProperNeighbourhood

/-!
# Disjoint unions of objects

Two supermanifolds, families or objects are indexed by `Bool`, so that what holds for both parts of
their disjoint union is stated once.

## Main definitions

* `Supermanifold.IsCoproduct a`: the supermanifold `M` is the disjoint union of the images of the
  open embeddings `a i : A i → M`.

## Main results

* `Supermanifold.LineObject.exists_isCoproduct`: two objects have a disjoint union.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

variable {K L M N : Supermanifold.{u}}

/-- A morphism is an embedding if its restrictions to the preimages of open subsets that cover its
image are. -/
theorem Hom.isEmbedding_of_cover {g : Hom K M} (h : ∀ x, ∃ (U : Opens M.space)
    (N : Supermanifold.{u}) (k : Hom N K), g x ∈ U ∧ k.IsOpenEmbeddingOn ⊤ ∧
      range k = g ⁻¹' U ∧ (g.comp k).IsEmbedding) : g.IsEmbedding := by
  choose U N k hU hk hr he using h
  refine ⟨isEmbedding_of_iSup_eq_top_of_preimage_subset_range _ g.toContinuousMap.continuous U
    (range_subset_iff.2 fun x => Opens.mem_iSup.2 ⟨x, hU x⟩) (fun x => (N x).space) (fun x => k x)
    (fun x => (k x).toContinuousMap.continuous) (fun x => (hr x).ge)
    fun x => (he x).1, fun V b x hx => ?_⟩
  obtain ⟨y, hy⟩ := (hr x).ge (hU x)
  obtain ⟨W, hW, a, hyW, ha⟩ := (he x).2 _ ((k x).pullback V b) y ((congrArg (· ∈ V) hy).mpr hx)
  have hle : Opens.comap g.toContinuousMap (W ⊓ U x) ≤ V := fun z hz => by
    obtain ⟨w, rfl⟩ := (hr x).ge hz.2
    exact hW hz.1
  refine ⟨W ⊓ U x, hle, M.restrict inf_le_left a, ⟨(congrArg (g · ∈ W) hy).mp hyW, hU x⟩,
    ((hk x).bijective_pullback (V := Opens.comap g.toContinuousMap (W ⊓ U x))
      fun z hz => (hr x).ge hz.2).1 ?_⟩
  rw [g.pullback_restrict, (k x).pullback_restrict, (k x).pullback_restrict]
  exact (congrArg ((N x).restrict _) ha).trans ((N x).restrict_restrict _ _ _)

variable {A : Bool → Supermanifold.{u}}

/-- The supermanifold `M` is the disjoint union of the images of the open embeddings `a false` and
`a true`. -/
structure IsCoproduct (a : ∀ i, Hom (A i) M) : Prop where
  isOpenEmbeddingOn : ∀ i, (a i).IsOpenEmbeddingOn ⊤
  bijective : Function.Bijective fun x : Σ i, (A i).space => a x.1 x.2

namespace IsCoproduct

variable {a : ∀ i, Hom (A i) M} (h : IsCoproduct a)

include h

theorem isOpenEmbedding (i : Bool) : Topology.IsOpenEmbedding (a i) :=
  (h.isOpenEmbeddingOn i).isOpenEmbedding

theorem subset_iff {s t : Set M.space} : s ⊆ t ↔ ∀ i, a i ⁻¹' s ⊆ a i ⁻¹' t := by
  refine ⟨fun h _ => preimage_mono h, fun h' m hm => ?_⟩
  obtain ⟨⟨i, x⟩, rfl⟩ := h.bijective.2 m
  exact h' i hm

theorem set_ext {s t : Set M.space} (e : ∀ i, a i ⁻¹' s = a i ⁻¹' t) : s = t :=
  Subset.antisymm (h.subset_iff.2 fun i => (e i).subset) (h.subset_iff.2 fun i => (e i).superset)

theorem disjoint_iff {s t : Set M.space} :
    Disjoint s t ↔ ∀ i, Disjoint (a i ⁻¹' s) (a i ⁻¹' t) := by
  simp only [← subset_compl_iff_disjoint_right, h.subset_iff, preimage_compl]

theorem preimage_iUnion (Q : ∀ i, Set (A i).space) (i : Bool) :
    a i ⁻¹' (⋃ j, a j '' Q j) = Q i := by
  ext x
  refine ⟨fun hx => ?_, fun hx => mem_iUnion.2 ⟨i, x, hx, rfl⟩⟩
  obtain ⟨j, y, hy, e⟩ := mem_iUnion.1 hx
  cases h.bijective.1 (a₁ := ⟨j, y⟩) (a₂ := ⟨i, x⟩) e
  exact hy

/-- An open subset of each of the two parts. -/
theorem exists_opens (O : ∀ i, Opens (A i).space) :
    ∃ U : Opens M.space, ∀ i, a i ⁻¹' U = O i :=
  ⟨⟨⋃ i, a i '' O i, isOpen_iUnion fun i => (h.isOpenEmbedding i).isOpenMap _ (O i).2⟩,
    h.preimage_iUnion fun i => O i⟩

theorem bijective_sumElim {C : Set M.space} {T : Bool → Type*} {f : ∀ i, T i → C}
    {q : ∀ i, T i → (A i).space} (hq : ∀ i, Function.Injective (q i))
    (hr : ∀ i, range (q i) = a i ⁻¹' C) (hf : ∀ i x, (f i x).1 = a i (q i x)) :
    Function.Bijective (Sum.elim (f false) (f true)) := by
  have hd {i j x y} (e : f i x = f j y) : (⟨i, q i x⟩ : Σ i, (A i).space) = ⟨j, q j y⟩ :=
    h.bijective.1 ((hf i x).symm.trans ((congrArg Subtype.val e).trans (hf j y)))
  have hi (i) : Function.Injective (f i) := fun x y e =>
    hq i (eq_of_heq (Sigma.mk.inj_iff.1 (hd e)).2)
  refine ⟨(hi _).sumElim (hi _) fun x y e => ?_, fun z => ?_⟩
  · cases (Sigma.mk.inj_iff.1 (hd e)).1
  · obtain ⟨⟨i, x⟩, hx⟩ := h.bijective.2 z
    obtain ⟨y, rfl⟩ := (hr i).ge ((congrArg (· ∈ C) hx).mpr z.2)
    have e : f i y = z := Subtype.ext ((hf i y).trans hx)
    cases i
    exacts [⟨.inl y, e⟩, ⟨.inr y, e⟩]

variable {C : Bool → Supermanifold.{u}} {k : ∀ i, Hom (C i) K} (hk : IsCoproduct k)
  {f : ∀ i, Hom (C i) (A i)} {g : Hom K M} (e : ∀ i, g.comp (k i) = (a i).comp (f i))

include hk e

theorem preimage_image (P : Set K.space) (i : Bool) : a i ⁻¹' (g '' P) = f i '' (k i ⁻¹' P) := by
  have e' (j x) : g (k j x) = a j (f j x) := congrArg (fun k : Hom (C j) M => k x) (e j)
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz, hx⟩
    obtain ⟨⟨j, y⟩, rfl⟩ := hk.bijective.2 z
    cases h.bijective.1 (a₁ := ⟨j, f j y⟩) (a₂ := ⟨i, x⟩) ((e' j y).symm.trans hx)
    exact ⟨y, hz, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, hy, e' i y⟩

theorem injOn {P : Set K.space} (hf : ∀ i, InjOn (f i) (k i ⁻¹' P)) : InjOn g P := by
  have e' (j x) : g (k j x) = a j (f j x) := congrArg (fun k : Hom (C j) M => k x) (e j)
  intro x hx y hy hxy
  obtain ⟨⟨i, x⟩, rfl⟩ := hk.bijective.2 x
  obtain ⟨⟨j, y⟩, rfl⟩ := hk.bijective.2 y
  obtain ⟨rfl, hxy⟩ := Sigma.mk.inj_iff.1 (h.bijective.1 (a₁ := ⟨i, f i x⟩) (a₂ := ⟨j, f j y⟩)
    ((e' i x).symm.trans (hxy.trans (e' j y))))
  exact congrArg (k i) (hf i hx hy (eq_of_heq hxy))

theorem preimage_range (i : Bool) : g ⁻¹' range (a i) = range (k i) := by
  have e' (j x) : g (k j x) = a j (f j x) := congrArg (fun k : Hom (C j) M => k x) (e j)
  refine Subset.antisymm ?_ (range_subset_iff.2 fun y => ⟨_, (e' i y).symm⟩)
  rintro z ⟨x, hx⟩
  obtain ⟨⟨j, y⟩, rfl⟩ := hk.bijective.2 z
  cases h.bijective.1 (a₁ := ⟨i, x⟩) (a₂ := ⟨j, f j y⟩) (hx.trans (e' j y))
  exact ⟨y, rfl⟩

theorem isEmbedding (hf : ∀ i, (f i).IsEmbedding) : g.IsEmbedding := by
  refine Hom.isEmbedding_of_cover fun x => ?_
  obtain ⟨⟨i, x⟩, rfl⟩ := hk.bijective.2 x
  refine ⟨⟨range (a i), (h.isOpenEmbedding i).isOpen_range⟩, C i, k i, ?_, hk.isOpenEmbeddingOn i,
    (h.preimage_range hk e i).symm, ?_⟩
  · exact (h.preimage_range hk e i).ge ⟨x, rfl⟩
  · exact e i ▸ (h.isOpenEmbeddingOn i).isEmbedding_comp (hf i) fun _ => trivial

end IsCoproduct

/-- A map is proper if it is so on two parts. -/
theorem isProperMap_of_cover {T S : Type*} [TopologicalSpace T] [TopologicalSpace S]
    {T' : Bool → Type*} [∀ i, TopologicalSpace (T' i)] {q : ∀ i, T' i → T}
    (hq : ∀ i, Continuous (q i)) {p : T → S} (hp : Continuous p) (h : ∀ i, IsProperMap (p ∘ q i))
    (hs : ∀ x, ∃ i y, q i y = x) : IsProperMap p := by
  refine isProperMap_of_comp_of_surj ((hq false).sumElim (hq true)) hp
    (Sum.comp_elim p _ _ ▸ isProperMap_sumElim (h _) (h _)) fun x => ?_
  obtain ⟨_ | _, y, e⟩ := hs x
  exacts [⟨.inl y, e⟩, ⟨.inr y, e⟩]

variable {S : Supermanifold.{0}}

namespace LineFamily

/-- A chart of the family, whether it belongs to the atlas or not. -/
def IsChart (M : LineFamily S) (c : LineChart M.total) : Prop :=
  c.IsOpenEmbedding M.proj ∧ ∀ d ∈ M.atlas, ∀ x ∈ c.domain, x ∈ d.domain →
    c.IsometricAt M.proj d x

/-- An isometry remains one with another atlas. -/
def Isometry.withAtlas {Y M : LineFamily S} (a : Isometry (.id S) Y M)
    {A : Set (LineChart M.total)} (hA : ∀ c ∈ A, M.IsChart c) (h : ∀ x, ∃ c ∈ A, x ∈ c.domain) :
    Isometry (.id S) Y (M.withAtlas (fun c hc => (hA c hc).1) (fun c hc => (hA c hc).2) h) where
  map := a.map
  proj_comp := a.proj_comp
  isometricAt e he c hc y hy hy' := by
    obtain ⟨d, hd, hyd⟩ := M.exists_chart (a.map y)
    exact (a.isometricAt e he d hd y hy hyd).trans
      (((hA c hc).2 d hd _ hy' hyd).symm.map (f := .id S) a.proj_comp)

/-- Two families have a disjoint union. -/
theorem exists_isCoproduct (Y : Bool → LineFamily S) : ∃ (M : LineFamily S)
    (a : ∀ i, Isometry (.id S) (Y i) M), IsCoproduct fun i => (a i).map := by
  have h := (Y false).isUnion_disjointUnion (Y true)
  let a (i) : Isometry (.id S) (Y i) ((Y false).disjointUnion (Y true)) :=
    i.rec ((Y false).inl (Y true)) ((Y false).inr (Y true))
  refine ⟨_, a, Bool.forall_bool.2 ⟨h.left, h.right⟩, ?_, fun m => ?_⟩
  · have hd (x y) : (a false).map x ≠ (a true).map y := fun e =>
      isEmptyElim (h.apply_eq_iff.1 e).choose
    rintro ⟨_ | _, x⟩ ⟨_ | _, y⟩ e
    · exact congrArg _ (h.left.isOpenEmbedding.injective e)
    · exact (hd _ _ e).elim
    · exact (hd _ _ e.symm).elim
    · exact congrArg _ (h.right.isOpenEmbedding.injective e)
  · exact (h.cover.ge (mem_univ m)).elim (fun ⟨x, e⟩ => ⟨⟨false, x⟩, e⟩) fun ⟨x, e⟩ =>
      ⟨⟨true, x⟩, e⟩

end LineFamily

namespace LineObject

/-- Near a point of an open part `Y` of the family `M` there is a chart of `M` whose time is zero on
the core of `Y`. -/
theorem exists_isChart {Y : LineObject S} {M : LineFamily S}
    {a : LineFamily.Isometry (.id S) Y.toLineFamily M} (ha : a.map.IsOpenEmbeddingOn ⊤)
    (y : Y.total.space) : ∃ c, M.IsChart c ∧ a.map y ∈ c.domain ∧
      (c.domain : Set M.total.space) ⊆ range a.map ∧
        (a.map.comp Y.incl).pullback c.domain c.coords.time = 0 := by
  obtain ⟨e, he, hy⟩ := Y.exists_chart y
  obtain ⟨c, hc, hd, h, hce⟩ := (Y.isOpenEmbedding e he).exists_descend_eq (r := .id S) a.proj_comp
    (ha.mono (le_top : e.domain ≤ ⊤)) (isOpenEmbeddingOn_id ⊤) (fun _ _ => trivial) le_rfl
  refine ⟨c, ⟨hc, fun d hd' x hx hx' => ?_⟩, hd.superset ⟨y, hy, rfl⟩,
    hd.subset.trans (image_subset_range _ _), ?_⟩
  · obtain ⟨x, hx'', rfl⟩ := hd.subset hx
    refine (LineFamily.Isometry.isometricAt_of_pullback a.proj_comp ha ?_).symm
    exact (a.isometricAt e he d hd' x hx'' hx').symm.trans
      (LineChart.isometricAt_of_eq le_rfl h hx'' hce)
  · have h₁ : Opens.comap Y.incl.toContinuousMap (c.pullback a.map).domain ≤
        Opens.comap Y.incl.toContinuousMap e.domain := fun x hx => by
      obtain ⟨x', hx', e'⟩ := hd.subset hx
      exact (congrArg (· ∈ e.domain) (ha.isOpenEmbedding.injective e')).mp hx'
    have h₂ : Y.total.restrict h (a.map.pullback c.domain c.coords.time) = e.coords.time :=
      (congrArg SuperCommAlgebra.LinePoint.time hce).trans (Y.total.restrict_refl _ _)
    have h₃ := (Y.incl.pullback_restrict h _).symm.trans
      ((congrArg (Y.incl.pullback _) h₂).trans (Y.time_eq_zero e he))
    refine (Y.core.restrict_refl _ _).symm.trans
      ((Y.core.restrict_restrict h₁ (fun _ hx => h hx) _).symm.trans ?_)
    exact (congrArg (Y.core.restrict h₁) h₃).trans (map_zero _)

/-- Two objects have a disjoint union. -/
theorem exists_isCoproduct (Y : Bool → LineObject S) : ∃ (D : LineObject S)
    (a : ∀ i, LineFamily.Isometry (.id S) (Y i).toLineFamily D.toLineFamily),
      IsCoproduct (fun i => (a i).map) ∧ ∀ i, IsMap (.id S) (Y i) D (.ofHom (a i).map) ∧
        (a i).map ⁻¹' range D.incl = range (Y i).incl ∧ (a i).map ⁻¹' D.plus = (Y i).plus ∧
          (a i).map ⁻¹' D.minus = (Y i).minus := by
  obtain ⟨M, a, h⟩ := LineFamily.exists_isCoproduct fun i => (Y i).toLineFamily
  let K := disjointUnion (fun i => (Y i).core) (fun i => (Y i).evenDim_core)
    fun i => (Y i).oddDim_core
  let k (i) : Hom (Y i).core K := disjointUnionIncl (M := fun i => (Y i).core) i
  have hk : IsCoproduct k := ⟨isOpenEmbeddingOn_disjointUnionIncl, Function.bijective_id⟩
  let g : Hom K M.total := disjointUnionDesc fun i => (a i).map.comp (Y i).incl
  have hg (i) : g.comp (k i) = (a i).map.comp (Y i).incl := rfl
  have hr (i) : (a i).map ⁻¹' range g = range (Y i).incl := by
    rw [← image_univ, h.preimage_image hk hg, preimage_univ, image_univ]
  obtain ⟨plus, hp⟩ := h.exists_opens fun i => (Y i).plus
  obtain ⟨minus, hm⟩ := h.exists_opens fun i => (Y i).minus
  let A : Set (LineChart M.total) := {c | M.IsChart c ∧ g.pullback c.domain c.coords.time = 0}
  have hA (c) (hc : c ∈ A) : M.IsChart c := hc.1
  have hA' (x) : ∃ c ∈ A, x ∈ c.domain := by
    obtain ⟨⟨i, y⟩, rfl⟩ := h.bijective.2 x
    obtain ⟨c, hc, hy, hr', h₀⟩ := exists_isChart (h.isOpenEmbeddingOn i) y
    refine ⟨c, ⟨hc, ((hk.isOpenEmbeddingOn i).bijective_pullback fun z hz =>
      (h.preimage_range hk hg i).le (hr' hz)).1 ?_⟩, hy⟩
    exact h₀.trans (map_zero _).symm
  have hc : (range g)ᶜ = (plus : Set M.total.space) ∪ minus := h.set_ext fun i => by
    rw [preimage_compl, hr, preimage_union, hp, hm, (Y i).compl_core]
  have hcl : range g ⊆ closure (plus : Set M.total.space) ∩ closure minus :=
    h.subset_iff.2 fun i => by
      have e := (h.isOpenEmbedding i).isOpenMap.preimage_closure_eq_closure_preimage
        (h.isOpenEmbedding i).continuous
      rw [preimage_inter, e, e, hr, hp, hm]
      exact (Y i).core_subset_closure
  refine ⟨{
    toLineFamily := M.withAtlas (fun c hc => (hA c hc).1) (fun c hc => (hA c hc).2) hA'
    core := K
    incl := g
    isEmbedding_incl := h.isEmbedding hk hg fun i => (Y i).isEmbedding_incl
    evenDim_core := rfl
    oddDim_core := rfl
    time_eq_zero := fun c hc => hc.2
    isProperMap_core := ?_
    plus := plus
    minus := minus
    disjoint_sides := h.disjoint_iff.2 fun i => hp i ▸ hm i ▸ (Y i).disjoint_sides
    compl_core := hc
    core_subset_closure := hcl }, fun i => (a i).withAtlas hA hA', h,
      fun i => ⟨⟨((a i).withAtlas hA hA').isIsometry, ⟨fun _ => trivial, k i, ?_⟩, ?_, ?_⟩, hr i,
        hp i, hm i⟩⟩
  · refine isProperMap_of_cover (fun i => (k i).toContinuousMap.continuous)
      (M.proj.comp g).toContinuousMap.continuous (fun i => ?_) fun x => ⟨x.1, x.2, rfl⟩
    have e := (congrArg M.proj.comp (hg i)).trans
      (congrArg (Hom.comp · (Y i).incl) (a i).proj_comp)
    exact (congrArg (fun f : Hom (Y i).core S => IsProperMap f) e).mpr (Y i).isProperMap_core
  · exact (congrArg (a i).map.comp (incl_comp_lift _ _)).trans (hg i).symm
  · rw [LocalHom.image_ofHom, image_subset_iff]
    exact (hp i).ge
  · rw [LocalHom.image_ofHom, image_subset_iff]
    exact (hm i).ge

end LineObject

end Supermanifold

end
