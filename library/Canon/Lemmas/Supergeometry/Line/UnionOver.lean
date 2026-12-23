import Canon.Lemmas.Supergeometry.Line.GluedOver
import Canon.Lemmas.Supergeometry.Line.IsometryOn
import Canon.Lemmas.Supergeometry.Line.ObjectUnion
import Canon.Lemmas.Supergeometry.Line.SubBordism
import Canon.Lemmas.Supergeometry.OpenEmbeddings

/-!
# Disjoint unions of bordisms over a manifold

## Main result

* `Supermanifold.LineBordism.Over.exists_union`: two bordisms over a manifold have a disjoint union.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace Supermanifold

variable {K L M N S : Supermanifold.{0}}

/-- A morphism after one that is defined on an open subset. -/
theorem LocalHom.ofHom_comp_agreeNear (s : Hom M N) (φ : LocalHom K M) {C : Set K.space}
    (hC : C ⊆ φ.domain) : ((ofHom s).comp φ).AgreeNear C ⟨φ.domain, s.comp φ.map⟩ :=
  ⟨φ.domain, fun _ hx => mem_domain_comp.2 ⟨hx, trivial⟩, le_rfl, hC,
    (comp_map_comp_inclusion (ofHom s) φ _ le_rfl fun _ => trivial).trans (congrArg s.comp
      (incl_comp_lift (φ.map.comp (K.inclusion le_rfl)) (U := ⊤) fun _ => trivial))⟩

theorem LocalHom.agreeNear_comp_toSub {φ : LocalHom K L} {s : Hom M N}
    {b : Hom (K.sub φ.domain) M} {a : Hom L N} (e : s.comp b = a.comp φ.map) {C : Set K.space}
    (hC : C ⊆ φ.domain) : ((ofHom s).comp ((ofHom b).comp (toSub φ.domain))).AgreeNear C
      ((ofHom a).comp φ) :=
  ((AgreeNear.refl (ofHom s) (A := univ) (subset_univ _)).comp
    (ofHom_comp_agreeNear b (toSub φ.domain) hC) (subset_univ _)).trans
      ((ofHom_comp_agreeNear s ⟨φ.domain, b⟩ hC).trans (e ▸ (ofHom_comp_agreeNear a φ hC).symm))

theorem IsCoproduct.isUnion {A : Bool → Supermanifold.{0}} {a : ∀ i, Hom (A i) M}
    (h : IsCoproduct a) {W : Supermanifold.{0}} [IsEmpty W.space] {i : Hom W (A false)}
    (hi : i.IsOpenEmbeddingOn ⊤) (j : Hom W (A true)) : IsUnion (a false) (a true) i j where
  comm := Subsingleton.elim _ _
  left := h.isOpenEmbeddingOn _
  right := h.isOpenEmbeddingOn _
  inter := hi
  cover := eq_univ_of_forall fun m => by
    obtain ⟨⟨_ | _, x⟩, e⟩ := h.bijective.2 m
    exacts [.inl ⟨x, e⟩, .inr ⟨x, e⟩]
  inter_subset := by
    rintro _ ⟨⟨x, rfl⟩, y, e⟩
    cases h.bijective.1 (a₁ := ⟨true, y⟩) (a₂ := ⟨false, x⟩) e

/-- A local isometry, as an isometry of its domain. -/
def LineFamily.IsIsometry.toIsometry {Y M : LineFamily S} {φ : LocalHom Y.total M.total}
    (h : IsIsometry (.id S) Y M φ) : Isometry (.id S) (Y.sub φ.domain) M where
  map := φ.map
  proj_comp := h.1
  isometricAt := by
    rintro _ ⟨c', hc', rfl⟩ c hc y hy hy'
    exact h.2 c' hc' c hc y hy hy'

section

variable {Y : Bool → LineFamily S} {M : LineFamily S}
  {a : ∀ i, LineFamily.Isometry (.id S) (Y i) M} (h : IsCoproduct fun i => (a i).map)

include h

theorem IsCoproduct.isUnion_family : IsUnion (a false).map (a true).map (Y false).ofEmpty.map
    (Y true).ofEmpty.map :=
  h.isUnion ((Y false).ofEmpty.isOpenEmbeddingOn (Function.injective_of_subsingleton _)) _

/-- Isometries of the two parts come from an isometry of the union. -/
theorem IsCoproduct.exists_isometry {S' : Supermanifold.{0}} {r : Hom S S'} {N : LineFamily S'}
    (f : ∀ i, LineFamily.Isometry r (Y i) N) :
    ∃ s : LineFamily.Isometry r M N, ∀ i, s.map.comp (a i).map = (f i).map := by
  obtain ⟨s, hs, -⟩ := LineFamily.existsUnique_isometry (a := a false) (b := a true)
    h.isUnion_family (f false) (f true) (Subsingleton.elim _ _)
  exact ⟨s, Bool.forall_bool.2 hs⟩

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]

theorem IsCoproduct.exists_mapToManifold {A : Bool → Supermanifold.{0}} {a : ∀ i, Hom (A i) M}
    (h : IsCoproduct a) (v : ∀ i, MapToManifold I X (A i)) :
    ∃ u : MapToManifold I X M, ∀ i, u.comp (a i) = v i := by
  obtain ⟨u, hu⟩ := Supermanifold.exists_mapToManifold (v false) (v true) fun c =>
    (h.isUnion (isOpenEmbeddingOn_incl ⊥) default).existsUnique_hom (Subsingleton.elim _ _)
  exact ⟨u, Bool.forall_bool.2 hu⟩

theorem Germ.isOver_ofHom {a : Hom K M} {v : MapToManifold I X K} {u : MapToManifold I X M}
    (e : u.comp a = v) {A : Set K.space} {B : Set M.space}
    (h : A ⊆ (LocalHom.ofHom a).domain ∧ (LocalHom.ofHom a).image A ⊆ B) :
    Germ.IsOver (Quot.mk _ ⟨.ofHom a, h⟩ : Germ A B) v u :=
  ⟨_, rfl, (u.comp_comp _ _).symm.trans (congrArg (MapToManifold.comp · _) e)⟩

theorem Germ.isOver_toSub (v : MapToManifold I X K) {U : Opens K.space} {A : Set K.space}
    {B : Set (K.sub U).space}
    (h : A ⊆ (LocalHom.toSub U).domain ∧ (LocalHom.toSub U).image A ⊆ B) :
    Germ.IsOver (Quot.mk _ ⟨.toSub U, h⟩ : Germ A B) v (v.comp (K.incl U)) :=
  ⟨_, rfl, v.comp_comp _ _⟩

namespace LineObject

variable {Y : Bool → LineObject S} {A : Bool → LineFamily S}
  {φ : ∀ i, LocalHom (Y i).total (A i).total} {M : LineFamily S}

/-- The isometry `s` from `D` to `M` consists of the morphisms `φ i`: the object `D` is the disjoint
union of the neighbourhoods of the cores of the objects `Y i` on which these are defined, and `M`
that of the families `A i`. -/
structure IsEnd (hφ : ∀ i, range (Y i).incl ⊆ (φ i).domain)
    (a : ∀ i, LineFamily.Isometry (.id S) (A i) M) {D : LineObject S}
    (b : ∀ i, LineFamily.Isometry (.id S) ((Y i).sub (hφ i)).toLineFamily D.toLineFamily)
    (s : LineFamily.Isometry (.id S) D.toLineFamily M) : Prop where
  isCoproduct : IsCoproduct fun i => (a i).map
  isCoproduct_object : IsCoproduct fun i => (b i).map
  isMap : ∀ i, IsMap (.id S) ((Y i).sub (hφ i)) D (.ofHom (b i).map)
  preimage_core : ∀ i, (b i).map ⁻¹' range D.incl = Subtype.val ⁻¹' range (Y i).incl
  preimage_plus : ∀ i, (b i).map ⁻¹' D.plus = Subtype.val ⁻¹' (Y i).plus
  preimage_minus : ∀ i, (b i).map ⁻¹' D.minus = Subtype.val ⁻¹' (Y i).minus
  comp : ∀ i, s.map.comp (b i).map = (a i).map.comp (φ i).map

theorem exists_isEnd (hφ : ∀ i, range (Y i).incl ⊆ (φ i).domain)
    (h : ∀ i, LineFamily.IsIsometry (.id S) (Y i).toLineFamily (A i) (φ i))
    {a : ∀ i, LineFamily.Isometry (.id S) (A i) M} (ha : IsCoproduct fun i => (a i).map) :
    ∃ (D : LineObject S) (b : ∀ i, LineFamily.Isometry (.id S) ((Y i).sub (hφ i)).toLineFamily
      D.toLineFamily) (s : LineFamily.Isometry (.id S) D.toLineFamily M), IsEnd hφ a b s := by
  obtain ⟨D, b, hb, hD⟩ := exists_isCoproduct fun i => (Y i).sub (hφ i)
  obtain ⟨s, hs⟩ := hb.exists_isometry fun i => (a i).comp (h i).toIsometry
  exact ⟨D, b, s, ha, hb, fun i => (hD i).1, fun i => (hD i).2.1.trans (Hom.range_lift _ _),
    fun i => (hD i).2.2.1, fun i => (hD i).2.2.2, hs⟩

namespace IsEnd

variable {hφ : ∀ i, range (Y i).incl ⊆ (φ i).domain}
  {a : ∀ i, LineFamily.Isometry (.id S) (A i) M} {D : LineObject S}
  {b : ∀ i, LineFamily.Isometry (.id S) ((Y i).sub (hφ i)).toLineFamily D.toLineFamily}
  {s : LineFamily.Isometry (.id S) D.toLineFamily M} (h : IsEnd hφ a b s)

include h

theorem preimage_image {P : Set D.total.space} {Q : ∀ i, Set (Y i).total.space}
    (hP : ∀ i, (b i).map ⁻¹' P = Subtype.val ⁻¹' Q i) (i : Bool) :
    (a i).map ⁻¹' (LocalHom.ofHom s.map).image P = (φ i).image (Q i) := by
  rw [LocalHom.image_ofHom, h.isCoproduct.preimage_image h.isCoproduct_object h.comp, hP]
  rfl

theorem injOn (hi : ∀ i, InjOn (φ i).map (Subtype.val ⁻¹' (Y i).plus)) :
    InjOn (LocalHom.ofHom s.map).map (Subtype.val ⁻¹' D.plus) := fun _ hx _ hy e =>
  Subtype.ext (h.isCoproduct.injOn h.isCoproduct_object h.comp (P := D.plus)
    (fun i => h.preimage_plus i ▸ hi i) hx hy e)

/-- A neighbourhood of the core consists of neighbourhoods of the cores of both objects. -/
theorem exists_opens {V : Opens D.total.space} (hV : range D.incl ⊆ V) :
    ∃ W : ∀ i, Opens (Y i).total.space, ∀ i, range (Y i).incl ⊆ W i ∧
      (a i).map ⁻¹' (LocalHom.ofHom s.map).image (V ∩ D.plus) = (φ i).image (W i ∩ (Y i).plus) ∧
      (a i).map ⁻¹' (LocalHom.ofHom s.map).image (V ∩ D.minus) =
        (φ i).image (W i ∩ (Y i).minus) := by
  let W (i) : Opens (Y i).total.space := subImage (Opens.comap (b i).map.toContinuousMap V)
  have hW (i) : (b i).map ⁻¹' V = Subtype.val ⁻¹' (W i : Set (Y i).total.space) :=
    (preimage_image_eq _ Subtype.val_injective).symm
  refine ⟨W, fun i => ⟨fun y hy => ⟨⟨y, hφ i hy⟩, hV ((h.preimage_core i).ge hy), rfl⟩,
    h.preimage_image (Q := fun i => W i ∩ (Y i).plus) (fun i => ?_) i,
    h.preimage_image (Q := fun i => W i ∩ (Y i).minus) (fun i => ?_) i⟩⟩
  · rw [preimage_inter, preimage_inter, hW, h.preimage_plus]
    rfl
  · rw [preimage_inter, preimage_inter, hW, h.preimage_minus]
    rfl

/-- The map of one of the two objects. -/
def toMap (i : Bool) : Map (.id S) (Y i) D :=
  Map.comp ⟨Quot.mk _ ⟨_, (h.isMap i).mapsTo⟩, _, rfl, h.isMap i⟩ ((Y i).toSub (hφ i))

theorem isUnion_toMap : (h.toMap false).IsUnion (h.toMap true) :=
  h.isCoproduct_object.bijective_sumElim (f := fun i => (h.toMap i).germ.toFun)
    (fun i => inclusion_injective (hφ i))
    (fun i => (range_inclusion _).trans (h.preimage_core i).symm) fun _ _ => rfl

theorem exists_isOver (v : ∀ i, MapToManifold I X (Y i).total) :
    ∃ u : MapToManifold I X D.total, ∀ i, (h.toMap i).germ.IsOver (v i) u := by
  obtain ⟨u, hu⟩ := h.isCoproduct_object.exists_mapToManifold fun i =>
    (v i).comp ((Y i).total.incl _)
  exact ⟨u, fun i => (Germ.isOver_ofHom (hu i) _).comp (Germ.isOver_toSub (v i) _)⟩

/-- A germ on the union is compatible with smooth maps to a manifold if it is so on both parts. -/
theorem isOver {N : Supermanifold.{0}} {C : Set N.space} {g : Germ (range D.incl) C}
    {v : ∀ i, MapToManifold I X (Y i).total} {u : MapToManifold I X D.total}
    {w : MapToManifold I X N} (hu : ∀ i, (h.toMap i).germ.IsOver (v i) u)
    (hg : ∀ i, (g.comp (h.toMap i).germ).IsOver (v i) w) : g.IsOver u w := by
  have hi (i) : LineFamily.IsIsometricGerm (.id S) (Y i).toLineFamily D.toLineFamily
      (h.toMap i).germ := (h.toMap i).exists_isMap.imp fun _ h => ⟨h.1, h.2.1⟩
  refine Germ.isOver_of_cover (hi false) (hi true) (fun y => ?_) (hu _) (hu _) (hg _) (hg _)
  obtain ⟨x | x, e⟩ := h.isUnion_toMap.2 y
  exacts [.inl ⟨x, e⟩, .inr ⟨x, e⟩]

end IsEnd

end LineObject

namespace LineBordism.Over

theorem exists_union_family {A₀ A₁ : Bool → LineObject.Over I X S} (B : ∀ i, Over (A₀ i) (A₁ i)) :
    ∃ (D₀ D₁ : LineObject.Over I X S) (D : Over D₀ D₁), Nonempty (Union (B false) (B true) D) := by
  obtain ⟨M, a, ha⟩ := LineFamily.exists_isCoproduct fun i => (B i).family
  obtain ⟨D₀, b, s, h₀⟩ := LineObject.exists_isEnd (fun i => (B i).core_subset_source)
    (fun i => (B i).isIsometry_source) ha
  obtain ⟨D₁, c, t, h₁⟩ := LineObject.exists_isEnd (fun i => (B i).core_subset_target)
    (fun i => (B i).isIsometry_target) ha
  have hp := h₀.preimage_image h₀.preimage_plus
  have hp' := h₁.preimage_image h₁.preimage_plus
  have hm := h₁.preimage_image h₁.preimage_minus
  have hm' := h₁.preimage_image (P := D₁.minus ∪ range D₁.incl)
    (Q := fun i => (A₁ i).1.minus ∪ range (A₁ i).1.incl) fun i => by
      rw [preimage_union, h₁.preimage_minus, h₁.preimage_core]
      rfl
  have hcore (i) : (a i).map ⁻¹' remainder (.ofHom s.map) (.ofHom t.map) = (B i).core := by
    rw [remainder, preimage_compl, preimage_union, hp, hm]
    rfl
  let D : LineBordism D₀ D₁ :=
    { family := M
      source := .ofHom s.map
      target := .ofHom t.map
      isIsometry_source := s.isIsometry
      isIsometry_target := t.isIsometry
      core_subset_source := fun _ _ => trivial
      core_subset_target := fun _ _ => trivial
      injOn_source := h₀.injOn fun i => (B i).injOn_source
      injOn_target := h₁.injOn fun i => (B i).injOn_target
      disjoint_source := ha.disjoint_iff.2 fun i => by
        rw [hp, hm']
        exact (B i).disjoint_source
      disjoint_target := ha.disjoint_iff.2 fun i => by
        rw [hp', hm']
        exact (B i).disjoint_target
      isProperMap_core := by
        let q (i) (x : (B i).core) : remainder (.ofHom s.map) (.ofHom t.map) :=
          ⟨(a i).map x.1, (hcore i).ge x.2⟩
        refine isProperMap_of_cover (q := q) (fun i => ((a i).map.toContinuousMap.continuous.comp
          continuous_subtype_val).subtype_mk _)
          (M.proj.toContinuousMap.continuous.comp continuous_subtype_val) (fun i => ?_) fun x => ?_
        · exact (congrArg IsProperMap (funext fun x : (B i).core => (a i).proj_apply x.1)).mpr
            (B i).isProperMap_core
        · obtain ⟨⟨i, y⟩, hy⟩ := ha.bijective.2 x
          exact ⟨i, ⟨y, (hcore i).le ((congrArg (· ∈ remainder _ _) hy).mpr x.2)⟩, Subtype.ext hy⟩
      isThickening := fun V₀ V₁ hV₀ hV₁ => ha.subset_iff.2 fun i => by
        obtain ⟨W₀, hW₀⟩ := h₀.exists_opens hV₀
        obtain ⟨W₁, hW₁⟩ := h₁.exists_opens hV₁
        rw [(ha.isOpenEmbedding i).isOpenMap.preimage_interior_eq_interior_preimage
          (ha.isOpenEmbedding i).continuous, preimage_union, preimage_union, hcore, (hW₀ i).2.1,
          (hW₁ i).2.2]
        exact (B i).isThickening _ _ (hW₀ i).1 (hW₁ i).1 }
  let φ (i) : LineBordism.Map (.id S) (B i).toLineBordism D :=
    { onFamily := Quot.mk _ ⟨.ofHom (a i).map, fun _ _ => trivial,
        (LocalHom.image_ofHom _ _).subset.trans (image_subset_iff.2 (hcore i).ge)⟩
      isIsometric := ⟨_, rfl, (a i).isIsometry⟩
      onSource := h₀.toMap i
      onTarget := h₁.toMap i
      incoming_comp := Quot.sound
        (LocalHom.agreeNear_comp_toSub (h₀.comp i) (B i).core_subset_source)
      outgoing_comp := Quot.sound
        (LocalHom.agreeNear_comp_toSub (h₁.comp i) (B i).core_subset_target) }
  obtain ⟨u, hu⟩ := ha.exists_mapToManifold fun i => (B i).toTarget
  obtain ⟨u₀, hu₀⟩ := h₀.exists_isOver fun i => (A₀ i).2
  obtain ⟨u₁, hu₁⟩ := h₁.exists_isOver fun i => (A₁ i).2
  have hφ (i) : (φ i).onFamily.IsOver (B i).toTarget u := Germ.isOver_ofHom (hu i) _
  exact ⟨⟨D₀, u₀⟩, ⟨D₁, u₁⟩,
    ⟨D, u, h₀.isOver hu₀ fun i => (φ i).incoming_comp ▸ (hφ i).comp (B i).isOver_incoming,
      h₁.isOver hu₁ fun i => (φ i).outgoing_comp ▸ (hφ i).comp (B i).isOver_outgoing⟩,
    ⟨φ false, φ true, ⟨h₀.isUnion_toMap, h₁.isUnion_toMap, ha.bijective_sumElim
      (f := fun i => (φ i).onFamily.toFun) (fun _ => Subtype.val_injective)
      (fun i => Subtype.range_coe.trans (hcore i).symm) fun _ _ => rfl⟩, hφ _, hφ _⟩⟩

/-- **Bordisms over a manifold have disjoint unions.** -/
theorem exists_union {A₀ A₁ C₀ C₁ : LineObject.Over I X S} (B : Over A₀ A₁) (C : Over C₀ C₁) :
    ∃ (D₀ D₁ : LineObject.Over I X S) (D : Over D₀ D₁), Nonempty (Union B C D) :=
  exists_union_family (A₀ := Bool.rec A₀ C₀) (A₁ := Bool.rec A₁ C₁) (Bool.rec B C)

end LineBordism.Over

end Supermanifold

end
