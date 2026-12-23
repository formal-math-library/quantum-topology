import Canon.Lemmas.Supergeometry.Line.ClosedFamily
import Canon.Lemmas.Supergeometry.Line.ClosedSpinors
import Canon.Lemmas.Supergeometry.Line.CoreGerm
import Canon.Lemmas.Supergeometry.Line.DisjointUnion
import Canon.Lemmas.Supergeometry.Line.GluedBordism
import Canon.Lemmas.Supergeometry.Line.HarmonicSpinors

/-!
# The disjoint union of a bordism and a closed manifold

## Main definitions

* `Supermanifold.LineBordism.addClosed B hC`: the disjoint union of the bordism `B` and the closed
  super Euclidean manifold `C`, with the ends of `B`.

## Main results

* `Supermanifold.LineBordism.isUnion_addClosed`: it is a disjoint union in the sense of bordisms.
* `Supermanifold.LineBordism.rank_closedSpinors_addClosed`: its closed harmonic spinors are those of
  `B` and those of `C`.
* `Supermanifold.LineBordism.isBoundaryValue_addClosed_iff`: its boundary values are those of `B`.
-/

open TopologicalSpace Set Topology

noncomputable section

namespace Supermanifold

section

variable {L M N : Supermanifold.{0}}

theorem LocalHom.image_ofHom_comp (f : Hom M N) (φ : LocalHom L M) (X : Set L.space) :
    ((LocalHom.ofHom f).comp φ).image X = f '' φ.image X := by
  rw [LocalHom.image_comp, LocalHom.image_ofHom]

namespace Germ

/-- The pullback of a function along a germ to `B` depends only on the function near `B`. -/
theorem IsPullback.restrict {A : Set M.space} {B : Set N.space} {φ : Germ A B}
    {U U' : Opens N.space} {b : N.functions U} {V : Opens M.space} {c : M.functions V}
    (hb : φ.IsPullback b c) (h : U' ≤ U) (hB : B ⊆ U') : φ.IsPullback (N.restrict h b) c := by
  obtain ⟨κ, rfl⟩ := Quot.exists_rep φ
  obtain ⟨W, hV, hU, hA, e⟩ := isPullback_mk_iff.1 hb
  have hW : W ⊓ subImage (Opens.comap κ.1.map.toContinuousMap U') ≤
    subImage (Opens.comap κ.1.map.toContinuousMap U') := inf_le_right
  refine isPullback_mk_iff.2 ⟨_, inf_le_left.trans hV, hW, subset_inter hA fun x hx =>
    ⟨⟨x, κ.2.1 hx⟩, hB (κ.2.2 ⟨_, hx, rfl⟩), rfl⟩, ?_⟩
  have e' := congrArg (M.restrict (inf_le_left :
    W ⊓ subImage (Opens.comap κ.1.map.toContinuousMap U') ≤ W)) e
  rw [M.restrict_restrict, M.restrict_restrict] at e'
  refine e'.trans ?_
  rw [κ.1.map.pullback_restrict h b]
  exact (M.restrict_restrict _ _ _).symm

/-- The pullback of a function along the composite of a germ and a morphism. -/
theorem isPullback_ofHom_comp_iff {f : Hom M N} {A : Set L.space} {B : Set M.space}
    {C : Set N.space} {h : B ⊆ (LocalHom.ofHom f).domain.1 ∧ (LocalHom.ofHom f).image B ⊆ C}
    {φ : Germ A B} {U : Opens N.space} {b : N.functions U} {V : Opens L.space}
    {c : L.functions V} : (Germ.comp (Quot.mk _ ⟨.ofHom f, h⟩ : Germ B C) φ).IsPullback b c ↔
      φ.IsPullback (f.pullback U b) c := by
  obtain ⟨κ, rfl⟩ := Quot.exists_rep φ
  let κ' : LocalHom L N := ⟨κ.1.domain, f.comp κ.1.map⟩
  have hκ : A ⊆ κ'.domain ∧ κ'.image A ⊆ C := by
    refine ⟨κ.2.1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact h.2 ⟨⟨κ.1.map x, trivial⟩, κ.2.2 ⟨x, hx, rfl⟩, rfl⟩
  have e : Germ.comp (Quot.mk _ ⟨.ofHom f, h⟩ : Germ B C) (Quot.mk _ κ : Germ A B) =
      Quot.mk _ ⟨κ', hκ⟩ := by
    refine Quot.sound ⟨κ.1.domain, fun x hx => LocalHom.mem_domain_comp.2 ⟨hx, trivial⟩, le_rfl,
      κ.2.1, ?_⟩
    refine (LocalHom.comp_map_comp_inclusion (.ofHom f) κ.1 _ le_rfl fun _ => trivial).trans ?_
    exact (Hom.comp_assoc _ _ _).trans (congrArg f.comp (incl_comp_lift _ _))
  rw [e, isPullback_mk_iff, isPullback_mk_iff]
  rfl

end Germ

end

namespace LineBordism

variable {S : Supermanifold.{0}} {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁) {C : LineFamily S}
  (hC : IsProperMap C.proj)

private theorem remainder_addClosed : remainder
    ((LocalHom.ofHom (B.family.inl C).map).comp B.source)
    ((LocalHom.ofHom (B.family.inl C).map).comp B.target) =
      (B.family.inl C).map '' B.core ∪ range (B.family.inr C).map := by
  have h := B.family.isUnion_disjointUnion C
  rw [remainder, LocalHom.image_ofHom_comp, LocalHom.image_ofHom_comp, ← image_union]
  refine subset_antisymm (fun x hx => ?_) ?_
  · rcases h.cover.ge (mem_univ x) with ⟨y, rfl⟩ | hx'
    · exact .inl ⟨y, fun hy => hx ⟨y, hy, rfl⟩, rfl⟩
    · exact .inr hx'
  · rintro _ (⟨x, hx, rfl⟩ | ⟨y, rfl⟩) ⟨z, hz, e⟩
    · exact hx (h.left.isOpenEmbedding.injective e ▸ hz)
    · exact disjoint_left.1 LineFamily.disjoint_range ⟨z, rfl⟩ ⟨y, e.symm⟩

/-- The disjoint union of a bordism and a closed manifold. -/
def addClosed : LineBordism Y₀ Y₁ where
  family := B.family.disjointUnion C
  source := (LocalHom.ofHom (B.family.inl C).map).comp B.source
  target := (LocalHom.ofHom (B.family.inl C).map).comp B.target
  isIsometry_source := (B.family.inl C).isIsometry.comp B.isIsometry_source
  isIsometry_target := (B.family.inl C).isIsometry.comp B.isIsometry_target
  core_subset_source y hy := LocalHom.mem_domain_comp.2 ⟨B.core_subset_source hy, trivial⟩
  core_subset_target y hy := LocalHom.mem_domain_comp.2 ⟨B.core_subset_target hy, trivial⟩
  injOn_source := LocalHom.injOn_comp B.injOn_source
    ((B.family.isUnion_disjointUnion C).left.isOpenEmbedding.injective.comp
      Subtype.val_injective).injOn
  injOn_target := LocalHom.injOn_comp B.injOn_target
    ((B.family.isUnion_disjointUnion C).left.isOpenEmbedding.injective.comp
      Subtype.val_injective).injOn
  disjoint_source := by
    rw [LocalHom.image_ofHom_comp, LocalHom.image_ofHom_comp,
      disjoint_image_iff (B.family.isUnion_disjointUnion C).left.isOpenEmbedding.injective]
    exact B.disjoint_source
  disjoint_target := by
    rw [LocalHom.image_ofHom_comp, LocalHom.image_ofHom_comp,
      disjoint_image_iff (B.family.isUnion_disjointUnion C).left.isOpenEmbedding.injective]
    exact B.disjoint_target
  isProperMap_core := by
    let a := B.family.inl C
    let b := B.family.inr C
    rw [remainder_addClosed B]
    refine isProperMap_of_comp_of_surj (f := Sum.elim
      (fun x : B.core => (⟨a.map x.1, .inl ⟨x.1, x.2, rfl⟩⟩ : (a.map '' B.core ∪ range b.map :)))
      fun y => ⟨b.map y, .inr ⟨y, rfl⟩⟩) ?_ ?_ ?_ ?_
    · exact ((a.map.toContinuousMap.continuous.comp continuous_subtype_val).subtype_mk _).sumElim
        (b.map.toContinuousMap.continuous.subtype_mk _)
    · exact (B.family.disjointUnion C).proj.toContinuousMap.continuous.comp continuous_subtype_val
    · refine (congrArg IsProperMap (funext ?_)).mpr (isProperMap_sumElim B.isProperMap_core hC)
      rintro (x | y)
      exacts [congrArg (fun k : Hom B.family.total S => k x.1) a.proj_comp,
        congrArg (fun k : Hom C.total S => k y) b.proj_comp]
    · rintro ⟨_, ⟨x, hx, rfl⟩ | ⟨y, rfl⟩⟩
      exacts [⟨.inl ⟨x, hx⟩, rfl⟩, ⟨.inr y, rfl⟩]
  isThickening V₀ V₁ h₀ h₁ := by
    have h := B.family.isUnion_disjointUnion C
    rw [remainder_addClosed B, LocalHom.image_ofHom_comp, LocalHom.image_ofHom_comp]
    refine union_subset ((image_mono (B.isThickening V₀ V₁ h₀ h₁)).trans (interior_maximal ?_
      (h.left.isOpenEmbedding.isOpenMap _ isOpen_interior))) (interior_maximal ?_
        h.right.isOpenEmbedding.isOpen_range)
    · refine (image_mono interior_subset).trans ?_
      rw [image_union, image_union]
      exact union_subset_union_left _ (union_subset_union_left _ subset_union_left)
    · exact subset_union_right.trans (subset_union_left.trans subset_union_left)

theorem core_addClosed :
    (B.addClosed hC).core = (B.family.inl C).map '' B.core ∪ range (B.family.inr C).map :=
  remainder_addClosed B

/-- The bordism as a part of its disjoint union with a closed manifold. -/
def addClosedLeft : Map (.id S) B (B.addClosed hC) where
  onFamily := Quot.mk _ ⟨.ofHom (B.family.inl C).map, fun _ _ => trivial,
    (LocalHom.image_ofHom _ _).subset.trans
      (subset_union_left.trans (B.core_addClosed hC).superset)⟩
  isIsometric := ⟨_, rfl, (B.family.inl C).isIsometry⟩
  onSource := .id Y₀
  onTarget := .id Y₁
  incoming_comp := Germ.comp_id _
  outgoing_comp := Germ.comp_id _

/-- The closed manifold as a part of its disjoint union with a bordism. -/
def addClosedRight : Map (.id S) (closedBordism C hC) (B.addClosed hC) where
  onFamily := Quot.mk _ ⟨.ofHom (B.family.inr C).map, fun _ _ => trivial,
    (LocalHom.image_ofHom _ _).subset.trans ((image_subset_range _ _).trans
      (subset_union_right.trans (B.core_addClosed hC).superset))⟩
  isIsometric := ⟨_, rfl, (B.family.inr C).isIsometry⟩
  onSource := default
  onTarget := default
  incoming_comp := Subsingleton.elim _ _
  outgoing_comp := Subsingleton.elim _ _

theorem isUnion_addClosed : (B.addClosedLeft hC).IsUnion (B.addClosedRight hC) := by
  have h := B.family.isUnion_disjointUnion C
  have key {Y : LineObject S} (φ : LineObject.Map (.id S) (emptyObject S) Y) :
      LineObject.Map.IsUnion (.id Y) φ :=
    ⟨.sumElim Function.injective_id (fun x => isEmptyElim x) fun _ x => isEmptyElim x,
      fun y => ⟨.inl y, rfl⟩⟩
  refine ⟨key _, key _, .sumElim (fun x y e => ?_) (fun x y e => ?_) fun x y e => ?_, fun m => ?_⟩
  · exact Subtype.ext (h.left.isOpenEmbedding.injective (congrArg Subtype.val e))
  · exact Subtype.ext (h.right.isOpenEmbedding.injective (congrArg Subtype.val e))
  · exact disjoint_left.1 LineFamily.disjoint_range ⟨x.1, congrArg Subtype.val e⟩ ⟨y.1, rfl⟩
  · rcases (B.core_addClosed hC).subset m.2 with ⟨x, hx, e⟩ | ⟨y, e⟩
    · exact ⟨.inl ⟨x, hx⟩, Subtype.ext e⟩
    · exact ⟨.inr ⟨y, (core_closedBordism C hC).superset trivial⟩, Subtype.ext e⟩

section

variable [Subsingleton S.space] (hS : S.oddDim = 0)

include hS

theorem mem_closedSpinors_addClosed {s : (B.addClosed hC).family.total.functions ⊤} :
    s ∈ (B.addClosed hC).closedSpinors ↔ (B.family.inl C).map.pullback ⊤ s ∈ B.closedSpinors ∧
      (B.family.inr C).map.pullback ⊤ s ∈ harmonicSpinors C ⊤ := by
  have h := B.family.isUnion_disjointUnion C
  let a := (B.family.inl C).map
  let M := (B.family.disjointUnion C).total
  constructor
  · rintro ⟨hs, hs'⟩
    obtain ⟨h₁, h₂⟩ := (LineFamily.mem_harmonicSpinors_disjointUnion_iff hS).1 hs
    refine ⟨⟨h₁, fun U hU => ?_⟩, h₂⟩
    let V : Opens M.space := ⟨a '' U, h.left.isOpenEmbedding.isOpenMap _ U.2⟩
    have hV : Disjoint (V : Set M.space) (B.addClosed hC).core := by
      rw [core_addClosed, disjoint_union_right]
      exact ⟨(disjoint_image_iff h.left.isOpenEmbedding.injective).2 hU,
        LineFamily.disjoint_range.mono_left (image_subset_range _ _)⟩
    have e := (a.pullback_restrict (le_top : V ≤ ⊤) s).symm.trans
      ((congrArg (a.pullback V) (hs' V hV)).trans (map_zero _))
    have hU : U ≤ Opens.comap a.toContinuousMap V := fun x hx => ⟨x, hx, rfl⟩
    exact (B.family.total.restrict_restrict hU _ _).symm.trans
      ((congrArg (B.family.total.restrict hU) e).trans (map_zero _))
  · rintro ⟨⟨h₁, h₁'⟩, h₂⟩
    refine ⟨(LineFamily.mem_harmonicSpinors_disjointUnion_iff hS).2 ⟨h₁, h₂⟩,
      fun (U : Opens M.space) hU => ?_⟩
    have hU := disjoint_union_right.1 (hU.mono_right (B.core_addClosed hC).superset)
    have hU' : (U : Set M.space) ⊆ range a := fun x hx =>
      (h.cover.ge (mem_univ x)).resolve_right (disjoint_left.1 hU.2 hx)
    refine (h.left.bijective_pullback hU').1 ((a.pullback_restrict le_top s).trans
      (Eq.trans (h₁' (Opens.comap a.toContinuousMap U) ?_) (map_zero _).symm))
    exact disjoint_left.2 fun x hx hx' => disjoint_left.1 hU.1 hx ⟨x, hx', rfl⟩

theorem rank_closedSpinors_addClosed : Module.rank ℝ (B.addClosed hC).closedSpinors =
    Module.rank ℝ B.closedSpinors + Module.rank ℝ (harmonicSpinors C ⊤) := by
  let a := (B.family.inl C).map
  let b := (B.family.inr C).map
  let f : (B.addClosed hC).closedSpinors →ₗ[ℝ] ↥B.closedSpinors × ↥(harmonicSpinors C ⊤) :=
    { toFun := fun s => (⟨a.pullback ⊤ s.1, ((B.mem_closedSpinors_addClosed hC hS).1 s.2).1⟩,
        ⟨b.pullback ⊤ s.1, ((B.mem_closedSpinors_addClosed hC hS).1 s.2).2⟩)
      map_add' := fun s t => Prod.ext (Subtype.ext (map_add _ _ _)) (Subtype.ext (map_add _ _ _))
      map_smul' := fun r s =>
        Prod.ext (Subtype.ext (map_smul _ _ _)) (Subtype.ext (map_smul _ _ _)) }
  have hf : Function.Bijective f := by
    refine ⟨fun s t e => Subtype.ext ((LineFamily.bijective_pullback ⊤).1 (Prod.ext ?_ ?_)),
      fun t => ?_⟩
    · exact congrArg (fun p => p.1.1) e
    · exact congrArg (fun p => p.2.1) e
    · obtain ⟨s, hs⟩ := (LineFamily.bijective_pullback ⊤).2 (t.1.1, t.2.1)
      have hs₁ : a.pullback ⊤ s = t.1.1 := congrArg Prod.fst hs
      have hs₂ : b.pullback ⊤ s = t.2.1 := congrArg Prod.snd hs
      exact ⟨⟨s, (B.mem_closedSpinors_addClosed hC hS).2 ⟨hs₁ ▸ t.1.2, hs₂ ▸ t.2.2⟩⟩,
        Prod.ext (Subtype.ext hs₁) (Subtype.ext hs₂)⟩
  exact (LinearEquiv.ofBijective f hf).rank_eq.trans rank_prod'

/-- The boundary values of the harmonic spinors on the disjoint union of a bordism and a closed
manifold are those on the bordism. -/
theorem isBoundaryValue_addClosed_iff {a₁ : Y₁.core.functions ⊤} {a₀ : Y₀.core.functions ⊤} :
    (∃ U : Opens _, (B.addClosed hC).core ⊆ U ∧ ∃ s ∈ harmonicSpinors (B.addClosed hC).family U,
      ((B.addClosed hC).outgoing.comp Y₁.inclGerm).IsPullback s a₁ ∧
        ((B.addClosed hC).incoming.comp Y₀.inclGerm).IsPullback s a₀) ↔
    ∃ U : Opens _, B.core ⊆ U ∧ ∃ s ∈ harmonicSpinors B.family U,
      (B.outgoing.comp Y₁.inclGerm).IsPullback s a₁ ∧
        (B.incoming.comp Y₀.inclGerm).IsPullback s a₀ := by
  have h := B.family.isUnion_disjointUnion C
  let a := B.family.inl C
  let φ := (B.addClosedLeft hC).onFamily
  have e₁ : (B.addClosed hC).outgoing.comp Y₁.inclGerm = φ.comp (B.outgoing.comp Y₁.inclGerm) :=
    Germ.comp_assoc φ B.outgoing Y₁.inclGerm
  have e₀ : (B.addClosed hC).incoming.comp Y₀.inclGerm = φ.comp (B.incoming.comp Y₀.inclGerm) :=
    Germ.comp_assoc φ B.incoming Y₀.inclGerm
  constructor
  · rintro ⟨U, hU, s, hs, h₁, h₀⟩
    rw [e₁] at h₁
    rw [e₀] at h₀
    refine ⟨Opens.comap a.map.toContinuousMap U, fun x hx => hU ?_, a.map.pullback U s,
      a.pullback_mem_harmonicSpinors hS hs, Germ.isPullback_ofHom_comp_iff.1 h₁,
        Germ.isPullback_ofHom_comp_iff.1 h₀⟩
    exact (B.core_addClosed hC).superset (.inl ⟨x, hx, rfl⟩)
  · rintro ⟨U, hU, s, hs, h₁, h₀⟩
    let V : Opens (B.family.disjointUnion C).total.space :=
      ⟨a.map '' U ∪ range (B.family.inr C).map,
        (h.left.isOpenEmbedding.isOpenMap _ U.2).union h.right.isOpenEmbedding.isOpen_range⟩
    have hV : Opens.comap a.map.toContinuousMap V ≤ U := by
      rintro x (⟨y, hy, e⟩ | ⟨y, e⟩)
      · exact h.left.isOpenEmbedding.injective e ▸ hy
      · exact (disjoint_left.1 LineFamily.disjoint_range ⟨x, rfl⟩ ⟨y, e⟩).elim
    have hBV : B.core ⊆ Opens.comap a.map.toContinuousMap V := fun x hx => .inl ⟨x, hU hx, rfl⟩
    obtain ⟨t, ht⟩ := (LineFamily.bijective_pullback V).2 (B.family.total.restrict hV s, 0)
    have ht₁ : a.map.pullback V t = B.family.total.restrict hV s := congrArg Prod.fst ht
    have ht₂ : (B.family.inr C).map.pullback V t = 0 := congrArg Prod.snd ht
    refine ⟨V, (B.core_addClosed hC).subset.trans (union_subset_union_left _ (image_mono hU)), t,
      (LineFamily.mem_harmonicSpinors_disjointUnion_iff hS).2 ⟨ht₁ ▸ ?_, ht₂ ▸ zero_mem _⟩, ?_, ?_⟩
    · refine mem_harmonicSpinors_of_exists hS fun x hx => ?_
      obtain ⟨c, hc, hxc⟩ := B.family.exists_chart x
      obtain ⟨r, hr⟩ := exists_isMultipleAt hS hs hc hxc (hV hx)
      exact ⟨c, hc, hxc, r, (isMultipleAt_restrict_iff hV hx).2 hr⟩
    · rw [e₁]
      exact Germ.isPullback_ofHom_comp_iff.2 (ht₁ ▸ h₁.restrict hV hBV)
    · rw [e₀]
      exact Germ.isPullback_ofHom_comp_iff.2 (ht₁ ▸ h₀.restrict hV hBV)

end

end LineBordism

end Supermanifold

end
