/-
The action of the mapping class group on the tagged arc complex.
-/
import Canon.MarkedSurface.TaggedArc.Complex
import Canon.Manifold.OrientedHomeomorphic
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lemmas.MarkedSurface.TaggedArc.Homeomorph
import Canon.Lemmas.MarkedSurface.Isotopy
import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The mapping class group and the tagged arc complex

The mapping class group of an oriented surface `S` with marked points `M` consists of the
homeomorphisms of `S` that preserve the orientation and map `M` onto itself, up to isotopy
fixing every marked point.  It acts on the tagged arcs by moving the arc and carrying the tags
along, hence on the tagged arc complex by simplicial automorphisms.

## Main definitions

* `MarkedSurface.markedHomeomorphGroup o M`: the homeomorphisms in question.
* `MarkedSurface.MappingClassGroup o M`: the mapping class group.
* `MarkedSurface.complexSymmetries K`: the automorphisms of a simplicial complex.
* `MarkedSurface.taggedArcComplexAction o M`: the action on the tagged arc complex.
-/

open Set Metric

noncomputable section

namespace MarkedSurface

section Isotopy

variable {S : Type*} [TopologicalSpace S] (M : Set S)

/-- The homeomorphisms of `S` that are isotopic to the identity by isotopies fixing every point
of `M`. -/
def isotopicToId : Subgroup (S ≃ₜ S) where
  carrier := {g | ∃ h : unitInterval → S ≃ₜ S,
    Continuous (fun x : unitInterval × S => h x.1 x.2) ∧ h 0 = Homeomorph.refl S ∧
      (∀ t, ∀ x ∈ M, h t x = x) ∧ h 1 = g}
  one_mem' := ⟨fun _ => Homeomorph.refl S, continuous_snd, rfl, fun _ _ _ => rfl, rfl⟩
  mul_mem' := by
    rintro a b ⟨h, hc, h0, hM, rfl⟩ ⟨k, kc, k0, kM, rfl⟩
    refine ⟨fun t => (k t).trans (h t), hc.comp (continuous_fst.prodMk kc), ?_, fun t x hx => ?_,
      rfl⟩
    · ext x
      simp [h0, k0]
    · simp [kM t x hx, hM t x hx]
  inv_mem' := by
    rintro a ⟨h, hc, h0, hM, rfl⟩
    refine ⟨fun t => (h 1).symm.trans (h (unitInterval.symm t)), ?_, ?_, fun t x hx => ?_, ?_⟩
    · exact hc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        ((h 1).symm.continuous.comp continuous_snd))
    · ext x
      simp
    · have h1 : (h 1).symm x = x := by
        rw [Homeomorph.symm_apply_eq]
        exact (hM 1 x hx).symm
      simp only [Homeomorph.trans_apply, h1]
      exact hM _ x hx
    · ext x
      simp [h0]

end Isotopy

/-- The automorphisms of a simplicial complex: the permutations of its vertices that carry
exactly the simplices to simplices. -/
def complexSymmetries {α : Type*} (K : AbstractSimplicialComplex α) :
    Subgroup (Equiv.Perm α) where
  carrier := {e | ∀ s : Finset α, s.map e.toEmbedding ∈ K.faces ↔ s ∈ K.faces}
  one_mem' s := by simp [Equiv.Perm.one_def]
  mul_mem' {a b} ha hb s := by
    have h : s.map (a * b).toEmbedding = (s.map b.toEmbedding).map a.toEmbedding := by
      rw [Finset.map_map]
      rfl
    rw [h, ha, hb]
  inv_mem' {a} ha s := by
    rw [← ha, Finset.map_map]
    have h : a⁻¹.toEmbedding.trans a.toEmbedding = Function.Embedding.refl α := by
      ext x
      simp
    rw [h, Finset.map_refl]

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  (o : Manifold.Orientation I S) (M : Finset S)

/-- The orientation-preserving homeomorphisms of the oriented surface `S` that map the set `M`
of marked points onto itself.
Preserving orientation is read from the local degree at interior points. -/
def markedHomeomorphGroup : Subgroup (S ≃ₜ S) where
  carrier := {g | g '' (M : Set S) = M ∧ o.HomeomorphPreserves o g}
  one_mem' := ⟨Set.image_id _, Manifold.Orientation.homeomorphPreserves_id o⟩
  mul_mem' {a b} ha hb := by
    refine ⟨?_, hb.2.trans_of_isInteriorPoint ha.2 fun x =>
      (isInteriorPoint_homeomorph_iff b x).2⟩
    change (a ∘ b) '' (M : Set S) = M
    rw [image_comp, hb.1, ha.1]
  inv_mem' {a} ha := ⟨symm_image_marked ha.1,
    ha.2.symm_of_isInteriorPoint fun y => (isInteriorPoint_homeomorph_iff a.symm y).2⟩

/-- Isotopies fixing the marked points are carried to such isotopies by conjugation with
homeomorphisms preserving the marked points. -/
instance normal_isotopicToId :
    ((isotopicToId (↑M : Set S)).subgroupOf (markedHomeomorphGroup o M)).Normal where
  conj_mem n hn g := by
    obtain ⟨h, hc, h0, hfix, h1⟩ := hn
    refine ⟨fun t => g.1.symm.trans ((h t).trans g.1), g.1.continuous.comp (hc.comp
      (continuous_fst.prodMk (g.1.symm.continuous.comp continuous_snd))), ?_, fun t x hx => ?_, ?_⟩
    · ext x
      simp [h0]
    · obtain ⟨y, hy, rfl⟩ := g.2.1.symm ▸ hx
      simp [hfix t y hy]
    · ext x
      simp [h1]

/-- The *mapping class group* `MCG(S, M)` of an oriented surface with marked points: the
orientation-preserving homeomorphisms mapping `M` onto itself, up to isotopy relative to `M`.

See more: standard textbooks
Convention: two homeomorphisms give one class when they differ by a homeomorphism isotopic to the identity through homeomorphisms fixing each marked point; the boundary need not be fixed. -/
abbrev MappingClassGroup : Type _ :=
  markedHomeomorphGroup o M ⧸ (isotopicToId (↑M : Set S)).subgroupOf (markedHomeomorphGroup o M)

variable {o M}

/-- The image of an arc under a homeomorphism preserving the marked points. -/
def Arc.map (g : markedHomeomorphGroup o M) : Arc I M → Arc I M :=
  Quot.lift (fun C => Arc.mk (g.1 '' C.1) (C.2.image g.2.1)) fun _ _ h =>
    Quot.sound (h.image_of_image_eq g.2.1)

theorem Arc.IsRepresentative.map {a : Arc I M} {C : Set S} (h : a.IsRepresentative C)
    (g : markedHomeomorphGroup o M) : (a.map g).IsRepresentative (g.1 '' C) := by
  obtain ⟨hC, rfl⟩ := h
  exact ⟨hC.image g.2.1, rfl⟩

theorem Arc.map_one (a : Arc I M) : a.map (1 : markedHomeomorphGroup o M) = a := by
  induction a using Quot.ind with
  | mk C => exact congrArg (Quot.mk _) (Subtype.ext (image_id C.1))

theorem Arc.map_mul (a : Arc I M) (g k : markedHomeomorphGroup o M) :
    a.map (g * k) = (a.map k).map g := by
  induction a using Quot.ind with
  | mk C => exact congrArg (Quot.mk _) (Subtype.ext (image_comp g.1 k.1 C.1))

theorem Arc.ends_map (a : Arc I M) (g : markedHomeomorphGroup o M) :
    (a.map g).ends = g.1 '' a.ends := by
  induction a using Quot.ind with
  | mk C =>
    change g.1 '' C.1 ∩ ↑M = g.1 '' (C.1 ∩ ↑M)
    rw [image_inter g.1.injective, g.2.1]

theorem Arc.Compatible.map {a b : Arc I M} (h : a.Compatible b)
    (g : markedHomeomorphGroup o M) : (a.map g).Compatible (b.map g) := by
  rcases h with rfl | ⟨C, C', hC, hC', hCC'⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨_, _, hC.map g, hC'.map g, ?_⟩
    rw [← image_inter g.1.injective]
    exact (image_mono hCC').trans g.2.1.subset

theorem Arc.CutsOutOncePuncturedMonogon.of_map {a : Arc I M} {g : markedHomeomorphGroup o M}
    (h : (a.map g).CutsOutOncePuncturedMonogon) : a.CutsOutOncePuncturedMonogon := by
  obtain ⟨C, hC, e, he, hb, hcard⟩ := h
  have hC' := hC.map g⁻¹
  rw [← Arc.map_mul, inv_mul_cancel, Arc.map_one] at hC'
  refine ⟨_, hC', (g⁻¹).1 ∘ e, (g⁻¹).1.isEmbedding.comp he, by rw [image_comp, hb], ?_⟩
  rw [range_comp]
  nth_rewrite 1 [← (g⁻¹).2.1]
  rw [← image_inter (g⁻¹).1.injective, ← image_diff (g⁻¹).1.injective,
    ncard_image_of_injective _ (g⁻¹).1.injective]
  exact hcard

/-- The image of a tagged arc: the arc is moved and the ends keep their tags. -/
def TaggedArc.map (g : markedHomeomorphGroup o M) (α : TaggedArc I M) : TaggedArc I M where
  arc := α.arc.map g
  notched := g.1 '' α.notched
  notched_subset := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨he, hp⟩ := α.notched_subset hx
    exact ⟨(Arc.ends_map α.arc g).symm ▸ mem_image_of_mem g.1 he,
      (isPuncture_homeomorph_iff g.2.1 x).2 hp⟩
  not_monogon h := α.not_monogon h.of_map

theorem TaggedArc.map_one (α : TaggedArc I M) : α.map (1 : markedHomeomorphGroup o M) = α :=
  TaggedArc.ext (Arc.map_one _) (image_id _)

theorem TaggedArc.map_mul (α : TaggedArc I M) (g k : markedHomeomorphGroup o M) :
    α.map (g * k) = (α.map k).map g :=
  TaggedArc.ext (Arc.map_mul _ _ _) (image_comp g.1 k.1 _)

theorem TaggedArc.Compatible.map {α β : TaggedArc I M} (h : α.Compatible β)
    (g : markedHomeomorphGroup o M) : (α.map g).Compatible (β.map g) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hinj : ∀ a b : Arc I M, a.map g = b.map g ↔ a = b := fun a b =>
    ⟨fun e => by simpa [← Arc.map_mul, Arc.map_one] using congrArg (Arc.map g⁻¹) e,
      congrArg _⟩
  refine ⟨h1.map g, fun hne p hp hp' => ?_, fun he => ?_⟩
  · change p ∈ (α.arc.map g).ends at hp
    change p ∈ (β.arc.map g).ends at hp'
    rw [Arc.ends_map] at hp hp'
    obtain ⟨x, hx, rfl⟩ := hp
    change g.1 x ∈ g.1 '' α.notched ↔ g.1 x ∈ g.1 '' β.notched
    rw [g.1.injective.mem_set_image, g.1.injective.mem_set_image]
    exact h2 (fun e => hne ((hinj _ _).2 e)) x hx (g.1.injective.mem_set_image.1 hp')
  · obtain ⟨p, hp, hpp⟩ := h3 ((hinj _ _).1 he)
    refine ⟨g.1 p, (Arc.ends_map α.arc g).symm ▸ mem_image_of_mem g.1 hp, ?_⟩
    change g.1 p ∈ g.1 '' α.notched ↔ g.1 p ∈ g.1 '' β.notched
    rwa [g.1.injective.mem_set_image, g.1.injective.mem_set_image]

/-- A homeomorphism isotopic to the identity relative to the marked points fixes every tagged
arc. -/
theorem TaggedArc.map_eq_self {g : markedHomeomorphGroup o M}
    (hg : g.1 ∈ isotopicToId (↑M : Set S)) (α : TaggedArc I M) : α.map g = α := by
  obtain ⟨h, hc, h0, hfix, h1⟩ := hg
  refine TaggedArc.ext ?_ ?_
  · change α.arc.map g = α.arc
    induction α.arc using Quot.ind with
    | mk C =>
      refine (Quot.sound ?_).symm
      exact ⟨h, hc, h0, hfix, congrArg (fun f : S ≃ₜ S => f '' C.1) h1⟩
  · change g.1 '' α.notched = α.notched
    refine (image_congr fun x hx => ?_).trans (image_id _)
    rw [← h1]
    exact hfix 1 x (α.notched_subset hx).2.1

/-- The permutation of the tagged arcs induced by a homeomorphism. -/
def taggedArcPerm : markedHomeomorphGroup o M →* Equiv.Perm (TaggedArc I M) where
  toFun g :=
    { toFun := TaggedArc.map g
      invFun := TaggedArc.map g⁻¹
      left_inv := fun α => by rw [← TaggedArc.map_mul, inv_mul_cancel, TaggedArc.map_one]
      right_inv := fun α => by rw [← TaggedArc.map_mul, mul_inv_cancel, TaggedArc.map_one] }
  map_one' := Equiv.ext TaggedArc.map_one
  map_mul' g k := Equiv.ext fun α => TaggedArc.map_mul α g k

theorem taggedArcPerm_mem (g : markedHomeomorphGroup o M) :
    taggedArcPerm g ∈ complexSymmetries (taggedArcComplex I M) := by
  intro s
  refine and_congr Finset.map_nonempty ⟨fun h α hα β hβ hne => ?_, fun h => ?_⟩
  · have := (h (Finset.mem_map_of_mem _ hα) (Finset.mem_map_of_mem _ hβ)
      fun e => hne ((taggedArcPerm g).injective e)).map g⁻¹
    change ((α.map g).map g⁻¹).Compatible ((β.map g).map g⁻¹) at this
    rwa [← TaggedArc.map_mul, ← TaggedArc.map_mul, inv_mul_cancel, TaggedArc.map_one,
      TaggedArc.map_one] at this
  · rw [Finset.coe_map]
    rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ hne
    exact (h hα hβ fun e => hne (congrArg _ e)).map g

variable (o M)

/-- The *action of the mapping class group on the tagged arc complex*: the class of a
homeomorphism `h` carries a tagged arc to the tagged arc whose underlying arc is the image of
the underlying arc under `h` and whose ends keep their tags, and so acts on the tagged arc
complex by simplicial automorphisms.

See more: fomin-shapiro-thurston-triangulated-surfaces p.43
See more: fomin-shapiro-thurston-triangulated-surfaces p.43 -/
def taggedArcComplexAction :
    MappingClassGroup o M →* complexSymmetries (taggedArcComplex I M) :=
  QuotientGroup.lift _ (taggedArcPerm.codRestrict _ taggedArcPerm_mem) fun _ hg =>
    Subtype.ext (Equiv.ext fun α => TaggedArc.map_eq_self hg α)

end MarkedSurface
