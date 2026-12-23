/-
The functors of a system of fields.
-/
import Canon.Lemmas.StatementNotions.PLFields.FieldFunctors.Compatible
import Canon.Lemmas.StatementNotions.PLFields.Operations
import Canon.Lemmas.StatementNotions.PLFields.PLPart

/-!
# The functors of a system of fields

The pull-back relation of a system of fields gives functors, boundary values, disjoint unions,
gluings and product fields as in the usual description.  Along the maps of this description the
system and its functors have the same pull-backs.

## Main definitions

* `PLBlob.SystemOfFields.fieldMaps S`: the functors of the system `S` and the maps between them.
* `PLBlob.IsFieldMap f`: the maps along which fields are pulled back in the source.

## Main results

* `PLBlob.SystemOfFields.restricts_fieldMaps_iff`: along these maps the pull-backs of `S` are those
  of its functors.
* `PLBlob.SystemOfFields.isCollarImage_fieldMaps_iff`,
  `PLBlob.SystemOfFields.extendedIsotopic_fieldMaps_iff`: so are the collar maps and the extended
  isotopies.
-/

open CategoryTheory Set
open scoped Manifold

noncomputable section

namespace PLBlob

/-- The maps along which fields are pulled back in the source: homeomorphisms, boundaries, summands
of disjoint unions, gluings and pinched products.

See more: morrison-walker-blob-complex p.14 ; morrison-walker-blob-complex p.15 ; morrison-walker-blob-complex p.52 -/
inductive IsFieldMap : ∀ {k l : ℕ} {Z : Manifold l} {X : Manifold k}, (Z → X) → Prop
  | homeo {k : ℕ} {X Y : Manifold k} (e : X.Homeo Y) : IsFieldMap e
  | incl {k : ℕ} (X : Manifold (k + 1)) : IsFieldMap X.incl
  | summand {k : ℕ} {X Y Z : Manifold k} {i : X → Z} {j : Y → Z} (h : Manifold.IsSum i j) :
      IsFieldMap i
  | glue {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W) : IsFieldMap g.proj
  | product {k l : ℕ} {Y : Manifold k} {E : Manifold l} {π : E → Y} (hπ : IsProduct π) :
      IsFieldMap π

namespace SystemOfFields

variable {n k l : ℕ} (S : SystemOfFields n)

/-- The sets of fields of the system `S` and the maps between them. -/
def fieldMaps : FieldMaps where
  fields k := {
    obj := S.Field
    map e := ↾S.map e
    map_id X := by ext x; exact S.map_refl x
    map_comp e e' := by ext x; exact S.map_trans e e' x }
  boundary k := { app X := ↾S.bd, naturality X Y e := by ext x; exact S.bd_map e x }
  sum := S.sumEquiv
  glue g x := ⟨∃ w, S.Restricts g.proj w x, Exists.choose⟩
  product {_ _ _ _ π} _ y := ⟨∃ x, S.Restricts π y x, Exists.choose⟩

theorem mem_glue_fieldMaps_iff {X W : Manifold (k + 1)} (g : Gluing X W) {w : S.Field W}
    {x : S.Field X} : w ∈ S.fieldMaps.glue g x ↔ S.Restricts g.proj w x :=
  ⟨fun ⟨h, hw⟩ => hw ▸ h.choose_spec, fun h => ⟨⟨w, h⟩, S.eq_of_restricts_surjective
    g.proj_surjective (Exists.choose_spec (p := fun w => S.Restricts g.proj w x) ⟨w, h⟩) h⟩⟩

theorem mem_product_fieldMaps_iff {Y : Manifold k} {E : Manifold l} {π : E → Y} (hπ : IsProduct π)
    {y : S.Field Y} {x : S.Field E} : x ∈ S.fieldMaps.product hπ y ↔ S.Restricts π y x :=
  ⟨fun ⟨h, hx⟩ => hx ▸ h.choose_spec, fun h => ⟨⟨x, h⟩, S.restricts_unique
    (Exists.choose_spec (p := fun x => S.Restricts π y x) ⟨x, h⟩) h⟩⟩

/-- The maps between the fields of `S` only give pull-backs that `S` has. -/
theorem restricts_of_fieldMaps {Z : Manifold l} {X : Manifold k} {f : Z → X}
    {x : S.fieldMaps.Field X} {z : S.fieldMaps.Field Z} (h : S.fieldMaps.Restricts f x z) :
    S.Restricts f x z := by
  induction h with
  | map e x => exact S.restricts_map e x
  | boundary x => exact S.restricts_bd x
  | left h z => exact S.restricts_left h z
  | right h z => exact S.restricts_right h z
  | glue g h => exact (S.mem_glue_fieldMaps_iff g).1 h
  | product hπ h => exact (S.mem_product_fieldMaps_iff hπ).1 h
  | comp _ _ h h' => exact S.restricts_comp h h'
  | of_comp hg _ _ h h' => exact S.restricts_of_comp hg h h'
  | of_sum h _ _ _ _ hx hy hx' hy' => exact S.restricts_sum h hx hy hx' hy'
  | of_glue g _ _ h h' => exact S.restricts_glue g h h'
  | of_range hf hr _ _ _ h h' h'' => exact S.restricts_of_range_eq hf hr h h' h''

/-- Along the maps of the source, the pull-backs of `S` are those of its functors. -/
theorem restricts_fieldMaps_iff {Z : Manifold l} {X : Manifold k} {f : Z → X} (hf : IsFieldMap f)
    {x : S.Field X} {z : S.Field Z} :
    S.fieldMaps.Restricts f x z ↔ S.Restricts f x z := by
  refine ⟨S.restricts_of_fieldMaps, fun h => ?_⟩
  cases hf with
  | homeo e => exact S.restricts_homeo_iff.1 h ▸ .map (F := S.fieldMaps) e z
  | incl => exact S.restricts_incl_iff.1 h ▸ .boundary (F := S.fieldMaps) x
  | summand hs =>
    exact S.restricts_unique (S.restricts_left hs x) h ▸ .left (F := S.fieldMaps) hs x
  | glue g => exact .glue (F := S.fieldMaps) g ((S.mem_glue_fieldMaps_iff g).2 h)
  | product hπ => exact .product (F := S.fieldMaps) hπ ((S.mem_product_fieldMaps_iff hπ).2 h)

/-- The collar maps are the same for `S` and for its functors. -/
theorem isCollarImage_fieldMaps_iff {M : Manifold (k + 1)} {x x' : S.Field M} :
    S.fieldMaps.IsCollarImage x x' ↔ IsCollarImage S x x' := by
  constructor
  · rintro ⟨C, y, e, hy, he, hx⟩
    have h := S.restricts_sumEquiv_symm C.isSum (x, e)
    have hg := (S.mem_glue_fieldMaps_iff C.glue).1 hx
    exact ⟨C, y, e, S.restricts_of_fieldMaps hy, (S.mem_product_fieldMaps_iff _).1 he,
      S.restricts_comp hg h.1, S.restricts_comp hg h.2⟩
  · rintro ⟨C, y, e, hy, he, hl, hr⟩
    have h := S.restricts_sumEquiv_symm C.isSum (x, e)
    have hg := S.restricts_sum C.isSum h.1 h.2 hl hr
    refine ⟨C, y, e, ?_, (S.mem_product_fieldMaps_iff _).2 he, (S.mem_glue_fieldMaps_iff _).2 hg⟩
    let F := S.fieldMaps
    obtain ⟨s, hs, hsr⟩ := PLTopology.exists_lift C.isSum.isPL_right C.isSum.injective_right
      (C.sum.isPL_incl.comp C.glue.isPL_snd) fun p => (C.exists_inr_eq p).imp fun _ h => h.1
    have hsp : C.proj ∘ s = id := funext fun p => by
      obtain ⟨q, hq, hqp⟩ := C.exists_inr_eq p
      rw [Function.comp_apply, C.isSum.injective_right ((hsr p).trans hq.symm), hqp, id]
    have hx : F.Restricts C.glue.proj x' ((F.sum C.isSum).symm (x, e)) :=
      .glue _ ((S.mem_glue_fieldMaps_iff _).2 hg)
    have hp : (C.glue.proj ∘ C.inr) ∘ s = (C.glue.proj ∘ C.inl) ∘ M.incl ∘ C.base :=
      funext fun p => by
        simp only [Function.comp_apply, C.inl_base, hsr]
        exact (C.glue.proj_eq_iff _ _).2 (.inr ⟨p, .inr ⟨rfl, rfl⟩⟩)
    have hl : F.Restricts C.inl ((F.sum C.isSum).symm (x, e)) x := by
      simpa using FieldMaps.Restricts.left (F := F) C.isSum ((F.sum C.isSum).symm (x, e))
    have hr : F.Restricts C.inr ((F.sum C.isSum).symm (x, e)) e := by
      simpa using FieldMaps.Restricts.right (F := F) C.isSum ((F.sum C.isSum).symm (x, e))
    exact .of_comp (M.isPL_incl.comp C.isPL_base) (hx.comp hl) (hp ▸ (hx.comp hr).comp
      (.of_comp hs (.product _ ((S.mem_product_fieldMaps_iff C.isProduct_proj).2 he))
        (hsp ▸ F.restricts_id y)))

/-- Extended isotopy is the same for `S` and for its functors. -/
theorem extendedIsotopic_fieldMaps_iff {M : Manifold (k + 1)} {x x' : S.Field M} :
    S.fieldMaps.ExtendedIsotopic x x' ↔ ExtendedIsotopic S x x' := by
  have h (u u' : S.Field M) : (∃ e : M.Homeo M, IsIsotopicToId e ∧ S.map e u = u') ∨
      S.fieldMaps.IsCollarImage u u' ↔
        (∃ e : M.Homeo M, IsIsotopicToId e ∧ S.Restricts e u' u) ∨ IsCollarImage S u u' := by
    simp only [restricts_homeo_iff, isCollarImage_fieldMaps_iff]
  exact ⟨Relation.EqvGen.mono (fun u u' => (h u u').1) x x',
    Relation.EqvGen.mono (fun u u' => (h u u').2) x x'⟩

end SystemOfFields

end PLBlob

end
