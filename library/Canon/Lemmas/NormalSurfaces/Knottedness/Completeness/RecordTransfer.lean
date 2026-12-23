/-
Groups of cells carried into a larger complex.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.LeafGroup

/-!
# Carrying groups along part maps

A part map carries a group of cells with its outer chain to a group of the larger complex. With
the chain unglued the two groups are the same complex, so the image of a cap is a cap. Hence a
group that may be collapsed without any product part is carried to one that may be collapsed with
any product part.

## Main definitions

* `PatternedComplex.CapRecord.mapDarts`: the image of a group.

## Main results

* `PatternedComplex.IsPartMap.isCollapsible_mapDarts`, `IsPartMap.mapDarts_out_mem`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles Finset

variable {X U : PatternedComplex}

/-- The image of a group under a map of darts. -/
def CapRecord.mapDarts (r : X.CapRecord) (f : Fin X.size → Fin U.size) : U.CapRecord :=
  ⟨r.node.image f, r.out.map f, r.lakes⟩

namespace IsPartMap

variable {f : Fin X.size → Fin U.size} (h : IsPartMap f)
include h

/-- The regions of a chain go to those of its image. -/
theorem chainDarts_map (out : List (Fin X.size)) :
    U.chainDarts (out.map f) = (X.chainDarts out).image f := by
  have hl : ((out.map f).flatMap fun o =>
      [o, U.next o, U.next (U.next o), U.next (U.next (U.next o))]) =
      (out.flatMap fun o =>
        [o, X.next o, X.next (X.next o), X.next (X.next (X.next o))]).map f := by
    simp [List.flatMap_map, List.map_flatMap, h.next, -next_apply]
  have hm : ∀ l : List (Fin X.size), (l.map f).toFinset = l.toFinset.image f := fun l => by
    ext; simp
  have hg : (fun x => f (X.glue x)) = fun x => U.glue (f x) := funext fun x => (h.glue x).symm
  rw [chainDarts, chainDarts, hl, hm, image_union, image_image, image_image]
  exact congrArg _ (congrArg (Finset.image · _) hg.symm)

/-- The image of an ungluable set may be unglued. -/
theorem isUngluable_image {W : Finset (Fin X.size)} (hW : X.IsUngluable W) :
    U.IsUngluable (W.image f) := by
  constructor <;> intro d hd <;> obtain ⟨x, hx, rfl⟩ := mem_image.1 hd
  · rw [h.kind, hW.kind x hx]
  · rw [h.next]
    exact mem_image_of_mem f (hW.next_mem x hx)
  · rw [h.glue]
    exact mem_image_of_mem f (hW.glue_mem x hx)

/-- The map is one between the complexes with a set and its image unglued. -/
theorem unglue {W : Finset (Fin X.size)} (hW : X.IsUngluable W) :
    IsPartMap (X := X.unglue hW) (U := U.unglue (h.isUngluable_image hW)) f := by
  have hmem : ∀ x, f x ∈ W.image f ↔ x ∈ W := fun x => h.injective.mem_finset_image
  have hkg : ∀ x, (h.isUngluable_image hW).keptGlue (f x) = f (hW.keptGlue x) := fun x => by
    simp only [IsUngluable.keptGlue_apply, hmem, h.glue]
    exact (apply_ite f _ _ _).symm
  have hfwd : ∀ {d x}, circleSetoid X.flip hW.keptGlue d x →
      circleSetoid U.flip (h.isUngluable_image hW).keptGlue (f d) (f x) := fun {d x} e =>
    circleSetoid_le (r := Setoid.comap f (circleSetoid U.flip (h.isUngluable_image hW).keptGlue))
      (fun x => show circleSetoid U.flip _ (f x) (f (X.flip x)) from
        h.flip x ▸ circleSetoid_left _ _ _)
      (fun x => show circleSetoid U.flip _ (f x) (f (hW.keptGlue x)) from
        hkg x ▸ circleSetoid_right _ _ _) e
  have hback : ∀ {d z}, circleSetoid U.flip (h.isUngluable_image hW).keptGlue (f d) z →
      ∃ x, f x = z ∧ circleSetoid X.flip hW.keptGlue d x := by
    intro d z e
    let S : Fin U.size → Prop := fun z => ∃ x, f x = z ∧ circleSetoid X.flip hW.keptGlue d x
    have hflip : ∀ z, S z → S (U.flip z) := by
      rintro _ ⟨x, rfl, hx⟩
      exact ⟨_, (h.flip x).symm, Setoid.trans' _ hx (circleSetoid_left _ _ x)⟩
    have hglue : ∀ z, S z → S ((h.isUngluable_image hW).keptGlue z) := by
      rintro _ ⟨x, rfl, hx⟩
      exact ⟨_, (hkg x).symm, Setoid.trans' _ hx (circleSetoid_right _ _ x)⟩
    exact Eq.mp (show S (f d) = S z from circleSetoid_le (r := Setoid.ker S)
      (fun z => propext ⟨hflip z, fun hz => U.flip_flip z ▸ hflip _ hz⟩)
      (fun z => propext ⟨hglue z, fun hz =>
        (h.isUngluable_image hW).keptGlue_keptGlue z ▸ hglue _ hz⟩) e)
      ⟨d, rfl, Setoid.refl' _ d⟩
  refine ⟨h.injective, h.rot, h.flip, hkg, fun x => ?_, fun x => ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ y : Fin X.size, y = x := ⟨x, rfl⟩
    show U.unglueKind (W.image f) (f x) = X.unglueKind W x
    by_cases hx : x ∈ W
    · rw [unglueKind, unglueKind, if_pos ((hmem x).2 hx), if_pos hx]
    · rw [unglueKind, unglueKind, if_neg (fun e => hx ((hmem x).1 e)), if_neg hx, h.kind]
  · obtain ⟨x, rfl⟩ : ∃ y : Fin X.size, y = x := ⟨x, rfl⟩
    refine Bool.eq_iff_iff.2 ?_
    show (U.unglue (h.isUngluable_image hW)).mark (f x) = true ↔ (X.unglue hW).mark x = true
    rw [mark_unglue, mark_unglue, IsUngluable.IsUnglueMarked, IsUngluable.IsUnglueMarked, h.mark]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨a, b, ha, hb, haW, hbW, hk⟩
      obtain ⟨a', rfl, ha'⟩ := hback ha
      obtain ⟨b', rfl, hb'⟩ := hback hb
      exact ⟨a', b', ha', hb', (hmem a').1 haW, fun e => hbW ((hmem b').2 e), (h.kind b') ▸ hk⟩
    · rintro ⟨a, b, ha, hb, haW, hbW, hk⟩
      exact ⟨f a, f b, hfwd ha, hfwd hb, (hmem a).2 haW, fun e => hbW ((hmem b).1 e),
        (h.kind b).trans hk⟩

/-- The image of a chain is in the image of its group. -/
theorem mapDarts_out_mem {r : X.CapRecord}
    (hr : ∀ o ∈ r.out, o ∈ r.node ∧ X.glue o ∉ r.node) :
    ∀ o ∈ (r.mapDarts f).out, o ∈ (r.mapDarts f).node ∧ U.glue o ∉ (r.mapDarts f).node := by
  refine List.forall_mem_map.2 fun o ho => ⟨mem_image_of_mem f (hr o ho).1, ?_⟩
  show U.glue (f o) ∉ r.node.image f
  rw [h.glue, h.injective.mem_finset_image]
  exact (hr o ho).2

/-- **A group that may be collapsed without a product part is carried to one that may be collapsed
with any.** -/
theorem isCollapsible_mapDarts {r : X.CapRecord} (hr : X.IsCollapsible ∅ r)
    (V : Finset (Fin U.size)) : U.IsCollapsible V (r.mapDarts f) := by
  classical
  obtain ⟨hQ, D, out, hD, hout, hcap⟩ := hr
  have hcap : ((X.unglue hQ).plated D).IsCap out r.lakes := by
    refine hcap.resolve_right ?_
    rintro ⟨-, hall, hchain, -⟩
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hchain.ne_nil
    have hverts : D.verticals ∅ (X.productDarts ∅) = ∅ := eq_empty_of_forall_notMem fun v hv => by
      obtain ⟨d, rfl⟩ := hD.exists_old v
      exact notMem_empty _ ((D.mem_verticals_old _ _ d).1 hv)
    suffices key : ∀ S : Finset D.PlateDart, S = ∅ →
        u ∉ ((X.unglue hQ).plated D).productDarts (S.map D.dartNumber.toEmbedding) from
      key _ hverts (hall u)
    rintro S rfl
    simp [productDarts]
  have hf := h.unglue hQ
  have hchains : U.chainDarts (r.mapDarts f).out = (X.chainDarts r.out).image f :=
    h.chainDarts_map r.out
  suffices key : ∀ (W : Finset (Fin U.size)) (hW : U.IsUngluable W),
      IsPartMap (X := X.unglue hQ) (U := U.unglue hW) f →
      ∃ (D' : (U.unglue hW).PlateData) (out' : List _), D'.IsPlateOf (r.node.image f) [] ∧
        List.Forall₂ (fun o u => ∃ ho, u = D'.dartNumber (.old ⟨o, ho⟩)) (r.out.map f) out' ∧
        ((U.unglue hW).plated D').IsCap out' r.lakes by
    obtain ⟨D', out', h₁, h₂, h₃⟩ := key _ (hchains ▸ h.isUngluable_image hQ)
      (by
        have : ∀ W (hW : U.IsUngluable W), W = (X.chainDarts r.out).image f →
            IsPartMap (X := X.unglue hQ) (U := U.unglue hW) f := by
          rintro W hW rfl
          exact hf
        exact this _ _ hchains)
    exact ⟨_, D', out', h₁, h₂, .inl h₃⟩
  intro W hW hf
  have hclosed : ∀ d ∈ r.node,
      X.rot d ∈ r.node ∧ X.flip d ∈ r.node ∧ (X.unglue hQ).glue d ∈ r.node := fun d hd => by
    rw [← hD.kept_eq] at hd ⊢
    exact ⟨D.rot_mem d hd, D.flip_mem d hd, D.glue_mem d hd fun i => absurd i.2
      (by simp [hD.sides_eq_zero])⟩
  obtain ⟨D', hD'⟩ := exists_plateData_nil (C := U.unglue hW) (S := r.node.image f)
    (fun d hd => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hd
      exact (hf.rot x).symm ▸ mem_image_of_mem f (hclosed x hx).1)
    (fun d hd => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hd
      exact (hf.flip x).symm ▸ mem_image_of_mem f (hclosed x hx).2.1)
    fun d hd => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hd
      exact (hf.glue x).symm ▸ mem_image_of_mem f (hclosed x hx).2.2
  obtain ⟨g, hg, hgS, hgsurj, hgold⟩ := D.exists_isPartMap_nil hD
  obtain ⟨g', hg', hgS', hgsurj', hgold'⟩ := D'.exists_isPartMap_nil hD'
  have hex : ∀ u, ∃ u', g' u' = f (g u) := fun u => ⟨D'.dartNumber (.old ⟨f (g u),
    hD'.kept_eq.symm ▸ mem_image_of_mem f (hgS u)⟩), hgold' _⟩
  choose e he using hex
  have hinj : Function.Injective e := fun a b hab =>
    hg.injective (h.injective ((he a).symm.trans ((congrArg g' hab).trans (he b))))
  have hsurj : Function.Surjective e := fun u' => by
    obtain ⟨x, hx, hxu⟩ := mem_image.1 (hgS' u')
    refine ⟨D.dartNumber (.old ⟨x, hD.kept_eq.symm ▸ hx⟩), hg'.injective ?_⟩
    rw [he, hgold, hxu]
  have hrel : IsRelabelling (Equiv.ofBijective e ⟨hinj, hsurj⟩) := by
    refine ⟨fun u => hg'.injective ?_, fun u => hg'.injective ?_, fun u => hg'.injective ?_,
      fun u => ?_, fun u => ?_⟩
    · show g' (((U.unglue hW).plated D').rot (e u)) = g' (e _)
      rw [← hg'.rot, he, he, hf.rot, hg.rot]
    · show g' (((U.unglue hW).plated D').flip (e u)) = g' (e _)
      rw [← hg'.flip, he, he, hf.flip, hg.flip]
    · show g' (((U.unglue hW).plated D').glue (e u)) = g' (e _)
      rw [← hg'.glue, he, he, hf.glue, hg.glue]
    · show ((U.unglue hW).plated D').kind (e u) = _
      rw [← hg'.kind, he, hf.kind, hg.kind]
    · show ((U.unglue hW).plated D').mark (e u) = _
      rw [← hg'.mark, he, hf.mark, hg.mark]
  refine ⟨D', out.map e, hD', List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 ?_),
    hrel.isCap hcap⟩
  refine hout.imp fun o u => ?_
  rintro ⟨ho, rfl⟩
  refine ⟨hD'.kept_eq.symm ▸ mem_image_of_mem f (hD.kept_eq ▸ ho), hg'.injective ?_⟩
  rw [he, hgold, hgold']

end IsPartMap

end NormalSurfaces.Knottedness.PatternedComplex
