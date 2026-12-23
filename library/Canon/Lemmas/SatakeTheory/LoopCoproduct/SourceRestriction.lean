/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.DimensionParts
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyPairChart
import Canon.Lemmas.SatakeTheory.LoopCoproduct.ClosedPart

/-!
# Restriction to a fibre of a family with source charts

Let a closed subset of `G × S` have source charts over a cover, so that it is a product with the
parameter locally. The constant complex on it has then the classes of its fibre at any rational
point of the parameter, when inverse image along the projections `X × S ⟶ X` is fully faithful.

## Main definitions

* `SatakeTheory.LoopCoproduct.restrictChart`: source charts over smaller opens.

## Main results

* `SatakeTheory.LoopCoproduct.bijective_star_map_of_sourceCharts`
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace
  ClassicalLanglands.ProperComparison LanglandsSatake

noncomputable section

namespace SatakeTheory.LoopCoproduct

variable {k : Type u} [Field k] {G X Y S : SmoothVariety k}
  {q : prodVariety G S ⟶ prodVariety Y S} {e : prodVariety X S ⟶ prodVariety Y S}
  [IsClosedImmersion (toSchemeHom e)]

/-- The opens of a family respect inclusions. -/
theorem familyOpen_mono {U V : X.obj.left.Opens} (h : U ≤ V) :
    familyOpen q e (prodVarietyFst X S) U ≤ familyOpen q e (prodVarietyFst X S) V := fun _ ht =>
  (mem_familyOpen _ _ _).2 fun b hb => h ((mem_familyOpen _ _ _).1 ht b hb)

/-- The opens of a family respect intersections. -/
theorem familyOpen_inf (U V : X.obj.left.Opens) :
    familyOpen q e (prodVarietyFst X S) (U ⊓ V) =
      familyOpen q e (prodVarietyFst X S) U ⊓ familyOpen q e (prodVarietyFst X S) V :=
  le_antisymm (le_inf (familyOpen_mono inf_le_left) (familyOpen_mono inf_le_right)) fun _ ht =>
    (mem_familyOpen _ _ _).2 fun b hb =>
      ⟨(mem_familyOpen _ _ _).1 ht.1 b hb, (mem_familyOpen _ _ _).1 ht.2 b hb⟩

variable {D : (prodVariety G S).obj.left.Opens} {off U : X.obj.left.Opens}

/-- A point of a chart is over a smaller open when its point of `X` is in it. -/
theorem mem_familyOpen_chart (F : SourceChart q e D off U) (U' : X.obj.left.Opens)
    (z : (prodVariety F.source S).obj.left) :
    toSchemeHom (F.γ ≫ openInclusion _ _) z ∈ familyOpen q e (prodVarietyFst X S) U' ↔
      toSchemeHom (prodVarietyFst F.source S ≫ F.point₀) z ∈ U' := by
  have h : toSchemeHom q (toSchemeHom (F.γ ≫ openInclusion _ _) z) =
      toSchemeHom e (toSchemeHom (prodVarietyMap F.point₀ S) z) :=
    congrArg (fun f => toSchemeHom f z) ((Category.assoc _ _ _).trans F.γ_comp)
  have h' : toSchemeHom (prodVarietyFst X S) (toSchemeHom (prodVarietyMap F.point₀ S) z) =
      toSchemeHom (prodVarietyFst F.source S ≫ F.point₀) z :=
    congrArg (fun f => toSchemeHom f z) (ObjectProperty.hom_ext _ (prod.map_fst _ _) :
      prodVarietyMap F.point₀ S ≫ prodVarietyFst X S = prodVarietyFst F.source S ≫ F.point₀)
  rw [mem_familyOpen, h, ← h']
  exact ⟨fun H => H _ rfl, fun H b hb => (toSchemeHom e).isClosedEmbedding.injective hb ▸ H⟩

/-- **A source chart over a smaller open.** -/
def restrictChart (F : SourceChart q e D off U) {U' : X.obj.left.Opens} (h : U' ≤ U) :
    SourceChart q e D off U' :=
  let V : F.source.obj.left.Opens := toSchemeHom F.point₀ ⁻¹ᵁ U'
  let m : prodVariety (restrictOpen F.source V) S ⟶ prodVariety F.source S :=
    prodVarietyMap (openInclusion F.source V) S
  let f := F.γ ≫ openInclusion (prodVariety G S) _
  have hm : m ≫ prodVarietyFst F.source S = prodVarietyFst _ S ≫ openInclusion F.source V :=
    ObjectProperty.hom_ext _ (prod.map_fst _ _)
  have hrange : ∀ z, z ∈ Set.range (toSchemeHom m) ↔
      toSchemeHom f z ∈ familyOpen q e (prodVarietyFst X S) U' := fun z =>
    ((Set.ext_iff.1 (range_prodVarietyMap _ S) z).trans (Set.ext_iff.1 V.range_ι _)).trans
      (mem_familyOpen_chart F U' z).symm
  have hU : Set.range (toSchemeHom (m ≫ f)) ⊆
      (familyOpen q e (prodVarietyFst X S) U' : Set (prodVariety G S).obj.left) := by
    rintro _ ⟨z, rfl⟩
    exact (hrange _).1 ⟨z, rfl⟩
  have hγ := F.isClosedImmersion_γ
  have himm : IsImmersion (toSchemeHom (m ≫ f)) := by
    have : IsOpenImmersion (toSchemeHom m) := isOpenImmersion_prodVarietyMap _ S
    exact inferInstanceAs (IsImmersion (toSchemeHom m ≫ toSchemeHom F.γ ≫
      toSchemeHom (openInclusion (prodVariety G S) _)))
  { source := restrictOpen F.source V
    γ := openLift (m ≫ f) _ hU
    isClosedImmersion_γ := isClosedImmersion_openLift _ _ _ fun t ht => by
      obtain ⟨z, rfl⟩ := closure_range_inter_subset _ F.γ
        ⟨closure_mono (Set.range_comp_subset_range (toSchemeHom m) (toSchemeHom f)) ht.1,
          familyOpen_mono h ht.2⟩
      obtain ⟨y, rfl⟩ := (hrange z).2 ht.2
      exact ⟨y, rfl⟩
    point₀ := openInclusion F.source V ≫ F.point₀
    γ_comp := by
      rw [openLift_comp_assoc, Category.assoc, Category.assoc, F.γ_comp, ← Category.assoc]
      exact congrArg (· ≫ e) (ObjectProperty.hom_ext _ (prod.map_comp_id _ _).symm)
    mem_off := fun x hx => by
      rw [openLift_comp] at hx
      have := F.mem_off (x ≫ m) (by rwa [Category.assoc])
      rwa [Category.assoc, reassoc_of% hm] at this
    cover := fun o ho => by
      rw [openLift_comp]
      refine (F.cover o (familyOpen_mono h ho)).imp_right ?_
      rintro ⟨z, rfl⟩
      obtain ⟨y, rfl⟩ := (hrange z).2 ho
      exact ⟨y, rfl⟩ }

section Operations

variable {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)]
  (O : Operations H)

/-- **Restriction to a fibre.** Let the closed complement of `D` have source charts over a cover of
the support. The constant complex on it has the classes of its restriction to the fibre at any
rational point `s` of the parameter. -/
theorem bijective_star_map_of_sourceCharts [IsAlgClosed k]
    (hq : q ≫ prodVarietySnd _ _ = prodVarietySnd _ _)
    (he : e ≫ prodVarietySnd _ _ = prodVarietySnd _ _)
    (hoff : ∀ (x : point ⟶ prodVariety G S) (b : (prodVariety X S).obj.left),
      toSchemeHom e b = toSchemeHom q (pointImage x) → toSchemeHom (prodVarietyFst X S) b ∈ off →
        pointImage x ∈ D)
    (U₀ : X.obj.left.Opens)
    (hsupp : ∀ o, o ∈ familyOpen q e (prodVarietyFst X S) U₀ → o ∈ D) {κ : Type*} [Finite κ]
    (U : κ → X.obj.left.Opens) (hcover : ∀ v, v ∈ U₀ ∨ ∃ i, v ∈ U i)
    (F : ∀ i, SourceChart q e D off (U i))
    (hff : ∀ V : SmoothVariety k, Nonempty (O.star (prodVarietyFst V S)).FullyFaithful)
    {s : point ⟶ S} (i : G ⟶ prodVariety G S) (hi₁ : i ≫ prodVarietyFst G S = 𝟙 G)
    (hi₂ : i ≫ prodVarietySnd G S = toPoint G ≫ s) {B : H point} {K : H (prodVariety G S)}
    {t : (O.star (toPoint (prodVariety G S))).obj B ⟶ K} (ht : IsClosedPart O D t)
    {M : H (prodVariety G S)} (hM : (O.star (toPoint (prodVariety G S))).essImage M) :
    Function.Bijective fun f : M ⟶ K => (O.star i).map f := by
  have : IsClosedImmersion (toSchemeHom i) := isClosedImmersion_of_comp_eq_id hi₁
  have hext : ∀ {W : SmoothVariety k} {a b : W ⟶ prodVariety G S},
      a ≫ prodVarietyFst G S = b ≫ prodVarietyFst G S →
      a ≫ prodVarietySnd G S = b ≫ prodVarietySnd G S → a = b := fun h₁ h₂ =>
    ObjectProperty.hom_ext _ (Limits.prod.hom_ext (congrArg (·.hom) h₁) (congrArg (·.hom) h₂))
  let fam := fun U' : X.obj.left.Opens => familyOpen q e (prodVarietyFst X S) U'
  refine bijective_star_map_of_cover O i K (fun o : Option κ => fam (o.elim U₀ U)) (fun p => ?_)
    {W | ∃ U', (U' ≤ U₀ ∨ ∃ i, U' ≤ U i) ∧ fam U' = W} ?_ (fun o => ?_) ?_ hM
  · exact (mem_familyOpen_or_exists hcover p).elim
      (fun h => ⟨none, h⟩) fun ⟨i, h⟩ => ⟨some i, h⟩
  · rintro _ ⟨U₁, h₁, rfl⟩ _ ⟨U₂, -, rfl⟩
    exact ⟨U₁ ⊓ U₂, h₁.imp inf_le_of_left_le fun ⟨i, h⟩ => ⟨i, inf_le_of_left_le h⟩,
      familyOpen_inf U₁ U₂⟩
  · cases o with
    | none => exact ⟨U₀, Or.inl le_rfl, rfl⟩
    | some i => exact ⟨U i, Or.inr ⟨i, le_rfl⟩, rfl⟩
  rintro _ ⟨U', hU', rfl⟩
  rcases hU' with h | ⟨i₀, h⟩
  · exact Or.inl (O.vanishesOn_mono (fun o ho => hsupp o (familyOpen_mono h ho)) ht.vanishesOn)
  let C := restrictChart (F i₀) h
  have hC := C.isClosedImmersion_γ
  let j := openInclusion (prodVariety G S) (fam U')
  let V₀ : C.source.obj.left.Opens := toSchemeHom C.point₀ ⁻¹ᵁ off
  have hsnd : C.γ ≫ j ≫ prodVarietySnd G S = prodVarietySnd C.source S := by
    rw [← hq, ← Category.assoc, ← Category.assoc, Category.assoc C.γ, C.γ_comp, Category.assoc, he]
    exact ObjectProperty.hom_ext _ ((prod.map_snd _ _).trans (Category.comp_id _))
  let σ := pointSlice C.source s
  obtain ⟨Z, z, hz⟩ := exists_isClosedPart O V₀ ((O.star (toPoint C.source)).obj B)
  refine Or.inr ⟨_, _, C.γ, prodVarietyFst C.source S, σ, σ ≫ C.γ ≫ j ≫ prodVarietyFst G S, Z, hC,
    pointSlice_fst _ s, hext ?_ ?_, fun y x hx => ⟨_, comp_pointSlice_of_comp_snd _ s y ?_⟩, hff _,
    ht.nonempty_pull_iso_push C.γ (fun x => ?_) _ (fun y => ⟨fun hy => ?_, fun hy => ?_⟩) hz⟩
  · simp only [Category.assoc, hi₁, Category.comp_id, j]
  · simp only [Category.assoc, hi₂]
    rw [hsnd, pointSlice_snd]
    simp only [← Category.assoc]
    exact congrArg (· ≫ s) (hom_ext_point _ _)
  · rw [← hsnd, ← Category.assoc C.γ, ← Category.assoc, ← hx, Category.assoc, hi₂,
      ← Category.assoc, hom_ext_point (x ≫ toPoint G) (𝟙 point), Category.id_comp]
  · refine (C.cover (pointImage (x ≫ j)) (toSchemeHom x default).2).imp_right ?_
    rintro ⟨z, hz⟩
    exact ⟨z, Subtype.ext hz⟩
  · exact C.mem_off y hy
  · refine hoff _ (toSchemeHom (prodVarietyMap C.point₀ S) (pointImage y)) ?_ ?_
    · exact (congrArg (fun f => toSchemeHom f (pointImage y)) C.γ_comp).symm
    · exact (congrArg (fun f => toSchemeHom f (pointImage y)) (ObjectProperty.hom_ext _
        (prod.map_fst _ _) : prodVarietyMap C.point₀ S ≫ prodVarietyFst X S =
          prodVarietyFst C.source S ≫ C.point₀)) ▸ hy

end Operations

end SatakeTheory.LoopCoproduct

end
