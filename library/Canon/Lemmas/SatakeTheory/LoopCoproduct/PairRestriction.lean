/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.ExactLeftAdjointHom
import Canon.Lemmas.LanglandsSatake.Fibre.SwappedBox
import Canon.Lemmas.SatakeTheory.LoopCoproduct.SliceFunctor
import Canon.Lemmas.SatakeTheory.LoopCoproduct.SourceRestriction

/-!
# Restriction to a fibre of a family times a constant factor

Let a closed subset of `G × S` have source charts over a cover and let `Z` be a closed subset of a
second variety `W`. The product with `Z` has source charts, so the constant complex on it has the
classes of its fibre at any rational point of the parameter. The order of the factors of the product
does not matter.

## Main definitions

* `SatakeTheory.LoopCoproduct.enlargeChart`: the charts of the part over a closed subset.

## Main results

* `SatakeTheory.LoopCoproduct.bijective_star_map_of_pairCharts`
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace
  ClassicalLanglands.ProperComparison LanglandsSatake

noncomputable section

namespace SatakeTheory.LoopCoproduct

variable {k : Type u} [Field k] {G X Y S W : SmoothVariety k}

section Enlarge

variable {q : prodVariety G S ⟶ prodVariety Y S} {e : prodVariety X S ⟶ prodVariety Y S}
  [IsClosedImmersion (toSchemeHom e)] {D : (prodVariety G S).obj.left.Opens}
  {off : X.obj.left.Opens} (V : X.obj.left.Opens)

/-- A source chart for the part of the closed subset over the complement of `V`. -/
def enlargeChart {U : X.obj.left.Opens} (F : SourceChart q e D off U) :
    SourceChart q e (D ⊔ familyOpen q e (prodVarietyFst X S) V) (off ⊔ V) U where
  source := F.source
  γ := F.γ
  isClosedImmersion_γ := F.isClosedImmersion_γ
  point₀ := F.point₀
  γ_comp := F.γ_comp
  mem_off x hx := hx.imp (F.mem_off x) fun h => (mem_familyOpen_chart F V _).1 h
  cover o ho := (F.cover o ho).imp_left Or.inl

/-- The support condition for the part over the complement of `V`. -/
theorem mem_sup_familyOpen
    (hoff : ∀ o, o ∈ familyOpen q e (prodVarietyFst X S) off → o ∈ D)
    (o : (prodVariety G S).obj.left) (ho : o ∈ familyOpen q e (prodVarietyFst X S) (off ⊔ V)) :
    o ∈ D ⊔ familyOpen q e (prodVarietyFst X S) V := by
  by_cases h : ∃ b, toSchemeHom e b = toSchemeHom q o
  · obtain ⟨b, hb⟩ := h
    have hinj : ∀ b', toSchemeHom e b' = toSchemeHom q o → b' = b := fun b' hb' =>
      (toSchemeHom e).isClosedEmbedding.injective (hb'.trans hb.symm)
    exact ((mem_familyOpen _ _ _).1 ho b hb).imp
      (fun h => hoff o ((mem_familyOpen _ _ _).2 fun b' hb' => hinj b' hb' ▸ h))
      fun h => (mem_familyOpen _ _ _).2 fun b' hb' => hinj b' hb' ▸ h
  · exact Or.inr ((mem_familyOpen _ _ _).2 fun b hb => (h ⟨b, hb⟩).elim)

end Enlarge

variable {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)]
  (O : Operations H)

section Iso

variable {F T T' : SmoothVariety k}

/-- **Restriction to a fibre through an isomorphism.** -/
theorem bijective_star_map_of_iso (σ : T' ≅ T) (i : F ⟶ T') {D' : T'.obj.left.Opens}
    {D : T.obj.left.Opens}
    (hD : ∀ y : point ⟶ T', pointImage y ∈ D' ↔ pointImage (y ≫ σ.hom) ∈ D)
    (h : ∀ {B : H point} {K : H T'} {t : (O.star (toPoint T')).obj B ⟶ K}, IsClosedPart O D' t →
      ∀ {M : H T'}, (O.star (toPoint T')).essImage M →
        Function.Bijective fun f : M ⟶ K => (O.star i).map f) {B : H point} {K : H T}
    {t : (O.star (toPoint T)).obj B ⟶ K} (ht : IsClosedPart O D t) {M : H T}
    (hM : (O.star (toPoint T)).essImage M) :
    Function.Bijective fun f : M ⟶ K => (O.star (i ≫ σ.hom)).map f := by
  let e := fun B : H point => (eqToIso (congrArg O.star (hom_ext_point (toPoint T')
    (σ.hom ≫ toPoint T)))).app B ≪≫ (O.starComp σ.hom (toPoint T)).some.symm.app B
  have := O.isEquivalence_star σ.hom
  obtain ⟨B', ⟨b⟩⟩ := hM
  exact Functor.map_bijective_of_natIso (O.starComp i σ.hom).some
    ((h ((ht.star σ.hom hD).iso_comp (e B).hom) ⟨B', ⟨e B' ≪≫ (O.star σ.hom).mapIso b⟩⟩).comp
      (Functor.FullyFaithful.ofFullyFaithful (O.star σ.hom)).homEquiv.bijective)

end Iso

variable {q : prodVariety G S ⟶ prodVariety Y S}
  {e : prodVariety X S ⟶ prodVariety Y S} [IsClosedImmersion (toSchemeHom e)]
  {D : (prodVariety G S).obj.left.Opens} {off : X.obj.left.Opens}

/-- **Restriction to a fibre of the pairs**, with the parameter last. -/
theorem bijective_star_map_of_pairCharts_last [IsAlgClosed k]
    (hq : q ≫ prodVarietySnd _ _ = prodVarietySnd _ _)
    (he : e ≫ prodVarietySnd _ _ = prodVarietySnd _ _)
    (hoff : ∀ o, o ∈ familyOpen q e (prodVarietyFst X S) off → o ∈ D) {κ : Type*} [Finite κ]
    (U : κ → X.obj.left.Opens) (hcover : ∀ v, v ∈ off ∨ ∃ i, v ∈ U i)
    (F : ∀ i, SourceChart q e D off (U i)) (V : W.obj.left.Opens)
    (hff : ∀ V : SmoothVariety k, Nonempty (O.star (prodVarietyFst V S)).FullyFaithful)
    {s : point ⟶ S} (i : prodVariety G W ⟶ prodVariety (prodVariety G W) S)
    (hi₁ : i ≫ prodVarietyFst _ S = 𝟙 _) (hi₂ : i ≫ prodVarietySnd _ S = toPoint _ ≫ s)
    {B : H point} {K : H (prodVariety (prodVariety G W) S)} {t : (O.star (toPoint _)).obj B ⟶ K}
    (ht : IsClosedPart O (toSchemeHom (parameterFst G W S) ⁻¹ᵁ D ⊔
      toSchemeHom (parameterSnd G W S) ⁻¹ᵁ
        (⊥ ⊔ familyOpen (𝟙 _) (𝟙 _) (prodVarietyFst W S) V)) t)
    {M : H (prodVariety (prodVariety G W) S)} (hM : (O.star (toPoint _)).essImage M) :
    Function.Bijective fun f : M ⟶ K => (O.star i).map f := by
  have hid : 𝟙 (prodVariety W S) ≫ prodVarietySnd W S = prodVarietySnd W S := Category.id_comp _
  have := isClosedImmersion_prodVarietyParameterMap he hid
  have hD : ∀ o, toSchemeHom q o ∉ Set.range (toSchemeHom e) → o ∈ D := fun o ho =>
    hoff o ((mem_familyOpen _ _ _).2 fun b hb => (ho ⟨b, hb⟩).elim)
  have hD' : ∀ o, toSchemeHom (𝟙 (prodVariety W S)) o ∉ Set.range (toSchemeHom (𝟙 _)) →
      o ∈ (⊥ ⊔ familyOpen (𝟙 _) (𝟙 _) (prodVarietyFst W S) V : (prodVariety W S).obj.left.Opens) :=
    fun o ho => (ho ⟨o, rfl⟩).elim
  have key := fun o => mem_of_mem_familyOpen_prod (o := o) hq hid he hid hD hD' hoff
    (mem_sup_familyOpen (off := ⊥) V fun o ho => (mem_familyOpen _ _ _).1 ho o rfl)
  refine bijective_star_map_of_sourceCharts O (prodVarietyParameterMap_snd _ _)
    (prodVarietyParameterMap_snd _ _) (fun x b hb hoffb => key _ ((mem_familyOpen _ _ _).2
      fun b' hb' => ?_)) _ key
    (fun i : κ => toSchemeHom (prodVarietyFst X W) ⁻¹ᵁ U i ⊓ toSchemeHom (prodVarietySnd X W) ⁻¹ᵁ ⊤)
    (fun v => ?_) (fun i => (F i).prod hq hid he hid hD hD'
      (enlargeChart V (.constantFactor W S))) hff i hi₁ hi₂ ht hM
  · obtain rfl := (toSchemeHom (prodVarietyParameterMap e (𝟙 _))).isClosedEmbedding.injective
      (hb'.trans hb.symm)
    exact hoffb
  · exact (hcover (toSchemeHom (prodVarietyFst X W) v)).imp (fun h => Or.inl h)
      fun ⟨i, h⟩ => ⟨i, h, trivial⟩

variable {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R]
  {q : prodVariety G (parameterVariety k R) ⟶ prodVariety Y (parameterVariety k R)}
  {e : prodVariety X (parameterVariety k R) ⟶ prodVariety Y (parameterVariety k R)}
  [IsClosedImmersion (toSchemeHom e)] {D : (prodVariety G (parameterVariety k R)).obj.left.Opens}

/-- **Restriction to a fibre of the pairs.** -/
theorem bijective_star_map_of_pairCharts [IsAlgClosed k]
    (hq : q ≫ prodVarietySnd _ _ = prodVarietySnd _ _)
    (he : e ≫ prodVarietySnd _ _ = prodVarietySnd _ _)
    (hoff : ∀ o, o ∈ familyOpen q e (prodVarietyFst X _) off → o ∈ D) {κ : Type*} [Finite κ]
    (U : κ → X.obj.left.Opens) (hcover : ∀ v, v ∈ off ∨ ∃ i, v ∈ U i)
    (F : ∀ i, SourceChart q e D off (U i)) (V : W.obj.left.Opens)
    (hff : ∀ V, Nonempty (O.star (prodVarietyFst V (parameterVariety k R))).FullyFaithful)
    {s : point ⟶ parameterVariety k R}
    (i : prodVariety G W ⟶ prodVariety (prodVariety G (parameterVariety k R)) W)
    (hi₁ : i ≫ prodVarietyFst _ W ≫ prodVarietyFst G _ = prodVarietyFst G W)
    (hi₂ : i ≫ prodVarietyFst _ W ≫ prodVarietySnd G _ = toPoint _ ≫ s)
    (hi₃ : i ≫ prodVarietySnd _ W = prodVarietySnd G W) {B : H point}
    {K : H (prodVariety (prodVariety G (parameterVariety k R)) W)}
    {t : (O.star (toPoint _)).obj B ⟶ K}
    (ht : IsClosedPart O (toSchemeHom (prodVarietyFst _ W) ⁻¹ᵁ D ⊔
      toSchemeHom (prodVarietySnd _ W) ⁻¹ᵁ V) t)
    {M : H (prodVariety (prodVariety G (parameterVariety k R)) W)}
    (hM : (O.star (toPoint _)).essImage M) :
    Function.Bijective fun f : M ⟶ K => (O.star i).map f := by
  let σ := familySwapIso (R := R) G W
  have h₂ : σ.hom ≫ prodVarietySnd _ W = parameterSnd G W _ ≫ prodVarietyFst W _ :=
    ObjectProperty.hom_ext _ ((prod.lift_snd _ _).trans (prod.map_fst _ _).symm)
  have h := bijective_star_map_of_iso O σ (i ≫ σ.inv)
    (D' := toSchemeHom (parameterFst G W _) ⁻¹ᵁ D ⊔
      toSchemeHom (parameterSnd G W _) ⁻¹ᵁ (⊥ ⊔ familyOpen (𝟙 _) (𝟙 _) (prodVarietyFst W _) V))
    (fun y => ?_) (fun ht _ hM => bijective_star_map_of_pairCharts_last O hq he hoff U hcover F V
      hff (s := s) (i ≫ σ.inv) ?_ ?_ ht hM) ht hM
  · rwa [Category.assoc, σ.inv_hom_id, Category.comp_id] at h
  · refine or_congr
      (Iff.of_eq (congrArg (fun f => pointImage (y ≫ f) ∈ D) familySwapIso_hom_fst.symm))
      (Iff.trans ?_ (Iff.of_eq (congrArg (fun f => pointImage (y ≫ f) ∈ V) h₂.symm)))
    exact ⟨fun h => (mem_familyOpen _ _ _).1 (h.resolve_left id) _ rfl, fun h =>
      .inr ((mem_familyOpen _ _ _).2 fun b hb => (show b = _ from hb) ▸ h)⟩
  · rw [Category.assoc]
    refine ObjectProperty.hom_ext _ (Limits.prod.hom_ext ?_ ?_)
    · have := congrArg (fun f => f.hom) hi₁
      simpa [σ, prodVarietyFst, prod.lift_fst_assoc, prod.map_fst] using this
    · have := congrArg (fun f => f.hom) hi₃
      simpa [σ, prodVarietyFst, prodVarietySnd, prod.lift_fst_assoc, prod.map_snd] using this
  · refine ObjectProperty.hom_ext _ ?_
    have := congrArg (fun f => f.hom) hi₂
    simpa [σ, prodVarietyFst, prodVarietySnd, prod.lift_snd] using this

end SatakeTheory.LoopCoproduct

end
