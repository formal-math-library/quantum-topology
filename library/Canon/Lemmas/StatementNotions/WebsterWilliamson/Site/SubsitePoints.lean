import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.PointMaps

/-!
# Points of a site and of a subcategory

## Main results
-/

open CategoryTheory Limits Opposite Functor

noncomputable section

namespace WebsterWilliamson.GrothendieckTopology.Point

open _root_.CategoryTheory.GrothendieckTopology _root_.CategoryTheory.GrothendieckTopology.Point
open ofIsCofiltered

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}

section

variable {G : C ⥤ Type} {H : D ⥤ Type}

/-- The functor between the categories of elements that a natural transformation over `F` gives. -/
def mapElements (ε : G ⟶ F ⋙ H) : G.Elements ⥤ H.Elements :=
  CategoryOfElements.map ε ⋙ Elements.precomp F H

theorem isIso_of_initial [F.Full] [F.Faithful] [IsCofilteredOrEmpty G.Elements] {ε : G ⟶ F ⋙ H}
    (hε : (mapElements ε).Initial) : IsIso ε := by
  have h₀ (d : H.Elements) : IsCofiltered (CostructuredArrow (mapElements ε) d) :=
    (initial_iff_isCofiltered_costructuredArrow _).1 hε _
  refine (NatTrans.isIso_iff_isIso_app ε).2 fun Y ↦ (isIso_iff_bijective _).2 ⟨fun a b h ↦ ?_,
    fun y ↦ ?_⟩
  · let d := H.elementsMk (F.obj Y) (ε.app Y a)
    let A : CostructuredArrow (mapElements ε) d :=
      .mk (Y := G.elementsMk Y a) ⟨𝟙 _, congr($(H.map_id _) _)⟩
    let B : CostructuredArrow (mapElements ε) d :=
      .mk (Y := G.elementsMk Y b) ⟨𝟙 _, congr($(H.map_id _) _).trans h.symm⟩
    obtain ⟨W, f, g, -⟩ := IsCofilteredOrEmpty.cone_objs A B
    have hf : F.map f.left.1 ≫ 𝟙 _ = W.hom.1 := congrArg Subtype.val (CostructuredArrow.w f)
    have hg : F.map g.left.1 ≫ 𝟙 _ = W.hom.1 := congrArg Subtype.val (CostructuredArrow.w g)
    have h' : f.left.1 = g.left.1 := F.map_injective (by simpa using hf.trans hg.symm)
    exact f.left.2.symm.trans (congr(G.map $h' _).trans g.left.2)
  · obtain ⟨W⟩ := (h₀ (H.elementsMk (F.obj Y) y)).nonempty
    obtain ⟨f, hf⟩ := F.map_surjective W.hom.1
    refine ⟨G.map f W.left.2, (NatTrans.naturality_apply ε f W.left.2).trans ?_⟩
    exact congr(H.map $hf (ε.app _ W.left.2)).trans W.hom.2

variable [LocallySmall.{0} D] [IsCofiltered G.Elements] [InitiallySmall.{0} G.Elements]

theorem exists_fiber_iso {ε : G ⟶ F ⋙ H} (hε : (mapElements ε).Initial) :
    ∃ i : fiber.{0} (CategoryOfElements.π G ⋙ F) ≅ H,
      ∀ U : G.Elements, i.hom.app _ (fiberMk (𝟙 _)) = ε.app U.1 U.2 := by
  let p := CategoryOfElements.π G ⋙ F
  obtain ⟨φ, hφ⟩ := exists_fiber_hom (p := p) (G := H) (fun U ↦ ε.app U.1 U.2)
    fun f ↦ ((mapElements ε).map f).2
  have : (functor.{0} p ⋙ mapElements (F := 𝟭 D) φ).Initial := initial_of_natIso
    (F := mapElements ε) (NatIso.ofComponents (fun U ↦ CategoryOfElements.isoMk _ _ (Iso.refl _)
      (congr($(H.map_id _) _).trans (hφ U).symm)) fun f ↦ Subtype.ext
        ((Category.comp_id _).trans (Category.id_comp _).symm))
  have : IsIso φ := isIso_of_initial (F := 𝟭 D) (initial_of_initial_comp (functor.{0} p) _)
  exact ⟨asIso φ, hφ⟩

theorem exists_iso_of_initial {H' : D ⥤ Type} {ε : G ⟶ F ⋙ H} {ε' : G ⟶ F ⋙ H'}
    (hε : (mapElements ε).Initial) (hε' : (mapElements ε').Initial) :
    ∃ i : H ≅ H', ε ≫ whiskerLeft F i.hom = ε' := by
  obtain ⟨i, hi⟩ := exists_fiber_iso hε
  obtain ⟨i', hi'⟩ := exists_fiber_iso hε'
  refine ⟨i.symm ≪≫ i', NatTrans.ext (funext fun X ↦ ?_)⟩
  ext x
  have h := congr(i'.hom.app _ (i.inv.app _ $(hi (G.elementsMk X x))))
  rw [Iso.hom_inv_id_app_apply] at h
  exact h.symm.trans (hi' (G.elementsMk X x))

end

section

variable {N N' : Type*} [Category* N] [Category* N'] [LocallySmall.{0} C] [LocallySmall.{0} D]
  [IsCofiltered N] [IsCofiltered N'] [InitiallySmall.{0} N] [InitiallySmall.{0} N'] {p : N ⥤ C}
  {q : N' ⥤ D} {t : N ⥤ N'}

/-- The maps of the neighbourhoods of a point give maps of its fibres. -/
theorem exists_fiber_hom_of_initial [t.Initial] (e : t ⋙ q ≅ p ⋙ F) :
    ∃ ε : fiber.{0} p ⟶ F ⋙ fiber.{0} q, (mapElements ε).Initial ∧
      ∀ U : N, ε.app _ (fiberMk (𝟙 (p.obj U))) = fiberMk (p := q) (U := t.obj U) (e.hom.app U) := by
  obtain ⟨ε, h⟩ := exists_fiber_hom (p := p) (G := F ⋙ fiber q)
    (fun U ↦ fiberMk (p := q) (U := t.obj U) (e.hom.app U)) fun f ↦ (fiber_map_fiberMk q _ _).trans
      ((congrArg _ (e.hom.naturality f).symm).trans (fiberMk_map_comp (p := q) (t.map f) _))
  refine ⟨ε, ?_, h⟩
  have : (functor.{0} p ⋙ mapElements ε).Initial := initial_of_natIso (F := t ⋙ functor.{0} q)
    (NatIso.ofComponents (fun U ↦ CategoryOfElements.isoMk _ _ (e.app U)
      ((fiber_map_fiberMk q _ _).trans ((congrArg _ (Category.id_comp _)).trans (h U).symm)))
        fun f ↦ Subtype.ext (e.hom.naturality f))
  exact initial_of_initial_comp (functor.{0} p) _

end

variable {J : GrothendieckTopology C} {K : GrothendieckTopology D} {Φ Φ' : Point.{0} J}
  {Ψ Ψ' : Point.{0} K}

/-- The isomorphism of points that an isomorphism of the fibres gives. -/
def isoOfFiberIso (e : Φ'.fiber ≅ Φ.fiber) : Φ ≅ Φ' :=
  ⟨⟨e.hom⟩, ⟨e.inv⟩, hom_ext e.inv_hom_id, hom_ext e.hom_inv_id⟩

instance (e : Φ ≅ Φ') : IsIso e.hom.hom :=
  ⟨e.inv.hom, congr(($e.inv_hom_id).hom), congr(($e.hom_inv_id).hom)⟩

variable (ε : Φ.fiber ⟶ F ⋙ Ψ.fiber) {A : Type*} [Category* A] [HasColimitsOfSize.{0, 0} A]

/-- The map from the stalk of the restriction of a presheaf. -/
def fiberMap (P : Dᵒᵖ ⥤ A) : Φ.presheafFiber.obj (F.op ⋙ P) ⟶ Ψ.presheafFiber.obj P :=
  colimit.pre ((CategoryOfElements.π Ψ.fiber).op ⋙ P) (mapElements ε).op

@[reassoc]
theorem toPresheafFiber_fiberMap (P : Dᵒᵖ ⥤ A) {X : C} (x : Φ.fiber.obj X) :
    Φ.toPresheafFiber X x (F.op ⋙ P) ≫ fiberMap ε P =
      Ψ.toPresheafFiber (F.obj X) (ε.app X x) P :=
  colimit.ι_pre ((CategoryOfElements.π Ψ.fiber).op ⋙ P) (mapElements ε).op _

theorem fiberMap_naturality {P Q : Dᵒᵖ ⥤ A} (g : P ⟶ Q) :
    Φ.presheafFiber.map (whiskerLeft F.op g) ≫ fiberMap ε Q =
      fiberMap ε P ≫ Ψ.presheafFiber.map g := by
  refine Φ.presheafFiber_hom_ext fun X x ↦ ?_
  rw [toPresheafFiber_naturality_assoc, toPresheafFiber_fiberMap, toPresheafFiber_fiberMap_assoc,
    toPresheafFiber_naturality]
  rfl

variable {ε}

theorem isIso_fiberMap (hε : (mapElements ε).Initial) (P : Dᵒᵖ ⥤ A) : IsIso (fiberMap ε P) :=
  inferInstanceAs (IsIso (colimit.pre _ (mapElements ε).op))

theorem fiberMap_comp_presheafFiber {ε' : Φ'.fiber ⟶ F ⋙ Ψ'.fiber} {π : Φ' ⟶ Φ} {ρ : Ψ' ⟶ Ψ}
    (h : π.hom ≫ ε' = ε ≫ whiskerLeft F ρ.hom) (P : Dᵒᵖ ⥤ A) :
    fiberMap ε P ≫ ρ.presheafFiber.app P = π.presheafFiber.app (F.op ⋙ P) ≫ fiberMap ε' P := by
  refine Φ.presheafFiber_hom_ext fun X x ↦ ?_
  rw [toPresheafFiber_fiberMap_assoc, toPresheafFiber_comp_presheafFiber,
    reassoc_of% toPresheafFiber_comp_presheafFiber, toPresheafFiber_fiberMap]
  exact congrArg (Ψ'.toPresheafFiber (F.obj X) · P) congr(($(h.symm)).app X x)

variable [LocallySmall.{0} C] [LocallySmall.{0} D] {F₁ : C ⥤ C} {F₂ : D ⥤ D}
  [F₁.IsCocontinuous J J] [F₂.IsCocontinuous K K]

variable (A) in
/-- The images of the points under functors that commute with `F`. -/
theorem exists_map_fiber_hom (hε : (mapElements ε).Initial) (e : F ⋙ F₂ ≅ F₁ ⋙ F) :
    ∃ ε' : (Φ.map F₁ J).fiber ⟶ F ⋙ (Ψ.map F₂ K).fiber, (mapElements ε').Initial ∧
      ∀ {P : Dᵒᵖ ⥤ A} (s : F₂.op ⋙ P ⟶ P) (t : F₁.op ⋙ F.op ⋙ P ⟶ F.op ⋙ P),
        (∀ X, t.app (op X) = P.map (e.hom.app X).op ≫ s.app (op (F.obj X))) →
          fiberMap ε' P ≫ (Ψ.presheafFiberMapObjIso F₂ K P).hom ≫ Ψ.presheafFiber.map s =
            (Φ.presheafFiberMapObjIso F₁ J (F.op ⋙ P)).hom ≫ Φ.presheafFiber.map t ≫
              fiberMap ε P := by
  let q := CategoryOfElements.π Ψ.fiber ⋙ F₂
  obtain ⟨ε', hε', h⟩ := exists_fiber_hom_of_initial (F := F) (t := mapElements ε)
    (p := CategoryOfElements.π Φ.fiber ⋙ F₁) (q := q) (isoWhiskerLeft (CategoryOfElements.π _) e)
  refine ⟨ε', hε', fun {P} s t hs ↦ Φ.presheafFiberMap_hom_ext _ _ fun X x ↦ ?_⟩
  have h₁ : Φ.toPresheafFiberMap F₁ J (F.op ⋙ P) X x ≫
      fiberMap (Φ := Φ.map F₁ J) (Ψ := Ψ.map F₂ K) ε' P =
        P.map (e.hom.app X).op ≫ Ψ.toPresheafFiberMap F₂ K P (F.obj X) (ε.app X x) := by
    refine (toPresheafFiber_fiberMap (Φ := Φ.map F₁ J) (Ψ := Ψ.map F₂ K) ε' P _).trans
      ((congrArg ((Ψ.map F₂ K).toPresheafFiber _ · P) ((h (Φ.fiber.elementsMk X x)).trans ?_)).trans
        ((Ψ.map F₂ K).toPresheafFiber_w (e.hom.app X) _ P).symm)
    exact ((fiber_map_fiberMk q _ _).trans (congrArg _ (Category.id_comp _))).symm
  refine (Category.assoc ..).symm.trans ((congrArg (· ≫ _) h₁).trans ((Category.assoc ..).trans ?_))
  rw [toPresheafFiberMap_presheafFiberMapObjIso_hom_assoc,
    toPresheafFiberMap_presheafFiberMapObjIso_hom_assoc, toPresheafFiber_naturality_assoc,
    toPresheafFiber_naturality, hs, toPresheafFiber_fiberMap, Category.assoc]

end WebsterWilliamson.GrothendieckTopology.Point
