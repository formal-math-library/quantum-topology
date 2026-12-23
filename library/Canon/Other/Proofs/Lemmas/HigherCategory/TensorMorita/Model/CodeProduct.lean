import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.SimpleRetract
import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.UniverseLift
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Code
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.PairExtension

/-!
# Deligne products of coded categories

Two coded finite categories have a Deligne product which is again coded. Its functor of pairs is
an extension base for the small categories: transformations are transported to and from the
Deligne product of the lifted categories, whose test categories are one universe up.

See more: Deligne, *Catégories tannakiennes*, Proposition 5.13.
-/

noncomputable section

open CategoryTheory Limits

namespace Canon

universe w v₁ v₂ u₁ u₂

variable {k : Type w} [Field k]

/-- A base of transformations precomposed with an equivalence is one. -/
theorem IsTransformationBase.equivalence_comp {E : Type u₁} [Category.{v₁} E] {E' : Type u₂}
    [Category.{v₂} E'] {P : Type*} [Category P] [Abelian P] [Linear k P] {b : E ⥤ P}
    (hb : IsTransformationBase k b) (F : E' ⥤ E) [F.IsEquivalence] :
        IsTransformationBase k (F ⋙ b) where
  bijective A _ _ _ G G' hG hG' :=
    ((Functor.FullyFaithful.ofFullyFaithful ((Functor.whiskeringLeft E' E A).obj
        F)).map_bijective _ _).comp
      (hb.bijective A G G' hG hG')

/-- A base precomposed with an equivalence is a base. -/
theorem IsExtensionBase.equivalence_comp {E : Type u₁} [Category.{v₁} E] {E' : Type u₂}
    [Category.{v₂} E'] {P : Type*} [Category P] [Abelian P] [Linear k P] {b : E ⥤ P}
    (hb : IsExtensionBase k b) (F : E' ⥤ E) [F.IsEquivalence] : IsExtensionBase k (F ⋙ b) where
  toIsTransformationBase := hb.toIsTransformationBase.equivalence_comp F
  presentation Z := by
    obtain ⟨x, y, g, π, hw, ⟨hc⟩⟩ := hb.presentation Z
    let i : ∀ z, b.obj (F.obj (F.objPreimage z)) ≅ b.obj z := fun z ↦
        b.mapIso (F.objObjPreimageIso z)
    have hw' : ((i x).hom ≫ g ≫ (i y).inv) ≫ (i y).hom ≫ π = 0 := by
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, hw, comp_zero]
    have : Epi π := Cofork.IsColimit.epi hc
    have : Epi ((i y).hom ≫ π) := epi_comp _ _
    exact ⟨F.objPreimage x, F.objPreimage y, (i x).hom ≫ g ≫ (i y).inv, (i y).hom ≫ π, hw',
      ⟨CokernelCofork.IsColimit.ofπ' _ hw' fun {Q} u hu ↦
        have hu' : g ≫ (i y).inv ≫ u = 0 := by
          rw [← cancel_epi (i x).hom, comp_zero, ← hu, Category.assoc, Category.assoc]
        let d := CokernelCofork.IsColimit.desc' hc ((i y).inv ≫ u) hu'
        ⟨d.1, by rw [Category.assoc, show π ≫ d.1 = (i y).inv ≫ u from d.2, Iso.hom_inv_id_assoc]⟩⟩⟩

section Pairs

variable {A B X : Type w} [Category.{w} A] [Abelian A] [Linear k A] [Category.{w} B] [Abelian B]
  [Linear k B] [Category.{w} X] [Abelian X] [Linear k X] {p : A × B ⥤ X}

/-- A bilinear right exact functor of small pairs extends along a small Deligne product. -/
theorem IsDeligneProduct.exists_extension_smallPair
    (hp : IsDeligneProduct k (Functor.curry.obj p))
    {Y : Type w} [Category.{w} Y] [Abelian Y] [Linear k Y] {F : A × B ⥤ Y}
    (hF : IsRightExactBilinear k (Functor.curry.obj F)) :
    ∃ G : X ⥤ Y, IsRightExactLinear k G ∧ Nonempty (p ⋙ G ≅ F) := by
  obtain ⟨G, hG, ⟨i⟩⟩ := hp.exists_iso Y _ hF
  exact ⟨G, hG, ⟨Functor.currying.fullyFaithfulInverse.preimageIso
    (NatIso.ofComponents (fun a ↦ NatIso.ofComponents (fun b ↦ (i.app a).app b)
        fun g ↦ (i.hom.app a).naturality g)
      fun f ↦ NatTrans.ext (funext fun b ↦ congr_app (i.hom.naturality f) b))⟩⟩

end Pairs

namespace FiniteCode

variable (A B : FiniteCode k)

/-- Two coded finite categories have a coded Deligne product, whose pairs are an extension base
and, over a perfect field, have every simple object as a direct summand. -/
theorem exists_deligneProduct :
    ∃ (C : FiniteCode k) (p : A.Obj × B.Obj ⥤ C.Obj),
      IsDeligneProduct k (Functor.curry.obj p) ∧ IsExtensionBase k p ∧
        ∀ [PerfectField k] (Z : C.Obj), Simple Z →
          ∃ (x : A.Obj × B.Obj) (ι : Z ⟶ p.obj x) (π : p.obj x ⟶ Z), ι ≫ π = 𝟙 Z := by
  obtain ⟨U, hU, hU'⟩ := exists_projective_generator k A.Carrier
  obtain ⟨V, hV, hV'⟩ := exists_projective_generator k B.Carrier
  let Y := FGModuleCat.{w} (PairAlgebra k U V)
  have : IsFiniteCategory k Y := FiniteAlgebraModules.isFiniteCategory k _
  let q : A.Carrier × B.Carrier ⥤ Y := homTensor k U V
  have hq : IsDeligneProduct k (Functor.curry.obj q) := isDeligneProduct_homTensor k U V hU' hV'
  obtain ⟨C, e, _, _⟩ := exists_equivalence k Y
  have hq' := hq.isExtensionBase_pair
  let dA := A.carrierEquivalence
  let dB := B.carrierEquivalence
  let F : A.Obj × B.Obj ⥤ A.Carrier × B.Carrier := dA.inverse.prod dB.inverse
  have : F.IsEquivalence := (dA.symm.prod dB.symm).isEquivalence_functor
  let p : A.Obj × B.Obj ⥤ C.Obj := F ⋙ q ⋙ e.inverse
  have hA : IsRightExactLinear k dA.inverse := ⟨inferInstance, inferInstance, inferInstance⟩
  have hB : IsRightExactLinear k dB.inverse := ⟨inferInstance, inferInstance, inferInstance⟩
  have hA' : IsRightExactLinear k dA.functor := ⟨inferInstance, inferInstance, inferInstance⟩
  have hB' : IsRightExactLinear k dB.functor := ⟨inferInstance, inferInstance, inferInstance⟩
  have he : IsRightExactLinear k e.inverse := ⟨inferInstance, inferInstance, inferInstance⟩
  have he' : IsRightExactLinear k e.functor := ⟨inferInstance, inferInstance, inferInstance⟩
  have hbase : IsExtensionBase k p := by
    refine IsExtensionBase.equivalence_comp ?_ F
    refine ⟨⟨fun L _ _ _ G G' hG hG' ↦ ?_⟩, fun Z ↦ ?_⟩
    · let up := UniverseLift.up.{w + 1, w} L
      let U := (Functor.whiskeringLeft Y C.Obj L).obj e.inverse ⋙
        (Functor.whiskeringRight Y L (UniverseLift.{w + 1, w} L)).obj up
      let V := (Functor.whiskeringRight (A.Carrier × B.Carrier) L
          (UniverseLift.{w + 1, w} L)).obj up
      have hU : Function.Bijective (U.map (X := G) (Y := G')) :=
        (Functor.FullyFaithful.ofFullyFaithful U).map_bijective _ _
      have hV : Function.Bijective
          (V.map (X := (q ⋙ e.inverse) ⋙ G) (Y := (q ⋙ e.inverse) ⋙ G')) :=
          (Functor.FullyFaithful.ofFullyFaithful V).map_bijective _ _
      have hW := (hq'.bijective (UniverseLift.{w + 1, w} L) (U.obj G) (U.obj G')
        (he.comp (hG.comp (UniverseLift.isRightExactLinear_up L k)))
        (he.comp (hG'.comp (UniverseLift.isRightExactLinear_up L k)))).comp hU
      refine ⟨fun η θ h ↦ hW.1 (congrArg V.map h), fun θ ↦ ?_⟩
      obtain ⟨η, hη⟩ := hW.2 (V.map θ)
      exact ⟨η, hV.1 hη⟩
    · obtain ⟨x, y, g, π, hw, ⟨hc⟩⟩ := hq'.presentation (e.functor.obj Z)
      have hw' : e.inverse.map g ≫ e.inverse.map π ≫ (e.unitIso.app Z).inv = 0 := by
        rw [← Category.assoc, ← e.inverse.map_comp, hw, e.inverse.map_zero, zero_comp]
      exact ⟨x, y, e.inverse.map g, e.inverse.map π ≫ (e.unitIso.app Z).inv, hw',
        ⟨IsColimit.ofIsoColimit (CokernelCofork.mapIsColimit _ hc e.inverse)
          (Cofork.ext (e.unitIso.app Z).symm rfl)⟩⟩
  refine ⟨C, p, ⟨⟨fun a ↦ ?_, fun b ↦ ?_⟩, fun L _ _ _ F₀ hF₀ ↦ ?_,
    fun L _ _ _ G G' hG hG' ↦ ?_⟩, hbase, fun Z hZ ↦ ?_⟩
  · exact ((hB.comp (hq.isRightExactBilinear.rightExactLinear_left (dA.inverse.obj a))).comp
      he).of_iso (by exact NatIso.ofComponents (fun _ ↦ Iso.refl _) fun g ↦ by simp [p, F])
  · exact ((hA.comp (hq.isRightExactBilinear.rightExactLinear_right (dB.inverse.obj b))).comp
      he).of_iso (by exact NatIso.ofComponents (fun _ ↦ Iso.refl _) fun g ↦ by simp [p, F])
  · let up := UniverseLift.up.{w + 1, w} L
    have hup := UniverseLift.isRightExactLinear_up.{w + 1, w} L k
    let F₁ : A.Carrier × B.Carrier ⥤ UniverseLift.{w + 1, w} L :=
      dA.functor.prod dB.functor ⋙ Functor.uncurry.obj F₀ ⋙ up
    have hF₁ : IsRightExactBilinear k (Functor.curry.obj F₁) :=
      ⟨fun a ↦ ((hB'.comp (hF₀.rightExactLinear_left (dA.functor.obj a))).comp hup).of_iso
          (by exact NatIso.ofComponents (fun _ ↦ Iso.refl _) fun g ↦ by simp [F₁, up]),
        fun b ↦ ((hA'.comp (hF₀.rightExactLinear_right (dB.functor.obj b))).comp hup).of_iso
          (by exact NatIso.ofComponents (fun _ ↦ Iso.refl _) fun g ↦ by simp [F₁, up])⟩
    obtain ⟨G, hG, ⟨i⟩⟩ := hq.exists_extension_pair hF₁
    let down := UniverseLift.downFunctor.{w + 1, w} L
    have hdown : IsRightExactLinear k down :=
      ⟨inferInstance, ⟨fun _ _ ↦ rfl⟩, inferInstance⟩
    let ε : F ⋙ dA.functor.prod dB.functor ≅ 𝟭 _ := NatIso.ofComponents
      (fun x ↦ Iso.prod (dA.counitIso.app x.1) (dB.counitIso.app x.2))
      fun f ↦ Prod.ext (dA.counitIso.hom.naturality f.1) (dB.counitIso.hom.naturality f.2)
    let ι₁ : p ⋙ e.functor ⋙ G ⋙ down ≅ F ⋙ (q ⋙ G) ⋙ down :=
      Functor.isoWhiskerLeft (F ⋙ q) (Functor.isoWhiskerRight e.counitIso (G ⋙ down))
    let ι₂ : F ⋙ (q ⋙ G) ⋙ down ≅ Functor.uncurry.obj F₀ :=
      Functor.isoWhiskerLeft F (Functor.isoWhiskerRight i down) ≪≫
        Functor.isoWhiskerRight ε (Functor.uncurry.obj F₀)
    let ι := ι₁ ≪≫ ι₂
    exact ⟨e.functor ⋙ G ⋙ down, he'.comp (hG.comp hdown),
      ⟨NatIso.ofComponents (fun a ↦ NatIso.ofComponents (fun b ↦ ι.app (a, b))
          fun {b b'} g ↦ (ι.hom.naturality ((𝟙 a, g) : (a, b) ⟶ (a, b'))).trans (by simp))
        fun {a a'} f ↦ NatTrans.ext (funext fun b ↦
          (ι.hom.naturality ((f, 𝟙 b) : (a, b) ⟶ (a', b))).trans (by simp))⟩⟩
  · refine ⟨fun η θ h ↦ (hbase.bijective L G G' hG hG').1 (NatTrans.ext (funext fun x ↦
      congr_app (congr_app h x.1) x.2)), fun θ ↦ ?_⟩
    obtain ⟨η, hη⟩ := (hbase.bijective L G G' hG hG').2
      { app := fun x ↦ (θ.app x.1).app x.2
        naturality := fun {x y} f ↦ by
          have h₁ := congr_app (θ.naturality f.1) x.2
          have h₂ := (θ.app y.1).naturality f.2
          have hf : f = ((f.1, 𝟙 x.2) : x ⟶ (y.1, x.2)) ≫ (𝟙 y.1, f.2) :=
            Prod.ext (Category.comp_id f.1).symm (Category.id_comp f.2).symm
          change G.map (p.map f) ≫ _ = _ ≫ G'.map (p.map f)
          rw [hf, p.map_comp, G.map_comp, G'.map_comp, Category.assoc]
          exact ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm).trans
            ((congrArg (· ≫ _) h₁).trans (Category.assoc _ _ _)) }
    exact ⟨η, NatTrans.ext (funext fun a ↦ NatTrans.ext (funext fun b ↦ congr_app hη (a, b)))⟩
  · have : Simple (e.functor.obj Z) := CategoryTheory.simple_obj e.functor Z
    obtain ⟨S, _, S', _, ι, π, hιπ⟩ := exists_retract_pairBox (U := U) (V := V) (e.functor.obj Z)
    let x : A.Obj × B.Obj := (dA.functor.obj S, dB.functor.obj S')
    let u : q.obj (S, S') ≅ q.obj (F.obj x) :=
      q.mapIso (Iso.prod (dA.unitIso.app S) (dB.unitIso.app S'))
    let ι' : e.functor.obj Z ⟶ q.obj (S, S') := ι
    let π' : q.obj (S, S') ⟶ e.functor.obj Z := π
    let a : e.functor.obj Z ⟶ q.obj (F.obj x) := ι' ≫ u.hom
    let b : q.obj (F.obj x) ⟶ e.functor.obj Z := u.inv ≫ π'
    have hab : a ≫ b = 𝟙 _ :=
      ((Category.assoc _ _ _).trans (congrArg (ι' ≫ ·) (u.hom_inv_id_assoc π'))).trans hιπ
    refine ⟨x, e.unitIso.hom.app Z ≫ e.inverse.map a, e.inverse.map b ≫ e.unitIso.inv.app Z, ?_⟩
    rw [Category.assoc, ← e.inverse.map_comp_assoc, hab, CategoryTheory.Functor.map_id,
      Category.id_comp, Iso.hom_inv_id_app]
    rfl

end FiniteCode

end Canon

end
