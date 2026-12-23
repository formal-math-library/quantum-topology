import Canon.Lemmas.Tangle.Ribbon.FTRibbon

/-!
# The universal property of the category of framed tangles at the strand directed upwards

The presentation of the ribbon category by crossings, cups and caps is symmetric in the sign of
the strands, so either one-letter word generates it. This file proves the universal property at
the strand `[false]`, the strand directed upwards: a ribbon category with a chosen object `X`
receives a braided monoidal functor from the category of framed tangles that preserves the twist
and sends `[false]` to `X` (`TangleB.FT.exists_isRibbonFunctor_up`), and two such functors are
isomorphic by exactly one monoidal natural isomorphism whose component at `[false]` is the
identity of `X` (`TangleB.FT.existsUnique_monoidal_iso_up`).

The isomorphism at the strand `[true]` is the mate of the identity, for the pairings which are
the images of the cup and the cap of sign `false`. It is natural at the cup and the cap of sign
`true` because the cap of sign `true` closes the positive curl of the strand `[false]`, and a
morphism which closes a curl is determined by the curl.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace TangleB

namespace RibbonCat

open Autonomous.WordCat Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Uniqueness

variable {F G : RibbonCat ⥤ C} [F.Monoidal] [G.Monoidal] (e : F.obj (pt false) = G.obj (pt false))

/-- The isomorphisms between the values of two monoidal functors at the one-strand objects: the
given equality at the strand `[false]`, and its mate at the strand `[true]`. -/
def upStrandIso : ∀ x : sig.Label, (proj ⋙ F).obj (Obj.mk [x]) ≅ (proj ⋙ G).obj (Obj.mk [x])
  | false => eqToIso e
  | true => @ExactPairing.rightMateIso C _ _ _ _ _ _ (imagePairing' (proj ⋙ F))
      (imagePairing' (proj ⋙ G)) (eqToIso e)

/-- The family of isomorphisms on all objects which extends `upStrandIso`. -/
def upStrandFamily (X : Diag) : (proj ⋙ F).obj X ⟶ (proj ⋙ G).obj X :=
  (extendIso (proj ⋙ F) (proj ⋙ G) (upStrandIso e) X.as).hom

theorem upStrandFamily_isMonoidalFamily :
    IsMonoidalFamily (F := proj ⋙ F) (G := proj ⋙ G) (upStrandFamily e) :=
  extendIso_isMonoidalFamily (upStrandIso e)

/-- The isomorphisms at the two strands carry the coevaluation of the image under the first
functor of the pairing of the strands `[false]` and `[true]` to that of its image under the
second. -/
theorem upStrandIso_coevaluation :
    @ExactPairing.coevaluation C _ _ _ _ (imagePairing' (proj ⋙ F)) ≫
        ((upStrandIso e false).hom ⊗ₘ (upStrandIso e true).hom) =
      @ExactPairing.coevaluation C _ _ _ _ (imagePairing' (proj ⋙ G)) :=
  @ExactPairing.coevaluation_comp_rightMateIso C _ _ _ _ _ _ (imagePairing' (proj ⋙ F))
    (imagePairing' (proj ⋙ G)) (eqToIso e)

/-- The isomorphisms at the two strands carry the evaluation of the image under the second
functor of the pairing of the strands `[false]` and `[true]` to that of its image under the
first. -/
theorem upStrandIso_evaluation :
    ((upStrandIso e true).hom ⊗ₘ (upStrandIso e false).hom) ≫
        @ExactPairing.evaluation C _ _ _ _ (imagePairing' (proj ⋙ G)) =
      @ExactPairing.evaluation C _ _ _ _ (imagePairing' (proj ⋙ F)) :=
  @ExactPairing.rightMateIso_comp_evaluation C _ _ _ _ _ _ (imagePairing' (proj ⋙ F))
    (imagePairing' (proj ⋙ G)) (eqToIso e)

variable [BraidedCategory C]
  (hF : ∀ s t : Bool, F.map (X s t).hom =
    δ F (pt s) (pt t) ≫ (β_ (F.obj (pt s)) (F.obj (pt t))).hom ≫ μ F (pt t) (pt s))
  (hG : ∀ s t : Bool, G.map (X s t).hom =
    δ G (pt s) (pt t) ≫ (β_ (G.obj (pt s)) (G.obj (pt t))).hom ≫ μ G (pt t) (pt s))

include hF hG in
/-- The family is natural at the positive crossings. -/
theorem upStrandFamily_natural_cross_true (s t : Bool) :
    (proj ⋙ F).map (Diag.cross true s t) ≫ upStrandFamily e (Diag.pt t ⊗ Diag.pt s) =
      upStrandFamily e (Diag.pt s ⊗ Diag.pt t) ≫ (proj ⋙ G).map (Diag.cross true s t) :=
  (upStrandFamily_isMonoidalFamily e).natural_of_map_eq_braiding _ (map_cross_true hF s t)
    (map_cross_true hG s t)

include hF hG in
/-- The family is natural at the negative crossings. -/
theorem upStrandFamily_natural_cross_false (s t : Bool) :
    (proj ⋙ F).map (Diag.cross false s t) ≫ upStrandFamily e (Diag.pt t ⊗ Diag.pt s) =
      upStrandFamily e (Diag.pt s ⊗ Diag.pt t) ≫ (proj ⋙ G).map (Diag.cross false s t) :=
  Functor.family_natural_inv (F := F) (G := G) (fun Y : RibbonCat => upStrandFamily e Y.as)
    (X t s) (upStrandFamily_natural_cross_true e hF hG t s)

variable (hθ : F.map (proj.map (Diag.curlR true false)) ≫ eqToHom e =
    eqToHom e ≫ G.map (proj.map (Diag.curlR true false)))

include hF hG hθ in
/-- The isomorphisms at the two strands carry the image under the second functor of the cap of
sign `true` to its image under the first. -/
theorem upStrandIso_cap_true :
    ((upStrandIso e false).hom ⊗ₘ (upStrandIso e true).hom) ≫
        (μ (proj ⋙ G) (Obj.mk [false]) (Obj.mk [true]) ≫ (proj ⋙ G).map (Diag.cap' false) ≫
          η (proj ⋙ G)) =
      μ (proj ⋙ F) (Obj.mk [false]) (Obj.mk [true]) ≫ (proj ⋙ F).map (Diag.cap' false) ≫
        η (proj ⋙ F) := by
  have h1 := @Functor.Monoidal.map_curl C _ _ _ Diag _ _ (proj ⋙ F) _ (Obj.mk [false])
    (Obj.mk [true]) strandPairing' (Diag.cross true false false) (Diag.cap' false)
    (map_cross_true hF false false)
  have h2 := @Functor.Monoidal.map_curl C _ _ _ Diag _ _ (proj ⋙ G) _ (Obj.mk [false])
    (Obj.mk [true]) strandPairing' (Diag.cross true false false) (Diag.cap' false)
    (map_cross_true hG false false)
  have : IsIso (upStrandIso e false).hom := inferInstance
  refine @ExactPairing.tensorHom_comp_eq_of_curl C _ _ _ _ _ _ _ (imagePairing' (proj ⋙ F))
    (imagePairing' (proj ⋙ G)) (upStrandIso e false).hom _ (upStrandIso e true).hom
    (upStrandIso_coevaluation e) _ _ ?_
  exact (congrArg (fun k => k ≫ (upStrandIso e false).hom) h1.symm).trans
    (hθ.trans (congrArg (fun k => (upStrandIso e false).hom ≫ k) h2))

include hF hG hθ in
/-- The isomorphisms at the two strands carry the image under the first functor of the cup of
sign `true` to its image under the second. -/
theorem upStrandIso_cup_true :
    @ExactPairing.coevaluation C _ _ _ _ (imagePairing (proj ⋙ F)) ≫
        ((upStrandIso e true).hom ⊗ₘ (upStrandIso e false).hom) =
      @ExactPairing.coevaluation C _ _ _ _ (imagePairing (proj ⋙ G)) := by
  have h := @ExactPairing.eq_mateIso_hom C _ _ _ _ _ _ (imagePairing (proj ⋙ F))
    (imagePairing (proj ⋙ G)) (upStrandIso e false) (upStrandIso e true).hom
    (upStrandIso_cap_true e hF hG hθ)
  rw [h]
  exact @ExactPairing.coevaluation_comp_mateIso C _ _ _ _ _ _ (imagePairing (proj ⋙ F))
    (imagePairing (proj ⋙ G)) (upStrandIso e false)

include hF hG hθ in
/-- The family is natural at every generator. -/
theorem upStrandFamily_natural_genHom (g : Gen sig) :
    (proj ⋙ F).map (genHom g) ≫
        (extendIso (proj ⋙ F) (proj ⋙ G) (upStrandIso e) g.cod).hom =
      (extendIso (proj ⋙ F) (proj ⋙ G) (upStrandIso e) g.dom).hom ≫
        (proj ⋙ G).map (genHom g) := by
  cases g with
  | box b =>
    obtain ⟨p, s, t⟩ := b
    cases p
    · exact upStrandFamily_natural_cross_false e hF hG s t
    · exact upStrandFamily_natural_cross_true e hF hG s t
  | cup x =>
    refine (extendIso_natural_cup_iff (upStrandIso e) x).mpr ?_
    revert x
    intro (x : Bool)
    cases x
    · exact upStrandIso_coevaluation e
    · exact upStrandIso_cup_true e hF hG hθ
  | cap x =>
    refine (extendIso_natural_cap_iff (upStrandIso e) x).mpr ?_
    revert x
    intro (x : Bool)
    cases x
    · exact upStrandIso_evaluation e
    · exact upStrandIso_cap_true e hF hG hθ

include hF hG hθ in
/-- The family is natural at every morphism of the presented ribbon category. -/
theorem upStrandFamily_natural {Y Z : RibbonCat} (f : Y ⟶ Z) :
    F.map f ≫ upStrandFamily e Z.as = upStrandFamily e Y.as ≫ G.map f := by
  induction f using MonoidalQuotient.hom_induction with | _ f =>
  exact natural_of_genHom (upStrandFamily_isMonoidalFamily e)
    (upStrandFamily_natural_genHom e hF hG hθ) f

/-- The natural isomorphism between two monoidal functors on the presented ribbon category which
send the crossings to the braiding, have the same value at the strand `[false]` and whose values
at the positive curl of this strand correspond: its component at the strand `[false]` is the
given equality, and its component at the strand `[true]` is the mate of this equality. -/
def upStrandNatIso : F ≅ G :=
  NatIso.ofComponents
    (fun Y : RibbonCat => extendIso (proj ⋙ F) (proj ⋙ G) (upStrandIso e) Y.as.as)
    (fun f => upStrandFamily_natural e hF hG hθ f)

/-- The natural isomorphism `upStrandNatIso` is the given equality at the strand `[false]`. -/
theorem upStrandNatIso_hom_app_pt_false :
    (upStrandNatIso e hF hG hθ).hom.app (pt false) = eqToHom e :=
  rfl

/-- The natural isomorphism `upStrandNatIso` is monoidal. -/
theorem upStrandNatIso_isMonoidal : NatTrans.IsMonoidal (upStrandNatIso e hF hG hθ).hom where
  unit := by
    have h := (upStrandFamily_isMonoidalFamily e).unit
    rw [ε_proj_comp, ε_proj_comp] at h
    exact h
  tensor Y Z := by
    have h := (upStrandFamily_isMonoidalFamily e).tensor Y.as Z.as
    rw [μ_proj_comp, μ_proj_comp] at h
    exact h

omit [BraidedCategory C] in
/-- Two monoidal natural transformations between monoidal functors on the presented ribbon
category which agree at the strand `[false]` are equal. -/
theorem natTrans_ext_of_pt_false (α β : F ⟶ G) [NatTrans.IsMonoidal α] [NatTrans.IsMonoidal β]
    (h : α.app (pt false) = β.app (pt false)) : α = β := by
  have h' : Functor.whiskerLeft proj α = Functor.whiskerLeft proj β := by
    refine natTrans_ext_of_singleton _ _ ?_
    intro (x : Bool)
    cases x
    · exact h
    · exact (app_dual_eq_iff (Functor.whiskerLeft proj α) (Functor.whiskerLeft proj β)
        (S := sig) false).mpr h
  ext Y
  exact congrArg (fun τ : proj ⋙ F ⟶ proj ⋙ G => τ.app Y.as) h'

include hF hG hθ in
/-- Two monoidal functors from the presented ribbon category to a braided monoidal category
which send the crossings to the braiding, have the same value at the strand `[false]` and whose
values at the positive curl of this strand correspond under this equality are isomorphic by
exactly one monoidal natural isomorphism whose component at the strand `[false]` is the given
equality. -/
theorem existsUnique_monoidal_natIso_up :
    ∃! α : F ≅ G, NatTrans.IsMonoidal α.hom ∧ α.hom.app (pt false) = eqToHom e := by
  refine ⟨upStrandNatIso e hF hG hθ, ⟨upStrandNatIso_isMonoidal e hF hG hθ,
    upStrandNatIso_hom_app_pt_false e hF hG hθ⟩, ?_⟩
  rintro α ⟨hα, hα'⟩
  have := upStrandNatIso_isMonoidal e hF hG hθ
  exact Iso.ext (natTrans_ext_of_pt_false _ _
    (hα'.trans (upStrandNatIso_hom_app_pt_false e hF hG hθ).symm))

end Uniqueness

/-- Two braided monoidal functors `F`, `G` from the presented ribbon category to a ribbon
category which preserve the twist and send the strand `[false]` to the same object `X` are
isomorphic by exactly one monoidal natural isomorphism whose component at the strand `[false]`
is the identity of `X`. -/
theorem existsUnique_monoidal_iso_up [BraidedCategory C] (θC : 𝟭 C ≅ 𝟭 C) {X₀ : C}
    (F G : RibbonCat ⥤ C) [F.Braided] [G.Braided] (hF : F.obj (pt false) = X₀)
    (hG : G.obj (pt false) = X₀) (rF : TensorCat.PreservesTwist F twist θC)
    (rG : TensorCat.PreservesTwist G twist θC) :
    ∃! α : F ≅ G, NatTrans.IsMonoidal α.hom ∧
      α.hom.app (pt false) = eqToHom (hF.trans hG.symm) := by
  have h : twist.hom.app (pt false) = proj.map (Diag.curlR true false) := by
    rw [twist_hom_app, twistApp_pt]
    rfl
  have cF : F.map (proj.map (Diag.curlR true false)) = θC.hom.app (F.obj (pt false)) := by
    rw [← h]
    exact rF (pt false)
  have cG : G.map (proj.map (Diag.curlR true false)) = θC.hom.app (G.obj (pt false)) := by
    rw [← h]
    exact rG (pt false)
  exact existsUnique_monoidal_natIso_up (hF.trans hG.symm)
    (fun s t => by rw [← braiding_pt_pt]; exact Functor.map_braiding F _ _)
    (fun s t => by rw [← braiding_pt_pt]; exact Functor.map_braiding G _ _)
    ((congrArg (fun k => k ≫ eqToHom (hF.trans hG.symm)) cF).trans
      ((θC.hom.naturality (eqToHom (hF.trans hG.symm))).symm.trans
        (congrArg (fun k => eqToHom (hF.trans hG.symm) ≫ k) cG.symm)))

/-- A monoidal functor on the presented ribbon category which is compatible with the crossings
and the twists of the strands, and whose value at an object `w₀` is isomorphic to `X₀`, gives a
braided functor preserving the twist whose value at `w₀` is `X₀`. -/
theorem exists_braided_of_monoidal_at [BraidedCategory C] {θC : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsTwist θC) {X₀ : C} (F₀ : RibbonCat ⥤ C) [F₀.Monoidal] (w₀ : RibbonCat)
    (e : F₀.obj w₀ ≅ X₀)
    (hβ : ∀ s t : Bool, μ F₀ (pt s) (pt t) ≫ F₀.map (X s t).hom =
      (β_ (F₀.obj (pt s)) (F₀.obj (pt t))).hom ≫ μ F₀ (pt t) (pt s))
    (hθ' : ∀ s : Bool, F₀.map (twistPt s).hom = θC.hom.app (F₀.obj (pt s))) :
    ∃ (F : RibbonCat ⥤ C) (_ : F.Braided),
      TensorCat.PreservesTwist F twist θC ∧ F.obj w₀ = X₀ := by
  classical
  let : F₀.Braided := { braided := braided_of_pt F₀ hβ }
  have hrib : TensorCat.PreservesTwist F₀ twist θC := preservesTwist_of_pt F₀ hθ hθ'
  let obj' : RibbonCat → C := fun w => if w = w₀ then X₀ else F₀.obj w
  let e' : ∀ w : RibbonCat, F₀.obj w ≅ obj' w := fun w =>
    if hw : w = w₀ then by
      subst hw
      exact e ≪≫ eqToIso (if_pos rfl).symm
    else eqToIso (if_neg hw).symm
  let i : F₀ ≅ F₀.copyObj obj' e' := F₀.isoCopyObj obj' e'
  let : (F₀.copyObj obj' e').Monoidal := Functor.Monoidal.transport i
  have : NatTrans.IsMonoidal i.hom := Functor.Monoidal.natTransIsMonoidal_of_transport i
  let : (F₀.copyObj obj' e').Braided :=
    { braided := (Functor.LaxBraided.ofNatIso i).braided }
  refine ⟨F₀.copyObj obj' e', inferInstance, fun w => ?_, if_pos rfl⟩
  have hn : (e' w).hom ≫ θC.hom.app (obj' w) = θC.hom.app (F₀.obj w) ≫ (e' w).hom :=
    θC.hom.naturality (e' w).hom
  change (e' w).inv ≫ F₀.map (twist.hom.app w) ≫ (e' w).hom = θC.hom.app (obj' w)
  rw [hrib w, ← hn, Iso.inv_hom_id_assoc]

end RibbonCat

namespace FT

open RibbonCat Functor.LaxMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C]

/-- A ribbon category with a chosen object `X` receives a braided monoidal functor from the
category of framed tangles that preserves the twist and sends the strand `[false]`, the strand
directed upwards, to `X`. The functor is the evaluation at the left dual of `X`, whose value at
the strand `[false]` is a right dual of that left dual and so is isomorphic to `X`. -/
theorem exists_isRibbonFunctor_up (θC : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θC) (X : C) :
    ∃ (F : FT ⥤ C) (_ : F.Braided),
      TensorCat.IsRibbonFunctor F FT.twist θC ∧ F.obj ([false] : List Bool) = X := by
  have p₁ : ExactPairing (ᘁX) (valuationObj (ᘁX) false) :=
    (RightRigidCategory.rightDual (ᘁX)).exact
  have p₂ : ExactPairing (ᘁX) X := HasLeftDual.exact
  obtain ⟨F₀, iF₀, hF₀, hX⟩ := RibbonCat.exists_braided_of_monoidal_at hθ.1 (eval hθ (ᘁX))
    (pt false) (ρ_ _ ≪≫ rightDualIso p₁ p₂) (μ_comp_eval_map_X hθ (ᘁX))
    (eval_map_curlR hθ (ᘁX))
  refine ⟨wordFunctor ⋙ F₀, inferInstance, ⟨isRibbon_twist, hθ, fun v => ?_⟩, hX⟩
  exact (congrArg F₀.map (preservesTwist_wordFunctor v)).trans (hF₀ (wordFunctor.obj v))

omit [RigidCategory C] in
/-- Two braided monoidal functors from the category of framed tangles to a ribbon category which
preserve the twist and send the strand `[false]`, the strand directed upwards, to the same
object `X` are isomorphic by exactly one monoidal natural isomorphism whose component at this
strand is the identity of `X`. -/
theorem existsUnique_monoidal_iso_up (θC : 𝟭 C ≅ 𝟭 C) {X : C}
    (F G : FT ⥤ C) [F.Braided] [G.Braided] (hF : F.obj ([false] : List Bool) = X)
    (hG : G.obj ([false] : List Bool) = X) (rF : TensorCat.PreservesTwist F FT.twist θC)
    (rG : TensorCat.PreservesTwist G FT.twist θC) :
    ∃! α : F ≅ G, NatTrans.IsMonoidal α.hom ∧
      α.hom.app ([false] : List Bool) = eqToHom (hF.trans hG.symm) := by
  have rF' : TensorCat.PreservesTwist (classFunctor ⋙ F) RibbonCat.twist θC := fun w =>
    (congrArg F.map (preservesTwist_classFunctor w)).trans (rF _)
  have rG' : TensorCat.PreservesTwist (classFunctor ⋙ G) RibbonCat.twist θC := fun w =>
    (congrArg G.map (preservesTwist_classFunctor w)).trans (rG _)
  obtain ⟨α, ⟨hαm, hα1⟩, hαu⟩ := RibbonCat.existsUnique_monoidal_iso_up θC
    (classFunctor ⋙ F) (classFunctor ⋙ G) hF hG rF' rG'
  have hεF : ε (classFunctor ⋙ F) = ε F := by
    rw [Functor.LaxMonoidal.comp_ε]
    exact (congrArg (ε F ≫ ·) (F.map_id _)).trans (Category.comp_id _)
  have hεG : ε (classFunctor ⋙ G) = ε G := by
    rw [Functor.LaxMonoidal.comp_ε]
    exact (congrArg (ε G ≫ ·) (G.map_id _)).trans (Category.comp_id _)
  have hμF : ∀ u v : RibbonCat, μ (classFunctor ⋙ F) u v =
      μ F (classFunctor.obj u) (classFunctor.obj v) := fun u v => by
    rw [Functor.LaxMonoidal.comp_μ]
    exact (congrArg (μ F _ _ ≫ ·) (F.map_id _)).trans (Category.comp_id _)
  have hμG : ∀ u v : RibbonCat, μ (classFunctor ⋙ G) u v =
      μ G (classFunctor.obj u) (classFunctor.obj v) := fun u v => by
    rw [Functor.LaxMonoidal.comp_μ]
    exact (congrArg (μ G _ _ ≫ ·) (G.map_id _)).trans (Category.comp_id _)
  refine ⟨descIso α, ⟨⟨?_, fun u v => ?_⟩, hα1⟩, fun β hβ => ?_⟩
  · have h := hαm.unit
    rw [hεF, hεG] at h
    exact h
  · have h := hαm.tensor (ofList u) (ofList v)
    rw [hμF, hμG] at h
    exact h
  · obtain ⟨hβm, hβ1⟩ := hβ
    have hβ' : Functor.isoWhiskerLeft classFunctor β = α := by
      refine hαu _ ⟨?_, hβ1⟩
      exact inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerLeft classFunctor β.hom))
    ext v
    exact congrArg (fun γ : classFunctor ⋙ F ≅ classFunctor ⋙ G => γ.hom.app (ofList v)) hβ'

end FT

end TangleB
