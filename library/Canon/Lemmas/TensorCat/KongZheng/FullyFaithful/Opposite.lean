/-
Equivalences of bimodules of endofunctors in the two orders of composition.
-/
import Canon.Lemmas.CategoryTheory.MonoidalMopMap
import Canon.Lemmas.DrinfeldCenter.Forget
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Flip
import Canon.TensorCat.BimoduleEndBimodule

/-!
# Equivalences in the two orders of composition

The tensorator of `endCentreFunctor M` at `x`, `y` is that of `oppositeEndCentreFunctor M` at
`y`, `x` followed by the image of the inverse braidings (`forget_map_μ_endCentreFunctor`). So an
equivalence of the bimodules `endBimodule` gives one of the bimodules `oppositeEndBimodule`
(`isEquivalent_oppositeEndBimodule_of_endBimodule`), and an equivalence out of the opposite of a
category `Q`, compatible with a functor to the centre of `Q` read by `flipCentre`, gives one out
of `Q` to `endCat M` (`exists_equivalence_endCat_of_flipCentre`).
-/

noncomputable section

universe w v u v' u'

namespace CategoryTheory.Functor

open MonoidalCategory MonoidalOpposite LaxMonoidal OplaxMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] (F : Cᴹᵒᵖ ⥤ Dᴹᵒᵖ)

/-- A functor between monoidal opposites, read between the categories themselves. -/
def unmopLift : C ⥤ D where
  obj X := (F.obj (mop X)).unmop
  map f := (F.map f.mop).unmop
  map_id X := congrArg Quiver.Hom.unmop (F.map_id (mop X))
  map_comp f g := congrArg Quiver.Hom.unmop (F.map_comp f.mop g.mop)

instance [F.IsEquivalence] : F.unmopLift.IsEquivalence :=
  haveI : (mopFunctor C).IsEquivalence := (mopEquiv C).isEquivalence_functor
  haveI : (unmopFunctor D).IsEquivalence := (unmopEquiv D).isEquivalence_functor
  inferInstanceAs (mopFunctor C ⋙ F ⋙ unmopFunctor D).IsEquivalence

/-- A monoidal functor between monoidal opposites gives a monoidal functor between the categories
themselves. -/
instance unmopLiftMonoidal [F.Monoidal] : F.unmopLift.Monoidal :=
  CoreMonoidal.toMonoidal
    { εIso := (Monoidal.εIso F).unmop
      μIso := fun X Y => (Monoidal.μIso F (mop Y) (mop X)).unmop
      μIso_hom_natural_left := fun {X Y} f Z =>
        congrArg Quiver.Hom.unmop (μ_natural_right F (mop Z) f.mop)
      μIso_hom_natural_right := fun {X Y} Z f =>
        congrArg Quiver.Hom.unmop (μ_natural_left F f.mop (mop Z))
      associativity := fun X Y Z => Quiver.Hom.mop_inj (by
        simp [unmopLift])
      left_unitality := fun X =>
        congrArg Quiver.Hom.unmop (LaxMonoidal.right_unitality F (mop X))
      right_unitality := fun X =>
        congrArg Quiver.Hom.unmop (LaxMonoidal.left_unitality F (mop X)) }

end CategoryTheory.Functor

namespace TensorCat.FinBimodCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open DrinfeldCenter (forget)

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)

/-- **The tensorator of `endCentreFunctor`**, on underlying objects. -/
theorem forget_map_μ_endCentreFunctor (x y : DrinfeldCenter C.carrier × DrinfeldCenter D.carrier) :
    ((forget M.endCat).map (μ M.endCentreFunctor x y)).unmop =
      (forget M.oppositeEndCat).map (μ M.oppositeEndCentreFunctor y x) ≫
        (forget M.oppositeEndCat).map (M.oppositeEndCentreFunctor.map
          (Prod.mkHom (β_ x.1 y.1).inv (β_ x.2 y.2).inv)) := by
  let F := M.oppositeEndCentreFunctor
  let t : x ⊗ y ⟶ x ⊗ y := Prod.mkHom (𝟙 (x.1 ⊗ y.1)) ((β_ y.2 x.2).inv ≫ (β_ x.2 y.2).inv)
  have h : μ F x y ≫ F.map (Prod.mkHom (β_ x.1 y.1).hom (β_ y.2 x.2).inv) =
      (β_ (F.obj x) (F.obj y)).hom ≫ μ F y x :=
    M.isProdBraided_oppositeEndCentreFunctor x.1 y.1 x.2 y.2
  have h' : (β_ (F.obj x) (F.obj y)).inv ≫ μ F x y =
      μ F y x ≫ F.map (Prod.mkHom (β_ x.1 y.1).inv (β_ y.2 x.2).hom) := by
    rw [Iso.inv_comp_eq, ← reassoc_of% h, ← F.map_comp]
    simp [← prod_id]
  have h0 : ((forget M.endCat).map (μ M.endCentreFunctor x y)).unmop =
      (forget M.oppositeEndCat).map ((β_ (F.obj x) (F.obj y)).inv ≫ μ F x y ≫ F.map t) := by
    rw [μ_endCentreFunctor, Functor.map_comp, Functor.map_comp]
    change ((𝟙 _ ≫ (forget M.oppositeEndCat).map (β_ (F.obj x) (F.obj y)).inv) ≫
      (forget M.oppositeEndCat).map (μ F x y)) ≫ (forget M.oppositeEndCat).map (F.map t) = _
    rw [Category.id_comp, Category.assoc]
  rw [h0, ← Category.assoc, h', Category.assoc, Functor.map_comp, ← F.map_comp]
  congr 2
  exact congrArg F.map (Prod.hom_ext (Category.comp_id _) (Iso.hom_inv_id_assoc _ _))

/-- The unit constraint of `endCentreFunctor`, on underlying objects. -/
theorem forget_map_ε_endCentreFunctor :
    ((forget M.endCat).map (ε M.endCentreFunctor)).unmop =
      (forget M.oppositeEndCat).map (ε M.oppositeEndCentreFunctor) := by
  have hu : (Prod.mkHom (𝟙 _) (𝟙 _ ≫ 𝟙 _) :
      𝟙_ (DrinfeldCenter C.carrier × DrinfeldCenter D.carrier) ⟶ 𝟙_ _) = 𝟙 _ :=
    Prod.hom_ext rfl (Category.id_comp _)
  change ((𝟙 _ ≫ (forget M.oppositeEndCat).map (ε M.oppositeEndCentreFunctor)) ≫
    (forget M.oppositeEndCat).map (M.oppositeEndCentreFunctor.map (Prod.mkHom (𝟙 _) (𝟙 _ ≫ 𝟙 _))))
      = _
  rw [hu, Category.id_comp]
  erw [M.oppositeEndCentreFunctor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]

variable {M} {N : FinBimodCat k C D}

/-- **Equivalent bimodules of endofunctors in the order of composition are equivalent in the
other order.** -/
theorem isEquivalent_oppositeEndBimodule_of_endBimodule
    (h : M.endBimodule.IsEquivalent N.endBimodule) :
    M.oppositeEndBimodule.IsEquivalent N.oppositeEndBimodule := by
  obtain ⟨G', hG', ht, he, e', hm, hc⟩ := h
  let G₁ : M.oppositeEndCat.carrierᴹᵒᵖ ⥤ N.oppositeEndCat.carrierᴹᵒᵖ := G'
  let _ : G₁.Monoidal := hG'
  have : G₁.IsEquivalence := he
  let G : M.oppositeEndCat ⥤ N.oppositeEndCat := G₁.unmopLift
  let hG : G.Monoidal := G₁.unmopLiftMonoidal
  have := ht.1
  have := ht.2.1
  have : G.Additive := ⟨fun {_ _ f g} => congrArg Quiver.Hom.unmop
    (G'.map_add (f := f.mop) (g := g.mop))⟩
  have : G.Linear k := ⟨fun f r => congrArg Quiver.Hom.unmop (G'.map_smul r f.mop)⟩
  have hGe : G.IsEquivalence := (inferInstance : G₁.unmopLift.IsEquivalence)
  let F := M.oppositeEndCentreFunctor
  let F' := N.oppositeEndCentreFunctor
  let oM := forget M.oppositeEndCat
  let oN := forget N.oppositeEndCat
  let e : F ⋙ oM ⋙ G ≅ F' ⋙ oN := NatIso.ofComponents (fun x => (e'.app x).unmop)
    (fun f => congrArg Quiver.Hom.unmop (e'.hom.naturality f))
  have hunit : (ε G ≫ G.map (oM.map (ε F))) ≫ e.hom.app (𝟙_ _) = oN.map (ε F') := by
    have hu := congrArg Quiver.Hom.unmop hm.unit
    have hu' : ((ε G ≫ G.map (𝟙 _)) ≫ G.map ((forget M.endCat).map (ε M.endCentreFunctor)).unmop) ≫
        e.hom.app (𝟙_ _) = 𝟙 _ ≫ ((forget N.endCat).map (ε N.endCentreFunctor)).unmop := hu
    rw [G.map_id, Category.comp_id, Category.id_comp, forget_map_ε_endCentreFunctor] at hu'
    exact hu'.trans (forget_map_ε_endCentreFunctor N)
  have htensor : ∀ x y, (μ G (oM.obj (F.obj x)) (oM.obj (F.obj y)) ≫ G.map (oM.map (μ F x y))) ≫
      e.hom.app (x ⊗ y) = (e.hom.app x ⊗ₘ e.hom.app y) ≫ oN.map (μ F' x y) := fun x y => by
    have hten := congrArg Quiver.Hom.unmop (hm.tensor y x)
    let s : x ⊗ y ≅ y ⊗ x := Iso.prod (β_ y.1 x.1).symm (β_ y.2 x.2).symm
    have ht' : ((μ G (oM.obj (F.obj x)) (oM.obj (F.obj y)) ≫ G.map (𝟙 _)) ≫
          G.map ((forget M.endCat).map (μ M.endCentreFunctor y x)).unmop) ≫ e.hom.app (y ⊗ x) =
        (e.hom.app x ⊗ₘ e.hom.app y) ≫ 𝟙 _ ≫
          ((forget N.endCat).map (μ N.endCentreFunctor y x)).unmop := hten
    have hM : ((forget M.endCat).map (μ M.endCentreFunctor y x)).unmop =
        oM.map (μ F x y) ≫ oM.map (F.map s.hom) := M.forget_map_μ_endCentreFunctor y x
    have hN : ((forget N.endCat).map (μ N.endCentreFunctor y x)).unmop =
        oN.map (μ F' x y) ≫ oN.map (F'.map s.hom) := N.forget_map_μ_endCentreFunctor y x
    have hn : G.map (oM.map (F.map s.hom)) ≫ e.hom.app (y ⊗ x) =
        e.hom.app (x ⊗ y) ≫ oN.map (F'.map s.hom) := e.hom.naturality s.hom
    rw [G.map_id, Category.comp_id] at ht'
    erw [Category.id_comp] at ht'
    refine (cancel_mono (oN.map (F'.map s.hom))).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hn.symm).trans ?_)
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) hN).trans (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ ht'
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) ((G.map_comp _ _).symm.trans (congrArg G.map hM).symm))
  have hcomm : ∀ x U, e.hom.app x ▷ G.obj U ≫
        (DrinfeldCenter.halfBraiding (F'.obj x) (G.obj U)).hom =
      μ G (oM.obj (F.obj x)) U ≫ G.map (DrinfeldCenter.halfBraiding (F.obj x) U).hom ≫
        δ G U (oM.obj (F.obj x)) ≫ G.obj U ◁ e.hom.app x := fun x U => by
    have h1 : G.obj U ◁ e.hom.app x ≫
        (DrinfeldCenter.halfBraiding (F'.obj x) (G.obj U)).inv =
      μ G U (oM.obj (F.obj x)) ≫ G.map (DrinfeldCenter.halfBraiding (F.obj x) U).inv ≫
        δ G (oM.obj (F.obj x)) U ≫ e.hom.app x ▷ G.obj U :=
      congrArg Quiver.Hom.unmop (hc x (MonoidalOpposite.mop U))
    rw [Iso.comp_inv_eq] at h1
    simp only [Category.assoc] at h1
    rw [h1, Functor.Monoidal.δ_μ_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Functor.Monoidal.μ_δ_assoc]
  let _ := reverseBraidedCategory (DrinfeldCenter.linearMonoidalCat k C.carrier)
  let _ := reverseBraidedCategory (DrinfeldCenter.linearMonoidalCat k D.carrier)
  let G₂ : M.oppositeEndBimodule.carrier ⥤ N.oppositeEndBimodule.carrier := G
  let hG₂ : G₂.Monoidal := hG
  refine ⟨G₂, hG₂, IsTensorFunctor.of_isEquivalence (k := k) G, hGe, e, ⟨?_, fun x y => ?_⟩, hcomm⟩
  · simp only [Functor.LaxMonoidal.comp_ε]
    change ((ε G ≫ G.map (𝟙 _)) ≫ G.map (oM.map (ε F))) ≫ e.hom.app (𝟙_ _) =
      𝟙 _ ≫ oN.map (ε F')
    rw [G.map_id, Category.comp_id]
    exact hunit.trans (Category.id_comp _).symm
  · simp only [Functor.LaxMonoidal.comp_μ]
    change ((μ G (oM.obj (F.obj x)) (oM.obj (F.obj y)) ≫ G.map (𝟙 _)) ≫ G.map (oM.map (μ F x y))) ≫
        e.hom.app (x ⊗ y) = (e.hom.app x ⊗ₘ e.hom.app y) ≫ 𝟙 _ ≫ oN.map (μ F' x y)
    rw [G.map_id, Category.comp_id]
    exact (htensor x y).trans (congrArg (_ ≫ ·) (Category.id_comp _).symm)

attribute [local instance] Preadditive.monoidalOpposite Linear.monoidalOpposite in
/-- **An equivalence out of the opposite of `Q` gives one out of `Q`** to the endofunctors in the
order of composition. -/
theorem exists_equivalence_endCat_of_flipCentre {Q : LinearMonoidalCat.{w, v, u'} k}
    (φ : DrinfeldCenter C.carrier × DrinfeldCenter D.carrier ⥤ DrinfeldCenter Q) [φ.Monoidal]
    (hφ : letI := reverseBraiding (DrinfeldCenter C.carrier); IsProdBraided φ)
    (Θ : Q.carrierᴹᵒᵖ ⥤ M.oppositeEndCat) [Θ.Monoidal] [Θ.Additive] [Θ.Linear k] [Θ.IsEquivalence]
    (τ : DrinfeldCenter.flipCentre φ ⋙ forget Q.carrierᴹᵒᵖ ⋙ Θ ≅
      M.oppositeEndCentreFunctor ⋙ forget M.oppositeEndCat)
    [NatTrans.IsMonoidal τ.hom]
    (hτ : ∀ x (U : Q.carrierᴹᵒᵖ), τ.hom.app x ▷ Θ.obj U ≫
        (DrinfeldCenter.halfBraiding (M.oppositeEndCentreFunctor.obj x) (Θ.obj U)).hom =
      μ Θ ((DrinfeldCenter.forget _).obj ((DrinfeldCenter.flipCentre φ).obj x)) U ≫
        Θ.map (DrinfeldCenter.halfBraiding ((DrinfeldCenter.flipCentre φ).obj x) U).hom ≫
          δ Θ U ((DrinfeldCenter.forget _).obj ((DrinfeldCenter.flipCentre φ).obj x)) ≫
            Θ.obj U ◁ τ.hom.app x) :
    ∃ (G : Q ⥤ M.endCat) (_ : G.Monoidal), IsTensorFunctor k G ∧ G.IsEquivalence ∧
      ∃ e : φ ⋙ forget Q ⋙ G ≅ M.endCentreFunctor ⋙ forget M.endCat,
        NatTrans.IsMonoidal e.hom ∧
        ∀ x (U : Q), e.hom.app x ▷ G.obj U ≫
            (DrinfeldCenter.halfBraiding (M.endCentreFunctor.obj x) (G.obj U)).hom =
          μ G ((forget Q).obj (φ.obj x)) U ≫ G.map (DrinfeldCenter.halfBraiding (φ.obj x) U).hom ≫
            δ G U ((forget Q).obj (φ.obj x)) ≫ G.obj U ◁ e.hom.app x := by
  let G : Q ⥤ M.endCat := (MonoidalOpposite.mopMopEquivalence Q.carrier).inverse ⋙ Θ.mopLift
  let hG : G.Monoidal :=
    (inferInstance : ((MonoidalOpposite.mopMopEquivalence Q.carrier).inverse ⋙ Θ.mopLift).Monoidal)
  have : G.Additive :=
    ⟨fun {_ _ f g} => Quiver.Hom.unmop_inj (Θ.map_add (f := f.mop) (g := g.mop))⟩
  have : G.Linear k := ⟨fun f r => Quiver.Hom.unmop_inj (Θ.map_smul r f.mop)⟩
  have : (MonoidalOpposite.mopMopEquivalence Q.carrier).inverse.IsEquivalence :=
    (MonoidalOpposite.mopMopEquivalence Q.carrier).isEquivalence_inverse
  have hGe : G.IsEquivalence := (inferInstance :
    ((MonoidalOpposite.mopMopEquivalence Q.carrier).inverse ⋙ Θ.mopLift).IsEquivalence)
  let e : φ ⋙ forget Q ⋙ G ≅ M.endCentreFunctor ⋙ forget M.endCat :=
    NatIso.ofComponents (fun x => (τ.app x).mop)
      (fun f => Quiver.Hom.unmop_inj (τ.hom.naturality f))
  have hm := (inferInstance : NatTrans.IsMonoidal τ.hom)
  refine ⟨G, hG, IsTensorFunctor.of_isEquivalence (k := k) G, hGe, e, ⟨?_, fun x y => ?_⟩,
    fun x U => ?_⟩
  · apply Quiver.Hom.unmop_inj
    have hu := hm.unit
    simp only [Functor.LaxMonoidal.comp_ε] at hu ⊢
    let u := τ.hom.app (𝟙_ _)
    have hu' : ((ε Θ ≫ Θ.map (𝟙 _)) ≫
        Θ.map ((forget Q.carrierᴹᵒᵖ).map (ε (DrinfeldCenter.flipCentre φ)))) ≫ u =
      𝟙 _ ≫ (forget M.oppositeEndCat).map (ε M.oppositeEndCentreFunctor) := hu
    have h0 : (forget Q.carrierᴹᵒᵖ).map (ε (DrinfeldCenter.flipCentre φ)) =
        ((forget Q).map (ε φ)).mop :=
      Quiver.Hom.unmop_inj DrinfeldCenter.forget_map_ε_flipCentre
    rw [h0, Θ.map_id, Category.comp_id, Category.id_comp] at hu'
    change (((ε Θ ≫ Θ.map (𝟙 _)) ≫ Θ.map (𝟙 _)) ≫ Θ.map ((forget Q).map (ε φ)).mop) ≫ u =
      𝟙 _ ≫ ((forget M.endCat).map (ε M.endCentreFunctor)).unmop
    rw [Θ.map_id, Category.comp_id, Category.comp_id]
    erw [Category.id_comp]
    exact hu'.trans M.forget_map_ε_endCentreFunctor.symm
  · apply Quiver.Hom.unmop_inj
    have ht := hm.tensor y x
    simp only [Functor.LaxMonoidal.comp_μ] at ht ⊢
    let s : x ⊗ y ≅ y ⊗ x := Iso.prod (β_ x.1 y.1) (β_ x.2 y.2)
    let F := M.oppositeEndCentreFunctor
    let o := forget M.oppositeEndCat
    let m := μ Θ (MonoidalOpposite.mop ((forget Q).obj (φ.obj y)))
      (MonoidalOpposite.mop ((forget Q).obj (φ.obj x)))
    have ht' : ((m ≫ Θ.map (𝟙 _)) ≫
          Θ.map ((forget Q.carrierᴹᵒᵖ).map (μ (DrinfeldCenter.flipCentre φ) y x))) ≫
        τ.hom.app (y ⊗ x) = (τ.hom.app y ⊗ₘ τ.hom.app x) ≫ 𝟙 _ ≫ o.map (μ F y x) := ht
    have h0 : (forget Q.carrierᴹᵒᵖ).map (μ (DrinfeldCenter.flipCentre φ) y x) =
        ((forget Q).map (μ φ x y)).mop ≫ ((forget Q).map (φ.map s.hom)).mop :=
      Quiver.Hom.unmop_inj (DrinfeldCenter.forget_map_μ_flipCentre hφ y x)
    have hn : Θ.map ((forget Q).map (φ.map s.hom)).mop ≫ τ.hom.app (y ⊗ x) =
        τ.hom.app (x ⊗ y) ≫ o.map (F.map s.hom) := τ.hom.naturality s.hom
    rw [h0, Θ.map_id, Category.comp_id] at ht'
    erw [Θ.map_comp, Category.id_comp] at ht'
    replace ht' := (congrArg (· ≫ τ.hom.app (y ⊗ x)) (Category.assoc _ _ _)).trans ht'
    rw [Category.assoc] at ht'
    replace ht' := (congrArg (_ ≫ ·) hn).symm.trans ht'
    change (((m ≫ Θ.map (𝟙 _)) ≫ Θ.map (𝟙 _)) ≫ Θ.map ((forget Q).map (μ φ x y)).mop) ≫
        τ.hom.app (x ⊗ y) = (τ.hom.app y ⊗ₘ τ.hom.app x) ≫ 𝟙 _ ≫
          ((forget M.endCat).map (μ M.endCentreFunctor x y)).unmop
    have hM : ((forget M.endCat).map (μ M.endCentreFunctor x y)).unmop =
        o.map (μ F y x) ≫ o.map (F.map s.inv) := M.forget_map_μ_endCentreFunctor x y
    rw [Θ.map_id, Category.comp_id, Category.comp_id]
    refine Eq.trans ?_ (congrArg (_ ≫ ·) ((Category.id_comp _).trans hM)).symm
    refine (cancel_mono (o.map (F.map s.hom))).1 ?_
    refine (Category.assoc _ _ _).trans (ht'.trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
    rw [← o.map_comp (F.map s.inv), ← F.map_comp, Iso.inv_hom_id, F.map_id, o.map_id]
    exact congrArg (_ ≫ ·) (Category.comp_id _).symm
  · apply Quiver.Hom.unmop_inj
    have h1 := hτ x (MonoidalOpposite.mop U)
    let X := (DrinfeldCenter.flipCentre φ).obj x
    let U' := MonoidalOpposite.mop U
    change Θ.obj U' ◁ τ.hom.app x ≫
        (DrinfeldCenter.halfBraiding (M.oppositeEndCentreFunctor.obj x) (Θ.obj U')).inv =
      (μ Θ U' ((DrinfeldCenter.forget _).obj X) ≫ Θ.map (𝟙 _)) ≫
        Θ.map (DrinfeldCenter.halfBraiding X U').inv ≫
          (Θ.map (𝟙 _) ≫ δ Θ ((DrinfeldCenter.forget _).obj X) U') ≫ τ.hom.app x ▷ Θ.obj U'
    rw [Θ.map_id, Θ.map_id, Category.comp_id, Category.id_comp, Iso.comp_inv_eq]
    simp only [Category.assoc]
    rw [h1, Functor.Monoidal.δ_μ_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Functor.Monoidal.μ_δ_assoc]

end TensorCat.FinBimodCat
