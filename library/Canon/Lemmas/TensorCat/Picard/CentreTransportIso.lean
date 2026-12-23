/-
Transports as comparisons of two actions of the centre.
-/
import Canon.Lemmas.TensorCat.Picard.ActFunctor
import Canon.Lemmas.TensorCat.Picard.MonodromyTwist

/-!
# Transports as comparisons of two actions of the centre

The two embeddings of a braided category `C` in its centre, followed by the action of the centre
on a module category `M`, give two monoidal functors from `C` to the dual category with the
reversed tensor product; on underlying functors they are the two alpha-inductions.

* `TensorCat.SemisimpleModuleCat.alphaPlusIsoCentrePlus`,
  `TensorCat.SemisimpleModuleCat.alphaMinusIsoCentreMinus`: the comparisons with alpha-induction;
* `TensorCat.SemisimpleModuleCat.TransportIso.nonempty_actIso`,
  `TensorCat.SemisimpleModuleCat.nonempty_transportIso_of_actIso`: a transport of a braided `L`
  is the same thing as a monoidal isomorphism of the first functor with the second after `L`
  twisted by the double braiding.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxMonoidal

universe w v u

namespace SemisimpleModuleCat

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  (M : SemisimpleModuleCat k C)

/-- The underlying functor of the first action is the alpha-induction by the braiding. -/
def alphaPlusIsoCentrePlus : M.alphaPlus ≅ M.centrePlus ⋙ unmopFunctor _ :=
  NatIso.ofComponents
    (fun x => ModuleEnd.isoMk (Iso.refl _) fun c m => by
      change ((αₗ x c m).inv ≫ (β_ c x).inv ⊵ₗ m ≫ (αₗ c x m).hom) ≫ c ⊴ₗ 𝟙 (x ⊙ₗ m) =
        𝟙 (x ⊙ₗ c ⊙ₗ m) ≫ (αₗ x c m).inv ≫ (β_ c x).inv ⊵ₗ m ≫ (αₗ c x m).hom
      simp)
    fun f => ModuleEnd.hom_ext fun m => (Category.comp_id _).trans (Category.id_comp _).symm

/-- The underlying functor of the second action is the alpha-induction by the reversed
braiding. -/
def alphaMinusIsoCentreMinus : M.alphaMinus ≅ M.centreMinus ⋙ unmopFunctor _ :=
  NatIso.ofComponents
    (fun x => ModuleEnd.isoMk (Iso.refl _) fun c m => by
      change ((αₗ x c m).inv ≫ (β_ x c).hom ⊵ₗ m ≫ (αₗ c x m).hom) ≫ c ⊴ₗ 𝟙 (x ⊙ₗ m) =
        𝟙 (x ⊙ₗ c ⊙ₗ m) ≫ (αₗ x c m).inv ≫ (β_ x c).hom ⊵ₗ m ≫ (αₗ c x m).hom
      simp)
    fun f => ModuleEnd.hom_ext fun m => (Category.comp_id _).trans (Category.id_comp _).symm

variable {M} {L : C.carrier ⥤ C.carrier} [L.Braided]

/-- The tensorator of a braided functor after the twist by the double braiding. -/
theorem braiding_comp_μ_monodromyTwist (p q : C.carrier) :
    (β_ (L.obj q) (L.obj p)).hom ≫ μ (monodromyTwist C.carrier ⋙ L) p q =
      μ L q p ≫ L.map (β_ p q).inv := by
  change _ ≫ μ L p q ≫ L.map ((β_ q p).inv ≫ (β_ p q).inv) = _
  rw [← Functor.LaxBraided.braided_assoc, ← L.map_comp, Iso.hom_inv_id_assoc]

/-- The action of the tensorator of a braided functor after the twist. -/
theorem actionHomLeft_braiding_comp_μ (p q : C.carrier) (m : M.carrier) :
    ((αₗ (L.obj q) (L.obj p) m).inv ≫ (β_ (L.obj q) (L.obj p)).hom ⊵ₗ m) ≫
        μ (monodromyTwist C.carrier ⋙ L) p q ⊵ₗ m =
      (αₗ (L.obj q) (L.obj p) m).inv ≫ μ L q p ⊵ₗ m ≫ L.map (β_ p q).inv ⊵ₗ m :=
  (Category.assoc _ _ _).trans (congrArg ((αₗ (L.obj q) (L.obj p) m).inv ≫ ·)
    ((MonoidalLeftAction.comp_actionHomLeft _ _ _).symm.trans
      ((congrArg (· ⊵ₗ m) (braiding_comp_μ_monodromyTwist p q)).trans
        (MonoidalLeftAction.comp_actionHomLeft _ _ _))))

/-- The action of the unit of a functor after the twist. -/
theorem actionHomLeft_ε_monodromyTwist (m : M.carrier) :
    (ε (monodromyTwist C.carrier ⋙ L)) ⊵ₗ m = ε L ⊵ₗ m := by
  refine congrArg (· ⊵ₗ m) ?_
  change ε L ≫ L.map (ε (monodromyTwist C.carrier)) = ε L
  rw [monodromyTwist_ε]
  exact (congrArg (ε L ≫ ·) (L.map_id _)).trans (Category.comp_id _)

/-- A transport of a braided functor compares the two actions monoidally. -/
theorem TransportIso.nonempty_actIso (e : M.TransportIso L) :
    ∃ κ : M.centrePlus ≅ (monodromyTwist C.carrier ⋙ L) ⋙ M.centreMinus,
      NatTrans.IsMonoidal κ.hom := by
  let κ₀ : ∀ x, (M.centrePlus.obj x).unmop ≅ (M.centreMinus.obj (L.obj x)).unmop := fun x =>
    (M.alphaPlusIsoCentrePlus.app x).symm ≪≫ e.iso.app x ≪≫ M.alphaMinusIsoCentreMinus.app (L.obj x)
  have h₀ : ∀ x m, (ModuleEnd.natTrans (κ₀ x).hom).app m = (e.θ x m).hom := fun x m => by
    change 𝟙 _ ≫ (e.θ x m).hom ≫ 𝟙 _ = _
    simp
  refine ⟨NatIso.ofComponents (fun x => (κ₀ x).mop) fun {x y} f =>
    Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun m => ?_), ⟨?_, fun p q => ?_⟩⟩
  · change f ⊵ₗ m ≫ (ModuleEnd.natTrans (κ₀ y).hom).app m =
      (ModuleEnd.natTrans (κ₀ x).hom).app m ≫ L.map f ⊵ₗ m
    rw [h₀, h₀]
    exact e.θ_naturality_left f m
  · refine Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun m => ?_)
    change (ModuleEnd.natTrans (ε M.centrePlus).unmop).app m ≫
        (ModuleEnd.natTrans (κ₀ (𝟙_ C.carrier)).hom).app m =
      (ModuleEnd.natTrans (ε M.centreMinus).unmop).app m ≫
        (ε (monodromyTwist C.carrier ⋙ L)) ⊵ₗ m
    rw [natTrans_ε_centrePlus_app, natTrans_ε_centreMinus_app, h₀, actionHomLeft_ε_monodromyTwist]
    exact e.θ_unit m
  · refine Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun m => ?_)
    change (ModuleEnd.natTrans (μ M.centrePlus p q).unmop).app m ≫
        (ModuleEnd.natTrans (κ₀ (p ⊗ q)).hom).app m =
      ((ModuleEnd.natTrans (κ₀ q).hom).app (p ⊙ₗ m) ≫
        L.obj q ⊴ₗ (ModuleEnd.natTrans (κ₀ p).hom).app m) ≫
        (ModuleEnd.natTrans (μ M.centreMinus (L.obj p) (L.obj q)).unmop).app m ≫
          μ (monodromyTwist C.carrier ⋙ L) p q ⊵ₗ m
    rw [natTrans_μ_centrePlus_app, natTrans_μ_centreMinus_app, h₀, h₀, h₀]
    change ((αₗ q p m).inv ≫ (β_ p q).inv ⊵ₗ m) ≫ (e.θ (p ⊗ q) m).hom =
      ((e.θ q (p ⊙ₗ m)).hom ≫ L.obj q ⊴ₗ (e.θ p m).hom) ≫
        ((αₗ (L.obj q) (L.obj p) m).inv ≫ (β_ (L.obj q) (L.obj p)).hom ⊵ₗ m) ≫
          μ (monodromyTwist C.carrier ⋙ L) p q ⊵ₗ m
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (actionHomLeft_braiding_comp_μ (L := L) p q m).symm)
    rw [Category.assoc, e.θ_naturality_left, reassoc_of% e.θ_tensor q p m, Category.assoc]

variable (M L) in
/-- A monoidal comparison of the two actions is a transport. -/
theorem nonempty_transportIso_of_actIso
    (κ : M.centrePlus ≅ (monodromyTwist C.carrier ⋙ L) ⋙ M.centreMinus)
    [NatTrans.IsMonoidal κ.hom] : Nonempty (M.TransportIso L) := by
  let i : ∀ x, M.alphaPlus.obj x ≅ M.alphaMinus.obj (L.obj x) := fun x =>
    M.alphaPlusIsoCentrePlus.app x ≪≫ (κ.app x).unmop ≪≫
      (M.alphaMinusIsoCentreMinus.app (L.obj x)).symm
  let t : ∀ x (m : M.carrier), x ⊙ₗ m ⟶ L.obj x ⊙ₗ m :=
    fun x m => (ModuleEnd.natTrans (κ.hom.app x).unmop).app m
  have hi : ∀ x m, (ModuleEnd.natTrans (i x).hom).app m = t x m := fun x m => by
    change 𝟙 _ ≫ t x m ≫ 𝟙 _ = _
    simp
  refine ⟨⟨NatIso.ofComponents i fun {x y} f => ModuleEnd.hom_ext fun m => ?_, ⟨?_, fun x y => ?_⟩⟩⟩
  · change f ⊵ₗ m ≫ (ModuleEnd.natTrans (i y).hom).app m =
      (ModuleEnd.natTrans (i x).hom).app m ≫ L.map f ⊵ₗ m
    rw [hi, hi]
    exact congrArg (fun g => (ModuleEnd.natTrans (Quiver.Hom.unmop g)).app m)
      (κ.hom.naturality f)
  · refine ModuleEnd.hom_ext fun m => ?_
    have h := congrArg (fun g => (ModuleEnd.natTrans (Quiver.Hom.unmop g)).app m)
      (NatTrans.IsMonoidal.unit (τ := κ.hom))
    change (ModuleEnd.natTrans (ε M.centrePlus).unmop).app m ≫ t (𝟙_ C.carrier) m =
      (ModuleEnd.natTrans (ε M.centreMinus).unmop).app m ≫
        (ε (monodromyTwist C.carrier ⋙ L)) ⊵ₗ m at h
    rw [natTrans_ε_centrePlus_app, natTrans_ε_centreMinus_app, actionHomLeft_ε_monodromyTwist] at h
    change (𝟙 _ ≫ (λₗ m).inv) ≫ (ModuleEnd.natTrans (i _).hom).app m =
      (𝟙 _ ≫ (λₗ m).inv) ≫ ε L ⊵ₗ m
    rw [hi]
    rw [Category.id_comp]
    exact h
  · refine ModuleEnd.hom_ext fun m => ?_
    have h := congrArg (fun g => (ModuleEnd.natTrans (Quiver.Hom.unmop g)).app m)
      (NatTrans.IsMonoidal.tensor (τ := κ.hom) y x)
    change (ModuleEnd.natTrans (μ M.centrePlus y x).unmop).app m ≫ t (y ⊗ x) m =
      (t x (y ⊙ₗ m) ≫ L.obj x ⊴ₗ t y m) ≫
        (ModuleEnd.natTrans (μ M.centreMinus (L.obj y) (L.obj x)).unmop).app m ≫
          μ (monodromyTwist C.carrier ⋙ L) y x ⊵ₗ m at h
    have hn : (β_ y x).inv ⊵ₗ m ≫ t (y ⊗ x) m = t (x ⊗ y) m ≫ L.map (β_ y x).inv ⊵ₗ m :=
      congrArg (fun g => (ModuleEnd.natTrans (Quiver.Hom.unmop g)).app m)
        (κ.hom.naturality (β_ y x).inv)
    rw [natTrans_μ_centrePlus_app, natTrans_μ_centreMinus_app] at h
    change ((αₗ x y m).inv ≫ (β_ y x).inv ⊵ₗ m) ≫ t (y ⊗ x) m =
      (t x (y ⊙ₗ m) ≫ L.obj x ⊴ₗ t y m) ≫
        ((αₗ (L.obj x) (L.obj y) m).inv ≫ (β_ (L.obj x) (L.obj y)).hom ⊵ₗ m) ≫
          μ (monodromyTwist C.carrier ⋙ L) y x ⊵ₗ m at h
    have h' := (((congrArg ((αₗ x y m).inv ≫ ·) hn).symm.trans (Category.assoc _ _ _).symm).trans
      h).trans (congrArg (_ ≫ ·) (actionHomLeft_braiding_comp_μ (L := L) y x m))
    replace h' : (αₗ x y m).inv ≫ t (x ⊗ y) m =
        (t x (y ⊙ₗ m) ≫ L.obj x ⊴ₗ t y m) ≫ (αₗ (L.obj x) (L.obj y) m).inv ≫ μ L x y ⊵ₗ m := by
      have : IsIso (L.map (β_ y x).inv ⊵ₗ m) :=
        inferInstanceAs (IsIso ((MonoidalLeftAction.actionRight C.carrier m).map _))
      rw [← cancel_mono (L.map (β_ y x).inv ⊵ₗ m)]
      exact (Category.assoc _ _ _).trans (h'.trans ((congrArg (_ ≫ ·)
        (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm))
    change (𝟙 _ ≫ (αₗ x y m).inv) ≫ (ModuleEnd.natTrans (i (x ⊗ y)).hom).app m =
      ((ModuleEnd.natTrans (i x).hom).app (y ⊙ₗ m) ≫
        L.obj x ⊴ₗ (ModuleEnd.natTrans (i y).hom).app m) ≫
        (𝟙 _ ≫ (αₗ (L.obj x) (L.obj y) m).inv) ≫ μ L x y ⊵ₗ m
    rw [hi, hi, hi]
    exact ((congrArg (· ≫ t (x ⊗ y) m) (Category.id_comp _)).trans h').trans
      (congrArg (_ ≫ ·) (congrArg (· ≫ μ L x y ⊵ₗ m) (Category.id_comp _).symm))

end SemisimpleModuleCat

end TensorCat
