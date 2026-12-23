/-
Central objects of the two tensor categories acting on a bimodule category, as central objects
of the category of its bimodule endofunctors.
-/
import Canon.Lemmas.TensorCat.TCSep.ActCenter
import Canon.Lemmas.TensorCat.TCSep.RegularActCenterIso
import Canon.TensorCat.Centralizer
import Canon.TensorCat.FinBimodEnd

/-!
# The centres of the acting categories in the centre of the endofunctor category

Let `M` be a finite bimodule category from `C` to `D`. For central objects `z` of `C` and `w`
of `D` the bimodule functors `z ⊙ₗ -` and `- ⊙ᵣ w` carry half-braidings in the monoidal
category of bimodule endofunctors of `M` (with `F ⊗ G = G ∘ F`): the lineators of the other
functor. This gives two monoidal functors to the Drinfeld centre,
`TensorCat.FinBimodCat.leftCentre` and `TensorCat.FinBimodCat.rightCentre`; the first is
braided, the second is braided for the reversed braiding, and their images centralize each
other.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear Functor.LeftLinear Functor.RightLinear

universe w v u

namespace FinBimodCat

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {M N : FinBimodCat k C D}

/-- An isomorphism of bimodule functors from an isomorphism of the underlying functors whose
components commute with the lineators. -/
def isoMk₂ {F G : M ⟶ N} (e : ∀ m, F.toFunctor.obj m ≅ G.toFunctor.obj m)
    (hn : ∀ {m m' : M.carrier} (g : m ⟶ m'),
      F.toFunctor.map g ≫ (e m').hom = (e m).hom ≫ G.toFunctor.map g)
    (hl : ∀ (c : C.carrier) (m : M.carrier),
      δₗ F.toFunctor c m ≫ c ⊴ₗ (e m).hom = (e (c ⊙ₗ m)).hom ≫ δₗ G.toFunctor c m)
    (hr : ∀ (m : M.carrier) (d : D.carrier),
      δᵣ F.toFunctor m d ≫ (e m).hom ⊵ᵣ d = (e (m ⊙ᵣ d)).hom ≫ δᵣ G.toFunctor m d) :
    F ≅ G where
  hom := ⟨(NatIso.ofComponents e hn).hom, hl, hr⟩
  inv := ⟨(NatIso.ofComponents e hn).inv,
    IsBimoduleTransformation.of_hom_inv_id (η := (NatIso.ofComponents e hn).hom) ⟨hl, hr⟩
      (Iso.hom_inv_id _) (Iso.inv_hom_id _)⟩
  hom_inv_id := BimoduleFunctor.hom_ext (Iso.hom_inv_id (NatIso.ofComponents e hn))
  inv_hom_id := BimoduleFunctor.hom_ext (Iso.inv_hom_id (NatIso.ofComponents e hn))

variable (M)

/-- The tensorator of `z ↦ z ⊙ₗ -`. -/
def actCenterTensorIso (a b : Center C.carrier) :
    M.actCenterObj a ≫ M.actCenterObj b ≅ M.actCenterObj (a ⊗ b) :=
  isoMk₂ (fun m => (αₗ b.1 a.1 m).symm ≪≫ ((MonoidalLeftAction.curriedAction C.carrier M.carrier).mapIso (b.2.β a.1)).app m)
    (fun {m m'} g => by
      change b.1 ⊴ₗ a.1 ⊴ₗ g ≫ (αₗ b.1 a.1 m').inv ≫ (b.2.β a.1).hom ⊵ₗ m' =
        ((αₗ b.1 a.1 m).inv ≫ (b.2.β a.1).hom ⊵ₗ m) ≫ (a.1 ⊗ b.1) ⊴ₗ g
      rw [Category.assoc, ← MonoidalLeftAction.action_exchange]
      simp)
    (fun c m => by
      change (b.1 ⊴ₗ ((αₗ a.1 c m).inv ≫ (a.2.β c).hom ⊵ₗ m ≫ (αₗ c a.1 m).hom) ≫
            (αₗ b.1 c (a.1 ⊙ₗ m)).inv ≫ (b.2.β c).hom ⊵ₗ (a.1 ⊙ₗ m) ≫
              (αₗ c b.1 (a.1 ⊙ₗ m)).hom) ≫
          c ⊴ₗ ((αₗ b.1 a.1 m).inv ≫ (b.2.β a.1).hom ⊵ₗ m) =
        ((αₗ b.1 a.1 (c ⊙ₗ m)).inv ≫ (b.2.β a.1).hom ⊵ₗ (c ⊙ₗ m)) ≫
          (αₗ (a.1 ⊗ b.1) c m).inv ≫
            ((α_ a.1 b.1 c).hom ≫ a.1 ◁ (b.2.β c).hom ≫ (α_ a.1 c b.1).inv ≫
              (a.2.β c).hom ▷ b.1 ≫ (α_ c a.1 b.1).hom) ⊵ₗ m ≫
              (αₗ c (a.1 ⊗ b.1) m).hom
      have h : (b.1 ◁ (a.2.β c).hom ≫ (α_ b.1 c a.1).inv ≫ (b.2.β c).hom ▷ a.1 ≫
            (α_ c b.1 a.1).hom ≫ c ◁ (b.2.β a.1).hom) =
          ((α_ b.1 a.1 c).inv ≫ (b.2.β a.1).hom ▷ c ≫ (α_ a.1 b.1 c).hom ≫
            a.1 ◁ (b.2.β c).hom ≫ (α_ a.1 c b.1).inv ≫ (a.2.β c).hom ▷ b.1 ≫
              (α_ c a.1 b.1).hom) := by
        have h0 := b.2.naturality (a.2.β c).hom
        rw [b.2.monoidal, b.2.monoidal] at h0
        rw [← cancel_mono (α_ c a.1 b.1).inv]
        simpa using h0
      simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
      refine Eq.trans ?_ ((congrArg (fun t => b.1 ⊴ₗ (αₗ a.1 c m).inv ≫
        (αₗ b.1 (a.1 ⊗ c) m).inv ≫ t ⊵ₗ m ≫ (αₗ c (a.1 ⊗ b.1) m).hom) h).trans ?_) <;>
        simp [associator_hom_actionHomLeft, associator_inv_actionHomLeft])
    (fun m d => by
      change (b.1 ⊴ₗ (BimoduleCategory.middleAssocIso a.1 m d).inv ≫
            (BimoduleCategory.middleAssocIso b.1 (a.1 ⊙ₗ m) d).inv) ≫
          ((αₗ b.1 a.1 m).inv ≫ (b.2.β a.1).hom ⊵ₗ m) ⊵ᵣ d =
        ((αₗ b.1 a.1 (m ⊙ᵣ d)).inv ≫ (b.2.β a.1).hom ⊵ₗ (m ⊙ᵣ d)) ≫
          (BimoduleCategory.middleAssocIso (a.1 ⊗ b.1) m d).inv
      have h : b.1 ⊴ₗ (BimoduleCategory.middleAssocIso a.1 m d).inv ≫
            (BimoduleCategory.middleAssocIso b.1 (a.1 ⊙ₗ m) d).inv ≫
              (αₗ b.1 a.1 m).inv ⊵ᵣ d =
          (αₗ b.1 a.1 (m ⊙ᵣ d)).inv ≫ (BimoduleCategory.middleAssocIso (b.1 ⊗ a.1) m d).inv := by
        rw [← cancel_mono ((BimoduleCategory.middleAssocIso (b.1 ⊗ a.1) m d).hom ≫
          (αₗ b.1 a.1 (m ⊙ᵣ d)).hom)]
        simp only [Category.assoc]
        rw [← BimoduleCategory.pentagon_left b.1 a.1 m d,
          MonoidalRightAction.inv_hom_actionHomLeft_assoc]
        simp [BimoduleCategory.pentagon_left b.1 a.1 m d]
      simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
      rw [reassoc_of% h, BimoduleCategory.actionHomLeft_middleAssocIso_inv])

/-- The unit constraint of `z ↦ z ⊙ₗ -`. -/
def actCenterUnitIso : 𝟙 M ≅ M.actCenterObj (𝟙_ (Center C.carrier)) :=
  isoMk₂ (fun m => (λₗ m).symm)
    (fun {m m'} g => by
      change g ≫ (λₗ m').inv = (λₗ m).inv ≫ (𝟙_ C.carrier) ⊴ₗ g
      simp)
    (fun c m => by
      change 𝟙 (c ⊙ₗ m) ≫ c ⊴ₗ (λₗ m).inv =
        (λₗ (c ⊙ₗ m)).inv ≫ (αₗ (𝟙_ C.carrier) c m).inv ≫
          ((λ_ c).hom ≫ (ρ_ c).inv) ⊵ₗ m ≫ (αₗ c (𝟙_ C.carrier) m).hom
      simp [rightUnitor_inv_actionHomLeft])
    (fun m d => by
      change 𝟙 (m ⊙ᵣ d) ≫ (λₗ m).inv ⊵ᵣ d =
        (λₗ (m ⊙ᵣ d)).inv ≫ (BimoduleCategory.middleAssocIso (𝟙_ C.carrier) m d).inv
      rw [← cancel_mono ((λₗ m).hom ⊵ᵣ d), Category.id_comp,
        MonoidalRightAction.inv_hom_actionHomLeft]
      simp [← BimoduleCategory.triangle_left])

/-- A bimodule functor commutes with `z ⊙ₗ -`; for an endofunctor this is the half-braiding
of `z ⊙ₗ -`. -/
def actCenterBraidIso (z : Center C.carrier) (G : M ⟶ N) :
    M.actCenterObj z ≫ G ≅ G ≫ N.actCenterObj z :=
  isoMk₂ (fun m => ⟨δₗ G.toFunctor z.1 m, μₗ G.toFunctor z.1 m,
      δₗ_comp_μₗ _ _ _, μₗ_comp_δₗ _ _ _⟩)
    (fun {m m'} g => δₗ_naturality_right G.toFunctor z.1 g)
    (fun c m => by
      change (G.toFunctor.map ((αₗ z.1 c m).inv ≫ (z.2.β c).hom ⊵ₗ m ≫ (αₗ c z.1 m).hom) ≫
            δₗ G.toFunctor c (z.1 ⊙ₗ m)) ≫ c ⊴ₗ δₗ G.toFunctor z.1 m =
        δₗ G.toFunctor z.1 (c ⊙ₗ m) ≫ z.1 ⊴ₗ δₗ G.toFunctor c m ≫
          (αₗ z.1 c (G.toFunctor.obj m)).inv ≫ (z.2.β c).hom ⊵ₗ (G.toFunctor.obj m) ≫
            (αₗ c z.1 (G.toFunctor.obj m)).hom
      simp only [Functor.map_comp, Category.assoc]
      rw [← δₗ_associativity, δₗ_naturality_left_assoc, ← reassoc_of% δₗ_associativity_inv])
    (fun m d => by
      change (G.toFunctor.map (BimoduleCategory.middleAssocIso z.1 m d).inv ≫
            δᵣ G.toFunctor (z.1 ⊙ₗ m) d) ≫ δₗ G.toFunctor z.1 m ⊵ᵣ d =
        δₗ G.toFunctor z.1 (m ⊙ᵣ d) ≫ z.1 ⊴ₗ δᵣ G.toFunctor m d ≫
          (BimoduleCategory.middleAssocIso z.1 (G.toFunctor.obj m) d).inv
      have h := G.middle z.1 m d
      rw [← cancel_mono (BimoduleCategory.middleAssocIso z.1 (G.toFunctor.obj m) d).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [← h, ← Functor.map_comp_assoc, Iso.inv_hom_id]
      simp)

/-- The central object `z ⊙ₗ -`, its half-braiding given by the lineators. -/
def actCenterCentralObj (z : Center C.carrier) : Center (EndMonoidal M) :=
  ⟨M.actCenterObj z,
    { β := fun G => M.actCenterBraidIso z G
      monoidal := fun G H => BimoduleFunctor.hom_ext (by
        ext m
        change H.toFunctor.map (δₗ G.toFunctor z.1 m) ≫
            δₗ H.toFunctor z.1 (G.toFunctor.obj m) =
          𝟙 _ ≫ H.toFunctor.map (δₗ G.toFunctor z.1 m) ≫
            𝟙 _ ≫ δₗ H.toFunctor z.1 (G.toFunctor.obj m) ≫ 𝟙 _
        simp)
      naturality := fun {G H} η => BimoduleFunctor.hom_ext (by
        ext m
        exact (η.2.1 z.1 m).symm) }⟩

/-- The functor `z ↦ z ⊙ₗ -` to the centre. -/
def leftCentre : Center C.carrier ⥤ Center (EndMonoidal M) where
  obj z := M.actCenterCentralObj z
  map f :=
    { f := M.actCenterMap f
      comm := fun G => BimoduleFunctor.hom_ext (by
        ext m
        exact δₗ_naturality_left G.toFunctor f.f m) }
  map_id z := Center.ext _ _ (M.actCenter.map_id z)
  map_comp f g := Center.ext _ _ (M.actCenter.map_comp f g)

/-- The unit constraint in the centre. -/
def leftCentreεIso : 𝟙_ (Center (EndMonoidal M)) ≅ M.leftCentre.obj (𝟙_ _) :=
  haveI : IsIso (Center.Hom.f (X := 𝟙_ (Center (EndMonoidal M))) (Y := M.leftCentre.obj (𝟙_ _))
      ⟨M.actCenterUnitIso.hom, fun G => BimoduleFunctor.hom_ext (by
        ext m
        change G.toFunctor.map (λₗ m).inv ≫ δₗ G.toFunctor (𝟙_ C.carrier) m =
          (𝟙 _ ≫ 𝟙 _) ≫ (λₗ (G.toFunctor.obj m)).inv
        simp)⟩) := inferInstanceAs (IsIso M.actCenterUnitIso.hom)
  Center.isoMk ⟨M.actCenterUnitIso.hom, _⟩

/-- The tensorator in the centre. -/
def leftCentreμIso (a b : Center C.carrier) :
    M.leftCentre.obj a ⊗ M.leftCentre.obj b ≅ M.leftCentre.obj (a ⊗ b) :=
  haveI : IsIso (Center.Hom.f (X := M.leftCentre.obj a ⊗ M.leftCentre.obj b)
      (Y := M.leftCentre.obj (a ⊗ b))
      ⟨(M.actCenterTensorIso a b).hom, fun G => BimoduleFunctor.hom_ext (by
        ext m
        change G.toFunctor.map ((αₗ b.1 a.1 m).inv ≫ (b.2.β a.1).hom ⊵ₗ m) ≫
            δₗ G.toFunctor (a.1 ⊗ b.1) m =
          (𝟙 _ ≫ δₗ G.toFunctor b.1 (a.1 ⊙ₗ m) ≫ 𝟙 _ ≫ b.1 ⊴ₗ δₗ G.toFunctor a.1 m ≫ 𝟙 _) ≫
            (αₗ b.1 a.1 (G.toFunctor.obj m)).inv ≫ (b.2.β a.1).hom ⊵ₗ G.toFunctor.obj m
        simp only [Category.id_comp, Category.comp_id, Category.assoc, Functor.map_comp]
        rw [δₗ_naturality_left, ← reassoc_of% δₗ_associativity_inv])⟩) :=
    inferInstanceAs (IsIso (M.actCenterTensorIso a b).hom)
  Center.isoMk ⟨(M.actCenterTensorIso a b).hom, _⟩

/-- The left centre functor is monoidal. -/
instance leftCentreMonoidal : M.leftCentre.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := M.leftCentreεIso
      μIso := M.leftCentreμIso
      μIso_hom_natural_left := fun {a a'} f b => Center.ext _ _ (BimoduleFunctor.hom_ext (by
        ext m
        change b.1 ⊴ₗ (f.f ⊵ₗ m) ≫ (αₗ b.1 a'.1 m).inv ≫ (b.2.β a'.1).hom ⊵ₗ m =
          ((αₗ b.1 a.1 m).inv ≫ (b.2.β a.1).hom ⊵ₗ m) ≫ (f.f ▷ b.1) ⊵ₗ m
        have h := congrArg (fun t => t ⊵ₗ m) (b.2.naturality f.f)
        simp only [MonoidalLeftAction.comp_actionHomLeft] at h
        rw [Category.assoc, ← h]
        simp [MonoidalLeftAction.whiskerLeft_actionHomLeft]))
      μIso_hom_natural_right := fun {b b'} a f => Center.ext _ _ (BimoduleFunctor.hom_ext (by
        ext m
        change f.f ⊵ₗ (a.1 ⊙ₗ m) ≫ (αₗ b'.1 a.1 m).inv ≫ (b'.2.β a.1).hom ⊵ₗ m =
          ((αₗ b.1 a.1 m).inv ≫ (b.2.β a.1).hom ⊵ₗ m) ≫ (a.1 ◁ f.f) ⊵ₗ m
        have h := congrArg (fun t => t ⊵ₗ m) (f.comm a.1)
        simp only [MonoidalLeftAction.comp_actionHomLeft] at h
        rw [Category.assoc, ← h]
        simp [MonoidalLeftAction.actionHomLeft_action]))
      associativity := fun a b c => Center.ext _ _ (BimoduleFunctor.hom_ext (by
        ext m
        change c.1 ⊴ₗ ((αₗ b.1 a.1 m).inv ≫ (b.2.β a.1).hom ⊵ₗ m) ≫
            ((αₗ c.1 (a.1 ⊗ b.1) m).inv ≫ (c.2.β (a.1 ⊗ b.1)).hom ⊵ₗ m) ≫
              (α_ a.1 b.1 c.1).hom ⊵ₗ m =
          𝟙 _ ≫ ((αₗ c.1 b.1 (a.1 ⊙ₗ m)).inv ≫ (c.2.β b.1).hom ⊵ₗ (a.1 ⊙ₗ m)) ≫
            (αₗ (b.1 ⊗ c.1) a.1 m).inv ≫
              ((α_ b.1 c.1 a.1).hom ≫ b.1 ◁ (c.2.β a.1).hom ≫ (α_ b.1 a.1 c.1).inv ≫
                (b.2.β a.1).hom ▷ c.1 ≫ (α_ a.1 b.1 c.1).hom) ⊵ₗ m
        have h : (c.1 ◁ (b.2.β a.1).hom ≫ (c.2.β (a.1 ⊗ b.1)).hom ≫ (α_ a.1 b.1 c.1).hom) =
            ((α_ c.1 b.1 a.1).inv ≫ (c.2.β b.1).hom ▷ a.1 ≫ (α_ b.1 c.1 a.1).hom ≫
              b.1 ◁ (c.2.β a.1).hom ≫ (α_ b.1 a.1 c.1).inv ≫
                (b.2.β a.1).hom ▷ c.1 ≫ (α_ a.1 b.1 c.1).hom) := by
          have h0 := c.2.naturality (b.2.β a.1).hom
          rw [c.2.monoidal b.1 a.1] at h0
          rw [reassoc_of% h0]
        refine Eq.trans ?_ ((congrArg (fun t => c.1 ⊴ₗ (αₗ b.1 a.1 m).inv ≫
          (αₗ c.1 (b.1 ⊗ a.1) m).inv ≫ t ⊵ₗ m) h).trans ?_) <;>
          simp [associator_hom_actionHomLeft, associator_inv_actionHomLeft]))
      left_unitality := fun a => Center.ext _ _ (BimoduleFunctor.hom_ext (by
        ext m
        change 𝟙 _ = a.1 ⊴ₗ (λₗ m).inv ≫
          ((αₗ a.1 (𝟙_ C.carrier) m).inv ≫ (a.2.β (𝟙_ C.carrier)).hom ⊵ₗ m) ≫ (λ_ a.1).hom ⊵ₗ m
        simp [Center.β_unit_hom, -MonoidalLeftAction.leftUnitor_actionHom]))
      right_unitality := fun a => Center.ext _ _ (BimoduleFunctor.hom_ext (by
        ext m
        change 𝟙 _ = (λₗ (a.1 ⊙ₗ m)).inv ≫
          ((αₗ (𝟙_ C.carrier) a.1 m).inv ≫ ((λ_ a.1).hom ≫ (ρ_ a.1).inv) ⊵ₗ m) ≫
            (ρ_ a.1).hom ⊵ₗ m
        simp [-MonoidalLeftAction.rightUnitor_actionHom])) }

/-- The tensorator of `w ↦ - ⊙ᵣ w`. -/
def actCenterRightTensorIso (a b : Center D.carrier) :
    M.actCenterRightObj a ≫ M.actCenterRightObj b ≅ M.actCenterRightObj (a ⊗ b) :=
  isoMk₂ (fun m => (αᵣ m a.1 b.1).symm)
    (fun {m m'} g => by
      change (g ⊵ᵣ a.1) ⊵ᵣ b.1 ≫ (αᵣ m' a.1 b.1).inv = (αᵣ m a.1 b.1).inv ≫ g ⊵ᵣ (a.1 ⊗ b.1)
      simp)
    (fun c m => by
      change ((BimoduleCategory.middleAssocIso c m a.1).hom ⊵ᵣ b.1 ≫
            (BimoduleCategory.middleAssocIso c (m ⊙ᵣ a.1) b.1).hom) ≫
          c ⊴ₗ (αᵣ m a.1 b.1).inv =
        (αᵣ (c ⊙ₗ m) a.1 b.1).inv ≫ (BimoduleCategory.middleAssocIso c m (a.1 ⊗ b.1)).hom
      rw [← cancel_epi (αᵣ (c ⊙ₗ m) a.1 b.1).hom, Iso.hom_inv_id_assoc, Category.assoc,
        ← reassoc_of% (BimoduleCategory.pentagon_right c m a.1 b.1)]
      simp)
    (fun m d => by
      change (((αᵣ m d a.1).inv ≫ m ⊴ᵣ (a.2.β d).inv ≫ (αᵣ m a.1 d).hom) ⊵ᵣ b.1 ≫
            (αᵣ (m ⊙ᵣ a.1) d b.1).inv ≫ (m ⊙ᵣ a.1) ⊴ᵣ (b.2.β d).inv ≫
              (αᵣ (m ⊙ᵣ a.1) b.1 d).hom) ≫ (αᵣ m a.1 b.1).inv ⊵ᵣ d =
        (αᵣ (m ⊙ᵣ d) a.1 b.1).inv ≫ (αᵣ m d (a.1 ⊗ b.1)).inv ≫
          m ⊴ᵣ (((((α_ d a.1 b.1).inv ≫ (a.2.β d).inv ▷ b.1) ≫ (α_ a.1 d b.1).hom) ≫
              a.1 ◁ (b.2.β d).inv) ≫ (α_ a.1 b.1 d).inv) ≫ (αᵣ m (a.1 ⊗ b.1) d).hom
      simp [actionHomRight_associator_hom, MonoidalRightAction.actionHomRight_associator_inv,
        MonoidalRightAction.action_actionHomRight])

/-- The unit constraint of `w ↦ - ⊙ᵣ w`. -/
def actCenterRightUnitIso : 𝟙 M ≅ M.actCenterRightObj (𝟙_ (Center D.carrier)) :=
  isoMk₂ (fun m => (ρᵣ m).symm)
    (fun {m m'} g => by
      change g ≫ (ρᵣ m').inv = (ρᵣ m).inv ≫ g ⊵ᵣ (𝟙_ D.carrier)
      simp)
    (fun c m => by
      change 𝟙 (c ⊙ₗ m) ≫ c ⊴ₗ (ρᵣ m).inv =
        (ρᵣ (c ⊙ₗ m)).inv ≫ (BimoduleCategory.middleAssocIso c m (𝟙_ D.carrier)).hom
      rw [← cancel_mono (c ⊴ₗ (ρᵣ m).hom), Category.id_comp,
        MonoidalLeftAction.actionHomRight_inv_hom]
      simp [BimoduleCategory.triangle_right])
    (fun m d => by
      change 𝟙 (m ⊙ᵣ d) ≫ (ρᵣ m).inv ⊵ᵣ d =
        (ρᵣ (m ⊙ᵣ d)).inv ≫ (αᵣ m d (𝟙_ D.carrier)).inv ≫
          m ⊴ᵣ ((ρ_ d).hom ≫ (λ_ d).inv) ≫ (αᵣ m (𝟙_ D.carrier) d).hom
      rw [← cancel_mono ((ρᵣ m).hom ⊵ᵣ d)]
      simp only [MonoidalRightAction.inv_hom_actionHomLeft, Category.assoc,
        MonoidalRightAction.actionHomRight_comp]
      rw [← MonoidalRightAction.actionHom_leftUnitor d m]
      simp [-MonoidalRightAction.actionHom_leftUnitor])

/-- A bimodule functor commutes with `- ⊙ᵣ w`; for an endofunctor this is the half-braiding
of `- ⊙ᵣ w`. -/
def actCenterRightBraidIso (w : Center D.carrier) (G : M ⟶ N) :
    M.actCenterRightObj w ≫ G ≅ G ≫ N.actCenterRightObj w :=
  isoMk₂ (fun m => ⟨δᵣ G.toFunctor m w.1, μᵣ G.toFunctor m w.1,
      δᵣ_comp_μᵣ _ _ _, μᵣ_comp_δᵣ _ _ _⟩)
    (fun {m m'} g => δᵣ_naturality_left G.toFunctor g w.1)
    (fun c m => by
      change (G.toFunctor.map (BimoduleCategory.middleAssocIso c m w.1).hom ≫
            δₗ G.toFunctor c (m ⊙ᵣ w.1)) ≫ c ⊴ₗ δᵣ G.toFunctor m w.1 =
        δᵣ G.toFunctor (c ⊙ₗ m) w.1 ≫ δₗ G.toFunctor c m ⊵ᵣ w.1 ≫
          (BimoduleCategory.middleAssocIso c (G.toFunctor.obj m) w.1).hom
      rw [Category.assoc]
      exact G.middle c m w.1)
    (fun m d => by
      change (G.toFunctor.map ((αᵣ m d w.1).inv ≫ m ⊴ᵣ (w.2.β d).inv ≫ (αᵣ m w.1 d).hom) ≫
            δᵣ G.toFunctor (m ⊙ᵣ w.1) d) ≫ δᵣ G.toFunctor m w.1 ⊵ᵣ d =
        δᵣ G.toFunctor (m ⊙ᵣ d) w.1 ≫ δᵣ G.toFunctor m d ⊵ᵣ w.1 ≫
          (αᵣ (G.toFunctor.obj m) d w.1).inv ≫ (G.toFunctor.obj m) ⊴ᵣ (w.2.β d).inv ≫
            (αᵣ (G.toFunctor.obj m) w.1 d).hom
      simp only [Functor.map_comp, Category.assoc]
      rw [← δᵣ_associativity, δᵣ_naturality_right_assoc, ← reassoc_of% δᵣ_associativity_inv])

/-- The central object `- ⊙ᵣ w`, its half-braiding given by the lineators. -/
def actCenterRightCentralObj (w : Center D.carrier) : Center (EndMonoidal M) :=
  ⟨M.actCenterRightObj w,
    { β := fun G => M.actCenterRightBraidIso w G
      monoidal := fun G H => BimoduleFunctor.hom_ext (by
        ext m
        change H.toFunctor.map (δᵣ G.toFunctor m w.1) ≫
            δᵣ H.toFunctor (G.toFunctor.obj m) w.1 =
          𝟙 _ ≫ H.toFunctor.map (δᵣ G.toFunctor m w.1) ≫
            𝟙 _ ≫ δᵣ H.toFunctor (G.toFunctor.obj m) w.1 ≫ 𝟙 _
        simp)
      naturality := fun {G H} η => BimoduleFunctor.hom_ext (by
        ext m
        exact (η.2.2 m w.1).symm) }⟩

/-- The functor `w ↦ - ⊙ᵣ w` to the centre. -/
def rightCentre : Center D.carrier ⥤ Center (EndMonoidal M) where
  obj w := M.actCenterRightCentralObj w
  map f :=
    { f := M.actCenterRightMap f
      comm := fun G => BimoduleFunctor.hom_ext (by
        ext m
        exact δᵣ_naturality_right G.toFunctor m f.f) }
  map_id z := Center.ext _ _ (M.actCenterRight.map_id z)
  map_comp f g := Center.ext _ _ (M.actCenterRight.map_comp f g)

/-- The unit constraint in the centre. -/
def rightCentreεIso : 𝟙_ (Center (EndMonoidal M)) ≅ M.rightCentre.obj (𝟙_ _) :=
  haveI : IsIso (Center.Hom.f (X := 𝟙_ (Center (EndMonoidal M))) (Y := M.rightCentre.obj (𝟙_ _))
      ⟨M.actCenterRightUnitIso.hom, fun G => BimoduleFunctor.hom_ext (by
        ext m
        change G.toFunctor.map (ρᵣ m).inv ≫ δᵣ G.toFunctor m (𝟙_ D.carrier) =
          (𝟙 _ ≫ 𝟙 _) ≫ (ρᵣ (G.toFunctor.obj m)).inv
        simp)⟩) := inferInstanceAs (IsIso M.actCenterRightUnitIso.hom)
  Center.isoMk ⟨M.actCenterRightUnitIso.hom, _⟩

/-- The tensorator in the centre. -/
def rightCentreμIso (a b : Center D.carrier) :
    M.rightCentre.obj a ⊗ M.rightCentre.obj b ≅ M.rightCentre.obj (a ⊗ b) :=
  haveI : IsIso (Center.Hom.f (X := M.rightCentre.obj a ⊗ M.rightCentre.obj b)
      (Y := M.rightCentre.obj (a ⊗ b))
      ⟨(M.actCenterRightTensorIso a b).hom, fun G => BimoduleFunctor.hom_ext (by
        ext m
        change G.toFunctor.map (αᵣ m a.1 b.1).inv ≫
            δᵣ G.toFunctor m (a.1 ⊗ b.1) =
          (𝟙 _ ≫ δᵣ G.toFunctor (m ⊙ᵣ a.1) b.1 ≫ 𝟙 _ ≫ δᵣ G.toFunctor m a.1 ⊵ᵣ b.1 ≫ 𝟙 _) ≫
            (αᵣ (G.toFunctor.obj m) a.1 b.1).inv
        simp)⟩) :=
    inferInstanceAs (IsIso (M.actCenterRightTensorIso a b).hom)
  Center.isoMk ⟨(M.actCenterRightTensorIso a b).hom, _⟩

/-- The right centre functor is monoidal. -/
instance rightCentreMonoidal : M.rightCentre.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := M.rightCentreεIso
      μIso := M.rightCentreμIso
      μIso_hom_natural_left := fun {a a'} f b => Center.ext _ _ (BimoduleFunctor.hom_ext (by
        ext m
        change (m ⊴ᵣ f.f) ⊵ᵣ b.1 ≫ (αᵣ m a'.1 b.1).inv =
          (αᵣ m a.1 b.1).inv ≫ m ⊴ᵣ (f.f ▷ b.1)
        simp [MonoidalRightAction.actionHomRight_whiskerRight]))
      μIso_hom_natural_right := fun {b b'} a f => Center.ext _ _ (BimoduleFunctor.hom_ext (by
        ext m
        change (m ⊙ᵣ a.1) ⊴ᵣ f.f ≫ (αᵣ m a.1 b'.1).inv =
          (αᵣ m a.1 b.1).inv ≫ m ⊴ᵣ (a.1 ◁ f.f)
        simp [MonoidalRightAction.action_actionHomRight]))
      associativity := fun a b c => Center.ext _ _ (BimoduleFunctor.hom_ext (by
        ext m
        change (αᵣ m a.1 b.1).inv ⊵ᵣ c.1 ≫ (αᵣ m (a.1 ⊗ b.1) c.1).inv ≫
              m ⊴ᵣ (α_ a.1 b.1 c.1).hom =
          𝟙 _ ≫ (αᵣ (m ⊙ᵣ a.1) b.1 c.1).inv ≫ (αᵣ m a.1 (b.1 ⊗ c.1)).inv
        simp [actionHomRight_associator_hom]))
      left_unitality := fun a => Center.ext _ _ (BimoduleFunctor.hom_ext (by
        ext m
        change 𝟙 _ = (ρᵣ m).inv ⊵ᵣ a.1 ≫ (αᵣ m (𝟙_ D.carrier) a.1).inv ≫ m ⊴ᵣ (λ_ a.1).hom
        simp))
      right_unitality := fun a => Center.ext _ _ (BimoduleFunctor.hom_ext (by
        ext m
        change 𝟙 _ = (ρᵣ (m ⊙ᵣ a.1)).inv ≫ (αᵣ m a.1 (𝟙_ D.carrier)).inv ≫ m ⊴ᵣ (ρ_ a.1).hom
        simp)) }

/-- `z ↦ z ⊙ₗ -` is braided. -/
instance leftCentreBraided : M.leftCentre.Braided where
  braided a b := Center.ext _ _ (BimoduleFunctor.hom_ext (by
    ext m
    change ((αₗ b.1 a.1 m).inv ≫ (b.2.β a.1).hom ⊵ₗ m) ≫ (a.2.β b.1).hom ⊵ₗ m =
      ((αₗ b.1 a.1 m).inv ≫ (b.2.β a.1).hom ⊵ₗ m ≫ (αₗ a.1 b.1 m).hom) ≫
        (αₗ a.1 b.1 m).inv ≫ (a.2.β b.1).hom ⊵ₗ m
    simp))

/-- `w ↦ - ⊙ᵣ w` is braided from the reversed braiding. -/
@[instance_reducible]
def rightCentreBraided :
    @Functor.Braided _ _ _ (reverseBraiding (Center D.carrier)) (Center (EndMonoidal M)) _ _ _
      M.rightCentre :=
  have key : ∀ a b : Center D.carrier,
      Functor.LaxMonoidal.μ M.rightCentre a b ≫ M.rightCentre.map (β_ b a).inv =
        (β_ (M.rightCentre.obj a) (M.rightCentre.obj b)).hom ≫
          Functor.LaxMonoidal.μ M.rightCentre b a := fun a b => by
    have e : (β_ b a).inv.f = (b.2.β a.1).inv := by
      have h : (b.2.β a.1).hom ≫ (β_ b a).inv.f = 𝟙 _ :=
        congrArg Center.Hom.f (β_ b a).hom_inv_id
      exact (Iso.inv_ext h).symm
    refine Center.ext _ _ (BimoduleFunctor.hom_ext ?_)
    ext m
    change (αᵣ m a.1 b.1).inv ≫ m ⊴ᵣ (β_ b a).inv.f =
      ((αᵣ m a.1 b.1).inv ≫ m ⊴ᵣ (b.2.β a.1).inv ≫ (αᵣ m b.1 a.1).hom) ≫
        (αᵣ m b.1 a.1).inv
    rw [e]
    simp
  letI : BraidedCategory (Center D.carrier) := reverseBraiding (Center D.carrier)
  { braided := key }

/-- The images of the two functors centralize each other. -/
theorem centralize_leftCentre_rightCentre (z : Center C.carrier) (w : Center D.carrier) :
    Centralize (M.leftCentre.obj z) (M.rightCentre.obj w) :=
  Center.ext _ _ (BimoduleFunctor.hom_ext (by
    ext m
    change (BimoduleCategory.middleAssocIso z.1 m w.1).hom ≫
        (BimoduleCategory.middleAssocIso z.1 m w.1).inv = 𝟙 _
    rw [Iso.hom_inv_id]))

end FinBimodCat

end TensorCat
