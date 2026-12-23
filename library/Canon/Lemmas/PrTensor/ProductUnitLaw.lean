/-
The unit law of a product of central algebras.
-/
import Canon.PrTensor.CentralProduct

/-!
# The unit law of a product of central algebras

A natural isomorphism of strong monoidal functors that is compatible with the tensor products is
compatible with the unit objects.  So in a presentation of a central algebra as a Deligne–Kelly
product the law on the unit objects follows from the other laws.

## Main results

* `PrTensor.unit_comp_eq_of_tensor`: the general fact, at the unit object.
* `PrTensor.CentralAlg.centralIso_unit_of_tensor`: the unit law of `PrTensor.CentralAlg.Product`
  from its naturality and its law on the tensor products.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u

/-- An isomorphism that is compatible with tensorators and left unitors at the unit object is
compatible with the units. -/
theorem unit_comp_eq_of_tensor {D : Type u} [Category.{v} D] [MonoidalCategory D]
    {f g f' g' : D} {eF : 𝟙_ D ⟶ f} {eG : 𝟙_ D ⟶ g} {mF : f ⊗ f ⟶ f'} {mG : g ⊗ g ⟶ g'}
    {lF : f' ⟶ f} {lG : g' ⟶ g} (φ : f ≅ g) {φ' : f' ⟶ g'} (_ : IsIso eG)
    (hF : (λ_ f).hom = eF ▷ f ≫ mF ≫ lF) (hG : (λ_ g).hom = eG ▷ g ≫ mG ≫ lG)
    (hm : mF ≫ φ' = (φ.hom ⊗ₘ φ.hom) ≫ mG) (hl : lF ≫ φ.hom = φ' ≫ lG) : eF ≫ φ.hom = eG := by
  have h1 : (eF ≫ φ.hom) ▷ g ≫ mG ≫ lG = (λ_ g).hom := by
    rw [← cancel_epi (𝟙_ D ◁ φ.hom)]
    calc 𝟙_ D ◁ φ.hom ≫ (eF ≫ φ.hom) ▷ g ≫ mG ≫ lG =
          eF ▷ f ≫ ((φ.hom ⊗ₘ φ.hom) ≫ mG) ≫ lG := by
          rw [← Category.assoc, whisker_exchange, comp_whiskerRight, tensorHom_def]
          simp only [Category.assoc]
      _ = (eF ▷ f ≫ mF ≫ lF) ≫ φ.hom := by rw [← hm]; simp only [Category.assoc, hl]
      _ = 𝟙_ D ◁ φ.hom ≫ (λ_ g).hom := by rw [← hF, leftUnitor_naturality]
  have : Mono (mG ≫ lG) := by
    rw [(IsIso.eq_inv_comp (eG ▷ g)).2 hG.symm]
    infer_instance
  have h2 : (eF ≫ φ.hom) ▷ g = eG ▷ g := (cancel_mono (mG ≫ lG)).1 (h1.trans hG)
  rw [← whiskerRight_iff, ← cancel_mono (g ◁ eG), ← whisker_exchange, h2, whisker_exchange]

variable {k : Type u} [Field k] {X X' XX Y Y' YY : BrTensCat k}

/-- In a presentation of a central algebra as a product, the compatibility of the isomorphisms of
central functors with the unit objects follows from their naturality and their compatibility with
the tensor products. -/
theorem CentralAlg.centralIso_unit_of_tensor {C : CentralAlg X Y} {C' : CentralAlg X' Y'}
    {PX : BrTensCat.Product X X' XX} {PY : BrTensCat.Product Y Y' YY} {E : CentralAlg XX YY}
    (T : TensCat.Product C.toTensCat C'.toTensCat E.toTensCat)
    (φ : ∀ (p : X.carrier × Y.bop.carrier) (p' : X'.carrier × Y'.bop.carrier),
      T.functor.obj ((C.functor.obj p).1, (C'.functor.obj p').1) ≅
        (E.functor.obj (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))).1)
    (hn : ∀ {p q : X.carrier × Y.bop.carrier} {p' q' : X'.carrier × Y'.bop.carrier}
      (f : p ⟶ q) (f' : p' ⟶ q'),
      T.functor.map (Prod.mkHom (C.functor.map f).f (C'.functor.map f').f) ≫ (φ q q').hom =
        (φ p p').hom ≫ (E.functor.map (Prod.mkHom (PX.functor.map (Prod.mkHom f.1 f'.1))
          (PY.functor.map (Prod.mkHom f.2 f'.2)))).f)
    (ht : ∀ (p q : X.carrier × Y.bop.carrier) (p' q' : X'.carrier × Y'.bop.carrier),
      μ T.functor ((C.functor.obj p).1, (C'.functor.obj p').1)
          ((C.functor.obj q).1, (C'.functor.obj q').1) ≫
        T.functor.map (Prod.mkHom (μ C.functor p q).f (μ C'.functor p' q').f) ≫
          (φ (p ⊗ q) (p' ⊗ q')).hom =
      ((φ p p').hom ⊗ₘ (φ q q').hom) ≫
        (μ E.functor (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))
            (PX.functor.obj (q.1, q'.1), PY.functor.obj (q.2, q'.2))).f ≫
          (E.functor.map (Prod.mkHom (μ PX.functor (p.1, p'.1) (q.1, q'.1))
            (μ PY.functor (p.2, p'.2) (q.2, q'.2)))).f) :
    ε T.functor ≫ T.functor.map (Prod.mkHom (ε C.functor).f (ε C'.functor).f) ≫
        (φ (𝟙_ (X.carrier × Y.bop.carrier)) (𝟙_ (X'.carrier × Y'.bop.carrier))).hom =
      (ε E.functor).f ≫ (E.functor.map (Prod.mkHom (ε PX.functor) (ε PY.functor))).f := by
  let F := ((C.functor ⋙ Center.forget _).prod (C'.functor ⋙ Center.forget _)) ⋙ T.functor
  let G := (PX.functor.prod PY.functor) ⋙ E.functor ⋙ Center.forget _
  have heF : ε F = ε T.functor ≫ T.functor.map (Prod.mkHom (ε C.functor).f (ε C'.functor).f) :=
    congrArg₂ (fun f f' => ε T.functor ≫ T.functor.map (Prod.mkHom f f')) (Category.id_comp _)
      (Category.id_comp _)
  have heG : ε G =
      (ε E.functor).f ≫ (E.functor.map (Prod.mkHom (ε PX.functor) (ε PY.functor))).f :=
    congrArg (fun f => f ≫ (E.functor.map (Prod.mkHom (ε PX.functor) (ε PY.functor))).f)
      (Category.id_comp _)
  have hmF : μ F (𝟙_ _) (𝟙_ _) = μ T.functor _ _ ≫ T.functor.map
      (Prod.mkHom (μ C.functor (𝟙_ _) (𝟙_ _)).f (μ C'.functor (𝟙_ _) (𝟙_ _)).f) :=
    congrArg₂ (fun f f' => μ T.functor _ _ ≫ T.functor.map (Prod.mkHom f f'))
      (Category.id_comp _) (Category.id_comp _)
  have hmG : μ G (𝟙_ _) (𝟙_ _) = (μ E.functor _ _).f ≫
      (E.functor.map (Prod.mkHom (μ PX.functor (𝟙_ _) (𝟙_ _)) (μ PY.functor (𝟙_ _) (𝟙_ _)))).f :=
    congrArg (fun f => f ≫ (E.functor.map
      (Prod.mkHom (μ PX.functor (𝟙_ _) (𝟙_ _)) (μ PY.functor (𝟙_ _) (𝟙_ _)))).f)
      (Category.id_comp _)
  have key := unit_comp_eq_of_tensor (φ (𝟙_ _) (𝟙_ _)) (φ' := (φ (𝟙_ _ ⊗ 𝟙_ _) (𝟙_ _ ⊗ 𝟙_ _)).hom)
    (inferInstanceAs (IsIso (Functor.Monoidal.εIso G).hom))
    (Functor.LaxMonoidal.left_unitality F (𝟙_ _)) (Functor.LaxMonoidal.left_unitality G (𝟙_ _))
    ((congrArg (· ≫ (φ (𝟙_ _ ⊗ 𝟙_ _) (𝟙_ _ ⊗ 𝟙_ _)).hom) hmF).trans ((Category.assoc _ _ _).trans
      ((ht (𝟙_ _) (𝟙_ _) (𝟙_ _) (𝟙_ _)).trans (congrArg (_ ≫ ·) hmG.symm))))
    (hn (λ_ (𝟙_ _)).hom (λ_ (𝟙_ _)).hom)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) heF.symm).trans (key.trans heG))

end PrTensor
