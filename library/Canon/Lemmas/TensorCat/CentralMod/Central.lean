import Canon.Lemmas.CategoryTheory.KaroubiCenter
import Canon.Lemmas.TensorCat.CentralMod.Fusion
import Canon.TensorCat.Centralizer

/-!
# The central lift of the objects that centralize a central algebra

Let `L` be a commutative algebra of the Drinfeld centre of `M` and `G : D ⥤ Z(M)` a functor
whose values centralize `L`.  The half-braiding of `G d` is then natural for all morphisms of
free modules over the underlying algebra of `L`, so the free module on `G d` is an object of
the Drinfeld centre of the modules: this is the functor `TensorCat.CentralMod.central G h`,
monoidal when `G` is, and braided when `G` is.  It is the functor
`Z(M)_L⁰ ⟶ Z(Rep_M(L))` of Davydov–Müger–Nikshych–Ostrik, §3.4, on free local modules.
-/

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory MonObj
open scoped CategoryTheory.Obj

universe w v₁ v u₁ u

noncomputable section

namespace TensorCat

namespace CentralMod

open DrinfeldCenter
open FreeMod (of inc)

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] {L : DrinfeldCenter M} [MonObj L]

/-- The half-braiding of an object that centralizes `L` is natural for all morphisms of free
modules over the underlying algebra of `L`. -/
theorem whiskerLeft_comp_inc_halfBraiding {T : DrinfeldCenter M} (hT : Centralize T L)
    {W W' : FreeMod ((forget M).obj L)} (g : W ⟶ W') :
    (of ((forget M).obj T) : FreeMod ((forget M).obj L)) ◁ g ≫
        inc (halfBraiding T W'.obj).hom =
      (inc (halfBraiding T W.obj).hom :
          (of ((forget M).obj T) : FreeMod ((forget M).obj L)) ⊗ W ⟶ W ⊗ of ((forget M).obj T)) ≫
        g ▷ (of ((forget M).obj T) : FreeMod ((forget M).obj L)) := by
  have hc : (halfBraiding T ((forget M).obj L)).hom ≫
      (halfBraiding L ((forget M).obj T)).hom = 𝟙 _ :=
    ((forget M).map_comp (β_ T L).hom (β_ L T).hom).symm.trans
      ((congrArg (forget M).map hT).trans ((forget M).map_id _))
  ext
  simp only [FreeMod.comp_inc_hom, FreeMod.inc_comp_hom, whiskerLeft_hom, whiskerRight_hom,
    slide, tensorObj_obj, Category.assoc]
  rw [← halfBraiding_naturality_assoc, halfBraiding_tensor]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hc]
  simp

variable [IsCommMonObj L]

/-- The half-braiding of the free module on an object that centralizes `L`. -/
def liftHalfBraiding {T : DrinfeldCenter M} (hT : Centralize T L) :
    HalfBraiding (of ((forget M).obj T) : FreeMod ((forget M).obj L)) where
  β W := FreeMod.incIso (halfBraiding T W.obj)
  monoidal U U' := by
    simp only [FreeMod.incIso_hom, associator_eq, FreeMod.incIso_inv, inc_whiskerRight,
      whiskerLeft_inc, ← FreeMod.inc_comp]
    exact congrArg _ (halfBraiding_tensor T U.obj U'.obj)
  naturality f := whiskerLeft_comp_inc_halfBraiding hT f

variable {D : Type u₁} [Category.{v₁} D] (G : D ⥤ DrinfeldCenter M)
  (h : ∀ d, Centralize (G.obj d) L)

variable (L) in
/-- The composite of `G` with the forgetful functor and the free module functor. -/
abbrev freeComp : D ⥤ FreeMod ((forget M).obj L) :=
  G ⋙ forget M ⋙ FreeMod.free ((forget M).obj L)

/-- The half-braidings of the free modules are natural along the morphisms of `D`. -/
private theorem lift_map {p q : D} (f : p ⟶ q) (U : FreeMod ((forget M).obj L)) :
    (freeComp L G).map f ▷ U ≫ ((liftHalfBraiding (h q)).β U).hom =
      ((liftHalfBraiding (h p)).β U).hom ≫ U ◁ (freeComp L G).map f := by
  change (inc ((forget M).map (G.map f)) :
        (of ((forget M).obj (G.obj p)) : FreeMod ((forget M).obj L)) ⟶ of _) ▷ U ≫
      inc (halfBraiding (G.obj q) U.obj).hom =
    inc (halfBraiding (G.obj p) U.obj).hom ≫ U ◁ (inc ((forget M).map (G.map f)) :
        (of ((forget M).obj (G.obj p)) : FreeMod ((forget M).obj L)) ⟶ of _)
  rw [inc_whiskerRight, whiskerLeft_inc, ← FreeMod.inc_comp, ← FreeMod.inc_comp]
  exact congrArg _ (halfBraiding_comm (G.map f) U.obj)

/-- The lift of `G` to the Drinfeld centre of the free modules. -/
def centerFunctor : D ⥤ Center (FreeMod ((forget M).obj L)) :=
  Center.liftFunctor (freeComp L G) (fun d => liftHalfBraiding (h d)) (lift_map G h)

section Monoidal

variable [MonoidalCategory D] [G.Monoidal]

/-- The unit morphism of the composite functor is given by that of `G`. -/
private theorem freeComp_ε :
    Functor.LaxMonoidal.ε (freeComp L G) =
      (inc ((forget M).map (Functor.LaxMonoidal.ε G)) :
        (of (𝟙_ M) : FreeMod ((forget M).obj L)) ⟶ of ((forget M).obj (G.obj (𝟙_ D)))) := by
  rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε, free_ε]
  change (𝟙 _ ≫ FreeMod.inc (𝟙 (𝟙_ M))) ≫ FreeMod.inc _ = _
  rw [FreeMod.inc_id, Category.comp_id, Category.id_comp]

/-- The tensor morphism of the composite functor is given by that of `G`. -/
private theorem freeComp_μ (p q : D) :
    Functor.LaxMonoidal.μ (freeComp L G) p q =
      (inc ((forget M).map (Functor.LaxMonoidal.μ G p q)) :
        (of ((forget M).obj (G.obj p) ⊗ (forget M).obj (G.obj q)) :
          FreeMod ((forget M).obj L)) ⟶ of ((forget M).obj (G.obj (p ⊗ q)))) := by
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, free_μ]
  change (𝟙 _ ≫ FreeMod.inc (𝟙 _)) ≫ FreeMod.inc _ = _
  rw [FreeMod.inc_id, Category.comp_id, Category.id_comp]
  rfl

/-- The half-braidings are compatible with the unit morphism. -/
private theorem lift_ε (U : FreeMod ((forget M).obj L)) :
    Functor.LaxMonoidal.ε (freeComp L G) ▷ U ≫ ((liftHalfBraiding (h (𝟙_ D))).β U).hom =
      ((𝟙_ (Center (FreeMod ((forget M).obj L)))).2.β U).hom ≫
        U ◁ Functor.LaxMonoidal.ε (freeComp L G) := by
  have key : ∀ (X U₀ : M) (e : 𝟙_ M ⟶ X) (σ : X ⊗ U₀ ⟶ U₀ ⊗ X),
      e ▷ U₀ ≫ σ = ((λ_ U₀).hom ≫ (ρ_ U₀).inv) ≫ U₀ ◁ e →
      (inc e : 𝟙_ (FreeMod ((forget M).obj L)) ⟶ of X) ▷ (of U₀) ≫ inc σ =
        ((λ_ (of U₀ : FreeMod ((forget M).obj L))).hom ≫
            (ρ_ (of U₀ : FreeMod ((forget M).obj L))).inv) ≫
          of U₀ ◁ (inc e : 𝟙_ (FreeMod ((forget M).obj L)) ⟶ of X) := by
    intro X U₀ e σ he
    rw [inc_whiskerRight, whiskerLeft_inc, leftUnitor_eq, rightUnitor_eq, FreeMod.incIso_hom,
      FreeMod.incIso_inv, ← FreeMod.inc_comp, ← FreeMod.inc_comp, ← FreeMod.inc_comp]
    exact congrArg _ he
  rw [freeComp_ε]
  exact key _ U.obj _ _ (halfBraiding_comm (Functor.LaxMonoidal.ε G) U.obj)

/-- The half-braidings are compatible with the tensor morphisms. -/
private theorem lift_μ (p q : D) (U : FreeMod ((forget M).obj L)) :
    Functor.LaxMonoidal.μ (freeComp L G) p q ▷ U ≫ ((liftHalfBraiding (h (p ⊗ q))).β U).hom =
      ((α_ ((freeComp L G).obj p) ((freeComp L G).obj q) U).hom ≫
        (freeComp L G).obj p ◁ ((liftHalfBraiding (h q)).β U).hom ≫
          (α_ ((freeComp L G).obj p) U ((freeComp L G).obj q)).inv ≫
            ((liftHalfBraiding (h p)).β U).hom ▷ (freeComp L G).obj q ≫
              (α_ U ((freeComp L G).obj p) ((freeComp L G).obj q)).hom) ≫
        U ◁ Functor.LaxMonoidal.μ (freeComp L G) p q := by
  have key : ∀ (P Q R U₀ : M) (e : P ⊗ Q ⟶ R) (σ : R ⊗ U₀ ⟶ U₀ ⊗ R) (σP : P ⊗ U₀ ⟶ U₀ ⊗ P)
      (σQ : Q ⊗ U₀ ⟶ U₀ ⊗ Q),
      e ▷ U₀ ≫ σ = ((α_ P Q U₀).hom ≫ P ◁ σQ ≫ (α_ P U₀ Q).inv ≫ σP ▷ Q ≫
        (α_ U₀ P Q).hom) ≫ U₀ ◁ e →
      (inc e : (of P ⊗ of Q : FreeMod ((forget M).obj L)) ⟶ of R) ▷ (of U₀) ≫ inc σ =
        ((α_ (of P : FreeMod ((forget M).obj L)) (of Q) (of U₀)).hom ≫
          of P ◁ (inc σQ : (of Q ⊗ of U₀ : FreeMod ((forget M).obj L)) ⟶ of U₀ ⊗ of Q) ≫
          (α_ (of P : FreeMod ((forget M).obj L)) (of U₀) (of Q)).inv ≫
          (inc σP : (of P ⊗ of U₀ : FreeMod ((forget M).obj L)) ⟶ of U₀ ⊗ of P) ▷ of Q ≫
          (α_ (of U₀ : FreeMod ((forget M).obj L)) (of P) (of Q)).hom) ≫
        of U₀ ◁ (inc e : (of P ⊗ of Q : FreeMod ((forget M).obj L)) ⟶ of R) := by
    intro P Q R U₀ e σ σP σQ he
    rw [associator_eq, associator_eq, associator_eq, FreeMod.incIso_hom, FreeMod.incIso_inv,
      FreeMod.incIso_hom, inc_whiskerRight, whiskerLeft_inc, whiskerLeft_inc, inc_whiskerRight,
      ← FreeMod.inc_comp, ← FreeMod.inc_comp, ← FreeMod.inc_comp, ← FreeMod.inc_comp,
      ← FreeMod.inc_comp, ← FreeMod.inc_comp]
    exact congrArg _ he
  rw [freeComp_μ]
  exact key _ _ _ U.obj _ _ _ _ (halfBraiding_comm (Functor.LaxMonoidal.μ G p q) U.obj)

/-- The lift is monoidal, with the structure morphisms of `G`. -/
instance centerFunctorMonoidal : (centerFunctor G h).Monoidal :=
  Center.liftFunctorMonoidal (freeComp L G) (fun d => liftHalfBraiding (h d)) (lift_map G h)
    (lift_ε G h) (lift_μ G h)

end Monoidal

section Braided

variable [MonoidalCategory D] [BraidedCategory D] [G.Braided]

/-- The composite functor takes the braiding of `D` to the half-braidings. -/
private theorem lift_braided (p q : D) :
    Functor.LaxMonoidal.μ (freeComp L G) p q ≫ (freeComp L G).map (β_ p q).hom =
      ((liftHalfBraiding (h p)).β ((freeComp L G).obj q)).hom ≫
        Functor.LaxMonoidal.μ (freeComp L G) q p := by
  rw [freeComp_μ, freeComp_μ]
  change inc ((forget M).map (Functor.LaxMonoidal.μ G p q)) ≫
      inc ((forget M).map (G.map (β_ p q).hom)) =
    inc (halfBraiding (G.obj p) ((forget M).obj (G.obj q))).hom ≫
      inc ((forget M).map (Functor.LaxMonoidal.μ G q p))
  exact (FreeMod.inc_comp _ _).symm.trans ((congrArg _ (((forget M).map_comp _ _).symm.trans
    ((congrArg (forget M).map (Functor.LaxBraided.braided (F := G) p q)).trans
      ((forget M).map_comp _ _)))).trans (FreeMod.inc_comp _ _))

/-- The lift is braided when `G` is. -/
instance centerFunctorBraided : (centerFunctor G h).Braided :=
  Center.liftFunctorBraided (freeComp L G) (fun d => liftHalfBraiding (h d)) (lift_map G h)
    (lift_ε G h) (lift_μ G h) (lift_braided G h)

end Braided

/-- The lift of `G` to the Drinfeld centre of the retracts of free modules. -/
def central : D ⥤ DrinfeldCenter (ProjMod ((forget M).obj L)) :=
  centerFunctor G h ⋙ Karoubi.centerFunctor (FreeMod ((forget M).obj L))

/-- The lift to the centre of the retracts is monoidal when `G` is. -/
instance centralMonoidal [MonoidalCategory D] [G.Monoidal] : (central G h).Monoidal :=
  inferInstanceAs
    (centerFunctor G h ⋙ Karoubi.centerFunctor (FreeMod ((forget M).obj L))).Monoidal

/-- The lift to the centre of the retracts is braided when `G` is. -/
instance centralBraided [MonoidalCategory D] [BraidedCategory D] [G.Braided] :
    (central G h).Braided :=
  inferInstanceAs
    (centerFunctor G h ⋙ Karoubi.centerFunctor (FreeMod ((forget M).obj L))).Braided

section Linear

variable [Preadditive M] [MonoidalPreadditive M] [Preadditive D] [G.Additive]

/-- The lift to the centre of the retracts is additive when `G` is. -/
instance central_additive : (central G h).Additive where
  map_add {X Y f g} := DrinfeldCenter.hom_ext (by
    change (free L).map ((forget M).map (G.map (f + g))) =
      (free L).map ((forget M).map (G.map f)) + (free L).map ((forget M).map (G.map g))
    rw [Functor.map_add, Functor.map_add, Functor.map_add])

variable (k : Type w) [Field k] [Linear k M] [MonoidalLinear k M] [Linear k D] [G.Linear k]

/-- The lift to the centre of the retracts is linear when `G` is. -/
instance central_linear : (central G h).Linear k where
  map_smul {X Y} f c := DrinfeldCenter.hom_ext (by
    change (free L).map ((forget M).map (G.map (c • f))) =
      c • (free L).map ((forget M).map (G.map f))
    rw [Functor.map_smul, Functor.map_smul, Functor.map_smul])

end Linear

end CentralMod

end TensorCat

end
