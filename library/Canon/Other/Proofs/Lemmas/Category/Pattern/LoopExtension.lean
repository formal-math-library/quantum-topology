import Canon.Other.Proofs.Lemmas.Category.Pattern.JumpNatural
import Canon.Other.Proofs.Lemmas.Category.Pattern.LoopModules

/-!
# Loop operations at every object

Natural operations on the maps out of products agree if they agree when the first object is
compact, so those which obey the relations of loops round the handles of a gluing pattern are, at
every object, the extended jumps followed by exactly one action of the algebra of the pattern.

See more: Ben-Zvi, Brochier, Jordan, *Integrating quantum groups over surfaces*, Section 5.2.

## Main results

* `Canon.loop_ext_of_compact`
* `Canon.IsPatternAlgebra.loop_eq_jumpIso`
-/

open CategoryTheory Limits MonoidalCategory MonObj

noncomputable section

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [IsLocallyFinitelyPresentable.{v} C] [∀ X : C, PreservesColimitsOfSize.{v, v} (tensorLeft X)]

/-- Natural operations on maps out of products agree if they agree when the first object is
compact. -/
theorem loop_ext_of_compact {N : C} {θ θ' : ∀ x y : C, (x ⊗ y ⟶ N) → (x ⊗ y ⟶ N)}
    (hθ : ∀ {x x' : C} (f : x ⟶ x') (y : C) (g : x' ⊗ y ⟶ N),
      θ x y (f ▷ y ≫ g) = f ▷ y ≫ θ x' y g)
    (hθ' : ∀ {x x' : C} (f : x ⟶ x') (y : C) (g : x' ⊗ y ⟶ N),
      θ' x y (f ▷ y ≫ g) = f ▷ y ≫ θ' x' y g)
    (h : ∀ x : C, IsFinitelyPresentable.{v} x → ∀ y f, θ x y f = θ' x y f) (x y : C)
    (f : x ⊗ y ⟶ N) : θ x y f = θ' x y f := by
  have : PreservesColimitsOfSize.{v, v} (tensorRight y) :=
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight y)
  let j := smallCompacts (C := C)
  refine (isColimitOfPreserves (tensorRight y) (j.denseAt x)).hom_ext fun b => ?_
  have hb : ((Functor.LeftExtension.mk (𝟭 C) j.rightUnitor.inv).coconeAt x).ι.app b = b.hom :=
    Category.id_comp b.hom
  simp only [Functor.mapCocone_ι_app, hb]
  show b.hom ▷ y ≫ θ x y f = b.hom ▷ y ≫ θ' x y f
  rw [← hθ, ← hθ', h _ (isFinitelyPresentable_smallCompacts _)]

namespace IsPatternAlgebra

variable {n : ℕ} {F : CoendAlgebra C} {a : Mon C} {e : Fin n → (F.toMon ⟶ a)}
  (hd : ∀ x : C, IsFinitelyPresentable.{v} x → Nonempty (HasLeftDual x))

/-- An operation which is the jump followed by an action on objects with left duals is, at every
object, the extended jump followed by it. -/
theorem loop_eq_jumpIso {N : C} {θ : ∀ x y : C, (x ⊗ y ⟶ N) → (x ⊗ y ⟶ N)} (i : Fin n)
    (act : a.X ⊗ N ⟶ N)
    (hθ : ∀ {x x' : C} (f : x ⟶ x') (y : C) (g : x' ⊗ y ⟶ N),
      θ x y (f ▷ y ≫ g) = f ▷ y ≫ θ x' y g)
    (h : ∀ (V x : C) [ExactPairing V x] (y : C) (f : x ⊗ y ⟶ N),
      θ x y f = (F.pairJump V x ≫ (e i).hom ▷ x) ▷ y ≫ (α_ _ _ _).hom ≫ a.X ◁ f ≫ act)
    (x y : C) (f : x ⊗ y ⟶ N) :
    θ x y f = freeModuleValue a ((CoendAlgebra.jumpIso (e i) hd).hom.app x) ▷ y ≫
      (α_ _ _ _).hom ≫ a.X ◁ f ≫ act := by
  refine loop_ext_of_compact hθ (θ' := fun x y f =>
    freeModuleValue a ((CoendAlgebra.jumpIso (e i) hd).hom.app x) ▷ y ≫
      (α_ _ _ _).hom ≫ a.X ◁ f ≫ act) (fun {x x'} g y q => ?_) (fun x hx y f => ?_) x y f
  · have hn : g ≫ freeModuleValue a ((CoendAlgebra.jumpIso (e i) hd).hom.app x') =
        freeModuleValue a ((CoendAlgebra.jumpIso (e i) hd).hom.app x) ≫ a.X ◁ g := by
      have hnat := congrArg (fun s => freeModuleValue a s)
        ((CoendAlgebra.jumpIso (e i) hd).hom.naturality g)
      conv_lhs at hnat => rw
          [← freeModuleExtend_value a ((CoendAlgebra.jumpIso (e i) hd).hom.app x'),
        map_comp_freeModuleExtend, freeModuleValue_extend]
      conv_rhs at hnat => rw
          [← freeModuleExtend_value a ((CoendAlgebra.jumpIso (e i) hd).hom.app x),
        freeModuleExtend_comp_map, freeModuleValue_extend]
      exact hnat
    simp only [whiskerLeft_comp, Category.assoc]
    rw [← comp_whiskerRight_assoc, hn, comp_whiskerRight_assoc,
      associator_naturality_middle_assoc]
  · obtain ⟨d⟩ := hd x hx
    rw [h (ᘁx) x y f, CoendAlgebra.jumpIso_app (e i) hd (ᘁx) x, CoendAlgebra.freeJump,
      freeModuleValue_extend]

end IsPatternAlgebra

end Canon

end
