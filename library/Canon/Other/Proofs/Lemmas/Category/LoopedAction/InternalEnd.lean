import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Internal morphisms out of an object for a right action

For a monoidal functor to endofunctors, that is a right action, and an object `O` on which acting
has a right adjoint `G`, the object `G O` is an algebra, the left factor of a product being
evaluated first. It acts from the left on every `G P`, and `G` commutes with acting by objects with
duals.

## Main definitions

* `Canon.RightActionEnd.algebra`: the algebra `G O`.
* `Canon.RightActionEnd.actOn`: its action on `G P`.
* `Canon.RightActionEnd.tauIso`: the projection formula `G P ⊗ c ≅ G (P acted on by c)`.
-/

open CategoryTheory MonoidalCategory ExactPairing

noncomputable section

namespace Canon.RightActionEnd

universe v u vE uE

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {E : Type uE} [Category.{vE} E]

attribute [local instance] endofunctorMonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {act : A ⥤ E ⥤ E} [act.Monoidal] {O : E} {G : E ⥤ A} (adj : act.flip.obj O ⊣ G)

/-- The evaluation of `G P` on `O`. -/
def ev (P : E) : (act.obj (G.obj P)).obj O ⟶ P :=
  adj.counit.app P

omit [MonoidalCategory A] [act.Monoidal] in
@[reassoc]
theorem map_ev {P Q : E} (f : P ⟶ Q) :
    (act.map (G.map f)).app O ≫ ev adj Q = ev adj P ≫ f :=
  adj.counit_naturality f

/-- The map into `G P` which a map out of an action on `O` gives. -/
def transpose {a : A} {P : E} (f : (act.obj a).obj O ⟶ P) : a ⟶ G.obj P :=
  adj.homEquiv a P f

omit [MonoidalCategory A] [act.Monoidal] in
@[reassoc]
theorem transpose_ev {a : A} {P : E} (f : (act.obj a).obj O ⟶ P) :
    (act.map (transpose adj f)).app O ≫ ev adj P = f :=
  (adj.homEquiv_counit a P (transpose adj f)).symm.trans ((adj.homEquiv a P).symm_apply_apply f)

include adj in
omit [MonoidalCategory A] [act.Monoidal] in
/-- Maps into `G P` agree if they agree after evaluation. -/
theorem hom_ext {a : A} {P : E} {f g : a ⟶ G.obj P}
    (h : (act.map f).app O ≫ ev adj P = (act.map g).app O ≫ ev adj P) : f = g :=
  (adj.homEquiv a P).symm.injective
    (((adj.homEquiv_counit a P f).trans h).trans (adj.homEquiv_counit a P g).symm)

omit [MonoidalCategory A] [act.Monoidal] in
theorem transpose_eq {a : A} {P : E} (f : a ⟶ G.obj P) :
    transpose adj ((act.map f).app O ≫ ev adj P) = f :=
  hom_ext adj (transpose_ev adj _)

/-- The map `G P ⊗ c ⟶ G (P acted on by c)`. -/
def tau (P : E) (c : A) : G.obj P ⊗ c ⟶ G.obj ((act.obj c).obj P) :=
  transpose adj ((δ act (G.obj P) c).app O ≫ (act.obj c).map (ev adj P))

@[reassoc]
theorem tau_ev (P : E) (c : A) :
    (act.map (tau adj P c)).app O ≫ ev adj ((act.obj c).obj P) =
      (δ act (G.obj P) c).app O ≫ (act.obj c).map (ev adj P) :=
  transpose_ev adj _

@[reassoc]
theorem tau_naturality_left {P Q : E} (f : P ⟶ Q) (c : A) :
    G.map f ▷ c ≫ tau adj Q c = tau adj P c ≫ G.map ((act.obj c).map f) :=
  hom_ext adj (by
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [tau_ev, ← δ_naturalityₗ_assoc, ← Functor.map_comp, map_ev, Functor.map_comp, map_ev,
      tau_ev_assoc])

@[reassoc]
theorem tau_naturality_right (P : E) {c c' : A} (g : c ⟶ c') :
    G.obj P ◁ g ≫ tau adj P c' = tau adj P c ≫ G.map ((act.map g).app P) :=
  hom_ext adj (by
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, tau_ev, map_ev, tau_ev_assoc]
    rw [← δ_naturalityᵣ_assoc, NatTrans.naturality])

@[reassoc]
theorem tau_unit (P : E) :
    tau adj P (𝟙_ A) ≫ G.map ((η act).app P) = (ρ_ (G.obj P)).hom :=
  hom_ext adj (by
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, map_ev, tau_ev_assoc]
    erw [(η act).naturality (ev adj P)]
    simp)

@[reassoc]
theorem tau_tensor (P : E) (c c' : A) :
    tau adj P c ▷ c' ≫ tau adj ((act.obj c).obj P) c' ≫ G.map ((μ act c c').app P) =
      (α_ (G.obj P) c c').hom ≫ tau adj P (c ⊗ c') :=
  hom_ext adj (by
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, map_ev, tau_ev, tau_ev_assoc]
    rw [← δ_naturalityₗ_assoc, ← Functor.map_comp_assoc, tau_ev, Functor.map_comp_assoc,
      obj_μ_inv_app]
    simp)

/-- The left action of `G O` on `G P`: the evaluation on `O` first, then that of `G P`. -/
def actOn (P : E) : G.obj O ⊗ G.obj P ⟶ G.obj P :=
  tau adj O (G.obj P) ≫ G.map (ev adj P)

@[reassoc]
theorem actOn_ev (P : E) :
    (act.map (actOn adj P)).app O ≫ ev adj P =
      (δ act (G.obj O) (G.obj P)).app O ≫ (act.obj (G.obj P)).map (ev adj O) ≫ ev adj P := by
  simp only [actOn, Functor.map_comp, NatTrans.comp_app, Category.assoc, map_ev, tau_ev_assoc]

@[reassoc]
theorem actOn_natural {P Q : E} (f : P ⟶ Q) :
    G.obj O ◁ G.map f ≫ actOn adj Q = actOn adj P ≫ G.map f := by
  simp only [actOn, tau_naturality_right_assoc, Category.assoc, ← Functor.map_comp, map_ev]

theorem actOn_assoc (P : E) :
    actOn adj O ▷ G.obj P ≫ actOn adj P =
      (α_ (G.obj O) (G.obj O) (G.obj P)).hom ≫ G.obj O ◁ actOn adj P ≫ actOn adj P :=
  hom_ext adj (by
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, actOn_ev]
    rw [← δ_naturalityₗ_assoc, ← Functor.map_comp_assoc, actOn_ev, ← δ_naturalityᵣ_assoc,
      Functor.map_comp_assoc, Functor.map_comp_assoc, ← NatTrans.naturality_assoc, actOn_ev,
      obj_μ_inv_app]
    simp)

/-- The unit of `G O`: the identity of `O`. -/
def one : 𝟙_ A ⟶ G.obj O :=
  transpose adj ((η act).app O)

@[reassoc]
theorem one_actOn (P : E) : one adj ▷ G.obj P ≫ actOn adj P = (λ_ (G.obj P)).hom :=
  hom_ext adj (by
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, actOn_ev]
    rw [← δ_naturalityₗ_assoc, ← Functor.map_comp_assoc, one, transpose_ev, obj_η_app]
    simp)

theorem actOn_one : G.obj O ◁ one adj ≫ actOn adj O = (ρ_ (G.obj O)).hom :=
  hom_ext adj (by
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, actOn_ev]
    rw [← δ_naturalityᵣ_assoc, ← NatTrans.naturality_assoc, one, transpose_ev]
    simp)

/-- The algebra of internal endomorphisms of `O`. -/
@[simps X]
def algebra : Mon A where
  X := G.obj O
  mon :=
    { one := one adj
      mul := actOn adj O
      one_mul := one_actOn adj O
      mul_one := actOn_one adj
      mul_assoc := actOn_assoc adj O }

/-- The inverse of `tau` at an object with a left dual: the dual acts and is contracted away. -/
def tauInv (P : E) (c : A) [HasLeftDual c] : G.obj ((act.obj c).obj P) ⟶ G.obj P ⊗ c :=
  (ρ_ _).inv ≫ _ ◁ η_ (ᘁc : A) c ≫ (α_ _ _ _).inv ≫
    (tau adj ((act.obj c).obj P) (ᘁc : A) ≫ G.map ((μ act c (ᘁc : A)).app P ≫
      (act.map (ε_ (ᘁc : A) c)).app P ≫ (η act).app P)) ▷ c

/-- The projection formula: `G` commutes with acting by an object with a left dual. -/
def tauIso (P : E) (c : A) [HasLeftDual c] : G.obj P ⊗ c ≅ G.obj ((act.obj c).obj P) where
  hom := tau adj P c
  inv := tauInv adj P c
  hom_inv_id := by
    have hd : tau adj P c ▷ (ᘁc : A) ≫ tau adj ((act.obj c).obj P) (ᘁc : A) ≫
        G.map ((μ act c (ᘁc : A)).app P ≫ (act.map (ε_ (ᘁc : A) c)).app P ≫ (η act).app P) =
          (α_ _ _ _).hom ≫ G.obj P ◁ ε_ (ᘁc : A) c ≫ (ρ_ _).hom := by
      simp only [Functor.map_comp]
      rw [tau_tensor_assoc, ← tau_naturality_right_assoc, tau_unit]
    rw [tauInv, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight, hd]
    calc _ = 𝟙 _ ⊗≫ G.obj P ◁ (c ◁ η_ (ᘁc : A) c ≫ (α_ _ _ _).inv ≫ ε_ (ᘁc : A) c ▷ c) ⊗≫ 𝟙 _ := by
          monoidal
      _ = _ := by rw [coevaluation_evaluation]; monoidal
  inv_hom_id := by
    have hz : (act.map (η_ (ᘁc : A) c)).app ((act.obj c).obj P) ≫
        (δ act (ᘁc : A) c).app ((act.obj c).obj P) ≫ (act.obj c).map ((μ act c (ᘁc : A)).app P ≫
          (act.map (ε_ (ᘁc : A) c)).app P ≫ (η act).app P) = (η act).app ((act.obj c).obj P) := by
      have h : c ◁ η_ (ᘁc : A) c ≫ (α_ _ _ _).inv ≫ ε_ (ᘁc : A) c ▷ c ≫ (λ_ c).hom =
          (ρ_ c).hom := by rw [coevaluation_evaluation_assoc]; simp
      have h' : (act.map (c ◁ η_ (ᘁc : A) c)).app P ≫ (act.map (α_ _ _ _).inv).app P ≫
          (act.map (ε_ (ᘁc : A) c ▷ c)).app P ≫ (act.map (λ_ c).hom).app P =
          (act.map (ρ_ c).hom).app P := by
        simp only [← NatTrans.comp_app, ← Functor.map_comp, h]
      simp [h']
    rw [tauInv]
    simp only [Category.assoc]
    rw [comp_whiskerRight, Category.assoc]
    erw [tau_naturality_left]
    have := tau_tensor adj ((act.obj c).obj P) (ᘁc : A) c
    rw [← cancel_mono (G.map ((δ act (ᘁc : A) c).app ((act.obj c).obj P)))] at this
    simp only [Category.assoc, ← Functor.map_comp, μ_δ_app] at this
    erw [Functor.map_id, Category.comp_id] at this
    rw [reassoc_of% this, Iso.inv_hom_id_assoc, tau_naturality_right_assoc, ← Functor.map_comp,
      ← Functor.map_comp, hz, tau_unit, Iso.inv_hom_id]

end Canon.RightActionEnd

end
