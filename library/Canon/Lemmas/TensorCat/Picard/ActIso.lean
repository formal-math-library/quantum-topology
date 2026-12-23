/-
Isomorphisms of the two functors of alpha-induction.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.OfTensor
import Canon.Lemmas.FurtherNotions.FluxSectors.Balancing
import Canon.Lemmas.TensorCat.Picard.ActFunctor

/-!
# Isomorphisms of the two functors of alpha-induction

A module category `M` over a braided category `C` has two tensor functors from `C` to its dual
category, and both send `b` to `b ⊙ -`.

* `TensorCat.SemisimpleModuleCat.ActIso M F`: the isomorphisms of one of them with the other one
  after `F`, as tensor functors.
* `TensorCat.SemisimpleModuleCat.ActIso.ofComponents`: their components are isomorphisms
  `b ⊙ m ≅ F(b) ⊙ m`.
* `TensorCat.SemisimpleModuleCat.ActIso.self`: the double braidings are one for `M = C`.
-/

noncomputable section

namespace TensorCat.SemisimpleModuleCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction

open Functor.LaxMonoidal

universe w v u

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k}

/-- A family of isomorphisms `b ⊙ m ≅ F(b) ⊙ m` that is natural in `b` and `m` is natural in
`m`. -/
theorem family_naturality_right {M : SemisimpleModuleCat k C} {F : C.carrier ⥤ C.carrier}
    (t : ∀ (b : C.carrier) (m : M.carrier), b ⊙ₗ m ≅ F.obj b ⊙ₗ m)
    (hn : ∀ {b b' : C.carrier} {m m' : M.carrier} (f : b ⟶ b') (f' : m ⟶ m'),
      (f ⊙ₗₘ f') ≫ (t b' m').hom = (t b m).hom ≫ (F.map f ⊙ₗₘ f'))
    (b : C.carrier) {m m' : M.carrier} (g : m ⟶ m') :
    b ⊴ₗ g ≫ (t b m').hom = (t b m).hom ≫ F.obj b ⊴ₗ g := by
  simpa [MonoidalLeftAction.actionHom_def] using hn (𝟙 b) g

variable [BraidedCategory C.carrier]

/-- The isomorphisms of tensor functors of the first functor of alpha-induction with the second
after `F`. -/
abbrev ActIso (M : SemisimpleModuleCat k C) (F : C.carrier ⥤ C.carrier) [F.LaxMonoidal] :=
  { κ : M.minusAct ≅ F ⋙ M.plusAct // NatTrans.IsMonoidal κ.hom }

/-- Isomorphisms `b ⊙ m ≅ F(b) ⊙ m` that pass the objects of `C` by the braiding are an isomorphism
of the two functors. It is one of tensor functors when that at `b ⊗ b'`, which acts on the right as
`b` and then `b'`, is made from those at both. -/
def ActIso.ofComponents {M : SemisimpleModuleCat k C} {F : C.carrier ⥤ C.carrier} [F.Monoidal]
    (t : ∀ (b : C.carrier) (m : M.carrier), b ⊙ₗ m ≅ F.obj b ⊙ₗ m)
    (hn : ∀ {b b' : C.carrier} {m m' : M.carrier} (f : b ⟶ b') (f' : m ⟶ m'),
      (f ⊙ₗₘ f') ≫ (t b' m').hom = (t b m).hom ≫ (F.map f ⊙ₗₘ f'))
    (ha : ∀ (b a : C.carrier) (m : M.carrier), (t b (a ⊙ₗ m)).hom =
      (αₗ b a m).inv ≫ (β_ b a).hom ⊵ₗ m ≫ (αₗ a b m).hom ≫ a ⊴ₗ (t b m).hom ≫
        (αₗ a (F.obj b) m).inv ≫ (β_ a (F.obj b)).hom ⊵ₗ m ≫ (αₗ (F.obj b) a m).hom)
    (ht : ∀ (b b' : C.carrier) (m : M.carrier), (t (b ⊗ b') m).hom =
      (β_ b' b).inv ⊵ₗ m ≫ (αₗ b' b m).hom ≫ b' ⊴ₗ (t b m).hom ≫
        (αₗ b' (F.obj b) m).inv ≫ (β_ b' (F.obj b)).hom ⊵ₗ m ≫ (αₗ (F.obj b) b' m).hom ≫
          F.obj b ⊴ₗ (t b' m).hom ≫ (αₗ (F.obj b) (F.obj b') m).inv ≫ μ F b b' ⊵ₗ m) :
    ActIso M F where
  val := NatIso.ofComponents (fun b => Iso.mop
    (ModuleEnd.isoMk (F := (M.minusAct.obj b).unmop) (G := (M.plusAct.obj (F.obj b)).unmop)
      (NatIso.ofComponents (fun m => t b m) fun g => family_naturality_right t hn b g)
      fun a m => by
        change ((αₗ b a m).inv ≫ (β_ b a).hom ⊵ₗ m ≫ (αₗ a b m).hom) ≫ a ⊴ₗ (t b m).hom =
          (t b (a ⊙ₗ m)).hom ≫ (αₗ (F.obj b) a m).inv ≫ (β_ a (F.obj b)).inv ⊵ₗ m ≫
            (αₗ a (F.obj b) m).hom
        rw [ha]
        simp)) fun f => Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun m => by
          have h := hn f (𝟙 m)
          simp only [MonoidalLeftAction.actionHom_id] at h
          exact h)
  property := by
    refine isMonoidal_of_tensor _ fun p q => Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun m => ?_)
    have key : ((αₗ q p m).inv ≫ (β_ q p).hom ⊵ₗ m) ≫ (t (p ⊗ q) m).hom =
        ((t q (p ⊙ₗ m)).hom ≫ F.obj q ⊴ₗ (t p m).hom) ≫
          ((αₗ (F.obj q) (F.obj p) m).inv ≫ (β_ (F.obj p) (F.obj q)).inv ⊵ₗ m) ≫
            μ F p q ⊵ₗ m := by
      rw [ht, ← family_naturality_right t hn, ha]
      simp
    exact key

variable (C) in
/-- The double braidings `b ⊗ m ≅ m ⊗ b ≅ b ⊗ m` are an isomorphism of the two functors of `C`
itself. -/
def ActIso.self [IsSemisimple C.carrier] :
    ActIso (SemisimpleModuleCat.self C) (𝟭 C.carrier) := by
  refine ActIso.ofComponents (fun (b : C.carrier) (m : C.carrier) => β_ b m ≪≫ β_ m b) ?_ ?_ ?_
  · intro b b' (m : C.carrier) (m' : C.carrier) f (f' : m ⟶ m')
    change (f ⊗ₘ f') ≫ (β_ b' m').hom ≫ (β_ m' b').hom =
      ((β_ b m).hom ≫ (β_ m b).hom) ≫ (f ⊗ₘ f')
    rw [BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality,
      Category.assoc]
  · exact fun b a m => FurtherNotions.FluxSectors.doubleBraiding_tensor_right b a m
  · intro b b' (m : C.carrier)
    refine (FurtherNotions.FluxSectors.doubleBraiding_tensorObj b b' m).trans ?_
    change _ = (β_ b' b).inv ▷ m ≫ (α_ b' b m).hom ≫ b' ◁ ((β_ b m).hom ≫ (β_ m b).hom) ≫
      (α_ b' b m).inv ≫ (β_ b' b).hom ▷ m ≫ (α_ b b' m).hom ≫
        b ◁ ((β_ b' m).hom ≫ (β_ m b').hom) ≫ (α_ b b' m).inv ≫ 𝟙 (b ⊗ b') ▷ m
    simp

end TensorCat.SemisimpleModuleCat

end
