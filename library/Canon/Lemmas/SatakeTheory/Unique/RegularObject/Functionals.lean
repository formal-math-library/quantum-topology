import Canon.Comodule.Forgetful
import Canon.Lemmas.SatakeTheory.Unique.RegularComodule

/-!
# Functionals as maps to the regular representation

Let a functor from representations keep coproducts and the maps to the regular one.  Then the
functionals on the finite-dimensional representations are the maps from their values to the value at
the regular one, which is the sum of the values at the irreducible representations, one for each
member of a basis of the dual (Peter and Weyl).

## Main definitions and results

* `SatakeTheory.functionalEquiv`: functionals as maps.
* `SatakeTheory.nonempty_isColimit_functionalEquiv`: the sum.
-/

universe u v w

open CategoryTheory Limits

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {A : Type u} [AddCommGroup A] [Module k A] [Coalgebra k A]

/-- A map of finite-dimensional comodules, as a map of comodules. -/
@[reducible] def toComodMap {V W : FDComod.{u, u} k A} (f : V ⟶ W) : V.toComod ⟶ W.toComod :=
  Comod.ofHom f.1 f.2

variable (k A) in
/-- The regular comodule. -/
@[reducible] def regularComodule : Comod.{u, u, u} k A := (Comod.cofree k A).obj (ModuleCat.of k k)

variable {D : Type w} [Category.{v} D] {T : FDComod.{u, u} k A ⥤ D} {Φ : Comod.{u, u, u} k A ⥤ D}
  (e : ∀ V : FDComod.{u, u} k A, T.obj V ≅ Φ.obj V.toComod) {K : D}
  (j : Φ.obj (regularComodule k A) ≅ K)
  (hΦ : ∀ V : FDComod.{u, u} k A,
    Function.Bijective (Φ.map : (V.toComod ⟶ regularComodule k A) → _))

/-- **Functionals on representations are maps** to the value at the regular one. -/
def functionalEquiv (V : FDComod.{u, u} k A) :
    (FDComod.forgetModule.obj V ⟶ ModuleCat.of k k) ≃ (T.obj V ⟶ K) :=
  (((Comod.forgetCofreeAdj k A).homEquiv V.toComod (ModuleCat.of k k)).trans
    (Equiv.ofBijective _ (hΦ V))).trans ((e V).symm.homCongr j)

theorem functionalEquiv_apply (V : FDComod.{u, u} k A) (ξ : Module.Dual k V) :
    functionalEquiv e j hΦ V (ModuleCat.ofHom ξ) =
      (e V).hom ≫ Φ.map (coefficientHom V ξ) ≫ j.hom :=
  rfl

/-- These maps are natural. -/
theorem functionalEquiv_comp {V W : FDComod.{u, u} k A} {f : V ⟶ W}
    (hf : T.map f ≫ (e W).hom = (e V).hom ≫ Φ.map (toComodMap f))
    (ξ : FDComod.forgetModule.obj W ⟶ ModuleCat.of k k) :
    functionalEquiv e j hΦ V (FDComod.forgetModule.map f ≫ ξ) =
      T.map f ≫ functionalEquiv e j hΦ W ξ := by
  have key : ∀ ξ : Module.Dual k W, (e V).hom ≫
      Φ.map (coefficientHom V (ξ ∘ₗ FDComod.Hom.toLinearMap f)) ≫ j.hom =
        T.map f ≫ (e W).hom ≫ Φ.map (coefficientHom W ξ) ≫ j.hom := fun ξ => by
    have h : coefficientHom V (ξ ∘ₗ FDComod.Hom.toLinearMap f) =
        toComodMap f ≫ coefficientHom W ξ :=
      (Comod.forgetCofreeAdj k A).homEquiv_naturality_left (toComodMap f) (functionalHom W ξ)
    rw [h, Φ.map_comp, Category.assoc, reassoc_of% hf]
  exact key ξ.hom

variable [IsAlgClosed k] {Λ : Type u} (V : Λ → FDComod.{u, u} k A) [∀ l, Simple (V l)]

open FDComod in
/-- **The value at the regular representation is a sum** of those at the irreducible ones. -/
theorem nonempty_isColimit_functionalEquiv (hV : ∀ i j, Nonempty (V i ≅ V j) → i = j)
    (hall : ∀ S : FDComod.{u, u} k A, Simple S → ∃ l, Nonempty (S ≅ V l))
    (hss : ∀ N : FDComod.{u, u} k A, IsActSemisimple N)
    (hcoeff : ∀ a : A, ∃ N : FDComod.{u, u} k A, a ∈ coeffSpan N)
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) Φ] :
    Nonempty (IsColimit (Cofan.mk K fun b : Σ l, Fin (Module.finrank k (V l)) =>
      functionalEquiv e j hΦ (V b.1)
        (ModuleCat.ofHom ((Module.finBasis k (V b.1)).coord b.2)))) := by
  obtain ⟨h⟩ := nonempty_isColimit_regular V hV hall hss hcoeff
  let h' := isColimitMapCoconeCofanMkEquiv Φ _ _ (isColimitOfPreserves Φ h)
  refine ⟨Cofan.IsColimit.mk _ (fun s => j.inv ≫ Cofan.IsColimit.desc h' fun b =>
    (e (V b.1)).inv ≫ s.inj b) (fun s b => ?_) fun s m hm => ?_⟩
  · refine Eq.trans (b := ((e (V b.1)).hom ≫ Φ.map (coefficientHom (V b.1) _) ≫ j.hom) ≫ _) rfl ?_
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    refine (congrArg ((e (V b.1)).hom ≫ ·) (Cofan.IsColimit.fac h' _ b)).trans ?_
    exact (e (V b.1)).hom_inv_id_assoc _
  · refine (Iso.eq_inv_comp j).2 (Cofan.IsColimit.hom_ext h' _ _ fun b => ?_)
    refine Eq.trans ?_ (Cofan.IsColimit.fac h' _ b).symm
    refine (Iso.eq_inv_comp (e (V b.1))).2 ?_
    exact (by simp [functionalEquiv_apply] : _ = _).trans (hm b)

end SatakeTheory
