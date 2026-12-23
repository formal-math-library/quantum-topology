/-
Equivalences of monoidal bimodules through the equivalences of centres that they induce.
-/
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.CentralAlong
import Canon.TensorCat.CentralBimodule

/-!
# Equivalences of monoidal bimodules

Two monoidal bimodules are equivalent when there is a monoidal equivalence of their carriers for
which the induced equivalence of the Drinfeld centres takes the functor of the first to that of the
second, up to a monoidal isomorphism.

## Main results

* `TensorCat.CentralBimodule.isEquivalent_iff`
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open FurtherNotions.MugerFibre (centreAlong)

noncomputable section

universe w v' u' v₁ u₁ v₂ u₂

namespace TensorCat.CentralBimodule

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A] {B : Type u₂} [Category.{v₂} B] [Preadditive B]
  [Linear k B] [MonoidalCategory B] [BraidedCategory B] {P Q : CentralBimodule.{w, v', u'} k A B}

section

variable (P) (e : P.carrier ≌ Q.carrier) [e.functor.Monoidal]

theorem map_ε_centreAlong :
    (DrinfeldCenter.forget Q.carrier).map (ε (P.functor ⋙ centreAlong e)) =
      ε (P.functor ⋙ DrinfeldCenter.forget P.carrier ⋙ e.functor) :=
  congrArg (· ≫ _) ((Category.comp_id _).symm.trans
    (congrArg (fun t => ε e.functor ≫ t) (e.functor.map_id _).symm))

theorem map_μ_centreAlong (x y : A × B) :
    (DrinfeldCenter.forget Q.carrier).map (μ (P.functor ⋙ centreAlong e) x y) =
      μ (P.functor ⋙ DrinfeldCenter.forget P.carrier ⋙ e.functor) x y :=
  congrArg (· ≫ _) ((Category.comp_id _).symm.trans
    (congrArg (fun t => μ e.functor _ _ ≫ t) (e.functor.map_id _).symm))

end

/-- **Equivalences of monoidal bimodules** are monoidal equivalences of the carriers that carry one
functor to the centre to the other. -/
theorem isEquivalent_iff : P.IsEquivalent Q ↔
    ∃ (e : P.carrier ≌ Q.carrier) (_ : e.functor.Monoidal), IsTensorFunctor k e.functor ∧
      ∃ ψ : P.functor ⋙ centreAlong e ≅ Q.functor, NatTrans.IsMonoidal ψ.hom := by
  have hV {e : P.carrier ≌ Q.carrier} [e.functor.Monoidal] {X : DrinfeldCenter P.carrier}
      {Y : DrinfeldCenter Q.carrier}
      (f : e.functor.obj ((DrinfeldCenter.forget P.carrier).obj X) ⟶
        (DrinfeldCenter.forget Q.carrier).obj Y) (V : P.carrier) :
      μ e.functor ((DrinfeldCenter.forget P.carrier).obj X) V ≫
        e.functor.map (DrinfeldCenter.halfBraiding X V).hom ≫
          δ e.functor V ((DrinfeldCenter.forget P.carrier).obj X) ≫ e.functor.obj V ◁ f =
      (DrinfeldCenter.halfBraiding ((centreAlong e).obj X) (e.functor.obj V)).hom ≫
        e.functor.obj V ◁ f := by
    refine Eq.trans ?_ (congrArg (· ≫ _) (CenterTransport.pushIso_functor_obj e X.2 V).symm)
    exact ((Category.assoc _ _ _).trans
      (congrArg (fun t => _ ≫ t) (Category.assoc _ _ _))).symm
  constructor
  · rintro ⟨F, hM, hF, hE, θ, hθ, hb⟩
    obtain ⟨e, rfl⟩ : ∃ e : P.carrier ≌ Q.carrier, e.functor = F := ⟨F.asEquivalence, rfl⟩
    let f (x : A × B) : (centreAlong e).obj (P.functor.obj x) ⟶ Q.functor.obj x :=
      DrinfeldCenter.homMk (θ.hom.app x) (CenterTransport.comm_of_functor_obj e
        (CenterTransport.pushHalfBraiding e (P.functor.obj x).2) (Q.functor.obj x).2 _
          fun V => (hb x V).trans (hV (θ.hom.app x) V))
    have hf (x : A × B) : IsIso (f x) :=
      have : IsIso ((DrinfeldCenter.forget Q.carrier).map (f x)) :=
        inferInstanceAs (IsIso (θ.hom.app x))
      isIso_of_reflects_iso (f x) (DrinfeldCenter.forget Q.carrier)
    let ψ : P.functor ⋙ centreAlong e ≅ Q.functor := NatIso.ofComponents (fun x => asIso (f x))
      fun g => DrinfeldCenter.hom_ext (θ.hom.naturality g)
    refine ⟨e, hM, hF, ψ, DrinfeldCenter.hom_ext ?_, fun x y => DrinfeldCenter.hom_ext ?_⟩
    · exact ((congrArg (· ≫ _) (map_ε_centreAlong P e)).trans
        (NatTrans.IsMonoidal.unit (τ := θ.hom))).trans (Category.id_comp _)
    · exact (congrArg (· ≫ _) (map_μ_centreAlong P e x y)).trans
        ((NatTrans.IsMonoidal.tensor (τ := θ.hom) x y).trans
          (congrArg (fun t => _ ≫ t) (Category.id_comp _)))
  · rintro ⟨e, hM, he, ψ, hψ⟩
    refine ⟨e.functor, hM, he, inferInstance,
      NatIso.ofComponents (fun x => (DrinfeldCenter.forget Q.carrier).mapIso (ψ.app x))
        (fun f => congrArg (DrinfeldCenter.forget Q.carrier).map (ψ.hom.naturality f)),
      ⟨?_, fun x y => ?_⟩, fun x V => ?_⟩
    · exact (congrArg (· ≫ _) (map_ε_centreAlong P e).symm).trans
        ((congrArg (DrinfeldCenter.forget Q.carrier).map
          (NatTrans.IsMonoidal.unit (τ := ψ.hom))).trans (Category.id_comp _).symm)
    · exact (congrArg (· ≫ _) (map_μ_centreAlong P e x y).symm).trans
        ((congrArg (DrinfeldCenter.forget Q.carrier).map
          (NatTrans.IsMonoidal.tensor (τ := ψ.hom) x y)).trans
            (congrArg (fun t => _ ≫ t) (Category.id_comp _).symm))
    · exact (DrinfeldCenter.halfBraiding_comm (ψ.hom.app x) (e.functor.obj V)).trans
        (hV ((DrinfeldCenter.forget Q.carrier).map (ψ.hom.app x)) V).symm

end TensorCat.CentralBimodule
