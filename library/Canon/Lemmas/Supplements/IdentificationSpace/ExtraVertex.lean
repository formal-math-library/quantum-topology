import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Join

/-!
# Simplices that can be extended by a last vertex

If all simplices can be extended by one last vertex, compatibly with their reindexing, and the last
vertex is the same for all of them, then they form a contractible simplicial set.

## Main results

* `Supplements.IdentificationSpace.isWeakEquivalence_toUnit_of_extraVertex`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open FurtherProofs.MultifusionClassification

namespace Supplements.IdentificationSpace

/-- The elements at which `t` vanishes, the others being moved to a last one. -/
def cutOff {I : Type} [Preorder I] (t : I →o Fin 2) : I →o Join I Unit where
  toFun j := if t j = 0 then .front j else .back ()
  monotone' j j' h := by
    change (if t j = 0 then Join.front j else Join.back ()) ≤
      if t j' = 0 then Join.front j' else Join.back ()
    have hj : t j ≤ t j' := t.monotone h
    split_ifs with h₀ h₁ h₁
    · exact h
    · trivial
    · exact absurd (Fin.le_zero_iff.1 (h₁ ▸ hj)) h₀
    · exact le_rfl

variable (S : OrderSimplices.{u})

/-- The simplices on all ordered sets form a contractible simplicial set if all of them can be
extended by one and the same last vertex. -/
theorem isWeakEquivalence_toUnit_of_extraVertex
    (e : ∀ {I : Type} [Preorder I], S.obj I → S.obj (Join I Unit)) (z : S.obj Unit)
    (map : ∀ {I J : Type} [Preorder I] [Preorder J] (f : J →o I) (x : S.obj I),
      S.map (Join.map f OrderHom.id) (e x) = e (S.map f x))
    (front : ∀ {I : Type} [Preorder I] (x : S.obj I), S.map Join.frontHom (e x) = x)
    (back : ∀ {I : Type} [Preorder I] (x : S.obj I), S.map Join.backHom (e x) = z) :
    IsWeakEquivalence (toUnit S.toSSet) := by
  let g : 𝟙_ SSet.{u} ⟶ S.toSSet :=
    { app := fun _ => ↾fun _ => S.map ⟨fun _ => (), fun _ _ _ => le_rfl⟩ z
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => (S.map_comp _ _ z).symm }
  let H : S.toSSet ⊗ (Δ[1] : SSet.{u}) ⟶ S.toSSet :=
    { app := fun _ => ↾fun x => S.map (cutOff (SSet.stdSimplex.asOrderHom x.2)) (e x.1)
      naturality := fun n n' θ => ConcreteCategory.hom_ext _ _ fun x => by
        refine (congrArg (S.map _) (map θ.unop.toOrderHom x.1).symm).trans
          ((S.map_comp _ _ _).trans (Eq.trans ?_ (S.map_comp _ _ _).symm))
        refine congrArg (fun f => S.map f (e x.1)) (OrderHom.ext _ _ (funext fun j => ?_))
        exact apply_ite (Join.map θ.unop.toOrderHom OrderHom.id)
          (SSet.stdSimplex.asOrderHom x.2 (θ.unop.toOrderHom j) = 0) (Join.front j) (Join.back ()) }
  refine isWeakEquivalence_of_homotopyInverse _ g (HomotopyClass.mk_eq_of_homotopy
    { h := H
      h₀ := ?_
      h₁ := ?_
      rel := ?_ }).symm (congrArg _ (toUnit_unique _ _))
  · refine NatTrans.ext <| funext fun q => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact (congrArg (fun f => S.map f (e x)) (OrderHom.ext _ _ (funext fun _ => rfl))).trans
      (front x)
  · refine NatTrans.ext <| funext fun q => ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Eq.trans ?_ (congrArg (S.map _) (back x))
    exact Eq.trans (congrArg (fun f => S.map f (e x)) (OrderHom.ext _ (Join.backHom.comp
      ⟨fun _ => (), fun _ _ _ => le_rfl⟩) (funext fun _ => rfl))) (S.map_comp _ _ _).symm
  · ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

end Supplements.IdentificationSpace
