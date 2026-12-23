import Canon.Lemmas.BraidedDualizability.UnitComposite
import Canon.Published3.BraidedMorita.UnitLaw

/-!
# The right action is the right unitor

The right action of `B` on an `A`–`B`-central algebra `C` presents `C` as the composite of itself
and a regular central algebra of `B`.  For the canonical regular central algebra this presentation
is the official right unitor, and the functor of every right unitor is isomorphic to that of these
presentations.
-/

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

namespace Published3.Links.AlgebraRightUnitor

universe u v w

section Balanced

variable {k : Type u} [Field k] {D M N L : Type v} [Category.{w} D] [MonoidalCategory D]
  [Category.{w} M] [Preadditive M] [Linear k M] [MonoidalRightAction D M] [Category.{w} N]
  [Preadditive N] [Linear k N] [MonoidalLeftAction D N] [Category.{w} L] [Preadditive L]
  [Linear k L] (F : TensorCat.BalancedFunctor k D M N L)

/-- The inverse of a balancing is natural. -/
theorem balancing_inv_naturality {m m' : M} {d d' : D} (f : m ⟶ m') (g : d ⟶ d') (n : N) :
    (F.functor.map f).app (d ⊙ₗ n) ≫ (F.functor.obj m').map (g ⊵ₗ n) ≫
        (F.balancing m' d' n).inv =
      (F.balancing m d n).inv ≫ (F.functor.map (f ⊙ᵣₘ g)).app n := by
  have h := F.balancing_naturality f g (𝟙 n)
  rw [CategoryTheory.Functor.map_id, Category.id_comp, MonoidalLeftAction.actionHom_id] at h
  rw [Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc, Iso.comp_inv_eq, h, Category.assoc]

/-- In a balanced functor an action on the second variable is an action on the first one. -/
def flipActionIso (n : N) :
    (MonoidalLeftAction.curriedAction D N).flip.obj n ⋙ F.functor.flip ≅
      MonoidalRightAction.curriedAction D M ⋙
        (Functor.whiskeringRight M M L).obj (F.functor.flip.obj n) :=
  NatIso.ofComponents
    (fun d => NatIso.ofComponents (fun m => (F.balancing m d n).symm) fun f =>
      (by simpa using balancing_inv_naturality F f (𝟙 d) n :
        (F.functor.map f).app (d ⊙ₗ n) ≫ (F.balancing _ d n).inv =
          (F.balancing _ d n).inv ≫ (F.functor.map (f ⊵ᵣ d)).app n))
    fun g => NatTrans.ext <| funext fun m =>
      (by simpa using balancing_inv_naturality F (𝟙 m) g n :
        (F.functor.obj m).map (g ⊵ₗ n) ≫ (F.balancing m _ n).inv =
          (F.balancing m _ n).inv ≫ (F.functor.map (m ⊴ᵣ g)).app n)

end Balanced

variable {k : Type u} [Field k] {A B : BrTensCat k} {C : CentralAlg A B}

/-- **The right action is the right unitor** of the composition of central algebras. -/
theorem isAlgebraRightUnitor_rightUnit (C : CentralAlg A B) :
    Published3.CentralAlgebra.IsRightUnitor (C := C)
      (CentralAlg.Composite.rightUnit C (CentralAlg.Regular.canonical B)) :=
  BraidedDualizability.isRightUnitComposite_rightUnit C

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction

/-- **The right unitor is unique**: its functor `(c, b) ↦ c ⊠ b` is isomorphic to the right action,
which is the functor of the presentations by regular central algebras. -/
theorem nonempty_iso_rightUnit {r : CentralAlg.Composite C (CentralAlg.regular B) C}
    (h : Published3.CentralAlgebra.IsRightUnitor r) (R : CentralAlg.Regular B) :
    Nonempty (r.balanced.functor ≅ (CentralAlg.Composite.rightUnit C R).balanced.functor) := by
  obtain ⟨ψ, hψ, -⟩ := h
  let I : (CentralAlg.regular B).carrier := 𝟙_ B.carrier
  let F := r.balanced.functor.flip
  let j : 𝟭 B.carrier ≅
      (MonoidalLeftAction.curriedAction B.carrier (CentralAlg.regular B).carrier).flip.obj I :=
    NatIso.ofComponents (fun b => ((ρ_ b).symm ≪≫ whiskerRightIso (ρ_ b).symm (𝟙_ B.carrier) :
      b ≅ (b ⊗ 𝟙_ B.carrier) ⊗ 𝟙_ B.carrier)) fun {b b'} g => by
        change g ≫ (ρ_ b').inv ≫ (ρ_ b').inv ▷ 𝟙_ B.carrier =
          ((ρ_ b).inv ≫ (ρ_ b).inv ▷ 𝟙_ B.carrier) ≫ (g ⊗ₘ 𝟙 (𝟙_ B.carrier)) ▷ 𝟙_ B.carrier
        simp
  let i : F.obj I ≅ 𝟭 C.carrier := NatIso.ofComponents ψ fun f => hψ f
  have e : F ≅ MonoidalRightAction.curriedAction B.carrier C.carrier :=
    Functor.isoWhiskerRight j F ≪≫ flipActionIso r.balanced I ≪≫
      Functor.isoWhiskerLeft _ ((Functor.whiskeringRight _ _ _).mapIso i)
  exact ⟨(flipFunctor _ _ _).mapIso e⟩

end Published3.Links.AlgebraRightUnitor
