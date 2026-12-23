/-
A natural transformation between balanced functors over a Deligne tensor product of finite
tensor categories is balanced as soon as it commutes with the balancings at the generators.
-/
import Canon.TensorCat.TC.Product
import Canon.TensorCat.BalancedCategory
import Canon.Lemmas.TensorCat.Dual.RexDense
import Canon.Lemmas.TensorCat.RightExactLinear

/-!
# Balancing checked on the generators of a Deligne tensor product

Let the finite tensor category `E` be presented as a Deligne tensor product of `C₁` and `C₂`,
and let `E` act on `M` from the right and on `N` from the left. A natural transformation
between two `E`-balanced functors `M × N → L` commutes with the balancing isomorphisms at
every object of `E` as soon as it does so at the objects `c₁ ⊠ c₂`
(`TensorCat.FinTensorCat.Product.balancing_comm_of_generators`): both composites are natural
in the acting object, their source preserves epimorphisms, and every object of `E` is a
quotient of an object `c₁ ⊠ c₂`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k] {C₁ C₂ E : FinTensorCat.{w, w, w + 1} k}
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
variable [MonoidalRightAction E.carrier M]
variable {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
variable [MonoidalLeftAction E.carrier N]
variable {L : Type (w + 1)} [Category.{w} L] [Preadditive L] [Linear k L]

/-- Let `E` be a Deligne tensor product of the finite tensor categories `C₁` and `C₂`, acting
on `M` from the right, by an action that is right exact and linear in each variable, and on
`N` from the left. A natural transformation between two `E`-balanced functors that commutes
with the balancing isomorphisms at the objects `c₁ ⊠ c₂` commutes with them at every object
of `E`. -/
theorem FinTensorCat.Product.balancing_comm_of_generators (T : FinTensorCat.Product C₁ C₂ E)
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction E.carrier M))
    (F G : BalancedFunctor k E.carrier M N L) (ψ : F.functor ⟶ G.functor)
    (h : ∀ (m : M) (x : C₁.carrier × C₂.carrier) (n : N),
      (F.balancing m (T.functor.obj x) n).hom ≫ (ψ.app m).app (T.functor.obj x ⊙ₗ n) =
        (ψ.app (m ⊙ᵣ T.functor.obj x)).app n ≫ (G.balancing m (T.functor.obj x) n).hom)
    (m : M) (b : E.carrier) (n : N) :
    (F.balancing m b n).hom ≫ (ψ.app m).app (b ⊙ₗ n) =
      (ψ.app (m ⊙ᵣ b)).app n ≫ (G.balancing m b n).hom := by
  let Φ : E.carrier ⥤ L :=
    (MonoidalRightAction.curriedAction E.carrier M).flip.obj m ⋙ F.functor.flip.obj n
  let Ψ : E.carrier ⥤ L :=
    (MonoidalLeftAction.curriedAction E.carrier N).flip.obj n ⋙ G.functor.obj m
  have hΦ : IsRightExactLinear k Φ := (hM.2 m).comp (F.isRightExactBilinear.2 n)
  have hbalF : ∀ {V V' : E.carrier} (g : V ⟶ V'),
      (F.functor.map (m ⊴ᵣ g)).app n ≫ (F.balancing m V' n).hom =
        (F.balancing m V n).hom ≫ (F.functor.obj m).map (g ⊵ₗ n) := by
    intro V V' g
    have h := F.balancing_naturality (𝟙 m) g (𝟙 n)
    rw [MonoidalRightAction.id_actionHom, MonoidalLeftAction.actionHom_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp, Category.id_comp] at h
    exact h
  have hbalG : ∀ {V V' : E.carrier} (g : V ⟶ V'),
      (G.functor.map (m ⊴ᵣ g)).app n ≫ (G.balancing m V' n).hom =
        (G.balancing m V n).hom ≫ (G.functor.obj m).map (g ⊵ₗ n) := by
    intro V V' g
    have h := G.balancing_naturality (𝟙 m) g (𝟙 n)
    rw [MonoidalRightAction.id_actionHom, MonoidalLeftAction.actionHom_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp, Category.id_comp] at h
    exact h
  let α : Φ ⟶ Ψ :=
    { app := fun V => (F.balancing m V n).hom ≫ (ψ.app m).app (V ⊙ₗ n)
      naturality := fun V V' g => by
        change (F.functor.map (m ⊴ᵣ g)).app n ≫ (F.balancing m V' n).hom ≫
            (ψ.app m).app (V' ⊙ₗ n) =
          ((F.balancing m V n).hom ≫ (ψ.app m).app (V ⊙ₗ n)) ≫ (G.functor.obj m).map (g ⊵ₗ n)
        rw [← Category.assoc, hbalF g, Category.assoc, Category.assoc, (ψ.app m).naturality] }
  let β : Φ ⟶ Ψ :=
    { app := fun V => (ψ.app (m ⊙ᵣ V)).app n ≫ (G.balancing m V n).hom
      naturality := fun V V' g => by
        change (F.functor.map (m ⊴ᵣ g)).app n ≫ (ψ.app (m ⊙ᵣ V')).app n ≫
            (G.balancing m V' n).hom =
          ((ψ.app (m ⊙ᵣ V)).app n ≫ (G.balancing m V n).hom) ≫ (G.functor.obj m).map (g ⊵ₗ n)
        have hψ : (F.functor.map (m ⊴ᵣ g)).app n ≫ (ψ.app (m ⊙ᵣ V')).app n =
            (ψ.app (m ⊙ᵣ V)).app n ≫ (G.functor.map (m ⊴ᵣ g)).app n :=
          congrArg (fun t => t.app n) (ψ.naturality (m ⊴ᵣ g))
        rw [← Category.assoc, hψ, Category.assoc, hbalG g, Category.assoc] }
  have hαβ : α = β := by
    have := hΦ.preservesEpimorphisms
    exact T.isDeligneTensorProduct.isRexDense.natTrans_ext fun x => h m x n
  exact congrArg (fun t => t.app b) hαβ

end TensorCat
