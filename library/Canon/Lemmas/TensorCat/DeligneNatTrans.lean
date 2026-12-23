/-
Natural transformations out of a Deligne tensor product.
-/
import Canon.TensorCat.DeligneTensor

/-!
# Natural transformations out of a Deligne tensor product

## Main results

* `TensorCat.IsDeligneTensorProduct.exists_natTrans_app`: morphisms between the values of two
  right exact linear functors out of a Deligne tensor product at the objects `m ⊠ n`, natural
  in `m` and `n`, are the components of a natural transformation.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

variable {k : Type w} [Field k]
variable {A₁ : Type u} [Category.{v} A₁] [Preadditive A₁] [Linear k A₁]
variable {A₂ : Type u} [Category.{v} A₂] [Preadditive A₂] [Linear k A₂]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
variable {P' : Type u} [Category.{v} P'] [Preadditive P'] [Linear k P']

/-- Morphisms between the values of two right exact linear functors out of a Deligne tensor
product at the objects `m ⊠ n`, natural in `m` and `n`, are the components of a natural
transformation of the two functors. -/
theorem IsDeligneTensorProduct.exists_natTrans_app {T : M ⥤ N ⥤ P}
    (hT : IsDeligneTensorProduct k T)
    (hL : ∃ a : Abelian P', a.toPreadditive = ‹Preadditive P'›) {H H' : P ⥤ P'}
    (hH : IsRightExactLinear k H) (hH' : IsRightExactLinear k H')
    (θ : ∀ (m : M) (n : N), H.obj ((T.obj m).obj n) ⟶ H'.obj ((T.obj m).obj n))
    (hθ : ∀ {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n'),
      H.map ((T.map f).app n ≫ (T.obj m').map g) ≫ θ m' n' =
        θ m n ≫ H'.map ((T.map f).app n ≫ (T.obj m').map g)) :
    ∃ γ : H ⟶ H', ∀ (m : M) (n : N), γ.app ((T.obj m).obj n) = θ m n := by
  obtain ⟨ab, hab⟩ := hL
  subst hab
  have hE := hT.isEquivalence P'
  let X : (rightExactLinear k P P').FullSubcategory := ⟨H, hH⟩
  let X' : (rightExactLinear k P P').FullSubcategory := ⟨H', hH'⟩
  have hθ₁ : ∀ (m : M) {n n' : N} (g : n ⟶ n'),
      H.map ((T.obj m).map g) ≫ θ m n' = θ m n ≫ H'.map ((T.obj m).map g) := by
    intro m n n' g
    simpa using hθ (𝟙 m) g
  have hθ₂ : ∀ {m m' : M} (f : m ⟶ m') (n : N),
      H.map ((T.map f).app n) ≫ θ m' n = θ m n ≫ H'.map ((T.map f).app n) := by
    intro m m' f n
    simpa using hθ f (𝟙 n)
  let τ : (postcompBilinear k P' T hT.isRightExactBilinear).obj X ⟶
      (postcompBilinear k P' T hT.isRightExactBilinear).obj X' :=
    ObjectProperty.homMk
      { app := fun m => { app := fun n => θ m n, naturality := fun {n n'} g => hθ₁ m g }
        naturality := fun {m m'} f => NatTrans.ext (funext fun n => hθ₂ f n) }
  refine ⟨((postcompBilinear k P' T hT.isRightExactBilinear).preimage τ).hom, fun m n => ?_⟩
  have h := (postcompBilinear k P' T hT.isRightExactBilinear).map_preimage τ
  exact congrArg (fun t => (t.hom.app m).app n) h

end TensorCat
