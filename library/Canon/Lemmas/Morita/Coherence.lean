/-
The structure 2-cells of the tensor product of the Morita bicategory preserve marked elements.
-/
import Canon.Morita.TensorTransport

/-!
# Marked elements and the tensor product of the Morita bicategory

The components of the associator, the unitors and the braiding are companions, marked by `1`.
The constraints of the tensor product, the naturality squares at 1-cells with any marked
elements, the units and counits, and the pastings and mates built from them in the axioms of a
symmetric monoidal bicategory all preserve the marked elements.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace Morita

namespace Alg2

open Based (base)

variable {k : Type u} [CommRing k]


variable {A B C D A' B' C' D' X Y Z W X' Y' Z' W' : Alg2.{u} k}

namespace Based

instance tensorHom' (f : A ⟶ A') (g : B ⟶ B') [Based f] [Based g] :
    Based ((tensorAssociator k).tensorHom f g) :=
  Based.tensorHom f g

instance assocApp (A B C : Alg2.{u} k) : Based ((tensorAssociator k).assocApp A B C) :=
  Based.companion _

instance assocInvApp (A B C : Alg2.{u} k) : Based ((tensorAssociator k).assocInvApp A B C) :=
  Based.companion _

instance lApp (A : Alg2.{u} k) : Based ((tensorUnit k).lApp A) :=
  Based.companion _

instance rApp (A : Alg2.{u} k) : Based ((tensorUnit k).rApp A) :=
  Based.companion _

instance bApp (A B : Alg2.{u} k) : Based ((braiding k).bApp A B) :=
  Based.companion _

instance bInvApp (A B : Alg2.{u} k) : Based ((braiding k).bInvApp A B) :=
  Based.companion _

instance cyclic_tensorHom' (f : A ⟶ A') (g : B ⟶ B') [Based f] [Based g] [Cyclic f]
    [Cyclic g] : Cyclic ((tensorAssociator k).tensorHom f g) :=
  Based.cyclic_tensorHom f g

instance cyclic_assocApp (A B C : Alg2.{u} k) : Cyclic ((tensorAssociator k).assocApp A B C) :=
  Based.cyclic_companion _

instance cyclic_assocInvApp (A B C : Alg2.{u} k) : Cyclic ((tensorAssociator k).assocInvApp A B C) :=
  Based.cyclic_companion _

instance cyclic_lApp (A : Alg2.{u} k) : Cyclic ((tensorUnit k).lApp A) :=
  Based.cyclic_companion _

instance cyclic_rApp (A : Alg2.{u} k) : Cyclic ((tensorUnit k).rApp A) :=
  Based.cyclic_companion _

instance cyclic_bApp (A B : Alg2.{u} k) : Cyclic ((braiding k).bApp A B) :=
  Based.cyclic_companion _

instance cyclic_bInvApp (A B : Alg2.{u} k) : Cyclic ((braiding k).bInvApp A B) :=
  Based.cyclic_companion _

end Based

namespace Preserves

instance tensorHomIso {f f' : A ⟶ A'} {g g' : B ⟶ B'} [Based f] [Based f'] [Based g]
    [Based g'] (e₁ : f ≅ f') (e₂ : g ≅ g') [Preserves e₁.hom] [Preserves e₂.hom] :
    Preserves ((tensorAssociator k).tensorHomIso e₁ e₂).hom :=
  tensorHom₂ e₁.hom e₂.hom

instance tensorIdIso (A B : Alg2.{u} k) : Preserves ((tensorAssociator k).tensorIdIso A B).hom :=
  tensorId A B

instance tensorator (f : A ⟶ A') (f' : A' ⟶ X) (g : B ⟶ B') (g' : B' ⟶ Y) [Based f]
    [Based f'] [Based g] [Based g'] :
    Preserves (Bicategory.tensorator (tensorAssociator k).tensor f f' g g').hom :=
  ⟨rfl⟩

instance assocNat (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') [Based f] [Based g] [Based h] :
    Preserves ((tensorAssociator k).assocNat f g h).hom :=
  squareIso (l := (tensorAssociator k).tensorHom ((tensorAssociator k).tensorHom f g) h)
    (m := (tensorAssociator k).tensorHom f ((tensorAssociator k).tensorHom g h))
    ((assoc_isTransport k).1 ((f ×ₘ g) ×ₘ h)) rfl

instance assocInvNat (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') [Based f] [Based g]
    [Based h] : Preserves ((tensorAssociator k).assocInvNat f g h).hom :=
  squareIso (l := (tensorAssociator k).tensorHom f ((tensorAssociator k).tensorHom g h))
    (m := (tensorAssociator k).tensorHom ((tensorAssociator k).tensorHom f g) h)
    ((assoc_isTransport k).symm.1 ((f ×ₘ g) ×ₘ h)) rfl

instance lNat (f : A ⟶ A') [Based f] : Preserves ((tensorUnit k).lNat f).hom :=
  squareIso (l := (tensorAssociator k).tensorHom (𝟙 (tensorUnit k).unit) f) (m := f)
    ((left_isTransport k).1 f) (one_smul k (base : f.carrier))

instance rNat (f : A ⟶ A') [Based f] : Preserves ((tensorUnit k).rNat f).hom :=
  squareIso (l := (tensorAssociator k).tensorHom f (𝟙 (tensorUnit k).unit)) (m := f)
    ((right_isTransport k).1 f) (one_smul k (base : f.carrier))

instance bNat (f : A ⟶ A') (g : B ⟶ B') [Based f] [Based g] :
    Preserves ((braiding k).bNat f g).hom :=
  squareIso (l := (tensorAssociator k).tensorHom f g) (m := (tensorAssociator k).tensorHom g f)
    ((braid_isTransport k).1 (f ×ₘ g)) rfl

instance bInvNat (f : A ⟶ A') (g : B ⟶ B') [Based f] [Based g] :
    Preserves ((braiding k).bInvNat f g).hom :=
  squareIso (l := (tensorAssociator k).tensorHom g f) (m := (tensorAssociator k).tensorHom f g)
    ((braid_isTransport k).symm.1 (f ×ₘ g)) rfl

instance assocUnitIso (A B C : Alg2.{u} k) : Preserves ((tensorAssociator k).assocUnitIso A B C).hom :=
  Preserves.transportUnit (A := (tensorAssociator k).tensorObj ((tensorAssociator k).tensorObj A B) C)
    (B := (tensorAssociator k).tensorObj A ((tensorAssociator k).tensorObj B C))
    (Algebra.TensorProduct.assoc k k k A.carrier B.carrier C.carrier)

instance assocCounitIso (A B C : Alg2.{u} k) :
    Preserves ((tensorAssociator k).assocCounitIso A B C).hom :=
  Preserves.transportCounit (A := (tensorAssociator k).tensorObj ((tensorAssociator k).tensorObj A B) C)
    (B := (tensorAssociator k).tensorObj A ((tensorAssociator k).tensorObj B C))
    (Algebra.TensorProduct.assoc k k k A.carrier B.carrier C.carrier)

instance bCounitIso (A B : Alg2.{u} k) : Preserves ((braiding k).bCounitIso A B).hom :=
  Preserves.transportCounit (A := (tensorAssociator k).tensorObj A B)
    (B := (tensorAssociator k).tensorObj B A)
    (Algebra.TensorProduct.comm k A.carrier B.carrier)

instance pasteNat {u : A ⟶ A'} {v : B ⟶ B'} {w : C ⟶ C'} {x₁ : A ⟶ B} {x₁' : A' ⟶ B'}
    {x₂ : B ⟶ C} {x₂' : B' ⟶ C'} [Based u] [Based v] [Based w] [Based x₁] [Based x₁'] [Based x₂]
    [Based x₂'] (n₁ : u ≫ x₁' ≅ x₁ ≫ v) (n₂ : v ≫ x₂' ≅ x₂ ≫ w) [Preserves n₁.hom]
    [Preserves n₂.hom] : Preserves (Bicategory.pasteNat n₁ n₂).hom := by
  unfold Bicategory.pasteNat
  infer_instance

instance idNat (f : A ⟶ B) [Based f] : Preserves (Bicategory.idNat f).hom := by
  unfold Bicategory.idNat
  infer_instance

instance tensorNat {u : A ⟶ A'} {u' : B ⟶ B'} {x : A ⟶ B} {x' : A' ⟶ B'} {v : C ⟶ C'}
    {v' : D ⟶ D'} {y : C ⟶ D} {y' : C' ⟶ D'} [Based u] [Based u'] [Based x] [Based x'] [Based v]
    [Based v'] [Based y] [Based y'] (σ : u ≫ x' ≅ x ≫ u') (τ : v ≫ y' ≅ y ≫ v')
    [Preserves σ.hom] [Preserves τ.hom] : Preserves ((tensorAssociator k).tensorNat σ τ).hom := by
  unfold TensorAssociator.tensorNat
  infer_instance

instance pentagonSourceNat (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') (l : D ⟶ D') [Based f]
    [Based g] [Based h] [Based l] : Preserves ((tensorAssociator k).pentagonSourceNat f g h l).hom := by
  unfold TensorAssociator.pentagonSourceNat
  infer_instance

instance pentagonTargetNat (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') (l : D ⟶ D') [Based f]
    [Based g] [Based h] [Based l] : Preserves ((tensorAssociator k).pentagonTargetNat f g h l).hom := by
  unfold TensorAssociator.pentagonTargetNat
  infer_instance

instance tensorIso3 {x₁ : A ⟶ B} {x₂ : B ⟶ C} {x₃ : C ⟶ D} {y₁ : A ⟶ B'} {y₂ : B' ⟶ D}
    {z₁ : X ⟶ Y} {z₂ : Y ⟶ Z} {z₃ : Z ⟶ W} {w₁ : X ⟶ Y'} {w₂ : Y' ⟶ W} [Based x₁] [Based x₂]
    [Based x₃] [Based y₁] [Based y₂] [Based z₁] [Based z₂] [Based z₃] [Based w₁] [Based w₂]
    (π₁ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂) (π₂ : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂) [Preserves π₁.hom]
    [Preserves π₂.hom] : Preserves ((tensorAssociator k).tensorIso3 π₁ π₂).hom := by
  unfold TensorAssociator.tensorIso3
  infer_instance

instance whiskerTensorLeft (X : Alg2.{u} k) {f : Y ⟶ Y'} {g : Y' ⟶ Y} [Based f] [Based g]
    (e : 𝟙 Y ≅ f ≫ g) [Preserves e.hom] : Preserves ((tensorAssociator k).whiskerTensorLeft X e).hom := by
  unfold TensorAssociator.whiskerTensorLeft
  infer_instance

instance whiskerTensorRight {f : Y ⟶ Y'} {g : Y' ⟶ Y} [Based f] [Based g]
    (e : 𝟙 Y ≅ f ≫ g) [Preserves e.hom] (Z : Alg2.{u} k) :
    Preserves ((tensorAssociator k).whiskerTensorRight e Z).hom := by
  unfold TensorAssociator.whiskerTensorRight
  infer_instance

instance tensorRightIso3 {x₁ : A ⟶ B} {x₂ : B ⟶ C} {x₃ : C ⟶ D} {y₁ : A ⟶ B'}
    {y₂ : B' ⟶ C'} {y₃ : C' ⟶ D} [Based x₁] [Based x₂] [Based x₃] [Based y₁] [Based y₂]
    [Based y₃] (e : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) [Preserves e.hom] (Z : Alg2.{u} k) :
    Preserves ((tensorAssociator k).tensorRightIso3 e Z).hom := by
  unfold TensorAssociator.tensorRightIso3
  infer_instance

instance tensorLeftIso3 (X : Alg2.{u} k) {x₁ : A ⟶ B} {x₂ : B ⟶ C} {x₃ : C ⟶ D}
    {y₁ : A ⟶ B'} {y₂ : B' ⟶ C'} {y₃ : C' ⟶ D} [Based x₁] [Based x₂] [Based x₃] [Based y₁]
    [Based y₂] [Based y₃] (e : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) [Preserves e.hom] :
    Preserves ((tensorAssociator k).tensorLeftIso3 X e).hom := by
  unfold TensorAssociator.tensorLeftIso3
  infer_instance

instance tensorInterchange (f : X ⟶ X') (g : Y ⟶ Y') [Based f] [Based g] :
    Preserves ((tensorAssociator k).tensorInterchange f g).hom := by
  unfold TensorAssociator.tensorInterchange
  infer_instance

end Preserves

/-- The unit and the counit of the adjunction preserve the marked elements. -/
class PreservesAdj {f : A ⟶ B} {g : B ⟶ A} [Based f] [Based g] (adj : f ⊣ g) : Prop where
  unit : Preserves adj.unit
  counit : Preserves adj.counit

namespace Preserves

instance adj_id (A : Alg2.{u} k) : PreservesAdj (Adjunction.id A) :=
  ⟨Preserves.inv (ρ_ (𝟙 A)), Preserves.rightUnitor (𝟙 A)⟩

instance adj_comp {f : A ⟶ B} {g : B ⟶ A} {f' : B ⟶ C} {g' : C ⟶ B} [Based f] [Based g]
    [Based f'] [Based g'] (adj : f ⊣ g) (adj' : f' ⊣ g') [PreservesAdj adj] [PreservesAdj adj'] :
    PreservesAdj (adj.comp adj') := by
  have := PreservesAdj.unit (adj := adj)
  have := PreservesAdj.counit (adj := adj)
  have := PreservesAdj.unit (adj := adj')
  have := PreservesAdj.counit (adj := adj')
  constructor <;>
    simp only [Adjunction.comp, Adjunction.compUnit, Adjunction.compCounit] <;>
    infer_instance

instance adj_assoc (A B C : Alg2.{u} k) : PreservesAdj ((tensorAssociator k).assocAdjunction A B C) :=
  ⟨assocUnitIso A B C, assocCounitIso A B C⟩

instance adj_assocInv (A B C : Alg2.{u} k) :
    PreservesAdj ((tensorAssociator k).assocInvAdjunction A B C) :=
  ⟨inv ((tensorAssociator k).assocCounitIso A B C), inv ((tensorAssociator k).assocUnitIso A B C)⟩

instance adj_braiding (A B : Alg2.{u} k) : PreservesAdj ((braiding k).bAdjunction A B) :=
  ⟨Preserves.transportUnit (A := (tensorAssociator k).tensorObj A B)
    (B := (tensorAssociator k).tensorObj B A) (Algebra.TensorProduct.comm k A.carrier B.carrier), bCounitIso A B⟩

instance adj_tensor {f : X ⟶ X'} {g : X' ⟶ X} {f' : Y ⟶ Y'} {g' : Y' ⟶ Y} [Based f]
    [Based g] [Based f'] [Based g'] (adj : f ⊣ g) (adj' : f' ⊣ g') [PreservesAdj adj]
    [PreservesAdj adj'] : PreservesAdj ((tensorAssociator k).tensorAdjunction adj adj') := by
  have := PreservesAdj.unit (adj := adj)
  have := PreservesAdj.counit (adj := adj)
  have := PreservesAdj.unit (adj := adj')
  have := PreservesAdj.counit (adj := adj')
  refine ⟨?_, ?_⟩
  · show Preserves ((Alg2.tensorId X Y).inv ≫ Alg2.tensorHom₂ adj.unit adj'.unit ≫
      (Alg2.tensorComp f g f' g').hom)
    infer_instance
  · show Preserves ((Alg2.tensorComp g f g' f').inv ≫ Alg2.tensorHom₂ adj.counit adj'.counit ≫
      (Alg2.tensorId X' Y').hom)
    infer_instance

instance conjugateIsoEquiv {l₁ : A ⟶ B} {r₁ : B ⟶ A} {l₂ : A ⟶ B} {r₂ : B ⟶ A} [Based l₁]
    [Based r₁] [Based l₂] [Based r₂] (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) [PreservesAdj adj₁]
    [PreservesAdj adj₂] (e : l₂ ≅ l₁) [Preserves e.hom] :
    Preserves (Bicategory.conjugateIsoEquiv adj₁ adj₂ e).hom := by
  show Preserves (Bicategory.conjugateEquiv adj₁ adj₂ e.hom)
  rw [conjugateEquiv_apply']
  have := PreservesAdj.unit (adj := adj₂)
  have := PreservesAdj.counit (adj := adj₁)
  infer_instance

end Preserves

/-! ### Extensionality: a 2-cell out of a tensor product of variable 1-cells followed by a cyclic
one is determined by its values on the pure tensors -/

section Ext

open Bimodule

/-- A 2-cell out of `F ≫ c`, `c` cyclic, is determined by its values at `x ⊗ base`. -/
theorem ext_comp_cyclic {F : A ⟶ B} {c : B ⟶ C} [Based c] [Cyclic c] {R : A ⟶ C}
    {η θ : F ≫ c ⟶ R}
    (h : ∀ x, η (tmul F.str c.str x base) = θ (tmul F.str c.str x base)) : η = θ := by
  refine hom₂_ext₂ fun x y => ?_
  obtain ⟨b, rfl⟩ := Cyclic.exists_lsmul (f := c) y
  rw [← tmul_rsmul]
  exact h _

variable {P Q R' S' P' Q' R'' S'' : Alg2.{u} k} {f : P ⟶ P'} {g : Q ⟶ Q'} {h : R' ⟶ R''}
  {l : S' ⟶ S''}

theorem ext_tensor₄ {c : (tensorAssociator k).tensorObj ((tensorAssociator k).tensorObj ((tensorAssociator k).tensorObj P' Q') R'') S'' ⟶ X}
    [Based c] [Cyclic c] {R : _ ⟶ X}
    {η θ : (tensorAssociator k).tensorHom ((tensorAssociator k).tensorHom ((tensorAssociator k).tensorHom f g) h) l ≫ c ⟶ R}
    (H : ∀ (m : f.carrier) (n : g.carrier) (o : h.carrier) (p : l.carrier),
      η (tmul ((tensorAssociator k).tensorHom ((tensorAssociator k).tensorHom ((tensorAssociator k).tensorHom f g) h) l).str c.str
          (((m ⊗ₜ[k] n) ⊗ₜ[k] o) ⊗ₜ[k] p) base) =
        θ (tmul ((tensorAssociator k).tensorHom ((tensorAssociator k).tensorHom ((tensorAssociator k).tensorHom f g) h) l).str c.str
          (((m ⊗ₜ[k] n) ⊗ₜ[k] o) ⊗ₜ[k] p) base)) : η = θ :=
  ext_comp_cyclic fun x => LinearMap.congr_fun
    (f := η.toLinearMap ∘ₗ (tmul ((tensorAssociator k).tensorHom ((tensorAssociator k).tensorHom ((tensorAssociator k).tensorHom f g) h) l).str
      c.str).flip base)
    (g := θ.toLinearMap ∘ₗ (tmul ((tensorAssociator k).tensorHom ((tensorAssociator k).tensorHom ((tensorAssociator k).tensorHom f g) h) l).str
      c.str).flip base)
    (TensorProduct.ext_fourfold H) x

theorem ext_tensor₃ {c : (tensorAssociator k).tensorObj ((tensorAssociator k).tensorObj P' Q') R'' ⟶ X}
    [Based c] [Cyclic c] {R : _ ⟶ X}
    {η θ : (tensorAssociator k).tensorHom ((tensorAssociator k).tensorHom f g) h ≫ c ⟶ R}
    (H : ∀ (m : f.carrier) (n : g.carrier) (o : h.carrier),
      η (tmul ((tensorAssociator k).tensorHom ((tensorAssociator k).tensorHom f g) h).str c.str ((m ⊗ₜ[k] n) ⊗ₜ[k] o) base) =
        θ (tmul ((tensorAssociator k).tensorHom ((tensorAssociator k).tensorHom f g) h).str c.str ((m ⊗ₜ[k] n) ⊗ₜ[k] o) base)) :
    η = θ :=
  ext_comp_cyclic fun x => LinearMap.congr_fun
    (f := η.toLinearMap ∘ₗ (tmul ((tensorAssociator k).tensorHom ((tensorAssociator k).tensorHom f g) h).str c.str).flip base)
    (g := θ.toLinearMap ∘ₗ (tmul ((tensorAssociator k).tensorHom ((tensorAssociator k).tensorHom f g) h).str c.str).flip base)
    (TensorProduct.ext_threefold H) x

theorem ext_tensor₃' {c : (tensorAssociator k).tensorObj P' ((tensorAssociator k).tensorObj Q' R'') ⟶ X}
    [Based c] [Cyclic c] {R : _ ⟶ X}
    {η θ : (tensorAssociator k).tensorHom f ((tensorAssociator k).tensorHom g h) ≫ c ⟶ R}
    (H : ∀ (m : f.carrier) (n : g.carrier) (o : h.carrier),
      η (tmul ((tensorAssociator k).tensorHom f ((tensorAssociator k).tensorHom g h)).str c.str (m ⊗ₜ[k] (n ⊗ₜ[k] o)) base) =
        θ (tmul ((tensorAssociator k).tensorHom f ((tensorAssociator k).tensorHom g h)).str c.str (m ⊗ₜ[k] (n ⊗ₜ[k] o)) base)) :
    η = θ :=
  ext_comp_cyclic fun x => LinearMap.congr_fun
    (f := η.toLinearMap ∘ₗ (tmul ((tensorAssociator k).tensorHom f ((tensorAssociator k).tensorHom g h)).str c.str).flip base)
    (g := θ.toLinearMap ∘ₗ (tmul ((tensorAssociator k).tensorHom f ((tensorAssociator k).tensorHom g h)).str c.str).flip base)
    (TensorProduct.ext <| LinearMap.ext fun m => TensorProduct.ext' fun n o => H m n o) x

theorem ext_tensor₂ {c : (tensorAssociator k).tensorObj P' Q' ⟶ X} [Based c] [Cyclic c] {R : _ ⟶ X}
    {η θ : (tensorAssociator k).tensorHom f g ≫ c ⟶ R}
    (H : ∀ (m : f.carrier) (n : g.carrier),
      η (tmul ((tensorAssociator k).tensorHom f g).str c.str (m ⊗ₜ[k] n) base) =
        θ (tmul ((tensorAssociator k).tensorHom f g).str c.str (m ⊗ₜ[k] n) base)) : η = θ :=
  ext_comp_cyclic fun x => LinearMap.congr_fun
    (f := η.toLinearMap ∘ₗ (tmul ((tensorAssociator k).tensorHom f g).str c.str).flip base)
    (g := θ.toLinearMap ∘ₗ (tmul ((tensorAssociator k).tensorHom f g).str c.str).flip base)
    (TensorProduct.ext' H) x

theorem ext_unit_left {c : (tensorAssociator k).tensorObj ((tensorAssociator k).tensorObj (tensorUnit k).unit P') Q' ⟶ X}
    [Based c] [Cyclic c] {R : _ ⟶ X}
    {η θ : (tensorAssociator k).tensorHom ((tensorAssociator k).tensorHom (𝟙 (tensorUnit k).unit) f) g ≫ c ⟶ R}
    (H : ∀ (m : f.carrier) (n : g.carrier),
      η (tmul ((tensorAssociator k).tensorHom ((tensorAssociator k).tensorHom (𝟙 (tensorUnit k).unit) f) g).str c.str
          (((1 : k) ⊗ₜ[k] m) ⊗ₜ[k] n) base) =
        θ (tmul ((tensorAssociator k).tensorHom ((tensorAssociator k).tensorHom (𝟙 (tensorUnit k).unit) f) g).str c.str
          (((1 : k) ⊗ₜ[k] m) ⊗ₜ[k] n) base)) : η = θ :=
  ext_tensor₃ fun (r : k) m n => by
    have e : ((r ⊗ₜ[k] m) ⊗ₜ[k] n) = (((1 : k) ⊗ₜ[k] (r • m)) ⊗ₜ[k] n) := by
      rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    exact Eq.trans (congrArg (fun z => η (tmul _ c.str z base)) e)
      ((H (r • m) n).trans (congrArg (fun z => θ (tmul _ c.str z base)) e).symm)

theorem ext_unit_middle {c : (tensorAssociator k).tensorObj ((tensorAssociator k).tensorObj P' (tensorUnit k).unit) Q' ⟶ X}
    [Based c] [Cyclic c] {R : _ ⟶ X}
    {η θ : (tensorAssociator k).tensorHom ((tensorAssociator k).tensorHom f (𝟙 (tensorUnit k).unit)) g ≫ c ⟶ R}
    (H : ∀ (m : f.carrier) (n : g.carrier),
      η (tmul ((tensorAssociator k).tensorHom ((tensorAssociator k).tensorHom f (𝟙 (tensorUnit k).unit)) g).str c.str
          ((m ⊗ₜ[k] (1 : k)) ⊗ₜ[k] n) base) =
        θ (tmul ((tensorAssociator k).tensorHom ((tensorAssociator k).tensorHom f (𝟙 (tensorUnit k).unit)) g).str c.str
          ((m ⊗ₜ[k] (1 : k)) ⊗ₜ[k] n) base)) : η = θ :=
  ext_tensor₃ fun m (r : k) n => by
    have e : ((m ⊗ₜ[k] r) ⊗ₜ[k] n) = (((r • m) ⊗ₜ[k] (1 : k)) ⊗ₜ[k] n) := by
      rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    exact Eq.trans (congrArg (fun z => η (tmul _ c.str z base)) e)
      ((H (r • m) n).trans (congrArg (fun z => θ (tmul _ c.str z base)) e).symm)

theorem ext_unit_right {c : (tensorAssociator k).tensorObj ((tensorAssociator k).tensorObj P' Q') (tensorUnit k).unit ⟶ X}
    [Based c] [Cyclic c] {R : _ ⟶ X}
    {η θ : (tensorAssociator k).tensorHom ((tensorAssociator k).tensorHom f g) (𝟙 (tensorUnit k).unit) ≫ c ⟶ R}
    (H : ∀ (m : f.carrier) (n : g.carrier),
      η (tmul ((tensorAssociator k).tensorHom ((tensorAssociator k).tensorHom f g) (𝟙 (tensorUnit k).unit)).str c.str
          ((m ⊗ₜ[k] n) ⊗ₜ[k] (1 : k)) base) =
        θ (tmul ((tensorAssociator k).tensorHom ((tensorAssociator k).tensorHom f g) (𝟙 (tensorUnit k).unit)).str c.str
          ((m ⊗ₜ[k] n) ⊗ₜ[k] (1 : k)) base)) : η = θ :=
  ext_tensor₃ fun m n (r : k) => by
    have e : ((m ⊗ₜ[k] n) ⊗ₜ[k] r) = (((r • m) ⊗ₜ[k] n) ⊗ₜ[k] (1 : k)) := by
      rw [← TensorProduct.smul_tmul', TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    exact Eq.trans (congrArg (fun z => η (tmul _ c.str z base)) e)
      ((H (r • m) n).trans (congrArg (fun z => θ (tmul _ c.str z base)) e).symm)

end Ext

end Alg2

end Morita
