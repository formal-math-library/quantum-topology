import Canon.LanglandsStatement.StackLine.Tensor

/-!
# Isomorphisms of lines

Isomorphisms of lines on a prestack can be inverted and composed, inverse images and tensor
products respect them, and inverse images respect tensor products.

## Main definitions

* `LanglandsStatement.StackLine.Iso.symm`, `LanglandsStatement.StackLine.Iso.trans`.
* `LanglandsStatement.StackLine.Iso.pullback`, `LanglandsStatement.StackLine.Iso.tensor`.
* `LanglandsStatement.StackLine.pullbackTensorIso`: inverse images of tensor products.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct DerivedGeometry

namespace LanglandsStatement.StackLine

variable {k : Type u} [CommRing k] {X Y : ClassicalPrestack k}

namespace Iso

variable {L L' L'' M M' : StackLine X}

/-- The inverse of an isomorphism of lines. -/
def symm (e : Iso L L') : Iso L' L where
  app a := (e.app a).symm
  naturality φ x := (e.app _).injective (((e.app _).apply_symm_apply _).trans
    ((e.naturality φ _).trans (congrArg (L'.map φ) ((e.app _).apply_symm_apply x))).symm)

/-- The composite of two isomorphisms of lines. -/
def trans (e : Iso L L') (e' : Iso L' L'') : Iso L L'' where
  app a := (e.app a).trans (e'.app a)
  naturality φ x := (congrArg (e'.app _) (e.naturality φ x)).trans (e'.naturality φ _)

/-- The tensor product of two isomorphisms of lines. -/
def tensor (e : Iso L L') (f : Iso M M') : Iso (L.tensor M) (L'.tensor M') where
  app a := TensorProduct.congr (e.app a) (f.app a)
  naturality {a b} φ x := by
    induction x using TensorProduct.induction_on with
    | zero => exact (congrArg _ (map_zero _)).trans ((map_zero _).trans
        ((congrArg _ (map_zero _)).trans (map_zero _)).symm)
    | tmul x y => exact congrArg₂ (· ⊗ₜ[X.p.obj b] ·) (e.naturality φ x) (f.naturality φ y)
    | add x y hx hy => exact (congrArg _ (map_add _ _ _)).trans ((map_add _ _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans
          ((congrArg _ (map_add _ _ _)).trans (map_add _ _ _)).symm))

/-- The inverse image of an isomorphism of lines. -/
def pullback (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory) (e : Iso L L') :
    Iso (L.pullback F) (L'.pullback F) where
  app a :=
    { e.app (F.obj a) with
      map_smul' := fun _ x => (e.app (F.obj a)).map_smul _ x }
  naturality φ x := e.naturality (F.map φ) x

end Iso

variable (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory) (L M : StackLine X)

/-- The product of elements of two inverse images, at a point. -/
def pullbackProduct (a : Y.obj) : ((L.pullback F).tensor (M.pullback F)).module a →ₗ[Y.p.obj a]
    ((L.tensor M).pullback F).module a :=
  let σ : Y.p.obj a ⟶ X.p.obj (F.obj a) := eqToHom (F.w_obj a).symm
  let f (x : L.module (F.obj a)) (y : M.module (F.obj a)) : (L.tensor M).module (F.obj a) :=
    x ⊗ₜ[X.p.obj (F.obj a)] y
  TensorProduct.lift (LinearMap.mk₂ (Y.p.obj a) (M := (L.pullback F).module a)
    (Nₗ := (M.pullback F).module a) (Pₗ := ((L.tensor M).pullback F).module a) f
    (fun x x' y => TensorProduct.add_tmul (R := X.p.obj (F.obj a)) (M := L.module (F.obj a))
      (N := M.module (F.obj a)) x x' y)
    (fun r x y => (TensorProduct.smul_tmul' (R := X.p.obj (F.obj a)) (M := L.module (F.obj a))
      (N := M.module (F.obj a)) (σ.hom r) x y).symm)
    (fun x y y' => TensorProduct.tmul_add (R := X.p.obj (F.obj a)) (M := L.module (F.obj a))
      (N := M.module (F.obj a)) x y y')
    (fun r x y => TensorProduct.tmul_smul (R := X.p.obj (F.obj a)) (M := L.module (F.obj a))
      (N := M.module (F.obj a)) (σ.hom r) x y))

/-- The products are all elements. -/
theorem surjective_pullbackProduct (a : Y.obj) : Function.Surjective (pullbackProduct F L M a) :=
  fun z => by
    let z' : L.module (F.obj a) ⊗[X.p.obj (F.obj a)] M.module (F.obj a) := z
    change ∃ w, pullbackProduct F L M a w = z'
    induction z' using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul x y => exact ⟨(show (L.pullback F).module a from x) ⊗ₜ
        (show (M.pullback F).module a from y), rfl⟩
    | add w w' hw hw' =>
      obtain ⟨v, hv⟩ := hw
      obtain ⟨v', hv'⟩ := hw'
      exact ⟨v + v', (map_add _ _ _).trans (congrArg₂ (· + ·) hv hv')⟩

/-- The inverse image of a tensor product is the tensor product of the inverse images. -/
def pullbackTensorIso :
    Iso ((L.pullback F).tensor (M.pullback F)) ((L.tensor M).pullback F) where
  app a := LinearEquiv.ofBijective (pullbackProduct F L M a)
    (Module.Invertible.bijective_of_surjective (surjective_pullbackProduct F L M a))
  naturality {a b} φ x := by
    induction x using TensorProduct.induction_on with
    | zero => exact (congrArg _ (map_zero _)).trans ((map_zero _).trans
        ((congrArg _ (map_zero _)).trans (map_zero _)).symm)
    | tmul x y => rfl
    | add x y hx hy => exact (congrArg _ (map_add _ _ _)).trans ((map_add _ _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans
          ((congrArg _ (map_add _ _ _)).trans (map_add _ _ _)).symm))

end LanglandsStatement.StackLine

end
