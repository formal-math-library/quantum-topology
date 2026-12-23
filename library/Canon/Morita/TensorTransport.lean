/-
The associativity, unit and symmetry equivalences of the tensor product on the Morita bicategory.
-/
import Canon.Morita.AlgTransport
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric

/-!
# Associativity, unit and symmetry of the tensor product of the Morita bicategory

The natural isomorphisms `(A ⊗ B) ⊗ C ≃ A ⊗ (B ⊗ C)`, `k ⊗ A ≃ A`, `A ⊗ k ≃ A` and
`A ⊗ B ≃ B ⊗ A` of algebras, with the same maps on bimodules, give transports between the
homomorphisms `Alg2 k × … → Alg2 k` that enter a symmetric monoidal structure.

## Main definitions

* `Morita.Alg2.tensorAssociator`, `Morita.Alg2.tensorUnit`, `Morita.Alg2.braiding`: the tensor
  product with the associator, the unit with the two unitors, and the braiding, their components
  being the companions of these isomorphisms of algebras.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace Morita

namespace Alg2

open Bimodule

variable (k : Type u) [CommRing k]

/-- Associativity of the tensor product over `k`, on algebras and on bimodules. -/
theorem assoc_isTransport : IsTransport
    ((fun X => Algebra.TensorProduct.assoc k k k X.1.1.carrier X.1.2.carrier X.2.carrier,
      fun f => TensorProduct.assoc k f.1.1.carrier f.1.2.carrier f.2.carrier) : TransportMaps (tensorLeftAssoc (tensor k))
        (tensorRightAssoc (tensor k))) :=
  ⟨fun f => ⟨fun a m => LinearMap.congr_fun₂
    (f := LinearMap.compr₂ (tensorHom (tensorHom f.1.1 f.1.2) f.2).str.lsmul.toLinearMap
      (TensorProduct.assoc k f.1.1.carrier f.1.2.carrier f.2.carrier).toLinearMap)
    (g := LinearMap.compl₂ ((tensorHom f.1.1 (tensorHom f.1.2 f.2)).str.lsmul.toLinearMap ∘ₗ
        (Algebra.TensorProduct.assoc k k k _ _ _).toLinearMap)
      (TensorProduct.assoc k f.1.1.carrier f.1.2.carrier f.2.carrier).toLinearMap)
    (TensorProduct.ext_threefold fun _ _ _ => TensorProduct.ext_threefold fun _ _ _ => rfl) a m,
    fun b m => LinearMap.congr_fun₂
    (f := LinearMap.compr₂ ((tensorHom (tensorHom f.1.1 f.1.2) f.2).str.rsmul.toLinearMap ∘ₗ
        (opLinearEquiv k).toLinearMap)
      (TensorProduct.assoc k f.1.1.carrier f.1.2.carrier f.2.carrier).toLinearMap)
    (g := LinearMap.compl₂ ((tensorHom f.1.1 (tensorHom f.1.2 f.2)).str.rsmul.toLinearMap ∘ₗ
        (opLinearEquiv k).toLinearMap ∘ₗ
          (Algebra.TensorProduct.assoc k k k _ _ _).toLinearMap)
      (TensorProduct.assoc k f.1.1.carrier f.1.2.carrier f.2.carrier).toLinearMap)
    (TensorProduct.ext_threefold fun _ _ _ => TensorProduct.ext_threefold fun _ _ _ => rfl) b.unop m⟩,
    fun {_ _ f g} η m => LinearMap.congr_fun
    (f := (TensorProduct.assoc k g.1.1.carrier g.1.2.carrier g.2.carrier).toLinearMap ∘ₗ
      (tensorHom₂ (tensorHom₂ η.1.1 η.1.2) η.2).toLinearMap)
    (g := (tensorHom₂ η.1.1 (tensorHom₂ η.1.2 η.2)).toLinearMap ∘ₗ
      (TensorProduct.assoc k f.1.1.carrier f.1.2.carrier f.2.carrier).toLinearMap)
    (TensorProduct.ext_threefold fun _ _ _ => rfl) m,
    fun X a => LinearMap.congr_fun
    (f := (TensorProduct.assoc k X.1.1.carrier X.1.2.carrier X.2.carrier).toLinearMap ∘ₗ
      ((tensorLeftAssoc (tensor k)).mapId X).inv.toLinearMap)
    (g := ((tensorRightAssoc (tensor k)).mapId X).inv.toLinearMap ∘ₗ
      (Algebra.TensorProduct.assoc k k k X.1.1.carrier X.1.2.carrier X.2.carrier).toLinearMap)
    (TensorProduct.ext_threefold fun _ _ _ => rfl) a,
    fun f g m n => LinearMap.congr_fun₂
    (f := LinearMap.compr₂ (tmul (tensorHom (tensorHom f.1.1 f.1.2) f.2).str
        (tensorHom (tensorHom g.1.1 g.1.2) g.2).str)
      ((TensorProduct.assoc k (f ≫ g).1.1.carrier (f ≫ g).1.2.carrier
          (f ≫ g).2.carrier).toLinearMap ∘ₗ
        ((tensorLeftAssoc (tensor k)).mapComp f g).inv.toLinearMap))
    (g := ((tmul (tensorHom f.1.1 (tensorHom f.1.2 f.2)).str
        (tensorHom g.1.1 (tensorHom g.1.2 g.2)).str).compl₁₂
      (TensorProduct.assoc k f.1.1.carrier f.1.2.carrier f.2.carrier).toLinearMap
      (TensorProduct.assoc k g.1.1.carrier g.1.2.carrier g.2.carrier).toLinearMap).compr₂
      ((tensorRightAssoc (tensor k)).mapComp f g).inv.toLinearMap)
    (TensorProduct.ext_threefold fun _ _ _ => TensorProduct.ext_threefold fun _ _ _ => rfl) m n⟩

/-- The left unit law of the tensor product over `k`, on algebras and on bimodules. -/
theorem left_isTransport : IsTransport
    ((fun X => Algebra.TensorProduct.lid k X.carrier,
      fun f => TensorProduct.lid k f.carrier) : TransportMaps ((Bicategory.Prod.sectR (of k k) (Alg2.{u} k)).toPseudofunctor.comp (tensor k))
        (Pseudofunctor.id (Alg2.{u} k))) :=
  ⟨fun {A B} f => ⟨fun a m => LinearMap.congr_fun₂
    (f := LinearMap.compr₂ (tensorHom (𝟙 (of k k)) f).str.lsmul.toLinearMap
      (TensorProduct.lid k f.carrier).toLinearMap)
    (g := LinearMap.compl₂ (f.str.lsmul.toLinearMap ∘ₗ
        (Algebra.TensorProduct.lid k A.carrier).toLinearMap)
      (TensorProduct.lid k f.carrier).toLinearMap)
    (TensorProduct.ext' fun (r : k) b => TensorProduct.ext' fun (q : k) x => by
      show (r * q) • f.str.lsmul b x = f.str.lsmul (r • b) (q • x)
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm q r]) a m,
    fun b m => LinearMap.congr_fun₂
    (f := LinearMap.compr₂ ((tensorHom (𝟙 (of k k)) f).str.rsmul.toLinearMap ∘ₗ
        (opLinearEquiv k).toLinearMap) (TensorProduct.lid k f.carrier).toLinearMap)
    (g := LinearMap.compl₂ (f.str.rsmul.toLinearMap ∘ₗ (opLinearEquiv k).toLinearMap ∘ₗ
        (Algebra.TensorProduct.lid k B.carrier).toLinearMap)
      (TensorProduct.lid k f.carrier).toLinearMap)
    (TensorProduct.ext' fun (r : k) b => TensorProduct.ext' fun (q : k) x => by
      show (q * r) • f.str.rsmul (op b) x = f.str.rsmul (op (r • b)) (q • x)
      rw [op_smul, map_smul, map_smul, LinearMap.smul_apply, smul_smul]) b.unop m⟩,
    fun {_ _ f g} η m => LinearMap.congr_fun
    (f := (TensorProduct.lid k g.carrier).toLinearMap ∘ₗ
      (tensorHom₂ (𝟙 (𝟙 (of k k))) η).toLinearMap)
    (g := η.toLinearMap ∘ₗ (TensorProduct.lid k f.carrier).toLinearMap)
    (TensorProduct.ext' fun (r : k) x => (map_smul η.toLinearMap r x).symm) m,
    fun X a => LinearMap.congr_fun
    (f := (TensorProduct.lid k X.carrier).toLinearMap ∘ₗ
      (((Bicategory.Prod.sectR (of k k) (Alg2.{u} k)).toPseudofunctor.comp
        (tensor k)).mapId X).inv.toLinearMap)
    (g := (Algebra.TensorProduct.lid k X.carrier).toLinearMap)
    (TensorProduct.ext' fun _ _ => rfl) a,
    fun f g m n => LinearMap.congr_fun₂
    (f := LinearMap.compr₂ (tmul (tensorHom (𝟙 (of k k)) f).str (tensorHom (𝟙 (of k k)) g).str)
      ((TensorProduct.lid k (f ≫ g).carrier).toLinearMap ∘ₗ
        (((Bicategory.Prod.sectR (of k k) (Alg2.{u} k)).toPseudofunctor.comp
          (tensor k)).mapComp f g).inv.toLinearMap))
    (g := (tmul f.str g.str).compl₁₂ (TensorProduct.lid k f.carrier).toLinearMap
      (TensorProduct.lid k g.carrier).toLinearMap)
    (TensorProduct.ext' fun (r : k) x => TensorProduct.ext' fun (q : k) y => by
      show (r * q) • tmul f.str g.str x y = tmul f.str g.str (r • x) (q • y)
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm r q]) m n⟩

/-- The right unit law of the tensor product over `k`, on algebras and on bimodules. -/
theorem right_isTransport : IsTransport
    ((fun X => Algebra.TensorProduct.rid k k X.carrier,
      fun f => TensorProduct.rid k f.carrier) : TransportMaps ((Bicategory.Prod.sectL (Alg2.{u} k) (of k k)).toPseudofunctor.comp (tensor k))
        (Pseudofunctor.id (Alg2.{u} k))) :=
  ⟨fun {A B} f => ⟨fun a m => LinearMap.congr_fun₂
    (f := LinearMap.compr₂ (tensorHom f (𝟙 (of k k))).str.lsmul.toLinearMap
      (TensorProduct.rid k f.carrier).toLinearMap)
    (g := LinearMap.compl₂ (f.str.lsmul.toLinearMap ∘ₗ
        (Algebra.TensorProduct.rid k k A.carrier).toLinearMap)
      (TensorProduct.rid k f.carrier).toLinearMap)
    (TensorProduct.ext' fun b (r : k) => TensorProduct.ext' fun x (q : k) => by
      show (r * q) • f.str.lsmul b x = f.str.lsmul (r • b) (q • x)
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm q r]) a m,
    fun b m => LinearMap.congr_fun₂
    (f := LinearMap.compr₂ ((tensorHom f (𝟙 (of k k))).str.rsmul.toLinearMap ∘ₗ
        (opLinearEquiv k).toLinearMap) (TensorProduct.rid k f.carrier).toLinearMap)
    (g := LinearMap.compl₂ (f.str.rsmul.toLinearMap ∘ₗ (opLinearEquiv k).toLinearMap ∘ₗ
        (Algebra.TensorProduct.rid k k B.carrier).toLinearMap)
      (TensorProduct.rid k f.carrier).toLinearMap)
    (TensorProduct.ext' fun b (r : k) => TensorProduct.ext' fun x (q : k) => by
      show (q * r) • f.str.rsmul (op b) x = f.str.rsmul (op (r • b)) (q • x)
      rw [op_smul, map_smul, map_smul, LinearMap.smul_apply, smul_smul]) b.unop m⟩,
    fun {_ _ f g} η m => LinearMap.congr_fun
    (f := (TensorProduct.rid k g.carrier).toLinearMap ∘ₗ
      (tensorHom₂ η (𝟙 (𝟙 (of k k)))).toLinearMap)
    (g := η.toLinearMap ∘ₗ (TensorProduct.rid k f.carrier).toLinearMap)
    (TensorProduct.ext' fun x (r : k) => (map_smul η.toLinearMap r x).symm) m,
    fun X a => LinearMap.congr_fun
    (f := (TensorProduct.rid k X.carrier).toLinearMap ∘ₗ
      (((Bicategory.Prod.sectL (Alg2.{u} k) (of k k)).toPseudofunctor.comp
        (tensor k)).mapId X).inv.toLinearMap)
    (g := (Algebra.TensorProduct.rid k k X.carrier).toLinearMap)
    (TensorProduct.ext' fun _ _ => rfl) a,
    fun f g m n => LinearMap.congr_fun₂
    (f := LinearMap.compr₂ (tmul (tensorHom f (𝟙 (of k k))).str (tensorHom g (𝟙 (of k k))).str)
      ((TensorProduct.rid k (f ≫ g).carrier).toLinearMap ∘ₗ
        (((Bicategory.Prod.sectL (Alg2.{u} k) (of k k)).toPseudofunctor.comp
          (tensor k)).mapComp f g).inv.toLinearMap))
    (g := (tmul f.str g.str).compl₁₂ (TensorProduct.rid k f.carrier).toLinearMap
      (TensorProduct.rid k g.carrier).toLinearMap)
    (TensorProduct.ext' fun x (r : k) => TensorProduct.ext' fun y (q : k) => by
      show (r * q) • tmul f.str g.str x y = tmul f.str g.str (r • x) (q • y)
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm r q]) m n⟩

/-- Symmetry of the tensor product over `k`, on algebras and on bimodules. -/
theorem braid_isTransport : IsTransport
    ((fun X => Algebra.TensorProduct.comm k X.1.carrier X.2.carrier,
      fun f => TensorProduct.comm k f.1.carrier f.2.carrier) : TransportMaps (tensor k)
        ((Bicategory.Prod.swap (Alg2.{u} k) (Alg2.{u} k)).toPseudofunctor.comp (tensor k))) :=
  ⟨fun f => ⟨fun a m => LinearMap.congr_fun₂
    (f := LinearMap.compr₂ (tensorHom f.1 f.2).str.lsmul.toLinearMap
      (TensorProduct.comm k f.1.carrier f.2.carrier).toLinearMap)
    (g := LinearMap.compl₂ ((tensorHom f.2 f.1).str.lsmul.toLinearMap ∘ₗ
        (Algebra.TensorProduct.comm k _ _).toLinearMap)
      (TensorProduct.comm k f.1.carrier f.2.carrier).toLinearMap)
    (TensorProduct.ext' fun _ _ => TensorProduct.ext' fun _ _ => rfl) a m,
    fun b m => LinearMap.congr_fun₂
    (f := LinearMap.compr₂ ((tensorHom f.1 f.2).str.rsmul.toLinearMap ∘ₗ
        (opLinearEquiv k).toLinearMap)
      (TensorProduct.comm k f.1.carrier f.2.carrier).toLinearMap)
    (g := LinearMap.compl₂ ((tensorHom f.2 f.1).str.rsmul.toLinearMap ∘ₗ
        (opLinearEquiv k).toLinearMap ∘ₗ (Algebra.TensorProduct.comm k _ _).toLinearMap)
      (TensorProduct.comm k f.1.carrier f.2.carrier).toLinearMap)
    (TensorProduct.ext' fun _ _ => TensorProduct.ext' fun _ _ => rfl) b.unop m⟩,
    fun {_ _ f g} η m => LinearMap.congr_fun
    (f := (TensorProduct.comm k g.1.carrier g.2.carrier).toLinearMap ∘ₗ
      (tensorHom₂ η.1 η.2).toLinearMap)
    (g := (tensorHom₂ η.2 η.1).toLinearMap ∘ₗ
      (TensorProduct.comm k f.1.carrier f.2.carrier).toLinearMap)
    (TensorProduct.ext' fun _ _ => rfl) m,
    fun X a => LinearMap.congr_fun
    (f := (TensorProduct.comm k X.1.carrier X.2.carrier).toLinearMap ∘ₗ
      ((tensor k).mapId X).inv.toLinearMap)
    (g := (((Bicategory.Prod.swap (Alg2.{u} k) (Alg2.{u} k)).toPseudofunctor.comp
        (tensor k)).mapId X).inv.toLinearMap ∘ₗ
      (Algebra.TensorProduct.comm k X.1.carrier X.2.carrier).toLinearMap)
    (TensorProduct.ext' fun _ _ => rfl) a,
    fun f g m n => LinearMap.congr_fun₂
    (f := LinearMap.compr₂ (tmul (tensorHom f.1 f.2).str (tensorHom g.1 g.2).str)
      ((TensorProduct.comm k (f ≫ g).1.carrier (f ≫ g).2.carrier).toLinearMap ∘ₗ
        ((tensor k).mapComp f g).inv.toLinearMap))
    (g := ((tmul (tensorHom f.2 f.1).str (tensorHom g.2 g.1).str).compl₁₂
      (TensorProduct.comm k f.1.carrier f.2.carrier).toLinearMap
      (TensorProduct.comm k g.1.carrier g.2.carrier).toLinearMap).compr₂
      (((Bicategory.Prod.swap (Alg2.{u} k) (Alg2.{u} k)).toPseudofunctor.comp
        (tensor k)).mapComp f g).inv.toLinearMap)
    (TensorProduct.ext' fun _ _ => TensorProduct.ext' fun _ _ => rfl) m n⟩

/-- The tensor product over `k` with its associator: the equivalence given by the isomorphisms
`(A ⊗ B) ⊗ C ≃ A ⊗ (B ⊗ C)` and the same maps of bimodules. Its component at `A`, `B`, `C` is
the companion of this isomorphism of algebras. -/
def tensorAssociator : TensorAssociator (Alg2.{u} k) :=
  ⟨tensor k, transportEquivalence
    (fun X => Algebra.TensorProduct.assoc k k k X.1.1.carrier X.1.2.carrier X.2.carrier,
      fun f => TensorProduct.assoc k f.1.1.carrier f.1.2.carrier f.2.carrier)
    (assoc_isTransport k)⟩

/-- The unit object `k` with the unitors, given by `k ⊗ A ≃ A` and `A ⊗ k ≃ A` and the same maps
of bimodules. -/
def tensorUnit : TensorUnit (tensorAssociator k) :=
  ⟨of k k, transportEquivalence
    (fun X => Algebra.TensorProduct.lid k X.carrier,
      fun f => TensorProduct.lid k f.carrier)
    (left_isTransport k), transportEquivalence
    (fun X => Algebra.TensorProduct.rid k k X.carrier,
      fun f => TensorProduct.rid k f.carrier)
    (right_isTransport k)⟩

/-- The braiding, given by `A ⊗ B ≃ B ⊗ A` and the same maps of bimodules. -/
def braiding : Braiding (tensorAssociator k) :=
  transportEquivalence
    (fun X => Algebra.TensorProduct.comm k X.1.carrier X.2.carrier,
      fun f => TensorProduct.comm k f.1.carrier f.2.carrier)
    (braid_isTransport k)

end Alg2

end Morita
