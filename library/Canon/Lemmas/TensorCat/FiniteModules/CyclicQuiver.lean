/-
Modules over the algebra of the cyclic quiver with two vertices and radical square zero: an
infinite chain of adjoint functors that is not ambidextrous.
-/
import Canon.Lemmas.TensorCat.FiniteModules.Basic
import Canon.Lemmas.TensorCat.RightExactLinear
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# A chain of adjoint functors that does not repeat a pair

Let `B` be the algebra of the cyclic quiver with two vertices and one arrow in each
direction, modulo the paths of length two (`CyclicQuiverAlgebra`): it has the basis
`e₀, e₁, a₀, a₁` of the two idempotents and the two arrows, and is self-injective without
being symmetric. For a vertex `i`,

* `cornerFunctor k i` is the functor `M ↦ eᵢ M` from finitely generated `B`-modules to
  finite-dimensional vector spaces, and
* `inducedFunctor k i` is the functor `V ↦ B eᵢ ⊗ V` in the other direction
  (`InducedModule` is `B eᵢ ⊗ V` in the coordinates of the basis of `B eᵢ`).

Both are right exact linear. The induced module at `i` is left adjoint to the part fixed by
`eᵢ` (`inducedCornerAdjunction`), and the part fixed by `eᵢ` is left adjoint to the induced
module at the *other* vertex (`cornerInducedAdjunction`). So the functors form the infinite
chain of adjunctions

`⋯ ⊣ inducedFunctor k i ⊣ cornerFunctor k i ⊣ inducedFunctor k (!i) ⊣ cornerFunctor k (!i) ⊣ ⋯`

of period four, in which no functor is both left and right adjoint to its neighbour:
the induced modules at the two vertices are not isomorphic (`isEmpty_iso_inducedFunctor`),
so no functor is both left and right adjoint to `cornerFunctor k i`
(`isEmpty_adjunction_of_adjunction_cornerFunctor`).
-/

open CategoryTheory CategoryTheory.Limits

universe w

namespace TensorCat.FiniteModules

/-- The algebra of the cyclic quiver with two vertices and two arrows, one in each direction,
modulo the paths of length two: the element with coordinates `diag` and `off` is
`∑ i, diag i • eᵢ + off i • aᵢ`, where `eᵢ` is the idempotent of the vertex `i` and `aᵢ` is
the arrow that ends at the vertex `i`, so `aᵢ = eᵢ aᵢ e₍¬i₎`, and the product of two arrows
is zero. -/
@[ext]
structure CyclicQuiverAlgebra (k : Type w) where
  /-- The coefficients of the two idempotents. -/
  diag : Bool → k
  /-- The coefficients of the two arrows; `off i` belongs to the arrow that ends at `i`. -/
  off : Bool → k

namespace CyclicQuiverAlgebra

variable {k : Type w} [Field k]

/-- The zero element: all coordinates zero. -/
instance instZero : Zero (CyclicQuiverAlgebra k) :=
  ⟨⟨0, 0⟩⟩

/-- Addition is coordinatewise. -/
instance instAdd : Add (CyclicQuiverAlgebra k) :=
  ⟨fun x y => ⟨x.diag + y.diag, x.off + y.off⟩⟩

/-- Negation is coordinatewise. -/
instance instNeg : Neg (CyclicQuiverAlgebra k) :=
  ⟨fun x => ⟨-x.diag, -x.off⟩⟩

/-- The additive group of the algebra of the cyclic quiver: coordinatewise. -/
instance instAddCommGroup : AddCommGroup (CyclicQuiverAlgebra k) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by ext i <;> exact add_assoc _ _ _
  zero_add x := by ext i <;> exact zero_add _
  add_zero x := by ext i <;> exact add_zero _
  neg_add_cancel x := by ext i <;> exact neg_add_cancel _
  add_comm x y := by ext i <;> exact add_comm _ _

/-- The coefficients of the idempotents of a sum. -/
@[simp]
theorem add_diag (x y : CyclicQuiverAlgebra k) (i : Bool) :
    (x + y).diag i = x.diag i + y.diag i :=
  rfl

/-- The coefficients of the arrows of a sum. -/
@[simp]
theorem add_off (x y : CyclicQuiverAlgebra k) (i : Bool) : (x + y).off i = x.off i + y.off i :=
  rfl

/-- The coefficients of the idempotents of zero. -/
@[simp]
theorem zero_diag (i : Bool) : (0 : CyclicQuiverAlgebra k).diag i = 0 :=
  rfl

/-- The coefficients of the arrows of zero. -/
@[simp]
theorem zero_off (i : Bool) : (0 : CyclicQuiverAlgebra k).off i = 0 :=
  rfl

/-- The ring structure of the algebra of the cyclic quiver: idempotents multiply
coordinatewise, an arrow is multiplied by the idempotent of its target on the left and of
its source on the right, and two arrows multiply to zero. -/
instance instRing : Ring (CyclicQuiverAlgebra k) where
  mul x y := ⟨fun i => x.diag i * y.diag i, fun i => x.diag i * y.off i + x.off i * y.diag (!i)⟩
  one := ⟨fun _ => 1, fun _ => 0⟩
  left_distrib x y z := by
    ext i
    · exact mul_add _ _ _
    · change x.diag i * (y.off i + z.off i) + x.off i * (y.diag (!i) + z.diag (!i)) =
        x.diag i * y.off i + x.off i * y.diag (!i) + (x.diag i * z.off i + x.off i * z.diag (!i))
      ring
  right_distrib x y z := by
    ext i
    · exact add_mul _ _ _
    · change (x.diag i + y.diag i) * z.off i + (x.off i + y.off i) * z.diag (!i) =
        x.diag i * z.off i + x.off i * z.diag (!i) + (y.diag i * z.off i + y.off i * z.diag (!i))
      ring
  zero_mul x := by
    ext i
    · exact zero_mul _
    · change (0 : k) * x.off i + 0 * x.diag (!i) = 0
      ring
  mul_zero x := by
    ext i
    · exact mul_zero _
    · change x.diag i * (0 : k) + x.off i * 0 = 0
      ring
  mul_assoc x y z := by
    ext i
    · exact mul_assoc _ _ _
    · change x.diag i * y.diag i * z.off i +
          (x.diag i * y.off i + x.off i * y.diag (!i)) * z.diag (!i) =
        x.diag i * (y.diag i * z.off i + y.off i * z.diag (!i)) +
          x.off i * (y.diag (!i) * z.diag (!i))
      ring
  one_mul x := by
    ext i
    · exact one_mul _
    · change (1 : k) * x.off i + 0 * x.diag (!i) = x.off i
      ring
  mul_one x := by
    ext i
    · exact mul_one _
    · change x.diag i * (0 : k) + x.off i * 1 = x.off i
      ring

/-- The coefficients of the idempotents of a product. -/
@[simp]
theorem mul_diag (x y : CyclicQuiverAlgebra k) (i : Bool) :
    (x * y).diag i = x.diag i * y.diag i :=
  rfl

/-- The coefficients of the arrows of a product. -/
@[simp]
theorem mul_off (x y : CyclicQuiverAlgebra k) (i : Bool) :
    (x * y).off i = x.diag i * y.off i + x.off i * y.diag (!i) :=
  rfl

/-- The coefficients of the idempotents of the unit. -/
@[simp]
theorem one_diag (i : Bool) : (1 : CyclicQuiverAlgebra k).diag i = 1 :=
  rfl

/-- The coefficients of the arrows of the unit. -/
@[simp]
theorem one_off (i : Bool) : (1 : CyclicQuiverAlgebra k).off i = 0 :=
  rfl

/-- Scalars act on the algebra of the cyclic quiver coordinatewise. -/
instance instModule : Module k (CyclicQuiverAlgebra k) where
  smul c x := ⟨c • x.diag, c • x.off⟩
  one_smul x := by ext i <;> exact one_mul _
  mul_smul c d x := by ext i <;> exact mul_assoc _ _ _
  smul_zero c := by ext i <;> exact mul_zero _
  smul_add c x y := by ext i <;> exact mul_add _ _ _
  add_smul c d x := by ext i <;> exact add_mul _ _ _
  zero_smul x := by ext i <;> exact zero_mul _

/-- The coefficients of the idempotents of a scalar multiple. -/
@[simp]
theorem smul_diag (c : k) (x : CyclicQuiverAlgebra k) (i : Bool) :
    (c • x).diag i = c * x.diag i :=
  rfl

/-- The coefficients of the arrows of a scalar multiple. -/
@[simp]
theorem smul_off (c : k) (x : CyclicQuiverAlgebra k) (i : Bool) : (c • x).off i = c * x.off i :=
  rfl

/-- The algebra structure of the algebra of the cyclic quiver over the field. -/
instance instAlgebra : Algebra k (CyclicQuiverAlgebra k) :=
  Algebra.ofModule
    (fun c x y => by
      ext i
      · simp [mul_assoc]
      · simp [mul_add, mul_assoc])
    (fun c x y => by
      ext i
      · simp [mul_left_comm]
      · simp [mul_add, mul_left_comm])

/-- A scalar of the field is the sum of the two idempotents with that coefficient. -/
@[simp]
theorem algebraMap_diag (c : k) (i : Bool) :
    (algebraMap k (CyclicQuiverAlgebra k) c).diag i = c := by
  rw [Algebra.algebraMap_eq_smul_one]
  simp

/-- A scalar of the field has no arrow. -/
@[simp]
theorem algebraMap_off (c : k) (i : Bool) :
    (algebraMap k (CyclicQuiverAlgebra k) c).off i = 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  simp

/-- The algebra of the cyclic quiver is finite-dimensional, of dimension four. -/
instance instFinite : Module.Finite k (CyclicQuiverAlgebra k) :=
  Module.Finite.of_surjective
    ({ toFun := fun p => ⟨p.1, p.2⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } :
      ((Bool → k) × (Bool → k)) →ₗ[k] CyclicQuiverAlgebra k)
    fun x => ⟨(x.diag, x.off), rfl⟩

/-- The idempotent of the vertex `i`. -/
def idem (k : Type w) [Field k] (i : Bool) : CyclicQuiverAlgebra k :=
  ⟨fun j => if j = i then 1 else 0, fun _ => 0⟩

/-- The arrow that ends at the vertex `i`. -/
def arrow (k : Type w) [Field k] (i : Bool) : CyclicQuiverAlgebra k :=
  ⟨fun _ => 0, fun j => if j = i then 1 else 0⟩

/-- The coefficients of the idempotents of the idempotent of a vertex. -/
@[simp]
theorem idem_diag (i j : Bool) : (idem k i).diag j = if j = i then 1 else 0 :=
  rfl

/-- The idempotent of a vertex has no arrow. -/
@[simp]
theorem idem_off (i j : Bool) : (idem k i).off j = 0 :=
  rfl

/-- An arrow has no idempotent. -/
@[simp]
theorem arrow_diag (i j : Bool) : (arrow k i).diag j = 0 :=
  rfl

/-- The coefficients of the arrows of an arrow. -/
@[simp]
theorem arrow_off (i j : Bool) : (arrow k i).off j = if j = i then 1 else 0 :=
  rfl

/-- The product of an element with the idempotent of the vertex `i`. -/
theorem mul_idem (x : CyclicQuiverAlgebra k) (i : Bool) :
    x * idem k i = x.diag i • idem k i + x.off (!i) • arrow k (!i) := by
  ext j <;> cases i <;> cases j <;> simp

/-- The product of an element with the arrow that ends at `i`. -/
theorem mul_arrow (x : CyclicQuiverAlgebra k) (i : Bool) :
    x * arrow k i = x.diag i • arrow k i := by
  ext j <;> cases i <;> cases j <;> simp

/-- The product of the idempotent of the vertex `i` with an element. -/
theorem idem_mul (i : Bool) (x : CyclicQuiverAlgebra k) :
    idem k i * x = x.diag i • idem k i + x.off i • arrow k i := by
  ext j <;> cases i <;> cases j <;> simp

/-- The product of the arrow that ends at `i` with an element. -/
theorem arrow_mul (i : Bool) (x : CyclicQuiverAlgebra k) :
    arrow k i * x = x.diag (!i) • arrow k i := by
  ext j <;> cases i <;> cases j <;> simp

/-- The element of a vertex is idempotent. -/
theorem idem_mul_idem (i : Bool) : idem k i * idem k i = idem k i := by
  ext j <;> cases i <;> cases j <;> simp

/-- An arrow is fixed by the idempotent of its target. -/
theorem idem_mul_arrow (i : Bool) : idem k i * arrow k i = arrow k i := by
  ext j <;> cases i <;> cases j <;> simp

end CyclicQuiverAlgebra


section Corner

open ModuleCat

variable (k : Type w) [Field k]

/-- The part `eᵢ M` of a module `M` over the algebra of the cyclic quiver that the idempotent
of the vertex `i` fixes, a subspace of `M`. -/
def corner (i : Bool) (M : Type w) [AddCommGroup M] [Module k M]
    [Module (CyclicQuiverAlgebra k) M] [IsScalarTower k (CyclicQuiverAlgebra k) M] :
    Submodule k M where
  carrier := {m | CyclicQuiverAlgebra.idem k i • m = m}
  add_mem' := fun {m m'} hm hm' => by
    change CyclicQuiverAlgebra.idem k i • (m + m') = m + m'
    rw [smul_add, hm, hm']
  zero_mem' := smul_zero _
  smul_mem' := fun c m hm => by
    change CyclicQuiverAlgebra.idem k i • c • m = c • m
    rw [smul_comm, hm]

variable {k} in
/-- An element belongs to `eᵢ M` exactly when the idempotent of `i` fixes it. -/
theorem mem_corner {i : Bool} {M : Type w} [AddCommGroup M] [Module k M]
    [Module (CyclicQuiverAlgebra k) M] [IsScalarTower k (CyclicQuiverAlgebra k) M] {m : M} :
    m ∈ corner k i M ↔ CyclicQuiverAlgebra.idem k i • m = m :=
  Iff.rfl

/-- The functor `M ↦ eᵢ M` from the finitely generated modules over the algebra of the cyclic
quiver to the finite-dimensional vector spaces. -/
noncomputable def cornerFunctor (i : Bool) :
    FGModuleCat.{w} (CyclicQuiverAlgebra k) ⥤ FGModuleCat.{w} k where
  obj M :=
    haveI : Module.Finite k M := finite_of_fgModuleCat k (CyclicQuiverAlgebra k) M
    FGModuleCat.of k (corner k i M)
  map {M N} f :=
    haveI : Module.Finite k M := finite_of_fgModuleCat k (CyclicQuiverAlgebra k) M
    haveI : Module.Finite k N := finite_of_fgModuleCat k (CyclicQuiverAlgebra k) N
    FGModuleCat.ofHom ((f.hom.hom.restrictScalars k).restrict fun m hm => by
      change CyclicQuiverAlgebra.idem k i • f.hom.hom m = f.hom.hom m
      rw [← map_smul, mem_corner.1 hm])

end Corner

/-- The module `P ⊗ V` over the algebra of the cyclic quiver, for a vector space `V` and the
projective module `P` generated by the idempotent of the vertex `i`, in coordinates: `P` has
the basis consisting of the idempotent and of the arrow that starts at `i`. -/
@[ext]
structure InducedModule (i : Bool) (V : Type w) where
  /-- The coefficient of the idempotent of the vertex `i`. -/
  head : V
  /-- The coefficient of the arrow that starts at the vertex `i`. -/
  tail : V

namespace InducedModule

variable {k : Type w} [Field k] {i : Bool} {V : Type w} [AddCommGroup V] [Module k V]

/-- The zero element: both coefficients zero. -/
instance instZero : Zero (InducedModule i V) :=
  ⟨⟨0, 0⟩⟩

/-- Addition is coordinatewise. -/
instance instAdd : Add (InducedModule i V) :=
  ⟨fun p q => ⟨p.head + q.head, p.tail + q.tail⟩⟩

/-- Negation is coordinatewise. -/
instance instNeg : Neg (InducedModule i V) :=
  ⟨fun p => ⟨-p.head, -p.tail⟩⟩

/-- The additive group of the induced module: coordinatewise. -/
instance instAddCommGroup : AddCommGroup (InducedModule i V) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc p q r := by ext <;> exact add_assoc _ _ _
  zero_add p := by ext <;> exact zero_add _
  add_zero p := by ext <;> exact add_zero _
  neg_add_cancel p := by ext <;> exact neg_add_cancel _
  add_comm p q := by ext <;> exact add_comm _ _

/-- The first coefficient of a sum. -/
@[simp]
theorem add_head (p q : InducedModule i V) : (p + q).head = p.head + q.head :=
  rfl

/-- The second coefficient of a sum. -/
@[simp]
theorem add_tail (p q : InducedModule i V) : (p + q).tail = p.tail + q.tail :=
  rfl

/-- The first coefficient of zero. -/
@[simp]
theorem zero_head : (0 : InducedModule i V).head = 0 :=
  rfl

/-- The second coefficient of zero. -/
@[simp]
theorem zero_tail : (0 : InducedModule i V).tail = 0 :=
  rfl

/-- The action of the algebra of the cyclic quiver on the induced module: the idempotents
scale the two coefficients, the arrow that starts at `i` takes the first coefficient to the
second, and the other arrow acts by zero. -/
instance instModule : Module (CyclicQuiverAlgebra k) (InducedModule i V) where
  smul x p := ⟨x.diag i • p.head, x.diag (!i) • p.tail + x.off (!i) • p.head⟩
  one_smul p := by
    ext
    · exact one_smul k _
    · change (1 : k) • p.tail + (0 : k) • p.head = p.tail
      rw [one_smul, zero_smul, add_zero]
  mul_smul x y p := by
    ext
    · exact mul_smul _ _ _
    · change (x.diag (!i) * y.diag (!i)) • p.tail +
          (x.diag (!i) * y.off (!i) + x.off (!i) * y.diag (!!i)) • p.head =
        x.diag (!i) • (y.diag (!i) • p.tail + y.off (!i) • p.head) +
          x.off (!i) • y.diag i • p.head
      rw [Bool.not_not, smul_add, add_smul, mul_smul, mul_smul, mul_smul, add_assoc]
  smul_zero x := by
    ext
    · exact smul_zero _
    · change x.diag (!i) • (0 : V) + x.off (!i) • (0 : V) = 0
      rw [smul_zero, smul_zero, add_zero]
  smul_add x p q := by
    ext
    · exact smul_add _ _ _
    · change x.diag (!i) • (p.tail + q.tail) + x.off (!i) • (p.head + q.head) =
        x.diag (!i) • p.tail + x.off (!i) • p.head +
          (x.diag (!i) • q.tail + x.off (!i) • q.head)
      rw [smul_add, smul_add]
      abel
  add_smul x y p := by
    ext
    · exact add_smul _ _ _
    · change (x.diag (!i) + y.diag (!i)) • p.tail + (x.off (!i) + y.off (!i)) • p.head =
        x.diag (!i) • p.tail + x.off (!i) • p.head +
          (y.diag (!i) • p.tail + y.off (!i) • p.head)
      rw [add_smul, add_smul]
      abel
  zero_smul p := by
    ext
    · exact zero_smul k _
    · change (0 : k) • p.tail + (0 : k) • p.head = 0
      rw [zero_smul, zero_smul, add_zero]

/-- The first coefficient of a multiple: the idempotent of `i` scales it. -/
@[simp]
theorem smul_head (x : CyclicQuiverAlgebra k) (p : InducedModule i V) :
    (x • p).head = x.diag i • p.head :=
  rfl

/-- The second coefficient of a multiple: the idempotent of the other vertex scales it,
and the arrow that starts at `i` adds the first coefficient. -/
@[simp]
theorem smul_tail (x : CyclicQuiverAlgebra k) (p : InducedModule i V) :
    (x • p).tail = x.diag (!i) • p.tail + x.off (!i) • p.head :=
  rfl

/-- A scalar of the field, as an element of the algebra, scales the first coefficient. -/
theorem algebraMap_smul_head (c : k) (p : InducedModule i V) :
    (algebraMap k (CyclicQuiverAlgebra k) c • p).head = c • p.head := by
  simp

/-- A scalar of the field, as an element of the algebra, scales the second coefficient. -/
theorem algebraMap_smul_tail (c : k) (p : InducedModule i V) :
    (algebraMap k (CyclicQuiverAlgebra k) c • p).tail = c • p.tail := by
  simp

/-- On the induced module at the other vertex, the arrow that ends at `i` takes the first
coefficient to the second. -/
theorem arrow_smul_tail (p : InducedModule (!i) V) :
    (CyclicQuiverAlgebra.arrow k i • p).tail = p.head := by
  simp

/-- On the induced module at the other vertex, the idempotent of `i` fixes the second
coefficient. -/
theorem idem_smul_tail (p : InducedModule (!i) V) :
    (CyclicQuiverAlgebra.idem k i • p).tail = p.tail := by
  simp

/-- The induced module of a finite-dimensional vector space is finitely generated. -/
instance instFinite [Module.Finite k V] :
    Module.Finite (CyclicQuiverAlgebra k) (InducedModule i V) := by
  let _ : Module k (InducedModule i V) :=
    Module.compHom _ (algebraMap k (CyclicQuiverAlgebra k))
  have : IsScalarTower k (CyclicQuiverAlgebra k) (InducedModule i V) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite k (InducedModule i V) :=
    Module.Finite.of_surjective
      ({ toFun := fun p => ⟨p.1, p.2⟩
         map_add' := fun _ _ => rfl
         map_smul' := fun c p => by
           ext
           · change c • p.1 = (algebraMap k (CyclicQuiverAlgebra k) c).diag i • p.1
             rw [CyclicQuiverAlgebra.algebraMap_diag]
           · change c • p.2 = (algebraMap k (CyclicQuiverAlgebra k) c).diag (!i) • p.2 +
               (algebraMap k (CyclicQuiverAlgebra k) c).off (!i) • p.1
             rw [CyclicQuiverAlgebra.algebraMap_diag, CyclicQuiverAlgebra.algebraMap_off,
               zero_smul, add_zero] } : (V × V) →ₗ[k] InducedModule i V)
      fun p => ⟨(p.head, p.tail), rfl⟩
  exact Module.Finite.of_restrictScalars_finite k (CyclicQuiverAlgebra k) _

end InducedModule

section Functors

open ModuleCat

variable (k : Type w) [Field k]

/-- A linear map `V → W` between vector spaces induces a linear map between the induced
modules, coordinatewise. -/
def InducedModule.map (i : Bool) {V W : Type w} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (f : V →ₗ[k] W) :
    InducedModule i V →ₗ[CyclicQuiverAlgebra k] InducedModule i W where
  toFun p := ⟨f p.head, f p.tail⟩
  map_add' p q := by ext <;> simp
  map_smul' x p := by ext <;> simp

/-- The functor `V ↦ P ⊗ V` from the finite-dimensional vector spaces to the finitely
generated modules over the algebra of the cyclic quiver, where `P` is the projective module
generated by the idempotent of the vertex `i`. -/
noncomputable def inducedFunctor (i : Bool) :
    FGModuleCat.{w} k ⥤ FGModuleCat.{w} (CyclicQuiverAlgebra k) where
  obj V := FGModuleCat.of (CyclicQuiverAlgebra k) (InducedModule i V)
  map f := FGModuleCat.ofHom (InducedModule.map k i f.hom.hom)

/-- The unit of the adjunction between the induced module and the part fixed by the
idempotent of the same vertex: `v ↦ eᵢ ⊗ v`. -/
noncomputable def inducedCornerUnit (i : Bool) :
    𝟭 (FGModuleCat.{w} k) ⟶ inducedFunctor k i ⋙ cornerFunctor k i where
  app V :=
    haveI : Module.Finite k ((inducedFunctor k i).obj V) :=
      finite_of_fgModuleCat k (CyclicQuiverAlgebra k) _
    FGModuleCat.ofHom
    ({ toFun := fun v => ⟨(⟨v, 0⟩ : InducedModule i V), by
         change CyclicQuiverAlgebra.idem k i • (⟨v, 0⟩ : InducedModule i V) = ⟨v, 0⟩
         ext <;> simp⟩
       map_add' := fun v v' => by
         apply Subtype.ext
         change (⟨v + v', 0⟩ : InducedModule i V) = ⟨v, 0⟩ + ⟨v', 0⟩
         ext <;> simp
       map_smul' := fun c v => by
         apply Subtype.ext
         change (⟨c • v, 0⟩ : InducedModule i V) =
           algebraMap k (CyclicQuiverAlgebra k) c • (⟨v, 0⟩ : InducedModule i V)
         ext <;> simp } : V →ₗ[k] corner k i ((inducedFunctor k i).obj V))
  naturality V W f := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (⟨f.hom.hom v, 0⟩ : InducedModule i W) = ⟨f.hom.hom v, f.hom.hom 0⟩
    rw [map_zero]

/-- The counit of the adjunction between the induced module and the part fixed by the
idempotent of the same vertex: `eᵢ ⊗ m + a ⊗ m' ↦ m + a m'`, where `a` is the arrow that
starts at `i`. -/
noncomputable def inducedCornerCounit (i : Bool) :
    cornerFunctor k i ⋙ inducedFunctor k i ⟶
      𝟭 (FGModuleCat.{w} (CyclicQuiverAlgebra k)) where
  app M :=
    haveI : Module.Finite k M := finite_of_fgModuleCat k (CyclicQuiverAlgebra k) M
    FGModuleCat.ofHom
    ({ toFun := fun p => (p.head : M) + CyclicQuiverAlgebra.arrow k (!i) • (p.tail : M)
       map_add' := fun p q => by
         change ((p.head + q.head : corner k i M) : M) +
             CyclicQuiverAlgebra.arrow k (!i) • ((p.tail + q.tail : corner k i M) : M) =
           (p.head : M) + CyclicQuiverAlgebra.arrow k (!i) • (p.tail : M) +
             ((q.head : M) + CyclicQuiverAlgebra.arrow k (!i) • (q.tail : M))
         rw [Submodule.coe_add, Submodule.coe_add, smul_add]
         abel
       map_smul' := fun x p => by
         have hh : CyclicQuiverAlgebra.idem k i • (p.head : M) = p.head := p.head.2
         change ((x.diag i • p.head : corner k i M) : M) +
             CyclicQuiverAlgebra.arrow k (!i) •
               ((x.diag (!i) • p.tail + x.off (!i) • p.head : corner k i M) : M) =
           x • ((p.head : M) + CyclicQuiverAlgebra.arrow k (!i) • (p.tail : M))
         rw [smul_add x, ← mul_smul x, CyclicQuiverAlgebra.mul_arrow, ← hh, ← mul_smul x,
           CyclicQuiverAlgebra.mul_idem, Submodule.coe_add, Submodule.coe_smul,
           Submodule.coe_smul, Submodule.coe_smul, smul_add, add_smul, smul_assoc, smul_assoc,
           smul_assoc, hh, smul_comm (CyclicQuiverAlgebra.arrow k (!i)) (x.diag (!i)),
           smul_comm (CyclicQuiverAlgebra.arrow k (!i)) (x.off (!i))]
         abel } : InducedModule i (corner k i M) →ₗ[CyclicQuiverAlgebra k] M)
  naturality M N f := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    change f.hom.hom p.head.1 + CyclicQuiverAlgebra.arrow k (!i) • f.hom.hom p.tail.1 =
      f.hom.hom (p.head.1 + CyclicQuiverAlgebra.arrow k (!i) • p.tail.1)
    rw [map_add, map_smul]

/-- The induced module of a vector space at the vertex `i` is left adjoint to the part of a
module that the idempotent of `i` fixes: a module homomorphism out of `P ⊗ V` is determined
by its values on the elements `eᵢ ⊗ v`, which the idempotent fixes. -/
noncomputable def inducedCornerAdjunction (i : Bool) :
    inducedFunctor k i ⊣ cornerFunctor k i :=
  Adjunction.mkOfUnitCounit
    { unit := inducedCornerUnit k i
      counit := inducedCornerCounit k i
      left_triangle := by
        ext V p
        change (⟨p.head, 0⟩ : InducedModule i V) +
          CyclicQuiverAlgebra.arrow k (!i) • (⟨p.tail, 0⟩ : InducedModule i V) = p
        ext <;> simp
      right_triangle := by
        ext M m
        apply Subtype.ext
        change (m.1 : M) + CyclicQuiverAlgebra.arrow k (!i) • ((0 : corner k i M) : M) = m.1
        rw [Submodule.coe_zero, smul_zero, add_zero] }

/-- The unit of the adjunction between the part fixed by the idempotent of the vertex `i`
and the induced module at the other vertex: `m ↦ e ⊗ a m + a' ⊗ eᵢ m`, where `a` is the
arrow that ends at `i`, and `e` and `a'` are the idempotent of the other vertex and the arrow
that starts there. -/
noncomputable def cornerInducedUnit (i : Bool) :
    𝟭 (FGModuleCat.{w} (CyclicQuiverAlgebra k)) ⟶
      cornerFunctor k i ⋙ inducedFunctor k (!i) where
  app M :=
    haveI : Module.Finite k M := finite_of_fgModuleCat k (CyclicQuiverAlgebra k) M
    FGModuleCat.ofHom
    ({ toFun := fun m =>
         ⟨⟨CyclicQuiverAlgebra.arrow k i • m, by
             change CyclicQuiverAlgebra.idem k i • CyclicQuiverAlgebra.arrow k i • m = _
             rw [← mul_smul, CyclicQuiverAlgebra.idem_mul_arrow]⟩,
           ⟨CyclicQuiverAlgebra.idem k i • m, by
             change CyclicQuiverAlgebra.idem k i • CyclicQuiverAlgebra.idem k i • m = _
             rw [← mul_smul, CyclicQuiverAlgebra.idem_mul_idem]⟩⟩
       map_add' := fun m m' => by
         ext
         · exact smul_add _ _ _
         · exact smul_add _ _ _
       map_smul' := fun x m => by
         ext
         · change CyclicQuiverAlgebra.arrow k i • x • m =
             x.diag (!i) • CyclicQuiverAlgebra.arrow k i • m
           rw [← mul_smul, CyclicQuiverAlgebra.arrow_mul, smul_assoc]
         · change CyclicQuiverAlgebra.idem k i • x • m =
             x.diag (!!i) • CyclicQuiverAlgebra.idem k i • m +
               x.off (!!i) • CyclicQuiverAlgebra.arrow k i • m
           rw [Bool.not_not, ← mul_smul, CyclicQuiverAlgebra.idem_mul, add_smul, smul_assoc,
             smul_assoc] } : M →ₗ[CyclicQuiverAlgebra k] InducedModule (!i) (corner k i M))
  naturality M N f := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    refine InducedModule.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact (map_smul f.hom.hom _ _).symm
    · exact (map_smul f.hom.hom _ _).symm

/-- The counit of the adjunction between the part fixed by the idempotent of the vertex `i`
and the induced module at the other vertex: the part of `P ⊗ V` that the idempotent of `i`
fixes consists of the elements `a' ⊗ v`, and the counit is `a' ⊗ v ↦ v`. -/
noncomputable def cornerInducedCounit (i : Bool) :
    inducedFunctor k (!i) ⋙ cornerFunctor k i ⟶ 𝟭 (FGModuleCat.{w} k) where
  app V :=
    haveI : Module.Finite k ((inducedFunctor k (!i)).obj V) :=
      finite_of_fgModuleCat k (CyclicQuiverAlgebra k) _
    FGModuleCat.ofHom
    ({ toFun := fun q => (q.1 : InducedModule (!i) V).tail
       map_add' := fun _ _ => rfl
       map_smul' := fun c q => by
         exact InducedModule.algebraMap_smul_tail c q.1 } :
      corner k i ((inducedFunctor k (!i)).obj V) →ₗ[k] V)
  naturality V W f := rfl

/-- The part of a module that the idempotent of the vertex `i` fixes is left adjoint to the
induced module at the other vertex: a module homomorphism `M → P ⊗ V` is determined by the
second coordinate of its values on `eᵢ M`. -/
noncomputable def cornerInducedAdjunction (i : Bool) :
    cornerFunctor k i ⊣ inducedFunctor k (!i) :=
  Adjunction.mkOfUnitCounit
    { unit := cornerInducedUnit k i
      counit := cornerInducedCounit k i
      left_triangle := by
        ext M m
        apply Subtype.ext
        exact m.2
      right_triangle := by
        ext V p
        exact InducedModule.ext (InducedModule.arrow_smul_tail p)
          (InducedModule.idem_smul_tail p) }

/-- The functor `M ↦ eᵢ M` is additive, linear and right exact: it is a left adjoint. -/
theorem isRightExactLinear_cornerFunctor (i : Bool) :
    IsRightExactLinear k (cornerFunctor k i) := by
  have hc : PreservesColimitsOfSize.{0, 0} (cornerFunctor k i) :=
    (cornerInducedAdjunction k i).leftAdjoint_preservesColimits
  refine ⟨⟨fun {M N f g} => ?_⟩, ⟨fun {M N} f c => ?_⟩,
    PreservesFiniteColimits.mk fun J _ _ => inferInstance⟩
  · apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    apply Subtype.ext
    rfl
  · apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    apply Subtype.ext
    rfl

/-- The functor `V ↦ P ⊗ V` is additive, linear and right exact: it is a left adjoint. -/
theorem isRightExactLinear_inducedFunctor (i : Bool) :
    IsRightExactLinear k (inducedFunctor k i) := by
  have hc : PreservesColimitsOfSize.{0, 0} (inducedFunctor k i) :=
    (inducedCornerAdjunction k i).leftAdjoint_preservesColimits
  refine ⟨⟨fun {V W f g} => ?_⟩, ⟨fun {V W} f c => ?_⟩,
    PreservesFiniteColimits.mk fun J _ _ => inferInstance⟩
  · apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    rfl
  · apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    exact InducedModule.ext
      (InducedModule.algebraMap_smul_head c (InducedModule.map k i f.hom.hom p)).symm
      (InducedModule.algebraMap_smul_tail c (InducedModule.map k i f.hom.hom p)).symm

/-- The induced modules at the two vertices are not isomorphic, even as functors: on the
induced module of the field at the vertex `i` the arrow that ends at `i` acts by zero, and on
the induced module at the other vertex it does not. -/
theorem isEmpty_iso_inducedFunctor (i : Bool) :
    IsEmpty (inducedFunctor k i ≅ inducedFunctor k (!i)) := by
  refine ⟨fun e => ?_⟩
  let V : FGModuleCat.{w} k := FGModuleCat.of k k
  let φ : InducedModule i k →ₗ[CyclicQuiverAlgebra k] InducedModule (!i) k :=
    (e.hom.app V).hom.hom
  let ψ : InducedModule (!i) k →ₗ[CyclicQuiverAlgebra k] InducedModule i k :=
    (e.inv.app V).hom.hom
  have h₁ : ∀ q : InducedModule (!i) k, φ (ψ q) = q := fun q =>
    congrArg (fun f => f.hom.hom q) (e.inv_hom_id_app V)
  have h₂ : ∀ p : InducedModule i k, CyclicQuiverAlgebra.arrow k i • p = 0 := fun p => by
    ext <;> simp
  have h₃ : CyclicQuiverAlgebra.arrow k i • (⟨1, 0⟩ : InducedModule (!i) k) = 0 := by
    rw [← h₁ ⟨1, 0⟩, ← map_smul, h₂, map_zero]
  have h₄ := congrArg InducedModule.tail h₃
  rw [InducedModule.arrow_smul_tail] at h₄
  exact one_ne_zero h₄

/-- No functor is both left and right adjoint to `M ↦ eᵢ M`: its left adjoint is the induced
module at the vertex `i`, and its right adjoint is the induced module at the other vertex. -/
theorem isEmpty_adjunction_of_adjunction_cornerFunctor (i : Bool)
    {G : FGModuleCat.{w} k ⥤ FGModuleCat.{w} (CyclicQuiverAlgebra k)}
    (adj : cornerFunctor k i ⊣ G) : IsEmpty (G ⊣ cornerFunctor k i) :=
  ⟨fun adj' => (isEmpty_iso_inducedFunctor k i).false
    ((adj'.leftAdjointUniq (inducedCornerAdjunction k i)).symm ≪≫
      adj.rightAdjointUniq (cornerInducedAdjunction k i))⟩

end Functors

end TensorCat.FiniteModules
