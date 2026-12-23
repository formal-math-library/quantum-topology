import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Evaluation
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.ModuleCat

/-!
# The action of a tower of algebras on its modules

In a tower a strand of colour `i` is added by a multiplicative map `shift i` of an algebra `B` to
itself that need not preserve `1`, the dot and the crossing of added strands are elements, and
central elements cut out blocks, each with a weight; several blocks may share a weight. Then `E i`
sends a module `M` to `shift i 1 • M`, on which `B` acts
through `shift i`, and `F i` is its right adjoint, coinduction.

## Main definitions

* `Canon.TwoKacMoody.Tower`: the data and the laws of a tower.
* `Canon.TwoKacMoody.Tower.action`: the action on the modules of `B`.
* `Canon.TwoKacMoody.Tower.InBlock`, `Canon.TwoKacMoody.Tower.HasWeight`: the modules in a block
  and those of a given weight.
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace Canon.TwoKacMoody

open SignedIndex

universe u v z

/-- An algebra with maps that add strands, dots and crossings on added strands and weights, subject
to the quiver Hecke relations with parameters `Q`. -/
structure Tower (k : Type z) [CommRing k] (B : Type v) [Ring B] [Algebra k B] {I : Type u}
    {X : Type*} [AddCommGroup X] {Ca : GeneralizedCartanMatrix I}
    (R : GeneralizedRootDatum Ca X) (Q : I → I → MvPolynomial (Fin 2) k) (Y : Type*) where
  /-- Add a strand of colour `i`. -/
  shift : I → (B →ₙₐ[k] B)
  /-- The dot on an added strand. -/
  dot : I → B
  /-- The crossing of two added strands, from the colours `j i` to `i j`. -/
  cross : I → I → B
  /-- The projection to a block. -/
  block : Y → B
  /-- The weight of a block. -/
  weight : Y → X
  /-- The block reached from a block by removing a strand of colour `i`. -/
  up : I → Y ≃ Y
  weight_up : ∀ i y, weight (up i y) = weight y + R.root i
  block_comm : ∀ y b, block y * b = b * block y
  shift_block : ∀ i y, shift i (block (up i y)) = shift i 1 * block y
  dot_comm : ∀ i b, dot i * shift i b = shift i b * dot i
  shift_one_mul_dot : ∀ i, shift i 1 * dot i = dot i
  cross_comm : ∀ i j b, cross i j * shift j (shift i b) = shift i (shift j b) * cross i j
  shift_one_mul_cross : ∀ i j, shift i (shift j 1) * cross i j = cross i j
  nilHecke_left : ∀ i, cross i i * shift i (dot i) - dot i * cross i i = shift i (shift i 1)
  nilHecke_right : ∀ i, shift i (dot i) * cross i i - cross i i * dot i = shift i (shift i 1)
  dotSlide_left : ∀ i j, i ≠ j → cross i j * shift j (dot i) = dot i * cross i j
  dotSlide_right : ∀ i j, i ≠ j → cross i j * dot j = shift i (dot j) * cross i j
  cross_square : ∀ i j, cross j i * cross i j =
    ∑ m ∈ (Q i j).support, MvPolynomial.coeff m (Q i j) •
      (dot j ^ m 1 * shift j (shift i 1 * dot i ^ m 0))
  braid : ∀ i j l, (i = l → i = j) →
    shift i (cross j l) * cross i l * shift l (cross i j) =
      cross i j * shift j (cross i l) * cross j l
  braid_difference : ∀ i j, i ≠ j →
    shift i (cross j i) * cross i i * shift i (cross i j) -
        cross i j * shift j (cross i i) * cross j i =
      ∑ m ∈ (Q i j).support, MvPolynomial.coeff m (Q i j) • ∑ n ∈ Finset.range (m 0),
        shift i (shift j 1 * dot j ^ m 1) * dot i ^ (m 0 - 1 - n) *
          shift i (shift j (shift i 1 * dot i ^ n))

namespace Tower

variable {k : Type z} [CommRing k] {B : Type v} [Ring B] [Algebra k B] {I : Type u} {X : Type*}
  [AddCommGroup X] {Ca : GeneralizedCartanMatrix I} {R : GeneralizedRootDatum Ca X}
  {Q : I → I → MvPolynomial (Fin 2) k} {Y : Type*} (T : Tower k B R Q Y) {i j : I}

/-- The idempotent of an added strand of colour `i`. -/
def e (i : I) : B := T.shift i 1

lemma e_mul_shift (i : I) (b : B) : T.e i * T.shift i b = T.shift i b := by
  rw [e, ← map_mul, one_mul]

lemma shift_mul_e (i : I) (b : B) : T.shift i b * T.e i = T.shift i b := by
  rw [e, ← map_mul, mul_one]

lemma e_mul_e (i : I) : T.e i * T.e i = T.e i := T.e_mul_shift i 1

lemma shift_algebraMap (i : I) (r : k) : T.shift i (algebraMap k B r) = r • T.e i := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, e]

lemma e_mul_dot_pow (i : I) (m : ℕ) : Commute (T.e i) (T.dot i ^ m) :=
  (show Commute (T.e i) (T.dot i) from (T.dot_comm i 1).symm).pow_right m

lemma dot_pow_comm (i : I) (b : B) (m : ℕ) :
    T.dot i ^ m * T.shift i b = T.shift i b * T.dot i ^ m :=
  ((show Commute (T.dot i) (T.shift i b) from T.dot_comm i b).pow_left m).eq

lemma e_mul_cross (i j : I) : T.e i * T.cross i j = T.cross i j := by
  rw [← T.shift_one_mul_cross, ← mul_assoc, e_mul_shift]

lemma cross_mul_shift_e (i j : I) : T.cross i j * T.shift j (T.e i) = T.cross i j := by
  rw [e, T.cross_comm, T.shift_one_mul_cross]

section modules

variable (i) (M : ModuleCat.{v} B)

/-- The part of a module fixed by the idempotent of an added strand. -/
def resSubgroup : AddSubgroup M where
  carrier := {m | T.e i • m = m}
  zero_mem' := smul_zero _
  add_mem' {m n} hm hn := by simp only [Set.mem_ofPred_eq] at *; rw [smul_add, hm, hn]
  neg_mem' {m} hm := by simp only [Set.mem_ofPred_eq] at *; rw [smul_neg, hm]

instance : SMul B (T.resSubgroup i M) :=
  ⟨fun b m => ⟨T.shift i b • (m : M),
    show T.e i • T.shift i b • (m : M) = _ by rw [smul_smul, e_mul_shift]⟩⟩

@[simp] lemma coe_smul_res (b : B) (m : T.resSubgroup i M) :
    ((b • m : T.resSubgroup i M) : M) = T.shift i b • (m : M) := rfl

instance : Module B (T.resSubgroup i M) where
  one_smul m := Subtype.ext m.2
  mul_smul a b m := Subtype.ext (by simp [mul_smul])
  smul_zero a := Subtype.ext (by simp)
  smul_add a m n := Subtype.ext (by simp)
  add_smul a b m := Subtype.ext (by simp [add_smul])
  zero_smul m := Subtype.ext (by simp)

/-- The linear maps `B → M` that are coinduced along the addition of a strand. -/
def coindSubgroup : AddSubgroup (B →ₗ[k] M) where
  carrier := {f | (∀ b, f (T.e i * b) = f b) ∧ ∀ c b, f (T.shift i c * b) = c • f b}
  zero_mem' := ⟨fun _ => rfl, fun c _ => (smul_zero c).symm⟩
  add_mem' {f g} hf hg :=
    ⟨fun b => by simp [hf.1, hg.1], fun c b => by simp [hf.2, hg.2, smul_add]⟩
  neg_mem' {f} hf := ⟨fun b => by simp [hf.1], fun c b => by simp [hf.2, smul_neg]⟩

instance : SMul B (T.coindSubgroup i M) :=
  ⟨fun c f => ⟨f.1 ∘ₗ LinearMap.mulRight k c,
    fun b => by simp [mul_assoc, f.2.1], fun a b => by simp [mul_assoc, f.2.2]⟩⟩

@[simp] lemma coe_smul_coind (c : B) (f : T.coindSubgroup i M) (b : B) :
    ((c • f : T.coindSubgroup i M) : B →ₗ[k] M) b = f.1 (b * c) := rfl

instance : Module B (T.coindSubgroup i M) where
  one_smul f := Subtype.ext (LinearMap.ext fun b => by simp)
  mul_smul a c f := Subtype.ext (LinearMap.ext fun b => by simp [mul_assoc])
  smul_zero c := Subtype.ext (LinearMap.ext fun b => by simp)
  smul_add c f g := Subtype.ext (LinearMap.ext fun b => by simp)
  add_smul a c f := Subtype.ext (LinearMap.ext fun b => by simp [mul_add])
  zero_smul f := Subtype.ext (LinearMap.ext fun b => by simp)

variable {M} {N : ModuleCat.{v} B}

/-- `E i` on a map. -/
def resMap (f : M ⟶ N) : T.resSubgroup i M →ₗ[B] T.resSubgroup i N where
  toFun m := ⟨f.hom m, by
    show T.e i • f.hom m = f.hom m
    rw [← map_smul, m.2]⟩
  map_add' m n := Subtype.ext (map_add f.hom _ _)
  map_smul' b m := Subtype.ext (map_smul f.hom _ _)

/-- `F i` on a map. -/
def coindMap (f : M ⟶ N) : T.coindSubgroup i M →ₗ[B] T.coindSubgroup i N where
  toFun g := ⟨(f.hom.restrictScalars k) ∘ₗ g.1, fun b => congrArg f.hom (g.2.1 b),
    fun c b => (congrArg f.hom (g.2.2 c b)).trans (map_smul f.hom c _)⟩
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ => map_add f.hom _ _)
  map_smul' _ _ := Subtype.ext rfl

end modules

/-- The functor `E i`: restriction along the addition of a strand. -/
def res (i : I) : ModuleCat.{v} B ⥤ ModuleCat.{v} B where
  obj M := ModuleCat.of B (T.resSubgroup i M)
  map f := ModuleCat.ofHom (T.resMap i f)

/-- The functor `F i`: coinduction along the addition of a strand. -/
def coind (i : I) : ModuleCat.{v} B ⥤ ModuleCat.{v} B where
  obj M := ModuleCat.of B (T.coindSubgroup i M)
  map f := ModuleCat.ofHom (T.coindMap i f)

instance (i : I) : (T.res i).Additive where
  map_add := ModuleCat.hom_ext (LinearMap.ext fun _ => Subtype.ext rfl)

instance (i : I) : (T.coind i).Additive where
  map_add :=
    ModuleCat.hom_ext (LinearMap.ext fun _ => Subtype.ext (LinearMap.ext fun _ => rfl))

instance (i : I) : (T.res i).Linear k where
  map_smul {M N} f r := ModuleCat.hom_ext (LinearMap.ext fun m => Subtype.ext (by
    show algebraMap k B r • f.hom m.1 = T.shift i (algebraMap k B r) • f.hom m.1
    conv_rhs => rw [T.shift_algebraMap, Algebra.smul_def, mul_smul, ← map_smul, m.2]))

instance (i : I) : (T.coind i).Linear k where
  map_smul {M N} f r := ModuleCat.hom_ext (LinearMap.ext fun g =>
    Subtype.ext (LinearMap.ext fun b => by
      show algebraMap k B r • f.hom (g.1 b) = f.hom (g.1 (b * algebraMap k B r))
      rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, ← map_smul]
      rfl))

/-- The functor of a signed colour. -/
def functor : SignedIndex I → ModuleCat.{v} B ⥤ ModuleCat.{v} B
  | .pos i => T.res i
  | .neg i => T.coind i

/-- The dot as a natural transformation. -/
def dotNat (i : I) : T.res i ⟶ T.res i where
  app M := ModuleCat.ofHom
    { toFun := fun m => ⟨T.dot i • (m.1 : M),
        show T.e i • T.dot i • (m.1 : M) = _ by rw [smul_smul, e, T.shift_one_mul_dot]⟩
      map_add' := fun m n => Subtype.ext (smul_add (T.dot i) _ _)
      map_smul' := fun b m => Subtype.ext (by
        show T.dot i • T.shift i b • (m.1 : M) = T.shift i b • T.dot i • (m.1 : M)
        rw [smul_smul, smul_smul, T.dot_comm]) }
  naturality M N f := ModuleCat.hom_ext (LinearMap.ext fun m =>
    Subtype.ext (map_smul f.hom _ _).symm)

/-- The crossing as a natural transformation from `E i E j` to `E j E i`. -/
def crossNat (i j : I) : T.res j ⋙ T.res i ⟶ T.res i ⋙ T.res j where
  app M := ModuleCat.ofHom (X := T.resSubgroup i ((T.res j).obj M))
    (Y := T.resSubgroup j ((T.res i).obj M))
    { toFun := fun m => ⟨⟨T.cross i j • (m.1.1 : M),
          show T.e i • T.cross i j • (m.1.1 : M) = _ by rw [smul_smul, e_mul_cross]⟩,
        Subtype.ext (show T.shift i (T.e j) • T.cross i j • (m.1.1 : M) = _ by
          rw [smul_smul, e, T.shift_one_mul_cross])⟩
      map_add' := fun m n => Subtype.ext (Subtype.ext (smul_add (T.cross i j) _ _))
      map_smul' := fun b m => Subtype.ext (Subtype.ext (by
        show T.cross i j • T.shift j (T.shift i b) • (m.1.1 : M) =
          T.shift i (T.shift j b) • T.cross i j • (m.1.1 : M)
        rw [smul_smul, smul_smul, T.cross_comm])) }
  naturality M N f := ModuleCat.hom_ext (LinearMap.ext fun m =>
    Subtype.ext (Subtype.ext (map_smul f.hom _ _).symm))

/-- The unit `m ↦ (b ↦ e i * b • m)`. -/
def unitNat (i : I) : 𝟭 (ModuleCat.{v} B) ⟶ T.res i ⋙ T.coind i where
  app M := ModuleCat.ofHom (Y := T.coindSubgroup i ((T.res i).obj M))
    { toFun := fun m => ⟨
        { toFun := fun b => ⟨(T.e i * b) • m,
            show T.e i • (T.e i * b) • m = _ by rw [smul_smul, ← mul_assoc, e_mul_e]⟩
          map_add' := fun a b => Subtype.ext (by
            show (T.e i * (a + b)) • m = (T.e i * a) • m + (T.e i * b) • m
            rw [mul_add, add_smul])
          map_smul' := fun r b => Subtype.ext (by
            show (T.e i * r • b) • m = T.shift i (algebraMap k B r) • (T.e i * b) • m
            rw [T.shift_algebraMap, smul_smul, mul_smul_comm, smul_mul_assoc, ← mul_assoc,
              e_mul_e]) },
        fun b => Subtype.ext (by
          show (T.e i * (T.e i * b)) • m = (T.e i * b) • m
          rw [← mul_assoc, e_mul_e]),
        fun c b => Subtype.ext (by
          show (T.e i * (T.shift i c * b)) • m = T.shift i c • (T.e i * b) • m
          rw [smul_smul, ← mul_assoc, ← mul_assoc, e_mul_shift, shift_mul_e])⟩
      map_add' := fun m n => Subtype.ext (LinearMap.ext fun b => Subtype.ext (smul_add _ _ _))
      map_smul' := fun c m => Subtype.ext (LinearMap.ext fun b => Subtype.ext (by
        show (T.e i * b) • c • m = (T.e i * (b * c)) • m
        rw [smul_smul, mul_assoc])) }
  naturality M N f := ModuleCat.hom_ext (LinearMap.ext fun m =>
    Subtype.ext (LinearMap.ext fun b => Subtype.ext (map_smul f.hom _ _).symm))

/-- The counit `f ↦ f (e i)`. -/
def counitNat (i : I) : T.coind i ⋙ T.res i ⟶ 𝟭 (ModuleCat.{v} B) where
  app M := ModuleCat.ofHom (X := T.resSubgroup i ((T.coind i).obj M))
    { toFun := fun f => f.1.1 (T.e i)
      map_add' := fun f g => rfl
      map_smul' := fun c f => by
        show f.1.1 (T.e i * T.shift i c) = c • f.1.1 (T.e i)
        rw [e_mul_shift, ← f.1.2.2, shift_mul_e] }
  naturality M N f := ModuleCat.hom_ext (LinearMap.ext fun g => rfl)

/-- The action of a tower on the modules of its algebra. -/
def action : Action k (ModuleCat.{v} B) I where
  G := T.functor
  additive s := by cases s <;> simp only [functor] <;> infer_instance
  linear s := by cases s <;> simp only [functor] <;> infer_instance
  dot := T.dotNat
  cross := T.crossNat
  unit := T.unitNat
  counit := T.counitNat

/-- A module lies in a block when the projection to it fixes the module. -/
def InBlock (M : ModuleCat.{v} B) (y : Y) : Prop := ∀ m : M, T.block y • m = m

/-- A module has weight `x` when it lies in a block of that weight. -/
def HasWeight (M : ModuleCat.{v} B) (x : X) : Prop := ∃ y, T.weight y = x ∧ T.InBlock M y

end Tower

end Canon.TwoKacMoody

end
