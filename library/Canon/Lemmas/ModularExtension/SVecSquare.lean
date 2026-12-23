import Canon.Lemmas.AbelianCocycle.Basic
import Canon.Lemmas.DeligneProduct.ProductFunctor
import Canon.Lemmas.DeligneProduct.Subcategory
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.SubgroupModular
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.TensorCat.Condensable
import Canon.TensorCat.VecG.Pivotal

/-!
# The Deligne square of super vector spaces, in the matrix model

The category of super vector spaces is, up to braided equivalence, the category of
`ℤ/2`-graded vector spaces with trivial associator and braiding `(-1)^(a b)`
(`TensorCat.VecG.sVecCocycle`).  Its Deligne square is the category of `ℤ/2 × ℤ/2`-graded
vector spaces with trivial associator and braiding `(-1)^(a a' + b b')`: the two factors are
embedded along `a ↦ (a, 0)` and `b ↦ (0, b)`, they centralize each other, they meet in the
unit object only, and every line `δ_(a, b)` is the tensor product `δ_(a, 0) ⊗ δ_(0, b)`.

The file also contains the algebra `δ_1 ⊕ δ_x` of an element `x` of order two of the grading
group, in any category of graded vector spaces with trivial associator:
`TensorCat.VecG.lineAlg`, with its unit `TensorCat.VecG.lineAlgOne` and its multiplication
`TensorCat.VecG.lineAlgMul`, the group algebra of the group with two elements.  It is
commutative when `x` braids trivially with itself, separable when `2` is invertible, and its
underlying object is a direct sum of the unit object and the line `δ_x`.  In the Deligne square
of super vector spaces the algebra of the diagonal element `(1, 1)` is the algebra whose local
modules form the product over super vector spaces.

* `TensorCat.VecG.lineAlgMonObj`: the algebra structure of `δ_1 ⊕ δ_x`.
* `TensorCat.VecG.isCommMonObj_lineAlg`, `TensorCat.VecG.isSeparableAlgebra_lineAlg`,
  `TensorCat.VecG.isCondensable_lineAlg`: it is commutative, separable, condensable.
* `TensorCat.VecG.lineAlgBicone`, `TensorCat.VecG.exists_binaryBicone_lineAlg`: it is a
  biproduct of the unit object and `δ_x`.
* `TensorCat.VecG.sVecSqCocycle`: the abelian 3-cocycle of the square.
* `TensorCat.VecG.sVecSqFst`, `TensorCat.VecG.sVecSqSnd`: the embeddings of the two factors.
* `TensorCat.VecG.sVecSqT`: the functor `(X, Y) ↦ X ⊠ Y`, the tensor product of the images of
  `X` and `Y` under the two embeddings; it is monoidal.
* `TensorCat.VecG.isProdBraided_sVecSqT`: it is braided for the direct product braiding.
* `TensorCat.VecG.isDeligneProduct_sVecSqT`: it exhibits the target as the Deligne product of
  the matrix model of super vector spaces with itself.
* `TensorCat.VecG.sVecSqAlg`: the diagonal algebra `δ_(0, 0) ⊕ δ_(1, 1)` of the square, with
  `TensorCat.VecG.isCondensable_sVecSqAlg` and `TensorCat.VecG.exists_binaryBicone_sVecSqAlg`.
-/

universe u v

open CategoryTheory MonoidalCategory CategoryTheory.Limits groupCohomology

open scoped MonObj

namespace TensorCat

namespace VecG

/-! ### The algebra `δ_1 ⊕ δ_x` of an element of order two -/

section LineAlg

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- The object `δ_1 ⊕ δ_x`: two basis vectors, `false` of degree `1` and `true` of degree `x`. -/
abbrev lineAlg (x : G) : VecG k ω := Obj.of k ω Bool fun b => bif b then x else 1

variable {ω}

theorem lineAlg_deg_false (x : G) : (lineAlg (k := k) ω x).deg false = 1 := rfl

theorem lineAlg_deg_true (x : G) : (lineAlg (k := k) ω x).deg true = x := rfl

/-- The unit `δ_1 ⟶ δ_1 ⊕ δ_x`: the inclusion of the first summand. -/
def lineAlgOne (x : G) : 𝟙_ (VecG k ω) ⟶ lineAlg ω x :=
  ofMat (fun _ b => if b = false then 1 else 0) (fun _ b _ => by
    rcases b with _ | _
    · exact absurd rfl ‹_›
    · rfl)

/-- The multiplication of `δ_1 ⊕ δ_x` for `x * x = 1`: the basis vectors multiply as the group
with two elements. -/
def lineAlgMul (x : G) (hx : x * x = 1) : lineAlg ω x ⊗ lineAlg ω x ⟶ lineAlg (k := k) ω x :=
  ofMat (fun p b => if xor p.1 p.2 = b then 1 else 0) (fun p b h => by
    refine if_neg fun hb => h ?_
    subst hb
    obtain ⟨a, b⟩ := p
    change (bif a then x else 1) * (bif b then x else 1) = bif xor a b then x else 1
    cases a <;> cases b
    · exact one_mul 1
    · exact one_mul x
    · exact mul_one x
    · exact hx)

theorem mat_lineAlgOne (x : G) (u : PUnit) (b : Bool) :
    mat (lineAlgOne (k := k) (ω := ω) x) u b = if b = false then 1 else 0 := rfl

theorem mat_lineAlgMul (x : G) (hx : x * x = 1) (p : Bool × Bool) (b : Bool) :
    mat (lineAlgMul (k := k) (ω := ω) x hx) p b = if xor p.1 p.2 = b then 1 else 0 := rfl

end LineAlg

section LineAlgMon

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- For a cocycle with trivial values and an element `x` with `x * x = 1`, the object
`δ_1 ⊕ δ_x` is an algebra: the group algebra of the group with two elements, graded by `x`. -/
@[instance_reducible]
def lineAlgMonObj (hω : ∀ a b c, ω.1 a b c = 1) (x : G) (hx : x * x = 1) :
    MonObj (lineAlg (k := k) ω x) where
  one := lineAlgOne x
  mul := lineAlgMul x hx
  one_mul := by
    apply hom_ext
    rintro ⟨u, a⟩ b
    rw [mat_whiskerRight_comp, mat_leftUnitor_hom, hω]
    change ∑ y : Bool, _ = _
    rw [Fintype.sum_bool]
    simp only [mat_lineAlgOne, mat_lineAlgMul]
    cases a <;> cases b <;> simp
  mul_one := by
    apply hom_ext
    rintro ⟨a, u⟩ b
    rw [mat_whiskerLeft_comp, mat_rightUnitor_hom, hω]
    change ∑ y : Bool, _ = _
    rw [Fintype.sum_bool]
    simp only [mat_lineAlgOne, mat_lineAlgMul]
    cases a <;> cases b <;> simp
  mul_assoc := by
    apply hom_ext
    rintro ⟨⟨a, b⟩, c⟩ d
    rw [mat_associator_hom_comp, mat_whiskerRight_comp, mat_whiskerLeft_comp, hω]
    change ∑ y : Bool, _ = _ * ∑ y : Bool, _
    rw [Fintype.sum_bool, Fintype.sum_bool]
    simp only [mat_lineAlgMul]
    cases a <;> cases b <;> cases c <;> cases d <;> simp

end LineAlgMon

section LineAlgComm

variable {k : Type u} [CommRing k] {G : Type v} [CommGroup G] {ζ : mulAbelianCocycles₃ G kˣ}

/-- For an abelian 3-cocycle with trivial associator and an element `x` of order two with
trivial self-braiding, the algebra `δ_1 ⊕ δ_x` is commutative. -/
theorem isCommMonObj_lineAlg (hω : ∀ a b c, ζ.1.1 a b c = 1) (x : G) (hx : x * x = 1)
    (hc : ζ.1.2 x x = 1) :
    letI := lineAlgMonObj (k := k) (ω := mulAbelianCocycles₃.toCocycle ζ) hω x hx
    IsCommMonObj (lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x) := by
  let _ := lineAlgMonObj (k := k) (ω := mulAbelianCocycles₃.toCocycle ζ) hω x hx
  have h11 : ζ.1.2 1 1 = 1 := ζ.2.quad_one
  have hx1 : ζ.1.2 x 1 = 1 := by rw [ζ.2.braid_one_right, hω, hω, one_mul]
  have h1x : ζ.1.2 1 x = 1 := by
    have h := ζ.2.pairing_one_left x
    rwa [hx1, mul_one] at h
  refine ⟨?_⟩
  apply hom_ext
  rintro ⟨a, b⟩ d
  rw [braiding_hom_eq, mat_mono_comp]
  change ((ζ.1.2 ((lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x).deg a)
    ((lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x).deg b) : kˣ) : k) *
      mat (lineAlgMul x hx) (b, a) d = mat (lineAlgMul x hx) (a, b) d
  rw [mat_lineAlgMul, mat_lineAlgMul]
  cases a <;> cases b <;> cases d <;>
    simp [lineAlg_deg_false, lineAlg_deg_true, h11, hx1, h1x, hc]

end LineAlgComm

section LineAlgBicone

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- The inclusion of the second summand `δ_x ⟶ δ_1 ⊕ δ_x`. -/
def lineAlgInr (x : G) : single k ω x ⟶ lineAlg ω x :=
  ofMat (fun _ b => if b = true then 1 else 0) (fun _ b h => by
    rcases b with _ | _
    · rfl
    · exact absurd rfl h)

/-- The projection `δ_1 ⊕ δ_x ⟶ δ_1` to the first summand. -/
def lineAlgFst (x : G) : lineAlg ω x ⟶ 𝟙_ (VecG k ω) :=
  ofMat (fun b _ => if b = false then 1 else 0) (fun b _ h => by
    rcases b with _ | _
    · exact absurd rfl h
    · rfl)

/-- The projection `δ_1 ⊕ δ_x ⟶ δ_x` to the second summand. -/
def lineAlgSnd (x : G) : lineAlg ω x ⟶ single k ω x :=
  ofMat (fun b _ => if b = true then 1 else 0) (fun b _ h => by
    rcases b with _ | _
    · rfl
    · exact absurd rfl h)

theorem mat_lineAlgInr (x : G) (u : PUnit) (b : Bool) :
    mat (lineAlgInr (k := k) (ω := ω) x) u b = if b = true then 1 else 0 := rfl

theorem mat_lineAlgFst (x : G) (b : Bool) (u : PUnit) :
    mat (lineAlgFst (k := k) (ω := ω) x) b u = if b = false then 1 else 0 := rfl

theorem mat_lineAlgSnd (x : G) (b : Bool) (u : PUnit) :
    mat (lineAlgSnd (k := k) (ω := ω) x) b u = if b = true then 1 else 0 := rfl

/-- The object `δ_1 ⊕ δ_x` as a binary bicone over the unit object and `δ_x`, with the unit of
the algebra as first inclusion. -/
def lineAlgBicone (x : G) : BinaryBicone (𝟙_ (VecG k ω)) (single k ω x) where
  pt := lineAlg ω x
  fst := lineAlgFst x
  snd := lineAlgSnd x
  inl := lineAlgOne x
  inr := lineAlgInr x
  inl_fst := by
    apply hom_ext
    rintro ⟨⟩ ⟨⟩
    rw [mat_comp_apply]
    change ∑ y : Bool, _ = _
    rw [Fintype.sum_bool]
    simp only [mat_lineAlgOne, mat_lineAlgFst]
    simp
  inl_snd := by
    apply hom_ext
    rintro ⟨⟩ ⟨⟩
    rw [mat_comp_apply]
    change ∑ y : Bool, _ = _
    rw [Fintype.sum_bool]
    simp only [mat_lineAlgOne, mat_lineAlgSnd]
    simp
  inr_fst := by
    apply hom_ext
    rintro ⟨⟩ ⟨⟩
    rw [mat_comp_apply]
    change ∑ y : Bool, _ = _
    rw [Fintype.sum_bool]
    simp only [mat_lineAlgInr, mat_lineAlgFst]
    simp
  inr_snd := by
    apply hom_ext
    rintro ⟨⟩ ⟨⟩
    rw [mat_comp_apply]
    change ∑ y : Bool, _ = _
    rw [Fintype.sum_bool]
    simp only [mat_lineAlgInr, mat_lineAlgSnd]
    simp

theorem lineAlgFst_comp_one_add_snd_comp_inr (x : G) :
    lineAlgFst x ≫ lineAlgOne x + lineAlgSnd x ≫ lineAlgInr x = 𝟙 (lineAlg (k := k) ω x) := by
  apply hom_ext
  rintro a b
  rw [mat_add, Matrix.add_apply, mat_comp_apply, mat_comp_apply]
  change ∑ y : PUnit, _ + ∑ y : PUnit, _ = _
  rw [Fintype.sum_unique, Fintype.sum_unique, mat_lineAlgOne, mat_lineAlgInr, mat_lineAlgFst,
    mat_lineAlgSnd, mat_id_apply]
  cases a <;> cases b <;> simp

/-- Any object isomorphic to `δ_x` is a complement of the unit object in `δ_1 ⊕ δ_x`: there is
a biproduct of the unit object and that object whose underlying object is `δ_1 ⊕ δ_x`. -/
theorem exists_binaryBicone_lineAlg (x : G) {Y : VecG k ω} (e : Y ≅ single k ω x) :
    ∃ b : BinaryBicone (𝟙_ (VecG k ω)) Y,
      Nonempty b.IsBilimit ∧ Nonempty (lineAlg ω x ≅ b.pt) := by
  let b : BinaryBicone (𝟙_ (VecG k ω)) Y :=
    { pt := lineAlg ω x
      fst := lineAlgFst x
      snd := lineAlgSnd x ≫ e.inv
      inl := lineAlgOne x
      inr := e.hom ≫ lineAlgInr x
      inl_fst := (lineAlgBicone x).inl_fst
      inl_snd := by
        rw [← Category.assoc, show lineAlgOne x ≫ lineAlgSnd x = 0 from (lineAlgBicone x).inl_snd,
          zero_comp]
      inr_fst := by
        rw [Category.assoc, show lineAlgInr x ≫ lineAlgFst x = 0 from (lineAlgBicone x).inr_fst,
          comp_zero]
      inr_snd := by
        rw [Category.assoc, ← Category.assoc (lineAlgInr x),
          show lineAlgInr x ≫ lineAlgSnd x = 𝟙 _ from (lineAlgBicone x).inr_snd,
          Category.id_comp, Iso.hom_inv_id] }
  refine ⟨b, ⟨isBinaryBilimitOfTotal b ?_⟩, ⟨Iso.refl _⟩⟩
  change lineAlgFst x ≫ lineAlgOne x + (lineAlgSnd x ≫ e.inv) ≫ e.hom ≫ lineAlgInr x = 𝟙 _
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  exact lineAlgFst_comp_one_add_snd_comp_inr x

/-- For `x ≠ 1` the morphisms from the unit object to `δ_1 ⊕ δ_x` are the multiples of the
unit of the algebra. -/
def lineAlgUnitHomEquiv {x : G} (hx1 : x ≠ 1) : (𝟙_ (VecG k ω) ⟶ lineAlg ω x) ≃ₗ[k] k where
  toFun f := mat f PUnit.unit false
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := a • lineAlgOne x
  left_inv f := by
    have h0 : mat f PUnit.unit true = 0 := mat_eq_zero f (fun h => hx1 h.symm)
    apply hom_ext
    rintro ⟨⟩ b
    rw [mat_smul, Matrix.smul_apply, mat_lineAlgOne]
    cases b
    · simp
    · rw [h0]
      simp
  right_inv a := by
    change mat (a • lineAlgOne (k := k) (ω := ω) x) PUnit.unit false = a
    rw [mat_smul, Matrix.smul_apply, mat_lineAlgOne]
    simp

end LineAlgBicone

section LineAlgSeparable

variable {k : Type u} [Field k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- The section of the multiplication of `δ_1 ⊕ δ_x` when `2` is invertible: a basis vector
goes to half of the sum of the two ways of writing it as a product. -/
def lineAlgSection (x : G) (hx : x * x = 1) :
    lineAlg (k := k) ω x ⟶ lineAlg ω x ⊗ lineAlg ω x :=
  ofMat (fun a p => if xor p.1 p.2 = a then 2⁻¹ else 0) (fun a p h => by
    refine if_neg fun hb => h ?_
    subst hb
    obtain ⟨a, b⟩ := p
    change (bif xor a b then x else 1) = (bif a then x else 1) * (bif b then x else 1)
    cases a <;> cases b
    · exact (one_mul 1).symm
    · exact (one_mul x).symm
    · exact (mul_one x).symm
    · exact hx.symm)

theorem mat_lineAlgSection (x : G) (hx : x * x = 1) (a : Bool) (p : Bool × Bool) :
    mat (lineAlgSection (k := k) (ω := ω) x hx) a p = if xor p.1 p.2 = a then 2⁻¹ else 0 := rfl

/-- When `2` is invertible the algebra `δ_1 ⊕ δ_x` is separable. -/
theorem isSeparableAlgebra_lineAlg (hω : ∀ a b c, ω.1 a b c = 1) (x : G) (hx : x * x = 1)
    (h2 : (2 : k) ≠ 0) :
    letI := lineAlgMonObj (k := k) hω x hx
    IsSeparableAlgebra (lineAlg (k := k) ω x) := by
  let _ := lineAlgMonObj (k := k) hω x hx
  have h22 : (2⁻¹ : k) + 2⁻¹ = 1 := by rw [← two_mul, mul_inv_cancel₀ h2]
  refine ⟨lineAlgSection x hx, ?_, ?_, ?_⟩
  · apply hom_ext
    rintro a d
    rw [mat_comp_apply]
    change ∑ y : Bool × Bool, mat (lineAlgSection x hx) a y * mat (lineAlgMul x hx) y d = _
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
      mat_id_apply]
    simp only [mat_lineAlgSection, mat_lineAlgMul]
    cases a <;> cases d <;> simp [h22]
  · apply hom_ext
    rintro ⟨a, b⟩ ⟨d, e⟩
    have key : ∀ y : Bool × Bool,
        mat ((α_ (lineAlg ω x) (lineAlg ω x) (lineAlg ω x)).inv ≫
          lineAlgMul (k := k) x hx ▷ lineAlg ω x) (a, y) (d, e) =
          if y.2 = e then (if xor a y.1 = d then 1 else 0) else 0 := by
      intro y
      rw [mat_associator_inv_comp, mat_whiskerRight, hω, mat_lineAlgMul]
      simp
    change mat (lineAlg ω x ◁ lineAlgSection x hx ≫
      (α_ (lineAlg ω x) (lineAlg ω x) (lineAlg ω x)).inv ≫
        lineAlgMul (k := k) x hx ▷ lineAlg ω x) (a, b) (d, e) =
      mat (lineAlgMul x hx ≫ lineAlgSection x hx) (a, b) (d, e)
    rw [mat_whiskerLeft_comp, mat_comp_apply]
    change ∑ y : Bool × Bool, _ = ∑ y : Bool, _
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
      Fintype.sum_bool]
    simp only [key, mat_lineAlgSection, mat_lineAlgMul]
    cases a <;> cases b <;> cases d <;> cases e <;> simp
  · apply hom_ext
    rintro ⟨a, b⟩ ⟨d, e⟩
    have key : ∀ y : Bool × Bool,
        mat ((α_ (lineAlg ω x) (lineAlg ω x) (lineAlg ω x)).hom ≫
          lineAlg ω x ◁ lineAlgMul (k := k) x hx) (y, b) (d, e) =
          if y.1 = d then (if xor y.2 b = e then 1 else 0) else 0 := by
      intro y
      rw [mat_associator_hom_comp, mat_whiskerLeft, hω, mat_lineAlgMul]
      simp
    change mat (lineAlgSection x hx ▷ lineAlg ω x ≫
      (α_ (lineAlg ω x) (lineAlg ω x) (lineAlg ω x)).hom ≫
        lineAlg ω x ◁ lineAlgMul (k := k) x hx) (a, b) (d, e) =
      mat (lineAlgMul x hx ≫ lineAlgSection x hx) (a, b) (d, e)
    rw [mat_whiskerRight_comp, mat_comp_apply]
    change ∑ y : Bool × Bool, _ = ∑ y : Bool, _
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
      Fintype.sum_bool]
    simp only [key, mat_lineAlgSection, mat_lineAlgMul]
    cases a <;> cases b <;> cases d <;> cases e <;> simp

end LineAlgSeparable

section LineAlgCondensable

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] {ζ : mulAbelianCocycles₃ G kˣ}

/-- Over a field in which `2` is invertible, for an abelian 3-cocycle with trivial associator
and an element `x ≠ 1` with `x * x = 1` and trivial self-braiding, the algebra `δ_1 ⊕ δ_x` is
condensable. -/
theorem isCondensable_lineAlg (hω : ∀ a b c, ζ.1.1 a b c = 1) (x : G) (hx : x * x = 1)
    (hc : ζ.1.2 x x = 1) (hx1 : x ≠ 1) (h2 : (2 : k) ≠ 0) :
    letI := lineAlgMonObj (k := k) (ω := mulAbelianCocycles₃.toCocycle ζ) hω x hx
    IsCondensable k (lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x) :=
  ⟨isCommMonObj_lineAlg hω x hx hc, isSeparableAlgebra_lineAlg hω x hx h2,
    (lineAlgUnitHomEquiv hx1).finrank_eq.trans (Module.finrank_self k)⟩

end LineAlgCondensable

/-! ### The Deligne square of super vector spaces -/

/-- The abelian 3-cocycle of the Deligne square of super vector spaces: `ℤ/2 × ℤ/2` with
trivial associator and braiding `(-1)^(a a' + b b')` on the pair `(a, b)`, `(a', b')`. -/
def sVecSqCocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ :=
  signCocycle ℂ (fun p q => p.1 * q.1 + p.2 * q.2)
    (fun a b x => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun x a b => by simp only [Prod.fst_add, Prod.snd_add]; ring)

/-- The embedding of the model of super vector spaces into the first factor of its Deligne
square. -/
def sVecSqFst : AbelianCocycleHom (sVecCocycle ℂ) sVecSqCocycle where
  toMonoidHom := AddMonoidHom.toMultiplicative (AddMonoidHom.inl (ZMod 2) (ZMod 2))
  map_cocycle _ _ _ := rfl
  map_braid a b := by
    change zsign ℂ (a.toAdd * b.toAdd + 0 * 0) = zsign ℂ (a.toAdd * b.toAdd)
    rw [mul_zero, add_zero]

/-- The embedding of the model of super vector spaces into the second factor of its Deligne
square. -/
def sVecSqSnd : AbelianCocycleHom (sVecCocycle ℂ) sVecSqCocycle where
  toMonoidHom := AddMonoidHom.toMultiplicative (AddMonoidHom.inr (ZMod 2) (ZMod 2))
  map_cocycle _ _ _ := rfl
  map_braid a b := by
    change zsign ℂ (0 * 0 + a.toAdd * b.toAdd) = zsign ℂ (a.toAdd * b.toAdd)
    rw [mul_zero, zero_add]

/-- The matrix model of super vector spaces: `ℤ/2`-graded vector spaces with trivial
associator and braiding `(-1)^(a b)`. -/
abbrev SVecModel : Type 1 := VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))

/-- The matrix model of the Deligne square of super vector spaces: `ℤ/2 × ℤ/2`-graded vector
spaces with trivial associator and braiding `(-1)^(a a' + b b')`. -/
abbrev SVecSq : Type 1 := VecG ℂ (mulAbelianCocycles₃.toCocycle sVecSqCocycle)

/-- The functor `(X, Y) ↦ X ⊠ Y` from pairs of super vector spaces to the Deligne square: the
tensor product of the image of `X` in the first factor and the image of `Y` in the second. -/
noncomputable def sVecSqT : SVecModel × SVecModel ⥤ SVecSq :=
  ((pushforward sVecSqFst.toCocycleHom).prod (pushforward sVecSqSnd.toCocycleHom)) ⋙
    tensor SVecSq

noncomputable instance : sVecSqT.Monoidal := by
  unfold sVecSqT
  infer_instance

/-- The two factors of the Deligne square of super vector spaces centralize each other, so the
functor `(X, Y) ↦ X ⊠ Y` is braided for the direct product braiding. -/
theorem isProdBraided_sVecSqT : IsProdBraided sVecSqT := by
  refine isProdBraided_prod_comp_tensor _ _ fun X Y => ?_
  rw [centralize_iff]
  intro i j
  have h : ∀ x y : ZMod 2, zsign ℂ ((x * 0 + 0 * y) + (0 * x + y * 0)) = 1 := by
    intro x y
    rw [mul_zero, zero_mul, mul_zero, zero_mul, add_zero, add_zero, zsign_zero]
  exact (signCocycle_pairing _ _ _ _ _).trans (h _ _)


open TensorProduct in
/-- The functor `(X, Y) ↦ X ⊠ Y` exhibits the category of `ℤ/2 × ℤ/2`-graded vector spaces as
the Deligne product of the category of `ℤ/2`-graded vector spaces with itself. -/
theorem isDeligneProduct_sVecSqT : IsDeligneProduct ℂ sVecSqT := by
  let F₁ := pushforward sVecSqFst.toCocycleHom
  let F₂ := pushforward sVecSqSnd.toCocycleHom
  let H₁ : Subgroup (Multiplicative (ZMod 2 × ZMod 2)) := sVecSqFst.toMonoidHom.range
  let H₂ : Subgroup (Multiplicative (ZMod 2 × ZMod 2)) := sVecSqSnd.toMonoidHom.range
  have hF₁ : ∀ X : SVecModel, supportedOn H₁ (F₁.obj X) := fun X i => ⟨X.deg i, rfl⟩
  have hF₂ : ∀ X : SVecModel, supportedOn H₂ (F₂.obj X) := fun X i => ⟨X.deg i, rfl⟩
  have hinj₁ : Function.Injective sVecSqFst.toMonoidHom := fun a b h =>
    congrArg (fun p : Multiplicative (ZMod 2 × ZMod 2) => Multiplicative.ofAdd p.toAdd.1) h
  have hinj₂ : Function.Injective sVecSqSnd.toMonoidHom := fun a b h =>
    congrArg (fun p : Multiplicative (ZMod 2 × ZMod 2) => Multiplicative.ofAdd p.toAdd.2) h
  have hfull₁ : F₁.Full := pushforward_full _ hinj₁
  have hfull₂ : F₂.Full := pushforward_full _ hinj₂
  have hKL : ∀ g : Multiplicative (ZMod 2 × ZMod 2),
      supportedOn H₁ (single ℂ (mulAbelianCocycles₃.toCocycle sVecSqCocycle) g) →
        supportedOn H₂ (single ℂ (mulAbelianCocycles₃.toCocycle sVecSqCocycle) g) → g = 1 := by
    intro g h1 h2
    obtain ⟨a, ha⟩ := (supportedOn_single_iff H₁ g).1 h1
    obtain ⟨b, hb⟩ := (supportedOn_single_iff H₂ g).1 h2
    have h := congrArg (fun p : Multiplicative (ZMod 2 × ZMod 2) => p.toAdd.1) (ha.trans hb.symm)
    have ha0 : a = 1 := congrArg Multiplicative.ofAdd h
    rw [← ha, ha0, map_one]
  refine ⟨inferInstance, fun X X' Y Y' => ?_, fun Z => ?_⟩
  · have hA : supportedOn H₁ ((F₁.obj X')ᘁ ⊗ F₁.obj X) :=
      ObjectProperty.prop_tensor (supportedOn_rightDual H₁ _ (hF₁ X')) (hF₁ X)
    have hB : supportedOn H₂ (F₂.obj Y' ⊗ (F₂.obj Y)ᘁ) :=
      ObjectProperty.prop_tensor (hF₂ Y') (supportedOn_rightDual H₂ _ (hF₂ Y))
    have hbij := CategoryTheory.tensorHomLinear_bijective_of_objectProperty (k := ℂ)
      (S := fun g => single ℂ (mulAbelianCocycles₃.toCocycle sVecSqCocycle) g)
      homOrthogonal_single (fun _ f => ⟨_, single_hom_eq_smul_id f⟩)
      (fun g => id_single_ne_zero g) (i₀ := 1) (Iso.refl _) (fun Z => ⟨decompositionSingle Z⟩)
      (supportedOn H₁) (supportedOn H₂) hKL
      (F₁.obj X) (F₁.obj X') (F₂.obj Y) (F₂.obj Y') ((F₁.obj X')ᘁ) ((F₂.obj Y)ᘁ) hA hB
    let eF : (X ⟶ X') ≃ₗ[ℂ] (F₁.obj X ⟶ F₁.obj X') :=
      LinearEquiv.ofBijective (F₁.mapLinearMap ℂ) ⟨F₁.map_injective, F₁.map_surjective⟩
    let eG : (Y ⟶ Y') ≃ₗ[ℂ] (F₂.obj Y ⟶ F₂.obj Y') :=
      LinearEquiv.ofBijective (F₂.mapLinearMap ℂ) ⟨F₂.map_injective, F₂.map_surjective⟩
    exact ⟨(TensorProduct.congr eF eG).trans (LinearEquiv.ofBijective _ hbij), fun f g => rfl⟩
  · classical
    let D := decompositionSingle Z
    let a : Fin D.n → Multiplicative (ZMod 2) := fun j => Multiplicative.ofAdd (D.idx j).toAdd.1
    let b : Fin D.n → Multiplicative (ZMod 2) := fun j => Multiplicative.ofAdd (D.idx j).toAdd.2
    have hab : ∀ j, D.idx j = sVecSqFst.toMonoidHom (a j) * sVecSqSnd.toMonoidHom (b j) := fun j =>
      congrArg Multiplicative.ofAdd (Prod.ext (add_zero _).symm (zero_add _).symm)
    let φ : ∀ j, sVecSqT.obj (single ℂ _ (a j), single ℂ _ (b j)) ≅ single ℂ _ (D.idx j) :=
      fun j => monoIso (X := sVecSqT.obj (single ℂ _ (a j), single ℂ _ (b j)))
        (Y := single ℂ (mulAbelianCocycles₃.toCocycle sVecSqCocycle) (D.idx j))
        (Equiv.prodPUnit PUnit) (fun _ => hab j) (fun _ => 1)
    let bc : Bicone fun j => sVecSqT.obj (single ℂ _ (a j), single ℂ _ (b j)) :=
      { pt := Z
        π := fun j => D.π j ≫ (φ j).inv
        ι := fun j => (φ j).hom ≫ D.ι j
        ι_π := fun j j' => by
          by_cases hj : j = j'
          · subst hj
            rw [dif_pos rfl, eqToHom_refl, Category.assoc, ← Category.assoc (D.ι j), D.ι_π,
              Category.id_comp, Iso.hom_inv_id]
          · rw [dif_neg hj, Category.assoc, ← Category.assoc (D.ι j), D.ι_π_ne j j' hj,
              zero_comp, comp_zero] }
    refine ⟨D.n, fun j => single ℂ _ (a j), fun j => single ℂ _ (b j), bc,
      ⟨isBilimitOfTotal bc ?_⟩, ⟨Iso.refl _⟩⟩
    simp only [bc, Category.assoc, Iso.inv_hom_id_assoc]
    exact D.total

/-! ### The diagonal algebra of the Deligne square -/

/-- The diagonal element `(1, 1)` of `ℤ/2 × ℤ/2`: the degree of the tensor product of the
fermions of the two factors. -/
abbrev sVecSqDiag : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 1)

theorem sVecSqDiag_mul_self : sVecSqDiag * sVecSqDiag = 1 := by decide

theorem sVecSqDiag_ne_one : sVecSqDiag ≠ 1 := by decide

/-- The diagonal fermion pair braids trivially with itself: `(-1)^(1 + 1) = 1`. -/
theorem sVecSqCocycle_diag : sVecSqCocycle.1.2 sVecSqDiag sVecSqDiag = 1 := by
  change zsign ℂ ((1 : ZMod 2) * 1 + 1 * 1) = 1
  rw [show (1 : ZMod 2) * 1 + 1 * 1 = 0 by decide, zsign_zero]

/-- The diagonal algebra `δ_(0, 0) ⊕ δ_(1, 1)` of the Deligne square of super vector spaces:
the sum of the unit object and the tensor product of the fermions of the two factors. -/
abbrev sVecSqAlg : SVecSq := lineAlg _ sVecSqDiag

instance sVecSqAlgMonObj : MonObj sVecSqAlg :=
  lineAlgMonObj (fun _ _ _ => rfl) sVecSqDiag sVecSqDiag_mul_self

instance : IsCommMonObj sVecSqAlg :=
  isCommMonObj_lineAlg (ζ := sVecSqCocycle) (fun _ _ _ => rfl) sVecSqDiag sVecSqDiag_mul_self
    sVecSqCocycle_diag

/-- The diagonal algebra of the Deligne square of super vector spaces is condensable. -/
theorem isCondensable_sVecSqAlg : IsCondensable ℂ sVecSqAlg :=
  isCondensable_lineAlg (ζ := sVecSqCocycle) (fun _ _ _ => rfl) sVecSqDiag sVecSqDiag_mul_self
    sVecSqCocycle_diag sVecSqDiag_ne_one two_ne_zero

/-- The diagonal algebra is the direct sum of the unit object and any object isomorphic to the
line `δ_(1, 1)`. -/
theorem exists_binaryBicone_sVecSqAlg {Y : SVecSq}
    (e : Y ≅ single ℂ (mulAbelianCocycles₃.toCocycle sVecSqCocycle) sVecSqDiag) :
    ∃ b : BinaryBicone (𝟙_ SVecSq) Y, Nonempty b.IsBilimit ∧ Nonempty (sVecSqAlg ≅ b.pt) :=
  exists_binaryBicone_lineAlg sVecSqDiag e

end VecG

end TensorCat
