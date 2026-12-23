import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Algebra.NonUnitalHom
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.Filter.Cofinite

open Filter Function
open scoped TensorProduct

noncomputable section

namespace RestrictedTensorProduct

variable {ι : Type*} (R : Type*) [CommRing R]
variable {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]

/-- The set `V⁰` of tuples `x` with `x i = e i` for all but finitely many `i`.
See more: Jacquet–Langlands, *Automorphic Forms on GL(2)*, §9, unnumbered
(restricted tensor product construction), p. 153.
Catalogue: nt-con-restricted-tensor-product-2. -/
abbrev Tuple (e : ∀ i, V i) : Type _ := {x : ∀ i, V i // ∀ᶠ i in cofinite, x i = e i}

/-- The submodule `D` of the free module on `V⁰` spanned by `x - a • y - b • z` for tuples agreeing
off one index `μ` with `x μ = a • y μ + b • z μ`.
See more: Jacquet–Langlands, *Automorphic Forms on GL(2)*, §9, unnumbered
(restricted tensor product construction), p. 153.
Catalogue: nt-con-restricted-tensor-product-2. -/
def relations (e : ∀ i, V i) : Submodule R (Tuple e →₀ R) :=
  Submodule.span R {w | ∃ (x y z : Tuple e) (μ : ι) (a b : R),
    (∀ i ≠ μ, x.1 i = y.1 i ∧ x.1 i = z.1 i) ∧ x.1 μ = a • y.1 μ + b • z.1 μ ∧
    Finsupp.single x 1 - a • Finsupp.single y 1 - b • Finsupp.single z 1 = w}

variable (V) in
/-- The restricted tensor product `⊗_{e_i} V_i`: the free module on `V⁰` modulo `D`.
See more: Jacquet–Langlands, *Automorphic Forms on GL(2)*, §9, unnumbered
(restricted tensor product construction), p. 153.
Catalogue: nt-con-restricted-tensor-product-2. -/
def _root_.RestrictedTensorProduct (e : ∀ i, V i) : Type _ := (Tuple e →₀ R) ⧸ relations R e

/-- The additive group of `⊗_{e_i} V_i` (that of the quotient).
See more: Jacquet–Langlands, *Automorphic Forms on GL(2)*, §9, unnumbered
(restricted tensor product construction), p. 153.
Catalogue: nt-con-restricted-tensor-product-2. -/
instance (e : ∀ i, V i) : AddCommGroup (RestrictedTensorProduct R V e) :=
  Submodule.Quotient.addCommGroup _

/-- The `R`-module structure of `⊗_{e_i} V_i`.
See more: Jacquet–Langlands, *Automorphic Forms on GL(2)*, §9, unnumbered
(restricted tensor product construction), p. 153.
Catalogue: nt-con-restricted-tensor-product-2. -/
instance (e : ∀ i, V i) : Module R (RestrictedTensorProduct R V e) := Submodule.Quotient.module _

/-- A map on `V⁰` that is linear in each coordinate (relations of `D`): the multilinear maps on
restricted tuples, which serve as the test objects of the universal property.
See more: Jacquet–Langlands, *Automorphic Forms on GL(2)*, §9, unnumbered
(restricted tensor product construction), p. 153.
Catalogue: nt-con-restricted-tensor-product-2. -/
structure _root_.RestrictedMultilinearMap (e : ∀ i, V i) (M : Type*) [AddCommGroup M]
    [Module R M] where
  /-- The underlying map on restricted tuples. -/
  toFun : Tuple e → M
  /-- Linearity in the coordinate `μ`. -/
  map_relation' : ∀ (x y z : Tuple e) (μ : ι) (a b : R),
    (∀ i ≠ μ, x.1 i = y.1 i ∧ x.1 i = z.1 i) →
    x.1 μ = a • y.1 μ + b • z.1 μ → toFun x = a • toFun y + b • toFun z

section Plumbing

variable {R} {e : ∀ i, V i} {M : Type*} [AddCommGroup M] [Module R M]

/-- A restricted multilinear map is a function on restricted tuples.
See more: Jacquet–Langlands, *Automorphic Forms on GL(2)*, §9, unnumbered
(restricted tensor product construction), p. 153.
Catalogue: nt-con-restricted-tensor-product-2. -/
instance : FunLike (RestrictedMultilinearMap R e M) (Tuple e) M where
  coe := RestrictedMultilinearMap.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- The coercion of `⟨f, h⟩` is `f`.
See more: Jacquet–Langlands, *Automorphic Forms on GL(2)*, §9, unnumbered
(restricted tensor product construction), p. 153.
Catalogue: nt-con-restricted-tensor-product-2. -/
@[simp] lemma _root_.RestrictedMultilinearMap.coe_mk (f : Tuple e → M) (h) :
    ⇑(RestrictedMultilinearMap.mk f h : RestrictedMultilinearMap R e M) = f := rfl

/-- Restricted multilinear maps agreeing on every restricted tuple are equal.
See more: Jacquet–Langlands, *Automorphic Forms on GL(2)*, §9, unnumbered
(restricted tensor product construction), p. 153.
Catalogue: nt-con-restricted-tensor-product-2. -/
@[ext] lemma _root_.RestrictedMultilinearMap.ext {f g : RestrictedMultilinearMap R e M}
    (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Linearity in the coordinate `μ`, for the coercion to a function.
See more: Jacquet–Langlands, *Automorphic Forms on GL(2)*, §9, unnumbered
(restricted tensor product construction), p. 153.
Catalogue: nt-con-restricted-tensor-product-2. -/
lemma _root_.RestrictedMultilinearMap.map_relation (f : RestrictedMultilinearMap R e M)
    (x y z : Tuple e) (μ : ι) (a b : R) (h : ∀ i ≠ μ, x.1 i = y.1 i ∧ x.1 i = z.1 i)
    (hμ : x.1 μ = a • y.1 μ + b • z.1 μ) : f x = a • f y + b • f z :=
  f.map_relation' x y z μ a b h hμ

end Plumbing

/-- The pure tensor `⊗ x_i` of a restricted tuple.
See more: Jacquet–Langlands, *Automorphic Forms on GL(2)*, §9, unnumbered
(restricted tensor product construction), p. 153.
Catalogue: nt-con-restricted-tensor-product-2. -/
def tprod (e : ∀ i, V i) : RestrictedMultilinearMap R e (RestrictedTensorProduct R V e) where
  toFun x := Submodule.Quotient.mk (Finsupp.single x 1)
  map_relation' x y z μ a b h hμ := by
    change Submodule.Quotient.mk _ =
      Submodule.Quotient.mk (a • Finsupp.single y 1 + b • Finsupp.single z 1)
    exact (Submodule.Quotient.eq (p := relations R e)).2
      (Submodule.subset_span ⟨x, y, z, μ, a, b, h, hμ, sub_sub _ _ _⟩)

variable {R} {e : ∀ i, V i} {M : Type*} [AddCommGroup M] [Module R M]

/-- The universal property: a restricted multilinear map factors linearly through `⊗_{e_i} V_i`.
See more: Jacquet–Langlands, *Automorphic Forms on GL(2)*, §9, unnumbered
(restricted tensor product construction), p. 153.
Catalogue: nt-con-restricted-tensor-product-2. -/
def lift (f : RestrictedMultilinearMap R e M) : RestrictedTensorProduct R V e →ₗ[R] M :=
  (relations R e).liftQ (Finsupp.linearCombination R f.toFun) <| Submodule.span_le.2 <| by
    rintro _ ⟨x, y, z, μ, a, b, h, hμ, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul,
      Finsupp.linearCombination_single, one_smul, f.map_relation' x y z μ a b h hμ]
    abel

/-- `lift` on a pure tensor: `lift f (⊗ x_i) = f x`.
See more: Jacquet–Langlands, *Automorphic Forms on GL(2)*, §9, unnumbered
(restricted tensor product construction), p. 153.
Catalogue: nt-con-restricted-tensor-product-2. -/
@[simp] lemma lift_tprod (f : RestrictedMultilinearMap R e M) (x : Tuple e) :
    lift f (tprod R e x) = f x := by
  change Finsupp.linearCombination R f.toFun (Finsupp.single x 1) = f.toFun x
  exact (Finsupp.linearCombination_single R 1 x).trans (one_smul R _)

section FiniteStage

variable [DecidableEq ι] (e)

/-- The restricted tuple equal to `x` on the finite set `S` and to `e` off `S`.
See more: Jacquet–Langlands, *Automorphic Forms on GL(2)*, §9, unnumbered
(the subspaces V_S and maps φ_S, φ_{S,S'}), p. 153.
Catalogue: nt-con-finite-stage-subspaces-and-connecting-maps-of-a-restricted-t. -/
def extend (S : Finset ι) (x : ∀ i : S, V i) : Tuple e :=
  ⟨fun i => if h : i ∈ S then x ⟨i, h⟩ else e i,
    (S.eventually_cofinite_notMem.filter_mono (by simp only [le_refl, bot_le])).mono
      fun _ hi => dif_neg hi⟩

variable (R) in
/-- The map `φ_S : V_S = ⨂_{i ∈ S} V_i → ⊗_{e_i} V_i`,
`⊗_{i∈S} x_i ↦ (⊗_{i∈S} x_i) ⊗ (⊗_{i∉S} e_i)`.
See more: Jacquet–Langlands, *Automorphic Forms on GL(2)*, §9, unnumbered
(the subspaces V_S and maps φ_S, φ_{S,S'}), p. 153.
Catalogue: nt-con-finite-stage-subspaces-and-connecting-maps-of-a-restricted-t. -/
def ofFinset (S : Finset ι) : (⨂[R] i : S, V i) →ₗ[R] RestrictedTensorProduct R V e :=
  PiTensorProduct.lift <|
    have key : ∀ [DecidableEq S] (x : ∀ i : S, V i) (i : S) (c : V i) (j : ι),
        (extend e S (update x i c)).1 j = update (extend e S x).1 i c j := fun x i c j => by
      by_cases hj : j = i
      · subst hj
        simp only [extend, SetLike.coe_mem, ↓reduceDIte, SetLike.eta, update_self]
      · rw [update_of_ne hj]
        simp only [extend]
        split_ifs with hS
        · rw [update_of_ne (fun hc : (⟨j, hS⟩ : S) = i => hj (congrArg Subtype.val hc))]
        · rfl
    { toFun := fun x => tprod R e (extend e S x)
      map_update_add' := fun x i u v => by
        have := (tprod R e).map_relation (extend e S (update x i (u + v)))
          (extend e S (update x i u)) (extend e S (update x i v)) i 1 1
          (fun j hj => by simp only [key, update_of_ne hj, and_self])
          (by simp only [key, update_self, one_smul])
        simpa only [one_smul] using this
      map_update_smul' := fun x i c u => by
        have := (tprod R e).map_relation (extend e S (update x i (c • u)))
          (extend e S (update x i u)) (extend e S (update x i u)) i c 0
          (fun j hj => by simp only [key, update_of_ne hj, and_self])
          (by simp only [key, update_self, zero_smul, add_zero])
        simpa only [zero_smul, add_zero] using this }

variable (R) in
/-- The connecting map `φ_{S,T} : V_S → V_T` for `S ⊆ T`, inserting `e_i` for `i ∈ T \ S`.
See more: Jacquet–Langlands, *Automorphic Forms on GL(2)*, §9, unnumbered
(the subspaces V_S and maps φ_S, φ_{S,S'}), p. 153.
Catalogue: nt-con-finite-stage-subspaces-and-connecting-maps-of-a-restricted-t. -/
def finsetMap {S T : Finset ι} (hST : S ⊆ T) : (⨂[R] i : S, V i) →ₗ[R] ⨂[R] j : T, V j :=
  PiTensorProduct.lift <|
    have key : ∀ [DecidableEq S] (x : ∀ i : S, V i) (i : S) (c : V i),
        (fun j : T => (extend e S (update x i c)).1 j) =
          update (fun j : T => (extend e S x).1 j) ⟨i, hST i.2⟩ c := fun x i c => by
      funext j
      by_cases hj : (j : ι) = i
      · obtain ⟨j, hjT⟩ := j
        obtain rfl : j = i := hj
        simp only [extend, SetLike.coe_mem, ↓reduceDIte, SetLike.eta, update_self]
      · rw [update_of_ne (fun hc => hj (congrArg Subtype.val hc))]
        simp only [extend]
        split_ifs with hS
        · rw [update_of_ne (fun hc : (⟨j, hS⟩ : S) = i => hj (congrArg Subtype.val hc))]
        · rfl
    { toFun := fun x => PiTensorProduct.tprod R fun j : T => (extend e S x).1 j
      map_update_add' := fun x i u v => by simp only [key, MultilinearMap.map_update_add]
      map_update_smul' := fun x i c u => by simp only [key, MultilinearMap.map_update_smul] }

end FiniteStage

variable {W : ι → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)] {e' : ∀ i, W i}

/-- The restricted tensor product `⊗ B_i` of linear maps with `B_i e_i = e'_i` for almost all `i`.
See more: Jacquet–Langlands, *Automorphic Forms on GL(2)*, §9, unnumbered
(restricted tensor product of linear maps), p. 154.
Catalogue: nt-con-restricted-tensor-product-of-linear-maps. -/
def map (B : ∀ i, V i →ₗ[R] W i) (hB : ∀ᶠ i in cofinite, B i (e i) = e' i) :
    RestrictedTensorProduct R V e →ₗ[R] RestrictedTensorProduct R W e' :=
  lift
    { toFun := fun x => tprod R e'
        ⟨fun i => B i (x.1 i),
          ((hB.filter_mono (by simp only [le_refl, bot_le])).and x.2).mono fun i h => by
            simp only [h.2, h.1]⟩
      map_relation' := fun x y z μ a b h hμ => (tprod R e').map_relation _ _ _ μ a b
        (fun i hi => ⟨congrArg (B i) (h i hi).1, congrArg (B i) (h i hi).2⟩)
        (by simp only [hμ, map_add, map_smul]) }

variable {U : ι → Type*} [∀ i, AddCommMonoid (U i)] [∀ i, Module R (U i)] {u : ∀ i, U i}

variable (β : ∀ i, U i →ₗ[R] V i →ₗ[R] W i) (hβ : ∀ᶠ i in cofinite, β i (u i) (e i) = e' i)

/-- For bilinear `β_i` with `β_i u_i e_i = e'_i` for almost all `i` and a restricted tuple `x`, the
restricted multilinear map `w ↦ ⊗ β_i x_i w_i`.
See more: Jacquet–Langlands, *Automorphic Forms on GL(2)*, §9, unnumbered
(restricted tensor product as a module), p. 154.
Catalogue: nt-con-restricted-tensor-product-module-over-a-restricted-tensor-pr. -/
def map₂Aux (x : Tuple u) : RestrictedMultilinearMap R e (RestrictedTensorProduct R W e') where
  toFun w := tprod R e' ⟨fun i => β i (x.1 i) (w.1 i),
    ((hβ.filter_mono (by simp only [le_refl, bot_le])).and (x.2.and w.2)).mono fun i h => by
      simp only [h.2.1, h.2.2, h.1]⟩
  map_relation' w w' w'' μ a b h hμ := (tprod R e').map_relation _ _ _ μ a b
    (fun i hi => ⟨congrArg (β i (x.1 i)) (h i hi).1, congrArg (β i (x.1 i)) (h i hi).2⟩)
    (by simp only [hμ, map_add, map_smul])

/-- The bilinear map `(⊗ a_i, ⊗ x_i) ↦ ⊗ β_i a_i x_i`; it gives the products and actions below.
See more: Jacquet–Langlands, *Automorphic Forms on GL(2)*, §9, unnumbered
(restricted tensor product as a module), p. 154.
Catalogue: nt-con-restricted-tensor-product-module-over-a-restricted-tensor-pr. -/
def map₂ : RestrictedTensorProduct R U u →ₗ[R] RestrictedTensorProduct R V e →ₗ[R]
    RestrictedTensorProduct R W e' :=
  lift
    { toFun := fun x => lift (map₂Aux β hβ x)
      map_relation' := fun x y z μ a b h hμ =>
        Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun w => LinearMap.ext_ring <| by
          change lift (map₂Aux β hβ x) (tprod R e w) = (a • lift (map₂Aux β hβ y) +
            b • lift (map₂Aux β hβ z) : RestrictedTensorProduct R V e →ₗ[R]
              RestrictedTensorProduct R W e') (tprod R e w)
          simp only [LinearMap.add_apply, LinearMap.smul_apply, lift_tprod, map₂Aux,
            RestrictedMultilinearMap.coe_mk]
          exact (tprod R e').map_relation _ _ _ μ a b
            (fun i hi => ⟨congrArg (fun t => β i t (w.1 i)) (h i hi).1,
              congrArg (fun t => β i t (w.1 i)) (h i hi).2⟩)
            (by simp only [hμ, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]) }

section Algebra

variable {A : ι → Type*} [∀ i, NonUnitalSemiring (A i)] [∀ i, Module R (A i)]
  [∀ i, IsScalarTower R (A i) (A i)] [∀ i, SMulCommClass R (A i) (A i)]
  (ξ : ∀ i, A i) [hξ : Fact (∀ᶠ i in cofinite, IsIdempotentElem (ξ i))]

variable (R) in
/-- The multiplication `(⊗ a_i)(⊗ b_i) = ⊗ a_i b_i` of `⊗_{ξ_i} A_i`.
See more: Jacquet–Langlands, *Automorphic Forms on GL(2)*, §9, unnumbered
(restricted tensor product of algebras), p. 154.
Catalogue: nt-con-restricted-tensor-product-of-algebras-2. -/
def lmul : RestrictedTensorProduct R A ξ →ₗ[R] RestrictedTensorProduct R A ξ →ₗ[R]
    RestrictedTensorProduct R A ξ :=
  map₂ (fun i => LinearMap.mul R (A i))
    (hξ.out.mono fun _ h => by simpa only [LinearMap.mul_apply_apply] using h.eq)

/-- The non-unital ring `⊗_{ξ_i} A_i`; associativity is checked on pure tensors.
See more: Jacquet–Langlands, *Automorphic Forms on GL(2)*, §9, unnumbered
(restricted tensor product of algebras), p. 154.
Catalogue: nt-con-restricted-tensor-product-of-algebras-2. -/
instance : NonUnitalRing (RestrictedTensorProduct R A ξ) :=
  { (inferInstance : AddCommGroup (RestrictedTensorProduct R A ξ)) with
    mul := fun a b => lmul R ξ a b
    left_distrib := fun a b c => map_add (lmul R ξ a) b c
    right_distrib := fun a b c => LinearMap.map_add₂ (lmul R ξ) a b c
    zero_mul := fun a => LinearMap.map_zero₂ (lmul R ξ) a
    mul_zero := fun a => map_zero (lmul R ξ a)
    mul_assoc := fun a b c => by
      have h : (lmul R ξ).compr₂ (lmul R ξ) =
          (LinearMap.llcomp R _ _ _ ∘ₗ lmul R ξ).compl₂ (lmul R ξ) :=
        Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun x => LinearMap.ext_ring <|
        Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun y => LinearMap.ext_ring <|
        Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun z => LinearMap.ext_ring <| by
          change lmul R ξ (lmul R ξ (tprod R ξ x) (tprod R ξ y)) (tprod R ξ z) =
            lmul R ξ (tprod R ξ x) (lmul R ξ (tprod R ξ y) (tprod R ξ z))
          simp only [lmul, map₂, map₂Aux, lift_tprod, RestrictedMultilinearMap.coe_mk,
            LinearMap.mul_apply', mul_assoc]
      exact LinearMap.congr_fun (LinearMap.congr_fun₂ h a b) c }

/-- Scalars associate with the product of `⊗_{ξ_i} A_i`.
See more: Jacquet–Langlands, *Automorphic Forms on GL(2)*, §9, unnumbered
(restricted tensor product of algebras), p. 154.
Catalogue: nt-con-restricted-tensor-product-of-algebras-2. -/
instance : IsScalarTower R (RestrictedTensorProduct R A ξ) (RestrictedTensorProduct R A ξ) :=
  ⟨fun r a b => LinearMap.map_smul₂ (lmul R ξ) r a b⟩

/-- Scalars commute with the product of `⊗_{ξ_i} A_i`.
See more: Jacquet–Langlands, *Automorphic Forms on GL(2)*, §9, unnumbered
(restricted tensor product of algebras), p. 154.
Catalogue: nt-con-restricted-tensor-product-of-algebras-2. -/
instance : SMulCommClass R (RestrictedTensorProduct R A ξ) (RestrictedTensorProduct R A ξ) :=
  ⟨fun r a b => (map_smul (lmul R ξ a) r b).symm⟩

/-- The product of `⊗_{ξ_i} A_i` is `lmul`.
See more: Jacquet–Langlands, *Automorphic Forms on GL(2)*, §9, unnumbered
(restricted tensor product of algebras), p. 154.
Catalogue: nt-con-restricted-tensor-product-of-algebras-2. -/
@[simp] lemma mul_def (a b : RestrictedTensorProduct R A ξ) : a * b = lmul R ξ a b := rfl

variable {ξ} (ρ : ∀ i, A i →ₙₐ[R] Module.End R (V i))
  (hρ : ∀ᶠ i in cofinite, ρ i (ξ i) (e i) = e i)

/-- The action `(⊗ a_i)(⊗ x_i) = ⊗ a_i x_i` of `⊗_{ξ_i} A_i` on `⊗_{e_i} V_i`, as a linear map.
See more: Jacquet–Langlands, *Automorphic Forms on GL(2)*, §9, unnumbered
(restricted tensor product as a module), p. 154.
Catalogue: nt-con-restricted-tensor-product-module-over-a-restricted-tensor-pr. -/
def actionₗ : RestrictedTensorProduct R A ξ →ₗ[R] Module.End R (RestrictedTensorProduct R V e) :=
  map₂ (fun i => (ρ i : A i →ₗ[R] Module.End R (V i))) hρ

/-- The `⊗_{ξ_i} A_i`-module `⊗_{e_i} V_i` for `A_i`-modules `ρ_i` with `ξ_i e_i = e_i` for almost
all `i`, as a non-unital algebra homomorphism into the endomorphisms.
See more: Jacquet–Langlands, *Automorphic Forms on GL(2)*, §9, unnumbered
(restricted tensor product as a module), p. 154.
Catalogue: nt-con-restricted-tensor-product-module-over-a-restricted-tensor-pr. -/
def action : RestrictedTensorProduct R A ξ →ₙₐ[R] Module.End R (RestrictedTensorProduct R V e) where
  toFun := actionₗ ρ hρ
  map_smul' := map_smul _
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' a b := by
    have key : ∀ x y : Tuple ξ, actionₗ ρ hρ (tprod R ξ x * tprod R ξ y) =
        actionₗ ρ hρ (tprod R ξ x) * actionₗ ρ hρ (tprod R ξ y) := fun x y =>
      Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun z => LinearMap.ext_ring <| by
        change actionₗ ρ hρ (tprod R ξ x * tprod R ξ y) (tprod R e z) =
          actionₗ ρ hρ (tprod R ξ x) (actionₗ ρ hρ (tprod R ξ y) (tprod R e z))
        simp only [mul_def, actionₗ, lmul, map₂, map₂Aux, lift_tprod,
          RestrictedMultilinearMap.coe_mk, LinearMap.mul_apply', LinearMap.coe_coe, map_mul,
          Module.End.mul_apply]
    have h : (lmul R ξ).compr₂ (actionₗ ρ hρ) =
        (LinearMap.mul R _).compl₁₂ (actionₗ ρ hρ) (actionₗ ρ hρ) :=
      Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun x => LinearMap.ext_ring <|
      Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun y => LinearMap.ext_ring <| key x y
    exact LinearMap.congr_fun₂ h a b

end Algebra

end RestrictedTensorProduct

end
