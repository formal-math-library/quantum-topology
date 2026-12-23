import Canon.RibbonDiagram.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# The Reshetikhin–Turaev functor of vector spaces

For the ribbon category of finite-dimensional vector spaces, with trivial twists, the
Reshetikhin–Turaev functor evaluates a coloured ribbon graph to the contraction of its coupons: in
bases, a matrix entry of its value is the sum over all colourings of the strands by basis indices of
the product of the matrix entries of the coupons.

## Main definitions

* `RibbonDiagramB.VectorSpaces.basis X`: the basis of the space of a row of signed colours.
* `RibbonDiagramB.VectorSpaces.Colouring D a b`: the colourings of the strands of a diagram by basis
  indices, with the indices `a` and `b` at its ends.
* `RibbonDiagramB.VectorSpaces.entry D c q`: the entry of the coupon `q` at the colouring `c`.

## Main results

* `RibbonDiagramB.VectorSpaces.matrix_eval`: the value of a diagram is the contraction of its
  coupons.
-/

universe u

open CategoryTheory MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace RibbonDiagramB.VectorSpaces

variable {k : Type u} [Field k]

variable (k) in
/-- The bracketed rows of finite-dimensional vector spaces with signs. -/
abbrev Row : Type (u + 1) := FreeMonoidalCategory (FGModuleCat.{u} k × Bool)

/-- The basis indices of a row of signed colours: one index for every entry. -/
def Index : Row k → Type
  | .of x => Fin (Module.finrank k x.1)
  | .unit => Unit
  | .tensor X Y => Index X × Index Y

instance : ∀ X : Row k, Fintype (Index X)
  | .of _ => inferInstanceAs (Fintype (Fin _))
  | .unit => inferInstanceAs (Fintype Unit)
  | .tensor X Y =>
    have := instFintypeIndex X
    have := instFintypeIndex Y
    inferInstanceAs (Fintype (Index X × Index Y))

instance : ∀ X : Row k, DecidableEq (Index X)
  | .of _ => inferInstanceAs (DecidableEq (Fin _))
  | .unit => inferInstanceAs (DecidableEq Unit)
  | .tensor X Y =>
    have := instDecidableEqIndex X
    have := instDecidableEqIndex Y
    inferInstanceAs (DecidableEq (Index X × Index Y))

/-- The indices of a row in their order, without the bracketing. -/
def flat : ∀ {X : Row k}, Index X → List ℕ
  | .of _, i => [Fin.val i]
  | .unit, _ => []
  | .tensor _ _, a => flat a.1 ++ flat a.2

/-- The basis of the space of a row: products of basis vectors, and of coordinates where the sign is
`-`. -/
def basis : ∀ X : Row k, Module.Basis (Index X) k (obj X : FGModuleCat k)
  | .of (V, true) => Module.finBasis k V
  | .of (V, false) => (Module.finBasis k V).dualBasis
  | .unit => Module.Basis.singleton Unit k
  | .tensor X Y =>
    let b : Module.Basis (Index X × Index Y) k
      ((obj X : FGModuleCat k) ⊗[k] (obj Y : FGModuleCat k)) := (basis X).tensorProduct (basis Y)
    b

/-- The matrix of a linear map between the spaces of two rows. -/
def matrix {X Y : Row k} (f : obj X ⟶ obj Y) : Matrix (Index Y) (Index X) k :=
  LinearMap.toMatrix (basis X) (basis Y) f.hom.hom

variable {X Y Z W : Row k}

theorem flat_length : ∀ {X : Row k} (a b : Index X), (flat a).length = (flat b).length
  | .of _, _, _ => rfl
  | .unit, _, _ => rfl
  | .tensor _ _, a, b => by
    simp only [flat, List.length_append]
    rw [flat_length a.1 b.1, flat_length a.2 b.2]

theorem flat_injective : ∀ {X : Row k}, Function.Injective (flat : Index X → List ℕ)
  | .of _, _, _, h => Fin.ext (List.singleton_inj.1 h)
  | .unit, _, _, _ => rfl
  | .tensor _ _, a, b, h => by
    have h := List.append_inj h (flat_length a.1 b.1)
    exact Prod.ext (flat_injective h.1) (flat_injective h.2)

theorem matrix_id : matrix (𝟙 (obj X)) = 1 :=
  LinearMap.toMatrix_id (basis X)

theorem matrix_comp (f : obj X ⟶ obj Y) (g : obj Y ⟶ obj Z) :
    matrix (f ≫ g) = matrix g * matrix f :=
  LinearMap.toMatrix_comp (basis X) (basis Y) (basis Z) g.hom.hom f.hom.hom

theorem matrix_tensor (f : obj X ⟶ obj Y) (g : obj Z ⟶ obj W) :
    matrix (X := X.tensor Z) (Y := Y.tensor W) (f ⊗ₘ g) =
      Matrix.kroneckerMap (· * ·) (matrix f) (matrix g) :=
  TensorProduct.toMatrix_map (basis X) (basis Z) (basis Y) (basis W) f.hom.hom g.hom.hom

/-- A map that permutes basis vectors. -/
theorem matrix_of_basis {f : obj X ⟶ obj Y} {φ : Index X → Index Y}
    (h : ∀ a, f.hom.hom (basis X a) = basis Y (φ a)) (a : Index X) (b : Index Y) :
    matrix f b a = if φ a = b then 1 else 0 := by
  rw [matrix, LinearMap.toMatrix_apply, h, Module.Basis.repr_self, Finsupp.single_apply]

theorem basis_tensor (a : Index X) (b : Index Y) :
    basis (X.tensor Y) (a, b) = (basis X a ⊗ₜ[k] basis Y b :
      (obj X : FGModuleCat k) ⊗[k] (obj Y : FGModuleCat k)) :=
  Module.Basis.tensorProduct_apply (basis X) (basis Y) a b

theorem matrix_crossing (a : Index X) (b : Index Y) (c : Index Y) (d : Index X) :
    matrix (X := X.tensor Y) (Y := Y.tensor X) (β_ (obj X) (obj Y)).hom (c, d) (a, b) =
      if (b, a) = (c, d) then 1 else 0 := by
  refine matrix_of_basis (X := X.tensor Y) (Y := Y.tensor X) (φ := fun a => (a.2, a.1)) ?_ _ _
  rintro ⟨a, b⟩
  rw [basis_tensor, basis_tensor]
  rfl

theorem basis_unit (a : Index (.unit : Row k)) : basis .unit a = (1 : k) :=
  Module.Basis.singleton_apply Unit k a

theorem basis_tensor_left (a : Index X) (b : Index Y) (c : Index Z) :
    basis ((X.tensor Y).tensor Z) ((a, b), c) = ((basis X a ⊗ₜ[k] basis Y b) ⊗ₜ[k] basis Z c :
      ((obj X : FGModuleCat k) ⊗[k] (obj Y : FGModuleCat k)) ⊗[k] (obj Z : FGModuleCat k)) :=
  (basis_tensor (X := X.tensor Y) (Y := Z) (a, b) c).trans
    (congrArg (· ⊗ₜ[k] basis Z c) (basis_tensor a b))

theorem basis_tensor_right (a : Index X) (b : Index Y) (c : Index Z) :
    basis (X.tensor (Y.tensor Z)) (a, (b, c)) = (basis X a ⊗ₜ[k] (basis Y b ⊗ₜ[k] basis Z c) :
      (obj X : FGModuleCat k) ⊗[k] ((obj Y : FGModuleCat k) ⊗[k] (obj Z : FGModuleCat k))) :=
  (basis_tensor (X := X) (Y := Y.tensor Z) a (b, c)).trans
    (congrArg (basis X a ⊗ₜ[k] ·) (basis_tensor b c))

theorem map_basis_tensor {f : obj X ⟶ obj Y} {g : obj Z ⟶ obj W} {a : Index X} {b : Index Z}
    {a' : Index Y} {b' : Index W} (hf : f.hom.hom (basis X a) = basis Y a')
    (hg : g.hom.hom (basis Z b) = basis W b') :
    (f ⊗ₘ g).hom.hom (basis (X.tensor Z) (a, b)) = basis (Y.tensor W) (a', b') := by
  refine (congrArg _ (basis_tensor a b)).trans (.trans ?_ (basis_tensor a' b').symm)
  rw [← hf, ← hg]
  rfl

/-- A rebracketing keeps the indices in their order. -/
theorem exists_struct (s : X ⟶ Y) : ∃ φ : Index X → Index Y, (∀ a, flat (φ a) = flat a) ∧
    ∀ a, ((FreeMonoidalCategory.project signedObj).map s :
      obj X ⟶ (obj Y : FGModuleCat k)).hom.hom (basis X a) = basis Y (φ a) := by
  induction s using Quotient.inductionOn with | _ s
  induction s with
  | id X => exact ⟨fun a => a, fun _ => rfl, fun _ => rfl⟩
  | α_hom X Y Z =>
    refine ⟨fun a => (a.1.1, a.1.2, a.2), fun a => (List.append_assoc _ _ _).symm, fun a => ?_⟩
    exact (congrArg _ (basis_tensor_left a.1.1 a.1.2 a.2)).trans
      (basis_tensor_right a.1.1 a.1.2 a.2).symm
  | α_inv X Y Z =>
    refine ⟨fun a => ((a.1, a.2.1), a.2.2), fun a => List.append_assoc _ _ _, fun a => ?_⟩
    exact (congrArg _ (basis_tensor_right a.1 a.2.1 a.2.2)).trans
      (basis_tensor_left a.1 a.2.1 a.2.2).symm
  | l_hom X =>
    refine ⟨fun a => a.2, fun a => rfl, fun a => ?_⟩
    refine (congrArg _ ((basis_tensor a.1 a.2).trans
      (congrArg (· ⊗ₜ[k] basis X a.2) (basis_unit a.1)))).trans ?_
    exact one_smul k (basis X a.2)
  | l_inv X =>
    refine ⟨fun a => ((), a), fun a => rfl, fun a => ?_⟩
    exact ((basis_tensor (X := .unit) () a).trans
      (congrArg (· ⊗ₜ[k] basis X a) (basis_unit ()))).symm
  | ρ_hom X =>
    refine ⟨fun a => a.1, fun a => (List.append_nil _).symm, fun a => ?_⟩
    refine (congrArg _ ((basis_tensor a.1 a.2).trans
      (congrArg (basis X a.1 ⊗ₜ[k] ·) (basis_unit a.2)))).trans ?_
    exact one_smul k (basis X a.1)
  | ρ_inv X =>
    refine ⟨fun a => (a, ()), fun a => List.append_nil _, fun a => ?_⟩
    exact ((basis_tensor (Y := .unit) a ()).trans
      (congrArg (basis X a ⊗ₜ[k] ·) (basis_unit ()))).symm
  | comp f g hf hg =>
    obtain ⟨φ, h, h'⟩ := hf
    obtain ⟨ψ, h₁, h₁'⟩ := hg
    refine ⟨fun a => ψ (φ a), fun a => (h₁ _).trans (h a), fun a => ?_⟩
    exact (congrArg _ (h' a)).trans (h₁' _)
  | whiskerLeft X f hf =>
    obtain ⟨φ, h, h'⟩ := hf
    refine ⟨fun a => (a.1, φ a.2), fun a => congrArg (flat a.1 ++ ·) (h a.2), fun a => ?_⟩
    exact map_basis_tensor (f := 𝟙 (obj X)) rfl (h' a.2)
  | whiskerRight f X hf =>
    obtain ⟨φ, h, h'⟩ := hf
    refine ⟨fun a => (φ a.1, a.2), fun a => congrArg (· ++ flat a.2) (h a.1), fun a => ?_⟩
    exact map_basis_tensor (g := 𝟙 (obj X)) (h' a.1) rfl
  | tensor f g hf hg =>
    obtain ⟨φ, h, h'⟩ := hf
    obtain ⟨ψ, h₁, h₁'⟩ := hg
    refine ⟨fun a => (φ a.1, ψ a.2), fun a => congrArg₂ (· ++ ·) (h a.1) (h₁ a.2), fun a => ?_⟩
    exact map_basis_tensor (h' a.1) (h₁' a.2)

theorem matrix_struct (s : X ⟶ Y) (a : Index X) (b : Index Y) :
    matrix ((FreeMonoidalCategory.project signedObj).map s) b a =
      if flat a = flat b then 1 else 0 := by
  obtain ⟨φ, h, h'⟩ := exists_struct s
  rw [matrix_of_basis h']
  exact if_congr (flat_injective.eq_iff.symm.trans (by rw [h])) rfl rfl

theorem repr_unit (x : k) (a : Index (.unit : Row k)) : (basis (.unit : Row k)).repr x a = x :=
  Module.Basis.singleton_repr Unit k x a

theorem matrix_cap (V : FGModuleCat.{u} k) (i j : Fin (Module.finrank k V)) :
    matrix (X := .tensor (.of (V, false)) (.of (V, true))) (Y := .unit) (ε_ V Vᘁ) () (i, j) =
      if i = j then 1 else 0 := by
  have h : (ε_ V Vᘁ).hom.hom (basis (.tensor (.of (V, false)) (.of (V, true))) (i, j)) =
      ((Module.finBasis k V).coord i (Module.finBasis k V j) : k) := by
    refine (congrArg _ (basis_tensor (X := .of (V, false)) (Y := .of (V, true)) i j)).trans ?_
    refine (contractLeft_apply _ _).trans ?_
    exact congrArg (fun φ : Module.Dual k V => φ (Module.finBasis k V j))
      (congrFun (Module.finBasis k V).coe_dualBasis i)
  refine (LinearMap.toMatrix_apply _ _ _ _ _).trans ?_
  refine (congrArg (fun x => (basis .unit).repr x ()) h).trans ((repr_unit _ _).trans ?_)
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

theorem repr_coevaluation (V : FGModuleCat.{u} k) (i j : Fin (Module.finrank k V)) :
    ((Module.finBasis k V).tensorProduct (Module.finBasis k V).dualBasis).repr
      (∑ m : Module.Basis.ofVectorSpaceIndex k V, (Module.Basis.ofVectorSpace k V) m ⊗ₜ[k]
        (Module.Basis.ofVectorSpace k V).coord m) (i, j) = if i = j then 1 else 0 := by
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [Module.Basis.tensorProduct_repr_tmul_apply, Module.Basis.dualBasis_repr, smul_eq_mul]
  have h := congrArg (fun x => (Module.finBasis k V).repr x i)
    ((Module.Basis.ofVectorSpace k V).sum_repr (Module.finBasis k V j))
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    Module.Basis.repr_self, Finsupp.single_apply] at h
  exact h.trans (if_congr eq_comm rfl rfl)

theorem matrix_cup (V : FGModuleCat.{u} k) (i j : Fin (Module.finrank k V)) :
    matrix (X := .unit) (Y := .tensor (.of (V, true)) (.of (V, false))) (η_ V Vᘁ) (i, j) () =
      if i = j then 1 else 0 := by
  refine (LinearMap.toMatrix_apply _ _ _ _ _).trans ?_
  have h : (η_ V Vᘁ).hom.hom (basis (.unit : Row k) ()) =
      ∑ m : Module.Basis.ofVectorSpaceIndex k V, (Module.Basis.ofVectorSpace k V) m ⊗ₜ[k]
        (Module.Basis.ofVectorSpace k V).coord m :=
    (congrArg _ (basis_unit ())).trans (coevaluation_apply_one k V)
  refine (congrArg (fun x => (basis (.tensor (.of (V, true)) (.of (V, false)))).repr x (i, j))
    h).trans ?_
  exact repr_coevaluation V i j

/-- The coupons of a diagram. -/
def Coupon : ∀ {X Y : Row k}, RibbonDiagramB (FGModuleCat k) X Y → Type
  | _, _, .comp f g => Coupon f ⊕ Coupon g
  | _, _, .tensor f g => Coupon f ⊕ Coupon g
  | _, _, .coupon _ _ _ => Unit
  | _, _, _ => Empty

/-- The colourings of the strands of a diagram by basis indices, with given indices at its ends. -/
def Colouring : ∀ {X Y : Row k}, RibbonDiagramB (FGModuleCat k) X Y → Index X → Index Y → Type
  | _, _, .id _, a, b => PLift (a = b)
  | _, _, .comp f g, a, b => Σ c, Colouring f a c × Colouring g c b
  | _, _, .tensor f g, a, b => Colouring f a.1 b.1 × Colouring g a.2 b.2
  | _, _, .struct _, a, b => PLift (flat a = flat b)
  | _, _, .crossing _ _, a, b => PLift (a.1 = b.2 ∧ a.2 = b.1)
  | _, _, .crossingInv _ _, a, b => PLift (a.1 = b.2 ∧ a.2 = b.1)
  | _, _, .twist _, a, b => PLift (a = b)
  | _, _, .twistInv _, a, b => PLift (a = b)
  | _, _, .cup _, _, b => PLift (b.1 = b.2)
  | _, _, .cap _, a, _ => PLift (a.1 = a.2)
  | _, _, .coupon _ _ _, _, _ => Unit

/-- The entry of a coupon at a colouring: the matrix entry of its map at the indices of its legs. -/
def entry : ∀ {X Y : Row k} (D : RibbonDiagramB (FGModuleCat k) X Y) {a : Index X} {b : Index Y},
    Colouring D a b → Coupon D → k
  | _, _, .comp f g, _, _, c, q => Sum.elim (entry f c.2.1) (entry g c.2.2) q
  | _, _, .tensor f g, _, _, c, q => Sum.elim (entry f c.1) (entry g c.2) q
  | _, _, .coupon _ _ f, a, b, _, _ => matrix f b a
  | _, _, .id _, _, _, _, q => q.elim
  | _, _, .struct _, _, _, _, q => q.elim
  | _, _, .crossing _ _, _, _, _, q => q.elim
  | _, _, .crossingInv _ _, _, _, _, q => q.elim
  | _, _, .twist _, _, _, _, q => q.elim
  | _, _, .twistInv _, _, _, _, q => q.elim
  | _, _, .cup _, _, _, _, q => q.elim
  | _, _, .cap _, _, _, _, q => q.elim

instance : ∀ {X Y : Row k} (D : RibbonDiagramB (FGModuleCat k) X Y), Finite (Coupon D)
  | _, _, .comp f g => by
    have := instFiniteCoupon f
    have := instFiniteCoupon g
    exact inferInstanceAs (Finite (Coupon f ⊕ Coupon g))
  | _, _, .tensor f g => by
    have := instFiniteCoupon f
    have := instFiniteCoupon g
    exact inferInstanceAs (Finite (Coupon f ⊕ Coupon g))
  | _, _, .coupon _ _ _ => inferInstanceAs (Finite Unit)
  | _, _, .id _ => inferInstanceAs (Finite Empty)
  | _, _, .struct _ => inferInstanceAs (Finite Empty)
  | _, _, .crossing _ _ => inferInstanceAs (Finite Empty)
  | _, _, .crossingInv _ _ => inferInstanceAs (Finite Empty)
  | _, _, .twist _ => inferInstanceAs (Finite Empty)
  | _, _, .twistInv _ => inferInstanceAs (Finite Empty)
  | _, _, .cup _ => inferInstanceAs (Finite Empty)
  | _, _, .cap _ => inferInstanceAs (Finite Empty)

instance : ∀ {X Y : Row k} (D : RibbonDiagramB (FGModuleCat k) X Y) (a : Index X) (b : Index Y),
    Finite (Colouring D a b)
  | _, _, .comp f g, a, b => by
    have := fun c => instFiniteColouring f a c
    have := fun c => instFiniteColouring g c b
    exact inferInstanceAs (Finite (Σ c, Colouring f a c × Colouring g c b))
  | _, _, .tensor f g, a, b => by
    have := instFiniteColouring f a.1 b.1
    have := instFiniteColouring g a.2 b.2
    exact inferInstanceAs (Finite (Colouring f a.1 b.1 × Colouring g a.2 b.2))
  | _, _, .coupon _ _ _, _, _ => inferInstanceAs (Finite Unit)
  | _, _, .id _, a, b => inferInstanceAs (Finite (PLift (a = b)))
  | _, _, .struct _, a, b => inferInstanceAs (Finite (PLift (flat a = flat b)))
  | _, _, .crossing _ _, a, b => inferInstanceAs (Finite (PLift (a.1 = b.2 ∧ a.2 = b.1)))
  | _, _, .crossingInv _ _, a, b => inferInstanceAs (Finite (PLift (a.1 = b.2 ∧ a.2 = b.1)))
  | _, _, .twist _, a, b => inferInstanceAs (Finite (PLift (a = b)))
  | _, _, .twistInv _, a, b => inferInstanceAs (Finite (PLift (a = b)))
  | _, _, .cup _, _, b => inferInstanceAs (Finite (PLift (b.1 = b.2)))
  | _, _, .cap _, a, _ => inferInstanceAs (Finite (PLift (a.1 = a.2)))

/-- Without coupons the entry counts the colouring. -/
theorem finsum_plift (p : Prop) [Decidable p] (w : PLift p → Empty → k) :
    ∑ᶠ c : PLift p, ∏ᶠ q : Empty, w c q = if p then 1 else 0 := by
  simp only [finprod_of_isEmpty]
  split_ifs with h
  · have : Unique (PLift p) := ⟨⟨⟨h⟩⟩, fun _ => rfl⟩
    rw [finsum_unique]
  · have : IsEmpty (PLift p) := ⟨fun c => h c.down⟩
    rw [finsum_of_isEmpty]

/-- Products of sums over the colourings of two diagrams. -/
theorem finsum_prod_mul {A B Q R : Type} [Finite A] [Finite B] [Finite Q] [Finite R]
    (v : A → Q → k) (w : B → R → k) :
    ∑ᶠ c : A × B, ∏ᶠ q : Q ⊕ R, Sum.elim (v c.1) (w c.2) q =
      (∑ᶠ c : A, ∏ᶠ q, v c q) * ∑ᶠ c : B, ∏ᶠ q, w c q := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite R
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype, Fintype.prod_sum_type,
    Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- Sums over the colourings of a composite. -/
theorem finsum_sigma_prod {C : Type} [Fintype C] {A B : C → Type} {Q R : Type} [∀ c, Finite (A c)]
    [∀ c, Finite (B c)] [Finite Q] [Finite R] (v : ∀ {c}, A c → Q → k) (w : ∀ {c}, B c → R → k) :
    ∑ᶠ c : Σ c, A c × B c, ∏ᶠ q : Q ⊕ R, Sum.elim (v c.2.1) (w c.2.2) q =
      ∑ c, (∑ᶠ a : A c, ∏ᶠ q, v a q) * ∑ᶠ b : B c, ∏ᶠ q, w b q := by
  have := fun c => Fintype.ofFinite (A c × B c)
  rw [finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← finsum_prod_mul, finsum_eq_sum_of_fintype]

/-- **The Reshetikhin–Turaev functor of vector spaces is the contraction of the coupons.**  A matrix
entry of the value of a diagram is the sum, over the colourings of its strands by basis indices, of
the product of the entries of its coupons. -/
theorem matrix_eval : ∀ {X Y : Row k} (D : RibbonDiagramB (FGModuleCat k) X Y) (a : Index X)
    (b : Index Y), matrix (eval (Iso.refl (𝟭 (FGModuleCat k))) D) b a =
      ∑ᶠ c : Colouring D a b, ∏ᶠ q : Coupon D, entry D c q
  | _, _, .id X, a, b => by
    refine .trans ?_ (finsum_plift (a = b) _).symm
    refine (congrFun₂ matrix_id b a).trans ((Matrix.one_apply).trans (if_congr eq_comm rfl rfl))
  | _, _, .comp f g, a, b => by
    refine (congrFun₂ (matrix_comp _ _) b a).trans (Matrix.mul_apply.trans ?_)
    refine .trans ?_ (finsum_sigma_prod (entry f) (entry g)).symm
    exact Finset.sum_congr rfl fun c _ => (mul_comm _ _).trans
      (congrArg₂ (· * ·) (matrix_eval f a c) (matrix_eval g c b))
  | _, _, .tensor f g, a, b => by
    refine (congrFun₂ (matrix_tensor _ _) b a).trans ?_
    refine (congrArg₂ (· * ·) (matrix_eval f a.1 b.1) (matrix_eval g a.2 b.2)).trans ?_
    exact (finsum_prod_mul (entry f) (entry g)).symm
  | _, _, .struct s, a, b => by
    exact (matrix_struct s a b).trans (finsum_plift (flat a = flat b) _).symm
  | _, _, .crossing X Y, a, b => by
    refine (matrix_crossing a.1 a.2 b.1 b.2).trans
      (.trans ?_ (finsum_plift (a.1 = b.2 ∧ a.2 = b.1) _).symm)
    exact if_congr (Prod.ext_iff.trans and_comm) rfl rfl
  | _, _, .crossingInv X Y, a, b => by
    refine (matrix_crossing a.1 a.2 b.1 b.2).trans
      (.trans ?_ (finsum_plift (a.1 = b.2 ∧ a.2 = b.1) _).symm)
    exact if_congr (Prod.ext_iff.trans and_comm) rfl rfl
  | _, _, .twist X, a, b => by
    refine .trans ?_ (finsum_plift (a = b) _).symm
    refine (congrFun₂ matrix_id b a).trans ((Matrix.one_apply).trans (if_congr eq_comm rfl rfl))
  | _, _, .twistInv X, a, b => by
    refine .trans ?_ (finsum_plift (a = b) _).symm
    refine (congrFun₂ matrix_id b a).trans ((Matrix.one_apply).trans (if_congr eq_comm rfl rfl))
  | _, _, .cup V, a, b =>
    let _ : Decidable (b.1 = b.2) := instDecidableEqFin _ b.1 b.2
    (matrix_cup V b.1 b.2).trans (finsum_plift (b.1 = b.2) _).symm
  | _, _, .cap V, a, b =>
    let _ : Decidable (a.1 = a.2) := instDecidableEqFin _ a.1 a.2
    (matrix_cap V a.1 a.2).trans (finsum_plift (a.1 = a.2) _).symm
  | _, _, .coupon X Y f, a, b =>
    .trans (finprod_unique fun _ : Unit => matrix f b a).symm
      (finsum_unique fun _ : Unit => ∏ᶠ _ : Unit, matrix f b a).symm

end RibbonDiagramB.VectorSpaces
