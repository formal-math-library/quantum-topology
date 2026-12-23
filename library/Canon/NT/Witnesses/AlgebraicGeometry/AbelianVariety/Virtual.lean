import Canon.AlgebraicGeometry.AbelianVariety.Virtual
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

open CategoryTheory Limits

namespace NT.Witnesses.AlgebraicGeometry.AbelianVariety.Virtual

open CategoryTheory.Endofunctor

/-- The bijection `w` of an invertible `(𝟭_Type)²`-algebra `(B, w)`. -/
noncomputable def strEquiv (Y : InvertibleAlgebra (pow (𝟭 Type) 2)) : Y.obj.a ≃ Y.obj.a :=
  have : IsIso Y.obj.str := Y.property
  (asIso Y.obj.str).toEquiv

theorem strEquiv_apply (Y : InvertibleAlgebra (pow (𝟭 Type) 2)) (b : Y.obj.a) :
    strEquiv Y b = Y.obj.str b := rfl

/-- The bijection `(b₀, b₁) ↦ (w b₁, b₀)` of `B × B`. -/
def restrEquiv {B : Type} (e : B ≃ B) : B × B ≃ B × B where
  toFun b := (e b.2, b.1)
  invFun b := (b.2, e.symm b.1)
  left_inv b := by simp
  right_inv b := by simp

/-- Kottwitz's model of the Weil restriction for `s = 2`, `T = 𝟭` on `Type`:
`(B, w) ↦ (B × B, (b₀, b₁) ↦ (w b₁, b₀))`. -/
noncomputable def restrObj (Y : InvertibleAlgebra (pow (𝟭 Type) 2)) :
    InvertibleAlgebra (𝟭 Type) :=
  ⟨⟨Y.obj.a × Y.obj.a, (restrEquiv (strEquiv Y)).toIso.hom⟩, by
    show IsIso (restrEquiv (strEquiv Y)).toIso.hom; infer_instance⟩

theorem restrObj_str_apply (Y : InvertibleAlgebra (pow (𝟭 Type) 2)) (b : Y.obj.a × Y.obj.a) :
    (restrObj Y).obj.str b = (Y.obj.str b.2, b.1) := rfl

/-- The restriction functor: `f ↦ f × f`. -/
noncomputable def restr : InvertibleAlgebra (pow (𝟭 Type) 2) ⥤ InvertibleAlgebra (𝟭 Type) where
  obj := restrObj
  map {Y Y'} f := ObjectProperty.homMk
    { f := TypeCat.ofHom (Prod.map f.hom.f f.hom.f)
      h := by
        ext b
        refine Prod.ext ?_ rfl
        change Y'.obj.str (f.hom.f b.2) = f.hom.f (Y.obj.str b.2)
        exact ConcreteCategory.congr_hom f.hom.h b.2 }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The bijection `u` of an invertible `𝟭_Type`-algebra `(A, u)`. -/
noncomputable def strEquiv₁ (X : InvertibleAlgebra (𝟭 Type)) : X.obj.a ≃ X.obj.a :=
  have : IsIso X.obj.str := X.property
  (asIso X.obj.str).toEquiv

theorem str_symm (X : InvertibleAlgebra (𝟭 Type)) (x : X.obj.a) :
    X.obj.str ((strEquiv₁ X).symm x) = x :=
  (strEquiv₁ X).apply_symm_apply x

theorem symm_str (X : InvertibleAlgebra (𝟭 Type)) (x : X.obj.a) :
    (strEquiv₁ X).symm (X.obj.str x) = x :=
  (strEquiv₁ X).symm_apply_apply x

theorem comm_baseChange {X : InvertibleAlgebra (𝟭 Type)} {Y : InvertibleAlgebra (pow (𝟭 Type) 2)}
    (f : (InvertibleAlgebra.baseChange 2).obj X ⟶ Y) (y : X.obj.a) :
    Y.obj.str (f.hom.f y) = f.hom.f (X.obj.str (X.obj.str y)) :=
  ConcreteCategory.congr_hom f.hom.h y

theorem comm_restr {X : InvertibleAlgebra (𝟭 Type)} {Y : InvertibleAlgebra (pow (𝟭 Type) 2)}
    (g : X ⟶ restr.obj Y) (y : X.obj.a) :
    ((Y.obj.str (g.hom.f y).2, (g.hom.f y).1) : Y.obj.a × Y.obj.a) = g.hom.f (X.obj.str y) :=
  ConcreteCategory.congr_hom g.hom.h y

theorem toFun_comm {X : InvertibleAlgebra (𝟭 Type)} {Y : InvertibleAlgebra (pow (𝟭 Type) 2)}
    (f : (InvertibleAlgebra.baseChange 2).obj X ⟶ Y) (x : X.obj.a) :
    ((Y.obj.str (f.hom.f ((strEquiv₁ X).symm x)), f.hom.f x) : Y.obj.a × Y.obj.a) =
      (f.hom.f (X.obj.str x), f.hom.f ((strEquiv₁ X).symm (X.obj.str x))) := by
  rw [comm_baseChange, str_symm, symm_str]

theorem invFun_comm {X : InvertibleAlgebra (𝟭 Type)} {Y : InvertibleAlgebra (pow (𝟭 Type) 2)}
    (g : X ⟶ restr.obj Y) (x : X.obj.a) :
    Y.obj.str (g.hom.f x).1 = (g.hom.f (X.obj.str (X.obj.str x))).1 := by
  rw [← comm_restr, ← comm_restr]

theorem right_inv_aux {X : InvertibleAlgebra (𝟭 Type)} {Y : InvertibleAlgebra (pow (𝟭 Type) 2)}
    (g : X ⟶ restr.obj Y) (x : X.obj.a) :
    (((g.hom.f x).1, (g.hom.f ((strEquiv₁ X).symm x)).1) : Y.obj.a × Y.obj.a) = g.hom.f x := by
  have h : ((Y.obj.str (g.hom.f ((strEquiv₁ X).symm x)).2,
      (g.hom.f ((strEquiv₁ X).symm x)).1) : Y.obj.a × Y.obj.a) = g.hom.f x :=
    (comm_restr g _).trans (congrArg g.hom.f (str_symm X x))
  have h2 := congrArg Prod.snd h
  exact Prod.ext rfl h2

/-- The unit-free description of the adjunction: `f ↦ (x ↦ (f x, f (u⁻¹ x)))`, inverse
`g ↦ pr₁ ∘ g`. -/
noncomputable def homEquiv (X : InvertibleAlgebra (𝟭 Type))
    (Y : InvertibleAlgebra (pow (𝟭 Type) 2)) :
    ((InvertibleAlgebra.baseChange 2).obj X ⟶ Y) ≃ (X ⟶ restr.obj Y) where
  toFun f := ObjectProperty.homMk
    { f := TypeCat.ofHom fun x => (f.hom.f x, f.hom.f ((strEquiv₁ X).symm x))
      h := by ext x; exact toFun_comm f x }
  invFun g := ObjectProperty.homMk
    { f := TypeCat.ofHom fun x => (g.hom.f x).1
      h := by ext x; exact invFun_comm g x }
  left_inv f := rfl
  right_inv g := by ext x; exact right_inv_aux g x

/-- A Weil restriction for `s = 2`, `T = 𝟭` on `Type` (the category of types with a bijection):
Kottwitz's product model `(B, w) ↦ (B × B, (b₀, b₁) ↦ (w b₁, b₀))`, right adjoint to base
change `(A, u) ↦ (A, u²)`. -/
noncomputable def weilRestrictionTwo : InvertibleAlgebra.WeilRestriction (𝟭 Type) 2 where
  functor := restr
  adj := Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

noncomputable section Semilinear

variable {L : Type} [Ring L] (σ : L →+* L)

/-- The twist `M ↦ σM` (restriction of scalars along `σ`). -/
abbrev tw : ModuleCat.{0} L ⥤ ModuleCat.{0} L := ModuleCat.restrictScalars.{0} σ

variable {σ}

/-- The underlying module `B × σB` of Kottwitz's model. -/
abbrev prodObj (Y : InvertibleAlgebra (pow (tw σ) 2)) : ModuleCat.{0} L :=
  ModuleCat.of L (Y.obj.a × (tw σ).obj Y.obj.a)

/-- The cyclic map `σ(B × σB) → B × σB`, `(b₀, b₁) ↦ (w b₁, b₀)`. -/
def cycHom (Y : InvertibleAlgebra (pow (tw σ) 2)) : (tw σ).obj (prodObj Y) ⟶ prodObj Y :=
  ModuleCat.ofHom (X := (tw σ).obj (prodObj Y)) (Y := prodObj Y)
    { toFun := fun b => (Y.obj.str.hom b.2, b.1)
      map_add' := fun a b => by
        refine Prod.ext ?_ rfl
        exact Y.obj.str.hom.map_add a.2 b.2
      map_smul' := fun r b => by
        refine Prod.ext ?_ rfl
        exact Y.obj.str.hom.map_smul r b.2 }

/-- Its inverse `(c₀, c₁) ↦ (c₁, w⁻¹ c₀)`. -/
def cycInv (Y : InvertibleAlgebra (pow (tw σ) 2)) : prodObj Y ⟶ (tw σ).obj (prodObj Y) :=
  have : IsIso Y.obj.str := Y.property
  ModuleCat.ofHom (X := prodObj Y) (Y := (tw σ).obj (prodObj Y))
    { toFun := fun c => (c.2, (inv Y.obj.str).hom c.1)
      map_add' := fun a b => by
        refine Prod.ext rfl ?_
        exact (inv Y.obj.str).hom.map_add a.1 b.1
      map_smul' := fun r c => by
        refine Prod.ext rfl ?_
        exact (inv Y.obj.str).hom.map_smul r c.1 }

theorem cycHom_apply (Y : InvertibleAlgebra (pow (tw σ) 2)) (b : Y.obj.a × Y.obj.a) :
    (cycHom Y).hom b = (Y.obj.str.hom b.2, b.1) := rfl

/-- The restricted object `(B × σB, (b₀, b₁) ↦ (w b₁, b₀))`. -/
def twRestrObj (Y : InvertibleAlgebra (pow (tw σ) 2)) : InvertibleAlgebra (tw σ) :=
  ⟨⟨prodObj Y, cycHom Y⟩, by
    have : IsIso Y.obj.str := Y.property
    refine ⟨cycInv Y, ModuleCat.hom_ext (LinearMap.ext fun b => Prod.ext rfl ?_),
      ModuleCat.hom_ext (LinearMap.ext fun c => Prod.ext ?_ rfl)⟩
    · exact ConcreteCategory.congr_hom (IsIso.hom_inv_id Y.obj.str) b.2
    · exact ConcreteCategory.congr_hom (IsIso.inv_hom_id Y.obj.str) c.1⟩

/-- The restriction functor: `f ↦ f × σf`. -/
def twRestr : InvertibleAlgebra (pow (tw σ) 2) ⥤ InvertibleAlgebra (tw σ) where
  obj := twRestrObj
  map {Y Y'} f := ObjectProperty.homMk
    { f := ModuleCat.ofHom (X := prodObj Y) (Y := prodObj Y')
        (LinearMap.prodMap f.hom.f.hom ((tw σ).map f.hom.f).hom)
      h := ModuleCat.hom_ext (LinearMap.ext fun b =>
        Prod.ext (by exact ConcreteCategory.congr_hom f.hom.h b.2) rfl) }
  map_id _ := rfl
  map_comp _ _ := rfl

variable {X : InvertibleAlgebra (tw σ)} {Y : InvertibleAlgebra (pow (tw σ) 2)}

/-- The inverse `u⁻¹ : A → σA` of the structure map of `(A, u)`. -/
def strInv (X : InvertibleAlgebra (tw σ)) : X.obj.a ⟶ (tw σ).obj X.obj.a :=
  have : IsIso X.obj.str := X.property
  inv X.obj.str

theorem str_strInv (X : InvertibleAlgebra (tw σ)) (x : X.obj.a) :
    X.obj.str.hom ((strInv X).hom x) = x :=
  have : IsIso X.obj.str := X.property
  ConcreteCategory.congr_hom (IsIso.inv_hom_id X.obj.str) x

theorem strInv_str (X : InvertibleAlgebra (tw σ)) (x : X.obj.a) :
    (strInv X).hom (X.obj.str.hom x) = x :=
  have : IsIso X.obj.str := X.property
  ConcreteCategory.congr_hom (IsIso.hom_inv_id X.obj.str) x

theorem tw_comm_baseChange (f : (InvertibleAlgebra.baseChange 2).obj X ⟶ Y) (y : X.obj.a) :
    Y.obj.str.hom (f.hom.f.hom y) = f.hom.f.hom (X.obj.str.hom (X.obj.str.hom y)) := by
  exact ConcreteCategory.congr_hom f.hom.h y

theorem tw_comm_restr (g : X ⟶ twRestr.obj Y) (y : X.obj.a) :
    ((Y.obj.str.hom (g.hom.f.hom y).2, (g.hom.f.hom y).1) : Y.obj.a × Y.obj.a) =
      g.hom.f.hom (X.obj.str.hom y) := by
  exact ConcreteCategory.congr_hom g.hom.h y

/-- `f ↦ (x ↦ (f x, f (u⁻¹ x)))`. -/
def twToFun (f : (InvertibleAlgebra.baseChange 2).obj X ⟶ Y) : X ⟶ twRestr.obj Y :=
  ObjectProperty.homMk
    { f := ModuleCat.ofHom (X := X.obj.a) (Y := prodObj Y)
        (LinearMap.prod f.hom.f.hom (strInv X ≫ (tw σ).map f.hom.f).hom)
      h := ModuleCat.hom_ext (LinearMap.ext fun x => Prod.ext (by
        exact (tw_comm_baseChange f _).trans
          (congrArg (fun y => f.hom.f.hom (X.obj.str.hom y)) (str_strInv X x))) (by
        exact (congrArg f.hom.f.hom (strInv_str X x)).symm)) }

/-- `g ↦ pr₁ ∘ g`. -/
def twInvFun (g : X ⟶ twRestr.obj Y) : (InvertibleAlgebra.baseChange 2).obj X ⟶ Y :=
  ObjectProperty.homMk
    { f := ModuleCat.ofHom (X := X.obj.a) (Y := Y.obj.a)
        ((LinearMap.fst L Y.obj.a ((tw σ).obj Y.obj.a)).comp g.hom.f.hom)
      h := ModuleCat.hom_ext (LinearMap.ext fun x => by
        exact (congrArg Y.obj.str.hom (congrArg Prod.snd (tw_comm_restr g x))).trans
          (congrArg Prod.fst (tw_comm_restr g _))) }

theorem tw_right_inv_aux (g : X ⟶ twRestr.obj Y) (x : X.obj.a) :
    (((g.hom.f.hom x).1, (g.hom.f.hom ((strInv X).hom x)).1) : Y.obj.a × Y.obj.a) =
      g.hom.f.hom x := by
  have h := (tw_comm_restr g ((strInv X).hom x)).trans (congrArg g.hom.f.hom (str_strInv X x))
  exact Prod.ext rfl (congrArg Prod.snd h :)

/-- The adjunction's hom-equivalence. -/
def twHomEquiv (X : InvertibleAlgebra (tw σ)) (Y : InvertibleAlgebra (pow (tw σ) 2)) :
    ((InvertibleAlgebra.baseChange 2).obj X ⟶ Y) ≃ (X ⟶ twRestr.obj Y) where
  toFun := twToFun
  invFun := twInvFun
  left_inv _ := rfl
  right_inv g := by
    refine InducedCategory.hom_ext (Endofunctor.Algebra.Hom.ext
      (ModuleCat.hom_ext (LinearMap.ext fun x => ?_)))
    exact tw_right_inv_aux g x

/-- A Weil restriction for `s = 2` on `L`-modules twisted by `σ`: Kottwitz's product model
`(B, w) ↦ (B × σB, (b₀, b₁) ↦ (w b₁, b₀))`, right adjoint to base change `(A, u) ↦ (A, u²)`. -/
def twWeilRestrictionTwo (σ : L →+* L) : InvertibleAlgebra.WeilRestriction (tw σ) 2 where
  functor := twRestr
  adj := Adjunction.mkOfHomEquiv
    { homEquiv := twHomEquiv
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

end Semilinear

/-- Kottwitz's Weil restriction from `k_2` to `k_1` in its linear shadow over `𝔽̄₂`: on
`𝔽̄₂`-modules twisted by the Frobenius `σ : x ↦ x²` (`T = σ^r`, `r = 1`), the product model
`(B, w) ↦ (B × σB, (b₀, b₁) ↦ (w b₁, b₀))` with `s = 2`, right adjoint to base change
`(A, u) ↦ (A, u ∘ σu)`. -/
noncomputable def weilRestrictionFrobTwo :
    InvertibleAlgebra.WeilRestriction
      (ModuleCat.restrictScalars.{0} (frobenius (AlgebraicClosure (ZMod 2)) 2)) 2 :=
  twWeilRestrictionTwo _

open Polynomial in
/-- The twist of `weilRestrictionFrobTwo` is genuine: `σ : x ↦ x²` is not the identity of `𝔽̄₂`
(a root of `X² + X + 1` is not fixed). -/
theorem frobenius_two_ne_id : frobenius (AlgebraicClosure (ZMod 2)) 2 ≠ RingHom.id _ := by
  intro h
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root
    (X ^ 2 + X + 1 : (AlgebraicClosure (ZMod 2))[X]) (by
      rw [show (X ^ 2 + X + 1 : (AlgebraicClosure (ZMod 2))[X]).degree = 2 by compute_degree!]
      decide)
  have h2 : x ^ 2 = x := by simpa [frobenius_def] using RingHom.congr_fun h x
  have h0 : (2 : AlgebraicClosure (ZMod 2)) = 0 := CharP.cast_eq_zero _ 2
  simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one, h2] at hx
  have : (1 : AlgebraicClosure (ZMod 2)) = 0 := by linear_combination hx - x * h0
  exact one_ne_zero this

end NT.Witnesses.AlgebraicGeometry.AbelianVariety.Virtual
