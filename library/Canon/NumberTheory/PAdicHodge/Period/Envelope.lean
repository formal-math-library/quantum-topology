import Canon.AlgebraicGeometry.Group.Affine.Examples
import Canon.NumberTheory.PAdicHodge.Period
import Canon.NumberTheory.PAdicHodge.Admissible
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Subfunctor.Basic

universe u v

open CategoryTheory AlgebraicGeometry MonoidalCategory TensorProduct

namespace Module

variable (k : Type u) [CommRing k] (M N : Type u) [AddCommGroup M] [Module k M] [AddCommGroup N]
  [Module k N]

/-- An `R`-point of `Isom(M, N)`: an `R`-linear isomorphism `R ⊗_k M ≅ R ⊗_k N`, given by the
restrictions `hom`, `inv` of it and its inverse to `1 ⊗ M`, `1 ⊗ N`.
See more: Fontaine, Représentations p-adiques semi-stables, §1.7.5 (proof of Théorème 1.7.3), p. 129.
Catalogue: nt-con-universal-gl-v-torsor-t-b. -/
@[ext]
structure IsomPoint (R : Type u) [CommRing R] [Algebra k R] where
  /-- The isomorphism on `1 ⊗ M`. -/
  hom : M →ₗ[k] R ⊗[k] N
  /-- The inverse on `1 ⊗ N`. -/
  inv : N →ₗ[k] R ⊗[k] M
  /-- `hom ∘ inv = id`. -/
  hom_inv (n : N) : hom.liftBaseChange R (inv n) = 1 ⊗ₜ n
  /-- `inv ∘ hom = id`. -/
  inv_hom (m : M) : inv.liftBaseChange R (hom m) = 1 ⊗ₜ m

variable {k M N} in
/-- The right action `x · g = x ∘ g` of `g ∈ GL_M(R) = Aut_R(R ⊗_k M)` on `Isom(M, N)(R)`.
See more: Fontaine, Représentations p-adiques semi-stables, §1.7.5 (proof of Théorème 1.7.3), p. 129.
Catalogue: nt-con-universal-gl-v-torsor-t-b. -/
noncomputable def IsomPoint.precomp {R : Type u} [CommRing R] [Algebra k R]
    (x : IsomPoint k M N R) (g : LinearMap.GeneralLinearGroup R (R ⊗[k] M)) :
    IsomPoint k M N R :=
  have e {P Q : Type u} [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
      (f : R ⊗[k] P →ₗ[R] R ⊗[k] Q) : ((LinearMap.liftBaseChangeEquiv R).symm f).liftBaseChange R
        = f := (LinearMap.liftBaseChangeEquiv R).apply_symm_apply f
  { hom := (LinearMap.liftBaseChangeEquiv R).symm (x.hom.liftBaseChange R ∘ₗ (g : Module.End R _))
    inv := (LinearMap.liftBaseChangeEquiv R).symm
      ((↑g⁻¹ : Module.End R _) ∘ₗ x.inv.liftBaseChange R)
    hom_inv n := by
      rw [e, LinearMap.liftBaseChangeEquiv_symm_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.liftBaseChange_one_tmul, ← Module.End.mul_apply, Units.mul_inv,
        Module.End.one_apply, x.hom_inv]
    inv_hom m := by
      have ih (y : R ⊗[k] M) : x.inv.liftBaseChange R (x.hom.liftBaseChange R y) = y := by
        induction y using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | tmul r m => rw [LinearMap.liftBaseChange_tmul, LinearMap.map_smul, x.inv_hom, smul_tmul',
            smul_eq_mul, mul_one]
        | add y z hy hz => rw [map_add, map_add, hy, hz]
      rw [e, LinearMap.liftBaseChangeEquiv_symm_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        ih, ← Module.End.mul_apply, Units.inv_mul,
        Module.End.one_apply] }

/-- The functor `Isom(M, N) : R ↦ Isom_R(R ⊗_k M, R ⊗_k N)` on `k`-algebras, functorial by base
change. For `M = F ⊗_E V`, `N = D_B(V)` it is Fontaine's `T_B = Spec Sym_F(V ⊗ D*)[1/d]`.
See more: Fontaine, Représentations p-adiques semi-stables, §1.7.5 (proof of Théorème 1.7.3), p. 129.
Catalogue: nt-con-universal-gl-v-torsor-t-b. -/
noncomputable def isomFunctor : CommAlgCat.{u} k ⥤ Type u where
  obj R := IsomPoint k M N R
  map {R S} φ := TypeCat.ofHom fun x => by
    refine ⟨φ.hom.toLinearMap.rTensor N ∘ₗ x.hom, φ.hom.toLinearMap.rTensor M ∘ₗ x.inv,
      fun n => ?_, fun m => ?_⟩
    all_goals
      have hs {Q : Type u} [AddCommGroup Q] [Module k Q] (r : R) (y : R ⊗[k] Q) :
          φ.hom.toLinearMap.rTensor Q (r • y) = φ.hom r • φ.hom.toLinearMap.rTensor Q y := by
        induction y using TensorProduct.induction_on with
        | zero => simp only [smul_zero, map_zero]
        | tmul r' q => simp only [smul_tmul', LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
            smul_eq_mul, map_mul]
        | add y z hy hz => simp only [smul_add, map_add, hy, hz]
      have key {P Q : Type u} [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
          (w : P →ₗ[k] R ⊗[k] Q) (y : R ⊗[k] P) :
          (φ.hom.toLinearMap.rTensor Q ∘ₗ w).liftBaseChange S (φ.hom.toLinearMap.rTensor P y) =
            φ.hom.toLinearMap.rTensor Q (w.liftBaseChange R y) := by
        induction y using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | tmul r p => simp only [LinearMap.rTensor_tmul, LinearMap.liftBaseChange_tmul,
            LinearMap.comp_apply, AlgHom.toLinearMap_apply, hs]
        | add y z hy hz => simp only [map_add, hy, hz]
    · rw [LinearMap.comp_apply, key, x.hom_inv, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
        map_one]
    · rw [LinearMap.comp_apply, key, x.inv_hom, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
        map_one]
  map_id R := ConcreteCategory.hom_ext _ _ fun x => IsomPoint.ext
    (LinearMap.ext fun m => by simp only [CommAlgCat.hom_id, AlgHom.toLinearMap_id,
      LinearMap.rTensor_id, LinearMap.id_comp, TypeCat.ofHom_apply, id_apply])
    (LinearMap.ext fun n => by simp only [CommAlgCat.hom_id, AlgHom.toLinearMap_id,
      LinearMap.rTensor_id, LinearMap.id_comp, TypeCat.ofHom_apply, id_apply])
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun x => IsomPoint.ext
    (LinearMap.ext fun m => by simp only [CommAlgCat.hom_comp, AlgHom.comp_toLinearMap,
      LinearMap.rTensor_comp, TypeCat.ofHom_apply, LinearMap.coe_comp, Function.comp_apply,
      comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk])
    (LinearMap.ext fun n => by simp only [CommAlgCat.hom_comp, AlgHom.comp_toLinearMap,
      LinearMap.rTensor_comp, TypeCat.ofHom_apply, LinearMap.coe_comp, Function.comp_apply,
      comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk])

/-- The action of `GL_M` on `Isom(M, N)`: `g • x = x ∘ g⁻¹` (the right action `x · g = x ∘ g`
written on the left), compatible with base change.
See more: Fontaine, Représentations p-adiques semi-stables, §1.7.5 (proof of Théorème 1.7.3), p. 129.
Catalogue: nt-con-universal-gl-v-torsor-t-b. -/
noncomputable def isomFunctorAction :
    AffineGroupScheme.Action (generalLinearGroupFunctor k M) (isomFunctor k M N) where
  smul R g x := IsomPoint.precomp x g⁻¹
  one_smul R x := by
    change IsomPoint.precomp x (1 : LinearMap.GeneralLinearGroup R (R ⊗[k] M))⁻¹ = x
    refine IsomPoint.ext (LinearMap.ext fun m => ?_) (LinearMap.ext fun n => ?_) <;>
      simp only [IsomPoint.precomp, inv_one, Units.val_one,
        LinearMap.liftBaseChangeEquiv_symm_apply, LinearMap.coe_comp, Function.comp_apply,
        End.one_apply, LinearMap.liftBaseChange_tmul, one_smul]
  mul_smul R g h x := by
    have e {P Q : Type u} [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
        (f : R ⊗[k] P →ₗ[R] R ⊗[k] Q) :
        ((LinearMap.liftBaseChangeEquiv R).symm f).liftBaseChange R = f :=
      (LinearMap.liftBaseChangeEquiv R).apply_symm_apply f
    let g' : LinearMap.GeneralLinearGroup R (R ⊗[k] M) := g
    let h' : LinearMap.GeneralLinearGroup R (R ⊗[k] M) := h
    change IsomPoint.precomp x (g' * h')⁻¹ = IsomPoint.precomp (IsomPoint.precomp x h'⁻¹) g'⁻¹
    refine IsomPoint.ext (LinearMap.ext fun m => ?_) (LinearMap.ext fun n => ?_) <;>
      simp only [IsomPoint.precomp, mul_inv_rev, Units.val_mul, inv_inv,
        LinearMap.liftBaseChangeEquiv_symm_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.liftBaseChange_tmul, one_smul, End.mul_apply, e]
  map_smul {R S} φ g x := by
    let g' : LinearMap.GeneralLinearGroup R (R ⊗[k] M) := g
    have hs {Q : Type u} [AddCommGroup Q] [Module k Q] (r : R) (y : R ⊗[k] Q) :
        φ.hom.toLinearMap.rTensor Q (r • y) = φ.hom r • φ.hom.toLinearMap.rTensor Q y := by
      induction y using TensorProduct.induction_on with
      | zero => simp only [smul_zero, map_zero]
      | tmul r' q => simp only [smul_tmul', LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
          smul_eq_mul, map_mul]
      | add y z hy hz => simp only [smul_add, map_add, hy, hz]
    have bc (f : Module.End R (R ⊗[k] M)) (y : R ⊗[k] M) : Module.End.baseChangeAlgHom φ.hom f
        (φ.hom.toLinearMap.rTensor M y) = φ.hom.toLinearMap.rTensor M (f y) := by
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul r m =>
        rw [show r ⊗ₜ[k] m = r • (1 : R) ⊗ₜ[k] m by rw [smul_tmul', smul_eq_mul, mul_one],
          LinearMap.map_smul, hs, hs, LinearMap.map_smul]
        simp only [End.baseChangeAlgHom, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.rTensor_tmul,
          AlgHom.toLinearMap_apply, map_one, LinearMap.liftBaseChange_tmul, LinearMap.coe_comp,
          LinearMap.coe_restrictScalars, Function.comp_apply, mk_apply, one_smul]
      | add y z hy hz => simp only [map_add, hy, hz]
    have key (y : R ⊗[k] M) : (φ.hom.toLinearMap.rTensor N ∘ₗ x.hom).liftBaseChange S
        (φ.hom.toLinearMap.rTensor M y) =
          φ.hom.toLinearMap.rTensor N (x.hom.liftBaseChange R y) := by
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul r p => simp only [LinearMap.rTensor_tmul, LinearMap.liftBaseChange_tmul,
          LinearMap.comp_apply, AlgHom.toLinearMap_apply, hs]
      | add y z hy hz => simp only [map_add, hy, hz]
    refine IsomPoint.ext (LinearMap.ext fun m => ?_) (LinearMap.ext fun n => ?_)
    · change φ.hom.toLinearMap.rTensor N (x.hom.liftBaseChange R ((↑g'⁻¹ : Module.End R _)
        (1 ⊗ₜ m))) = (φ.hom.toLinearMap.rTensor N ∘ₗ x.hom).liftBaseChange S
          (Module.End.baseChangeAlgHom φ.hom (↑g'⁻¹ : Module.End R _) (1 ⊗ₜ m))
      rw [← map_one φ.hom, ← AlgHom.toLinearMap_apply, ← LinearMap.rTensor_tmul, bc, key]
    · change φ.hom.toLinearMap.rTensor M ((g' : Module.End R _) (x.inv.liftBaseChange R
        (1 ⊗ₜ n))) = Module.End.baseChangeAlgHom φ.hom (g' : Module.End R _)
          ((φ.hom.toLinearMap.rTensor M ∘ₗ x.inv).liftBaseChange S (1 ⊗ₜ n))
      rw [LinearMap.liftBaseChange_one_tmul, LinearMap.liftBaseChange_one_tmul,
        LinearMap.comp_apply, bc]

end Module

namespace FDRep

open Representation

variable {E : Type u} [Field E] {G : Type v} [Group G] (B : Type u) [CommRing B] [Algebra E B]
  [MulSemiringAction G B] [SMulCommClass G E B]

local notation "𝔽" => FixedPoints.subalgebra E B G

/-- Fontaine's universal `GL_V`-torsor `T_B = Spec Sym_F(V ⊗_E D*)[1/d]`, `D = D_B(V)`, by its
functor of points `R ↦ Isom_R(R ⊗_E V, R ⊗_F D)` on `F`-algebras.
See more: Fontaine, Représentations p-adiques semi-stables, §1.7.5 (proof of Théorème 1.7.3), p. 129.
Catalogue: nt-con-universal-gl-v-torsor-t-b. -/
noncomputable abbrev universalTorsor (V : FDRep E G) : CommAlgCat.{u} 𝔽 ⥤ Type u :=
  Module.isomFunctor 𝔽 (𝔽 ⊗[E] V) (periodModule B V.ρ)

/-- The action `T_B × GL_{V,F} → T_B`, `x · g = x ∘ g`, of `GL_{V,F} = GL_{F ⊗_E V}` on `T_B`.
See more: Fontaine, Représentations p-adiques semi-stables, §1.7.5 (proof of Théorème 1.7.3), p. 129.
Catalogue: nt-con-universal-gl-v-torsor-t-b. -/
noncomputable abbrev universalTorsorAction (V : FDRep E G) :
    AffineGroupScheme.Action (Module.generalLinearGroupFunctor 𝔽 (𝔽 ⊗[E] V))
      (universalTorsor B V) :=
  Module.isomFunctorAction 𝔽 (𝔽 ⊗[E] V) (periodModule B V.ρ)

/-- `Rep_V(G)` contains the unit and is stable under `⊗`, so it is a monoidal full subcategory.
See more: Fontaine, Représentations p-adiques semi-stables, §1.7, p. 128.
Catalogue: nt-not-hom-tensor-and-isom-tensor-functors-tannakian-formalism. -/
instance tannakianClosure_isMonoidal (V : FDRep E G) :
    (ObjectProperty.tannakianClosure V).IsMonoidal where
  prop_unit P hP _ := have := hP.isMonoidal; P.prop_unit
  prop_tensor _ _ hX hY P hP hV := have := hP.isMonoidal; P.prop_tensor (hX P hP hV) (hY P hP hV)

/-- The unit `1 ⊗ 1 ∈ D_B(𝟙) = (B ⊗_E E)^G`, corresponding to `1 ∈ F`.
See more: Fontaine, Représentations p-adiques semi-stables, §1.7, p. 128.
Catalogue: nt-not-hom-tensor-and-isom-tensor-functors-tannakian-formalism. -/
noncomputable def unitPeriod : periodModule B (𝟙_ (FDRep E G)).ρ :=
  ⟨(1 : B) ⊗ₜ[E] (1 : E), fun g => by
    show (g • (1 : B)) ⊗ₜ[E] (1 : E) = (1 : B) ⊗ₜ[E] (1 : E)
    rw [smul_one]⟩

/-- `Hom^⊗(ω, η)(R)` for an `F`-algebra `R`: families `u_W : ω(W) ⊗_E R → η(W) ⊗_F R` over
`W ∈ Rep_V(G)` (recorded on `1 ⊗ ω(W)`), natural in `W`, sending `1 ↦ 1` on the unit, and
multiplicative: `u_{W₁ ⊗ W₂}(w₁ ⊗ w₂) = u_{W₁}(w₁) · u_{W₂}(w₂)` through `D_B(W₁) ⊗ D_B(W₂) →
D_B(W₁ ⊗ W₂)`, stated along every `G`-map `t : W₁ ⊗ W₂ → W₃` in `Rep_V(G)` (given naturality,
equivalent to the case `t = id`).
See more: Fontaine, Représentations p-adiques semi-stables, §1.7, p. 128.
Catalogue: nt-not-hom-tensor-and-isom-tensor-functors-tannakian-formalism. -/
@[ext]
structure TensorHom (V : FDRep E G) (R : Type u) [CommRing R] [Algebra 𝔽 R] where
  /-- The component at `W`. -/
  app (W : (ObjectProperty.tannakianClosure V).FullSubcategory) :
    𝔽 ⊗[E] W.obj →ₗ[𝔽] R ⊗[𝔽] periodModule B W.obj.ρ
  /-- Naturality in `W`. -/
  naturality {W W' : (ObjectProperty.tannakianClosure V).FullSubcategory} (f : W ⟶ W')
    (x : 𝔽 ⊗[E] W.obj) :
    app W' (f.hom.hom.hom.hom.baseChange 𝔽 x) = ((periodFunctor B V).map f).hom.lTensor R (app W x)
  /-- Compatibility with the unit object. -/
  map_unit : app (𝟙_ _) (1 ⊗ₜ[E] (1 : E)) = 1 ⊗ₜ unitPeriod B
  /-- Compatibility with tensor products. -/
  map_tensor (W₁ W₂ W₃ : (ObjectProperty.tannakianClosure V).FullSubcategory)
    (t : Representation.IntertwiningMap (Representation.tprod W₁.obj.ρ W₂.obj.ρ) W₃.obj.ρ)
    (w₁ : W₁.obj) (w₂ : W₂.obj) :
    app W₃ (1 ⊗ₜ t (w₁ ⊗ₜ w₂)) = (periodModule.map B t ∘ₗ periodMul B W₁.obj.ρ W₂.obj.ρ).lTensor R
      ((AlgebraTensorModule.distribBaseChange 𝔽 R _ _).symm (app W₁ (1 ⊗ₜ w₁) ⊗ₜ app W₂ (1 ⊗ₜ w₂)))

variable {B} in
/-- `Isom^⊗(ω, η)(R) ⊆ Hom^⊗(ω, η)(R)`: every component `u_W` is an isomorphism
`ω(W) ⊗_E R ≅ η(W) ⊗_F R`, i.e. underlies an `R`-point of `Isom(F ⊗_E W, D_B(W))`.
See more: Fontaine, Représentations p-adiques semi-stables, §1.7, p. 128.
Catalogue: nt-not-hom-tensor-and-isom-tensor-functors-tannakian-formalism. -/
def TensorHom.IsIso {V : FDRep E G} {R : Type u} [CommRing R] [Algebra 𝔽 R]
    (u : TensorHom B V R) : Prop :=
  ∀ W : (ObjectProperty.tannakianClosure V).FullSubcategory,
    ∃ p : Module.IsomPoint 𝔽 (𝔽 ⊗[E] W.obj) (periodModule B W.obj.ρ) R, p.hom = u.app W

variable {B} in
/-- `Hom^⊗(ω, η)` on morphisms: an `F`-algebra map `φ : R → S` sends `u` to
`(φ ⊗ 1) ∘ u_W : ω(W) ⊗_E S → η(W) ⊗_F S` (on `1 ⊗ ω(W)`, `(φ ⊗ 1) ∘ u_W`).
See more: Fontaine, Représentations p-adiques semi-stables, §1.7, p. 128.
Catalogue: nt-not-hom-tensor-and-isom-tensor-functors-tannakian-formalism. -/
noncomputable def TensorHom.map {V : FDRep E G} {R S : Type u} [CommRing R] [Algebra 𝔽 R]
    [CommRing S] [Algebra 𝔽 S] (φ : R →ₐ[𝔽] S) (u : TensorHom B V R) : TensorHom B V S where
  app W := φ.toLinearMap.rTensor _ ∘ₗ u.app W
  naturality f x := by
    have hc {P Q : Type u} [AddCommMonoid P] [Module 𝔽 P] [AddCommMonoid Q] [Module 𝔽 Q]
        (g : P →ₗ[𝔽] Q) (y : R ⊗[𝔽] P) :
        φ.toLinearMap.rTensor Q (g.lTensor R y) = g.lTensor S (φ.toLinearMap.rTensor P y) := by
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul r p => simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
      | add y z hy hz => simp only [map_add, hy, hz]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, u.naturality]
    exact hc _ _
  map_unit := by
    rw [LinearMap.comp_apply, u.map_unit, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]
  map_tensor W₁ W₂ W₃ t w₁ w₂ := by
    have hd {P Q : Type u} [AddCommMonoid P] [Module 𝔽 P] [AddCommMonoid Q] [Module 𝔽 Q]
        (a : R ⊗[𝔽] P) (b : R ⊗[𝔽] Q) :
        φ.toLinearMap.rTensor (P ⊗[𝔽] Q)
            ((AlgebraTensorModule.distribBaseChange 𝔽 R P Q).symm (a ⊗ₜ[R] b)) =
          (AlgebraTensorModule.distribBaseChange 𝔽 S P Q).symm
            (φ.toLinearMap.rTensor P a ⊗ₜ[S] φ.toLinearMap.rTensor Q b) := by
      induction a using TensorProduct.induction_on with
      | zero => simp only [zero_tmul, map_zero]
      | tmul r p =>
        induction b using TensorProduct.induction_on with
        | zero => simp only [tmul_zero, map_zero]
        | tmul s q => simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
            AlgebraTensorModule.distribBaseChange_symm_tmul, map_mul]
        | add b b' hb hb' => simp only [tmul_add, map_add, hb, hb']
      | add a a' ha ha' => simp only [add_tmul, map_add, ha, ha']
    have hc {P Q : Type u} [AddCommMonoid P] [Module 𝔽 P] [AddCommMonoid Q] [Module 𝔽 Q]
        (g : P →ₗ[𝔽] Q) (y : R ⊗[𝔽] P) :
        φ.toLinearMap.rTensor Q (g.lTensor R y) = g.lTensor S (φ.toLinearMap.rTensor P y) := by
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul r p => simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
      | add y z hy hz => simp only [map_add, hy, hz]
    exact (congrArg (φ.toLinearMap.rTensor _) (u.map_tensor W₁ W₂ W₃ t w₁ w₂)).trans
      ((hc _ _).trans (congrArg _ (hd _ _)))

/-- `Hom^⊗(ω, η)`, the functor `R ↦ Hom^⊗(ω, η)(R)` on `F`-algebras, functorial by
`u_W ↦ (φ ⊗ 1) ∘ u_W`.
See more: Fontaine, Représentations p-adiques semi-stables, §1.7, p. 128.
Catalogue: nt-not-hom-tensor-and-isom-tensor-functors-tannakian-formalism. -/
noncomputable def tensorHomFunctor (V : FDRep E G) : CommAlgCat.{u} 𝔽 ⥤ Type (max (u + 1) v) where
  obj R := TensorHom B V R
  map φ := TypeCat.ofHom (TensorHom.map φ.hom)
  map_id R := ConcreteCategory.hom_ext _ _ fun u => TensorHom.ext <| funext fun W =>
    LinearMap.ext fun x => by
      simp only [CommAlgCat.hom_id, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, TensorHom.map,
        AlgHom.toLinearMap_id, LinearMap.rTensor_id, LinearMap.id_comp, id_apply]
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun u => TensorHom.ext <| funext fun W =>
    LinearMap.ext fun x => by
      simp only [CommAlgCat.hom_comp, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, TensorHom.map,
        AlgHom.comp_toLinearMap, LinearMap.rTensor_comp, LinearMap.coe_comp, Function.comp_apply,
        comp_apply]

/-- `Isom^⊗(ω, η) ⊆ Hom^⊗(ω, η)`, the subfunctor of the `u` all of whose components are
isomorphisms: base change `u_W ↦ (φ ⊗ 1) ∘ u_W` preserves isomorphisms.
See more: Fontaine, Représentations p-adiques semi-stables, §1.7, p. 128.
Catalogue: nt-not-hom-tensor-and-isom-tensor-functors-tannakian-formalism. -/
noncomputable def tensorIsomSubfunctor (V : FDRep E G) : Subfunctor (tensorHomFunctor B V) where
  obj R := {u | TensorHom.IsIso u}
  map {R S} φ u hu W := by
    obtain ⟨p, hp⟩ := hu W
    exact ⟨(Module.isomFunctor 𝔽 _ _).map φ p, congrArg (φ.hom.toLinearMap.rTensor _ ∘ₗ ·) hp⟩

/-- The action of `G` on `B_V` by `b ↦ g • b`: `B_V` is an `(E, G)`-ring.
See more: Fontaine, Représentations p-adiques semi-stables, Remarque 1.7.4 (i), p. 129.
Catalogue: nt-con-d-b-and-d-b-as-functors-on-rep-g-v. -/
noncomputable instance periodAlgebra.instMulSemiringAction (V : FDRep E G) :
    MulSemiringAction G (periodAlgebra B V) where
  smul g x := periodAlgebra.smulAlgHom B V g x
  one_smul x := Subtype.ext (one_smul G (x : B))
  mul_smul g h x := Subtype.ext (mul_smul g h (x : B))
  smul_zero g := map_zero (periodAlgebra.smulAlgHom B V g)
  smul_add g := map_add (periodAlgebra.smulAlgHom B V g)
  smul_one g := map_one (periodAlgebra.smulAlgHom B V g)
  smul_mul g := map_mul (periodAlgebra.smulAlgHom B V g)

/-- `G` acts on `B_V` by `E`-linear maps.
See more: Fontaine, Représentations p-adiques semi-stables, Remarque 1.7.4 (i), p. 129.
Catalogue: nt-con-d-b-and-d-b-as-functors-on-rep-g-v. -/
instance periodAlgebra.smulCommClass (V : FDRep E G) : SMulCommClass G E (periodAlgebra B V) where
  smul_comm g c x := Subtype.ext (smul_comm g c (x : B))

/-- `D_B` on `Rep(G_V) ≃ Rep_V(G)`: `W ↦ (W ⊗_E B_V)^{G_V} = (B_V ⊗_E W)^G`.
See more: Fontaine, Représentations p-adiques semi-stables, Remarque 1.7.4 (i), p. 129.
Catalogue: nt-con-d-b-and-d-b-as-functors-on-rep-g-v. -/
noncomputable abbrev envelopePeriodFunctor (V : FDRep E G) :=
  periodFunctor (periodAlgebra B V) V

/-- `D*_{B_V}(W) = Hom_G(W, B_V)`: the `G`-equivariant `E`-linear maps `W → B_V`, a module over
`B_V^G`.
See more: Fontaine, Représentations p-adiques semi-stables, Remarque 1.7.4 (i), p. 129.
Catalogue: nt-con-d-b-and-d-b-as-functors-on-rep-g-v. -/
def envelopeDualPeriodModule (V W : FDRep E G) :
    Submodule (FixedPoints.subalgebra E (periodAlgebra B V) G) (W →ₗ[E] periodAlgebra B V) where
  carrier := {f | ∀ (g : G) (w : W), f (W.ρ g w) = g • f w}
  add_mem' hf hf' g w := by simp only [LinearMap.add_apply, hf g w, hf' g w, smul_add]
  zero_mem' g w := by simp only [LinearMap.zero_apply, smul_zero]
  smul_mem' c f hf g w := by
    simp only [LinearMap.smul_apply, Subalgebra.smul_def, smul_eq_mul, hf g w, smul_mul',
      show g • (c : periodAlgebra B V) = c from c.2 g]

/-- `D*_{B_V}` on morphisms of `Rep(G_V) ≃ Rep_V(G)` (contravariant): a `G`-map `f : W → W'`
induces `D*_{B_V}(W') → D*_{B_V}(W)`, `φ ↦ φ ∘ f`.
See more: Fontaine, Représentations p-adiques semi-stables, Remarque 1.7.4 (i), p. 129.
Catalogue: nt-con-d-b-and-d-b-as-functors-on-rep-g-v. -/
def envelopeDualPeriodModule.map (V : FDRep E G) {W W' : FDRep E G} (f : W ⟶ W') :
    envelopeDualPeriodModule B V W' →ₗ[FixedPoints.subalgebra E (periodAlgebra B V) G]
      envelopeDualPeriodModule B V W where
  toFun φ := ⟨(φ : W' →ₗ[E] periodAlgebra B V) ∘ₗ f.hom.hom.hom, fun g w => by
    show (φ : W' →ₗ[E] periodAlgebra B V) (f.hom.hom.hom (W.ρ g w)) =
      g • (φ : W' →ₗ[E] periodAlgebra B V) (f.hom.hom.hom w)
    rw [show f.hom.hom.hom (W.ρ g w) = W'.ρ g (f.hom.hom.hom w) from
      congrArg (fun h => h.hom.hom w) (f.comm g)]
    exact φ.2 g _⟩
  map_add' φ ψ := Subtype.ext (LinearMap.add_comp _ _ _)
  map_smul' c φ := Subtype.ext (LinearMap.smul_comp _ _ _)

namespace AmbientSubcategory

/-- `B_alg`: the `F`-subalgebra of `B` generated by the periods of the `B`-admissible objects
of the chosen `Rep(G)` (Fontaine: the periods of all `B`-admissible representations).
See more: Fontaine, Représentations p-adiques semi-stables, §1.7.6, unnumbered, p. 133.
Catalogue: nt-con-the-global-torsor-t-b-spec-b-alg-of-isomorphisms-of-fiber-fu. -/
def admissiblePeriodAlgebra (R : AmbientSubcategory E G) : Subalgebra 𝔽 B :=
  Algebra.adjoin 𝔽 {b | ∃ W : FDRep E G, R.property W ∧ FDRep.admissible B W ∧ b ∈ periods B W.ρ}

/-- The global torsor `T_B = Spec B_alg`, an affine scheme over `Spec F`.
See more: Fontaine, Représentations p-adiques semi-stables, §1.7.6, unnumbered, p. 133.
Catalogue: nt-con-the-global-torsor-t-b-spec-b-alg-of-isomorphisms-of-fiber-fu. -/
noncomputable def admissiblePeriodTorsor (R : AmbientSubcategory E G) :
    Over (Spec (CommRingCat.of 𝔽)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap 𝔽 (R.admissiblePeriodAlgebra B))))

/-- The right action of `g ∈ G` on `T_B = Spec B_alg`, `Spec` of the restriction of `b ↦ g • b` to
`B_alg` (an `F`-algebra map, as `G` fixes `F`; `B_alg` is `G`-stable since `g • d(w) = d(ρ(g) w)`):
on points `x : B_alg → R`, `x · g = x ∘ g`, so `act (g * h) = act g ≫ act h`.
See more: Fontaine, Représentations p-adiques semi-stables, §1.7.6, unnumbered, p. 133.
Catalogue: nt-con-the-global-torsor-t-b-spec-b-alg-of-isomorphisms-of-fiber-fu. -/
noncomputable def admissiblePeriodTorsorAct (R : AmbientSubcategory E G) (g : G) :
    R.admissiblePeriodTorsor B ⟶ R.admissiblePeriodTorsor B :=
  let φ : B →ₐ[𝔽] B := { MulSemiringAction.toRingHom G B g with commutes' := fun c => c.2 g }
  have hle : R.admissiblePeriodAlgebra B ≤ (R.admissiblePeriodAlgebra B).comap φ :=
    Algebra.adjoin_le fun _ ⟨W, hR, hW, d, w, hb⟩ =>
      Algebra.subset_adjoin ⟨W, hR, hW, d, W.ρ g w, by rw [← hb]; exact d.2 g w⟩
  let ψ := (φ.comp (R.admissiblePeriodAlgebra B).val).codRestrict (R.admissiblePeriodAlgebra B)
    fun x => hle x.2
  Over.homMk (Spec.map (CommRingCat.ofHom ψ.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext c
    exact congrArg Subtype.val (ψ.commutes c))

/-- The pro-algebraic envelope `G_B` of `G` relative to `Rep_B(G)`, by its affine algebra
`colim_V O(G_V)` over the `B`-admissible `V` in `Rep(G)`, the union of the images of the `O(G_V)`
in the functions `G → E`; a subalgebra of `O(G_alg)`, so `G_B` is a quotient of `G_alg`.
See more: Fontaine, Représentations p-adiques semi-stables, §1.7.6, unnumbered, p. 132.
Catalogue: nt-def-pro-algebraic-envelope-g-b-relative-to-the-b-admissible-repr. -/
noncomputable def admissibleCoordinateRing (R : AmbientSubcategory E G) : Subalgebra E (G → E) :=
  ⨆ V : {V : FDRep E G // R.property V ∧ FDRep.admissible B V}, (coefficientMap V.1).range

end AmbientSubcategory

end FDRep
