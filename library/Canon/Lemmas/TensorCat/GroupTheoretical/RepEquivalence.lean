/-
The central objects of Vec_G^ω of degree 1 are the representations of G.
-/
import Canon.Lemmas.TensorCat.GroupTheoretical.CenterOfRep
import Mathlib.RepresentationTheory.FDRep
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The degree-one part of the centre of `Vec_G^ω` is `Rep(G)`

For a group `G` and an isomorphism `e : G' ≃* G`, the functor `centerRepFunctor e` sends a
central object of degree `1` to the row vectors on its basis, on which `g : G'` multiplies by
the normalised matrix at `(e g)⁻¹`. It is a linear braided equivalence to the
finite-dimensional representations of `G'` with the flip.
-/

universe u v v'

open CategoryTheory MonoidalCategory groupCohomology TensorProduct

namespace TensorCat

namespace VecG

open DrinfeldCenter

variable {k : Type u} [Field k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}
  {G' : Type v'} [Group G'] (e : G' ≃* G)

/-- The linear map of a morphism of representations. -/
abbrev fdRepLin' {V W : FDRep k G'} (f : V ⟶ W) : V →ₗ[k] W := f.hom.hom.hom

/-- A morphism of representations is determined by its linear map. -/
theorem fdRepLin_injective' {V W : FDRep k G'} :
    Function.Injective (fdRepLin' : (V ⟶ W) → (V →ₗ[k] W)) := fun _ _ h =>
  Action.Hom.ext (InducedCategory.hom_ext (ModuleCat.hom_ext h))

/-- A morphism of representations from a linear map that commutes with the actions. -/
def fdRepHomOfLinearMap {V W : FDRep k G'} (f : V →ₗ[k] W)
    (h : ∀ g x, f (V.ρ g x) = W.ρ g (f x)) : V ⟶ W where
  hom := InducedCategory.homMk (ModuleCat.ofHom f)
  comm g := InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext (h g)))

/-- An isomorphism of representations from a linear equivalence that commutes with the
actions. -/
noncomputable def fdRepIsoOfLinearEquiv {V W : FDRep k G'} (f : V ≃ₗ[k] W)
    (h : ∀ g x, f (V.ρ g x) = W.ρ g (f x)) : V ≅ W where
  hom := fdRepHomOfLinearMap f.toLinearMap h
  inv := fdRepHomOfLinearMap f.symm.toLinearMap fun g x => f.injective (by
    rw [h]
    simp)
  hom_inv_id := by
    ext x
    exact f.symm_apply_apply x
  inv_hom_id := by
    ext x
    exact f.apply_symm_apply x

/-- A row vector times a monomial morphism. -/
theorem vecMul_mat_mono {X Y : VecG k ω} (σ : X.ι ≃ Y.ι) (hσ : Obj.DegPreserving X Y σ)
    (s : X.ι → k) (v : X.ι → k) (j : Y.ι) :
    Matrix.vecMul v (mat (mono σ hσ s)) j = v (σ.symm j) * s (σ.symm j) := by
  change ∑ a, v a * mat (mono σ hσ s) a j = _
  rw [Finset.sum_eq_single (σ.symm j)]
  · simp [mat_mono_apply]
  · intro a _ ha
    have : σ a ≠ j := fun h => ha (by rw [← h, Equiv.symm_apply_apply])
    simp [mat_mono_apply, this]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The representation of `G'` on the row vectors of a central object of degree `1`. -/
noncomputable def centerRepresentation (X : (centerDegreeOne k ω).FullSubcategory) :
    Representation k G' (centerι X.obj → k) where
  toFun g := Matrix.vecMulLinear (centerNormMat X.obj (e g)⁻¹)
  map_one' := by
    refine LinearMap.ext fun v => ?_
    change Matrix.vecMul v (centerNormMat X.obj (e 1)⁻¹) = v
    rw [map_one, inv_one, centerNormMat_one X.property, Matrix.vecMul_one]
  map_mul' g h := by
    refine LinearMap.ext fun v => ?_
    change Matrix.vecMul v _ = Matrix.vecMul (Matrix.vecMul v _) _
    rw [Matrix.vecMul_vecMul, map_mul, mul_inv_rev, centerNormMat_mul X.property]

/-- The functor from the central objects of degree `1` to the representations of `G'`. -/
noncomputable def centerRepFunctor :
    (centerDegreeOne k ω).FullSubcategory ⥤ FDRep k G' where
  obj X := FDRep.of (centerRepresentation e X)
  map {X Y} f := fdRepHomOfLinearMap
    (Matrix.vecMulLinear (mat ((forget (VecG k ω)).map f.hom)) :
      (centerι X.obj → k) →ₗ[k] (centerι Y.obj → k)) fun g v => by
      change Matrix.vecMul (Matrix.vecMul v _) _ = Matrix.vecMul (Matrix.vecMul v _) _
      rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
      exact congrArg (Matrix.vecMul v) (mat_mul_centerNormMat f.hom (e g)⁻¹).symm
  map_id X := by
    refine fdRepLin_injective' (LinearMap.ext fun v => ?_)
    exact congrArg (Matrix.vecMul v)
      ((congrArg mat ((forget (VecG k ω)).map_id X.obj)).trans (mat_id _))
      |>.trans (Matrix.vecMul_one v)
  map_comp {X Y Z} f g := by
    refine fdRepLin_injective' (LinearMap.ext fun v => ?_)
    exact (congrArg (Matrix.vecMul v)
      ((congrArg mat ((forget (VecG k ω)).map_comp f.hom g.hom)).trans (mat_comp _ _))).trans
      (Matrix.vecMul_vecMul v _ _).symm

/-- The functor is additive. -/
instance centerRepFunctor_additive : (centerRepFunctor (k := k) (ω := ω) e).Additive where
  map_add {X Y f g} := by
    refine fdRepLin_injective' (LinearMap.ext fun v => ?_)
    exact (congrArg (Matrix.vecMul v) ((congrArg mat (forget_map_add f.hom g.hom)).trans
      (mat_add _ _))).trans (Matrix.vecMul_add _ _ v)

/-- The functor is `k`-linear. -/
instance centerRepFunctor_linear : (centerRepFunctor (k := k) (ω := ω) e).Linear k where
  map_smul {X Y} f r := by
    refine fdRepLin_injective' (LinearMap.ext fun v => ?_)
    exact (congrArg (Matrix.vecMul v) ((congrArg mat (forget_map_smul k r f.hom)).trans
      (mat_smul _ _))).trans (Matrix.vecMul_smul v _ _)

/-- The functor is faithful. -/
instance centerRepFunctor_faithful : (centerRepFunctor (k := k) (ω := ω) e).Faithful where
  map_injective {X Y f g} h := by
    refine ObjectProperty.hom_ext _ (DrinfeldCenter.hom_ext (hom_ext fun i j => ?_))
    have := congrFun (congrArg (fun l : (centerι X.obj → k) →ₗ[k] (centerι Y.obj → k) =>
      l (Pi.single i 1)) (congrArg fdRepLin' h)) j
    change Matrix.vecMul (Pi.single i 1) _ j = Matrix.vecMul (Pi.single i 1) _ j at this
    simpa [Matrix.single_one_vecMul] using this

/-- A linear map commuting with the representations is a morphism of the centre. -/
theorem centerRep_comm (X Y : (centerDegreeOne k ω).FullSubcategory)
    (F : Matrix (centerι X.obj) (centerι Y.obj) k)
    (hF : ∀ g, F * centerNormMat Y.obj g = centerNormMat X.obj g * F) (g : G) :
    F * centerLineMat Y.obj g = centerLineMat X.obj g * F := by
  have h := hF g
  simp only [centerNormMat, Matrix.mul_smul, Matrix.smul_mul] at h
  exact smul_right_injective _ (Units.ne_zero (lineNorm ω g)) h

/-- The functor is full. -/
instance centerRepFunctor_full : (centerRepFunctor (k := k) (ω := ω) e).Full where
  map_surjective {X Y} φ := by
    classical
    let L : (centerι X.obj → k) →ₗ[k] (centerι Y.obj → k) := φ.hom.hom.hom
    let F : Matrix (centerι X.obj) (centerι Y.obj) k := Matrix.of fun i j => L (Pi.single i 1) j
    have hL : Matrix.vecMulLinear F = L := by
      refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
      ext j
      simp [F]
    have hcomm : ∀ g, F * centerNormMat Y.obj g = centerNormMat X.obj g * F := by
      intro g
      have h : ∀ v : centerι X.obj → k,
          L (Matrix.vecMul v (centerNormMat X.obj (e (e.symm g⁻¹))⁻¹)) =
            Matrix.vecMul (L v) (centerNormMat Y.obj (e (e.symm g⁻¹))⁻¹) := fun v =>
        LinearMap.congr_fun (congrArg (fun t => ModuleCat.Hom.hom (InducedCategory.Hom.hom t))
          (φ.comm (e.symm g⁻¹))) v
      refine Matrix.ext_iff_vecMul.mpr fun v => ?_
      have h' := h v
      simp only [MulEquiv.apply_symm_apply, inv_inv, ← hL, Matrix.vecMulLinear_apply,
        Matrix.vecMul_vecMul] at h'
      exact h'.symm
    let f : (forget (VecG k ω)).obj X.obj ⟶ (forget (VecG k ω)).obj Y.obj :=
      ofMat F fun i j h => absurd ((X.property i).trans (Y.property j).symm) h
    refine ⟨ObjectProperty.homMk (DrinfeldCenter.homMk f fun U => hom_ext fun p q => ?_), ?_⟩
    · obtain ⟨i, u⟩ := p
      obtain ⟨u', j⟩ := q
      refine (mat_comp_tensor_apply _ _ _ _ _ _).trans ?_
      refine Eq.trans ?_ (mat_comp_tensor_apply _ _ _ _ _ _).symm
      have hh := congrFun (congrFun (centerRep_comm X Y F hcomm (U.deg u)) i) j
      simp only [Matrix.mul_apply] at hh
      simp only [mat_whiskerLeft_apply, mat_whiskerRight_apply, mat_halfBraiding]
      by_cases hu : u = u'
      · subst hu
        simp only [if_true, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ]
        rw [Fintype.sum_eq_single u (fun x hx => by simp [hx])]
        simp only [if_true]
        exact hh
      · simp [hu]
    · ext v
      exact LinearMap.congr_fun hL v

/-- Every representation is the value of the functor. -/
instance centerRepFunctor_essSurj : (centerRepFunctor (k := k) (ω := ω) e).EssSurj where
  mem_essImage V := by
    classical
    let b := Module.finBasis k V
    let N : G →* Matrix (Fin (Module.finrank k V)) (Fin (Module.finrank k V)) k :=
      { toFun := fun g => (LinearMap.toMatrix b b (V.ρ (e.symm g⁻¹))).transpose
        map_one' := by simp [Module.End.one_eq_id]
        map_mul' := fun g h => by
          rw [mul_inv_rev, map_mul, map_mul, Module.End.mul_eq_comp, LinearMap.toMatrix_comp b b b,
            Matrix.transpose_mul] }
    refine ⟨⟨centerOfMat N, centerDegreeOne_centerOfMat N⟩,
      ⟨(fdRepIsoOfLinearEquiv b.equivFun (fun g x => ?_)).symm⟩⟩
    change b.equivFun (V.ρ g x) =
      Matrix.vecMul (b.equivFun x) (centerNormMat (centerOfMat (ω := ω) N) (e g)⁻¹)
    rw [centerNormMat_centerOfMat]
    simp only [N, MonoidHom.coe_mk, OneHom.coe_mk, inv_inv, MulEquiv.symm_apply_apply]
    exact ((Matrix.vecMul_transpose _ _).trans (LinearMap.toMatrix_mulVec_repr b b _ x)).symm

/-- The functor is an equivalence of categories. -/
instance centerRepFunctor_isEquivalence : (centerRepFunctor (k := k) (ω := ω) e).IsEquivalence
    where

/-- The row vectors of a tensor product of bases. -/
noncomputable def rowTensorEquiv (k : Type u) [Field k] (ι κ : Type) [Fintype ι] [Fintype κ] :
    (ι → k) ⊗[k] (κ → k) ≃ₗ[k] (ι × κ → k) :=
  (Module.Basis.tensorProduct (R := k) (S := k) (M := ι → k) (N := κ → k)
    (Pi.basisFun k ι) (Pi.basisFun k κ)).equivFun

/-- The row vector of a pure tensor. -/
theorem rowTensorEquiv_tmul {ι κ : Type} [Fintype ι] [Fintype κ] (v : ι → k) (w : κ → k)
    (p : ι × κ) : rowTensorEquiv k ι κ (v ⊗ₜ w) p = v p.1 * w p.2 := by
  obtain ⟨i, j⟩ := p
  simp [rowTensorEquiv, Module.Basis.tensorProduct_repr_tmul_apply, mul_comm]

/-- A row vector of a pure tensor times a Kronecker product. -/
theorem vecMul_rowTensor {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] (v : ι → k) (w : κ → k)
    (A : Matrix ι ι' k) (B : Matrix κ κ' k) (M : Matrix (ι × κ) (ι' × κ') k)
    (hM : ∀ a b c d, M (a, b) (c, d) = A a c * B b d) (p : ι' × κ') :
    Matrix.vecMul (rowTensorEquiv k ι κ (v ⊗ₜ w)) M p =
      Matrix.vecMul v A p.1 * Matrix.vecMul w B p.2 := by
  obtain ⟨c, d⟩ := p
  change ∑ q : ι × κ, rowTensorEquiv k ι κ (v ⊗ₜ w) q * M q (c, d) =
    (∑ a, v a * A a c) * ∑ b, w b * B b d
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [rowTensorEquiv_tmul, hM]
  ring

/-- The scalar at `(1, 1, 1)` as an element of `k`. -/
theorem coe_map_one_one_one : ((ω.1 (1 : G) 1 1 : kˣ) : k) = 1 := by
  rw [IsMulCocycle₃B.map_one_one_one (mem_mulCocycles₃.mp ω.2), Units.val_one]

/-- The comparison of tensor products, as an isomorphism of representations. -/
noncomputable def centerRepμIso (X Y : (centerDegreeOne k ω).FullSubcategory) :
    (centerRepFunctor e).obj X ⊗ (centerRepFunctor e).obj Y ≅
      (centerRepFunctor e).obj (X ⊗ Y) :=
  fdRepIsoOfLinearEquiv (rowTensorEquiv k (centerι X.obj) (centerι Y.obj)) fun g =>
    LinearMap.congr_fun
      (f := (rowTensorEquiv k (centerι X.obj) (centerι Y.obj)).toLinearMap ∘ₗ
        TensorProduct.map (centerRepresentation e X g) (centerRepresentation e Y g))
      (g := centerRepresentation e (X ⊗ Y) g ∘ₗ
        (rowTensorEquiv k (centerι X.obj) (centerι Y.obj)).toLinearMap)
      (TensorProduct.ext' fun v w => funext fun p =>
        (rowTensorEquiv_tmul _ _ p).trans
          (vecMul_rowTensor v w (centerNormMat X.obj (e g)⁻¹) (centerNormMat Y.obj (e g)⁻¹)
            (centerNormMat (X.obj ⊗ Y.obj) (e g)⁻¹)
            (fun a b c d => centerNormMat_tensor X.property Y.property _ a b c d) p).symm)

/-- The comparison of units, as an isomorphism of representations. -/
noncomputable def centerRepεIso :
    𝟙_ (FDRep k G') ≅
      (centerRepFunctor e).obj (𝟙_ (centerDegreeOne k ω).FullSubcategory) :=
  fdRepIsoOfLinearEquiv (LinearEquiv.funUnique PUnit.{1} k k).symm fun g x => by
    funext u
    change x = Matrix.vecMul (fun _ => x)
      (centerNormMat (𝟙_ (DrinfeldCenter (VecG k ω))) (e g)⁻¹) u
    have h : centerNormMat (𝟙_ (DrinfeldCenter (VecG k ω))) (e g)⁻¹ = 1 := by
      refine Matrix.ext fun a b => ?_
      rw [centerNormMat, Matrix.smul_apply, smul_eq_mul]
      refine (congrArg (_ * ·) (congrArg (fun t => mat t (a, PUnit.unit) (PUnit.unit, b))
        (congrArg Iso.hom (halfBraiding_unit (single k ω (e g)⁻¹))))).trans ?_
      refine (congrArg (_ * ·) (mat_leftUnitor_hom_comp _ _ _ _)).trans ?_
      obtain ⟨⟩ := a
      obtain ⟨⟩ := b
      refine Eq.trans ?_ (Matrix.one_apply_eq _).symm
      refine (congrArg (_ * ·) (congrArg (_ * ·) (mat_rightUnitor_inv _ _ _))).trans ?_
      refine (congrArg (_ * ·) (congrArg (_ * ·) (if_pos rfl))).trans ?_
      change ((ω.1 1 1 (e g)⁻¹ * ω.1 (e g)⁻¹ 1 1 : kˣ) : k) *
        ((((ω.1 1 1 (e g)⁻¹)⁻¹ : kˣ) : k) * (((ω.1 (e g)⁻¹ 1 1)⁻¹ : kˣ) : k)) = 1
      rw [← Units.val_mul, ← Units.val_mul, mul_mul_mul_comm, mul_inv_cancel, mul_inv_cancel,
        mul_one, Units.val_one]
    rw [h, Matrix.vecMul_one]

/-- The functor is monoidal. -/
noncomputable def centerRepFunctorCore : (centerRepFunctor (k := k) (ω := ω) e).CoreMonoidal where
  εIso := centerRepεIso e
  μIso := centerRepμIso e
  μIso_hom_natural_left {X Y} f Z := by
    apply fdRepLin_injective'
    refine TensorProduct.ext' fun v w => funext fun p => ?_
    change rowTensorEquiv k _ _ (Matrix.vecMul v (mat ((forget (VecG k ω)).map f.hom)) ⊗ₜ w) p =
      Matrix.vecMul (rowTensorEquiv k _ _ (v ⊗ₜ w))
        (mat ((forget (VecG k ω)).map (f.hom ▷ Z.obj))) p
    refine (rowTensorEquiv_tmul _ _ p).trans ?_
    refine Eq.trans ?_ (vecMul_rowTensor v w (mat ((forget (VecG k ω)).map f.hom))
      (1 : Matrix (centerι Z.obj) (centerι Z.obj) k) _
      (fun a b c d => (mat_whiskerRight_apply ((forget (VecG k ω)).map f.hom) _ a c b d).trans
        (congrArg (_ * ·) (Matrix.one_apply (i := b) (j := d)).symm)) p).symm
    exact congrArg (_ * ·) (congrFun (Matrix.vecMul_one w) p.2).symm
  μIso_hom_natural_right {X Y} Z f := by
    apply fdRepLin_injective'
    refine TensorProduct.ext' fun v w => funext fun p => ?_
    change rowTensorEquiv k _ _ (v ⊗ₜ Matrix.vecMul w (mat ((forget (VecG k ω)).map f.hom))) p =
      Matrix.vecMul (rowTensorEquiv k _ _ (v ⊗ₜ w))
        (mat ((forget (VecG k ω)).map (Z.obj ◁ f.hom))) p
    refine (rowTensorEquiv_tmul _ _ p).trans ?_
    refine Eq.trans ?_ (vecMul_rowTensor v w (1 : Matrix (centerι Z.obj) (centerι Z.obj) k)
      (mat ((forget (VecG k ω)).map f.hom)) _
      (fun a b c d => (mat_whiskerLeft_apply _ ((forget (VecG k ω)).map f.hom) a c b d).trans
        (congrArg (· * _) (Matrix.one_apply (i := a) (j := c)).symm)) p).symm
    exact congrArg (· * _) (congrFun (Matrix.vecMul_one v) p.1).symm
  associativity X Y Z := by
    apply fdRepLin_injective'
    refine TensorProduct.ext_threefold fun u v w => funext fun p => ?_
    obtain ⟨a, b, c⟩ := p
    change Matrix.vecMul (rowTensorEquiv k _ _ (rowTensorEquiv k _ _ (u ⊗ₜ v) ⊗ₜ w))
        (mat (α_ ((forget (VecG k ω)).obj X.obj) ((forget (VecG k ω)).obj Y.obj)
          ((forget (VecG k ω)).obj Z.obj)).hom) (a, (b, c)) =
      rowTensorEquiv k (centerι X.obj) (centerι Y.obj × centerι Z.obj)
        (u ⊗ₜ rowTensorEquiv k _ _ (v ⊗ₜ w)) (a, (b, c))
    rw [associator_hom_eq]
    refine (vecMul_mat_mono
      (X := (((forget (VecG k ω)).obj X.obj ⊗ (forget (VecG k ω)).obj Y.obj) ⊗
        (forget (VecG k ω)).obj Z.obj))
      (Y := ((forget (VecG k ω)).obj X.obj ⊗ (forget (VecG k ω)).obj Y.obj ⊗
        (forget (VecG k ω)).obj Z.obj)) _ _ _ _ _).trans ?_
    change rowTensorEquiv k _ _ (rowTensorEquiv k _ _ (u ⊗ₜ v) ⊗ₜ w) ((a, b), c) *
      ((ω.1 (centerDeg X.obj a) (centerDeg Y.obj b) (centerDeg Z.obj c) : kˣ) : k) = _
    have hω : ((ω.1 (centerDeg X.obj a) (centerDeg Y.obj b) (centerDeg Z.obj c) : kˣ) : k) =
        1 := by
      rw [show centerDeg X.obj a = 1 from X.property a, show centerDeg Y.obj b = 1 from
        Y.property b, show centerDeg Z.obj c = 1 from Z.property c, coe_map_one_one_one]
    refine (congrArg₂ (· * ·) ((rowTensorEquiv_tmul _ _ ((a, b), c)).trans
      (congrArg (· * _) (rowTensorEquiv_tmul u v (a, b)))) hω).trans ?_
    refine Eq.trans ?_ (rowTensorEquiv_tmul _ _ (a, (b, c))).symm
    refine Eq.trans ?_ (congrArg (_ * ·) (rowTensorEquiv_tmul v w (b, c))).symm
    exact (mul_one _).trans (mul_assoc _ _ _)
  left_unitality X := by
    apply fdRepLin_injective'
    refine TensorProduct.ext' fun r v => funext fun i => ?_
    change (r • v) i = Matrix.vecMul
      (rowTensorEquiv k PUnit (centerι X.obj) ((fun _ => r) ⊗ₜ v))
      (mat (λ_ ((forget (VecG k ω)).obj X.obj)).hom) i
    rw [leftUnitor_hom_eq]
    refine Eq.trans ?_ (vecMul_mat_mono (X := 𝟙_ (VecG k ω) ⊗ (forget (VecG k ω)).obj X.obj)
      (Y := (forget (VecG k ω)).obj X.obj) _ _ _ _ _).symm
    change r * v i = rowTensorEquiv k PUnit (centerι X.obj) ((fun _ => r) ⊗ₜ v)
      (PUnit.unit, i) * (((ω.1 1 1 (centerDeg X.obj i))⁻¹ : kˣ) : k)
    have hω : (((ω.1 1 1 (centerDeg X.obj i))⁻¹ : kˣ) : k) = 1 := by
      rw [show centerDeg X.obj i = 1 from X.property i,
        IsMulCocycle₃B.map_one_one_one (mem_mulCocycles₃.mp ω.2), inv_one, Units.val_one]
    exact ((congrArg₂ (· * ·) (rowTensorEquiv_tmul (fun _ : PUnit.{1} => r) v (PUnit.unit, i))
      hω).trans (mul_one _)).symm
  right_unitality X := by
    apply fdRepLin_injective'
    refine TensorProduct.ext' fun v r => funext fun i => ?_
    change (r • v) i = Matrix.vecMul
      (rowTensorEquiv k (centerι X.obj) PUnit (v ⊗ₜ fun _ => r))
      (mat (ρ_ ((forget (VecG k ω)).obj X.obj)).hom) i
    rw [rightUnitor_hom_eq]
    refine Eq.trans ?_ (vecMul_mat_mono (X := (forget (VecG k ω)).obj X.obj ⊗ 𝟙_ (VecG k ω))
      (Y := (forget (VecG k ω)).obj X.obj) _ _ _ _ _).symm
    change r * v i = rowTensorEquiv k (centerι X.obj) PUnit (v ⊗ₜ fun _ => r)
      (i, PUnit.unit) * ((ω.1 (centerDeg X.obj i) 1 1 : kˣ) : k)
    have hω : ((ω.1 (centerDeg X.obj i) 1 1 : kˣ) : k) = 1 := by
      rw [show centerDeg X.obj i = 1 from X.property i, coe_map_one_one_one]
    exact ((congrArg₂ (· * ·) (rowTensorEquiv_tmul v (fun _ : PUnit.{1} => r) (i, PUnit.unit))
      hω).trans ((mul_one _).trans (mul_comm _ _))).symm

/-- The monoidal structure of the functor. -/
noncomputable instance centerRepFunctor_monoidal :
    (centerRepFunctor (k := k) (ω := ω) e).Monoidal :=
  (centerRepFunctorCore e).toMonoidal

/-- The braiding of two central objects of degree `1` is the exchange of basis vectors. -/
theorem mat_braiding_degreeOne {X Y : DrinfeldCenter (VecG k ω)} (hX : centerDegreeOne k ω X)
    (hY : centerDegreeOne k ω Y) (i : centerι X) (y y' : centerι Y) (j : centerι X) :
    mat ((forget (VecG k ω)).map (β_ X Y).hom) (i, y) (y', j) =
      if y = y' then (if i = j then 1 else 0) else 0 := by
  classical
  rw [forget_map_braiding_hom]
  refine (mat_halfBraiding X _ i y y' j).trans ?_
  change (if y = y' then centerLineMat X (centerDeg Y y) i j else 0) = _
  rw [hY, centerLineMat_one hX, Matrix.one_apply]

/-- Row vectors times the braiding of two central objects of degree `1`. -/
theorem mat_braiding_sum {X Y : DrinfeldCenter (VecG k ω)} (hX : centerDegreeOne k ω X)
    (hY : centerDegreeOne k ω Y) (z : centerι X × centerι Y → k) (b : centerι Y)
    (a : centerι X) :
    Matrix.vecMul z (mat ((forget (VecG k ω)).map (β_ X Y).hom)) (b, a) = z (a, b) := by
  change ∑ q : centerι X × centerι Y,
    z q * mat ((forget (VecG k ω)).map (β_ X Y).hom) q (b, a) = _
  rw [Fintype.sum_eq_single (a, b)]
  · refine (congrArg (_ * ·) (mat_braiding_degreeOne hX hY a b b a)).trans ?_
    simp
  · rintro ⟨i, y⟩ hq
    refine (congrArg (_ * ·) (mat_braiding_degreeOne hX hY i y b a)).trans ?_
    by_cases hy : y = b
    · have hi : i ≠ a := fun hi => hq (by rw [hi, hy])
      simp [hy, hi]
    · simp [hy]

/-- The functor is braided. -/
noncomputable instance centerRepFunctor_braided :
    (centerRepFunctor (k := k) (ω := ω) e).Braided where
  braided X Y := by
    apply fdRepLin_injective'
    refine TensorProduct.ext' fun v w => funext fun p => ?_
    obtain ⟨b, a⟩ := p
    change Matrix.vecMul (rowTensorEquiv k _ _ (v ⊗ₜ w))
        (mat ((forget (VecG k ω)).map (β_ X.obj Y.obj).hom)) (b, a) =
      rowTensorEquiv k (centerι Y.obj) (centerι X.obj) (w ⊗ₜ v) (b, a)
    refine (mat_braiding_sum X.property Y.property _ b a).trans ?_
    exact ((rowTensorEquiv_tmul v w (a, b)).trans (mul_comm _ _)).trans
      (rowTensorEquiv_tmul w v (b, a)).symm

end VecG

end TensorCat
