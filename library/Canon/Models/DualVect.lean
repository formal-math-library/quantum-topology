import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Data.Complex.Basic

namespace Canon.Models.DualVect

open CategoryTheory

/-- The category `FVect` of finite-dimensional complex vector spaces. -/
abbrev FVect : Type 1 := FGModuleCat.{0} ℂ

/-- The duality functor `V ↦ V*`, `f ↦ f*`. -/
noncomputable def dualF : FVect ⥤ FVectᵒᵖ where
  obj V := Opposite.op (FGModuleCat.of ℂ (Module.Dual ℂ V))
  map f := Quiver.Hom.op
    (ObjectProperty.homMk (ModuleCat.ofHom (Module.Dual.transpose (R := ℂ) f.hom.hom)))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The canonical isomorphism `V ≅ V**` of a finite-dimensional vector space. -/
noncomputable def evalIso (V : FVect) : V ≅ (dualF.obj (dualF.obj V).unop).unop where
  hom := ObjectProperty.homMk (ModuleCat.ofHom (Module.evalEquiv ℂ V).toLinearMap)
  inv := ObjectProperty.homMk (ModuleCat.ofHom (Module.evalEquiv ℂ V).symm.toLinearMap)
  hom_inv_id := by ext v; exact (Module.evalEquiv ℂ V).symm_apply_apply v
  inv_hom_id := by ext v; exact (Module.evalEquiv ℂ V).apply_symm_apply v

/-- The natural isomorphism `𝟭 ≅ dualF ⋙ dualF.leftOp`, `v ↦ (φ ↦ φ v)`. -/
noncomputable def dualEta : 𝟭 FVect ≅ dualF ⋙ dualF.leftOp :=
  NatIso.ofComponents evalIso (fun _ => rfl)

/-- The coherence of a twisted involution for `(dualF, dualEta)`:
`δ(η_V) ∘ η_{δV} = id_{V*}`. -/
theorem dualF_map_dualEta (V : FVect) :
    dualEta.hom.app (dualF.obj V).unop ≫ (dualF.map (dualEta.hom.app V)).unop =
      𝟙 (dualF.obj V).unop := rfl

/-- Multiplication by a nonzero scalar `λ`, an automorphism of a finite-dimensional space. -/
noncomputable def smulFV (l : ℂ) (hl : l ≠ 0) (V : FVect) : V ≅ V where
  hom := ObjectProperty.homMk (ModuleCat.ofHom (l • LinearMap.id))
  inv := ObjectProperty.homMk (ModuleCat.ofHom (l⁻¹ • LinearMap.id))
  hom_inv_id := by ext v; simp [smul_smul, inv_mul_cancel₀ hl]
  inv_hom_id := by ext v; simp [smul_smul, mul_inv_cancel₀ hl]

/-- `λ` times the canonical isomorphism, a natural isomorphism `𝟭 ≅ dualF ⋙ dualF.leftOp`,
`v ↦ (φ ↦ λ · φ v)`. -/
noncomputable def scalDualEta (l : ℂ) (hl : l ≠ 0) : 𝟭 FVect ≅ dualF ⋙ dualF.leftOp :=
  NatIso.ofComponents (fun V => smulFV l hl V ≪≫ evalIso V)
    (fun {_ W} f => FGModuleCat.hom_ext (LinearMap.ext fun v =>
      LinearMap.ext fun (φ : Module.Dual ℂ W) =>
        (congrArg φ (LinearMap.map_smul f.hom.hom l v)).symm))

/-- The composite `δη ∘ η_δ` for `(dualF, λ · dualEta)` sends `φ` to `v ↦ (λ • φ) (λ • v)`. -/
theorem scalDualEta_comp_apply (l : ℂ) (hl : l ≠ 0) (V : FVect) (φ : Module.Dual ℂ V) (v : V) :
    (show Module.Dual ℂ V from ((scalDualEta l hl).hom.app (dualF.obj V).unop ≫
        (dualF.map ((scalDualEta l hl).hom.app V)).unop).hom.hom φ) v = (l • φ) (l • v) := rfl

/-- The coherence of a twisted involution fails for `(dualF, i · dualEta)`: `δη ∘ η_δ` is
multiplication by `i² = -1`. -/
theorem scalDualEta_I_map_ne :
    ¬ ∀ V : FVect, (scalDualEta Complex.I Complex.I_ne_zero).hom.app (dualF.obj V).unop ≫
        (dualF.map ((scalDualEta Complex.I Complex.I_ne_zero).hom.app V)).unop =
      𝟙 (dualF.obj V).unop := by
  intro h
  have h1 := congrArg (fun g => (show Module.Dual ℂ (Fin 2 → ℂ) from
    g.hom.hom (LinearMap.proj 0 : Module.Dual ℂ (Fin 2 → ℂ))) (Pi.single 0 1 : Fin 2 → ℂ))
    (h (FGModuleCat.of ℂ (Fin 2 → ℂ)))
  have h2 : (Complex.I • (LinearMap.proj 0 : Module.Dual ℂ (Fin 2 → ℂ)))
      (Complex.I • (Pi.single 0 1 : Fin 2 → ℂ)) =
      (LinearMap.proj 0 : Module.Dual ℂ (Fin 2 → ℂ)) (Pi.single 0 1 : Fin 2 → ℂ) :=
    (scalDualEta_comp_apply _ _ (FGModuleCat.of ℂ (Fin 2 → ℂ)) _ _).symm.trans h1
  norm_num at h2

/-- The space `ℂ²`. -/
noncomputable abbrev C2 : FVect := FGModuleCat.of ℂ (Fin 2 → ℂ)

/-- The hyperbolic form `v ↦ (w ↦ v₀ w₁ + v₁ w₀)` on `ℂ²`, as a linear map to the dual. -/
noncomputable def hypL : (Fin 2 → ℂ) →ₗ[ℂ] Module.Dual ℂ (Fin 2 → ℂ) :=
  LinearMap.mk₂ ℂ (fun v w => v 0 * w 1 + v 1 * w 0)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The symplectic form `v ↦ (w ↦ v₀ w₁ - v₁ w₀)` on `ℂ²`, as a linear map to the dual. -/
noncomputable def sympL : (Fin 2 → ℂ) →ₗ[ℂ] Module.Dual ℂ (Fin 2 → ℂ) :=
  LinearMap.mk₂ ℂ (fun v w => v 0 * w 1 - v 1 * w 0)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Reading a functional on `ℂ²` off its values on the standard basis. -/
theorem dual_apply_C2 (φ : Module.Dual ℂ (Fin 2 → ℂ)) (w : Fin 2 → ℂ) :
    φ w = w 0 * φ (Pi.single 0 1) + w 1 * φ (Pi.single 1 1) := by
  have hw : w = w 0 • (Pi.single 0 1 : Fin 2 → ℂ) + w 1 • (Pi.single 1 1 : Fin 2 → ℂ) := by
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply,
        Pi.single_eq_same, smul_eq_mul, mul_one, ne_eq, zero_ne_one, one_ne_zero,
        not_false_eq_true, Pi.single_eq_of_ne, mul_zero, add_zero, zero_add]
  conv_lhs => rw [hw]
  simp only [map_add, map_smul, smul_eq_mul]

/-- The inverse of `hypL`: `φ ↦ (φ e₁, φ e₀)`. -/
noncomputable def hypInv : Module.Dual ℂ (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun φ := ![φ (Pi.single 1 1), φ (Pi.single 0 1)]
  map_add' _ _ := by
    ext i
    fin_cases i <;>
      simp only [Fin.isValue, LinearMap.add_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
        Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.add_apply]
  map_smul' _ _ := by
    ext i
    fin_cases i <;>
      simp only [Fin.isValue, LinearMap.smul_apply, smul_eq_mul, Nat.succ_eq_add_one,
        Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, RingHom.id_apply, Pi.smul_apply]

/-- The inverse of `sympL`: `φ ↦ (φ e₁, -φ e₀)`. -/
noncomputable def sympInv : Module.Dual ℂ (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun φ := ![φ (Pi.single 1 1), -φ (Pi.single 0 1)]
  map_add' _ _ := by
    ext i
    fin_cases i <;>
      simp only [Fin.isValue, LinearMap.add_apply, neg_add_rev, Nat.succ_eq_add_one,
        Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.add_apply]
    ring
  map_smul' _ _ := by
    ext i
    fin_cases i <;>
      simp only [Fin.isValue, LinearMap.smul_apply, smul_eq_mul, Nat.succ_eq_add_one,
        Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, RingHom.id_apply, Pi.smul_apply, mul_neg]

/-- The hyperbolic form as an isomorphism `ℂ² ≅ (ℂ²)*`. -/
noncomputable def hypIso : C2 ≅ (dualF.obj C2).unop where
  hom := ObjectProperty.homMk (ModuleCat.ofHom hypL)
  inv := ObjectProperty.homMk (ModuleCat.ofHom hypInv)
  hom_inv_id := FGModuleCat.hom_ext (LinearMap.ext fun v => funext fun i => by
    change hypInv (hypL v) i = v i
    fin_cases i <;> simp [hypL, hypInv])
  inv_hom_id := FGModuleCat.hom_ext (LinearMap.ext fun (φ : Module.Dual ℂ (Fin 2 → ℂ)) =>
    LinearMap.ext fun w => by
    change (hypL (hypInv φ)) w = φ w
    rw [dual_apply_C2 φ w]
    simp [hypL, hypInv]
    ring)

/-- The symplectic form as an isomorphism `ℂ² ≅ (ℂ²)*`. -/
noncomputable def sympIso : C2 ≅ (dualF.obj C2).unop where
  hom := ObjectProperty.homMk (ModuleCat.ofHom sympL)
  inv := ObjectProperty.homMk (ModuleCat.ofHom sympInv)
  hom_inv_id := FGModuleCat.hom_ext (LinearMap.ext fun v => funext fun i => by
    change sympInv (sympL v) i = v i
    fin_cases i <;> simp [sympL, sympInv])
  inv_hom_id := FGModuleCat.hom_ext (LinearMap.ext fun (φ : Module.Dual ℂ (Fin 2 → ℂ)) =>
    LinearMap.ext fun w => by
    change (sympL (sympInv φ)) w = φ w
    rw [dual_apply_C2 φ w]
    simp [sympL, sympInv]
    ring)

/-- A morphism `ℂ² ⟶ (ℂ²)*` read as a bilinear form. -/
noncomputable def formOf (g : C2 ⟶ (dualF.obj C2).unop) :
    (Fin 2 → ℂ) →ₗ[ℂ] Module.Dual ℂ (Fin 2 → ℂ) := g.hom.hom

/-- Morphisms `ℂ² ⟶ (ℂ²)*` with the same bilinear form are equal. -/
theorem formOf_ext {g g' : C2 ⟶ (dualF.obj C2).unop}
    (h : ∀ v w : Fin 2 → ℂ, formOf g v w = formOf g' v w) : g = g' :=
  FGModuleCat.hom_ext (LinearMap.ext fun v => LinearMap.ext fun w => h v w)

/-- `hypIso` is the hyperbolic form. -/
theorem formOf_hypIso (v w : Fin 2 → ℂ) : formOf hypIso.hom v w = v 0 * w 1 + v 1 * w 0 := rfl

/-- `sympIso` is the symplectic form. -/
theorem formOf_sympIso (v w : Fin 2 → ℂ) : formOf sympIso.hom v w = v 0 * w 1 - v 1 * w 0 :=
  rfl

/-- The fixed point condition for `(ℂ², hyp)`: `δθ ∘ η = θ`, i.e. `hyp` is symmetric. -/
theorem hypIso_comp_map :
    dualEta.hom.app C2 ≫ (dualF.map hypIso.hom).unop = hypIso.hom :=
  formOf_ext fun v w => by
    change w 0 * v 1 + w 1 * v 0 = v 0 * w 1 + v 1 * w 0
    ring

/-- The fixed point condition fails for the symplectic form: `δθ ∘ η = -θ ≠ θ`. -/
theorem sympIso_comp_map_ne :
    dualEta.hom.app C2 ≫ (dualF.map sympIso.hom).unop ≠ sympIso.hom := by
  intro h
  have := LinearMap.congr_fun₂ (congrArg formOf h) (Pi.single 0 1) (Pi.single 1 1)
  change (Pi.single 1 1 : Fin 2 → ℂ) 0 * (Pi.single 0 1 : Fin 2 → ℂ) 1 -
      (Pi.single 1 1 : Fin 2 → ℂ) 1 * (Pi.single 0 1 : Fin 2 → ℂ) 0 =
    (Pi.single 0 1 : Fin 2 → ℂ) 0 * (Pi.single 1 1 : Fin 2 → ℂ) 1 -
      (Pi.single 0 1 : Fin 2 → ℂ) 1 * (Pi.single 1 1 : Fin 2 → ℂ) 0 at this
  norm_num at this

/-- An endomorphism of `ℂ²` read as a linear map. -/
noncomputable def endOf (g : C2 ⟶ C2) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := g.hom.hom

/-- The coordinate swap `(v₀, v₁) ↦ (v₁, v₀)` of `ℂ²`. -/
noncomputable def swapHom : C2 ⟶ C2 :=
  ObjectProperty.homMk (ModuleCat.ofHom
    (LinearMap.funLeft ℂ ℂ (Equiv.swap (0 : Fin 2) 1)))

/-- The swap moves `e₀` to `e₁`: it is not the identity. -/
theorem swapHom_ne_id : swapHom ≠ 𝟙 C2 := by
  intro h
  have := LinearMap.congr_fun (congrArg endOf h) (Pi.single 0 1)
  have h0 := congrFun this 0
  change (Pi.single 0 1 : Fin 2 → ℂ) (Equiv.swap (0 : Fin 2) 1 0) = (Pi.single 0 1 : Fin 2 → ℂ) 0
    at h0
  simp only [Fin.isValue, Equiv.swap_apply_left, ne_eq, one_ne_zero, not_false_eq_true,
    Pi.single_eq_of_ne, Pi.single_eq_same, zero_ne_one] at h0

/-- The swap preserves the hyperbolic form: `θ = f ≫ θ ≫ δf` for `f` the swap. -/
theorem hypIso_swap :
    hypIso.hom = swapHom ≫ hypIso.hom ≫ (dualF.map swapHom).unop :=
  formOf_ext fun v w => by
    change v 0 * w 1 + v 1 * w 0 = v 1 * w 0 + v 0 * w 1
    ring

/-- The scaling `v ↦ 2v` of `ℂ²`. -/
noncomputable def twoHom : C2 ⟶ C2 :=
  ObjectProperty.homMk (ModuleCat.ofHom ((2 : ℂ) • LinearMap.id))

/-- The scaling `v ↦ 2v` does not preserve the hyperbolic form. -/
theorem hypIso_two_ne :
    hypIso.hom ≠ twoHom ≫ hypIso.hom ≫ (dualF.map twoHom).unop := by
  intro h
  have := LinearMap.congr_fun₂ (congrArg formOf h) (Pi.single 0 1) (Pi.single 1 1)
  change (Pi.single 0 1 : Fin 2 → ℂ) 0 * (Pi.single 1 1 : Fin 2 → ℂ) 1 +
      (Pi.single 0 1 : Fin 2 → ℂ) 1 * (Pi.single 1 1 : Fin 2 → ℂ) 0 =
    ((2 : ℂ) • (Pi.single 0 1 : Fin 2 → ℂ)) 0 * ((2 : ℂ) • (Pi.single 1 1 : Fin 2 → ℂ)) 1 +
      ((2 : ℂ) • (Pi.single 0 1 : Fin 2 → ℂ)) 1 * ((2 : ℂ) • (Pi.single 1 1 : Fin 2 → ℂ)) 0
    at this
  norm_num at this

end Canon.Models.DualVect
