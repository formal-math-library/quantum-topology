import Canon.NumberTheory.PAdicHodge.Period.Envelope

universe u

open CategoryTheory MonoidalCategory TensorProduct Representation

namespace NT.Witnesses.NumberTheory.PAdicHodge.Period.Envelope

variable (E : Type u) [Field E] (G : Type u) [Group G]

/-- The coordinate ring `O(G) = (G → E)` of a finite group, as a type of its own. -/
def RegFun : Type u := G → E

noncomputable instance : CommRing (RegFun E G) := inferInstanceAs (CommRing (G → E))

noncomputable instance : Algebra E (RegFun E G) := inferInstanceAs (Algebra E (G → E))

/-- `G` acts on `O(G)` by right translation, `(g • f)(x) = f(x g)`. -/
instance : MulSemiringAction G (RegFun E G) where
  smul g f := fun x => (show G → E from f) (x * g)
  one_smul _ := funext fun x => by simp only [HSMul.hSMul, mul_one]
  mul_smul _ _ _ := funext fun x => by simp only [HSMul.hSMul, mul_assoc]
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

instance : SMulCommClass G E (RegFun E G) where
  smul_comm _ _ _ := rfl

variable {E G}

/-- A function in `O(G)`, as a function `G → E`. -/
abbrev RegFun.app (f : RegFun E G) : G → E := f

theorem RegFun.smul_apply (g : G) (f : RegFun E G) (x : G) :
    RegFun.app (g • f) x = RegFun.app f (x * g) :=
  rfl

variable [DecidableEq G]

/-- The indicator function `δ_h ∈ O(G)`. -/
def delta (h : G) : RegFun E G := (Pi.single h 1 : G → E)

theorem smul_delta (g h : G) : g • (delta h : RegFun E G) = delta (h * g⁻¹) := by
  funext x
  change (Pi.single h 1 : G → E) (x * g) = (Pi.single (h * g⁻¹) 1 : G → E) x
  simp only [Pi.single_apply, eq_mul_inv_iff_mul_eq]

omit [Group G] in
theorem delta_mul_delta (h k : G) :
    (delta h : RegFun E G) * delta k = if h = k then delta h else 0 := by
  funext x
  change (Pi.single h 1 : G → E) x * (Pi.single k 1 : G → E) x = _
  split_ifs with hk
  · subst hk
    change _ = (Pi.single h 1 : G → E) x
    by_cases hx : x = h <;> simp [hx]
  · change _ = (0 : G → E) x
    by_cases hx : x = h
    · subst hx; simp [Ne.symm hk]
    · simp [Pi.single_apply, hx]

variable [Fintype G]

omit [Group G] in
theorem sum_delta : ∑ h, (delta h : RegFun E G) = 1 := by
  funext x
  change (∑ h, (Pi.single h 1 : G → E)) x = 1
  simp [Finset.sum_apply, Pi.single_apply]

variable {V : Type u} [AddCommGroup V] [Module E V]

/-- The trivialisation `w ↦ ∑_h δ_h ⊗ ρ(h⁻¹) w` of `B ⊗_E V`. -/
noncomputable def sec (ρ : Representation E G V) : V →ₗ[E] RegFun E G ⊗[E] V :=
  ∑ h, TensorProduct.mk E (RegFun E G) V (delta h) ∘ₗ ρ h⁻¹

theorem sec_apply (ρ : Representation E G V) (v : V) :
    sec ρ v = ∑ h, delta h ⊗ₜ ρ h⁻¹ v := by
  simp [sec, LinearMap.sum_apply]

theorem sec_mem (ρ : Representation E G V) (v : V) : sec ρ v ∈ periodModule (RegFun E G) ρ := by
  intro g
  rw [sec_apply, map_sum]
  simp only [Representation.tprod_apply, map_tmul, ofDistribMulAction_apply_apply, smul_delta]
  refine Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ fun h => ?_
  simp only [Equiv.coe_mulRight, mul_inv_rev, inv_inv, ← Module.End.mul_apply, ← map_mul]

theorem sec_map {W : Type u} [AddCommGroup W] [Module E W] {ρ : Representation E G V}
    {σ : Representation E G W} (f : V →ₗ[E] W) (hf : ∀ g v, f (ρ g v) = σ g (f v)) (v : V) :
    f.baseChange (RegFun E G) (sec ρ v) = sec σ (f v) := by
  simp only [sec_apply, map_sum, LinearMap.baseChange_tmul, hf]

theorem sec_of_trivial (ρ : Representation E G V) (hρ : ∀ g v, ρ g v = v) (v : V) :
    sec ρ v = 1 ⊗ₜ v := by
  simp only [sec_apply, hρ, ← sum_tmul, sum_delta]

theorem sec_mul {V₁ V₂ : Type u} [AddCommGroup V₁] [Module E V₁] [AddCommGroup V₂] [Module E V₂]
    (ρ₁ : Representation E G V₁) (ρ₂ : Representation E G V₂) (v₁ : V₁) (v₂ : V₂) :
    (AlgebraTensorModule.distribBaseChange E (RegFun E G) V₁ V₂).symm
      (sec ρ₁ v₁ ⊗ₜ[RegFun E G] sec ρ₂ v₂) = sec (ρ₁.tprod ρ₂) (v₁ ⊗ₜ v₂) := by
  simp only [sec_apply, sum_tmul, tmul_sum, map_sum,
    AlgebraTensorModule.distribBaseChange_symm_tmul, delta_mul_delta, ite_tmul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Representation.tprod_apply, map_tmul]

local notation "𝔽" => FixedPoints.subalgebra E (RegFun E G) G

/-- The `F`-linear extension `F ⊗_E V → D_B(V)` of the trivialisation. -/
noncomputable def secBase (ρ : Representation E G V) :
    𝔽 ⊗[E] V →ₗ[𝔽] periodModule (RegFun E G) ρ :=
  ((sec ρ).liftBaseChange 𝔽).codRestrict _ fun x => by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul c v => rw [LinearMap.liftBaseChange_tmul]; exact Submodule.smul_mem _ c (sec_mem ρ v)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy

omit [DecidableEq G] [Fintype G] in
theorem baseChange_smul {W : Type u} [AddCommGroup W] [Module E W] (f : V →ₗ[E] W) (c : 𝔽)
    (y : RegFun E G ⊗[E] V) : f.baseChange (RegFun E G) (c • y) = c • f.baseChange _ y := by
  rw [← algebraMap_smul (RegFun E G) c y, LinearMap.map_smul, algebraMap_smul]

theorem secBase_tmul (ρ : Representation E G V) (c : 𝔽) (v : V) :
    (secBase ρ (c ⊗ₜ v) : RegFun E G ⊗[E] V) = c • sec ρ v :=
  LinearMap.liftBaseChange_tmul _ _ _ _

variable (R : Type u) [CommRing R] [Algebra (FixedPoints.subalgebra E (RegFun E G) G) R]

omit [DecidableEq G] [Fintype G] in
theorem lTensor_one_tmul {P Q : Type u} [AddCommMonoid P] [Module 𝔽 P] [AddCommMonoid Q]
    [Module 𝔽 Q] (φ : P →ₗ[𝔽] Q) (p : P) : φ.lTensor R ((1 : R) ⊗ₜ p) = 1 ⊗ₜ φ p :=
  LinearMap.lTensor_tmul _ _ _ _

omit [DecidableEq G] [Fintype G] in
theorem distrib_one_tmul {P Q : Type u} [AddCommMonoid P] [Module 𝔽 P] [AddCommMonoid Q]
    [Module 𝔽 Q] (p : P) (q : Q) :
    (AlgebraTensorModule.distribBaseChange 𝔽 R P Q).symm (((1 : R) ⊗ₜ p) ⊗ₜ ((1 : R) ⊗ₜ q)) =
      1 ⊗ₜ (p ⊗ₜ q) := by
  rw [AlgebraTensorModule.distribBaseChange_symm_tmul, mul_one]

/-- The components `u_W = 1 ⊗ secBase` of the canonical point over an `F`-algebra `R`. -/
noncomputable def regApp {V : FDRep E G} (W : (ObjectProperty.tannakianClosure V).FullSubcategory) :
    𝔽 ⊗[E] W.obj →ₗ[𝔽] R ⊗[𝔽] periodModule (RegFun E G) W.obj.ρ :=
  TensorProduct.mk 𝔽 R _ 1 ∘ₗ secBase W.obj.ρ

theorem regApp_apply {V : FDRep E G} (W : (ObjectProperty.tannakianClosure V).FullSubcategory)
    (x : 𝔽 ⊗[E] W.obj) : regApp R W x = 1 ⊗ₜ secBase W.obj.ρ x :=
  rfl

theorem regApp_naturality (V : FDRep E G)
    {W W' : (ObjectProperty.tannakianClosure V).FullSubcategory} (f : W ⟶ W') (x : 𝔽 ⊗[E] W.obj) :
    regApp R W' (f.hom.hom.hom.hom.baseChange 𝔽 x) =
      ((FDRep.periodFunctor (RegFun E G) V).map f).hom.lTensor R (regApp R W x) := by
  have h : secBase W'.obj.ρ (f.hom.hom.hom.hom.baseChange 𝔽 x) =
      ((FDRep.periodFunctor (RegFun E G) V).map f).hom (secBase W.obj.ρ x) := by
    apply Subtype.ext
    change _ = f.hom.hom.hom.hom.baseChange (RegFun E G)
      (secBase W.obj.ρ x : RegFun E G ⊗[E] W.obj)
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, ZeroMemClass.coe_zero]
    | tmul c w =>
      have hf : ∀ (g : G) (w : W.obj), f.hom.hom.hom.hom (W.obj.ρ g w) =
          W'.obj.ρ g (f.hom.hom.hom.hom w) := fun g w =>
        congrArg (fun h => h.hom.hom w) (f.hom.comm g)
      rw [LinearMap.baseChange_tmul, secBase_tmul, secBase_tmul, baseChange_smul, sec_map _ hf]
    | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
  rw [regApp_apply, regApp_apply]
  exact (congrArg (TensorProduct.mk 𝔽 R _ 1) h).trans (lTensor_one_tmul R
    ((FDRep.periodFunctor (RegFun E G) V).map f).hom (secBase W.obj.ρ x)).symm

theorem regApp_unit (V : FDRep E G) :
    regApp R (𝟙_ (ObjectProperty.tannakianClosure V).FullSubcategory) (1 ⊗ₜ[E] (1 : E)) =
      1 ⊗ₜ FDRep.unitPeriod (RegFun E G) := by
  rw [regApp_apply]
  refine congrArg (TensorProduct.mk 𝔽 R _ 1) (Subtype.ext ?_)
  rw [secBase_tmul, one_smul, sec_of_trivial _ fun _ _ => rfl]
  rfl

theorem regApp_tensor (V : FDRep E G)
    (W₁ W₂ W₃ : (ObjectProperty.tannakianClosure V).FullSubcategory)
    (t : Representation.IntertwiningMap (Representation.tprod W₁.obj.ρ W₂.obj.ρ) W₃.obj.ρ)
    (w₁ : W₁.obj) (w₂ : W₂.obj) :
    regApp R W₃ (1 ⊗ₜ t (w₁ ⊗ₜ w₂)) =
      (periodModule.map (RegFun E G) t ∘ₗ periodMul (RegFun E G) W₁.obj.ρ W₂.obj.ρ).lTensor R
        ((AlgebraTensorModule.distribBaseChange 𝔽 R _ _).symm
          (regApp R W₁ (1 ⊗ₜ w₁) ⊗ₜ regApp R W₂ (1 ⊗ₜ w₂))) := by
  simp only [regApp_apply]
  rw [distrib_one_tmul (E := E) (G := G), lTensor_one_tmul (E := E) (G := G)]
  refine congrArg (TensorProduct.mk 𝔽 R _ 1) (Subtype.ext ?_)
  change _ = t.toLinearMap.baseChange (RegFun E G)
    ((AlgebraTensorModule.distribBaseChange E (RegFun E G) W₁.obj W₂.obj).symm
      ((secBase W₁.obj.ρ (1 ⊗ₜ w₁) : RegFun E G ⊗[E] W₁.obj) ⊗ₜ[RegFun E G]
        (secBase W₂.obj.ρ (1 ⊗ₜ w₂) : RegFun E G ⊗[E] W₂.obj)))
  rw [secBase_tmul, secBase_tmul, secBase_tmul, one_smul, one_smul, one_smul, sec_mul,
    sec_map t.toLinearMap fun g x => LinearMap.congr_fun (t.isIntertwining' g) x]
  rfl

/-- The canonical point of `Hom^⊗(ω, η)(R)` for `B = O(G)`, `G` finite (`F = B^G = E`):
`u_W(w) = 1 ⊗ ∑_h δ_h ⊗ h⁻¹ w`, the trivialisation of `B ⊗_E W`. -/
noncomputable def regTensorHom (V : FDRep E G) : FDRep.TensorHom (RegFun E G) V R where
  app W := regApp R W
  naturality f x := regApp_naturality R V f x
  map_unit := regApp_unit R V
  map_tensor := regApp_tensor R V

omit [DecidableEq G] [Fintype G] in
/-- Elements of `F = B^G` are constant functions. -/
theorem fixed_eq_algebraMap (c : 𝔽) : c = algebraMap E 𝔽 (RegFun.app (c : RegFun E G) 1) := by
  refine Subtype.ext (funext fun x => ?_)
  change RegFun.app (c : RegFun E G) x = RegFun.app (c : RegFun E G) 1
  rw [← congrArg (fun f : RegFun E G => RegFun.app f 1) (c.2 x)]
  change RegFun.app (c : RegFun E G) x = RegFun.app (c : RegFun E G) (1 * x)
  rw [one_mul]

/-- Evaluation at `h ∈ G`, `O(G) ⊗_E V → V`. -/
noncomputable def evAt (h : G) : RegFun E G ⊗[E] V →ₗ[E] V :=
  TensorProduct.lid E V ∘ₗ (LinearMap.proj h : (G → E) →ₗ[E] E).rTensor V

omit [Group G] [DecidableEq G] [Fintype G] in
theorem evAt_tmul (h : G) (b : RegFun E G) (v : V) : evAt h (b ⊗ₜ v) = RegFun.app b h • v := rfl

theorem evAt_sec (ρ : Representation E G V) (v : V) : evAt 1 (sec ρ v) = v := by
  rw [sec_apply, map_sum, Finset.sum_eq_single 1]
  · rw [evAt_tmul, inv_one, map_one, Module.End.one_apply]
    change (Pi.single (1 : G) (1 : E) : G → E) 1 • v = v
    rw [Pi.single_eq_same, one_smul]
  · intro h _ hh
    rw [evAt_tmul]
    change (Pi.single h (1 : E) : G → E) 1 • _ = 0
    rw [Pi.single_eq_of_ne (Ne.symm hh), zero_smul]
  · intro h; exact absurd (Finset.mem_univ 1) h

omit [Group G] in
theorem eq_sum_evAt (x : RegFun E G ⊗[E] V) : x = ∑ h, delta h ⊗ₜ evAt h x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, tmul_zero, Finset.sum_const_zero]
  | tmul b v =>
    have hb : RegFun.app b = ∑ h, RegFun.app b h • (Pi.single h 1 : G → E) := by
      ext x
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [show b = ∑ h, RegFun.app b h • delta h from hb]
    rw [sum_tmul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [evAt_tmul, smul_tmul]
  | add x y hx hy =>
    conv_lhs => rw [hx, hy]
    simp only [map_add, tmul_add, Finset.sum_add_distrib]

omit [DecidableEq G] [Fintype G] in
theorem evAt_one_tprod (ρ : Representation E G V) (g : G) (x : RegFun E G ⊗[E] V) :
    evAt 1 ((ofDistribMulAction E G (RegFun E G)).tprod ρ g x) = ρ g (evAt g x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b v =>
    rw [Representation.tprod_apply, map_tmul, evAt_tmul, evAt_tmul, map_smul,
      ofDistribMulAction_apply_apply, RegFun.smul_apply, one_mul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem sec_evAt (ρ : Representation E G V) (p : periodModule (RegFun E G) ρ) :
    sec ρ (evAt 1 (p : RegFun E G ⊗[E] V)) = p := by
  have hp (h : G) : ρ h⁻¹ (evAt 1 (p : RegFun E G ⊗[E] V)) = evAt h (p : RegFun E G ⊗[E] V) := by
    have e := evAt_one_tprod ρ h (p : RegFun E G ⊗[E] V)
    rw [p.2 h] at e
    rw [e, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [sec_apply]
  simp only [hp]
  exact (eq_sum_evAt _).symm

/-- `D_B(V) → F ⊗_E V`, `p ↦ 1 ⊗ p(1)`: the inverse of the trivialisation. -/
noncomputable def evBase (ρ : Representation E G V) :
    periodModule (RegFun E G) ρ →ₗ[𝔽] 𝔽 ⊗[E] V where
  toFun p := 1 ⊗ₜ evAt 1 (p : RegFun E G ⊗[E] V)
  map_add' p q := by simp only [Submodule.coe_add, map_add, tmul_add]
  map_smul' c p := by
    rw [fixed_eq_algebraMap c, algebraMap_smul, RingHom.id_apply, algebraMap_smul,
      Submodule.coe_smul_of_tower, map_smul, tmul_smul]

theorem evBase_secBase (ρ : Representation E G V) (m : 𝔽 ⊗[E] V) :
    evBase ρ (secBase ρ m) = m := by
  induction m using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c v =>
    have h1 : c ⊗ₜ[E] v = c • ((1 : 𝔽) ⊗ₜ v) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [h1, map_smul, map_smul]
    change c • (1 ⊗ₜ evAt 1 (secBase ρ (1 ⊗ₜ v) : RegFun E G ⊗[E] V)) = _
    rw [secBase_tmul, one_smul, evAt_sec]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A point of Fontaine's universal torsor `T_B = Isom(F ⊗_E V, D_B(V))` over an `F`-algebra `R`
for `B = O(G)`: the trivialisation `1 ⊗ v ↦ ∑_h δ_h ⊗ h⁻¹ v`, inverse `p ↦ 1 ⊗ p(1)`. -/
noncomputable def regTorsorPoint (ρ : Representation E G V) :
    Module.IsomPoint 𝔽 (𝔽 ⊗[E] V) (periodModule (RegFun E G) ρ) R where
  hom := TensorProduct.mk 𝔽 R _ 1 ∘ₗ secBase ρ
  inv := TensorProduct.mk 𝔽 R _ 1 ∘ₗ evBase ρ
  hom_inv n := by
    rw [LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.liftBaseChange_one_tmul,
      LinearMap.comp_apply, TensorProduct.mk_apply]
    refine congrArg (TensorProduct.mk 𝔽 R _ 1) (Subtype.ext ?_)
    change (secBase ρ (1 ⊗ₜ evAt 1 (n : RegFun E G ⊗[E] V)) : RegFun E G ⊗[E] V) = n
    rw [secBase_tmul, one_smul, sec_evAt]
  inv_hom m := by
    rw [LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.liftBaseChange_one_tmul,
      LinearMap.comp_apply, TensorProduct.mk_apply, evBase_secBase]

/-- The regular representation `ℚ[C₂]` of the cyclic group of order two, as an object of
`FDRep ℚ C₂`. -/
noncomputable abbrev regularRep : FDRep ℚ (Multiplicative (ZMod 2)) :=
  FDRep.of (Representation.ofMulAction ℚ (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))

/-- The canonical point of `Hom^⊗(ω, η)(F)` for `G = C₂`, `E = ℚ`, `B = O(C₂) = ℚ × ℚ` with the
swap action, `V = ℚ[C₂]` the regular representation. -/
noncomputable def tensorC2 :
    FDRep.TensorHom (RegFun ℚ (Multiplicative (ZMod 2))) regularRep
      (FixedPoints.subalgebra ℚ (RegFun ℚ (Multiplicative (ZMod 2))) (Multiplicative (ZMod 2))) :=
  regTensorHom _ regularRep

/-- The `F`-point of Fontaine's universal `GL_V`-torsor `T_B = Isom(F ⊗_ℚ V, D_B(V))` for
`G = C₂`, `E = ℚ`, `B = O(C₂)`, `V = ℚ[C₂]`: the trivialisation `1 ⊗ v ↦ δ_1 ⊗ v + δ_σ ⊗ σ v`,
with inverse `p ↦ 1 ⊗ p(1)`. -/
noncomputable def torsorC2 :
    Module.IsomPoint
      (FixedPoints.subalgebra ℚ (RegFun ℚ (Multiplicative (ZMod 2))) (Multiplicative (ZMod 2)))
      (FixedPoints.subalgebra ℚ (RegFun ℚ (Multiplicative (ZMod 2))) (Multiplicative (ZMod 2))
        ⊗[ℚ] regularRep)
      (periodModule (RegFun ℚ (Multiplicative (ZMod 2))) regularRep.ρ)
      (FixedPoints.subalgebra ℚ (RegFun ℚ (Multiplicative (ZMod 2))) (Multiplicative (ZMod 2))) :=
  regTorsorPoint _ regularRep.ρ

end NT.Witnesses.NumberTheory.PAdicHodge.Period.Envelope
