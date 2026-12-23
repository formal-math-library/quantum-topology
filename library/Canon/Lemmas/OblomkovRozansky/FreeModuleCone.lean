import Canon.Lemmas.MatrixFactorization.IntertwinerProjection
import Canon.Lemmas.OblomkovRozansky.FreeModuleHom
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Comparing free factorisations through a module with acyclic cone

The monoid `S` stands for the torus together with the parity. It acts on the algebra `Ω` of forms,
compatibly on the modules, the differentials have the weight `χ`, and the equivariant maps of
degree `p` are those that intertwine up to `χ ^ p`.

The cone of an equivariant chain map `u : Ω ⊗ P → N` is a module with a semilinear operator. When
the equivariant cycles of degrees `0` and `-1` in the maps from a free factorisation to the cone
are boundaries, composition with `u` is bijective on homotopy classes of equivariant chain maps
out of it. Hence two free factorisations with such maps to one module are homotopy equivalent.
The hypothesis holds when a grading of the cone has exact lowest component.

## Main results

* `OblomkovRozansky.exists_chainMap_of_cone`, `OblomkovRozansky.nullHomotopic_of_cone`.
* `OblomkovRozansky.exists_homotopyEquiv_of_cones`.
* `OblomkovRozansky.exists_intertwining_homotopy_even`,
  `OblomkovRozansky.exists_intertwining_homotopy_odd`.
-/

noncomputable section

namespace OblomkovRozansky

open MatrixFactorization MatrixFactorization.Perturbation TensorProduct

theorem character_inv_mul {S G : Type*} [Monoid S] [CommGroup G] (χ : S →* G) : χ⁻¹ * χ = 1 :=
  MonoidHom.ext fun s => inv_mul_cancel (χ s)

theorem character_mul_inv {S G : Type*} [Monoid S] [CommGroup G] (χ : S →* G) : χ * χ⁻¹ = 1 :=
  MonoidHom.ext fun s => mul_inv_cancel (χ s)

theorem character_inv_mul_inv_mul {S G : Type*} [Monoid S] [CommGroup G] (χ : S →* G) :
    χ⁻¹ * χ⁻¹ * χ = χ⁻¹ :=
  MonoidHom.ext fun s => inv_mul_cancel_right (χ⁻¹ s) (χ s)

theorem character_mul_inv_mul_inv {S G : Type*} [Monoid S] [CommGroup G] (χ : S →* G) :
    χ * (χ⁻¹ * χ⁻¹) = χ⁻¹ :=
  MonoidHom.ext fun s => mul_inv_cancel_left (χ s) (χ⁻¹ s)

variable {K : Type*} [Field K] {Ω : Type*} [Ring Ω] [Algebra K Ω]

/-- A module with the scalars twisted by an endomorphism of the algebra. -/
structure Twisted (σ : Ω →ₐ[K] Ω) (M : Type*) where
  /-- An element of the module, in the twisted module. -/
  of ::
  /-- The element of the module. -/
  out : M

section Twisted

variable (σ : Ω →ₐ[K] Ω) (M : Type*)

/-- The twisted module has the elements of the module. -/
def twistedEquiv : Twisted σ M ≃ M :=
  ⟨Twisted.out, Twisted.of, fun _ => rfl, fun _ => rfl⟩

variable [AddCommGroup M] [Module K M] [Module Ω M] [IsScalarTower K Ω M]

instance : AddCommGroup (Twisted σ M) := (twistedEquiv σ M).addCommGroup

instance : Module K (Twisted σ M) := (twistedEquiv σ M).module K

/-- The identity to the twisted module. -/
def toTwisted : M ≃ₗ[K] Twisted σ M where
  toFun := Twisted.of
  invFun := Twisted.out
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : SMul Ω (Twisted σ M) := ⟨fun ω x => toTwisted σ M (σ ω • (toTwisted σ M).symm x)⟩

omit [IsScalarTower K Ω M] in
theorem smul_toTwisted (ω : Ω) (x : M) : ω • toTwisted σ M x = toTwisted σ M (σ ω • x) := rfl

omit [IsScalarTower K Ω M] in
theorem toTwisted_symm_smul (ω : Ω) (x : Twisted σ M) :
    (toTwisted σ M).symm (ω • x) = σ ω • (toTwisted σ M).symm x := rfl

instance : Module Ω (Twisted σ M) where
  one_smul x := (toTwisted σ M).symm.injective (by rw [toTwisted_symm_smul, map_one, one_smul])
  mul_smul ω ω' x := (toTwisted σ M).symm.injective (by
    rw [toTwisted_symm_smul, toTwisted_symm_smul, toTwisted_symm_smul, map_mul, mul_smul])
  smul_zero ω := (toTwisted σ M).symm.injective (by rw [toTwisted_symm_smul, map_zero, smul_zero])
  smul_add ω x y := (toTwisted σ M).symm.injective (by
    rw [toTwisted_symm_smul, map_add, map_add, toTwisted_symm_smul, toTwisted_symm_smul, smul_add])
  add_smul ω ω' x := (toTwisted σ M).symm.injective (by
    rw [toTwisted_symm_smul, map_add, map_add, toTwisted_symm_smul, toTwisted_symm_smul, add_smul])
  zero_smul x := (toTwisted σ M).symm.injective (by
    rw [toTwisted_symm_smul, map_zero, zero_smul, map_zero])

instance : IsScalarTower K Ω (Twisted σ M) :=
  ⟨fun c ω x => (toTwisted σ M).symm.injective (by
    rw [map_smul (toTwisted σ M).symm, toTwisted_symm_smul, toTwisted_symm_smul, map_smul,
      smul_assoc])⟩

end Twisted

section Extend

variable {W P N : Type*} [AddCommGroup W] [Module K W] [AddCommGroup P] [Module K P]
  [AddCommGroup N] [Module K N] [Module Ω N] [IsScalarTower K Ω N]

/-- The extensions compose. -/
theorem extend_comp_extend (τ τ' : Ω →ₐ[K] Ω) (u : P →ₗ[K] N) (g : W →ₗ[K] Ω ⊗[K] P) :
    extend τ u ∘ₗ extend τ' g = extend (τ.comp τ') (extend τ u ∘ₗ g) :=
  TensorProduct.ext' fun ω w => by simp [extend_smul]

theorem extend_neg (τ : Ω →ₐ[K] Ω) (h : W →ₗ[K] N) : extend τ (-h) = -extend τ h :=
  TensorProduct.ext' fun ω w => by simp

theorem extend_sub (τ : Ω →ₐ[K] Ω) (h h' : W →ₗ[K] N) :
    extend τ (h - h') = extend τ h - extend τ h' :=
  TensorProduct.ext' fun ω w => by simp [smul_sub]

theorem extend_id_mk : extend (AlgHom.id K Ω) (TensorProduct.mk K Ω W 1) = LinearMap.id :=
  TensorProduct.ext' fun ω w => by simp [smul_tmul', smul_eq_mul]

end Extend

section Action

variable {S : Type*} [Monoid S] {W P N : Type*} [AddCommGroup W] [Module K W] [AddCommGroup P]
  [Module K P] [AddCommGroup N] [Module K N] [Module Ω N] [IsScalarTower K Ω N]

/-- The action on a free module. -/
def tensorAction (a : S →* Module.End K Ω) (ρ : S →* Module.End K W) :
    S →* Module.End K (Ω ⊗[K] W) where
  toFun s := TensorProduct.map (a s) (ρ s)
  map_one' := by simp [TensorProduct.map_id, Module.End.one_eq_id]
  map_mul' s s' := by
    rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, TensorProduct.map_comp]
    rfl

theorem tensorAction_tmul (a : S →* Module.End K Ω) (ρ : S →* Module.End K W) (s : S) (ω : Ω)
    (w : W) : tensorAction a ρ s (ω ⊗ₜ w) = a s ω ⊗ₜ ρ s w :=
  rfl

variable {a : S →* Module.End K Ω} {ρ : S →* Module.End K W} {ρN : S →* Module.End K N}

/-- A free module is a sum of weight spaces when the algebra and the generators are. -/
theorem iSup_weightVectors_tensorAction (ha : ⨆ χ, weightVectors a χ = ⊤)
    (hρ : ⨆ χ, weightVectors ρ χ = ⊤) : ⨆ χ, weightVectors (tensorAction a ρ) χ = ⊤ := by
  refine eq_top_iff.2 fun x hx => ?_
  clear hx
  induction x with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | tmul ω w =>
    have hω : ω ∈ ⨆ χ, weightVectors a χ := ha ▸ Submodule.mem_top
    have hw : w ∈ ⨆ χ, weightVectors ρ χ := hρ ▸ Submodule.mem_top
    induction hω using Submodule.iSup_induction' with
    | zero => simp
    | add y z _ _ hy hz => rw [add_tmul]; exact Submodule.add_mem _ hy hz
    | mem α y hy =>
      induction hw using Submodule.iSup_induction' with
      | zero => simp
      | add v z _ _ hv hz => rw [tmul_add]; exact Submodule.add_mem _ hv hz
      | mem ψ v hv =>
        refine Submodule.mem_iSup_of_mem (α * ψ) fun s => ?_
        rw [tensorAction_tmul, hy s, hv s, smul_tmul_smul]
        rfl

/-- The generators of a free module intertwine. -/
theorem intertwinesUpTo_mk (ha1 : ∀ s, a s 1 = 1) :
    IntertwinesUpTo ρ (tensorAction a ρ) 1 (TensorProduct.mk K Ω W 1) := fun s w => by
  simp [tensorAction_tmul, ha1]

/-- The scalars of a free module are compatible with its action. -/
theorem tensorAction_smul (hamul : ∀ s ω ω', a s (ω * ω') = a s ω * a s ω') (s : S) (ω : Ω)
    (x : Ω ⊗[K] W) : tensorAction a ρ s (ω • x) = a s ω • tensorAction a ρ s x := by
  induction x with
  | zero => simp
  | tmul ω' w => simp [smul_tmul', smul_eq_mul, tensorAction_tmul, hamul]
  | add x y hx hy => simp [smul_add, map_add, hx, hy]

/-- The extension of an intertwiner intertwines. -/
theorem intertwinesUpTo_extend (hN : ∀ s ω x, ρN s (ω • x) = a s ω • ρN s x) {τ : Ω →ₐ[K] Ω}
    (hτ : ∀ s ω, τ (a s ω) = a s (τ ω)) {θ : S →* Kˣ} {h : W →ₗ[K] N}
    (hh : IntertwinesUpTo ρ ρN θ h) :
    IntertwinesUpTo (tensorAction a ρ) ρN θ (extend τ h) := fun s x => by
  induction x with
  | zero => simp
  | tmul ω w =>
    rw [extend_tmul, hN, hh, tensorAction_tmul, extend_tmul, hτ, ← algebraMap_smul Ω (θ s : K),
      ← algebraMap_smul Ω (θ s : K) (a s (τ ω) • h (ρ s w)), smul_smul, smul_smul,
      Algebra.commutes]
  | add x y hx hy => simp [map_add, hx, hy, smul_add]

omit [Module Ω N] [IsScalarTower K Ω N] in
theorem IntertwinesUpTo.comp {S W P N : Type*} [Monoid S] [AddCommGroup W] [Module K W]
    [AddCommGroup P] [Module K P] [AddCommGroup N] [Module K N] {ρ : S →* Module.End K W}
    {ρP : S →* Module.End K P} {ρN : S →* Module.End K N} {θ θ' : S →* Kˣ} {g : P →ₗ[K] N}
    (hg : IntertwinesUpTo ρP ρN θ g) {f : W →ₗ[K] P} (hf : IntertwinesUpTo ρ ρP θ' f) :
    IntertwinesUpTo ρ ρN (θ * θ') (g ∘ₗ f) := fun s v => by
  simp [hg s (f v), hf s v, smul_smul]

end Action

section Cone

variable {S : Type*} [Monoid S] {P N : Type*} [AddCommGroup P] [Module K P] [AddCommGroup N]
  [Module K N] [Module Ω N] [IsScalarTower K Ω N] (σ : Ω →ₐ[K] Ω)

/-- The operator of the cone of a map from a free module. -/
def coneOperator (D : Module.End K N) (DP : Module.End K (Ω ⊗[K] P)) (u : P →ₗ[K] N) :
    Module.End K (N × Twisted σ (Ω ⊗[K] P)) :=
  ((D ∘ₗ LinearMap.fst K N _) +
      extend (AlgHom.id K Ω) u ∘ₗ (toTwisted σ _).symm.toLinearMap ∘ₗ LinearMap.snd K N _).prod
    (-((toTwisted σ _).toLinearMap ∘ₗ DP ∘ₗ (toTwisted σ _).symm.toLinearMap ∘ₗ
      LinearMap.snd K N _))

theorem coneOperator_apply (D : Module.End K N) (DP : Module.End K (Ω ⊗[K] P)) (u : P →ₗ[K] N)
    (n : N) (y : Twisted σ (Ω ⊗[K] P)) :
    coneOperator σ D DP u (n, y) = (D n + extend (AlgHom.id K Ω) u ((toTwisted σ _).symm y),
      -toTwisted σ _ (DP ((toTwisted σ _).symm y))) :=
  rfl

variable {σ} {d : Ω →ₗ[K] Ω} {F : Ω} {D : Module.End K N} {DP : Module.End K (Ω ⊗[K] P)}
  {u : P →ₗ[K] N}

/-- A chain map commutes with the operators. -/
theorem extend_comm {W : Type*} [AddCommGroup W] [Module K W] {DX : Module.End K (Ω ⊗[K] W)}
    {h : W →ₗ[K] N} (hN : IsSemilinearFactor σ d F D) (hX : IsSemilinearFactor σ d F DX)
    (hh : homDifferential D DX (AlgHom.id K Ω) (-1) h = 0) (x : Ω ⊗[K] W) :
    D (extend (AlgHom.id K Ω) h x) = extend (AlgHom.id K Ω) h (DX x) := by
  have := LinearMap.congr_fun (extend_homDifferential_even hN hX h) x
  rw [hh, show extend σ (0 : W →ₗ[K] N) = 0 from TensorProduct.ext' fun ω w => by simp] at this
  exact sub_eq_zero.1 this.symm

/-- The cone of a chain map from a free factorisation is a semilinear factorisation. -/
theorem isSemilinearFactor_coneOperator (hN : IsSemilinearFactor σ d F D)
    (hP : IsSemilinearFactor σ d F DP) (hσσ : ∀ ω, σ (σ ω) = ω)
    (hσd : ∀ ω, σ (d ω) = -d (σ ω)) (hσF : σ F = F)
    (hu : homDifferential D DP (AlgHom.id K Ω) (-1) u = 0) :
    IsSemilinearFactor σ d F (coneOperator σ D DP u) where
  map_smul ω x := by
    obtain ⟨n, x⟩ := x
    obtain ⟨x, rfl⟩ := (toTwisted σ _).surjective x
    refine Prod.ext ?_ ((toTwisted σ _).symm.injective ?_)
    · simp [coneOperator_apply, hN.map_smul, extend_smul, smul_add, smul_toTwisted]
      abel
    · simp [coneOperator_apply, toTwisted_symm_smul, hP.map_smul, hσσ, hσd, smul_toTwisted,
        smul_neg]
      abel
  sq x := by
    obtain ⟨n, x⟩ := x
    obtain ⟨x, rfl⟩ := (toTwisted σ _).surjective x
    simp [coneOperator_apply, smul_toTwisted, hN.sq, hP.sq, hσF, extend_comm hN hP hu]

variable (σ) in
/-- The action on the cone: the second factor is shifted by the inverse of the weight of the
differentials. -/
def coneAction (χ : S →* Kˣ) (ρN : S →* Module.End K N)
    (ρP : S →* Module.End K (Ω ⊗[K] P)) : S →* Module.End K (N × Twisted σ (Ω ⊗[K] P)) where
  toFun s := (ρN s).prodMap
    ((((χ s)⁻¹ : Kˣ) : K) • (toTwisted σ _).conj (ρP s))
  map_one' := by
    refine LinearMap.ext fun x => Prod.ext ?_ ?_ <;> simp
  map_mul' s s' := by
    refine LinearMap.ext fun x => Prod.ext ?_ ?_
    · simp
    · simp [smul_smul, mul_comm]

omit [Module Ω N] [IsScalarTower K Ω N] in
theorem coneAction_apply (χ : S →* Kˣ) (ρN : S →* Module.End K N)
    (ρP : S →* Module.End K (Ω ⊗[K] P)) (s : S) (n : N) (y : Twisted σ (Ω ⊗[K] P)) :
    coneAction σ χ ρN ρP s (n, y) =
      (ρN s n, (((χ s)⁻¹ : Kˣ) : K) • toTwisted σ _ (ρP s ((toTwisted σ _).symm y))) :=
  rfl

variable {χ : S →* Kˣ} {ρN : S →* Module.End K N} {ρP : S →* Module.End K (Ω ⊗[K] P)}

omit [Module Ω N] [IsScalarTower K Ω N] in
/-- The cone is a sum of weight spaces when the two factors are. -/
theorem iSup_weightVectors_coneAction (hN : ⨆ ψ, weightVectors ρN ψ = ⊤)
    (hP : ⨆ ψ, weightVectors ρP ψ = ⊤) :
    ⨆ ψ, weightVectors (coneAction σ χ ρN ρP) ψ = ⊤ := by
  refine eq_top_iff.2 fun x hx => ?_
  clear hx
  obtain ⟨n, x⟩ := x
  obtain ⟨x, rfl⟩ := (toTwisted σ _).surjective x
  rw [show ((n, toTwisted σ _ x) : N × Twisted σ (Ω ⊗[K] P)) =
    (n, toTwisted σ _ 0) + (0, toTwisted σ _ x) by simp]
  refine Submodule.add_mem _ ?_ ?_
  · have hn : n ∈ ⨆ ψ, weightVectors ρN ψ := hN ▸ Submodule.mem_top
    rw [map_zero]
    induction hn using Submodule.iSup_induction' with
    | zero => exact Submodule.zero_mem _
    | add y z _ _ hy hz => simpa using Submodule.add_mem _ hy hz
    | mem ψ y hy =>
      exact Submodule.mem_iSup_of_mem ψ fun s => by
        simp [coneAction_apply, hy s, show ψ s • (0 : Twisted σ (Ω ⊗[K] P)) = 0 from smul_zero _]
  · have hx : x ∈ ⨆ ψ, weightVectors ρP ψ := hP ▸ Submodule.mem_top
    induction hx using Submodule.iSup_induction' with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => simpa using Submodule.add_mem _ hy hz
    | mem ψ y hy =>
      exact Submodule.mem_iSup_of_mem (toCharacter χ⁻¹ * ψ) fun s => by
        simp [coneAction_apply, hy s, smul_smul]

omit [IsScalarTower K Ω N] in
/-- The scalars of the cone are compatible with its action. -/
theorem coneAction_smul {a : S →* Module.End K Ω}
    (hN : ∀ s ω x, ρN s (ω • x) = a s ω • ρN s x)
    (hP : ∀ s ω x, ρP s (ω • x) = a s ω • ρP s x) (hσ : ∀ s ω, σ (a s ω) = a s (σ ω))
    (s : S) (ω : Ω) (x : N × Twisted σ (Ω ⊗[K] P)) :
    coneAction σ χ ρN ρP s (ω • x) = a s ω • coneAction σ χ ρN ρP s x := by
  obtain ⟨n, x⟩ := x
  obtain ⟨x, rfl⟩ := (toTwisted σ _).surjective x
  simp only [Prod.smul_mk, smul_toTwisted, coneAction_apply, LinearEquiv.symm_apply_apply, hN, hP]
  rw [← smul_comm (((χ s)⁻¹ : Kˣ) : K) (a s ω), smul_toTwisted, hσ]

/-- The operator of the cone has the weight of the differentials. -/
theorem intertwinesUpTo_coneOperator (hD : IntertwinesUpTo ρN ρN χ D)
    (hDP : IntertwinesUpTo ρP ρP χ DP)
    (hu : IntertwinesUpTo ρP ρN 1 (extend (AlgHom.id K Ω) u)) :
    IntertwinesUpTo (coneAction σ χ ρN ρP) (coneAction σ χ ρN ρP) χ (coneOperator σ D DP u) := by
  intro s x
  obtain ⟨n, x⟩ := x
  obtain ⟨x, rfl⟩ := (toTwisted σ _).surjective x
  have hu' := hu s x
  simp only [MonoidHom.one_apply, Units.val_one, one_smul] at hu'
  simp only [coneOperator_apply, coneAction_apply, LinearEquiv.symm_apply_apply, map_add, map_neg,
    hD s n, hDP s x, hu', map_smul, Prod.smul_mk, smul_add, smul_smul, smul_neg]
  simp

end Cone

section Comparison

variable {S : Type*} [Monoid S] {W P Q N : Type*} [AddCommGroup W] [Module K W] [AddCommGroup P]
  [Module K P] [AddCommGroup Q] [Module K Q] [AddCommGroup N] [Module K N] [Module Ω N]
  [IsScalarTower K Ω N] {a : S →* Module.End K Ω} {χ : S →* Kˣ}

/-- An equivariant chain map out of a free factorisation, given on generators. -/
def IsEquivariantChainMap (ρ : S →* Module.End K W) (ρN : S →* Module.End K N)
    (DX : Module.End K (Ω ⊗[K] W)) (D : Module.End K N) (f : W →ₗ[K] N) : Prop :=
  IntertwinesUpTo ρ ρN 1 f ∧ homDifferential D DX (AlgHom.id K Ω) (-1) f = 0

/-- Two maps out of a free factorisation differ by the differential of an equivariant map of
degree `-1`. -/
def IsEquivariantlyHomotopic (σ : Ω →ₐ[K] Ω) (χ : S →* Kˣ) (ρ : S →* Module.End K W)
    (ρN : S →* Module.End K N) (DX : Module.End K (Ω ⊗[K] W)) (D : Module.End K N)
    (f g : W →ₗ[K] N) : Prop :=
  ∃ k, IntertwinesUpTo ρ ρN χ⁻¹ k ∧ homDifferential D DX σ 1 k = f - g

/-- The equivariant cycles of degrees `0` and `-1` are boundaries of equivariant maps. -/
def IsAcyclicFrom (σ : Ω →ₐ[K] Ω) (χ : S →* Kˣ) (ρ : S →* Module.End K W)
    (ρN : S →* Module.End K N) (DX : Module.End K (Ω ⊗[K] W)) (D : Module.End K N) : Prop :=
  (∀ h, IsEquivariantChainMap ρ ρN DX D h →
    ∃ k, IntertwinesUpTo ρ ρN χ⁻¹ k ∧ homDifferential D DX σ 1 k = h) ∧
  ∀ h, IntertwinesUpTo ρ ρN χ⁻¹ h → homDifferential D DX σ 1 h = 0 →
    ∃ k, IntertwinesUpTo ρ ρN (χ⁻¹ * χ⁻¹) k ∧
      homDifferential D DX (AlgHom.id K Ω) (-1) k = h

variable {σ : Ω →ₐ[K] Ω} {d : Ω →ₗ[K] Ω} {F : Ω} {ρ : S →* Module.End K W}
  {ρN : S →* Module.End K N} {ρP : S →* Module.End K P} {ρQ : S →* Module.End K Q}
  {DX : Module.End K (Ω ⊗[K] W)} {DP : Module.End K (Ω ⊗[K] P)} {DQ : Module.End K (Ω ⊗[K] Q)}
  {D : Module.End K N} {u : P →ₗ[K] N}

omit [Module Ω N] [IsScalarTower K Ω N] in
theorem intertwinesUpTo_sub {θ : S →* Kˣ} {f g : W →ₗ[K] N}
    (hf : IntertwinesUpTo ρ ρN θ f) (hg : IntertwinesUpTo ρ ρN θ g) :
    IntertwinesUpTo ρ ρN θ (f - g) := fun s v => by
  simp [hf s v, hg s v, smul_sub]

theorem IsEquivariantlyHomotopic.trans {f g h : W →ₗ[K] N}
    (h₁ : IsEquivariantlyHomotopic σ χ ρ ρN DX D f g)
    (h₂ : IsEquivariantlyHomotopic σ χ ρ ρN DX D g h) :
    IsEquivariantlyHomotopic σ χ ρ ρN DX D f h := by
  obtain ⟨k, hk, e⟩ := h₁
  obtain ⟨k', hk', e'⟩ := h₂
  refine ⟨k + k', fun s v => by simp [hk s v, hk' s v, smul_add], ?_⟩
  rw [map_add, e, e', sub_add_sub_cancel]

theorem IsEquivariantlyHomotopic.symm {f g : W →ₗ[K] N}
    (h₁ : IsEquivariantlyHomotopic σ χ ρ ρN DX D f g) :
    IsEquivariantlyHomotopic σ χ ρ ρN DX D g f := by
  obtain ⟨k, hk, e⟩ := h₁
  exact ⟨-k, fun s v => by simp [hk s v], by rw [map_neg, e, neg_sub]⟩

omit [Module Ω N] [IsScalarTower K Ω N] in
/-- Components of a map into the cone. -/
theorem intertwinesUpTo_prod_iff {θ : S →* Kˣ} {f : W →ₗ[K] N} {g : W →ₗ[K] Ω ⊗[K] P}
    {ρM : S →* Module.End K (Ω ⊗[K] P)} :
    IntertwinesUpTo ρ (coneAction σ χ ρN ρM) θ (f.prod ((toTwisted σ _).toLinearMap ∘ₗ g)) ↔
      IntertwinesUpTo ρ ρN θ f ∧ IntertwinesUpTo ρ ρM (θ * χ) g := by
  have key : ∀ s v, ρM s (g v) = ((θ * χ) s : K) • g (ρ s v) ↔
      (((χ s)⁻¹ : Kˣ) : K) • ρM s (g v) = (θ s : K) • g (ρ s v) := fun s v => by
    rw [show ((θ * χ) s : K) = (χ s : K) * (θ s : K) by simp [mul_comm], mul_smul,
      show (((χ s)⁻¹ : Kˣ) : K) = (χ s : K)⁻¹ from Units.val_inv_eq_inv_val _,
      inv_smul_eq_iff₀ (χ s).ne_zero]
  refine ⟨fun h => ⟨fun s v => ?_, fun s v => (key s v).2 ?_⟩, fun h s v => ?_⟩
  · simpa [coneAction_apply] using congrArg Prod.fst (h s v)
  · have := congrArg Prod.snd (h s v)
    simp only [LinearMap.prod_apply, Function.prod, LinearMap.comp_apply, LinearEquiv.coe_coe,
      coneAction_apply, LinearEquiv.symm_apply_apply, Prod.smul_mk,
      ← map_smul (toTwisted σ (Ω ⊗[K] P))] at this
    exact (toTwisted σ _).injective this
  · simp only [LinearMap.prod_apply, Function.prod, LinearMap.comp_apply, LinearEquiv.coe_coe,
      coneAction_apply, LinearEquiv.symm_apply_apply, Prod.smul_mk,
      ← map_smul (toTwisted σ (Ω ⊗[K] P)), h.1 s v, (key s v).1 (h.2 s v)]

/-- The differential of maps into the cone. -/
theorem homDifferential_coneOperator {τ τ' : Ω →ₐ[K] Ω} (hτ : σ.comp τ = τ') (s : K)
    (f : W →ₗ[K] N) (g : W →ₗ[K] Ω ⊗[K] P) (w : W) :
    homDifferential (coneOperator σ D DP u) DX τ s (f.prod ((toTwisted σ _).toLinearMap ∘ₗ g)) w =
      (homDifferential D DX τ s f w + extend (AlgHom.id K Ω) u (g w),
        toTwisted σ _ (-DP (g w) + s • extend τ' g (DX (1 ⊗ₜ w)))) := by
  have hext : ∀ x : Ω ⊗[K] W, extend τ (f.prod ((toTwisted σ _).toLinearMap ∘ₗ g)) x =
      (extend τ f x, toTwisted σ _ (extend τ' g x)) := by
    intro x
    induction x with
    | zero => simp [Prod.mk_zero_zero]
    | tmul ω v => simp [smul_toTwisted, ← hτ]
    | add x y hx hy => simp [map_add, hx, hy]
  simp only [homDifferential_apply, hext, LinearMap.prod_apply, Function.prod, LinearMap.comp_apply,
    LinearEquiv.coe_coe, coneOperator_apply, LinearEquiv.symm_apply_apply, Prod.smul_mk,
    Prod.mk_add_mk, map_add, map_smul, map_neg]
  congr 1
  abel

variable (hσσ : ∀ ω, σ (σ ω) = ω)
  (hC : IsAcyclicFrom σ χ ρ (coneAction σ χ ρN (tensorAction a ρP)) DX (coneOperator σ D DP u))

include hσσ hC

/-- Composition with `u` is surjective on homotopy classes of equivariant chain maps. -/
theorem exists_chainMap_of_cone {f : W →ₗ[K] N} (hf : IsEquivariantChainMap ρ ρN DX D f) :
    ∃ g, IsEquivariantChainMap ρ (tensorAction a ρP) DX DP g ∧
      IsEquivariantlyHomotopic σ χ ρ ρN DX D f (extend (AlgHom.id K Ω) u ∘ₗ g) := by
  have hid : σ.comp σ = AlgHom.id K Ω := AlgHom.ext hσσ
  obtain ⟨k, hk, e⟩ := hC.1 (f.prod ((toTwisted σ _).toLinearMap ∘ₗ 0))
    ⟨intertwinesUpTo_prod_iff.2 ⟨hf.1, fun s v => by simp⟩, LinearMap.ext fun w => by
      rw [homDifferential_coneOperator (AlgHom.comp_id σ) (-1) f 0 w, hf.2]
      have : extend σ (0 : W →ₗ[K] Ω ⊗[K] P) = 0 := TensorProduct.ext' fun ω w => by simp
      simp [this]⟩
  obtain ⟨k₁, k₂, rfl⟩ : ∃ k₁ k₂, k = k₁.prod ((toTwisted σ _).toLinearMap ∘ₗ k₂) :=
    ⟨LinearMap.fst K _ _ ∘ₗ k, (toTwisted σ _).symm.toLinearMap ∘ₗ LinearMap.snd K _ _ ∘ₗ k,
      LinearMap.ext fun w => by simp⟩
  obtain ⟨hk₁, hk₂⟩ := intertwinesUpTo_prod_iff.1 hk
  rw [character_inv_mul] at hk₂
  have e' := fun w => (homDifferential_coneOperator hid (1 : K) k₁ k₂ w).symm.trans
    (LinearMap.congr_fun e w)
  refine ⟨k₂, ⟨hk₂, LinearMap.ext fun w => ?_⟩, k₁, hk₁, LinearMap.ext fun w => ?_⟩
  · have h₂ := congrArg (fun x => (toTwisted σ (Ω ⊗[K] P)).symm x.2) (e' w)
    simp at h₂
    rw [homDifferential_apply]
    simp only [neg_smul, one_smul, LinearMap.zero_apply]
    rw [add_neg_eq_zero]
    exact (neg_add_eq_zero.1 h₂)
  · have h₁ := congrArg Prod.fst (e' w)
    simp only [LinearMap.prod_apply, Function.prod] at h₁
    simp [← h₁]

/-- Composition with `u` is injective on homotopy classes of equivariant chain maps. -/
theorem nullHomotopic_of_cone {g : W →ₗ[K] Ω ⊗[K] P}
    (hg : IsEquivariantChainMap ρ (tensorAction a ρP) DX DP g) {k : W →ₗ[K] N}
    (hk : IntertwinesUpTo ρ ρN χ⁻¹ k)
    (e : homDifferential D DX σ 1 k = extend (AlgHom.id K Ω) u ∘ₗ g) :
    IsEquivariantlyHomotopic σ χ ρ (tensorAction a ρP) DX DP g 0 := by
  have hid : σ.comp σ = AlgHom.id K Ω := AlgHom.ext hσσ
  have hgi : IntertwinesUpTo ρ (tensorAction a ρP) (χ⁻¹ * χ) g := by
    rw [character_inv_mul]; exact hg.1
  obtain ⟨l, hl, el⟩ := hC.2 ((-k).prod ((toTwisted σ _).toLinearMap ∘ₗ g))
    (intertwinesUpTo_prod_iff.2 ⟨fun s v => by simp [hk s v], hgi⟩)
    (LinearMap.ext fun w => by
      have h2 := LinearMap.congr_fun hg.2 w
      rw [homDifferential_apply] at h2
      simp only [neg_smul, one_smul, LinearMap.zero_apply] at h2
      rw [homDifferential_coneOperator hid (1 : K), map_neg, e,
        show -DP (g w) + (1 : K) • extend (AlgHom.id K Ω) g (DX (1 ⊗ₜ w)) = 0 by
          rw [one_smul, ← neg_eq_zero, neg_add, neg_neg]; exact h2]
      simp)
  obtain ⟨l₁, l₂, rfl⟩ : ∃ l₁ l₂, l = l₁.prod ((toTwisted σ _).toLinearMap ∘ₗ l₂) :=
    ⟨LinearMap.fst K _ _ ∘ₗ l, (toTwisted σ _).symm.toLinearMap ∘ₗ LinearMap.snd K _ _ ∘ₗ l,
      LinearMap.ext fun w => by simp⟩
  obtain ⟨-, hl₂⟩ := intertwinesUpTo_prod_iff.1 hl
  rw [character_inv_mul_inv_mul] at hl₂
  refine ⟨-l₂, fun s v => by simp [hl₂ s v], LinearMap.ext fun w => ?_⟩
  have h₂ := congrArg (fun x => (toTwisted σ (Ω ⊗[K] P)).symm x.2)
    ((homDifferential_coneOperator (AlgHom.comp_id σ) (-1 : K) l₁ l₂ w).symm.trans
      (LinearMap.congr_fun el w))
  simp at h₂
  simp only [map_neg, homDifferential_apply, LinearMap.neg_apply, one_smul, LinearMap.sub_apply,
    LinearMap.zero_apply, sub_zero]
  rw [← h₂, extend_neg, LinearMap.neg_apply]

end Comparison

section Equivalence

variable {S : Type*} [Monoid S] {P Q N : Type*} [AddCommGroup P] [Module K P] [AddCommGroup Q]
  [Module K Q] [AddCommGroup N] [Module K N] [Module Ω N] [IsScalarTower K Ω N]
  {a : S →* Module.End K Ω} {χ : S →* Kˣ} {σ : Ω →ₐ[K] Ω} {d : Ω →ₗ[K] Ω} {F : Ω}
  {ρN : S →* Module.End K N} {ρP : S →* Module.End K P} {ρQ : S →* Module.End K Q}
  {DP : Module.End K (Ω ⊗[K] P)} {DQ : Module.End K (Ω ⊗[K] Q)} {D : Module.End K N}

/-- The composite of two equivariant chain maps is one. -/
theorem IsEquivariantChainMap.comp (hN : IsSemilinearFactor σ d F D)
    (hQ : IsSemilinearFactor σ d F DQ) (hsmul : ∀ s ω x, ρN s (ω • x) = a s ω • ρN s x)
    {g : Q →ₗ[K] N} (hg : IsEquivariantChainMap ρQ ρN DQ D g) {f : P →ₗ[K] Ω ⊗[K] Q}
    (hf : IsEquivariantChainMap ρP (tensorAction a ρQ) DP DQ f) :
    IsEquivariantChainMap ρP ρN DP D (extend (AlgHom.id K Ω) g ∘ₗ f) := by
  refine ⟨?_, LinearMap.ext fun p => ?_⟩
  · have := IntertwinesUpTo.comp (intertwinesUpTo_extend hsmul (τ := AlgHom.id K Ω)
      (fun _ _ => rfl) hg.1) hf.1
    rwa [show (1 : S →* Kˣ) * 1 = 1 from MonoidHom.ext fun s => one_mul (1 : Kˣ)] at this
  · have h2 := LinearMap.congr_fun hf.2 p
    have h3 := LinearMap.congr_fun
      (extend_comp_extend (AlgHom.id K Ω) (AlgHom.id K Ω) g f) (DP (1 ⊗ₜ p))
    rw [AlgHom.comp_id] at h3
    simp only [homDifferential_apply, neg_smul, one_smul, LinearMap.zero_apply,
      LinearMap.comp_apply] at h2 h3 ⊢
    rw [extend_comm hN hQ hg.2, ← h3, ← map_neg, ← map_add, h2, map_zero]

/-- Homotopies compose with an equivariant chain map. -/
theorem IsEquivariantlyHomotopic.comp (hN : IsSemilinearFactor σ d F D)
    (hQ : IsSemilinearFactor σ d F DQ) (hσσ : ∀ ω, σ (σ ω) = ω)
    (hσd : ∀ ω, σ (d ω) = -d (σ ω)) (hσa : ∀ s ω, σ (a s ω) = a s (σ ω))
    (hsmul : ∀ s ω x, ρN s (ω • x) = a s ω • ρN s x) {g g' : Q →ₗ[K] N}
    (hg : IsEquivariantlyHomotopic σ χ ρQ ρN DQ D g g') {f : P →ₗ[K] Ω ⊗[K] Q}
    (hf : IsEquivariantChainMap ρP (tensorAction a ρQ) DP DQ f) :
    IsEquivariantlyHomotopic σ χ ρP ρN DP D (extend (AlgHom.id K Ω) g ∘ₗ f)
      (extend (AlgHom.id K Ω) g' ∘ₗ f) := by
  obtain ⟨k, hk, e⟩ := hg
  refine ⟨extend σ k ∘ₗ f, ?_, LinearMap.ext fun p => ?_⟩
  · have := IntertwinesUpTo.comp (intertwinesUpTo_extend hsmul hσa hk) hf.1
    rwa [show χ⁻¹ * 1 = χ⁻¹ from MonoidHom.ext fun s => mul_one (χ⁻¹ s)] at this
  · have h2 := LinearMap.congr_fun hf.2 p
    have h3 := LinearMap.congr_fun (extend_comp_extend σ (AlgHom.id K Ω) k f) (DP (1 ⊗ₜ p))
    rw [AlgHom.comp_id] at h3
    simp only [homDifferential_apply, neg_smul, one_smul, LinearMap.zero_apply,
      LinearMap.comp_apply] at h2 h3
    have h4 := LinearMap.congr_fun (extend_homDifferential_odd hN hQ hσσ hσd k) (f p)
    rw [e] at h4
    rw [extend_sub, LinearMap.sub_apply] at h4
    simp only [LinearMap.add_apply, LinearMap.comp_apply] at h4
    simp only [homDifferential_apply, LinearMap.comp_apply, one_smul, LinearMap.sub_apply]
    rw [h4, ← h3, add_neg_eq_zero.1 h2]

/-- A map that is homotopic to `u` after composition is homotopic to the identity. -/
theorem homotopic_mk_of_cone (hσσ : ∀ ω, σ (σ ω) = ω) (ha1 : ∀ s, a s 1 = 1)
    {u : P →ₗ[K] N}
    (hC : IsAcyclicFrom σ χ ρP (coneAction σ χ ρN (tensorAction a ρP)) DP (coneOperator σ D DP u))
    {h : P →ₗ[K] Ω ⊗[K] P} (hh : IsEquivariantChainMap ρP (tensorAction a ρP) DP DP h)
    (he : IsEquivariantlyHomotopic σ χ ρP ρN DP D (extend (AlgHom.id K Ω) u ∘ₗ h) u) :
    IsEquivariantlyHomotopic σ χ ρP (tensorAction a ρP) DP DP h (TensorProduct.mk K Ω P 1) := by
  obtain ⟨k, hk, e⟩ := he
  have hid : IsEquivariantChainMap ρP (tensorAction a ρP) DP DP (TensorProduct.mk K Ω P 1) := by
    refine ⟨intertwinesUpTo_mk ha1, LinearMap.ext fun p => ?_⟩
    rw [homDifferential_apply, extend_id_mk]
    simp
  obtain ⟨l, hl, el⟩ := nullHomotopic_of_cone hσσ hC
    (g := h - TensorProduct.mk K Ω P 1) ⟨intertwinesUpTo_sub hh.1 hid.1, LinearMap.ext fun p => by
      have h₁ := LinearMap.congr_fun hh.2 p
      have h₂ := LinearMap.congr_fun hid.2 p
      simp only [homDifferential_apply, LinearMap.zero_apply] at h₁ h₂ ⊢
      rw [extend_sub, LinearMap.sub_apply, LinearMap.sub_apply, map_sub, smul_sub,
        ← add_sub_add_comm, h₁, h₂, sub_zero]⟩ hk (e.trans (LinearMap.ext fun p => by simp))
  exact ⟨l, hl, el.trans (LinearMap.ext fun p => by simp)⟩

/-- Two free factorisations with equivariant chain maps to one module, whose cones are acyclic
from both, are homotopy equivalent. -/
theorem exists_homotopyEquiv_of_cones (hN : IsSemilinearFactor σ d F D)
    (hP : IsSemilinearFactor σ d F DP) (hQ : IsSemilinearFactor σ d F DQ)
    (hσσ : ∀ ω, σ (σ ω) = ω) (hσd : ∀ ω, σ (d ω) = -d (σ ω))
    (ha1 : ∀ s, a s 1 = 1) (hamul : ∀ s ω ω', a s (ω * ω') = a s ω * a s ω')
    (hσa : ∀ s ω, σ (a s ω) = a s (σ ω)) (hsmul : ∀ s ω x, ρN s (ω • x) = a s ω • ρN s x)
    {u : P →ₗ[K] N} (hu : IsEquivariantChainMap ρP ρN DP D u)
    {v : Q →ₗ[K] N} (hv : IsEquivariantChainMap ρQ ρN DQ D v)
    (hPP : IsAcyclicFrom σ χ ρP (coneAction σ χ ρN (tensorAction a ρP)) DP (coneOperator σ D DP u))
    (hQP : IsAcyclicFrom σ χ ρQ (coneAction σ χ ρN (tensorAction a ρP)) DQ (coneOperator σ D DP u))
    (hPQ : IsAcyclicFrom σ χ ρP (coneAction σ χ ρN (tensorAction a ρQ)) DP (coneOperator σ D DQ v))
    (hQQ : IsAcyclicFrom σ χ ρQ (coneAction σ χ ρN (tensorAction a ρQ)) DQ
      (coneOperator σ D DQ v)) :
    ∃ (f : P →ₗ[K] Ω ⊗[K] Q) (g : Q →ₗ[K] Ω ⊗[K] P),
      IsEquivariantChainMap ρP (tensorAction a ρQ) DP DQ f ∧
      IsEquivariantChainMap ρQ (tensorAction a ρP) DQ DP g ∧
      IsEquivariantlyHomotopic σ χ ρP (tensorAction a ρP) DP DP (extend (AlgHom.id K Ω) g ∘ₗ f)
        (TensorProduct.mk K Ω P 1) ∧
      IsEquivariantlyHomotopic σ χ ρQ (tensorAction a ρQ) DQ DQ (extend (AlgHom.id K Ω) f ∘ₗ g)
        (TensorProduct.mk K Ω Q 1) := by
  obtain ⟨f, hf, hfu⟩ := exists_chainMap_of_cone hσσ hPQ hu
  obtain ⟨g, hg, hgv⟩ := exists_chainMap_of_cone hσσ hQP hv
  refine ⟨f, g, hf, hg, homotopic_mk_of_cone hσσ ha1 hPP
    (hg.comp hP hQ (tensorAction_smul hamul) hf) ?_,
    homotopic_mk_of_cone hσσ ha1 hQQ (hf.comp hQ hP (tensorAction_smul hamul) hg) ?_⟩
  · have h := (hgv.comp hN hQ hσσ hσd hσa hsmul hf).symm
    rw [← LinearMap.comp_assoc, extend_comp_extend, AlgHom.comp_id] at *
    exact h.trans hfu.symm
  · have h := (hfu.comp hN hP hσσ hσd hσa hsmul hg).symm
    rw [← LinearMap.comp_assoc, extend_comp_extend, AlgHom.comp_id] at *
    exact h.trans hgv.symm

end Equivalence

section Leading

variable {S : Type*} [Group S] {W N : Type*} [AddCommGroup W] [Module K W] [AddCommGroup N]
  [Module K N] [Module Ω N] [IsScalarTower K Ω N] {a : S →* Module.End K Ω} {χ : S →* Kˣ}
  {σ : Ω →ₐ[K] Ω} {d : Ω →ₗ[K] Ω} {F : Ω} {ρ : S →* Module.End K W} {ρN : S →* Module.End K N}
  {DX : Module.End K (Ω ⊗[K] W)} {D : Module.End K N}

/-- Multiplication by a scalar of weight `α` shifts the weights by `α`. -/
theorem weightProjection_smul (hsmul : ∀ s ω x, ρN s (ω • x) = a s ω • ρN s x)
    (hρN : ⨆ ψ, weightVectors ρN ψ = ⊤) {α : S →* K} {ω : Ω} (hω : ω ∈ weightVectors a α)
    (ψ : S →* K) (y : N) :
    ω • weightProjection hρN ψ y = weightProjection hρN (α * ψ) (ω • y) := by
  have hL : IntertwinesUpTo ρN ρN α.toHomUnits
      (DistribSMul.toLinearMap K N ω) := fun s z => by
    simp only [DistribSMul.toLinearMap_apply]
    rw [hsmul, hω s, smul_assoc]
    rfl
  exact hL.map_weightProjection hρN hρN ψ y

variable (hsmul : ∀ s ω x, ρN s (ω • x) = a s ω • ρN s x) (ha : ⨆ ψ, weightVectors a ψ = ⊤)
  (ha1 : ∀ s, a s 1 = 1) (hρ : ⨆ ψ, weightVectors ρ ψ = ⊤)
  (hρN : ⨆ ψ, weightVectors ρN ψ = ⊤) (hD : IntertwinesUpTo ρN ρN χ D)
  (hDX : IntertwinesUpTo (tensorAction a ρ) (tensorAction a ρ) χ DX)

include hsmul in
/-- The projection on intertwiners commutes with extension. -/
theorem extend_intertwinerProjection {τ : Ω →ₐ[K] Ω} (hτ : ∀ s ω, τ (a s ω) = a s (τ ω))
    (θ : S →* Kˣ) (h : W →ₗ[K] N) :
    extend τ (intertwinerProjection hρ hρN θ h) =
      intertwinerProjection (iSup_weightVectors_tensorAction ha hρ) hρN θ (extend τ h) := by
  refine TensorProduct.ext' fun ω w => ?_
  have hω : ω ∈ ⨆ ψ, weightVectors a ψ := ha ▸ Submodule.mem_top
  have hw : w ∈ ⨆ ψ, weightVectors ρ ψ := hρ ▸ Submodule.mem_top
  induction hω using Submodule.iSup_induction' with
  | zero => simp
  | add y z _ _ hy hz => simp only [add_tmul, map_add, hy, hz]
  | mem α y hy =>
    induction hw using Submodule.iSup_induction' with
    | zero => simp
    | add v z _ _ hv hz => simp only [tmul_add, map_add, hv, hz]
    | mem ψ v hv =>
      have hyv : y ⊗ₜ[K] v ∈ weightVectors (tensorAction a ρ) (α * ψ) := fun s => by
        rw [tensorAction_tmul, hy s, hv s, smul_tmul_smul]
        rfl
      rw [extend_tmul, intertwinerProjection_apply _ _ _ _ hv,
        intertwinerProjection_apply _ _ _ _ hyv, extend_tmul,
        weightProjection_smul hsmul hρN (α := α) (fun s => by rw [← hτ, hy s, map_smul]),
        mul_left_comm]

include hsmul ha ha1 hD hDX in
/-- The differential of maps commutes with the projections on intertwiners. -/
theorem homDifferential_intertwinerProjection {τ : Ω →ₐ[K] Ω}
    (hτ : ∀ s ω, τ (a s ω) = a s (τ ω)) (s : K) (θ : S →* Kˣ) (h : W →ₗ[K] N) :
    homDifferential D DX τ s (intertwinerProjection hρ hρN θ h) =
      intertwinerProjection hρ hρN (χ * θ) (homDifferential D DX τ s h) := by
  have hone : IntertwinesUpTo ρ (tensorAction a ρ) χ (DX ∘ₗ TensorProduct.mk K Ω W 1) := by
    have := IntertwinesUpTo.comp hDX (intertwinesUpTo_mk (ρ := ρ) ha1)
    rwa [show χ * 1 = χ from MonoidHom.ext fun x => mul_one (χ x)] at this
  show D ∘ₗ intertwinerProjection hρ hρN θ h + s • (extend τ
      (intertwinerProjection hρ hρN θ h) ∘ₗ DX ∘ₗ TensorProduct.mk K Ω W 1) = _
  rw [extend_intertwinerProjection hsmul ha hρ hρN hτ θ h,
    comp_intertwinerProjection hρ hρN hρN hD,
    intertwinerProjection_comp _ hρN hρ hone, mul_comm θ χ, ← map_smul, ← map_add]
  rfl

variable (hσσ : ∀ ω, σ (σ ω) = ω) (hσd : ∀ ω, σ (d ω) = -d (σ ω)) (hσF : σ F = F)
  (hσa : ∀ s ω, σ (a s ω) = a s (σ ω)) (hN : IsSemilinearFactor σ d F D)
  (hX : IsSemilinearFactor σ d F DX) (G : FiniteGrading N)
  (hlin : ∀ i (r : K) x, G.π i (r • x) = r • G.π i x)
  (hπ : ∀ i s x, ρN s (G.π i x) = G.π i (ρN s x))
  (hΩ : ∀ (ω : Ω) i j, j < i → ∀ x, G.π j (ω • G.π i x) = 0) {t : ℤ} (ht : t < 0)
  (hlow : ∀ i j, j < i + t → ∀ x, G.π j (D (G.π i x)) = 0)
  (hex : ∀ i x, G.π i x = x → G.π (i + t) (D x) = 0 → ∃ y, G.π i (D (G.π (i - t) y)) = x)

include hsmul ha ha1 hρ hρN hD hDX hlin hπ hΩ ht hlow hex in
/-- The common part of the two parities. -/
theorem exists_intertwining_homotopy_aux {τ τ' : Ω →ₐ[K] Ω} {s s' : K}
    (hτ : ∀ s ω, τ (a s ω) = a s (τ ω))
    (hδδ : ∀ h, homDifferential D DX τ' s' (homDifferential D DX τ s h) = 0) {θ : S →* Kˣ}
    {h : W →ₗ[K] N} (hh : IntertwinesUpTo ρ ρN (χ * θ) h)
    (hcyc : homDifferential D DX τ' s' h = 0) :
    ∃ k, IntertwinesUpTo ρ ρN θ k ∧ homDifferential D DX τ s k = h := by
  have hcomm : ∀ θ' i (g : W →ₗ[K] N),
      intertwinerProjection hρ hρN θ' ((homGrading G hlin).π i g) =
        (homGrading G hlin).π i (intertwinerProjection hρ hρN θ' g) := fun θ' i g => by
    refine (intertwinerProjection_comm hρ hρN (L :=
      { toFun := G.π i, map_add' := (G.π i).map_add, map_smul' := hlin i }) (fun s v => ?_) g).symm
    show ρN s (G.π i v) = ((1 : Kˣ) : K) • G.π i (ρN s v)
    rw [Units.val_one, one_smul, hπ]
  obtain ⟨k, hk, e⟩ := exists_fixed_homotopy_of_leading G hlin hΩ ht hlow hex hδδ
    (p := (intertwinerProjection hρ hρN θ).toAddMonoidHom)
    (q := (intertwinerProjection hρ hρN (χ * θ)).toAddMonoidHom)
    (fun g => homDifferential_intertwinerProjection hsmul ha ha1 hρ hρN hD hDX hτ s θ g)
    (intertwinerProjection_idem hρ hρN θ) (hcomm θ) (hcomm (χ * θ))
    ((intertwinerProjection_eq_self_iff hρ hρN (χ * θ)).2 hh) hcyc
  exact ⟨k, (intertwinerProjection_eq_self_iff hρ hρN θ).1 hk, e⟩

include hsmul ha ha1 hρ hρN hD hDX hN hX hlin hπ hΩ ht hlow hex

include hσσ hσd hσF hσa in
/-- Every equivariant even cycle in maps to a module with exact lowest component is the boundary
of an equivariant map. -/
theorem exists_intertwining_homotopy_even {θ : S →* Kˣ} {h : W →ₗ[K] N}
    (hh : IntertwinesUpTo ρ ρN (χ * θ) h)
    (hcyc : homDifferential D DX (AlgHom.id K Ω) (-1) h = 0) :
    ∃ k, IntertwinesUpTo ρ ρN θ k ∧ homDifferential D DX σ 1 k = h :=
  exists_intertwining_homotopy_aux hsmul ha ha1 hρ hρN hD hDX G hlin hπ hΩ ht hlow hex hσa
    (homDifferential_even_odd hN hX hσσ hσd hσF) hh hcyc

/-- Every equivariant odd cycle in maps to a module with exact lowest component is the boundary
of an equivariant map. -/
theorem exists_intertwining_homotopy_odd {θ : S →* Kˣ} {h : W →ₗ[K] N}
    (hh : IntertwinesUpTo ρ ρN (χ * θ) h) (hcyc : homDifferential D DX σ 1 h = 0) :
    ∃ k, IntertwinesUpTo ρ ρN θ k ∧ homDifferential D DX (AlgHom.id K Ω) (-1) k = h :=
  exists_intertwining_homotopy_aux hsmul ha ha1 hρ hρN hD hDX G hlin hπ hΩ ht hlow hex
    (fun _ _ => rfl) (homDifferential_odd_even hN hX) hh hcyc

include hσσ hσd hσF hσa in
/-- An exact lowest component makes the module acyclic from every free factorisation. -/
theorem isAcyclicFrom_of_leading : IsAcyclicFrom σ χ ρ ρN DX D := by
  refine ⟨fun h hh => exists_intertwining_homotopy_even hsmul ha ha1 hρ hρN hD hDX hσσ hσd hσF hσa
    hN hX G hlin hπ hΩ ht hlow hex ?_ hh.2, fun h hh hc => exists_intertwining_homotopy_odd hsmul ha
    ha1 hρ hρN hD hDX hN hX G hlin hπ hΩ ht hlow hex ?_ hc⟩
  · rw [character_mul_inv]
    exact hh.1
  · rw [character_mul_inv_mul_inv]
    exact hh

end Leading

end OblomkovRozansky
