import Canon.NumberTheory.PAdicHodge.Isocrystal
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.NumberTheory.Padics.PadicNumbers

universe u

open TensorProduct Module

noncomputable section

variable {p : ℕ} {L₀ : Type*} [Field L₀] {σ : L₀ →+* L₀} [RingHomSurjective σ] {G : Type*} [Group G]
  [MulSemiringAction G L₀] {L : Type*} [Field L] [Algebra L₀ L] [MulSemiringAction G L]
  {hG : ∀ (g : G) (a : L₀), algebraMap L₀ L (g • a) = g • algebraMap L₀ L a}
  {D D₁ D₂ : Type*} [AddCommGroup D] [Module L₀ D] [AddCommGroup D₁] [Module L₀ D₁]
  [AddCommGroup D₂] [Module L₀ D₂]

namespace PhiNGModule

variable (G D) in
/-- For a trivial group `G`, the identity of `D` as the action of `g ∈ G` (`g = 1`). A plain
`(φ, N)`-module is a `(φ, N, G)`-module with `G` trivial.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Remark 6.35(3).
Catalogue: nt-con-dual-n-module. -/
def trivAct [Subsingleton G] (g : G) : D →ₛₗ[MulSemiringAction.toRingHom G L₀ g] D where
  toFun d := d
  map_add' _ _ := rfl
  map_smul' a d := by
    obtain rfl := Subsingleton.elim g 1
    simp only [MulSemiringAction.toRingHom_apply, one_smul]

/-- The inverse `φ⁻¹` of a bijective Frobenius, a `σ⁻¹`-semilinear map.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Remark 6.35(3).
Catalogue: nt-con-dual-n-module. -/
def phiInv (M : PhiNGModule p σ G D) (hφ : Function.Bijective M.phi) :
    D →ₛₗ[((RingEquiv.ofBijective σ ⟨σ.injective, RingHomSurjective.is_surjective⟩).symm :
      L₀ →+* L₀)] D where
  toFun := Function.surjInv hφ.2
  map_add' x y := hφ.1 (by simp only [map_add, Function.surjInv_eq hφ.2])
  map_smul' c x := hφ.1 (by
    rw [map_smulₛₗ]
    simp only [Function.surjInv_eq hφ.2]
    exact congrArg (· • x) ((RingEquiv.ofBijective σ
      ⟨σ.injective, RingHomSurjective.is_surjective⟩).apply_symm_apply c).symm)

/-- The Frobenius of the dual `D* = L(D, K₀)`: `φ(η) = σ ∘ η ∘ φ⁻¹`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Remark 6.35(3).
Catalogue: nt-con-dual-n-module. -/
def dualPhi (M : PhiNGModule p σ G D) (hφ : Function.Bijective M.phi) :
    Module.Dual L₀ D →ₛₗ[σ] Module.Dual L₀ D where
  toFun η :=
    { toFun := fun d => σ (η (M.phiInv hφ d))
      map_add' := fun x y => by simp only [map_add]
      map_smul' := fun c x => by
        simp only [map_smulₛₗ, smul_eq_mul, map_mul, RingHom.id_apply]
        exact congrArg (· * σ (η (M.phiInv hφ x))) ((RingEquiv.ofBijective σ
          ⟨σ.injective, RingHomSurjective.is_surjective⟩).apply_symm_apply c) }
  map_add' η η' := by
    ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
  map_smul' c η := by
    ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, map_mul]

/-- The dual `(φ, N)`-module `D* = L(D, K₀)` of a `(φ, N)`-module with `φ` bijective (`G` trivial):
`φ(η) = σ ∘ η ∘ φ⁻¹` and `N(η) = -η ∘ N`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Remark 6.35(3).
Catalogue: nt-con-dual-n-module. -/
def dual [Subsingleton G] (M : PhiNGModule p σ G D) (hφ : Function.Bijective M.phi) :
    PhiNGModule p σ G (Module.Dual L₀ D) where
  phi := M.dualPhi hφ
  phi_injective η η' h := LinearMap.ext fun x => σ.injective (by
    simpa only [dualPhi, phiInv, LinearMap.coe_mk, AddHom.coe_mk,
      Function.leftInverse_surjInv hφ x] using LinearMap.congr_fun h (M.phi x))
  monodromy := -M.monodromy.dualMap
  monodromy_phi η := LinearMap.ext fun d => by
    have h : M.phiInv hφ (M.monodromy d) = p • M.monodromy (M.phiInv hφ d) := hφ.1 (by
      simp only [phiInv, LinearMap.coe_mk, AddHom.coe_mk, map_nsmul, Function.surjInv_eq hφ.2]
      rw [← M.monodromy_phi, Function.surjInv_eq hφ.2])
    simp only [dualPhi, LinearMap.neg_apply, LinearMap.dualMap_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.smul_apply, h, map_nsmul, map_neg, smul_neg]
  act := trivAct G _
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_phi _ _ := rfl
  act_monodromy _ _ := rfl

end PhiNGModule

variable (p σ G) in
/-- The subcategory of finite-dimensional `(φ, N)`-modules over `K₀` with `φ` bijective (`G`
trivial): objects are bundled `PhiNGModule`s with bijective Frobenius, morphisms `Hom`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Remark 6.35(3).
Catalogue: nt-con-dual-n-module. -/
structure PhiNModuleCat [Subsingleton G] where
  /-- The underlying `K₀`-space. -/
  carrier : Type u
  [isAddCommGroup : AddCommGroup carrier]
  [isModule : Module L₀ carrier]
  [isFiniteDimensional : FiniteDimensional L₀ carrier]
  /-- The `(φ, N)`-structure (`G` trivial). -/
  str : PhiNGModule p σ G carrier
  phi_bijective : Function.Bijective str.phi

namespace PhiNModuleCat

attribute [instance] isAddCommGroup isModule isFiniteDimensional

variable [Subsingleton G]

/-- A morphism of `(φ, N)`-modules: a `K₀`-linear map commuting with `φ` and `N`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Remark 6.35(3).
Catalogue: nt-con-dual-n-module. -/
@[ext]
structure Hom (X Y : PhiNModuleCat p σ G) where
  /-- The underlying `K₀`-linear map. -/
  toLinearMap : X.carrier →ₗ[L₀] Y.carrier
  map_phi : ∀ d, toLinearMap (X.str.phi d) = Y.str.phi (toLinearMap d)
  map_monodromy : ∀ d, toLinearMap (X.str.monodromy d) = Y.str.monodromy (toLinearMap d)

/-- The finite-dimensional `(φ, N)`-modules with `φ` bijective form a category: composition and
identities of underlying linear maps.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Remark 6.35(3).
Catalogue: nt-con-dual-n-module. -/
instance : CategoryTheory.Category (PhiNModuleCat p σ G) where
  Hom X Y := Hom X Y
  id X := ⟨LinearMap.id, fun _ => rfl, fun _ => rfl⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap,
    fun d => by simp only [LinearMap.comp_apply, f.map_phi, g.map_phi],
    fun d => by simp only [LinearMap.comp_apply, f.map_monodromy, g.map_monodromy]⟩
  id_comp f := Hom.ext (LinearMap.comp_id _)
  comp_id f := Hom.ext (LinearMap.id_comp _)
  assoc f g h := Hom.ext (LinearMap.comp_assoc _ _ _)

end PhiNModuleCat

namespace FilteredPhiNModule

variable [Subsingleton G] in
/-- A filtered `(φ, N)`-module over `K` (trivial `G`), from `φ`, `N` and the filtration of `D_K`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Remark 6.37(1).
Catalogue: nt-con-tensor-product-of-filtered-n-modules. -/
def mkTrivial (phi : D →ₛₗ[σ] D) (phi_injective : Function.Injective phi)
    (monodromy : D →ₗ[L₀] D) (monodromy_phi : ∀ d, monodromy (phi d) = p • phi (monodromy d))
    (fil : ℤ → Submodule L (L ⊗[L₀] D)) (fil_antitone : Antitone fil)
    (iSup_fil : ⨆ i, fil i = ⊤) (iInf_fil : ⨅ i, fil i = ⊥) : FilteredPhiNModule p σ G L hG D where
  phi := phi
  phi_injective := phi_injective
  monodromy := monodromy
  monodromy_phi := monodromy_phi
  act := PhiNGModule.trivAct G D
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_phi _ _ := rfl
  act_monodromy _ _ := rfl
  fil := fil
  fil_antitone := fil_antitone
  iSup_fil := iSup_fil
  iInf_fil := iInf_fil
  map_mem_fil g i x hx := by
    obtain rfl := Subsingleton.elim g 1
    convert hx using 1
    clear hx
    induction x using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul a d =>
      simp only [PhiNGModule.galoisSemilinear, one_smul, PhiNGModule.trivAct, map_tmul,
        LinearMap.coe_mk, AddHom.coe_mk]
    | add x y hx hy => rw [map_add, hx, hy]

variable [Subsingleton G] (p σ G L hG) in
/-- The rank-one filtered `(φ, N)`-module `(K₀, φ = aσ, N = 0)`, with `Fil^i = D_K` for `i ≤ r`
and `0` for `i > r`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §7.1.4, p. 148.
Catalogue: nt-con-the-rank-1-admissible-filtered-n-module-d-associated-to-k-0. -/
def rankOne (a : L₀) (ha : a ≠ 0) (r : ℤ) : FilteredPhiNModule p σ G L hG L₀ :=
  mkTrivial
    { toFun := fun x => a * σ x
      map_add' := fun x y => by rw [map_add, mul_add]
      map_smul' := fun c x => by rw [smul_eq_mul, smul_eq_mul, map_mul, mul_left_comm] }
    (fun x y h => σ.injective (mul_left_cancel₀ ha h)) 0 (fun _ => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, map_zero, nsmul_zero])
    (fun i => if i ≤ r then ⊤ else ⊥)
    (fun i j hij => by
      by_cases hj : j ≤ r <;> by_cases hi : i ≤ r <;>
        first | omega | simp only [hj, ↓reduceIte, hi, ge_iff_le, Std.le_refl, le_top])
    (eq_top_iff.2 (le_iSup_of_le r (by simp only [Std.le_refl, ↓reduceIte])))
    (eq_bot_iff.2 (iInf_le_of_le (r + 1)
      (by simp only [add_le_iff_nonpos_right, Int.reduceLE, ↓reduceIte, Std.le_refl])))

variable [Subsingleton G] (p σ G L hG) in
/-- The unit object `K₀` of `MF^{φ,N}_K`: `φ = σ`, `N = 0`, `Fil^i = K` for `i ≤ 0`, `0` for
`i > 0`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, p. 135, item (2).
See more: Brinon–Conrad, *CMI Summer School notes on p-adic Hodge theory*, p. 112.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Remark 6.35(2).
Catalogue: nt-con-unit-object-k0-0-of-mf-phi-n-k. -/
def unit : FilteredPhiNModule p σ G L hG L₀ := rankOne p σ G L hG 1 one_ne_zero 0

variable [Subsingleton G] (p σ G L hG) in
/-- `D_λ = (K₀, φ = λσ, N = 0)` for `λ ∈ K₀^×`, with `Fil^r = D_K` for `r ≤ v(λ)`, `0` above (`v`
the normalised valuation `v_p`).
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §7.1.4, p. 148.
Catalogue: nt-con-the-rank-1-admissible-filtered-n-module-d-associated-to-k-0. -/
def ofEigenvalue (v : AddValuation L₀ (WithTop ℤ)) (a : L₀) (ha : a ≠ 0) :
    FilteredPhiNModule p σ G L hG L₀ :=
  rankOne p σ G L hG a ha ((v a).untopD 0)

variable [Subsingleton G] [FiniteDimensional L₀ D₁] [FiniteDimensional L₀ D₂] in
/-- The tensor product `D₁ ⊗_{K₀} D₂` in `MF^{φ,N}_K` (`φ` bijective on both): `φ = φ ⊗ φ`,
`N = N ⊗ 1 + 1 ⊗ N`, and `Fil^i(D_{1K} ⊗_K D_{2K}) = Σ_{a+b=i} Fil^a ⊗ Fil^b`, transported along
`K ⊗ (D₁ ⊗ D₂) ≅ D_{1K} ⊗_K D_{2K}`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Remark 6.37(1).
Catalogue: nt-con-tensor-product-of-filtered-n-modules. -/
def tensor (M₁ : FilteredPhiNModule p σ G L hG D₁) (M₂ : FilteredPhiNModule p σ G L hG D₂)
    (hφ₁ : Function.Bijective M₁.phi) (hφ₂ : Function.Bijective M₂.phi) :
    FilteredPhiNModule p σ G L hG (D₁ ⊗[L₀] D₂) :=
  let e := AlgebraTensorModule.distribBaseChange L₀ L D₁ D₂
  have hanti : Antitone (tensorFil M₁.fil M₂.fil) := fun i j hij =>
    iSup_mono fun a => Submodule.map₂_le_map₂ le_rfl (M₂.fil_antitone (by omega))
  mkTrivial (TensorProduct.map M₁.phi M₂.phi)
    (fun x y h => by
      have key : ∀ z, TensorProduct.map (M₁.phiInv hφ₁) (M₂.phiInv hφ₂)
          (TensorProduct.map M₁.phi M₂.phi z) = z := fun z => by
        induction z using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | tmul a b =>
          rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
          exact congrArg₂ (· ⊗ₜ ·) (Function.leftInverse_surjInv hφ₁ a)
            (Function.leftInverse_surjInv hφ₂ b)
        | add z z' hz hz' => simp only [map_add, hz, hz']
      rw [← key x, ← key y, h])
    (M₁.monodromy.rTensor D₂ + M₂.monodromy.lTensor D₁)
    (fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero, smul_zero]
      | tmul a b =>
        simp only [map_tmul, LinearMap.add_apply, LinearMap.rTensor_tmul, M₁.monodromy_phi,
          LinearMap.lTensor_tmul, M₂.monodromy_phi, tmul_smul, smul_tmul', map_add, smul_add]
      | add z z' hz hz' => simp only [map_add, hz, hz', smul_add])
    (fun i => (tensorFil M₁.fil M₂.fil i).comap e.toLinearMap)
    (fun i j hij => Submodule.comap_mono (hanti hij))
    (by
      have hex₁ : ∀ x : L ⊗[L₀] D₁, ∃ a, x ∈ M₁.fil a := fun x =>
        (Submodule.mem_iSup_of_directed _ M₁.fil_antitone.directed_le).1
          (by rw [M₁.iSup_fil]; exact Submodule.mem_top)
      have hex₂ : ∀ y : L ⊗[L₀] D₂, ∃ b, y ∈ M₂.fil b := fun y =>
        (Submodule.mem_iSup_of_directed _ M₂.fil_antitone.directed_le).1
          (by rw [M₂.iSup_fil]; exact Submodule.mem_top)
      refine eq_top_iff.2 fun z _ => ?_
      obtain ⟨i, hi⟩ : ∃ i, e z ∈ tensorFil M₁.fil M₂.fil i := by
        generalize e z = w
        induction w using TensorProduct.induction_on with
        | zero => exact ⟨0, zero_mem _⟩
        | tmul x y =>
          obtain ⟨a, ha⟩ := hex₁ x
          obtain ⟨b, hb⟩ := hex₂ y
          exact ⟨a + b, Submodule.mem_iSup_of_mem a
            (Submodule.apply_mem_map₂ _ ha (by simpa only [add_sub_cancel_left] using hb))⟩
        | add w w' hw hw' =>
          obtain ⟨i, hi⟩ := hw
          obtain ⟨j, hj⟩ := hw'
          exact ⟨min i j, add_mem (hanti (min_le_left i j) hi) (hanti (min_le_right i j) hj)⟩
      exact Submodule.mem_iSup_of_mem i (Submodule.mem_comap.2 hi))
    (by
      obtain ⟨_, ⟨i₁, rfl⟩, hmin₁⟩ := (wellFounded_lt (α := Submodule L (L ⊗[L₀] D₁))).has_min
        (Set.range M₁.fil) ⟨_, 0, rfl⟩
      obtain ⟨_, ⟨i₂, rfl⟩, hmin₂⟩ := (wellFounded_lt (α := Submodule L (L ⊗[L₀] D₂))).has_min
        (Set.range M₂.fil) ⟨_, 0, rfl⟩
      have h₁ : M₁.fil i₁ = ⊥ := by
        rw [← M₁.iInf_fil]
        refine le_antisymm (le_iInf fun k => ?_) (iInf_le _ _)
        rcases le_total i₁ k with h | h <;> have := M₁.fil_antitone h <;>
          first | exact this | exact (eq_of_le_of_not_lt this (hmin₁ _ ⟨k, rfl⟩)).ge
      have h₂ : M₂.fil i₂ = ⊥ := by
        rw [← M₂.iInf_fil]
        refine le_antisymm (le_iInf fun k => ?_) (iInf_le _ _)
        rcases le_total i₂ k with h | h <;> have := M₂.fil_antitone h <;>
          first | exact this | exact (eq_of_le_of_not_lt this (hmin₂ _ ⟨k, rfl⟩)).ge
      have h0 : tensorFil M₁.fil M₂.fil (i₁ + i₂) = ⊥ := eq_bot_iff.2 (iSup_le fun a => by
        rcases le_or_gt i₁ a with h | h
        · simp only [eq_bot_iff.2 ((M₁.fil_antitone h).trans h₁.le), Submodule.map₂_bot_left,
            Std.le_refl]
        · simp only [eq_bot_iff.2 ((M₂.fil_antitone (by omega : i₂ ≤ i₁ + i₂ - a)).trans h₂.le),
            Submodule.map₂_bot_right, Std.le_refl])
      refine eq_bot_iff.2 (iInf_le_of_le (i₁ + i₂) fun z hz => ?_)
      simpa only [Submodule.mem_bot, h0, Submodule.comap_bot, LinearEquiv.ker] using hz)

variable [Subsingleton G] [FiniteDimensional L₀ D] in
/-- The dual `D*` in `MF^{φ,N}_K` (`φ` bijective): the dual `(φ, N)`-module, with
`(D*)_K = L(D_K, K)` and `Fil^i (D*)_K = (Fil^{1-i} D_K)^⊥`, i.e. `dualFil`, transported along
`K ⊗ L(D, K₀) ≅ L(D_K, K)`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, p. 135, item (3).
Catalogue: nt-con-dual-filtered-n-module. -/
def dual (M : FilteredPhiNModule p σ G L hG D) (hφ : Function.Bijective M.phi) :
    FilteredPhiNModule p σ G L hG (Module.Dual L₀ D) :=
  let e := (TensorProduct.isBaseChange L₀ D L).toDualBaseChange
  have hu : ∀ {a b : ℤ}, a ≤ b → (unitFil b : Submodule L L) ≤ unitFil a := fun {a b} h => by
    unfold unitFil; split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  mkTrivial (M.toPhiNGModule.dual hφ).phi (M.toPhiNGModule.dual hφ).phi_injective
    (M.toPhiNGModule.dual hφ).monodromy (M.toPhiNGModule.dual hφ).monodromy_phi
    (fun i => (dualFil M.fil i).comap e.toLinearMap)
    (fun i j hij => Submodule.comap_mono
      (iInf_mono fun k => iInf₂_mono fun x _ => Submodule.comap_mono (hu (by omega))))
    (by
      obtain ⟨_, ⟨j₁, rfl⟩, hmin⟩ := (wellFounded_lt (α := Submodule L (L ⊗[L₀] D))).has_min
        (Set.range M.fil) ⟨_, 0, rfl⟩
      have h₁ : M.fil j₁ = ⊥ := by
        rw [← M.iInf_fil]
        refine le_antisymm (le_iInf fun k => ?_) (iInf_le _ _)
        rcases le_total j₁ k with h | h <;> have := M.fil_antitone h <;>
          first | exact this | exact (eq_of_le_of_not_lt this (hmin _ ⟨k, rfl⟩)).ge
      refine eq_top_iff.2 (le_iSup_of_le (1 - j₁) fun z _ => ?_)
      simp only [Submodule.mem_comap, dualFil, homFil, Submodule.mem_iInf]
      intro k x hx
      rcases lt_or_ge k j₁ with h | h
      · simp only [unitFil, show 1 - j₁ + k ≤ 0 by omega, ↓reduceIte, LinearEquiv.coe_coe,
          LinearMap.applyₗ_apply_apply, Submodule.mem_top]
      · rw [eq_bot_iff.2 ((M.fil_antitone h).trans h₁.le), Submodule.mem_bot] at hx
        simp only [hx, map_zero, LinearEquiv.coe_coe, LinearMap.zero_apply, zero_mem])
    (eq_bot_iff.2 fun z hz => by
      rw [Submodule.mem_iInf] at hz
      refine (Submodule.mem_bot L).2 (e.map_eq_zero_iff.1 (LinearMap.ext fun x => ?_))
      obtain ⟨j, hj⟩ := (Submodule.mem_iSup_of_directed _ M.fil_antitone.directed_le).1
        (show x ∈ ⨆ i, M.fil i by rw [M.iSup_fil]; exact Submodule.mem_top)
      have := hz (1 - j)
      simp only [Submodule.mem_comap, dualFil, homFil, Submodule.mem_iInf] at this
      simpa only [LinearMap.zero_apply, unitFil, sub_add_cancel, Int.reduceLE, ↓reduceIte,
        LinearEquiv.coe_coe, LinearMap.applyₗ_apply_apply, Submodule.mem_bot] using this j x hj)

/-- A sub-object `D'` of a filtered `(φ, N)`-module `D`: a `K₀`-subspace stable under `φ`, `N`
(and `G`), with the induced filtration `Subobject.fil`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, p. 138, unnumbered.
Catalogue: nt-def-sub-object-of-a-filtered-n-module. -/
structure Subobject (M : FilteredPhiNModule p σ G L hG D) where
  /-- The subspace `D' ⊆ D`. -/
  carrier : Submodule L₀ D
  phi_mem : ∀ d ∈ carrier, M.phi d ∈ carrier
  monodromy_mem : ∀ d ∈ carrier, M.monodromy d ∈ carrier
  act_mem : ∀ g, ∀ d ∈ carrier, M.act g d ∈ carrier

/-- The induced filtration `Fil^i D'_K = Fil^i D_K ∩ D'_K` of a sub-object, inside `D_K`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, p. 138, unnumbered.
Catalogue: nt-def-sub-object-of-a-filtered-n-module. -/
def Subobject.fil {M : FilteredPhiNModule p σ G L hG D} (W : M.Subobject) (i : ℤ) :
    Submodule L (L ⊗[L₀] D) :=
  W.carrier.baseChange L ⊓ M.fil i

/-- A morphism of filtered `(φ, N)`-modules: a `K₀`-linear map commuting with `φ`, `N` (and `G`)
whose base change to `K` preserves the filtrations.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, p. 138, unnumbered.
Catalogue: nt-not-category-of-weakly-admissible-filtered-n-modules. -/
@[ext]
structure Hom (M₁ : FilteredPhiNModule p σ G L hG D₁) (M₂ : FilteredPhiNModule p σ G L hG D₂) where
  /-- The underlying `K₀`-linear map. -/
  toLinearMap : D₁ →ₗ[L₀] D₂
  map_phi : ∀ d, toLinearMap (M₁.phi d) = M₂.phi (toLinearMap d)
  map_monodromy : ∀ d, toLinearMap (M₁.monodromy d) = M₂.monodromy (toLinearMap d)
  map_act : ∀ g d, toLinearMap (M₁.act g d) = M₂.act g (toLinearMap d)
  map_fil : ∀ i, ∀ x ∈ M₁.fil i, toLinearMap.baseChange L x ∈ M₂.fil i

variable [Subsingleton G] in
variable (p) in
/-- `D_{λ₁,α} = ℚ_p e₁ ⊕ ℚ_p e₂` over `K = ℚ_p`: `φ e₁ = λ₁ e₁`, `φ e₂ = pλ₁ e₂`, `N e₁ = 0`,
`N e₂ = e₁`, `Fil^i = D` (`i ≤ 0`), `ℚ_p(e₂ + α e₁)` (`1 ≤ i ≤ 2v_p(λ₁) + 1`), `0` above.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §7.1.5, p. 150.
Catalogue: nt-con-the-rank-2-filtered-n-module-d-1-with-n-0-over-q-p. -/
def rankTwo [Fact p.Prime] [MulSemiringAction G ℚ_[p]]
    {hGp : ∀ (g : G) (a : ℚ_[p]), algebraMap ℚ_[p] ℚ_[p] (g • a) = g • algebraMap ℚ_[p] ℚ_[p] a}
    (a α : ℚ_[p]) (ha : a ≠ 0) :
    FilteredPhiNModule p (RingHom.id ℚ_[p]) G ℚ_[p] hGp (ℚ_[p] × ℚ_[p]) :=
  mkTrivial ((a • LinearMap.id).prodMap (((p : ℚ_[p]) * a) • LinearMap.id))
    (fun x y h => by
      have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
      simp only [LinearMap.prodMap_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
        Prod.mk.injEq] at h
      exact Prod.ext (mul_left_cancel₀ ha h.1) (mul_left_cancel₀ (mul_ne_zero hp ha) h.2))
    (LinearMap.inl ℚ_[p] ℚ_[p] ℚ_[p] ∘ₗ LinearMap.snd ℚ_[p] ℚ_[p] ℚ_[p])
    (fun d => by
      ext
      · simp only [LinearMap.prodMap_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
          smul_eq_mul, LinearMap.coe_comp, LinearMap.coe_inl, LinearMap.coe_snd,
          Function.comp_apply, mul_zero, Prod.smul_mk, nsmul_eq_mul]
        ring
      · simp only [LinearMap.prodMap_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
          smul_eq_mul, LinearMap.coe_comp, LinearMap.coe_inl, LinearMap.coe_snd,
          Function.comp_apply, mul_zero, Prod.smul_mk, nsmul_eq_mul])
    (fun i => if i ≤ 0 then ⊤ else if i ≤ 2 * a.valuation + 1 then
      Submodule.span ℚ_[p] {(1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] (α, (1 : ℚ_[p]))} else ⊥)
    (fun i j hij => by
      (try dsimp only)
      split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega)
    (eq_top_iff.2 (le_iSup_of_le 0 (by simp only [Std.le_refl, ↓reduceIte])))
    (eq_bot_iff.2 (iInf_le_of_le (max 1 (2 * a.valuation + 2)) (by
      split_ifs <;> first | omega | exact le_rfl)))

end FilteredPhiNModule

variable (p σ G L hG) in
/-- The category `MF^{φ,N}_{L/K}` of finite-dimensional filtered `(φ, N, G)`-modules (for `G`
trivial, `MF^{φ,N}_K`): objects are bundled `FilteredPhiNModule`s, morphisms `Hom`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, p. 138, unnumbered.
Catalogue: nt-not-category-of-weakly-admissible-filtered-n-modules. -/
structure FilteredPhiNModuleCat where
  /-- The underlying `K₀`-space. -/
  carrier : Type u
  [isAddCommGroup : AddCommGroup carrier]
  [isModule : Module L₀ carrier]
  [isFiniteDimensional : FiniteDimensional L₀ carrier]
  /-- The filtered `(φ, N, G)`-structure. -/
  str : FilteredPhiNModule p σ G L hG carrier

namespace FilteredPhiNModuleCat

attribute [instance] isAddCommGroup isModule isFiniteDimensional

/-- `MF^{φ,N}_{L/K}` is a category: composition and identities of underlying linear maps.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, p. 138, unnumbered.
Catalogue: nt-not-category-of-weakly-admissible-filtered-n-modules. -/
instance : CategoryTheory.Category (FilteredPhiNModuleCat p σ G L hG) where
  Hom X Y := FilteredPhiNModule.Hom X.str Y.str
  id X := ⟨LinearMap.id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
    fun i x hx => by rw [LinearMap.baseChange_id]; exact hx⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap,
    fun d => by simp only [LinearMap.comp_apply, f.map_phi, g.map_phi],
    fun d => by simp only [LinearMap.comp_apply, f.map_monodromy, g.map_monodromy],
    fun g' d => by simp only [LinearMap.comp_apply, f.map_act, g.map_act],
    fun i x hx => by rw [LinearMap.baseChange_comp]; exact g.map_fil i _ (f.map_fil i x hx)⟩
  id_comp f := FilteredPhiNModule.Hom.ext (LinearMap.comp_id _)
  comp_id f := FilteredPhiNModule.Hom.ext (LinearMap.id_comp _)
  assoc f g h := FilteredPhiNModule.Hom.ext (LinearMap.comp_assoc _ _ _)

variable (p σ G L hG) in
/-- Weak admissibility as a property of objects of `MF^{φ,N}_{L/K}` (`v` the valuation `v_p`).
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, p. 138, unnumbered.
Catalogue: nt-not-category-of-weakly-admissible-filtered-n-modules. -/
def weaklyAdmissible [TopologicalSpace G] (v : AddValuation L₀ (WithTop ℤ)) :
    CategoryTheory.ObjectProperty (FilteredPhiNModuleCat p σ G L hG) :=
  fun X => X.str.IsWeaklyAdmissible v

variable (p σ G L hG) in
/-- `MF^{ad}_K(φ, N)`: the full subcategory of weakly admissible filtered `(φ, N)`-modules.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, p. 138, unnumbered.
Catalogue: nt-not-category-of-weakly-admissible-filtered-n-modules. -/
abbrev WeaklyAdmissible [TopologicalSpace G] (v : AddValuation L₀ (WithTop ℤ)) :=
  (weaklyAdmissible p σ G L hG v).FullSubcategory

end FilteredPhiNModuleCat

variable (p σ G L hG D) in
/-- A filtered `(φ, N, Gal(K'/K))`-module over `K` (`L = K'`, `L₀ = K₀'`, `G = Gal(K'/K)`): a
finite-dimensional `(φ, N, G)`-module `D'` with a filtration of the `K`-space `(K' ⊗_{K₀'} D')^G`
(decreasing, separated, exhausting the invariants).
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Definition 6.61.
Catalogue: nt-def-filtered-n-g-module. -/
structure FilteredPhiNGModule (K : Type*) [Field K] [Algebra K L] extends PhiNGModule p σ G D where
  finiteDimensional : FiniteDimensional L₀ D
  /-- The filtration `Fil^i` of the invariants, as `K`-subspaces of `K' ⊗_{K₀'} D'`. -/
  fil : ℤ → Submodule K (RestrictScalars K L (L ⊗[L₀] D))
  fil_antitone : Antitone fil
  mem_invariants : ∀ i, ∀ x ∈ fil i, ∀ g : G,
    TensorProduct.map (PhiNGModule.galoisSemilinear L hG g) (act g) x = x
  exists_mem_fil : ∀ x : L ⊗[L₀] D,
    (∀ g : G, TensorProduct.map (PhiNGModule.galoisSemilinear L hG g) (act g) x = x) →
      ∃ i, x ∈ fil i
  iInf_fil : ⨅ i, fil i = ⊥
