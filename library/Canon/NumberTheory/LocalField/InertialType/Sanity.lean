import Canon.NumberTheory.LocalField.InertialType
import Mathlib.GroupTheory.SemidirectProduct

open Polynomial FiniteField Matrix

namespace InertialTypeSanity

/-- The residue field `F₂`. -/
abbrev K2 : Type := ZMod 2

/-- `F̄₂`. -/
abbrev Ω2 : Type := AlgebraicClosure (ZMod 2)

/-- The geometric Frobenius of `F̄₂/F₂`. -/
noncomputable abbrev frob : Gal(Ω2/K2) := geomFrobenius K2 Ω2

/-- `2 ∈ GL_1(ℚ)`. -/
noncomputable def two1 : GL (Fin 1) ℚ := GeneralLinearGroup.scalar (Fin 1) (Units.mk0 2 two_ne_zero)

/-- `diag(2, 1/2) ∈ GL_2(ℚ)`. -/
noncomputable def diagD : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![2, 0; 0, 1 / 2] (by norm_num [Matrix.det_fin_two_of])

/-- The swap `[[0, 1], [1, 0]] ∈ GL_2(ℚ)`. -/
noncomputable def swapS : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by norm_num [Matrix.det_fin_two_of])

/-- Model `D`: `G = ℤ × ℤ` (discrete). -/
abbrev GD : Type := Multiplicative ℤ × Multiplicative ℤ

/-- `π(a, m) = Fᵐ` on `GD`. -/
noncomputable abbrev πD : GD →* Gal(Ω2/K2) := (zpowersHom _ frob).comp (MonoidHom.snd _ _)

/-- The first coordinate on `W_K` (model `D`). -/
noncomputable def fstW : πD.weilGroup →* Multiplicative ℤ :=
  (MonoidHom.fst _ _).comp πD.weilGroup.subtype

/-- The first coordinate on `I_K` (model `D`). -/
noncomputable def fstI : πD.ker.subgroupOf πD.weilGroup →* Multiplicative ℤ :=
  fstW.comp (Subgroup.subtype _)

/-- `χ_D(a, 0) = 2ᵃ ∈ GL_1(ℚ)`. -/
noncomputable def chiD : πD.ker.subgroupOf πD.weilGroup →* GL (Fin 1) ℚ :=
  (zpowersHom _ two1).comp fstI

/-- `τ_D(a, 0) = diag(2, 1/2)ᵃ ∈ GL_2(ℚ)`. -/
noncomputable def tauD : πD.ker.subgroupOf πD.weilGroup →* GL (Fin 2) ℚ :=
  (zpowersHom _ diagD).comp fstI

/-- `τ_D' = S τ_D S⁻¹`, i.e. `τ_D'(a, 0) = diag(1/2, 2)ᵃ`. -/
noncomputable def tauD' : πD.ker.subgroupOf πD.weilGroup →* GL (Fin 2) ℚ :=
  ((MulAut.conj swapS).toMonoidHom.comp (zpowersHom _ diagD)).comp fstI

/-- The element `(1, 0)` of `I_K` (model `D`). -/
noncomputable def σD : πD.ker.subgroupOf πD.weilGroup :=
  ⟨⟨(Multiplicative.ofAdd 1, 1), ⟨1, by simp⟩⟩,
    Subgroup.mem_subgroupOf.mpr (MonoidHom.mem_ker.mpr (by simp))⟩

/-- Model `I`: `G = ℤ ⋊[1] ℤ = ℤ × ℤ`. -/
abbrev GI : Type :=
  Multiplicative ℤ ⋊[(1 : Multiplicative ℤ →* MulAut (Multiplicative ℤ))] Multiplicative ℤ

/-- The indiscrete topology on `GI`. -/
instance : TopologicalSpace GI := ⊤

/-- `π(a, m) = Fᵐ` on `GI`. -/
noncomputable abbrev πI : GI →* Gal(Ω2/K2) := (zpowersHom _ frob).comp SemidirectProduct.rightHom

/-- `ρ_I(a, m) = 2ᵃ` on `GI`. -/
noncomputable def rhoI : GI →* GL (Fin 1) ℚ :=
  SemidirectProduct.lift (zpowersHom _ two1) 1 fun g => by ext; simp

/-- `χ_I = ρ_I|_{I_K}`. -/
noncomputable def chiI : πI.ker.subgroupOf πI.weilGroup →* GL (Fin 1) ℚ :=
  (rhoI.comp πI.weilGroup.subtype).comp (Subgroup.subtype _)

/-- The element `(1, 0)` of `I_K` (model `I`). -/
noncomputable def σI : πI.ker.subgroupOf πI.weilGroup :=
  ⟨⟨SemidirectProduct.inl (Multiplicative.ofAdd 1), ⟨1, by simp⟩⟩,
    Subgroup.mem_subgroupOf.mpr (MonoidHom.mem_ker.mpr (by simp))⟩

/-- The inversion action of `ℤ` on `ℤ`. -/
noncomputable def φInv : Multiplicative ℤ →* MulAut (Multiplicative ℤ) :=
  zpowersHom _ (MulEquiv.inv (Multiplicative ℤ))

/-- Model `S`: `G = ℤ ⋊ ℤ`, the second factor acting on the first by inversion. -/
abbrev GS : Type := Multiplicative ℤ ⋊[φInv] Multiplicative ℤ

/-- The discrete topology on `GS`. -/
instance : TopologicalSpace GS := ⊥

instance : DiscreteTopology GS := ⟨rfl⟩

/-- `π(a, m) = Fᵐ` on `GS`. -/
noncomputable abbrev πS : GS →* Gal(Ω2/K2) := (zpowersHom _ frob).comp SemidirectProduct.rightHom

/-- The Frobenius lift `(0, 1) ∈ W_K` (model `S`). -/
noncomputable def ϕS : πS.weilGroup :=
  ⟨SemidirectProduct.inr (Multiplicative.ofAdd 1), ⟨Multiplicative.ofAdd 1, by simp⟩⟩

/-- The element `(1, 0)` of `I_K` (model `S`). -/
noncomputable def σS : πS.ker.subgroupOf πS.weilGroup :=
  ⟨⟨SemidirectProduct.inl (Multiplicative.ofAdd 1), ⟨1, by simp⟩⟩,
    Subgroup.mem_subgroupOf.mpr (MonoidHom.mem_ker.mpr (by simp))⟩

section

variable {k : Type*} [Field k] [Fintype k] {Ω : Type*} [Field Ω] [Algebra k Ω]
  [Algebra.IsAlgebraic k Ω] {G : Type*} [Group G] [TopologicalSpace G]

/-- The class of an inertial representation. -/
def cls {π : G →* Gal(Ω/k)} {E : Type*} [Field E] {n : ℕ}
    (τ : π.ker.subgroupOf π.weilGroup →* GL (Fin n) E) (h : IsInertialType τ) :
    InertialType π E n :=
  Quot.mk _ ⟨τ, h⟩

end

/-- The geometric Frobenius of `F̄₂/F₂` has infinite order. -/
theorem zpowersHom_frob_injective : Function.Injective (zpowersHom Gal(Ω2/K2) frob) := by
  have hφ : ¬IsOfFinOrder (frobeniusAlgEquivOfAlgebraic K2 Ω2) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    rintro ⟨n, hn, h⟩
    refine Set.infinite_univ (α := Ω2) ((finite_setOfPred_isRoot
      (X_pow_card_pow_sub_X_ne_zero Ω2 (p := Fintype.card K2) hn.ne' Fintype.one_lt_card)).subset
      fun x _ => ?_)
    have hx := DFunLike.congr_fun h x
    rw [AlgEquiv.coe_pow, coe_frobeniusAlgEquivOfAlgebraic_iterate, AlgEquiv.one_apply] at hx
    simp only [IsRoot.def, eval_sub, eval_pow, eval_X, Set.mem_ofPred_eq, hx, sub_self]
  have hF : ¬IsOfFinOrder frob := by
    rw [show frob = (frobeniusAlgEquivOfAlgebraic K2 Ω2)⁻¹ from rfl, isOfFinOrder_inv_iff]
    exact hφ
  exact fun a b hab => Multiplicative.toAdd.injective
    (injective_zpow_iff_not_isOfFinOrder.mpr hF (by simpa only [zpowersHom_apply] using hab))

/-- In a semidirect product mapped to `⟨F⟩` by the second factor, the kernel lies in the first
factor. -/
theorem right_eq_one_of_mem_ker {φ : Multiplicative ℤ →* MulAut (Multiplicative ℤ)}
    (g : Multiplicative ℤ ⋊[φ] Multiplicative ℤ)
    (hg : ((zpowersHom Gal(Ω2/K2) frob).comp SemidirectProduct.rightHom) g = 1) :
    g.right = 1 := by
  apply zpowersHom_frob_injective
  rw [map_one]
  exact hg

/-- `2 ≠ 1` in `GL_1(ℚ)`. -/
theorem two1_ne_one : two1 ≠ 1 := by
  intro h
  have h1 := congrArg (fun A : GL (Fin 1) ℚ => ((A : Matrix (Fin 1) (Fin 1) ℚ) 0 0)) h
  norm_num [two1] at h1

/-- `diag(2, 1/2) ≠ 1` in `GL_2(ℚ)`. -/
theorem diagD_ne_one : diagD ≠ 1 := by
  intro h
  have h1 := congrArg (fun A : GL (Fin 2) ℚ => ((A : Matrix (Fin 2) (Fin 2) ℚ) 0 0)) h
  norm_num [diagD] at h1

/-- The first coordinate on `I_K` (model `S`): a homomorphism, since `I_K` lies in the first
factor. -/
noncomputable def leftS : πS.ker.subgroupOf πS.weilGroup →* Multiplicative ℤ where
  toFun σ := σ.1.1.left
  map_one' := rfl
  map_mul' a b := by
    change (a.1.1 * b.1.1).left = a.1.1.left * b.1.1.left
    rw [SemidirectProduct.mul_left,
      right_eq_one_of_mem_ker a.1.1 (Subgroup.mem_subgroupOf.mp a.2), map_one, MulAut.one_apply]

/-- `χ_S(a, 0) = 2ᵃ ∈ GL_1(ℚ)`. -/
noncomputable def chiS : πS.ker.subgroupOf πS.weilGroup →* GL (Fin 1) ℚ :=
  (zpowersHom _ two1).comp leftS

section

variable {k : Type*} [Field k] [Fintype k] {Ω : Type*} [Field Ω] [Algebra k Ω]
  [Algebra.IsAlgebraic k Ω] {G : Type*} [Group G] [TopologicalSpace G]

/-- The trivial representation of `I_K` is an inertial type, in every dimension. -/
theorem isInertialType_one (π : G →* Gal(Ω/k)) (E : Type*) [Field E] (n : ℕ) :
    IsInertialType (1 : π.ker.subgroupOf π.weilGroup →* GL (Fin n) E) := by
  exact ⟨⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ => rfl⟩, 1, fun _ => rfl⟩

/-- There is exactly one inertial type of dimension `0`. -/
theorem inertialType_zero_subsingleton (π : G →* Gal(Ω/k)) (E : Type*) [Field E] :
    Subsingleton (InertialType π E 0) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := Quot.exists_rep x
  obtain ⟨b, rfl⟩ := Quot.exists_rep y
  exact Quot.sound ⟨1, fun _ => Units.ext (Matrix.ext fun i _ => i.elim0)⟩

end

/-- In model `D` (discrete), every representation of `I_K` through the first coordinate is an
inertial type. -/
theorem isInertialType_comp_fstI {n : ℕ} (f : Multiplicative ℤ →* GL (Fin n) ℚ) :
    IsInertialType (f.comp fstI) :=
  ⟨⟨{1}, isOpen_discrete _, rfl, fun σ hσ => by
    rw [MonoidHom.comp_apply, show fstI σ = 1 from congrArg Prod.fst hσ, map_one]⟩,
    f.comp fstW, fun _ => rfl⟩

/-- The character `χ_D(a, 0) = 2ᵃ` is an inertial type (model `D`). -/
theorem isInertialType_chiD : IsInertialType chiD := isInertialType_comp_fstI _

/-- The character `χ_S(a, 0) = 2ᵃ` of model `S` has open kernel but is NOT an inertial type: it
does not extend to `W_K`, the Frobenius conjugating it to its inverse. -/
theorem not_isInertialType_chiS : ¬IsInertialType chiS := by
  rintro ⟨-, ρ, hρ⟩
  have hconj : ϕS * σS.1 * ϕS⁻¹ = σS.1⁻¹ := by
    apply Subtype.ext
    change (SemidirectProduct.inr (Multiplicative.ofAdd 1) *
        SemidirectProduct.inl (Multiplicative.ofAdd 1) *
        (SemidirectProduct.inr (Multiplicative.ofAdd 1))⁻¹ : GS) =
      (SemidirectProduct.inl (Multiplicative.ofAdd 1))⁻¹
    rfl
  have hd := congrArg (fun w => GeneralLinearGroup.det (ρ w)) hconj
  simp only [map_mul, map_inv, mul_inv_cancel_comm] at hd
  have hσ : chiS σS = two1 := by simp [chiS, leftS, σS]
  rw [hρ σS, hσ, two1, GeneralLinearGroup.det_scalar] at hd
  have h2 := congrArg Units.val hd
  norm_num [Units.val_pow_eq_pow_val] at h2

/-- The character `χ_I(a, 0) = 2ᵃ` of model `I` (indiscrete) extends to `W_K` but is NOT an
inertial type: it does not have open kernel, the only open `U ∋ 1` of `GI` being `GI`. -/
theorem not_isInertialType_chiI : ¬IsInertialType chiI := by
  rintro ⟨⟨U, hU, h1, hτ⟩, -⟩
  rcases (TopologicalSpace.isOpen_top_iff U).mp hU with rfl | rfl
  · exact h1
  · have h2 : chiI σI = two1 := by simp [chiI, σI, rhoI]
    exact two1_ne_one (h2 ▸ hτ σI (Set.mem_univ _))

/-- Conjugate representations have the same inertial type: `τ_D` and `τ_D' = S τ_D S⁻¹` (which
differ as homomorphisms) give the same class. -/
theorem cls_tauD_eq_cls_tauD' :
    cls tauD (isInertialType_comp_fstI _) = cls tauD' (isInertialType_comp_fstI _) :=
  Quot.sound ⟨swapS, fun _ => rfl⟩

/-- The inertial type of `τ_D(a, 0) = diag(2, 1/2)ᵃ` (of determinant `1`) is not the trivial
one. -/
theorem cls_one_ne_cls_tauD :
    cls (1 : πD.ker.subgroupOf πD.weilGroup →* GL (Fin 2) ℚ) (isInertialType_one πD ℚ 2) ≠
      cls tauD (isInertialType_comp_fstI _) := by
  intro h
  let P : InertialType πD ℚ 2 → Prop := Quot.lift (fun x => ∀ σ, x.1 σ = 1) (by
    rintro a b ⟨A, hA⟩
    apply propext
    constructor
    · intro ha σ
      rw [hA, ha, mul_one, mul_inv_cancel]
    · intro hb σ
      have h' := hA σ
      rw [hb σ] at h'
      calc a.1 σ = A⁻¹ * (A * a.1 σ * A⁻¹) * A := by group
        _ = 1 := by rw [← h']; group)
  have h1 : P (cls 1 (isInertialType_one πD ℚ 2)) := fun _ => rfl
  rw [h] at h1
  have h2 : tauD σD = diagD := by simp [tauD, fstI, fstW, σD]
  exact diagD_ne_one (h2 ▸ h1 σD)

end InertialTypeSanity
