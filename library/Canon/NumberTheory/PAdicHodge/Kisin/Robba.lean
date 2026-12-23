import Canon.NumberTheory.PAdicHodge.Kisin.PhiNabla
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section

open Filter Topology TensorProduct CategoryTheory Module

universe u

/-- An object of `Mod^φ_{/A}`, for `A` a commutative ring with an endomorphism `φ`. It is a finite
free `A`-module `M` with a `φ`-semilinear `φ_M` whose linearization `φ^*M → M` is an isomorphism,
i.e. (free modules of equal finite rank) is surjective: `A · φ_M(M) = M`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.3.2.
Catalogue: nt-def-categories-mod-phi-r-and-mod-phi-r-b-of-phi-modules-over-the. -/
structure PhiModuleOver (A : Type u) [CommRing A] (φ : A →+* A) where
  /-- The underlying module `M`. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module A carrier]
  [free : Module.Free A carrier]
  [finite : Module.Finite A carrier]
  /-- The Frobenius `φ_M`. -/
  phi : carrier →ₛₗ[φ] carrier
  span_range_phi : Submodule.span A (Set.range phi) = ⊤

attribute [instance] PhiModuleOver.addCommGroup PhiModuleOver.module PhiModuleOver.free
  PhiModuleOver.finite

/-- A morphism of `Mod^φ_{/A}`: an `A`-linear map commuting with `φ`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.3.2.
Catalogue: nt-def-categories-mod-phi-r-and-mod-phi-r-b-of-phi-modules-over-the. -/
@[ext] structure PhiModuleOver.Hom {A : Type u} [CommRing A] {φ : A →+* A}
    (M N : PhiModuleOver A φ) where
  /-- The underlying `A`-linear map. -/
  toLinearMap : M.carrier →ₗ[A] N.carrier
  map_phi : ∀ m, toLinearMap (M.phi m) = N.phi (toLinearMap m)

/-- The category `Mod^φ_{/A}`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.3.2.
Catalogue: nt-def-categories-mod-phi-r-and-mod-phi-r-b-of-phi-modules-over-the. -/
instance {A : Type u} [CommRing A] {φ : A →+* A} : Category (PhiModuleOver A φ) where
  Hom := PhiModuleOver.Hom
  id M := ⟨LinearMap.id, fun _ => rfl⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap, fun m => by
    simp only [LinearMap.comp_apply, f.map_phi, g.map_phi]⟩
  id_comp f := PhiModuleOver.Hom.ext (LinearMap.comp_id _)
  comp_id f := PhiModuleOver.Hom.ext (LinearMap.id_comp _)
  assoc f g h := PhiModuleOver.Hom.ext (LinearMap.comp_assoc _ _ _)

namespace PowerSeries.openUnitDiscAlgebra

variable (K₀ : Type u) [NormedField K₀] [IsUltrametricDist K₀]

local notation "𝒪" => openUnitDiscAlgebra K₀

/-- The bi-infinite series `Σ_{n ∈ ℤ} aₙ uⁿ` over `K₀` converging on an annulus `r < |u| < 1`: for
some `r ∈ (0, 1)`, `|aₙ| ρⁿ → 0` as `|n| → ∞` for every `ρ ∈ (r, 1)`. A `K₀`-subspace of `ℤ → K₀`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §10.3, p. 164, prose.
Catalogue: nt-con-robba-ring. -/
def robbaSeries : Submodule K₀ (ℤ → K₀) where
  carrier := {a | ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ ρ ∈ Set.Ioo r 1,
    Tendsto (fun n : ℤ => ‖a n‖ * ρ ^ n) cofinite (𝓝 0)}
  add_mem' := by
    rintro a b ⟨r, hr, ha⟩ ⟨s, hs, hb⟩
    refine ⟨max r s, ⟨lt_max_of_lt_left hr.1, max_lt hr.2 hs.2⟩, fun ρ hρ => ?_⟩
    have h0 : 0 < ρ := hr.1.trans ((le_max_left r s).trans_lt hρ.1)
    have hab := (ha ρ ⟨(le_max_left r s).trans_lt hρ.1, hρ.2⟩).add
      (hb ρ ⟨(le_max_right r s).trans_lt hρ.1, hρ.2⟩)
    rw [add_zero] at hab
    refine squeeze_zero (fun n => mul_nonneg (norm_nonneg _) (zpow_nonneg h0.le n)) (fun n => ?_)
      hab
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (zpow_nonneg h0.le n)
  zero_mem' := ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun ρ _ => by
    simp only [Pi.zero_apply, norm_zero, zero_mul]
    exact tendsto_const_nhds⟩
  smul_mem' c := by
    rintro a ⟨r, hr, ha⟩
    exact ⟨r, hr, fun ρ hρ => by
      simpa only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc, Int.cofinite_eq, tendsto_sup,
        mul_zero] using (ha ρ hρ).const_mul ‖c‖⟩

/-- The Robba ring `R = colim_{r → 1⁻} 𝒪_{r<|u|<1}` over `K₀`, with `𝒪 ⊆ R`, as the ring of
series of `robbaSeries`: a ring with an injective `K₀`-linear coefficient map onto `robbaSeries`,
product the convolution `(fg)ₙ = Σᵢ fᵢ g_{n-i}`, and `𝒪 → R` the inclusion `Σ aₙ uⁿ ↦ Σ aₙ uⁿ`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §10.3, p. 164, prose.
Catalogue: nt-con-robba-ring. -/
structure RobbaRing where
  /-- The underlying ring `R`. -/
  carrier : Type u
  [commRing : CommRing carrier]
  [algebra : Algebra K₀ carrier]
  [algebraDisc : Algebra 𝒪 carrier]
  [isScalarTower : IsScalarTower K₀ 𝒪 carrier]
  /-- The coefficients `(aₙ)_{n ∈ ℤ}` of `f = Σ aₙ uⁿ`. -/
  coeff : carrier →ₗ[K₀] ℤ → K₀
  coeff_injective : Function.Injective coeff
  range_coeff : LinearMap.range coeff = robbaSeries K₀
  hasSum_coeff_mul : ∀ f g n, HasSum (fun i => coeff f i * coeff g (n - i)) (coeff (f * g) n)
  coeff_algebraMap : ∀ (f : 𝒪) (n : ℤ), coeff (algebraMap 𝒪 carrier f) n =
    if 0 ≤ n then PowerSeries.coeff n.toNat (f : K₀⟦X⟧) else 0

attribute [instance] RobbaRing.commRing RobbaRing.algebra RobbaRing.algebraDisc
  RobbaRing.isScalarTower

variable {K₀}

namespace RobbaRing

variable (R : RobbaRing K₀)

/-- The integral Robba ring `R^int = {Σ aₙ uⁿ ∈ R : |aₙ| ≤ 1}` (coefficients in `W(k)` when
`K₀ = W(k)[1/p]`).
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, (10.3.1).
Catalogue: nt-con-the-integral-robba-ring-r-int. -/
def integral : Subring R.carrier where
  carrier := {f | ∀ n, ‖R.coeff f n‖ ≤ 1}
  mul_mem' := by
    intro f g hf hg n
    rw [← (R.hasSum_coeff_mul f g n).tsum_eq]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one fun i => ?_
    rw [norm_mul]
    exact mul_le_one₀ (hf i) (norm_nonneg _) (hg _)
  one_mem' n := by
    rw [← map_one (algebraMap 𝒪 R.carrier), R.coeff_algebraMap]
    split_ifs
    · rw [OneMemClass.coe_one, PowerSeries.coeff_one]
      split_ifs <;> simp only [norm_one, norm_zero, le_refl, zero_le_one]
    · simp only [norm_zero, zero_le_one]
  add_mem' := by
    intro f g hf hg n
    rw [map_add, Pi.add_apply]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf n) (hg n))
  zero_mem' n := by simp only [map_zero, Pi.zero_apply, norm_zero, zero_le_one]
  neg_mem' := by
    intro f hf n
    rw [map_neg, Pi.neg_apply, norm_neg]
    exact hf n

/-- The bounded Robba ring `R_b = colim_{r → 1⁻} 𝒪^{bnd}_{r<|u|<1}`: the series in `R` with bounded
coefficients, which are those bounded on some annulus `r' < |u| < 1`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §10.3, p. 165, prose.
Catalogue: nt-con-bounded-robba-ring. -/
def bounded : Subalgebra K₀ R.carrier where
  carrier := {f | ∃ C, ∀ n, ‖R.coeff f n‖ ≤ C}
  mul_mem' := by
    rintro f g ⟨A, hA⟩ ⟨B, hB⟩
    refine ⟨A * B, fun n => ?_⟩
    have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
    rw [← (R.hasSum_coeff_mul f g n).tsum_eq]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (mul_nonneg hA0 ((norm_nonneg _).trans (hB 0))) fun i => ?_
    rw [norm_mul]
    exact mul_le_mul (hA i) (hB _) (norm_nonneg _) hA0
  add_mem' := by
    rintro f g ⟨A, hA⟩ ⟨B, hB⟩
    exact ⟨max A B, fun n => by
      rw [map_add, Pi.add_apply]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hA n) (hB n))⟩
  algebraMap_mem' c := ⟨‖c‖, fun n => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Pi.smul_apply, smul_eq_mul, norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [← map_one (algebraMap 𝒪 R.carrier), R.coeff_algebraMap]
    split_ifs
    · rw [OneMemClass.coe_one, PowerSeries.coeff_one]
      split_ifs <;> simp only [norm_one, norm_zero, le_refl, zero_le_one]
    · simp only [norm_zero, zero_le_one]⟩

/-- The matrix of the twisted Frobenius `p^{-c} ψ^d` (`s = c/d`, `d = s.den`) in an `R`-basis `b`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.3.4.
Catalogue: nt-def-pure-of-slope-s-phi-module-over-the-robba-ring. -/
def twistMatrix (p : ℕ) {N : Type*} [AddCommGroup N] [Module R.carrier N] (ψ : N →+ N) (s : ℚ)
    {n : ℕ} (b : Basis (Fin n) R.carrier N) : Matrix (Fin n) (Fin n) R.carrier :=
  Matrix.of fun i j =>
    b.repr (algebraMap K₀ R.carrier ((p : K₀) ^ (-s.num)) • (⇑ψ)^[s.den] (b j)) i

/-- `(N, ψ)` is pure of slope `s = c/d`: `N ≠ 0` and, for some `R`-basis, the matrix of
`p^{-c} ψ^d` lies in `GL_n(R^int)`, i.e. its entries lie in `R^int` and its determinant in
`(R^int)^×` (Kedlaya, Def. 1.6.1): the basis spans a `ψ`-stable `R^int`-lattice on which
`p^{-c} ψ^d` is invertible. Meaningful for `‖p‖ < 1`, the source's setting.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.3.4.
Catalogue: nt-def-pure-of-slope-s-phi-module-over-the-robba-ring. -/
def IsPureOfSlope (p : ℕ) {N : Type*} [AddCommGroup N] [Module R.carrier N] (ψ : N →+ N)
    (s : ℚ) : Prop :=
  Nontrivial N ∧ ∃ (n : ℕ) (b : Basis (Fin n) R.carrier N),
    (∀ i j, R.twistMatrix p ψ s b i j ∈ R.integral) ∧
    ∃ v : (R.integral)ˣ, ((v : R.integral) : R.carrier) = (R.twistMatrix p ψ s b).det

variable (σ : K₀ →+* K₀) (hσ : ∀ a, ‖σ a‖ = ‖a‖) (p : ℕ) [Fact p.Prime]

/-- The Frobenius `φ_R : Σ aₙ uⁿ ↦ Σ σ(aₙ) u^{pn}` of `R`, with its restrictions `φ_𝒪` to `𝒪` and
`φ_{R_b}` to `R_b`; the coefficient law determines all three.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §10.3, p. 164, prose.
Catalogue: nt-con-robba-ring. -/
structure Frobenius where
  /-- The ring endomorphism `φ_R`. -/
  toRingHom : R.carrier →+* R.carrier
  coeff_apply : ∀ f n,
    R.coeff (toRingHom f) n = if (p : ℤ) ∣ n then σ (R.coeff f (n / p)) else 0
  apply_algebraMap : ∀ f : 𝒪,
    toRingHom (algebraMap 𝒪 R.carrier f) = algebraMap 𝒪 R.carrier (frobenius σ hσ p f)
  /-- The restriction `φ_{R_b}` of `φ_R` to `R_b`. -/
  bounded : R.bounded →+* R.bounded
  coe_bounded : ∀ f, (bounded f : R.carrier) = toRingHom f

variable {R σ hσ p}

/-- The category `Mod^φ_{/R}` of `φ`-modules over the Robba ring.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.3.2.
Catalogue: nt-def-categories-mod-phi-r-and-mod-phi-r-b-of-phi-modules-over-the. -/
abbrev Frobenius.PhiModule (φ : R.Frobenius σ hσ p) := PhiModuleOver R.carrier φ.toRingHom

/-- The category `Mod^φ_{/R_b}` of `φ`-modules over the bounded Robba ring.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.3.2.
Catalogue: nt-def-categories-mod-phi-r-and-mod-phi-r-b-of-phi-modules-over-the. -/
abbrev Frobenius.BoundedPhiModule (φ : R.Frobenius σ hσ p) := PhiModuleOver R.bounded φ.bounded

/-- An object `M` of `Mod^φ_{/R}` is pure of slope `s`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.3.4.
Catalogue: nt-def-pure-of-slope-s-phi-module-over-the-robba-ring. -/
def Frobenius.IsPureOfSlope (φ : R.Frobenius σ hσ p) (M : φ.PhiModule) (s : ℚ) : Prop :=
  R.IsPureOfSlope p M.phi.toAddMonoidHom s

/-- The Frobenius `φ_R ⊗ φ_M` of `M_R = R ⊗_𝒪 M`, for `M ∈ Mod^φ_{/𝒪}`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.3.4.
Catalogue: nt-def-pure-of-slope-s-phi-module-over-the-robba-ring. -/
def Frobenius.baseChange (φ : R.Frobenius σ hσ p) {E : Polynomial K₀}
    (M : openUnitDiscAlgebra.PhiModule σ hσ p E) :
    R.carrier ⊗[𝒪] M.carrier →+ R.carrier ⊗[𝒪] M.carrier :=
  TensorProduct.liftAddHom
    { toFun := fun r =>
        (TensorProduct.mk 𝒪 R.carrier M.carrier (φ.toRingHom r)).toAddMonoidHom.comp
          M.phi.toAddMonoidHom
      map_zero' := by
        ext
        simp only [map_zero, AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe,
          Function.comp_apply, LinearMap.zero_apply, AddMonoidHom.zero_apply]
      map_add' := fun _ _ => by
        ext
        simp only [map_add, AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe,
          Function.comp_apply, LinearMap.add_apply, mk_apply, AddMonoidHom.add_apply] }
    fun f r m => by
      change φ.toRingHom (f • r) ⊗ₜ M.phi m = φ.toRingHom r ⊗ₜ M.phi (f • m)
      rw [Algebra.smul_def, map_mul, φ.apply_algebraMap, ← Algebra.smul_def,
        TensorProduct.smul_tmul, map_smulₛₗ]

end RobbaRing

variable {σ : K₀ →+* K₀} {hσ : ∀ a, ‖σ a‖ = ‖a‖} {p : ℕ} [Fact p.Prime] {E : Polynomial K₀}

/-- An object `M` of `Mod^φ_{/𝒪}` is pure of slope `s`: `M_R = R ⊗_𝒪 M` with `φ_R ⊗ φ_M` is, i.e.
some `R`-basis of `M_R` puts the matrix of `p^{-c} (φ_R ⊗ φ_M)^d` in `GL_n(R^int)`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.3.4.
Catalogue: nt-def-pure-of-slope-s-phi-module-over-the-robba-ring. -/
def PhiModule.IsPureOfSlope (M : PhiModule σ hσ p E) {R : RobbaRing K₀}
    (φ : R.Frobenius σ hσ p) (s : ℚ) : Prop :=
  R.IsPureOfSlope p (φ.baseChange M) s

variable (σ hσ p E)

/-- An object of `Mod^{φ,N}_{/𝒪}`: `(M, φ_M)` in `Mod^φ_{/𝒪}` with a `K₀`-linear `N` on
`D(M) = M/uM` such that `N φ = p φ N`, `φ = φ_M mod u`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.4.1.
Catalogue: nt-def-category-mod-phi-n-o-monodromy-imposed-only-at-the-origin. -/
structure FiberPhiNModule where
  /-- The underlying object of `Mod^φ_{/𝒪}`. -/
  toPhiModule : PhiModule σ hσ p E
  /-- The monodromy `N` on `M/uM`. -/
  monodromy : fiber σ hσ p E toPhiModule →ₗ[K₀] fiber σ hσ p E toPhiModule
  monodromy_fiberPhi : ∀ x, monodromy (fiberPhi σ hσ p E toPhiModule x) =
    (p : K₀) • fiberPhi σ hσ p E toPhiModule (monodromy x)

/-- A morphism of `Mod^{φ,N}_{/𝒪}`: a morphism of `Mod^φ_{/𝒪}` whose reduction mod `u` commutes
with `N`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.4.1.
Catalogue: nt-def-category-mod-phi-n-o-monodromy-imposed-only-at-the-origin. -/
@[ext] structure FiberPhiNModule.Hom (M N : FiberPhiNModule σ hσ p E) where
  /-- The underlying morphism of `φ`-modules. -/
  hom : M.toPhiModule ⟶ N.toPhiModule
  map_monodromy : ∀ x,
    fiberMap σ hσ p E hom (M.monodromy x) = N.monodromy (fiberMap σ hσ p E hom x)

/-- The category `Mod^{φ,N}_{/𝒪}`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.4.1.
Catalogue: nt-def-category-mod-phi-n-o-monodromy-imposed-only-at-the-origin. -/
instance : Category (FiberPhiNModule σ hσ p E) where
  Hom := FiberPhiNModule.Hom σ hσ p E
  id M := ⟨𝟙 _, fun x => by
    have h : ∀ y, fiberMap σ hσ p E (𝟙 M.toPhiModule) y = y := fun y => by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y; rfl
    rw [h, h]⟩
  comp f g := ⟨f.hom ≫ g.hom, fun x => by
    have h : ∀ y, fiberMap σ hσ p E (f.hom ≫ g.hom) y =
        fiberMap σ hσ p E g.hom (fiberMap σ hσ p E f.hom y) := fun y => by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y; rfl
    rw [h, h, f.map_monodromy, g.map_monodromy]⟩
  id_comp f := FiberPhiNModule.Hom.ext (Category.id_comp _)
  comp_id f := FiberPhiNModule.Hom.ext (Category.comp_id _)
  assoc f g h := FiberPhiNModule.Hom.ext (Category.assoc _ _ _)

/-- `Mod^{φ,N_∇,0}_{/𝒪}` (as `.FullSubcategory`): the objects of `Mod^{φ,N_∇}_{/𝒪}` that are `0`
or pure of slope zero.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, (10.4.1), p. 168.
Catalogue: nt-con-forgetful-functor-mod-phi-nabla-o-mod-phi-n-o-and-the-pure-s. -/
def PhiNablaModule.pureSlopeZero {R : RobbaRing K₀} (φ : R.Frobenius σ hσ p) :
    ObjectProperty (PhiNablaModule σ hσ p E) :=
  fun M => Subsingleton M.toPhiModule.carrier ∨ M.toPhiModule.IsPureOfSlope φ 0

/-- `Mod^{φ,N,0}_{/𝒪}` (as `.FullSubcategory`): the objects of `Mod^{φ,N}_{/𝒪}` that are `0` or
pure of slope zero.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, (10.4.1), p. 168.
Catalogue: nt-con-forgetful-functor-mod-phi-nabla-o-mod-phi-n-o-and-the-pure-s. -/
def FiberPhiNModule.pureSlopeZero {R : RobbaRing K₀} (φ : R.Frobenius σ hσ p) :
    ObjectProperty (FiberPhiNModule σ hσ p E) :=
  fun M => Subsingleton M.toPhiModule.carrier ∨ M.toPhiModule.IsPureOfSlope φ 0

variable [Fact (lambdaSeries σ hσ p E ∈ openUnitDiscAlgebra K₀)]

/-- The forgetful functor (10.4.1) `Mod^{φ,N_∇}_{/𝒪} → Mod^{φ,N}_{/𝒪}`,
`(M, φ_M, N_∇) ↦ (M, φ_M, N_∇ mod u)`, for `E(0) ≠ 0`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, (10.4.1), p. 168.
Catalogue: nt-con-forgetful-functor-mod-phi-nabla-o-mod-phi-n-o-and-the-pure-s. -/
def PhiNablaModule.toFiberPhiNModule (hE : E.coeff 0 ≠ 0) :
    PhiNablaModule σ hσ p E ⥤ FiberPhiNModule σ hσ p E where
  obj M := ⟨M.toPhiModule, fiberMonodromy σ hσ p E M, fun x => by
    obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_iff.2
      (show (Polynomial.C (E.coeff 0)⁻¹ * E - 1).coeff 0 = 0 by
        simp only [Polynomial.coeff_sub, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero, ne_eq,
          hE, not_false_eq_true, inv_mul_cancel₀, Polynomial.coeff_one_zero, sub_self])
    have hr : eisensteinRatio E - 1 = coordinate K₀ * Polynomial.aeval (coordinate K₀) Q := by
      rw [eisensteinRatio, ← map_one (Polynomial.aeval (R := K₀) (coordinate K₀)), ← map_sub, hQ,
        map_mul, Polynomial.aeval_X]
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (M.monodromy (M.toPhiModule.phi m)) =
      (p : K₀) • Submodule.Quotient.mk (M.toPhiModule.phi (M.monodromy m))
    rw [M.monodromy_phi, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
      Submodule.restrictScalars_mem, Nat.cast_smul_eq_nsmul K₀, ← Nat.cast_smul_eq_nsmul 𝒪,
      ← sub_smul, ← mul_sub_one, hr, mul_left_comm, mul_smul]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top⟩
  map {M N} f := ⟨f.hom, by
    change ∀ x : fiber σ hσ p E M.toPhiModule, fiberMap σ hσ p E f.hom
      (fiberMonodromy σ hσ p E M x) = fiberMonodromy σ hσ p E N (fiberMap σ hσ p E f.hom x)
    intro x
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (f.hom.toLinearMap (M.monodromy m)) =
      Submodule.Quotient.mk (N.monodromy (f.hom.toLinearMap m))
    rw [f.map_monodromy]⟩

end PowerSeries.openUnitDiscAlgebra
