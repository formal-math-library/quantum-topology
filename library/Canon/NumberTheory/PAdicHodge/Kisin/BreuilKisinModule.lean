import Canon.NumberTheory.PAdicHodge.Kisin.Robba
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.RingTheory.WittVector.Frobenius

noncomputable section

open TensorProduct CategoryTheory

universe u

variable (p : ℕ) [Fact p.Prime] (k : Type u) [CommRing k]

/-- The Breuil–Kisin ring `𝔖 = W(k)[[u]]`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §10.4, p. 169, unnumbered.
Catalogue: nt-con-breuil-kisin-ring-s-w-k-u. -/
abbrev BreuilKisinRing : Type u := PowerSeries (WittVector p k)

local notation "𝔖" => BreuilKisinRing p k
local notation "Wk" => WittVector p k

/-- The Frobenius `φ_𝔖(Σ aₙ uⁿ) = Σ F(aₙ) u^{pn}`: the Witt vector Frobenius `F` on coefficients,
then `u ↦ u^p`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §10.4, p. 169, unnumbered.
Catalogue: nt-con-breuil-kisin-ring-s-w-k-u. -/
def BreuilKisinRing.frobenius : 𝔖 →+* 𝔖 :=
  ((PowerSeries.expand p (Fact.out : p.Prime).ne_zero).toRingHom : 𝔖 →+* 𝔖).comp
    (PowerSeries.map (WittVector.frobenius : Wk →+* Wk))

variable (E : Polynomial (WittVector p k))

/-- An object of `Mod^φ_{/𝔖}`: a finite free `𝔖`-module `M` with a `φ_𝔖`-semilinear `φ_M` of
finite `E`-height, `E^h M ⊆ 𝔖 · φ_M(M)` for some `h ≥ 0` (the cokernel of `1 ⊗ φ_M` is killed by
`E^h`).
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.4.3.
Catalogue: nt-def-breuil-kisin-module-2. -/
structure BreuilKisinModule where
  /-- The underlying module `M`. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module 𝔖 carrier]
  [moduleW : Module Wk carrier]
  [isScalarTower : IsScalarTower Wk 𝔖 carrier]
  [free : Module.Free 𝔖 carrier]
  [finite : Module.Finite 𝔖 carrier]
  /-- The Frobenius `φ_M`. -/
  phi : carrier →ₛₗ[BreuilKisinRing.frobenius p k] carrier
  exists_pow_smul_mem : ∃ h : ℕ, ∀ m,
    Polynomial.aeval (PowerSeries.X : 𝔖) E ^ h • m ∈ Submodule.span 𝔖 (Set.range phi)

attribute [instance] BreuilKisinModule.addCommGroup BreuilKisinModule.module
  BreuilKisinModule.moduleW BreuilKisinModule.isScalarTower BreuilKisinModule.free
  BreuilKisinModule.finite

/-- A morphism of `Mod^φ_{/𝔖}`: an `𝔖`-linear map commuting with `φ`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.4.3.
Catalogue: nt-def-breuil-kisin-module-2. -/
@[ext] structure BreuilKisinModule.Hom (M N : BreuilKisinModule p k E) where
  /-- The underlying `𝔖`-linear map. -/
  toLinearMap : M.carrier →ₗ[𝔖] N.carrier
  map_phi : ∀ m, toLinearMap (M.phi m) = N.phi (toLinearMap m)

/-- The category `Mod^φ_{/𝔖}` of Breuil–Kisin modules.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.4.3.
Catalogue: nt-def-breuil-kisin-module-2. -/
instance : Category (BreuilKisinModule p k E) where
  Hom := BreuilKisinModule.Hom p k E
  id M := ⟨LinearMap.id, fun _ => rfl⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap, fun m => by
    simp only [LinearMap.comp_apply, f.map_phi, g.map_phi]⟩
  id_comp f := BreuilKisinModule.Hom.ext (LinearMap.comp_id _)
  comp_id f := BreuilKisinModule.Hom.ext (LinearMap.id_comp _)
  assoc f g h := BreuilKisinModule.Hom.ext (LinearMap.comp_assoc _ _ _)

namespace BreuilKisinModule

variable {p k E} (M : BreuilKisinModule p k E)

/-- The reduction `M/uM`, a `W(k)`-module.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.4.4.
Catalogue: nt-def-category-mod-phi-n-s-of-breuil-kisin-modules-with-a-monodrom. -/
abbrev fiber : Type u :=
  M.carrier ⧸ (Ideal.span {(PowerSeries.X : 𝔖)} • ⊤ : Submodule 𝔖 M.carrier).restrictScalars Wk

/-- `φ_M mod u` on `M/uM`, which is `F`-semilinear.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.4.4.
Catalogue: nt-def-category-mod-phi-n-s-of-breuil-kisin-modules-with-a-monodrom. -/
def fiberPhi : M.fiber →ₛₗ[(WittVector.frobenius : Wk →+* Wk)] M.fiber :=
  have hC (a : Wk) : BreuilKisinRing.frobenius p k (algebraMap Wk 𝔖 a) =
      algebraMap Wk 𝔖 (WittVector.frobenius a) := by
    simp only [BreuilKisinRing.frobenius, PowerSeries.algebraMap_eq, RingHom.comp_apply,
      PowerSeries.map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, PowerSeries.expand_C]
  have hu : BreuilKisinRing.frobenius p k PowerSeries.X ∈ Ideal.span {PowerSeries.X} :=
    Ideal.mem_span_singleton.2 (PowerSeries.X_dvd_iff.2 (by
      simp [BreuilKisinRing.frobenius, zero_pow (Fact.out : p.Prime).ne_zero]))
  Submodule.mapQ _ _ ⟨⟨M.phi, map_add M.phi⟩, fun a m => by
      change M.phi (a • m) = WittVector.frobenius a • M.phi m
      rw [← algebraMap_smul 𝔖 a m, map_smulₛₗ, hC, algebraMap_smul]⟩ fun m hm => by
    rw [Submodule.restrictScalars_mem] at hm
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem]
    refine Submodule.smul_induction_on (p := fun x => M.phi x ∈
      (Ideal.span {(PowerSeries.X : 𝔖)} • ⊤ : Submodule 𝔖 M.carrier)) hm (fun r hr n _ => ?_)
      fun x y hx hy => by simpa only [map_add] using add_mem hx hy
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    rw [map_smulₛₗ]
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ hu

variable (K₀ : Type u) [Field K₀] [Algebra (WittVector p k) K₀] (σ : K₀ →+* K₀)
  (hσW : ∀ w, σ (algebraMap (WittVector p k) K₀ w) =
    algebraMap (WittVector p k) K₀ (WittVector.frobenius w))

/-- `φ_M mod u` on `K₀ ⊗_{W(k)} M/uM`: `σ ⊗ (φ_M mod u)`, for `σ` lifting `F`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.4.4.
Catalogue: nt-def-category-mod-phi-n-s-of-breuil-kisin-modules-with-a-monodrom. -/
def baseFiberPhi : K₀ ⊗[Wk] M.fiber →+ K₀ ⊗[Wk] M.fiber :=
  TensorProduct.liftAddHom
    { toFun := fun c => (TensorProduct.mk Wk K₀ M.fiber (σ c)).toAddMonoidHom.comp
        M.fiberPhi.toAddMonoidHom
      map_zero' := by
        ext
        simp only [map_zero, AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe,
          Function.comp_apply, LinearMap.zero_apply, AddMonoidHom.zero_apply]
      map_add' := fun _ _ => by
        ext
        simp only [map_add, AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe,
          Function.comp_apply, LinearMap.add_apply, AddMonoidHom.add_apply] }
    fun w c m => by
      change σ (w • c) ⊗ₜ M.fiberPhi m = σ c ⊗ₜ M.fiberPhi (w • m)
      rw [Algebra.smul_def, map_mul, hσW, ← Algebra.smul_def, TensorProduct.smul_tmul,
        map_smulₛₗ]

/-- A morphism `f` of `Mod^φ_{/𝔖}` on `K₀ ⊗ M/uM`: `1 ⊗ (f mod u)`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.4.4.
Catalogue: nt-def-category-mod-phi-n-s-of-breuil-kisin-modules-with-a-monodrom. -/
def baseFiberMap {M N : BreuilKisinModule p k E} (f : M ⟶ N) :
    K₀ ⊗[Wk] M.fiber →ₗ[K₀] K₀ ⊗[Wk] N.fiber :=
  TensorProduct.AlgebraTensorModule.lTensor K₀ K₀ (Submodule.mapQ _ _
    (f.toLinearMap.restrictScalars Wk) fun _ hm =>
      Submodule.smul_top_le_comap_smul_top _ f.toLinearMap hm)

end BreuilKisinModule

variable (K₀ : Type u) [Field K₀] [Algebra (WittVector p k) K₀] (σ : K₀ →+* K₀)
  (hσW : ∀ w, σ (algebraMap (WittVector p k) K₀ w) =
    algebraMap (WittVector p k) K₀ (WittVector.frobenius w))

/-- An object of `Mod^{φ,N}_{/𝔖}`: `(M, φ_M)` in `Mod^φ_{/𝔖}` with a `K₀`-linear `N` on
`K₀ ⊗_{W(k)} M/uM` such that `N φ = p φ N`, `φ = φ_M mod u`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.4.4.
Catalogue: nt-def-category-mod-phi-n-s-of-breuil-kisin-modules-with-a-monodrom. -/
structure BreuilKisinPhiNModule where
  /-- The underlying object of `Mod^φ_{/𝔖}`. -/
  toBreuilKisinModule : BreuilKisinModule p k E
  /-- The monodromy `N` on `K₀ ⊗ M/uM`. -/
  monodromy : K₀ ⊗[Wk] toBreuilKisinModule.fiber →ₗ[K₀] K₀ ⊗[Wk] toBreuilKisinModule.fiber
  monodromy_baseFiberPhi : ∀ x, monodromy (toBreuilKisinModule.baseFiberPhi K₀ σ hσW x) =
    (p : K₀) • toBreuilKisinModule.baseFiberPhi K₀ σ hσW (monodromy x)

/-- A morphism of `Mod^{φ,N}_{/𝔖}`: a morphism of `Mod^φ_{/𝔖}` compatible with `N` mod `u`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.4.4.
Catalogue: nt-def-category-mod-phi-n-s-of-breuil-kisin-modules-with-a-monodrom. -/
@[ext] structure BreuilKisinPhiNModule.Hom (M N : BreuilKisinPhiNModule p k E K₀ σ hσW) where
  /-- The underlying morphism of `Mod^φ_{/𝔖}`. -/
  hom : M.toBreuilKisinModule ⟶ N.toBreuilKisinModule
  map_monodromy : ∀ x, BreuilKisinModule.baseFiberMap K₀ hom (M.monodromy x) =
    N.monodromy (BreuilKisinModule.baseFiberMap K₀ hom x)

/-- The category `Mod^{φ,N}_{/𝔖}`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 10.4.4.
Catalogue: nt-def-category-mod-phi-n-s-of-breuil-kisin-modules-with-a-monodrom. -/
instance : Category (BreuilKisinPhiNModule p k E K₀ σ hσW) where
  Hom := BreuilKisinPhiNModule.Hom p k E K₀ σ hσW
  id M := ⟨𝟙 _, fun x => by
    have h : ∀ y, BreuilKisinModule.baseFiberMap K₀ (𝟙 M.toBreuilKisinModule) y = y := fun y => by
      induction y using TensorProduct.induction_on with
      | zero => rw [map_zero]
      | tmul c z => obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ z; rfl
      | add y z hy hz => rw [map_add, hy, hz]
    rw [h, h]⟩
  comp f g := ⟨f.hom ≫ g.hom, fun x => by
    have h : ∀ y, BreuilKisinModule.baseFiberMap K₀ (f.hom ≫ g.hom) y =
        BreuilKisinModule.baseFiberMap K₀ g.hom (BreuilKisinModule.baseFiberMap K₀ f.hom y) :=
      fun y => by
        induction y using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | tmul c z => obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ z; rfl
        | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
    rw [h, h, f.map_monodromy, g.map_monodromy]⟩
  id_comp f := BreuilKisinPhiNModule.Hom.ext (Category.id_comp _)
  comp_id f := BreuilKisinPhiNModule.Hom.ext (Category.comp_id _)
  assoc f g h := BreuilKisinPhiNModule.Hom.ext (Category.assoc _ _ _)

/-- The `p`-isogenies of `Mod^{φ,N}_{/𝔖}`: `f : M → N` with `g : N → M` such that `g ∘ f` and
`f ∘ g` are both multiplication by one `p^n`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, (10.4.4), p. 170, unnumbered.
Catalogue: nt-con-the-functor-theta-mod-phi-n-s-x-qp-mod-phi-n-0-o. -/
def BreuilKisinPhiNModule.isogeny : MorphismProperty (BreuilKisinPhiNModule p k E K₀ σ hσW) :=
  fun M N f => ∃ (g : N ⟶ M) (n : ℕ), g.hom.toLinearMap ∘ₗ f.hom.toLinearMap =
    p ^ n • LinearMap.id ∧ f.hom.toLinearMap ∘ₗ g.hom.toLinearMap = p ^ n • LinearMap.id

/-- The isogeny category `Mod^{φ,N}_{/𝔖} ⊗ ℚ_p`: the localization at the `p`-isogenies (same
objects, `Hom(M, N)[1/p]`).
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, (10.4.4), p. 170, unnumbered.
Catalogue: nt-con-the-functor-theta-mod-phi-n-s-x-qp-mod-phi-n-0-o. -/
abbrev BreuilKisinPhiNModule.IsogenyCategory : Type _ :=
  (BreuilKisinPhiNModule.isogeny p k E K₀ σ hσW).Localization

section Theta

open PowerSeries.openUnitDiscAlgebra

variable {K₀ : Type u} [NormedField K₀] [IsUltrametricDist K₀] [Algebra (WittVector p k) K₀]

local notation "𝒪" => PowerSeries.openUnitDiscAlgebra K₀

/-- The inclusion `𝔖 → 𝒪`, `Σ aₙ uⁿ ↦ Σ aₙ uⁿ` along `W(k) → K₀`, for `‖W(k)‖ ≤ 1`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, (10.4.4), p. 170, unnumbered.
Catalogue: nt-con-the-functor-theta-mod-phi-n-s-x-qp-mod-phi-n-0-o. -/
def BreuilKisinRing.toOpenUnitDisc (hW : ∀ w : Wk, ‖algebraMap Wk K₀ w‖ ≤ 1) : 𝔖 →+* 𝒪 :=
  (PowerSeries.map (algebraMap Wk K₀)).codRestrict 𝒪 fun f r h0 h1 =>
    (PowerSeries.isRestricted_iff' r _).2 (squeeze_zero
      (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg h0.le _))
      (fun n => by
        rw [PowerSeries.coeff_map]
        exact mul_le_of_le_one_left (pow_nonneg h0.le _) (hW _))
      (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1))

/-- `𝒪` as an `𝔖`-algebra through `BreuilKisinRing.toOpenUnitDisc`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, (10.4.4), p. 170, unnumbered.
Catalogue: nt-con-the-functor-theta-mod-phi-n-s-x-qp-mod-phi-n-0-o. -/
instance BreuilKisinRing.algebraOpenUnitDisc [Fact (∀ w : Wk, ‖algebraMap Wk K₀ w‖ ≤ 1)] :
    Algebra 𝔖 𝒪 :=
  (BreuilKisinRing.toOpenUnitDisc p k Fact.out).toAlgebra

variable [Fact (∀ w : (WittVector p k), ‖algebraMap (WittVector p k) K₀ w‖ ≤ 1)] (σ : K₀ →+* K₀)
  (hσW : ∀ w, σ (algebraMap (WittVector p k) K₀ w) =
    algebraMap (WittVector p k) K₀ (WittVector.frobenius w))
  (hσ : ∀ a, ‖σ a‖ = ‖a‖) {R : RobbaRing K₀} (φR : R.Frobenius σ hσ p)

/-- `Θ : Mod^{φ,N}_{/𝔖} → Mod^{φ,N,0}_{/𝒪}`, `M ↦ 𝒪 ⊗_𝔖 M`, with the laws pinning it: `Θ(M) ≅
𝒪 ⊗_𝔖 M` with `φ ↔ φ_𝒪 ⊗ φ_M`, `D(Θ M) ≅ K₀ ⊗ M/uM` (`1 ⊗ m̄ ↦ (1 ⊗ m) mod u`) with `N ↔ N_M`,
`Θ(f) ↔ 1 ⊗ f`; it inverts `p`-isogenies, so factors through `Mod^{φ,N}_{/𝔖} ⊗ ℚ_p`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, (10.4.4), p. 170, unnumbered.
Catalogue: nt-con-the-functor-theta-mod-phi-n-s-x-qp-mod-phi-n-0-o. -/
structure BreuilKisinPhiNModule.Theta where
  /-- The functor `M ↦ 𝒪 ⊗_𝔖 M`. -/
  functor : BreuilKisinPhiNModule p k E K₀ σ hσW ⥤
    (FiberPhiNModule.pureSlopeZero σ hσ p (E.map (algebraMap Wk K₀)) φR).FullSubcategory
  /-- `Θ(M) ≅ 𝒪 ⊗_𝔖 M`. -/
  equiv : ∀ M, (functor.obj M).obj.toPhiModule.carrier ≃ₗ[𝒪] 𝒪 ⊗[𝔖] M.toBreuilKisinModule.carrier
  phi_equiv_symm : ∀ M (f : 𝒪) m, (functor.obj M).obj.toPhiModule.phi ((equiv M).symm (f ⊗ₜ m)) =
    (equiv M).symm (frobenius σ hσ p f ⊗ₜ M.toBreuilKisinModule.phi m)
  /-- `D(Θ M) ≅ K₀ ⊗_{W(k)} M/uM`. -/
  fiberEquiv : ∀ M, K₀ ⊗[Wk] M.toBreuilKisinModule.fiber ≃ₗ[K₀]
    fiber σ hσ p (E.map (algebraMap Wk K₀)) (functor.obj M).obj.toPhiModule
  fiberEquiv_tmul : ∀ M m, fiberEquiv M (1 ⊗ₜ Submodule.Quotient.mk m) =
    Submodule.Quotient.mk ((equiv M).symm (1 ⊗ₜ m))
  monodromy_fiberEquiv : ∀ M x,
    (functor.obj M).obj.monodromy (fiberEquiv M x) = fiberEquiv M (M.monodromy x)
  equiv_map : ∀ {M N} (g : M ⟶ N) x, equiv N ((functor.map g).hom.hom.toLinearMap x) =
    LinearMap.lTensor 𝒪 g.hom.toLinearMap (equiv M x)
  inverts : (BreuilKisinPhiNModule.isogeny p k E K₀ σ hσW).IsInvertedBy functor

/-- `Θ` on the isogeny category, `Mod^{φ,N}_{/𝔖} ⊗ ℚ_p → Mod^{φ,N,0}_{/𝒪}`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, (10.4.4), p. 170, unnumbered.
Catalogue: nt-con-the-functor-theta-mod-phi-n-s-x-qp-mod-phi-n-0-o. -/
def BreuilKisinPhiNModule.Theta.lift (Θ : BreuilKisinPhiNModule.Theta p k E σ hσW hσ φR) :
    BreuilKisinPhiNModule.IsogenyCategory p k E K₀ σ hσW ⥤
      (FiberPhiNModule.pureSlopeZero σ hσ p (E.map (algebraMap Wk K₀)) φR).FullSubcategory :=
  Localization.Construction.lift Θ.functor Θ.inverts

end Theta
