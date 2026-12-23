import Canon.NumberTheory.PAdicHodge.Isocrystal
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Module TensorProduct
open scoped Isocrystal

noncomputable section

universe u

namespace WittVector

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

/-- The dual isocrystal `D^∨ = Hom_{K₀}(D, K₀)` with Frobenius `ℓ ↦ σ ∘ ℓ ∘ φ_D⁻¹`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 98, prose.
Catalogue: nt-con-dual-filtered-module. -/
instance Isocrystal.dual (D : Type*) [AddCommGroup D] [Isocrystal p k D] :
    Isocrystal p k (Dual K(p, k) D) where
  toModule := inferInstance
  frob := LinearEquiv.arrowCongr (Isocrystal.frobenius p k)
    (FractionRing.frobenius p k).toSemilinearEquiv

/-- The tensor isocrystal `D₁ ⊗_{K₀} D₂` with Frobenius `φ_{D₁} ⊗ φ_{D₂}`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 98, prose.
Catalogue: nt-con-kernel-cokernel-image-coimage-strict-morphisms-and-short-exa. -/
instance Isocrystal.tensor (D₁ D₂ : Type*) [AddCommGroup D₁] [Isocrystal p k D₁] [AddCommGroup D₂]
    [Isocrystal p k D₂] : Isocrystal p k (D₁ ⊗[K(p, k)] D₂) where
  toModule := inferInstance
  frob := TensorProduct.congr (Isocrystal.frobenius p k) (Isocrystal.frobenius p k)

variable (K : Type u) [Field K] [Algebra K(p, k) K]

/-- A filtered `φ`-module over `K`: an isocrystal `(D, φ_D)` over `K₀` (`dim D < ∞`, `φ_D` a
bijective `σ`-semilinear map) with a decreasing, exhaustive, separated `ℤ`-filtration on
`D_K = K ⊗_{K₀} D`; no compatibility between `φ_D` and `Fil^•` is imposed. Objects of `MF^φ_K`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 7.3.4 (p. 98).
See more: Fontaine, Représentations p-adiques semi-stables, §4.4.8, unnumbered (p. 153).
Catalogue: nt-def-filtered-module. -/
structure FilteredPhiModuleCat where
  /-- The underlying `K₀`-vector space `D`. -/
  carrier : Type u
  /-- The additive group structure of the carrier. -/
  [isAddCommGroup : AddCommGroup carrier]
  /-- The `K₀`-structure and the Frobenius `φ_D`. -/
  [isIsocrystal : Isocrystal p k carrier]
  /-- `D` is finite-dimensional over `K₀`. -/
  [isFiniteDimensional : FiniteDimensional K(p, k) carrier]
  /-- `Fil^i D_K`. -/
  fil : ℤ → Submodule K (K ⊗[K(p, k)] carrier)
  /-- Decreasing: `Fil^j D_K ⊆ Fil^i D_K` for `i ≤ j`. -/
  antitone : Antitone fil
  /-- Exhaustive (finite dimension): `Fil^i D_K = D_K` for some `i`. -/
  exists_fil_eq_top : ∃ i, fil i = ⊤
  /-- Separated (finite dimension): `Fil^i D_K = 0` for some `i`. -/
  exists_fil_eq_bot : ∃ i, fil i = ⊥

namespace FilteredPhiModuleCat

variable {p k K}

/-- A filtered `φ`-module coerces to its underlying `K₀`-vector space. -/
instance : CoeSort (FilteredPhiModuleCat p k K) (Type u) := ⟨carrier⟩
attribute [instance] isAddCommGroup isIsocrystal isFiniteDimensional

/-- A morphism of filtered `φ`-modules: a `K₀`-linear `f` with `f ∘ φ = φ ∘ f` whose `K`-linear
extension `f_K` maps `Fil^i` into `Fil^i`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 7.3.4 (p. 98).
See more: Fontaine, Représentations p-adiques semi-stables, §4.4.8, unnumbered (p. 153).
Catalogue: nt-def-filtered-module. -/
@[ext] structure Hom (M₁ M₂ : FilteredPhiModuleCat p k K) where
  /-- The underlying `K₀`-linear map. -/
  hom : M₁ →ₗ[K(p, k)] M₂
  /-- Compatibility with Frobenius: `f ∘ φ = φ ∘ f`. -/
  frob_comm (d : M₁) : hom (Φ(p, k) d) = Φ(p, k) (hom d)
  /-- Compatibility with the filtrations: `f_K(Fil^i D₁_K) ⊆ Fil^i D₂_K`. -/
  map_fil (i : ℤ) : (M₁.fil i).map (hom.baseChange K) ≤ M₂.fil i

/-- The category `MF^φ_K`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 7.3.4 (p. 98).
See more: Fontaine, Représentations p-adiques semi-stables, §4.4.8, unnumbered (p. 153).
Catalogue: nt-def-filtered-module. -/
instance : Category (FilteredPhiModuleCat p k K) where
  Hom := Hom
  id M := ⟨LinearMap.id, fun _ => rfl, by intros; rw [LinearMap.baseChange_id, Submodule.map_id]⟩
  comp f g := ⟨g.hom ∘ₗ f.hom,
    fun d => by rw [LinearMap.comp_apply, f.frob_comm, g.frob_comm]; rfl,
    by
      intros
      rw [LinearMap.baseChange_comp, Submodule.map_comp]
      exact (Submodule.map_mono (by apply f.map_fil)).trans (by apply g.map_fil)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- `f` is strict: `f_K(Fil^i D₁_K) = f_K(D₁_K) ∩ Fil^i D₂_K` for all `i` (coim `f` → im `f` is an
isomorphism).
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 98, prose.
Catalogue: nt-con-kernel-cokernel-image-coimage-strict-morphisms-and-short-exa. -/
def IsStrict {M₁ M₂ : FilteredPhiModuleCat p k K} (f : M₁ ⟶ M₂) : Prop :=
  FilteredPhiNModule.IsStrict M₁.fil M₂.fil (f.hom.baseChange K)

/-- `0 → M₁ → M₂ → M₃ → 0` is short exact: short exact on `K₀`-spaces, `f` and `g` strict (so `M₁`
has the subspace and `M₃` the quotient filtration).
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 98, prose.
Catalogue: nt-con-kernel-cokernel-image-coimage-strict-morphisms-and-short-exa. -/
def IsShortExact {M₁ M₂ M₃ : FilteredPhiModuleCat p k K} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) : Prop :=
  Function.Injective f.hom ∧ Function.Exact f.hom g.hom ∧ Function.Surjective g.hom ∧
    IsStrict f ∧ IsStrict g

/-- The subobject on a sub-isocrystal `W` (`φ(W) = W`): `Fil^i W_K = W_K ∩ Fil^i D_K`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 98, prose.
Catalogue: nt-con-kernel-cokernel-image-coimage-strict-morphisms-and-short-exa. -/
def sub (M : FilteredPhiModuleCat p k K) (W : Submodule K(p, k) M)
    (hW : W.map (Isocrystal.frobenius p k (V := M) : M →ₛₗ[φ(p, k)] M) = W) :
    FilteredPhiModuleCat p k K where
  carrier := W
  isIsocrystal :=
    { toModule := inferInstance, frob := (Isocrystal.frobenius p k (V := M)).ofSubmodules W W hW }
  fil i := (M.fil i).comap (W.subtype.baseChange K)
  antitone _ _ h := Submodule.comap_mono (M.antitone h)
  exists_fil_eq_top := M.exists_fil_eq_top.imp fun _ h => by rw [h, Submodule.comap_top]
  exists_fil_eq_bot := M.exists_fil_eq_bot.imp fun _ h => by
    rw [h, Submodule.comap_bot, LinearMap.ker_eq_bot, LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ W.injective_subtype

/-- The quotient by a sub-isocrystal `W`: `Fil^i (D/W)_K` is the image of `Fil^i D_K`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 98, prose.
Catalogue: nt-con-kernel-cokernel-image-coimage-strict-morphisms-and-short-exa. -/
def quot (M : FilteredPhiModuleCat p k K) (W : Submodule K(p, k) M)
    (hW : W.map (Isocrystal.frobenius p k (V := M) : M →ₛₗ[φ(p, k)] M) = W) :
    FilteredPhiModuleCat p k K where
  carrier := M ⧸ W
  isIsocrystal :=
    { toModule := inferInstance
      frob := Submodule.Quotient.equiv W W (Isocrystal.frobenius p k (V := M)) hW }
  fil i := (M.fil i).map (W.mkQ.baseChange K)
  antitone _ _ h := Submodule.map_mono (M.antitone h)
  exists_fil_eq_top := M.exists_fil_eq_top.imp fun _ h => by
    rw [h, Submodule.map_top, LinearMap.range_eq_top, LinearMap.baseChange_eq_ltensor]
    exact LinearMap.lTensor_surjective _ W.mkQ_surjective
  exists_fil_eq_bot := M.exists_fil_eq_bot.imp fun _ h => by rw [h, Submodule.map_bot]

/-- The inclusion `W → D` of the subobject on a sub-isocrystal `W`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 98, prose.
Catalogue: nt-con-kernel-cokernel-image-coimage-strict-morphisms-and-short-exa. -/
def sub.ι (M : FilteredPhiModuleCat p k K) (W : Submodule K(p, k) M)
    (hW : W.map (Isocrystal.frobenius p k (V := M) : M →ₛₗ[φ(p, k)] M) = W) : M.sub W hW ⟶ M where
  hom := W.subtype
  frob_comm _ := rfl
  map_fil := by
    intros
    exact le_trans (Submodule.map_comap_le _ _) (M.antitone (by omega))

/-- The projection `D → D/W` onto the quotient by a sub-isocrystal `W`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 98, prose.
Catalogue: nt-con-kernel-cokernel-image-coimage-strict-morphisms-and-short-exa. -/
def quot.π (M : FilteredPhiModuleCat p k K) (W : Submodule K(p, k) M)
    (hW : W.map (Isocrystal.frobenius p k (V := M) : M →ₛₗ[φ(p, k)] M) = W) : M ⟶ M.quot W hW where
  hom := W.mkQ
  frob_comm _ := rfl
  map_fil := by
    intros
    exact Submodule.map_mono (M.antitone (by omega))

variable {M₁ M₂ : FilteredPhiModuleCat p k K}

/-- The kernel `ker f ⊆ D₁` with the subspace filtration.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 98, prose.
Catalogue: nt-con-kernel-cokernel-image-coimage-strict-morphisms-and-short-exa. -/
def kernel (f : M₁ ⟶ M₂) : FilteredPhiModuleCat p k K :=
  M₁.sub (LinearMap.ker f.hom) <| le_antisymm
    (Submodule.map_le_iff_le_comap.2 fun d (hd : f.hom d = 0) => by
      rw [Submodule.mem_comap, LinearMap.mem_ker, LinearEquiv.coe_coe, f.frob_comm, hd, map_zero])
    fun d (hd : f.hom d = 0) => ⟨Φ(p, k).symm d, Φ(p, k).injective (by
      rw [← f.frob_comm, LinearEquiv.apply_symm_apply, hd, map_zero]), Φ(p, k).apply_symm_apply d⟩

/-- The inclusion `ker f → D₁`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 98, prose.
Catalogue: nt-con-kernel-cokernel-image-coimage-strict-morphisms-and-short-exa. -/
def kernel.ι (f : M₁ ⟶ M₂) : kernel f ⟶ M₁ :=
  sub.ι M₁ (LinearMap.ker f.hom) _

/-- The image `f(D₁) ⊆ D₂` with the subspace filtration from `D₂` (the subobject of `D₂` on the
sub-isocrystal `f(D₁)`).
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 98, prose.
Catalogue: nt-con-kernel-cokernel-image-coimage-strict-morphisms-and-short-exa. -/
def image (f : M₁ ⟶ M₂) : FilteredPhiModuleCat p k K :=
  have hW : (LinearMap.range f.hom).map
      (Isocrystal.frobenius p k (V := M₂) : M₂ →ₛₗ[φ(p, k)] M₂) = LinearMap.range f.hom :=
    le_antisymm
      (Submodule.map_le_iff_le_comap.2 fun _ ⟨x, hx⟩ => ⟨Φ(p, k) x, by rw [f.frob_comm, hx]; rfl⟩)
      fun _ ⟨x, hx⟩ => ⟨f.hom (Φ(p, k).symm x), ⟨_, rfl⟩, by
        rw [LinearEquiv.coe_coe, ← f.frob_comm, LinearEquiv.apply_symm_apply, hx]⟩
  { carrier := LinearMap.range f.hom
    isIsocrystal :=
      { toModule := inferInstance
        frob := (Isocrystal.frobenius p k (V := M₂)).ofSubmodules _ _ hW }
    isFiniteDimensional := FiniteDimensional.finiteDimensional_submodule _
    fil i := (M₂.fil i).comap ((LinearMap.range f.hom).subtype.baseChange K)
    antitone _ _ h := Submodule.comap_mono (M₂.antitone h)
    exists_fil_eq_top := M₂.exists_fil_eq_top.imp fun _ h => by rw [h, Submodule.comap_top]
    exists_fil_eq_bot := M₂.exists_fil_eq_bot.imp fun _ h => by
      rw [h, Submodule.comap_bot, LinearMap.ker_eq_bot, LinearMap.baseChange_eq_ltensor]
      exact Module.Flat.lTensor_preserves_injective_linearMap _
        (LinearMap.range f.hom).injective_subtype }

/-- The coimage: `f(D₁)` with the quotient filtration `f_K(Fil^i D₁_K)` (the isocrystal of `image`).
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 98, prose.
Catalogue: nt-con-kernel-cokernel-image-coimage-strict-morphisms-and-short-exa. -/
def coimage (f : M₁ ⟶ M₂) : FilteredPhiModuleCat p k K where
  carrier := LinearMap.range f.hom
  isIsocrystal := { toModule := inferInstance, frob := Isocrystal.frobenius p k (V := image f) }
  fil i := (M₁.fil i).map (f.hom.rangeRestrict.baseChange K)
  antitone _ _ h := Submodule.map_mono (M₁.antitone h)
  exists_fil_eq_top := M₁.exists_fil_eq_top.imp fun _ h => by
    rw [h, Submodule.map_top]
    exact LinearMap.range_eq_top.2 (LinearMap.lTensor_surjective _ f.hom.surjective_rangeRestrict)
  exists_fil_eq_bot := M₁.exists_fil_eq_bot.imp fun _ h => by rw [h, Submodule.map_bot]

/-- The cokernel `D₂ / f(D₁)` with the quotient filtration.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 98, prose.
Catalogue: nt-con-kernel-cokernel-image-coimage-strict-morphisms-and-short-exa. -/
def cokernel (f : M₁ ⟶ M₂) : FilteredPhiModuleCat p k K :=
  M₂.quot (LinearMap.range f.hom) <| le_antisymm
    (Submodule.map_le_iff_le_comap.2 fun _ ⟨x, hx⟩ => ⟨Φ(p, k) x, by rw [f.frob_comm, hx]; rfl⟩)
    fun _ ⟨x, hx⟩ => ⟨f.hom (Φ(p, k).symm x), ⟨_, rfl⟩, by
      rw [LinearEquiv.coe_coe, ← f.frob_comm, LinearEquiv.apply_symm_apply, hx]⟩

/-- The projection `D₂ → D₂ / f(D₁)`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 98, prose.
Catalogue: nt-con-kernel-cokernel-image-coimage-strict-morphisms-and-short-exa. -/
def cokernel.π (f : M₁ ⟶ M₂) : M₂ ⟶ cokernel f :=
  quot.π M₂ (LinearMap.range f.hom) _

/-- The canonical morphism `coimage f → image f`: the identity of `f(D₁)`, from the quotient
filtration to the subspace filtration (an isomorphism iff `f` is strict).
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 98, prose.
Catalogue: nt-con-kernel-cokernel-image-coimage-strict-morphisms-and-short-exa. -/
def coimageToImage (f : M₁ ⟶ M₂) : coimage f ⟶ image f where
  hom := LinearMap.id
  frob_comm _ := rfl
  map_fil := by
    intros
    change ((M₁.fil _).map (f.hom.rangeRestrict.baseChange K)).map
        ((LinearMap.id : LinearMap.range f.hom →ₗ[K(p, k)] _).baseChange K) ≤
      (M₂.fil _).comap ((LinearMap.range f.hom).subtype.baseChange K)
    rw [LinearMap.baseChange_id, Submodule.map_id, ← Submodule.map_le_iff_le_comap,
      ← Submodule.map_comp, ← LinearMap.baseChange_comp]
    apply f.map_fil

/-- The tensor product `D₁ ⊗_{K₀} D₂`: the tensor isocrystal (`φ = φ₁ ⊗ φ₂`), and on
`(D₁ ⊗ D₂)_K ≅ D₁_K ⊗_K D₂_K` the filtration `Fil^i = Σ_{a+b=i} Fil^a D₁_K ⊗ Fil^b D₂_K`
(`FilteredPhiNModule.tensorFil`).
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 98, prose.
Catalogue: nt-con-kernel-cokernel-image-coimage-strict-morphisms-and-short-exa. -/
def tensor (M₁ M₂ : FilteredPhiModuleCat p k K) : FilteredPhiModuleCat p k K where
  carrier := M₁ ⊗[K(p, k)] M₂
  fil i := (FilteredPhiNModule.tensorFil M₁.fil M₂.fil i).comap
    (AlgebraTensorModule.distribBaseChange K(p, k) K M₁ M₂).toLinearMap
  antitone _ _ h := Submodule.comap_mono <|
    iSup_mono fun _ => Submodule.map₂_le_map₂ le_rfl (M₂.antitone (by omega))
  exists_fil_eq_top := by
    obtain ⟨a, ha⟩ := M₁.exists_fil_eq_top
    obtain ⟨b, hb⟩ := M₂.exists_fil_eq_top
    have h : FilteredPhiNModule.tensorFil M₁.fil M₂.fil (a + b) = ⊤ := eq_top_iff.2 <|
      le_iSup_of_le a (by rw [add_sub_cancel_left, ha, hb, map₂_mk_top_top_eq_top])
    exact ⟨a + b, by rw [h, Submodule.comap_top]⟩
  exists_fil_eq_bot := by
    obtain ⟨a, ha⟩ := M₁.exists_fil_eq_bot
    obtain ⟨b, hb⟩ := M₂.exists_fil_eq_bot
    have h : FilteredPhiNModule.tensorFil M₁.fil M₂.fil (a + b) = ⊥ := eq_bot_iff.2 <|
      iSup_le fun c => by
        rcases le_or_gt a c with hc | hc
        · rw [eq_bot_iff.2 ((M₁.antitone hc).trans ha.le), Submodule.map₂_bot_left]
        · rw [eq_bot_iff.2 ((M₂.antitone (by omega : b ≤ a + b - c)).trans hb.le),
            Submodule.map₂_bot_right]
    exact ⟨a + b, by rw [h, Submodule.comap_bot, LinearEquiv.ker]⟩

variable (p k K) in
/-- The unit object `K₀[0]` of the tensor product: `K₀` with `φ = σ`, `Fil^i = K` for `i ≤ 0` and
`Fil^i = 0` for `i > 0`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 98, prose.
Catalogue: nt-con-kernel-cokernel-image-coimage-strict-morphisms-and-short-exa. -/
def unit : FilteredPhiModuleCat p k K where
  carrier := StandardOneDimIsocrystal p k 0
  isFiniteDimensional := Module.Finite.self K(p, k)
  fil i := if i ≤ 0 then ⊤ else ⊥
  antitone i j h := by
    dsimp only
    split_ifs with h₁ h₂ <;> first | exact le_rfl | exact bot_le | exact absurd (h.trans h₁) h₂
  exists_fil_eq_top := ⟨0, if_pos le_rfl⟩
  exists_fil_eq_bot := ⟨1, if_neg (by omega)⟩

/-- The dual `D^∨`: the isocrystal `Isocrystal.dual`, and on `(D^∨)_K ≅ (D_K)^∨` the dual filtration
`Fil^i = (Fil^{1-i} D_K)^⊥ = {ℓ | ℓ(Fil^j) ⊆ Fil^{i+j} K[0]}` (`FilteredPhiNModule.dualFil`).
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 98, prose.
Catalogue: nt-con-dual-filtered-module. -/
def dual (M : FilteredPhiModuleCat p k K) : FilteredPhiModuleCat p k K where
  carrier := Dual K(p, k) M
  fil i := (FilteredPhiNModule.dualFil M.fil i).comap
    ((TensorProduct.isBaseChange K(p, k) M K).toDualBaseChange : _ →ₗ[K] Dual K (K ⊗[K(p, k)] M))
  antitone i i' h := Submodule.comap_mono <| by
    unfold FilteredPhiNModule.dualFil FilteredPhiNModule.homFil
    refine iInf_mono fun j => iInf₂_mono fun x _ => Submodule.comap_mono ?_
    unfold FilteredPhiNModule.unitFil
    split_ifs with h₁ h₂ <;> first | exact le_rfl | exact bot_le | exact absurd (by omega) h₂
  exists_fil_eq_top := by
    obtain ⟨j₀, hj₀⟩ := M.exists_fil_eq_bot
    refine ⟨1 - j₀, ?_⟩
    have : FilteredPhiNModule.dualFil M.fil (1 - j₀) = ⊤ := eq_top_iff.2 fun η _ => by
      simp only [FilteredPhiNModule.dualFil, FilteredPhiNModule.homFil, Submodule.mem_iInf,
        Submodule.mem_comap, LinearMap.applyₗ_apply_apply]
      intro j x hx
      rcases lt_or_ge j j₀ with hj | hj
      · rw [FilteredPhiNModule.unitFil, if_pos (by omega)]; exact Submodule.mem_top
      · have hx0 : x ∈ (⊥ : Submodule K (K ⊗[K(p, k)] M)) := hj₀ ▸ M.antitone hj hx
        rw [(Submodule.mem_bot K).1 hx0, map_zero]; exact zero_mem _
    rw [this, Submodule.comap_top]
  exists_fil_eq_bot := by
    obtain ⟨j₁, hj₁⟩ := M.exists_fil_eq_top
    refine ⟨1 - j₁, ?_⟩
    have : FilteredPhiNModule.dualFil M.fil (1 - j₁) = ⊥ := eq_bot_iff.2 fun η hη => by
      simp only [FilteredPhiNModule.dualFil, FilteredPhiNModule.homFil, Submodule.mem_iInf,
        Submodule.mem_comap, LinearMap.applyₗ_apply_apply] at hη
      refine (Submodule.mem_bot K).2 (LinearMap.ext fun x => ?_)
      have := hη j₁ x (hj₁ ▸ Submodule.mem_top)
      rwa [FilteredPhiNModule.unitFil, if_neg (by omega), Submodule.mem_bot] at this
    rw [this, Submodule.comap_bot, LinearEquiv.ker]

/-- `D` is weakly admissible: `t_H(D) = t_N(D)`, and `t_H(D') ≤ t_N(D')` for every subobject `D'`
(a sub-isocrystal with the filtration induced on `D'_K`); `t_N` is `v_p(det φ)`, `v_p(p) = 1`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 8.2.1 (p. 110).
Catalogue: nt-def-weakly-admissible-filtered-module. -/
def IsWeaklyAdmissible (M : FilteredPhiModuleCat p k K) : Prop :=
  Submodule.hodgeNumber M.fil = Isocrystal.newtonNumber p k M ∧
    ∀ (W : Submodule K(p, k) M)
      (hW : W.map (Isocrystal.frobenius p k (V := M) : M →ₛₗ[φ(p, k)] M) = W),
      Submodule.hodgeNumber (M.sub W hW).fil ≤ Isocrystal.newtonNumber p k (M.sub W hW)

end FilteredPhiModuleCat

end WittVector
