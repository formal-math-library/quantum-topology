import Canon.NumberTheory.PAdicHodge.Kisin.BreuilKisinModule
import Canon.NumberTheory.PAdicHodge.EtalePhiModule.CharP
import Canon.NumberTheory.PAdicHodge.FieldOfNorms
import Canon.RingTheory.WittVector.Cohen
import Canon.NumberTheory.GaloisRepresentation.Basic
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.WittVector.Complete

noncomputable section

open CategoryTheory

universe u v

variable (p : ℕ) [Fact p.Prime]

/-- A compatible system `(πₙ)_{n ≥ 0}` of `p`-power roots of `π ∈ K` in `K̄`: `π₀ = π`,
`πₙ₊₁^p = πₙ`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §11, unnumbered, prose, p. 173.
Catalogue: nt-def-k-and-gk-attached-to-a-compatible-system-of-p-power-roots-of. -/
structure CompatiblePowRoots {K : Type*} [Field K] (π : K) (Kbar : Type*) [Field Kbar]
    [Algebra K Kbar] where
  /-- The root `πₙ`. -/
  root : ℕ → Kbar
  root_zero : root 0 = algebraMap K Kbar π
  root_succ_pow : ∀ n, root (n + 1) ^ p = root n

namespace CompatiblePowRoots

variable {p} {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar] {π : K}
  (πs : CompatiblePowRoots p π Kbar)

/-- `K_∞ = ⋃ₙ K₀(πₙ) = K(πₙ : n ≥ 0) ⊆ K̄`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §11, unnumbered, prose, p. 173.
Catalogue: nt-def-k-and-gk-attached-to-a-compatible-system-of-p-power-roots-of. -/
def field : IntermediateField K Kbar := IntermediateField.adjoin K (Set.range πs.root)

/-- `G_{K_∞} = Gal(K̄/K_∞) ⊆ G_K`, the subgroup fixing `K_∞`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §11, unnumbered, prose, p. 173.
Catalogue: nt-def-k-and-gk-attached-to-a-compatible-system-of-p-power-roots-of. -/
def galoisGroup : Subgroup Gal(Kbar/K) := πs.field.fixingSubgroup

/-- `π̃ = (πₙ mod p)_{n ≥ 0} ∈ R = lim O/pO`, for `O ⊆ K̄` containing every `πₙ`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §11.1, unnumbered, prose, p. 174.
Catalogue: nt-con-the-element-r-attached-to-the-chosen-uniformizer-tower. -/
def tilt (O : Subring Kbar) [Fact (¬IsUnit (p : O))] (hO : ∀ n, πs.root n ∈ O) : PreTilt O p :=
  Subtype.mk (fun n => Ideal.Quotient.mk _ ⟨πs.root n, hO n⟩) fun n => by
    rw [← map_pow]; congr 1; exact Subtype.ext (πs.root_succ_pow n)

end CompatiblePowRoots

/-- `Rep_{ℤ_p}(Γ)`: continuous `ℤ_p`-linear representations of `Γ` on finitely generated
`ℤ_p`-modules (a full subcategory of `FDRep ℤ_[p] Γ`), for a topological group `Γ` in any
universe (as for `PadicIntRep`).
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §11, unnumbered display, p. 173.
Catalogue: nt-def-the-categories-rep-tor-rep-zp-and-rep-free-zp-for-a-profinit. -/
abbrev PadicIntFGRep (Γ : Type v) [Group Γ] [TopologicalSpace Γ] : Type _ :=
  ObjectProperty.FullSubcategory fun V : FDRep ℤ_[p] Γ => Representation.IsContinuousLinear V.ρ

/-- `Rep^tor(Γ)`: continuous representations of `Γ` on finite (discrete) abelian `p`-groups,
i.e. on finite `ℤ_p`-modules (a full subcategory of `Rep_{ℤ_p}(Γ)`), `Γ` in any universe.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §11, unnumbered display, p. 173.
Catalogue: nt-def-the-categories-rep-tor-rep-zp-and-rep-free-zp-for-a-profinit. -/
abbrev PadicIntTorsionRep (Γ : Type v) [Group Γ] [TopologicalSpace Γ] : Type _ :=
  ObjectProperty.FullSubcategory fun V : FDRep ℤ_[p] Γ =>
    Finite V ∧ Representation.IsContinuousLinear V.ρ

/-- The ring map `Â → B̂` of adic completions induced by `f : A → B` with `f(I) ⊆ J`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §11.1, (11.1.3), p. 175.
Catalogue: nt-def-the-complete-discrete-valuation-ring-oe. -/
def AdicCompletion.mapRingHomOfLE {A B : Type*} [CommRing A] [CommRing B] (I : Ideal A)
    (J : Ideal B) (f : A →+* B) (hf : I.map f ≤ J) : AdicCompletion I A →+* AdicCompletion J B :=
  have h (n : ℕ) : I ^ n ≤ (J ^ n).comap f :=
    Ideal.map_le_iff_le_comap.1 (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono hf n)
  AdicCompletion.liftRingHom J
    (fun n => (Ideal.quotientMap (J ^ n) f (h n)).comp (AdicCompletion.evalₐ I n).toRingHom)
    fun {m n} hmn => by
      ext x
      obtain ⟨y, rfl⟩ := AdicCompletion.mk_surjective I A x
      have hy : y.1 n - y.1 m ∈ I ^ m := by
        simpa only [smul_eq_mul, Ideal.mul_top] using SModEq.sub_mem.1 (y.2 hmn).symm
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]
      exact Ideal.Quotient.eq.2 (by rw [← map_sub]; exact h m hy)

namespace BreuilKisinRing

variable (k : Type u) [CommRing k]

local notation "𝔖" => BreuilKisinRing p k
local notation "𝔖[1/u]" => Localization.Away (PowerSeries.X : BreuilKisinRing p k)

/-- The map (11.1.1) `𝔖 → W(R)`, `Σ aₙ uⁿ ↦ Σ aₙ [π̃]ⁿ` along `W(ι) : W(k) → W(R)`: a ring map
with `a ↦ W(ι)(a)`, `u ↦ [x]`, and `f − Σ_{n<N} aₙuⁿ ↦ [x]^N W(R)` (convergence).
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §11.1, (11.1.1)-(11.1.2), p. 174.
Catalogue: nt-con-the-map-s-w-r-sending-u-to-and-its-extension-to-s-1-u. -/
structure ToWittTilt {R : Type*} [CommRing R] (ι : k →+* R) (x : R) where
  /-- The ring map `𝔖 → W(R)`. -/
  toRingHom : 𝔖 →+* WittVector p R
  map_C : ∀ a, toRingHom (PowerSeries.C a) = WittVector.map ι a
  map_X : toRingHom PowerSeries.X = WittVector.teichmuller p x
  sub_trunc_mem : ∀ f N, toRingHom f - toRingHom (PowerSeries.trunc N f) ∈
    Ideal.span {WittVector.teichmuller p x ^ N}

variable {p k} {R F : Type*} [CommRing R] [CommRing F] [Algebra R F] {ι : k →+* R} {x : R}

/-- The extension (11.1.2) `𝔖[1/u] → W(F)` of `𝔖 → W(R) → W(F)`, `[x]` being a unit in `W(F)`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §11.1, (11.1.1)-(11.1.2), p. 174.
Catalogue: nt-con-the-map-s-w-r-sending-u-to-and-its-extension-to-s-1-u. -/
def ToWittTilt.away (j : ToWittTilt p k ι x) (hx : IsUnit (algebraMap R F x)) :
    𝔖[1/u] →+* WittVector p F :=
  IsLocalization.Away.lift (PowerSeries.X : 𝔖) (g := (WittVector.map (algebraMap R F)).comp
    j.toRingHom) (by
      rw [RingHom.comp_apply, j.map_X, WittVector.map_teichmuller]
      exact hx.map (WittVector.teichmuller p))

variable (p k)

/-- `O_E = (𝔖[1/u])^∧_{(p)}`, the `p`-adic completion of `𝔖[1/u]`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §11.1, (11.1.3), p. 175.
Catalogue: nt-def-the-complete-discrete-valuation-ring-oe. -/
abbrev CohenRing : Type u := AdicCompletion (Ideal.span {(p : 𝔖[1/u])}) 𝔖[1/u]

/-- `φ_𝔖` on `𝔖[1/u]` (`φ_𝔖(u) = u^p` is a unit).
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §11.1, (11.1.3), p. 175.
Catalogue: nt-def-the-complete-discrete-valuation-ring-oe. -/
def awayFrobenius : 𝔖[1/u] →+* 𝔖[1/u] :=
  IsLocalization.Away.lift (PowerSeries.X : 𝔖) (g := (algebraMap 𝔖 𝔖[1/u]).comp
    (BreuilKisinRing.frobenius p k)) (by
      rw [RingHom.comp_apply, show BreuilKisinRing.frobenius p k PowerSeries.X = PowerSeries.X ^ p
        by simp only [BreuilKisinRing.frobenius, AlgHom.toRingHom_eq_coe, RingHom.coe_comp,
          RingHom.coe_coe, Function.comp_apply, PowerSeries.map_X, PowerSeries.expand_X], map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit _).pow _)

/-- `φ_{O_E}`, the Frobenius of `O_E` induced by `φ_𝔖`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §11.1, (11.1.3), p. 175.
Catalogue: nt-def-the-complete-discrete-valuation-ring-oe. -/
def CohenRing.frobenius : CohenRing p k →+* CohenRing p k :=
  AdicCompletion.mapRingHomOfLE _ _ (awayFrobenius p k)
    (le_of_eq (by rw [Ideal.map_span, Set.image_singleton, map_natCast]))

/-- The surjection `O_E → k((u))`, `Σ aₙuⁿ ↦ Σ (aₙ)₀ uⁿ` (through `O_E/p`), for `k` a field of
characteristic `p`; it is the reduction `O_E → O_E/p = k((u))` when `k` is perfect.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §11.1, (11.1.3), p. 175.
Catalogue: nt-def-the-complete-discrete-valuation-ring-oe. -/
def CohenRing.residue (k : Type u) [Field k] [CharP k p] : CohenRing p k →+* LaurentSeries k :=
  let g : BreuilKisinRing p k →+* LaurentSeries k :=
    (HahnSeries.ofPowerSeries ℤ k).comp (PowerSeries.map WittVector.constantCoeff)
  have hg : IsUnit (g PowerSeries.X) := isUnit_iff_ne_zero.2 <| by
    simp only [g, RingHom.comp_apply, PowerSeries.map_X]
    exact (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).2 PowerSeries.X_ne_zero
  (Ideal.Quotient.lift (Ideal.span {(p : Localization.Away (PowerSeries.X : BreuilKisinRing p k))})
    (IsLocalization.Away.lift PowerSeries.X hg) fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, map_natCast, ← map_natCast (HahnSeries.C : k →+* LaurentSeries k) p,
        CharP.cast_eq_zero, map_zero, mul_zero]).comp (AdicCompletion.evalOneₐ _).toRingHom

variable {p k} in
/-- The map `j : O_E → W(F)` of (11.1.3) extending (11.1.2), `F` perfect of characteristic `p`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §11.1, (11.1.3), p. 175.
Catalogue: nt-def-the-complete-discrete-valuation-ring-oe. -/
def ToWittTilt.cohenRingMap {F : Type*} [Field F] [CharP F p] [PerfectRing F p] [Algebra R F]
    (j : ToWittTilt p k ι x) (hx : IsUnit (algebraMap R F x)) : CohenRing p k →+* WittVector p F :=
  (AdicCompletion.ofAlgEquiv (Ideal.span {(p : WittVector p F)})).symm.toRingEquiv.toRingHom.comp
    (AdicCompletion.mapRingHomOfLE _ _ (j.away hx)
      (le_of_eq (by rw [Ideal.map_span, Set.image_singleton, map_natCast])))

end BreuilKisinRing

namespace UnramifiedCohenLifts

variable {p} {O E Es L : Type*} [CommRing O] [Field E] [Field Es] [Field L] [Algebra O E]
  [Algebra E Es] [Algebra O L] (U : UnramifiedCohenLifts p O E Es L)

/-- `O_E^un = ⋃_F O_F ⊆ L`, `F` over the finite separable extensions of `E = k((u))` in
`E^sep`: the maximal unramified extension (strict henselization) of `O = O_E`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 175, prose, following (11.1.3).
Catalogue: nt-def-the-maximal-unramified-extension-oeun-of-oe-and-the-fields-e. -/
def intMaxUnramified : Subalgebra O L :=
  ⨆ (F : IntermediateField E Es) (_ : FiniteDimensional E F) (_ : Algebra.IsSeparable E F), U.ring F

/-- `ĵ : O_E^un ↪ W(F)`: the inclusion `O_E^un ⊆ W(F) ⊆ L` (over `W(F) → L`), over `j` on `O_E`,
reducing to `ι_s : E^sep → F` on each `O_{F'}` (so lifting `k((u))^sep ↪ Frac R`).
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 175, prose.
Catalogue: nt-con-the-lift-oeun-w-frac-r-of-j. -/
structure WittEmbedding {F : Type*} [CommRing F] [Algebra (WittVector p F) L]
    (j : O →+* WittVector p F) (ιs : Es →+* F) where
  /-- The ring map `O_E^un → W(F)`. -/
  toRingHom : U.intMaxUnramified →+* WittVector p F
  algebraMap_toRingHom : ∀ y, algebraMap (WittVector p F) L (toRingHom y) = y
  toRingHom_algebraMap : ∀ a : O, toRingHom (algebraMap O _ a) = j a
  constantCoeff_toRingHom : ∀ (F' : IntermediateField E Es) (y : U.intMaxUnramified)
    (hy : (y : L) ∈ U.ring F'), WittVector.constantCoeff (toRingHom y) = ιs (U.reduction F' ⟨y, hy⟩)

end UnramifiedCohenLifts

/-- `Mod^φ_{/O_E}`: étale φ-modules over `(R, σ) = (O_E, φ_{O_E})` with free underlying module.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 11.1.4.
Catalogue: nt-def-mod-oe-and-mod-tor-oe. -/
abbrev FreeEtalePhiModuleCat (R : Type u) [CommRing R] (σ : R →+* R) : Type _ :=
  ObjectProperty.FullSubcategory fun M : EtalePhiModuleCat.{u, v} R σ => Module.Free R M.carrier

/-- `Mod^{φ,tor}_{/O_E}`: étale φ-modules over `(R, σ)` with torsion underlying module.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 11.1.4.
Catalogue: nt-def-mod-oe-and-mod-tor-oe. -/
abbrev TorsionEtalePhiModuleCat (R : Type u) [CommRing R] (σ : R →+* R) : Type _ :=
  ObjectProperty.FullSubcategory fun M : EtalePhiModuleCat.{u, v} R σ =>
    Module.IsTorsion R M.carrier

section Duals

variable {p} {R : Type u} [CommRing R] {σ : R →+* R} {Λ : Type*} [CommRing Λ] [Algebra Λ R]
  (hΛ : ∀ c : Λ, σ (algebraMap Λ R c) = algebraMap Λ R c) {B : Type*} [AddCommGroup B]
  [Module R B] [Module Λ B] [IsScalarTower Λ R B] (σB : B →ₛₗ[σ] B) {G : Type*} [Monoid G]
  [DistribMulAction G B] [SMulCommClass G R B] [SMulCommClass G Λ B]
  (hG : ∀ (g : G) (b : B), σB (g • b) = g • σB b)

/-- `V*_{O_E}(M) = Hom_{O_E,φ}(M, B)`, `B = Ô_E^un`, a `ℤ_p`-module (`Λ = ℤ_p`).
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 176, prose, following Definition 11.1.4.
Catalogue: nt-con-the-contravariant-functors-v-oe-and-d-oe. -/
def EtalePhiModuleCat.homPhi (M : EtalePhiModuleCat.{u, v} R σ) :
    Submodule Λ (M.carrier →ₗ[R] B) where
  carrier := {f | ∀ m, f (M.phi m) = σB (f m)}
  add_mem' {f f'} hf hf' m := by rw [LinearMap.add_apply, LinearMap.add_apply, hf m, hf' m, map_add]
  zero_mem' m := (map_zero σB).symm
  smul_mem' c f hf m := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hf m, ← algebraMap_smul R c (f m),
      LinearMap.map_smulₛₗ, hΛ, algebraMap_smul]

/-- The action `(g f)(m) = g(f(m))` of `G = G_{K_∞}` on `V*_{O_E}(M)`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 176, prose, following Definition 11.1.4.
Catalogue: nt-con-the-contravariant-functors-v-oe-and-d-oe. -/
def EtalePhiModuleCat.homPhiRep (M : EtalePhiModuleCat.{u, v} R σ) :
    Representation Λ G (M.homPhi hΛ σB) where
  toFun g := LinearMap.restrict
    { toFun := fun f => (DistribSMul.toLinearMap R B g).comp f
      map_add' := fun f f' => LinearMap.comp_add _ _ _
      map_smul' := fun c f => by ext m; exact smul_comm g c (f m) }
    fun f hf m => by
      change g • f (M.phi m) = σB (g • f m)
      rw [hf m, hG]
  map_one' := LinearMap.ext fun f => Subtype.ext (LinearMap.ext fun m => one_smul G (f.1 m))
  map_mul' g h := LinearMap.ext fun f => Subtype.ext (LinearMap.ext fun m => mul_smul g h (f.1 m))

/-- `V*_{O_E}` on morphisms: precomposition `V*(N) → V*(M)`, `h ↦ h ∘ f`, for `f : M → N`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 176, prose, following Definition 11.1.4.
Catalogue: nt-con-the-contravariant-functors-v-oe-and-d-oe. -/
def EtalePhiModuleCat.homPhiMap {M N : EtalePhiModuleCat.{u, v} R σ} (f : M ⟶ N) :
    (N.homPhiRep hΛ σB hG).IntertwiningMap (M.homPhiRep hΛ σB hG) where
  toFun h := ⟨h.1.comp f.1, fun m => by
    change h.1 (f.1 (M.phi m)) = σB (h.1 (f.1 m))
    rw [← LinearMap.comp_apply f.1 M.phi, f.2, LinearMap.comp_apply, h.2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  isIntertwining' _ := rfl

/-- The contravariant functor `V*_{O_E} : Mod^φ → Rep(G)`, `M ↦ Hom_φ(M, B)` with its `G`-action,
on all étale φ-modules over `(R, σ)`, into `Λ`-linear representations of `G` (`Λ = ℤ_p`).
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 176, prose, following Definition 11.1.4.
Catalogue: nt-con-the-contravariant-functors-v-oe-and-d-oe. -/
def EtalePhiModuleCat.homPhiFunctor : (EtalePhiModuleCat.{u, v} R σ)ᵒᵖ ⥤ Rep Λ G where
  obj M := Rep.of (M.unop.homPhiRep hΛ σB hG)
  map f := Rep.ofHom (EtalePhiModuleCat.homPhiMap hΛ σB hG f.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

variable {V : Type*} [AddCommGroup V] [Module Λ V] (ρ : Representation Λ G V)

/-- `D*_{O_E}(V) = Hom_{ℤ_p[G]}(V, B)`, `B = Ô_E^un`, an `O_E`-module.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 176, prose, following Definition 11.1.4.
Catalogue: nt-con-the-contravariant-functors-v-oe-and-d-oe. -/
def Representation.homInv : Submodule R (V →ₗ[Λ] B) where
  carrier := {f | ∀ g v, f (ρ g v) = g • f v}
  add_mem' {f f'} hf hf' g v := by
    rw [LinearMap.add_apply, LinearMap.add_apply, hf g v, hf' g v, smul_add]
  zero_mem' g v := (smul_zero g).symm
  smul_mem' r f hf g v := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hf g v]; exact (smul_comm g r _).symm

/-- The Frobenius `(φ f)(v) = σ_B(f(v))` of `D*_{O_E}(V)`, `σ`-semilinear.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 176, prose, following Definition 11.1.4.
Catalogue: nt-con-the-contravariant-functors-v-oe-and-d-oe. -/
def Representation.homInvFrobenius : ρ.homInv (R := R) (B := B) →ₛₗ[σ] ρ.homInv (R := R) (B := B) :=
  let s : B →ₗ[Λ] B :=
    { toFun := σB
      map_add' := σB.map_add
      map_smul' := fun c b => by
        rw [← algebraMap_smul R c b, LinearMap.map_smulₛₗ, hΛ, algebraMap_smul, RingHom.id_apply] }
  { toFun := fun f => ⟨s.comp f.1, fun g v => by
      change σB (f.1 (ρ g v)) = g • σB (f.1 v)
      rw [f.2 g v, hG]⟩
    map_add' := fun f f' => Subtype.ext (LinearMap.comp_add _ _ _)
    map_smul' := fun r f => Subtype.ext (LinearMap.ext fun v => σB.map_smulₛₗ r (f.1 v)) }

/-- The category of `R`-modules with a `σ`-semilinear endomorphism `φ` (the target of `D*`);
morphisms are `R`-linear `f` with `f ∘ φ_M = φ_N ∘ f`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 176, prose, following Definition 11.1.4.
Catalogue: nt-con-the-contravariant-functors-v-oe-and-d-oe. -/
structure PhiModuleCat (R : Type u) [CommRing R] (σ : R →+* R) where
  /-- The underlying `R`-module. -/
  carrier : Type v
  [isAddCommGroup : AddCommGroup carrier]
  [isModule : Module R carrier]
  /-- The `σ`-semilinear endomorphism `φ`. -/
  phi : carrier →ₛₗ[σ] carrier

attribute [instance] PhiModuleCat.isAddCommGroup PhiModuleCat.isModule

/-- Morphisms of `PhiModuleCat R σ`: `R`-linear `f` with `f ∘ φ_M = φ_N ∘ f`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 176, prose, following Definition 11.1.4.
Catalogue: nt-con-the-contravariant-functors-v-oe-and-d-oe. -/
instance : Category (PhiModuleCat.{u, v} R σ) where
  Hom M N := {f : M.carrier →ₗ[R] N.carrier // f.comp M.phi = N.phi.comp f}
  id M := ⟨LinearMap.id, LinearMap.ext fun _ => rfl⟩
  comp f g := ⟨g.1.comp f.1, LinearMap.ext fun x => by
    have hf := LinearMap.congr_fun f.2 x
    have hg := LinearMap.congr_fun g.2 (f.1 x)
    simp only [LinearMap.comp_apply] at hf hg ⊢
    rw [hf, hg]⟩
  id_comp f := Subtype.ext (LinearMap.comp_id f.1)
  comp_id f := Subtype.ext (LinearMap.id_comp f.1)
  assoc f g h := Subtype.ext rfl

/-- `D*_{O_E}` on morphisms: precomposition `D*(W) → D*(V)`, `h ↦ h ∘ f`, for `f : V → W`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 176, prose, following Definition 11.1.4.
Catalogue: nt-con-the-contravariant-functors-v-oe-and-d-oe. -/
def Representation.homInvMap {V W : Rep Λ G} (f : V ⟶ W) :
    W.ρ.homInv (R := R) (B := B) →ₗ[R] V.ρ.homInv (R := R) (B := B) where
  toFun h := ⟨h.1.comp f.hom.toLinearMap, fun g v => by
    change h.1 (f.hom (V.ρ g v)) = g • h.1 (f.hom v)
    rw [f.hom.isIntertwining, h.2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The contravariant functor `D*_{O_E} : Rep(G) → Mod^φ`, `V ↦ Hom_{Λ[G]}(V, B)` with its
Frobenius `f ↦ σ_B ∘ f`, on all `Λ`-linear representations of `G`, into `PhiModuleCat R σ`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 176, prose, following Definition 11.1.4.
Catalogue: nt-con-the-contravariant-functors-v-oe-and-d-oe. -/
def Representation.homInvFunctor : (Rep Λ G)ᵒᵖ ⥤ PhiModuleCat R σ where
  obj V := ⟨V.unop.ρ.homInv (R := R) (B := B), V.unop.ρ.homInvFrobenius hΛ σB hG⟩
  map f := ⟨Representation.homInvMap f.unop, rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end Duals
