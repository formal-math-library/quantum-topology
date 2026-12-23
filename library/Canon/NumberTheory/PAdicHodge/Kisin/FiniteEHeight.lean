import Canon.NumberTheory.PAdicHodge.Kisin.CohenRing

noncomputable section

open TensorProduct CategoryTheory

universe u

namespace UnramifiedCohenLifts.WittEmbedding

variable {p : ℕ} [Fact p.Prime] {O E Es L F : Type*} [CommRing O] [Field E] [Field Es] [Field L]
  [Algebra O E] [Algebra E Es] [Algebra O L] {U : UnramifiedCohenLifts p O E Es L} [CommRing F]
  [Algebra (WittVector p F) L] {j : O →+* WittVector p F} {ιs : Es →+* F}
  (ĵ : U.WittEmbedding j ιs) (R : Type*) [CommRing R] [Algebra R F]

/-- `S^un = O_E^un ∩ W(R) ⊆ W(Frac R)`: the elements of `ĵ(O_E^un)` in the image of `W(R)`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 177, prose.
Catalogue: nt-def-the-rings-s-un-and-un. -/
def unramifiedBreuilKisinRing : Subring (WittVector p F) :=
  ĵ.toRingHom.range ⊓ (WittVector.map (algebraMap R F)).range

/-- `Ŝ^un = Ô_E^un ∩ W(R) ⊆ W(Frac R)`, `Ô_E^un` the `p`-adic closure of `ĵ(O_E^un)` in `W(F)`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 177, prose.
Catalogue: nt-def-the-rings-s-un-and-un. -/
def completedUnramifiedBreuilKisinRing : Subring (WittVector p F) :=
  ĵ.toRingHom.range.adicClosure (Ideal.span {(p : WittVector p F)}) ⊓
    (WittVector.map (algebraMap R F)).range

end UnramifiedCohenLifts.WittEmbedding

namespace BreuilKisinModule

variable {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] {E : Polynomial (WittVector p k)}
  {Λ : Type*} [CommRing Λ] [Algebra Λ (BreuilKisinRing p k)]
  (hΛ : ∀ c : Λ, BreuilKisinRing.frobenius p k (algebraMap Λ _ c) = algebraMap Λ _ c)
  {B : Type*} [AddCommGroup B] [Module (BreuilKisinRing p k) B] [Module Λ B]
  [IsScalarTower Λ (BreuilKisinRing p k) B] (σB : B →ₛₗ[BreuilKisinRing.frobenius p k] B)
  {G : Type*} [Monoid G] [DistribMulAction G B] [SMulCommClass G (BreuilKisinRing p k) B]
  (hG : ∀ (g : G) (b : B), σB (g • b) = g • σB b)

local notation "𝔖" => BreuilKisinRing p k

/-- `V_{𝔖*}` on a morphism `f : M → N` of `Mod^φ_{/𝔖}`: `1 ⊗ f : (B ⊗ M)^{φ=1} → (B ⊗ N)^{φ=1}`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Remark 11.2.5.
Catalogue: nt-con-the-covariant-functor-v-s. -/
def fixedPointsMap {M N : BreuilKisinModule p k E} (f : M ⟶ N) :
    (PhiModule.fixedPointsRep hΛ σB M.phi hG).IntertwiningMap
      (PhiModule.fixedPointsRep hΛ σB N.phi hG) where
  toLinearMap := ((f.toLinearMap.lTensor B).restrictScalars Λ).restrict fun x hx => by
    have key : ∀ y, TensorProduct.map σB N.phi (f.toLinearMap.lTensor B y) =
        f.toLinearMap.lTensor B (TensorProduct.map σB M.phi y) := fun y => by
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul b m => simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, f.map_phi]
      | add y z hy hz => simp only [map_add, hy, hz]
    have hx' : TensorProduct.map σB M.phi x = x := hx
    change TensorProduct.map σB N.phi (f.toLinearMap.lTensor B x) = f.toLinearMap.lTensor B x
    rw [key, hx']
  isIntertwining' g := LinearMap.ext fun x => Subtype.ext <| by
    change f.toLinearMap.lTensor B ((DistribMulAction.toModuleEnd 𝔖 B g).rTensor M.carrier x.1) =
      (DistribMulAction.toModuleEnd 𝔖 B g).rTensor N.carrier (f.toLinearMap.lTensor B x.1)
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
      LinearMap.comp_apply]

/-- The covariant functor `V_{𝔖*} : Mod^φ_{/𝔖} → Rep_Λ(G)`, `M ↦ (B ⊗_𝔖 M)^{φ=1}` with `G` acting
on `B` (for `B = Ŝ^un`, `Λ = ℤ_p`, `G = G_{K_∞}`: the `ℤ_p[G_{K_∞}]`-module `(M ⊗_𝔖 Ŝ^un)^{φ=1}`).
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Remark 11.2.5.
Catalogue: nt-con-the-covariant-functor-v-s. -/
def fixedPointsFunctor : BreuilKisinModule p k E ⥤ Rep Λ G where
  obj M := Rep.of (PhiModule.fixedPointsRep hΛ σB M.phi hG)
  map f := Rep.ofHom (fixedPointsMap hΛ σB hG f)
  map_id M := Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun x =>
    Subtype.ext <| by
      change LinearMap.lTensor B LinearMap.id x.1 = x.1
      rw [LinearMap.lTensor_id, LinearMap.id_apply]
  map_comp f g := Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun x =>
    Subtype.ext <| by
      change LinearMap.lTensor B (g.toLinearMap ∘ₗ f.toLinearMap) x.1 =
        LinearMap.lTensor B g.toLinearMap (LinearMap.lTensor B f.toLinearMap x.1)
      rw [LinearMap.lTensor_comp, LinearMap.comp_apply]

/-- `V*_𝔖(M) = Hom_{𝔖,φ}(M, B)`, a `Λ`-module (`B = Ô_E^un` or `Ŝ^un`, `Λ = ℤ_p`), used to state
finite `E`-height through (11.2.4).
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 11.2.9.
Catalogue: nt-def-p-adic-gk-representation-with-finite-e-height. -/
def homPhi (M : BreuilKisinModule p k E) : Submodule Λ (M.carrier →ₗ[𝔖] B) where
  carrier := {f | ∀ m, f (M.phi m) = σB (f m)}
  add_mem' {f f'} hf hf' m := by rw [LinearMap.add_apply, LinearMap.add_apply, hf m, hf' m, map_add]
  zero_mem' m := (map_zero σB).symm
  smul_mem' c f hf m := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hf m, ← algebraMap_smul 𝔖 c (f m),
      LinearMap.map_smulₛₗ, hΛ, algebraMap_smul]

variable [SMulCommClass G Λ B]

/-- The action `(g f)(m) = g(f(m))` of `G` on `V*_𝔖(M) = Hom_{𝔖,φ}(M, B)`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 11.2.9.
Catalogue: nt-def-p-adic-gk-representation-with-finite-e-height. -/
def homPhiRep (M : BreuilKisinModule p k E) : Representation Λ G (M.homPhi hΛ σB) where
  toFun g := LinearMap.restrict
    { toFun := fun f => (DistribSMul.toLinearMap 𝔖 B g).comp f
      map_add' := fun f f' => LinearMap.comp_add _ _ _
      map_smul' := fun c f => by ext m; exact smul_comm g c (f m) }
    fun f hf m => by
      change g • f (M.phi m) = σB (g • f m)
      rw [hf m, hG]
  map_one' := LinearMap.ext fun f => Subtype.ext (LinearMap.ext fun m => one_smul G (f.1 m))
  map_mul' g h := LinearMap.ext fun f => Subtype.ext (LinearMap.ext fun m => mul_smul g h (f.1 m))

end BreuilKisinModule

namespace LAdicRep

variable (p : ℕ) [Fact p.Prime] (k : Type u) [CommRing k] (E : Polynomial (WittVector p k))
  [Algebra ℤ_[p] (BreuilKisinRing p k)]
  (hΛ : ∀ c : ℤ_[p], BreuilKisinRing.frobenius p k (algebraMap ℤ_[p] _ c) = algebraMap ℤ_[p] _ c)
  {B : Type*} [AddCommGroup B] [Module (BreuilKisinRing p k) B] [Module ℤ_[p] B]
  [IsScalarTower ℤ_[p] (BreuilKisinRing p k) B] (σB : B →ₛₗ[BreuilKisinRing.frobenius p k] B)
  {G : Type*} [Group G] [TopologicalSpace G] [DistribMulAction G B]
  [SMulCommClass G (BreuilKisinRing p k) B] [SMulCommClass G ℤ_[p] B]
  (hG : ∀ (g : G) (b : B), σB (g • b) = g • σB b)

/-- `p`-adic `G_{K_∞}`-representations of finite `E`-height: the `V ∈ Rep_{ℚ_p}(G)` in the essential
image of (11.2.4) `Mod^φ_{/𝔖} ⊗ ℚ_p → Rep_{ℚ_p}(G)`, i.e. `V ≅ ℚ_p ⊗_{ℤ_p} V*_𝔖(M)`
`G`-equivariantly for some `M ∈ Mod^φ_{/𝔖}`, `V*_𝔖(M) = Hom_{𝔖,φ}(M, B)`, `B = Ô_E^un`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Definition 11.2.9.
Catalogue: nt-def-p-adic-gk-representation-with-finite-e-height. -/
def finiteEHeight : ObjectProperty (LAdicRep p G) := fun V =>
  ∃ (M : BreuilKisinModule p k E) (e : ℚ_[p] ⊗[ℤ_[p]] M.homPhi hΛ σB ≃ₗ[ℚ_[p]] V.obj),
    ∀ (g : G) x, e ((M.homPhiRep hΛ σB hG g).baseChange ℚ_[p] x) = V.obj.ρ g (e x)

end LAdicRep

namespace PowerSeries.openUnitDiscAlgebra

variable {K₀ : Type u} [NormedField K₀] [IsUltrametricDist K₀] (σ : K₀ →+* K₀)
  (hσ : ∀ a, ‖σ a‖ = ‖a‖) (p : ℕ) [Fact p.Prime] (E : Polynomial K₀)
  [Fact (lambdaSeries σ hσ p E ∈ openUnitDiscAlgebra K₀)]

local notation "𝒪" => openUnitDiscAlgebra K₀
local notation "L[" M "]" => LocalizedModule (Submonoid.powers (lambda σ hσ p E * coordinate K₀)) M

/-- The connection `∇_M` of (10.4.6) on `M[1/(λu)]`, `M ∈ Mod^{φ,N}_{/𝒪}`, as its `du`-coefficient
(`Ω¹_{Δ/K₀} = 𝒪 du`), with the section `ξ : D(M) → M` of Lemma 10.2.5 it is built from: `ξ ≡ id`
mod `u`, `φ_M ∘ ξ = ξ ∘ φ_{D(M)}`; `∇_M(f x) = f ∇_M(x) + (df/du) x`; `∇_M(ξ d) = -ξ(N d) du/u`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 171, prose, equation (10.4.6).
Catalogue: nt-con-the-connection-m-on-m-1-u. -/
structure FiberPhiNModule.Connection (M : FiberPhiNModule σ hσ p E) where
  /-- The section `ξ : D(M) → M` of Lemma 10.2.5. -/
  xi : fiber σ hσ p E M.toPhiModule →ₗ[K₀] M.toPhiModule.carrier
  mk_xi : ∀ d, (Submodule.Quotient.mk (xi d) : fiber σ hσ p E M.toPhiModule) = d
  phi_xi : ∀ d, M.toPhiModule.phi (xi d) = xi (fiberPhi σ hσ p E M.toPhiModule d)
  /-- The `du`-coefficient of `∇_M`. -/
  toLinearMap : L[M.toPhiModule.carrier] →ₗ[K₀] L[M.toPhiModule.carrier]
  leibniz : ∀ f g : 𝒪, (g : K₀⟦X⟧) = derivative K₀ f →
    ∀ x, toLinearMap (f • x) = f • toLinearMap x + g • x
  apply_xi : ∀ d, toLinearMap (LocalizedModule.mk (xi d) 1) =
    LocalizedModule.mk (-(lambda σ hσ p E • xi (M.monodromy d))) ⟨_, Submonoid.mem_powers _⟩

variable {σ hσ p E} in
/-- The operator `N_{∇_M}` of (10.4.7): `∇_M(m) = -(1/λ) N_{∇_M}(m) du/u`, i.e. `N_{∇_M} = -λu ∇_M`
on `M[1/(λu)]` (`K₀`-linear, satisfying Leibniz for `N_∇ = -λu d/du`).
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 171, prose, equation (10.4.7).
Catalogue: nt-con-the-operator-n-m-attached-to-the-connection-m. -/
def FiberPhiNModule.Connection.monodromyOperator {M : FiberPhiNModule σ hσ p E}
    (c : FiberPhiNModule.Connection σ hσ p E M) :
    L[M.toPhiModule.carrier] →ₗ[K₀] L[M.toPhiModule.carrier] where
  toFun x := -(lambda σ hσ p E * coordinate K₀) • c.toLinearMap x
  map_add' x y := by rw [map_add, smul_add]
  map_smul' a x := by rw [map_smul, RingHom.id_apply, smul_comm]

end PowerSeries.openUnitDiscAlgebra
