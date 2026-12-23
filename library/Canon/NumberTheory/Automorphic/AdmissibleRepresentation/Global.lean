import Canon.NumberTheory.Automorphic.Quaternion.Adelic
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RepresentationTheory.Basic

open Filter RestrictedTensorProduct

noncomputable section

universe w
namespace GlobalHeckeAlgebra

variable {V : Type*} {H : V → Type*} [∀ v, NonUnitalSemiring (H v)] [∀ v, Module ℂ (H v)]
  [∀ v, IsScalarTower ℂ (H v) (H v)] [∀ v, SMulCommClass ℂ (H v) (H v)] {ε : ∀ v, H v}
  [Fact (∀ᶠ v in cofinite, IsIdempotentElem (ε v))] {W : Type w} [AddCommGroup W] [Module ℂ W]

/-- A representation `π` of `H` on `W` is admissible: (i) `W` is spanned by the `π(f)w`, `f ∈ H_1`;
(ii) `π(ξ)W` is finite dimensional for every elementary idempotent `ξ`; (iii) for archimedean `v₀`,
`f ↦ π(f ⊗ ⊗_{v ≠ v₀} ξ_v)w` is continuous on `ξ_{v₀} H_{v₀} ξ_{v₀}`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, conditions (i)-(iii), p. 156.
Catalogue: nt-def-admissible-representation-7. -/
structure IsAdmissible [DecidableEq V] [tH : ∀ v, TopologicalSpace (H v)] (P : ∀ v, H v → Prop)
    (B : ∀ v, Submodule ℂ (H v)) (Sa : Set V)
    (π : GlobalHeckeAlgebra H ε →ₙₐ[ℂ] Module.End ℂ W) : Prop where
  /-- (i): every `w` is a combination of vectors `π(f)w'` with `f ∈ H_1`. -/
  span_functionPart :
    ∀ w : W, w ∈ Submodule.span ℂ {u | ∃ f ∈ functionPart (ε := ε) B, ∃ w', π f w' = u}
  /-- (ii): the range of `π(ξ)` is finite dimensional for elementary idempotents `ξ`. -/
  finiteDimensional_range :
    ∀ ξ, IsElementaryIdempotent P ξ → FiniteDimensional ℂ (LinearMap.range (π ξ))
  /-- (iii): continuity in the archimedean component `f ∈ ξ_{v₀} H_{v₀} ξ_{v₀}`. -/
  continuous_arch : ∀ v₀ ∈ Sa, ∀ x : Tuple ε, (∀ v, P v (x.1 v)) → ∀ (w : W) (φ : Module.Dual ℂ W),
    Continuous fun f : {f : H v₀ // x.1 v₀ * f * x.1 v₀ = f} =>
      φ (π (tprod ℂ ε ⟨Function.update x.1 v₀ f.1, (x.2.and (eventually_cofinite_ne v₀)).mono
        fun _ h => (Function.update_of_ne h.2 _ _).trans h.1⟩) w)

variable (ε) in
/-- Local representations `π_v` of `H_v` on `X_v` with vectors `e_v`, such that for almost all `v`:
`π_v(ε_v) e_v = e_v`, `e_v ≠ 0` and `π_v(ε_v) X_v` has dimension one (so `e_v` spans it).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 157.
Catalogue: nt-con-restricted-tensor-product-of-local-representations. -/
structure LocalRepData (X : V → Type*) [∀ v, AddCommGroup (X v)] [∀ v, Module ℂ (X v)] where
  /-- The local representation `π_v` of `H_v` on `X_v`. -/
  rep : ∀ v, H v →ₙₐ[ℂ] Module.End ℂ (X v)
  /-- The distinguished vectors `e_v`. -/
  vec : ∀ v, X v
  /-- `π_v(ε_v) e_v = e_v` for almost all `v`. -/
  rep_vec : ∀ᶠ v in cofinite, rep v (ε v) (vec v) = vec v
  /-- `e_v ≠ 0` for almost all `v`. -/
  vec_ne_zero : ∀ᶠ v in cofinite, vec v ≠ 0
  /-- `π_v(ε_v)` has rank one for almost all `v`. -/
  finrank_range : ∀ᶠ v in cofinite, Module.finrank ℂ (LinearMap.range (rep v (ε v))) = 1

/-- `π = ⊗π_v`: the representation `π(⊗f_v)(⊗w_v) = ⊗π_v(f_v)w_v` of `H` on `⊗_{e_v} X_v`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 157.
Catalogue: nt-con-restricted-tensor-product-of-local-representations. -/
def LocalRepData.tensorRep {X : V → Type*} [∀ v, AddCommGroup (X v)] [∀ v, Module ℂ (X v)]
    (d : LocalRepData ε X) :
    GlobalHeckeAlgebra H ε →ₙₐ[ℂ] Module.End ℂ (RestrictedTensorProduct ℂ X d.vec) :=
  RestrictedTensorProduct.action d.rep d.rep_vec

/-- `π` is factorizable: equivalent to `⊗π_v` for local representations `π_v` admissible in the
local sense `A` (local admissibility of `H_v`-modules is taken as an input).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 158.
Catalogue: nt-def-factorizable-representation-2. -/
def IsFactorizable
    (A : ∀ v (Y : Type w) [AddCommGroup Y] [Module ℂ Y], (H v →ₙₐ[ℂ] Module.End ℂ Y) → Prop)
    (π : GlobalHeckeAlgebra H ε →ₙₐ[ℂ] Module.End ℂ W) : Prop :=
  ∃ (X : V → Type w) (_ : ∀ v, AddCommGroup (X v)) (_ : ∀ v, Module ℂ (X v))
    (d : LocalRepData ε X), (∀ v, A v (X v) (d.rep v)) ∧
    ∃ T : W ≃ₗ[ℂ] RestrictedTensorProduct ℂ X d.vec, ∀ f w, T (π f w) = d.tensorRep f (T w)

/-- `π` is unitary: some positive definite hermitian form has `(π(f)w₁, w₂) = (w₁, π(f*)w₂)`, where
`(⊗f_v)* = ⊗ s_v(f_v)` for the local conjugate-linear anti-multiplicative involutions `s_v`
(`s_v f(g) = conj f(g⁻¹)`).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 163.
Catalogue: nt-def-unitary-representation-3. -/
def IsUnitary (s : ∀ v, H v →ₗ⋆[ℂ] H v) (hs : ∀ᶠ v in cofinite, s v (ε v) = ε v)
    (_hs_mul : ∀ v a b, s v (a * b) = s v b * s v a) (_hs_inv : ∀ v a, s v (s v a) = a)
    (π : GlobalHeckeAlgebra H ε →ₙₐ[ℂ] Module.End ℂ W) : Prop :=
  ∃ c : InnerProductSpace.Core ℂ W, ∀ (x : Tuple ε) (w₁ w₂ : W),
    @inner ℂ W c.toInner (π (tprod ℂ ε x) w₁) w₂ = @inner ℂ W c.toInner w₁
      (π (tprod ℂ ε ⟨fun v => s v (x.1 v),
        (hs.and x.2).mono fun _ h => by simp only [h.2, h.1]⟩) w₂)

variable (c : ∀ v, H v →ₗ[ℂ] H v) (hc : ∀ᶠ v in cofinite, c v (ε v) = ε v)
  (hc_mul : ∀ v a b, c v (a * b) = c v b * c v a)

/-- The dual action `π̃(f)λ = λ ∘ π(f̌)` on all of `W*`, for `(⊗f_v)ˇ = ⊗ c_v(f_v)` with the local
linear anti-multiplicative involutions `c_v` (`c_v f(g) = f(g⁻¹)`).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 161.
Catalogue: nt-def-contragredient-representation-2. -/
def contragredientDual (_hc_inv : ∀ v a, c v (c v a) = a)
    (π : GlobalHeckeAlgebra H ε →ₙₐ[ℂ] Module.End ℂ W) :
    GlobalHeckeAlgebra H ε →ₙₐ[ℂ] Module.End ℂ (Module.Dual ℂ W) where
  toFun f := (π (RestrictedTensorProduct.map c hc f)).dualMap
  map_smul' r f := by
    ext; simp only [map_smul, LinearMap.dualMap_apply, LinearMap.smul_apply, smul_eq_mul,
      MonoidHom.id_apply]
  map_zero' := by ext; simp only [map_zero, LinearMap.dualMap_apply, LinearMap.zero_apply]
  map_add' f g := by ext; simp only [map_add, LinearMap.dualMap_apply, LinearMap.add_apply]
  map_mul' f g := by
    have h : (lmul ℂ ε).compr₂ (RestrictedTensorProduct.map c hc) = (lmul ℂ ε).flip.compl₁₂
        (RestrictedTensorProduct.map c hc) (RestrictedTensorProduct.map c hc) :=
      Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun x => LinearMap.ext_ring <|
      Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun y => LinearMap.ext_ring <| by
        change RestrictedTensorProduct.map c hc (lmul ℂ ε (tprod ℂ ε x) (tprod ℂ ε y)) =
          lmul ℂ ε (RestrictedTensorProduct.map c hc (tprod ℂ ε y))
            (RestrictedTensorProduct.map c hc (tprod ℂ ε x))
        simp only [lmul, RestrictedTensorProduct.map₂, RestrictedTensorProduct.map₂Aux,
          RestrictedTensorProduct.map, lift_tprod,
          RestrictedMultilinearMap.coe_mk, LinearMap.mul_apply', hc_mul]
    have hfg := LinearMap.congr_fun₂ h f g
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
      ← mul_def] at hfg
    ext φ w
    simp only [hfg, map_mul, Module.End.mul_apply, LinearMap.dualMap_apply]

/-- The space `W̃ = H·W*` of the contragredient: the span of the `π̃(f)λ`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 161.
Catalogue: nt-def-contragredient-representation-2. -/
def contragredientSpace (hc_inv : ∀ v a, c v (c v a) = a)
    (π : GlobalHeckeAlgebra H ε →ₙₐ[ℂ] Module.End ℂ W) :
    Submodule ℂ (Module.Dual ℂ W) :=
  Submodule.span ℂ {μ | ∃ f l, contragredientDual c hc hc_mul hc_inv π f l = μ}

/-- The contragredient `π̃` of `π`: `π̃(f)λ = λ ∘ π(f̌)` on `W̃ = H·W*`, for the involution
`f ↦ f̌ = ⊗c_v(f_v)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 161.
Catalogue: nt-def-contragredient-representation-2. -/
def contragredient (hc_inv : ∀ v a, c v (c v a) = a)
    (π : GlobalHeckeAlgebra H ε →ₙₐ[ℂ] Module.End ℂ W) :
    GlobalHeckeAlgebra H ε →ₙₐ[ℂ] Module.End ℂ (contragredientSpace c hc hc_mul hc_inv π) where
  toFun f := (contragredientDual c hc hc_mul hc_inv π f).restrict fun _ hμ => by
    refine (Submodule.span_le (p := (contragredientSpace c hc hc_mul hc_inv π).comap
      (contragredientDual c hc hc_mul hc_inv π f))).2 ?_ hμ
    rintro _ ⟨g, l, rfl⟩
    exact Submodule.subset_span ⟨f * g, l, by rw [map_mul]; rfl⟩
  map_smul' r f := LinearMap.ext fun μ => Subtype.ext (by
    simp only [map_smul, LinearMap.restrict_apply, LinearMap.smul_apply, MonoidHom.id_apply,
      SetLike.mk_smul_mk])
  map_zero' := LinearMap.ext fun μ => Subtype.ext (by
    simp only [map_zero, LinearMap.restrict_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero])
  map_add' f g := LinearMap.ext fun μ => Subtype.ext (by
    simp only [map_add, LinearMap.restrict_apply, LinearMap.add_apply, AddMemClass.mk_add_mk])
  map_mul' f g := LinearMap.ext fun μ => Subtype.ext (by
    simp only [map_mul, LinearMap.restrict_apply, Module.End.mul_apply])

/-- The twist `χ ⊗ π = π ∘ ⊗τ_v`, `τ_v(f) = (χ_v ∘ ν) f` (`τ_v(ε_v) = ε_v` where `χ_v` is
unramified).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 161.
Catalogue: nt-def-contragredient-representation-2. -/
def twist (τ : ∀ v, H v →ₙₐ[ℂ] H v) (hτ : ∀ᶠ v in cofinite, τ v (ε v) = ε v)
    (π : GlobalHeckeAlgebra H ε →ₙₐ[ℂ] Module.End ℂ W) :
    GlobalHeckeAlgebra H ε →ₙₐ[ℂ] Module.End ℂ W where
  toFun f := π (RestrictedTensorProduct.map (fun v => (τ v : H v →ₗ[ℂ] H v)) hτ f)
  map_smul' r f := by simp only [map_smul, MonoidHom.id_apply]
  map_zero' := by simp only [map_zero]
  map_add' f g := by simp only [map_add]
  map_mul' f g := by
    have h : (lmul ℂ ε).compr₂ (RestrictedTensorProduct.map (fun v => (τ v : H v →ₗ[ℂ] H v)) hτ)
        = (lmul ℂ ε).compl₁₂ (RestrictedTensorProduct.map (fun v => (τ v : H v →ₗ[ℂ] H v)) hτ)
          (RestrictedTensorProduct.map (fun v => (τ v : H v →ₗ[ℂ] H v)) hτ) :=
      Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun x => LinearMap.ext_ring <|
      Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun y => LinearMap.ext_ring <| by
        change RestrictedTensorProduct.map _ hτ (lmul ℂ ε (tprod ℂ ε x) (tprod ℂ ε y)) =
          lmul ℂ ε (RestrictedTensorProduct.map _ hτ (tprod ℂ ε x))
            (RestrictedTensorProduct.map _ hτ (tprod ℂ ε y))
        simp only [lmul, RestrictedTensorProduct.map₂, RestrictedTensorProduct.map₂Aux,
          RestrictedTensorProduct.map, lift_tprod,
          RestrictedMultilinearMap.coe_mk, LinearMap.mul_apply', LinearMap.coe_coe, map_mul]
    have hfg := LinearMap.congr_fun₂ h f g
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, ← mul_def] at hfg
    simp only [hfg, map_mul]

/-- The representations attached to `π`: of `Ĝ_{S_a}` (acting on `H` by translation), of `A_v`
(`U(𝔤_v)`, `𝔤_v` the complexified Lie algebra of `G_v`) for `v ∈ S_a`, and of `Z_A`, each with
`ρ(x)π(f) = π(x • f)` (which determines `ρ` on `W = π(H_1)W`). The actions on `H` are `ℂ`-linear
and commute with right multiplication, `x • (f * h) = (x • f) * h`, as translation does with
convolution.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 161.
Catalogue: nt-con-representations-of-sa-the-archimedean-universal-enveloping-a. -/
structure AttachedRepresentations (G Z : Type*) [Monoid G] [Monoid Z]
    [DistribMulAction G (GlobalHeckeAlgebra H ε)] [SMulCommClass G ℂ (GlobalHeckeAlgebra H ε)]
    [IsScalarTower G (GlobalHeckeAlgebra H ε) (GlobalHeckeAlgebra H ε)]
    [DistribMulAction Z (GlobalHeckeAlgebra H ε)] [SMulCommClass Z ℂ (GlobalHeckeAlgebra H ε)]
    [IsScalarTower Z (GlobalHeckeAlgebra H ε) (GlobalHeckeAlgebra H ε)]
    (Sa : Set V) (𝔤 : V → Type*) [∀ v, LieRing (𝔤 v)] [∀ v, LieAlgebra ℂ (𝔤 v)]
    [∀ v, Module (UniversalEnvelopingAlgebra ℂ (𝔤 v)) (GlobalHeckeAlgebra H ε)]
    [∀ v, IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ (𝔤 v)) (GlobalHeckeAlgebra H ε)]
    [∀ v, IsScalarTower (UniversalEnvelopingAlgebra ℂ (𝔤 v)) (GlobalHeckeAlgebra H ε)
      (GlobalHeckeAlgebra H ε)]
    (π : GlobalHeckeAlgebra H ε →ₙₐ[ℂ] Module.End ℂ W) where
  /-- The representation of `Ĝ_{S_a}` on `W`. -/
  finiteRep : Representation ℂ G W
  /-- `ρ(g)π(f) = π(g • f)`. -/
  finiteRep_comp : ∀ g f, finiteRep g ∘ₗ π f = π (g • f)
  /-- The representation of `A_v` on `W`, `v` archimedean. -/
  envelopingRep : ∀ v ∈ Sa, UniversalEnvelopingAlgebra ℂ (𝔤 v) →ₐ[ℂ] Module.End ℂ W
  /-- `ρ_v(X)π(f) = π(X • f)`. -/
  envelopingRep_comp : ∀ v (hv : v ∈ Sa) X f, envelopingRep v hv X ∘ₗ π f = π (X • f)
  /-- The representation of `Z_A` on `W`. -/
  centerRep : Representation ℂ Z W
  /-- `ρ(z)π(f) = π(z • f)`. -/
  centerRep_comp : ∀ z f, centerRep z ∘ₗ π f = π (z • f)

end GlobalHeckeAlgebra

end
