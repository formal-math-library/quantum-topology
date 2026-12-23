import Canon.RepresentationTheory.Semilinear.Basic
import Canon.CategoryTheory.Monoidal.Tannakian.Subcategory
import Mathlib.Algebra.Algebra.Subalgebra.Operations
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RingTheory.TensorProduct.Basic

open TensorProduct

namespace Representation

variable {E : Type*} {G : Type*} (B : Type*) [Field E] [Group G] [CommRing B] [Algebra E B]
  [MulSemiringAction G B] [SMulCommClass G E B]
  {V : Type*} [AddCommGroup V] [Module E V] (ρ : Representation E G V)

local notation "𝔽" => FixedPoints.subalgebra E B G

/-- `D_B(V) = (B ⊗_E V)^G`: the invariants of `B ⊗_E V` under `g(b ⊗ v) = g(b) ⊗ ρ(g)(v)`, a
module over `F = B^G` acting on the factor `B`.
See more: Fontaine, Représentations p-adiques semi-stables, 1.3.2.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 67, prose.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §2.1.2, (2.5)–(2.6).
Catalogue: nt-def-the-functor-d-b-and-the-comparison-map-v. -/
noncomputable def periodModule : Submodule (𝔽) (B ⊗[E] V) where
  __ := (invariants ((ofDistribMulAction E G B).tprod ρ)).toAddSubmonoid
  smul_mem' c x hx g := by
    have hc : g • (c : B) = c := c.2 g
    have key : ∀ y : B ⊗[E] V, (ofDistribMulAction E G B).tprod ρ g (c • y) =
        c • (ofDistribMulAction E G B).tprod ρ g y := fun y => by
      induction y using TensorProduct.induction_on with
      | zero => simp only [smul_zero, map_zero]
      | tmul b v => simp only [tprod_apply, Subalgebra.smul_def, smul_tmul', smul_eq_mul, map_tmul,
          ofDistribMulAction_apply_apply, smul_mul', hc]
      | add y z hy hz => simp only [smul_add, map_add, hy, hz]
    exact (key x).trans (congrArg _ (hx g))

/-- The comparison map `α_B(V) : B ⊗_F D_B(V) → B ⊗_E V`, `b ⊗ d ↦ b · d`: the `B`-linear
extension of the inclusion `D_B(V) ⊆ B ⊗_E V`.
See more: Fontaine, Représentations p-adiques semi-stables, 1.3.2.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 67, prose.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §2.1.2, (2.5)–(2.6).
Catalogue: nt-def-the-functor-d-b-and-the-comparison-map-v. -/
noncomputable def periodComparison : B ⊗[𝔽] periodModule B ρ →ₗ[B] B ⊗[E] V :=
  (periodModule B ρ).subtype.liftBaseChange B

section map

variable {ρ} {W : Type*} [AddCommGroup W] [Module E W] {σ : Representation E G W}

/-- `D_B` on morphisms: a `G`-map `f : V → W` induces `D_B(f) : D_B(V) → D_B(W)`, the
restriction of `id_B ⊗ f : B ⊗_E V → B ⊗_E W` to invariants.
See more: Fontaine, Représentations p-adiques semi-stables, 1.3.2.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §2.1.2, (2.5)–(2.6).
Catalogue: nt-def-the-functor-d-b-and-the-comparison-map-v. -/
noncomputable def periodModule.map (f : ρ.IntertwiningMap σ) :
    periodModule B ρ →ₗ[𝔽] periodModule B σ :=
  have equiv (g : G) (x : B ⊗[E] V) :
      (ofDistribMulAction E G B).tprod σ g (f.toLinearMap.baseChange B x) =
        f.toLinearMap.baseChange B ((ofDistribMulAction E G B).tprod ρ g x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul b v => simp only [LinearMap.baseChange_tmul, tprod_apply, map_tmul,
        IntertwiningMap.coe_toLinearMap, f.isIntertwining]
    | add x y hx hy => simp only [map_add, hx, hy]
  ((f.toLinearMap.baseChange B).restrictScalars 𝔽).restrict fun x hx g =>
    (equiv g x).trans (congrArg _ (hx g))

end map

/-- `V` is `B`-admissible: `α_B(V)` is an isomorphism. For `E = ℚ_p`, `G = G_K` this is
`K̄`-admissibility (`B = K̄`) and `P`-admissibility (`B = P = \widehat{K^{ur}}`).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 3.50.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Question 3.52.
Catalogue: nt-def-k-admissible-representation-fontaine-s-admissibility-formali.
Catalogue: nt-def-p-admissible-p-adic-representation-and-trivial-p-representat. -/
def IsPeriodAdmissible : Prop :=
  Function.Bijective (periodComparison B ρ)

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module E V₁] [AddCommGroup V₂] [Module E V₂]
  (ρ₁ : Representation E G V₁) (ρ₂ : Representation E G V₂)

/-- The tensor structure map `D_B(V₁) ⊗_F D_B(V₂) → D_B(V₁ ⊗_E V₂)`,
`(b₁ ⊗ v₁) ⊗ (b₂ ⊗ v₂) ↦ b₁b₂ ⊗ (v₁ ⊗ v₂)`, induced by the product of `B`.
See more: Fontaine, Représentations p-adiques semi-stables, §1.3.4.
Catalogue: nt-con-multiplicative-tensor-structure-map-for-d-b. -/
noncomputable def periodMul :
    periodModule B ρ₁ ⊗[𝔽] periodModule B ρ₂ →ₗ[𝔽] periodModule B (ρ₁.tprod ρ₂) :=
  let μ := (TensorProduct.mk B (B ⊗[E] V₁) (B ⊗[E] V₂)).compr₂
    (AlgebraTensorModule.distribBaseChange E B V₁ V₂).symm.toLinearMap
  let μF := (μ.restrictScalars₁₂ 𝔽 𝔽).compl₁₂ (periodModule B ρ₁).subtype
    (periodModule B ρ₂).subtype
  have equiv (g : G) (x : B ⊗[E] V₁) (y : B ⊗[E] V₂) :
      (ofDistribMulAction E G B).tprod (ρ₁.tprod ρ₂) g (μ x y) =
        μ ((ofDistribMulAction E G B).tprod ρ₁ g x) ((ofDistribMulAction E G B).tprod ρ₂ g y) := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [tprod_apply, map_zero, LinearMap.zero_apply]
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
    | tmul b v =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [tprod_apply, map_zero, map_tmul, ofDistribMulAction_apply_apply]
      | add y y' hy hy' => simp only [map_add, hy, hy']
      | tmul b' w => simp only [tprod_apply, LinearMap.compr₂_apply, mk_apply,
          LinearEquiv.coe_coe, AlgebraTensorModule.distribBaseChange_symm_tmul, map_tmul,
          ofDistribMulAction_apply_apply, smul_mul', μ]
  TensorProduct.lift <| LinearMap.mk₂ _
    (fun (x : periodModule B ρ₁) (y : periodModule B ρ₂) =>
      ⟨μF x y, fun g => (equiv g x y).trans (by rw [x.2 g, y.2 g]; rfl)⟩)
    (fun x x' y => Subtype.ext (μF.map_add₂ x x' y))
    (fun c x y => Subtype.ext (μF.map_smul₂ c x y))
    (fun x y y' => Subtype.ext ((μF x).map_add y y'))
    (fun c x y => Subtype.ext ((μF x).map_smul c y))

/-- The duality pairing `D_B(V) × D_B(V*) → F`, `(x, y) ↦ ev(x · y)` (tensor structure map, then
`D_B(ev : V ⊗ V* → E)` and `D_B(E) = F`), as an `F`-linear map `D_B(V*) → Hom_F(D_B(V), F)`.
See more: Fontaine, Représentations p-adiques semi-stables, §1.3.4, second part.
Catalogue: nt-con-duality-pairing-on-d-b. -/
noncomputable def periodPairing :
    periodModule B ρ.dual →ₗ[𝔽] Module.Dual 𝔽 (periodModule B ρ) :=
  let ψ := (AlgebraTensorModule.rid E B B).toLinearMap ∘ₗ (contractRight E V).baseChange B
  let ψF := ψ.restrictScalars 𝔽 ∘ₗ (periodModule B (ρ.tprod ρ.dual)).subtype
  have equiv (g : G) (z : B ⊗[E] (V ⊗[E] Module.Dual E V)) :
      g • ψ z = ψ ((ofDistribMulAction E G B).tprod (ρ.tprod ρ.dual) g z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero, tprod_apply, dual_apply]
    | add z z' hz hz' => simp only [map_add, smul_add, hz, hz']
    | tmul b t =>
      induction t using TensorProduct.induction_on with
      | zero => simp only [tmul_zero, map_zero, smul_zero, tprod_apply, dual_apply]
      | add t t' ht ht' => simp only [tmul_add, map_add, smul_add, ht, ht']
      | tmul v φ => simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
          LinearMap.baseChange_tmul, contractRight_apply, AlgebraTensorModule.rid_tmul,
          smul_comm g (φ v) b, tprod_apply, dual_apply, map_tmul, ofDistribMulAction_apply_apply,
          Module.Dual.transpose_apply, inv_self_apply, ψ]
  let ev : periodModule B (ρ.tprod ρ.dual) →ₗ[𝔽] 𝔽 :=
    { toFun := fun z => ⟨ψF z, fun g => (equiv g z).trans (congrArg ψ (z.2 g))⟩
      map_add' := fun z z' => Subtype.ext (ψF.map_add z z')
      map_smul' := fun c z => Subtype.ext (ψF.map_smul c z) }
  (TensorProduct.curry (ev ∘ₗ periodMul B ρ ρ.dual)).flip

/-- `D*_B(V)`: the `G`-equivariant `E`-linear maps `f : V → B`, `f(ρ(g)v) = g(f(v))`, i.e. the
invariants of `Hom_E(V, B)`, as a module over `F = B^G`.
See more: Fontaine, Représentations p-adiques semi-stables, §1.3.3, remark.
Catalogue: nt-def-contravariant-dual-functor-d-b. -/
def dualPeriodModule : Submodule (𝔽) (V →ₗ[E] B) where
  carrier := {f | ∀ (g : G) (v : V), f (ρ g v) = g • f v}
  add_mem' hf hf' g v := by simp only [LinearMap.add_apply, hf g v, hf' g v, smul_add]
  zero_mem' g v := by simp only [LinearMap.zero_apply, smul_zero]
  smul_mem' c f hf g v := by
    simp only [LinearMap.smul_apply, Subalgebra.smul_def, smul_eq_mul, hf g v, smul_mul',
      show g • (c : B) = c from c.2 g]

section map

variable {ρ} {W : Type*} [AddCommGroup W] [Module E W] {σ : Representation E G W}

/-- `D*_B` on morphisms (contravariant): a `G`-map `f : V → W` induces
`D*_B(f) : D*_B(W) → D*_B(V)`, `φ ↦ φ ∘ f`.
See more: Fontaine, Représentations p-adiques semi-stables, §1.3.3, remark.
Catalogue: nt-def-contravariant-dual-functor-d-b. -/
def dualPeriodModule.map (f : ρ.IntertwiningMap σ) :
    dualPeriodModule B σ →ₗ[𝔽] dualPeriodModule B ρ where
  toFun φ := ⟨(φ : W →ₗ[E] B) ∘ₗ f.toLinearMap, fun g v => by
    simp only [LinearMap.comp_apply, IntertwiningMap.coe_toLinearMap, f.isIntertwining]
    exact φ.2 g (f v)⟩
  map_add' φ ψ := Subtype.ext (LinearMap.add_comp _ _ _)
  map_smul' c φ := Subtype.ext (LinearMap.smul_comp _ _ _)

end map

variable (E G) in
/-- `B` is *`G`-regular* relative to Fontaine's chosen ambient category `Rep(G)`, given as
`R : FDRep.AmbientSubcategory E G`: `B ≠ 0`, and (G-R1) `B` is reduced; (G-R2) `α_B(V)` is
injective for every `V` in `Rep(G)`, i.e. every `V : FDRep E G` with `R.property V`; (G-R3) every
`b ≠ 0` whose line `E·b` over the coefficient field `E` is `G`-stable is a unit. A line over
`F = B^G`, which may be larger than `E`, does not have to be spanned by a unit when it is stable.
See more: Fontaine, Représentations p-adiques semi-stables, Définition 1.4.1.
Catalogue: nt-def-g-regular-ring. -/
structure _root_.MulSemiringAction.IsGRegular (R : FDRep.AmbientSubcategory E G) : Prop where
  /-- `B` is a nonzero ring. -/ nontrivial : Nontrivial B
  /-- (G-R1) `B` is reduced. -/ isReduced : IsReduced B
  /-- (G-R2) the comparison map is injective on `Rep(G)`. -/
  injective_periodComparison (V : FDRep E G) (hV : R.property V) :
    Function.Injective (periodComparison B V.ρ)
  /-- (G-R3) a nonzero `b` with `G`-stable line `E·b` is invertible. -/
  isUnit_of_smul_mem_line (b : B) (hb : b ≠ 0) (h : ∀ g : G, ∃ c : E, g • b = c • b) : IsUnit b

/-- The `B`-admissible objects of `Rep(G)`; `Rep^B(G)` is the full subcategory they span.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §2.1.2, Theorem 2.13(2).
Catalogue: nt-def-category-of-b-admissible-f-representations. -/
def _root_.FDRep.admissible : CategoryTheory.ObjectProperty (FDRep E G) :=
  fun V => IsPeriodAdmissible B V.ρ

/-- `Rep^B(G)`, the full subcategory of `B`-admissible representations.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §2.1.2, Theorem 2.13(2).
Catalogue: nt-def-category-of-b-admissible-f-representations. -/
abbrev _root_.FDRep.Admissible : Type _ := (FDRep.admissible (E := E) (G := G) B).FullSubcategory

end Representation

namespace SemilinearRep

variable {G : Type*} {B : Type*} {X : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
  [MulSemiringAction G B] [ContinuousSMul G B] [AddCommGroup X] [Module B X]
  [TopologicalSpace X] [IsModuleTopology B X] (ρ : SemilinearRep G B X)

/-- The invariants `X^G`, a module over `B^G`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §3.5.2, p. 63, prose.
Catalogue: nt-def-trivial-k-representation. -/
def invariants : Submodule (FixedPoints.subring B G) X where
  carrier := {x | ∀ g : G, ρ.act g x = x}
  add_mem' hx hy g := by rw [map_add, hx g, hy g]
  zero_mem' g := map_zero _
  smul_mem' c x hx g := show ρ.act g ((c : B) • x) = (c : B) • x by
    rw [ρ.act_smul, show g • (c : B) = c from c.2 g, hx g]

/-- The comparison map `α_X : B ⊗_{B^G} X^G → X`, `b ⊗ x ↦ b · x`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §3.5.2, p. 63, prose.
Catalogue: nt-def-trivial-k-representation. -/
noncomputable def comparison : B ⊗[FixedPoints.subring B G] ρ.invariants →ₗ[B] X :=
  ρ.invariants.subtype.liftBaseChange B

/-- `X` is *trivial* (for `B = K̄`, `G = G_K`: a trivial `K̄`-representation; for `B = P`, a
trivial `P`-representation): `α_X : B ⊗_{B^G} X^G → X` is an isomorphism.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §3.5.2, p. 63, prose.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Question 3.52.
Catalogue: nt-def-trivial-k-representation.
Catalogue: nt-def-p-admissible-p-adic-representation-and-trivial-p-representat. -/
def IsComparisonIso : Prop :=
  Function.Bijective ρ.comparison

end SemilinearRep
