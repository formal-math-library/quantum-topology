import Canon.RepresentationTheory.Lie.RelativeCohomology
import Canon.NumberTheory.Automorphic.RelativeTraceFormula.Basic

open MeasureTheory TensorProduct LieModule.Cohomology AutomorphicRepresentation
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

/-- A `(𝔤, K)`-action on a complex space `M` (`𝔤` a real Lie algebra, `K` acting on `𝔤` by `Ad`):
`𝔤` acts `ℂ`-linearly with `[X, Y] ↦ XY - YX`, `K` by a representation `ρ`, and
`ρ(k) X ρ(k)⁻¹ = Ad(k) X`.
See more: getz-hahn, Definition 15.14.
Catalogue: nt-def-cohomological-vector. -/
structure GKAction (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (K : Type*) [Group K]
    (Ad : K →* Module.End ℝ 𝔤) (M : Type*) [AddCommGroup M] [Module ℂ M] where
  /-- The action of `𝔤`. -/
  lie : 𝔤 →ₗ[ℝ] Module.End ℂ M
  map_lie : ∀ X Y : 𝔤, lie ⁅X, Y⁆ = lie X * lie Y - lie Y * lie X
  /-- The action of `K`. -/
  rep : Representation ℂ K M
  conj_eq : ∀ (k : K) (X : 𝔤), rep k * lie X * rep k⁻¹ = lie (Ad k X)

namespace GKAction

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {K : Type*} [Group K]
  {Ad : K →* Module.End ℝ 𝔤} {M : Type*} [AddCommGroup M] [Module ℂ M] (a : GKAction 𝔤 K Ad M)

/-- The action of `𝔤` as a Lie algebra map `𝔤 → End_ℝ(M)`.
See more: getz-hahn, Definition 15.14.
Catalogue: nt-def-cohomological-vector. -/
def lieHom : 𝔤 →ₗ⁅ℝ⁆ Module.End ℝ M where
  toFun X := (a.lie X).restrictScalars ℝ
  map_add' X Y := by
    ext
    simp only [map_add, LinearMap.restrictScalars_add, LinearMap.add_apply,
      LinearMap.coe_restrictScalars]
  map_smul' t X := by
    ext
    simp only [map_smul, LinearMap.restrictScalars_smul, LinearMap.smul_apply,
      LinearMap.coe_restrictScalars, RingHom.id_apply]
  map_lie' {X Y} := by
    ext
    simp only [a.map_lie, LinearMap.coe_restrictScalars, LinearMap.sub_apply, Module.End.mul_apply,
      LieRing.of_associative_ring_bracket]

/-- `M` as a Lie module of `𝔤`, `⁅X, m⁆ = X · m`.
See more: getz-hahn, Definition 15.14.
Catalogue: nt-def-cohomological-vector. -/
abbrev lieRingModule : LieRingModule 𝔤 M := LieRingModule.compLieHom M a.lieHom

/-- The action of `K` as a real representation.
See more: getz-hahn, Definition 15.14.
Catalogue: nt-def-cohomological-vector. -/
def realRep : Representation ℝ K M where
  toFun k := (a.rep k).restrictScalars ℝ
  map_one' := by ext; simp only [map_one, LinearMap.coe_restrictScalars, Module.End.one_apply]
  map_mul' k l := by ext; simp only [map_mul, LinearMap.coe_restrictScalars, Module.End.mul_apply]

/-- The `(𝔤, K)`-action underlying a `(𝔤, K)`-module.
See more: getz-hahn, Definition 15.15.
Catalogue: nt-def-cohomological-representation-2. -/
def ofGKModule [TopologicalSpace K] {𝔨 : LieSubalgebra ℝ 𝔤} {exp : 𝔨 → K}
    (Mi : GKModule 𝔤 K Ad 𝔨 exp M) : GKAction 𝔤 K Ad M :=
  ⟨Mi.lie, Mi.map_lie, Mi.rep, Mi.conj_eq⟩

/-- The tensor product `W ⊗ V`: `X(w ⊗ v) = Xw ⊗ v + w ⊗ Xv`, `k(w ⊗ v) = kw ⊗ kv`.
See more: getz-hahn, §15.6, unnumbered (eq. 15.6.2).
Catalogue: nt-def-cuspidal-cohomology. -/
def tensor {V : Type*} [AddCommGroup V] [Module ℂ V] (b : GKAction 𝔤 K Ad V) :
    GKAction 𝔤 K Ad (M ⊗[ℂ] V) where
  lie :=
    { toFun := fun X => (a.lie X).rTensor V + (b.lie X).lTensor M
      map_add' := fun X Y => by
        simp only [map_add, LinearMap.rTensor_add, LinearMap.lTensor_add]; abel
      map_smul' := fun t X => TensorProduct.ext' fun w v => by
        simp only [map_smul, RingHom.id_apply, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, smul_add, ← Complex.coe_smul, smul_tmul',
          tmul_smul] }
  map_lie X Y := TensorProduct.ext' fun w v => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.sub_apply,
      Module.End.mul_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, a.map_lie, b.map_lie,
      tmul_sub, sub_tmul, map_add]
    abel
  rep := Representation.tprod a.rep b.rep
  conj_eq k X := TensorProduct.ext' fun w v => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Module.End.mul_apply,
      Representation.tprod_apply, map_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add,
      Representation.self_inv_apply, ← a.conj_eq k X, ← b.conj_eq k X]

/-- `f ∈ C^q(𝔤, M)` defines a nonzero class in `H^q(𝔤, K; M)` (`𝔨` the Lie algebra of `K`): `f` is
a `(𝔤, K)`-cocycle and not a coboundary.
See more: getz-hahn, Definition 15.14.
Catalogue: nt-def-cohomological-vector. -/
def IsNonzeroClass (𝔨 : LieSubalgebra ℝ 𝔤) (q : ℕ) (f : 𝔤 [⋀^Fin q]→ₗ[ℝ] M) : Prop :=
  letI := a.lieRingModule
  haveI := LieModule.compLieHom M a.lieHom
  f ∈ cocycles ℝ 𝔤 M (gKCochain ℝ 𝔤 M 𝔨 Ad a.realRep) q ∧
    f ∉ coboundaries ℝ 𝔤 M (gKCochain ℝ 𝔤 M 𝔨 Ad a.realRep) q

/-- `H^q(𝔤, K; M)` of a `(𝔤, K)`-action, as a real vector space.
See more: getz-hahn, §15.6, unnumbered (eq. 15.6.2).
Catalogue: nt-def-cuspidal-cohomology. -/
abbrev cohomology (𝔨 : LieSubalgebra ℝ 𝔤) (q : ℕ) : Type _ :=
  letI := a.lieRingModule
  haveI := LieModule.compLieHom M a.lieHom
  LieModule.gKCohomology ℝ 𝔤 M 𝔨 Ad a.realRep q

/-- The classes in `H^q(𝔤, K; M)` of the cocycles valued in a subspace `L ≤ M`.
See more: getz-hahn, §15.6, unnumbered (eq. 15.6.3).
Catalogue: nt-def-isotypic-component. -/
def classesIn (𝔨 : LieSubalgebra ℝ 𝔤) (q : ℕ) (L : Submodule ℂ M) :
    Submodule ℝ (a.cohomology 𝔨 q) :=
  letI := a.lieRingModule
  haveI := LieModule.compLieHom M a.lieHom
  let S := gKCochain ℝ 𝔤 M 𝔨 Ad a.realRep
  Submodule.span ℝ (Submodule.mkQ ((coboundaries ℝ 𝔤 M S q).comap (cocycles ℝ 𝔤 M S q).subtype) ''
    {f : cocycles ℝ 𝔤 M S q | ∀ z, (f : 𝔤 [⋀^Fin q]→ₗ[ℝ] M) z ∈ L})

/-- `π_∞` is cohomological: `H^q(𝔤, K; π_∞ ⊗ V) ≠ 0` (a cochain defines a nonzero class) for some
degree `q` and some finite-dimensional `V` in the class `𝒱` of coefficient systems, the
differentials of the finite-dimensional algebraic representations of `G` (supplied as data, `G`
not being an algebraic group here). A cuspidal automorphic representation `π` is cohomological
when `(ofGKModule π_∞).IsCohomological 𝔨 𝒱`.
See more: getz-hahn, Definition 15.15.
Catalogue: nt-def-cohomological-representation-2. -/
def IsCohomological (𝔨 : LieSubalgebra ℝ 𝔤)
    (𝒱 : ∀ (V : Type) [AddCommGroup V] [Module ℂ V], GKAction 𝔤 K Ad V → Prop) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (b : GKAction 𝔤 K Ad V), 𝒱 V b ∧ ∃ (q : ℕ) (f : 𝔤 [⋀^Fin q]→ₗ[ℝ] M ⊗[ℂ] V),
    (a.tensor b).IsNonzeroClass 𝔨 q f

end GKAction

section Automorphic

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H} {Ginf : Type*} [Group Ginf]
  [TopologicalSpace Ginf] [ChartedSpace H Ginf] [LieGroup 𝓜 ∞ Ginf] {Gfin : Type*} [Group Gfin]
  [TopologicalSpace Gfin] {Kinf : Subgroup Ginf} (D : LieGroup.LieAlgebraDatum 𝓜 Ginf)
  [MeasurableSpace Ginf] [MeasurableSpace Gfin] [BorelSpace Ginf] [BorelSpace Gfin]
  [SecondCountableTopologyEither Ginf Gfin] (Γ : Subgroup (Ginf × Gfin)) (A : Subgroup Ginf)
  (μ : Measure (Quotient (QuotientGroup.rightRel (Γ ⊔ A.prod ⊥))))
  (𝒩 : Set (Subgroup (Ginf × Gfin)))
  (μN : ∀ N : Subgroup (Ginf × Gfin), Measure (Quotient (QuotientGroup.rightRel (Γ.subgroupOf N))))
  (hμN : ∀ N ∈ 𝒩, AutomorphicForm.IsConstantTermMeasure Γ N (μN N)) (ν : Measure (Ginf × Gfin))
  [ν.IsHaarMeasure]

namespace AutomorphicForm

variable (𝓜) in
/-- `A = C^∞(Γ\G(𝔸)/K)`: `φ` smooth (in `G(ℝ)`; locally constant in `G(𝔸^∞)`), `φ(γg) = φ(g)` for
`γ ∈ Γ` and `φ(g k) = φ(g)` for `k ∈ K ≤ G(𝔸^∞)`. For `C^∞(G(ℚ)A_G\G(𝔸))^K` take `Γ ⊔ A × 1`.
See more: getz-hahn, p. 83, prose.
Catalogue: nt-not-notation-a-for-smooth-automorphic-functions. -/
def smoothAutomorphicFunctions (Γ : Subgroup (Ginf × Gfin)) (K : Subgroup Gfin) :
    Submodule ℂ (Ginf × Gfin → ℂ) :=
  smoothInfFunctions 𝓜 Ginf Gfin ⊓
  { carrier := {φ | (∀ x, IsLocallyConstant fun y => φ (x, y)) ∧ (∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) ∧
      ∀ k ∈ K, ∀ g, φ (g * (1, k)) = φ g}
    zero_mem' := ⟨fun _ => IsLocallyConstant.const 0, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    add_mem' := fun ⟨h₁, h₂, h₃⟩ ⟨h₁', h₂', h₃'⟩ => ⟨fun x => (h₁ x).add (h₁' x),
      fun γ hγ g => by simp only [Pi.add_apply, h₂ γ hγ, h₂' γ hγ],
      fun k hk g => by simp only [Pi.add_apply, h₃ k hk, h₃' k hk]⟩
    smul_mem' := fun c φ ⟨h₁, h₂, h₃⟩ => ⟨fun x => (h₁ x).comp (c • ·),
      fun γ hγ g => by simp only [Pi.smul_apply, h₂ γ hγ],
      fun k hk g => by simp only [Pi.smul_apply, h₃ k hk]⟩ }

variable {Ad : Kinf →* Module.End ℝ (GroupLieAlgebra 𝓜 Ginf)}

/-- A `(𝔤, K_∞)`-action on a space `W` of functions on `G(𝔸)` is the right regular one:
`(Xφ)(g) = d/dt φ(g exp tX)|_{t=0}` and `(kφ)(g) = φ(g (k, 1))`.
See more: getz-hahn, Definition 15.14.
Catalogue: nt-def-cohomological-vector. -/
structure _root_.GKAction.IsRightRegular {W : Submodule ℂ (Ginf × Gfin → ℂ)}
    (a : GKAction (GroupLieAlgebra 𝓜 Ginf) Kinf Ad W) : Prop where
  lie_apply : ∀ X (φ : W), (a.lie X φ : Ginf × Gfin → ℂ) = gkAction 𝓜 Ginf Kinf D (.inl X) φ
  rep_apply : ∀ k (φ : W), (a.rep k φ : Ginf × Gfin → ℂ) = gkAction 𝓜 Ginf Kinf D (.inr (.inl k)) φ

variable {Γ} {K : Subgroup Gfin} (𝔨 : LieSubalgebra ℝ (GroupLieAlgebra 𝓜 Ginf))

/-- `φ ∈ A` is `V`-cohomological (`a` the right regular action, `V` a `(𝔤, K_∞)`-action `b`): for
some `v ∈ V` and complex-valued left-invariant `1`-forms `θ¹, …, θ^q` (linear maps `𝔤 → ℂ`), the
cochain `φ θ¹ ∧ ⋯ ∧ θ^q ⊗ v`, which is `det(θⁱ(z_j)) φ ⊗ v` at `(z₁, …, z_q)`, defines a nonzero
class in `H^q(𝔤, K_∞; A ⊗ V)`. The source takes the `θⁱ` from a basis that it fixes; here they are
any `1`-forms, so that the notion does not depend on a basis.
See more: getz-hahn, Definition 15.14.
Catalogue: nt-def-cohomological-vector. -/
def IsVCohomologicalVector (a : GKAction _ Kinf Ad (smoothAutomorphicFunctions 𝓜 Γ K))
    (_ha : a.IsRightRegular D) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : GKAction _ Kinf Ad V) (φ : smoothAutomorphicFunctions 𝓜 Γ K) : Prop :=
  ∃ (v : V) (q : ℕ) (θ : Fin q → GroupLieAlgebra 𝓜 Ginf →ₗ[ℝ] ℂ)
    (f : GroupLieAlgebra 𝓜 Ginf [⋀^Fin q]→ₗ[ℝ] smoothAutomorphicFunctions 𝓜 Γ K ⊗[ℂ] V),
    (∀ z, f z = (Matrix.of fun i j => θ i (z j)).det • φ ⊗ₜ v) ∧ (a.tensor b).IsNonzeroClass 𝔨 q f

/-- `φ ∈ A` is cohomological: `V`-cohomological for some finite-dimensional `V` in the class `𝒱`
of coefficient systems, the differentials of the finite-dimensional algebraic representations
of `G` (supplied as data).
See more: getz-hahn, Definition 15.14.
Catalogue: nt-def-cohomological-vector. -/
def IsCohomologicalVector
    (𝒱 : ∀ (V : Type) [AddCommGroup V] [Module ℂ V], GKAction _ Kinf Ad V → Prop)
    (a : GKAction _ Kinf Ad (smoothAutomorphicFunctions 𝓜 Γ K))
    (ha : a.IsRightRegular D) (φ : smoothAutomorphicFunctions 𝓜 Γ K) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (b : GKAction _ Kinf Ad V), 𝒱 V b ∧ IsVCohomologicalVector D 𝔨 a ha b φ

variable (Γ K)

variable (Kinf) in
/-- The smooth cuspidal vectors of level `K`: the sum of the subspaces of
`C^∞(G(ℚ)A_G\G(𝔸)/K) ∩ L^{2,cusp}` stable under `X ∈ 𝔤` (right derivative) and `K_∞`.
See more: getz-hahn, §15.6, unnumbered (eq. 15.6.2).
Catalogue: nt-def-cuspidal-cohomology. -/
def cuspidalSmoothVectors : Submodule ℂ (Ginf × Gfin → ℂ) :=
  ⨆ (U : Submodule ℂ (Ginf × Gfin → ℂ)) (_ : U ≤ smoothAutomorphicFunctions 𝓜 (Γ ⊔ A.prod ⊥) K ⊓
      cuspidalL2 Γ (A.prod ⊥) μ 𝒩 μN hμN ν ∧
    (∀ X, ∀ φ ∈ U, gkAction 𝓜 Ginf Kinf D (.inl X) φ ∈ U) ∧
    ∀ k, ∀ φ ∈ U, gkAction 𝓜 Ginf Kinf D (.inr (.inl k)) φ ∈ U), U

variable {Γ K A μ 𝒩 μN hμN ν} {V : Type*} [AddCommGroup V] [Module ℂ V]
  (a : GKAction _ Kinf Ad (cuspidalSmoothVectors Kinf D Γ A μ 𝒩 μN hμN ν K))

/-- Cuspidal cohomology `H^q_cusp(Sh_K, V) = H^q(𝔤, K_∞; (A ∩ L^{2,cusp}) ⊗ V)`, the smooth
cuspidal vectors of level `K` carrying the right regular action `a` and `V` the action `b`.
See more: getz-hahn, §15.6, unnumbered (eq. 15.6.2).
Catalogue: nt-def-cuspidal-cohomology. -/
abbrev cuspidalCohomology (_ha : a.IsRightRegular D) (b : GKAction _ Kinf Ad V) (q : ℕ) :
    Type _ :=
  (a.tensor b).cohomology 𝔨 q

/-- The `π^∞`-isotypic component `H^q_cusp(Sh_K, V)(π^∞)` (`π^∞ = ρf`): the classes of cocycles
valued in `(W ∩ L²₀(π^∞)) ⊗ V`, `W` the smooth cuspidal vectors and `L²₀(π^∞)` the `π^∞`-isotypic
subspace of `L²₀ ∩ C^∞` under right translation by `G(𝔸^∞)`.
See more: getz-hahn, §15.6, unnumbered (eq. 15.6.3).
Catalogue: nt-def-isotypic-component. -/
def cuspidalCohomologyIsotypic (ha : a.IsRightRegular D) (b : GKAction _ Kinf Ad V) (q : ℕ)
    {Vf : Type*} [AddCommGroup Vf] [Module ℂ Vf] (ρf : Representation ℂ Gfin Vf) :
    Submodule ℝ (cuspidalCohomology D 𝔨 a ha b q) :=
  (a.tensor b).classesIn 𝔨 q <| LinearMap.range <| LinearMap.rTensor V <| Submodule.inclusion
    (inf_le_left (b := isotypicSubspace ρf (fun y φ g => φ (g * (1, y)))
      (cuspidalL2 Γ (A.prod ⊥) μ 𝒩 μN hμN ν ⊓ smoothInfFunctions 𝓜 Ginf Gfin)))

end AutomorphicForm

namespace AutomorphicRepresentation

variable {Ad : Representation ℝ Kinf (GroupLieAlgebra 𝓜 Ginf)}
  {𝔨 : LieSubalgebra ℝ (GroupLieAlgebra 𝓜 Ginf)} {expK : 𝔨 → Kinf} {Vi Vf : Type*} [AddCommGroup Vi]
  [Module ℂ Vi] [AddCommGroup Vf] [Module ℂ Vf]

/-- `ν` is the measure `dg` of the period integral `P_χ` on `L \ H(𝔸_F)`,
`L = (A_G ∩ H(𝔸_F)) H(F)`: invariant under right translation `L x ↦ L x h` by every `h ∈ H(𝔸_F)`,
nonzero and finite on compact sets (unique up to a positive scalar; any normalisation), for the
quotient of the Borel σ-algebra of `H(𝔸_F)`. The volume may be infinite, unlike that of
`IsL2QuotientMeasure`.
See more: getz-hahn, Definition 12.5.
Catalogue: nt-def-distinguished-representation-2. -/
structure IsPeriodMeasure {Hg : Type*} [Group Hg] [TopologicalSpace Hg] [MeasurableSpace Hg]
    [BorelSpace Hg] (L : Subgroup Hg) (ν : Measure (Quotient (QuotientGroup.rightRel L))) :
    Prop where
  measure_preimage : ∀ (h : Hg) (s : Set (Quotient (QuotientGroup.rightRel L))),
    MeasurableSet s → ν (quotientTranslate L h ⁻¹' s) = ν s
  ne_zero : ν ≠ 0
  isFiniteMeasureOnCompacts : IsFiniteMeasureOnCompacts ν

/-- `π = π_∞ ⊗ π^∞` is `(H, χ)`-distinguished: `P_χ(φ) ≠ 0` for some smooth `φ ∈ L²₀(π)`, the
`π`-isotypic subspace of `L²₀ ∩ C^∞` (`Γ = G(F)`, `A = A_G`, `𝒩`, `μN`, `ν` as in `cuspidalL2`, `μ`
the measure of `L²(G(F) A_G \ G(𝔸_F))`). Here `Hg = H(𝔸_F)` is a closed subgroup of `G(𝔸_F)` with
`H(F) = H(𝔸_F) ∩ G(F)`, the quasi-character `χ` of `H(𝔸_F)` is trivial on `(A_G ∩ H(𝔸_F)) H(F)`,
and `ν'` is the invariant measure of `(A_G ∩ H(𝔸_F)) H(F) \ H(𝔸_F)`.
See more: getz-hahn, Definition 12.5.
Catalogue: nt-def-distinguished-representation-2. -/
def IsDistinguished (_hμ : IsL2QuotientMeasure (Γ ⊔ A.prod ⊥) μ) (Hg : Subgroup (Ginf × Gfin))
    (_hHg : IsClosed (Hg : Set (Ginf × Gfin)))
    (ν' : Measure (Quotient (QuotientGroup.rightRel (Γ.subgroupOf Hg ⊔ (A.prod ⊥).subgroupOf Hg))))
    (_hν' : IsPeriodMeasure (Γ.subgroupOf Hg ⊔ (A.prod ⊥).subgroupOf Hg) ν') (χ : Hg →ₜ* ℂˣ)
    (_hχ : ∀ h ∈ Γ.subgroupOf Hg ⊔ (A.prod ⊥).subgroupOf Hg, χ h = 1)
    (Mi : GKModule (GroupLieAlgebra 𝓜 Ginf) Kinf Ad 𝔨 expK Vi)
    (ρf : Representation ℂ Gfin Vf) : Prop :=
  ∃ φ ∈ isotypicSubspace (gkTensorAction Mi ρf) (gkAction 𝓜 Ginf Kinf D)
      (AutomorphicForm.cuspidalL2 Γ (A.prod ⊥) μ 𝒩 μN hμN ν ⊓ smoothInfFunctions 𝓜 Ginf Gfin),
    (∀ x, IsLocallyConstant fun y => φ (x, y)) ∧
      AutomorphicForm.periodIntegral Hg.subtype (Γ.subgroupOf Hg) (A.prod ⊥) ν' χ φ ≠ 0

end AutomorphicRepresentation

end Automorphic
