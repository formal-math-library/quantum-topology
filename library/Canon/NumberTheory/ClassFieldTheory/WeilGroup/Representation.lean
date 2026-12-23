import Canon.NumberTheory.Automorphic.JacquetLanglands.Archimedean.LFunction
import Canon.NumberTheory.ClassFieldTheory.WeilGroup
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Invariants
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Instances.Matrix

noncomputable section

namespace MonoidHom

variable {W G W' G' : Type*} [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [Group G]
  [Group W'] [TopologicalSpace W'] [IsTopologicalGroup W'] [Group G']

/-- The *local-to-global homomorphism* `α_v : W_{K_w/F_v} → W_{K/F}` induced by a continuous
homomorphism `ι : W' → W` of absolute Weil groups (`W' = W_{F_v}`, `W = W_F`, `ι` fixed by the
chosen place `w | v` of `K`) carrying `W_{K_w} = φ'⁻¹(U')` into `W_K = φ⁻¹(U)`:
`α_v(x W_{K_w}^c) = ι(x) W_K^c`, a continuous homomorphism (the quotient topologies).
See more: Jacquet–Langlands, Automorphic forms on GL(2), §12, unnumbered, p. 204.
Catalogue: nt-con-local-to-global-homomorphism-of-weil-groups-at-a-place. -/
def relativeWeilGroupMap (φ' : W' →* G') (U' : Subgroup G') [U'.Normal] (φ : W →* G)
    (U : Subgroup G) [U.Normal] (ι : W' →* W) (hι : Continuous ι)
    (h : U'.comap φ' ≤ (U.comap φ).comap ι) :
    φ'.RelativeWeilGroup U' →ₜ* φ.RelativeWeilGroup U where
  toMonoidHom := QuotientGroup.map _ _ ι <| Subgroup.topologicalClosure_minimal _
    ((Subgroup.map_le_iff_le_comap.1 ((Subgroup.map_commutator _ _ ι).le.trans
      (Subgroup.commutator_mono (Subgroup.map_le_iff_le_comap.2 h)
        (Subgroup.map_le_iff_le_comap.2 h)))).trans
      (Subgroup.comap_mono (Subgroup.le_topologicalClosure _)))
    ((Subgroup.isClosed_topologicalClosure _).preimage hι)
  continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2
    ((QuotientGroup.isQuotientMap_mk _).continuous.comp hι)

/-- The *transition homomorphism* `τ_{L/F,K/F} : W_{L/F} ↠ W_{K/F}` for `F ⊆ K ⊆ L`
(`U = G_L ≤ U' = G_K`): `x W_L^c ↦ x W_K^c`, a continuous homomorphism. For `U' = ⊤` it is
`W_{L/F} ↠ W_{F/F} = C_F`.
See more: Jacquet–Langlands, Automorphic forms on GL(2), §12, unnumbered, p. 204.
Catalogue: nt-con-transition-homomorphism-of-weil-groups. -/
def weilTransition (φ : W →* G) {U U' : Subgroup G} [U.Normal] [U'.Normal] (h : U ≤ U') :
    φ.RelativeWeilGroup U →ₜ* φ.RelativeWeilGroup U' :=
  relativeWeilGroupMap φ U φ U' (.id W) continuous_id fun _ hx => h hx

end MonoidHom

/-- A *representation of the Weil group* `Γ = W_{K/F}` on a finite-dimensional complex space `V`:
a homomorphism `σ : Γ → GL(V)` that is continuous (every matrix coefficient `g ↦ f(σ(g)v)` is)
with every `σ(g)` diagonalizable (semisimple, the same over `ℂ`).
See more: Jacquet–Langlands, Automorphic forms on GL(2), §12, unnumbered, p. 204.
Catalogue: nt-def-representation-of-the-weil-group. -/
structure WeilRepresentation (Γ : Type*) [Group Γ] [TopologicalSpace Γ] (V : Type*)
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] where
  /-- The homomorphism `σ : Γ → End(V)` (its values are invertible). -/
  toRepresentation : Representation ℂ Γ V
  /-- `σ` is continuous: every matrix coefficient is. -/
  continuous_coeff :
    ∀ (v : V) (f : Module.Dual ℂ V), Continuous fun g => f (toRepresentation g v)
  /-- Every `σ(g)` is diagonalizable. -/
  isSemisimple : ∀ g, Module.End.IsSemisimple (toRepresentation g)

namespace WeilRepresentation

variable {Γ Γ' V X : Type*} [Group Γ] [TopologicalSpace Γ] [Group Γ'] [TopologicalSpace Γ']
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

/-- The one-dimensional representation `g ↦ χ(g)` on `ℂ` of a continuous character `χ : Γ → ℂˣ`.
See more: Jacquet–Langlands, Automorphic forms on GL(2), §12, unnumbered, p. 204.
Catalogue: nt-con-a-character-of-c-f-viewed-as-a-one-dimensional-weil-group-re. -/
def ofChar (χ : Γ →* ℂˣ) (hχ : Continuous fun g => (χ g : ℂ)) :
    WeilRepresentation Γ ℂ where
  toRepresentation :=
    (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp ((Units.coeHom ℂ).comp χ)
  continuous_coeff v f := (hχ.mul (continuous_const (y := f v))).congr fun g => by
    simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Module.algebraMap_end_apply, map_smul]
    rfl
  isSemisimple g := by
    simpa only [MonoidHom.coe_comp, Function.comp_apply, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_coe, Module.algebraMap_end_eq_smul_id]
      using Module.End.IsSemisimple_smul _ Module.End.isSemisimple_id

variable {W G : Type*} [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [Group G]

/-- A generalized character `ω` of `C_F` as the one-dimensional representation
`ω ∘ r⁻¹ ∘ τ_{K/F,F/F}` of `W_{K/F}`, `r : C_F ≃ W_{F/F}` the reciprocity isomorphism.
See more: Jacquet–Langlands, Automorphic forms on GL(2), §12, unnumbered, p. 204.
Catalogue: nt-con-a-character-of-c-f-viewed-as-a-one-dimensional-weil-group-re. -/
def ofClassCharacter {C : Type*} [Group C] [TopologicalSpace C] (φ : W →* G) (U : Subgroup G)
    [U.Normal] (r : C ≃ₜ* φ.RelativeWeilGroup ⊤) (ω : C →* ℂˣ)
    (hω : Continuous fun c => (ω c : ℂ)) : WeilRepresentation (φ.RelativeWeilGroup U) ℂ :=
  ofChar (ω.comp (r.symm.toMulEquiv.toMonoidHom.comp (φ.weilTransition le_top).toMonoidHom))
    (hω.comp (r.symm.continuous_toFun.comp (φ.weilTransition le_top).continuous))

/-- The *twist* `ω ⊗ σ : g ↦ ω(g)σ(g)` of `σ` by a one-dimensional representation `ω` of `Γ`
(for instance `ofClassCharacter` of a character of `C_F`), on the same space `V`.
See more: Jacquet–Langlands, Automorphic forms on GL(2), §12, unnumbered, p. 204.
Catalogue: nt-con-a-character-of-c-f-viewed-as-a-one-dimensional-weil-group-re. -/
def twist (ω : WeilRepresentation Γ ℂ) (σ : WeilRepresentation Γ V) :
    WeilRepresentation Γ V where
  toRepresentation :=
    { toFun g := ω.toRepresentation g 1 • σ.toRepresentation g
      map_one' := by simp only [map_one, Module.End.one_apply, one_smul]
      map_mul' a b := by
        have e : ω.toRepresentation (a * b) 1 = ω.toRepresentation a 1 * ω.toRepresentation b 1 :=
          calc ω.toRepresentation (a * b) 1
              = ω.toRepresentation a (ω.toRepresentation b 1 • 1) := by
                rw [map_mul, Module.End.mul_apply, smul_eq_mul, mul_one]
            _ = ω.toRepresentation a 1 * ω.toRepresentation b 1 := by
                rw [map_smul, smul_eq_mul, mul_comm]
        rw [e, map_mul, smul_mul_smul_comm] }
  continuous_coeff v f :=
    ((ω.continuous_coeff 1 LinearMap.id).mul (σ.continuous_coeff v f)).congr fun g => by
      simp only [LinearMap.id_apply, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply,
        map_smul, smul_eq_mul, Pi.mul_apply]
  isSemisimple g := Module.End.IsSemisimple_smul _ (σ.isSemisimple g)

/-- The pull-back `σ ∘ f` of `σ` along a continuous homomorphism `f : Γ' → Γ`.
See more: Jacquet–Langlands, Automorphic forms on GL(2), §12, unnumbered, p. 204.
Catalogue: nt-con-inflation-of-a-weil-group-representation-along-the-transitio. -/
def comap (σ : WeilRepresentation Γ V) (f : Γ' →* Γ) (hf : Continuous f) :
    WeilRepresentation Γ' V :=
  ⟨σ.toRepresentation.comp f, fun v l => (σ.continuous_coeff v l).comp hf,
    fun g => σ.isSemisimple (f g)⟩

/-- The *inflation* `σ ∘ τ_{L/F,K/F}` to `W_{L/F}` of a representation `σ` of `W_{K/F}`, `K ⊆ L`.
See more: Jacquet–Langlands, Automorphic forms on GL(2), §12, unnumbered, p. 204.
Catalogue: nt-con-inflation-of-a-weil-group-representation-along-the-transitio. -/
def inflation (φ : W →* G) {U U' : Subgroup G} [U.Normal] [U'.Normal] (h : U ≤ U')
    (σ : WeilRepresentation (φ.RelativeWeilGroup U') V) :
    WeilRepresentation (φ.RelativeWeilGroup U) V :=
  σ.comap (φ.weilTransition h).toMonoidHom (φ.weilTransition h).continuous

/-- The *local component* `σ_v = σ ∘ α_v` at a place `v` of a representation `σ` of `W_{K/F}`.
See more: Jacquet–Langlands, Automorphic forms on GL(2), §12, unnumbered, p. 204.
Catalogue: nt-con-local-component-of-a-global-weil-group-representation. -/
def localComponent {W' G' : Type*} [Group W'] [TopologicalSpace W'] [IsTopologicalGroup W']
    [Group G'] (φ' : W' →* G') (U' : Subgroup G') [U'.Normal] (φ : W →* G) (U : Subgroup G)
    [U.Normal] (ι : W' →* W) (hι : Continuous ι) (h : U'.comap φ' ≤ (U.comap φ).comap ι)
    (σ : WeilRepresentation (φ.RelativeWeilGroup U) V) :
    WeilRepresentation (φ'.RelativeWeilGroup U') V :=
  σ.comap (MonoidHom.relativeWeilGroupMap φ' U' φ U ι hι h).toMonoidHom
    (MonoidHom.relativeWeilGroupMap φ' U' φ U ι hι h).continuous

/-- The space `Y = {f : W_{K/F} → X | f(uw) = ρ(u)f(w)}` of `Ind(W_{K/F}, W_{K/E}, ρ)` is
finite-dimensional when `W_E = φ⁻¹(G_E)` has finite index in `W_F`: `f` is determined by its
values at representatives of the finitely many cosets.
See more: Jacquet–Langlands, Automorphic forms on GL(2), §12, unnumbered, p. 204.
Catalogue: nt-con-induced-representation-2. -/
instance finiteDimensional_coindV (φ : W →* G) (U E : Subgroup G) [U.Normal]
    [(E.comap φ).FiniteIndex]
    (σ : Representation ℂ ((φ.comp (E.comap φ).subtype).RelativeWeilGroup U) X) :
    FiniteDimensional ℂ (Representation.coindV
      (MonoidHom.relativeWeilGroupMap _ U φ U (E.comap φ).subtype continuous_subtype_val
        fun _ hx => hx).toMonoidHom σ) := by
  refine FiniteDimensional.of_injective (V₂ := W ⧸ E.comap φ → X)
    (LinearMap.pi fun q => (LinearMap.proj (QuotientGroup.mk q.out⁻¹)).comp (Submodule.subtype _))
    fun f f' hff' => Subtype.ext (funext fun w => ?_)
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective w
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (E.comap φ) y⁻¹
  have hy : y = h * (QuotientGroup.mk y⁻¹ : W ⧸ E.comap φ).out⁻¹ := by rw [hh]; group
  have e := congrFun hff' (QuotientGroup.mk y⁻¹)
  simp only [LinearMap.pi_apply, LinearMap.comp_apply, Submodule.coe_subtype,
    LinearMap.proj_apply] at e
  rw [hy]
  exact ((Representation.mem_coindV _ _ _).1 f.2 (QuotientGroup.mk h) (QuotientGroup.mk _)).trans
    ((congrArg _ e).trans
      ((Representation.mem_coindV _ _ _).1 f'.2 (QuotientGroup.mk h) (QuotientGroup.mk _)).symm)

/-- The *induced representation* `Ind(W_{K/F}, W_{K/E}, ρ)`, `F ⊆ E ⊆ K` (`E = G_E ≥ U = G_K`,
`W_E = φ⁻¹(G_E)` open of finite index, with the subspace topology): on
`Y = {f : W_{K/F} → X | f(uw) = ρ(u)f(w)}`, `(σ(v)f)(w) = f(wv)` (Mathlib's `Representation.coind`),
a representation of `W_{K/F}`: `Y` is finite-dimensional (finite index), the matrix coefficients
are continuous (`W_E` open) and every `σ(v)` is diagonalizable (a power of `v` lies in the normal
core of `W_E` and acts on the values at coset representatives through `ρ`). The hypothesis
`U ≤ E` is the source's (it makes `W_{K/E} → W_{K/F}` injective); the construction does not use it.
See more: Jacquet–Langlands, Automorphic forms on GL(2), §12, unnumbered, p. 204.
Catalogue: nt-con-induced-representation-2. -/
def induced (φ : W →* G) (U E : Subgroup G) [U.Normal] (_hUE : U ≤ E)
    [(E.comap φ).FiniteIndex] (hE : IsOpen (E.comap φ : Set W))
    (ρ : WeilRepresentation ((φ.comp (E.comap φ).subtype).RelativeWeilGroup U) X) :
    WeilRepresentation (φ.RelativeWeilGroup U) (Representation.coindV
      (MonoidHom.relativeWeilGroupMap _ U φ U (E.comap φ).subtype continuous_subtype_val
        fun _ hx => hx).toMonoidHom ρ.toRepresentation) where
  toRepresentation := Representation.coind _ ρ.toRepresentation
  continuous_coeff v Λ := by
    classical
    have := Fintype.ofFinite (W ⧸ E.comap φ)
    let T := LinearMap.pi fun q : W ⧸ E.comap φ =>
      (LinearMap.proj (R := ℂ) (φ := fun _ : φ.RelativeWeilGroup U => X)
        (QuotientGroup.mk q.out⁻¹)).comp (Submodule.subtype (Representation.coindV
          (MonoidHom.relativeWeilGroupMap _ U φ U (E.comap φ).subtype continuous_subtype_val
            fun _ hx => hx).toMonoidHom ρ.toRepresentation))
    have hT : Function.Injective T := fun f f' hff' => Subtype.ext (funext fun w => by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective w
      obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (E.comap φ) y⁻¹
      have hy : y = h * (QuotientGroup.mk y⁻¹ : W ⧸ E.comap φ).out⁻¹ := by rw [hh]; group
      have e := congrFun hff' (QuotientGroup.mk y⁻¹)
      simp only [T, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearMap.proj_apply] at e
      rw [hy]
      exact ((Representation.mem_coindV _ _ _).1 f.2 (QuotientGroup.mk h)
        (QuotientGroup.mk _)).trans ((congrArg _ e).trans ((Representation.mem_coindV _ _ _).1
          f'.2 (QuotientGroup.mk h) (QuotientGroup.mk _)).symm))
    obtain ⟨S, hS⟩ := LinearMap.exists_leftInverse_of_injective T (LinearMap.ker_eq_bot.2 hT)
    have hc : ∀ (f : Representation.coindV
        (MonoidHom.relativeWeilGroupMap _ U φ U (E.comap φ).subtype continuous_subtype_val
          fun _ hx => hx).toMonoidHom ρ.toRepresentation) (ℓ : Module.Dual ℂ X),
        Continuous fun w => ℓ ((f : φ.RelativeWeilGroup U → X) w) := by
      intro f ℓ
      refine (QuotientGroup.isQuotientMap_mk _).continuous_iff.2
        (continuous_iff_continuousAt.2 fun y => ?_)
      have he : Topology.IsOpenEmbedding ((Homeomorph.mulRight y) ∘
          ((↑) : E.comap φ → W)) :=
        (Homeomorph.mulRight y).isOpenEmbedding.comp hE.isOpenEmbedding_subtypeVal
      have h1 : ((Homeomorph.mulRight y) ∘ ((↑) : E.comap φ → W)) 1 = y := one_mul y
      rw [← h1, ← he.continuousAt_iff]
      refine (((ρ.continuous_coeff ((f : φ.RelativeWeilGroup U → X) y) ℓ).comp
        (QuotientGroup.isQuotientMap_mk _).continuous).congr fun h => ?_).continuousAt
      exact congrArg ℓ ((Representation.mem_coindV _ _ _).1 f.2 (QuotientGroup.mk h)
        (QuotientGroup.mk y)).symm
    have key : ∀ x, Λ x = ∑ q, (Λ ∘ₗ S ∘ₗ LinearMap.single ℂ (fun _ => X) q)
        ((x : φ.RelativeWeilGroup U → X) (QuotientGroup.mk q.out⁻¹)) := by
      intro x
      conv_lhs => rw [← LinearMap.id_apply (R := ℂ) x, ← hS, LinearMap.comp_apply,
        ← Finset.univ_sum_single (T x)]
      simp only [map_sum, LinearMap.comp_apply, LinearMap.single_apply]
      rfl
    exact (continuous_finsetSum Finset.univ fun q _ =>
      (hc v (Λ ∘ₗ S ∘ₗ LinearMap.single ℂ (fun _ => X) q)).comp
        (continuous_const_mul (QuotientGroup.mk q.out⁻¹))).congr fun g =>
      (key (Representation.coind _ ρ.toRepresentation g v)).symm
  isSemisimple g := by
    classical
    have := Fintype.ofFinite (W ⧸ E.comap φ)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
    let α := (MonoidHom.relativeWeilGroupMap (φ.comp (E.comap φ).subtype) U φ U
      (E.comap φ).subtype continuous_subtype_val fun _ hx => hx).toMonoidHom
    let σ := Representation.coind α ρ.toRepresentation
    let n := (E.comap φ).normalCore.index
    have hT : ∀ f : Representation.coindV α ρ.toRepresentation,
        (∀ q : W ⧸ E.comap φ, (f : φ.RelativeWeilGroup U → X) (QuotientGroup.mk q.out⁻¹) = 0) →
          f = 0 := fun f hf => Subtype.ext (funext fun w => by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective w
      obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (E.comap φ) y⁻¹
      have hy : y = h * (QuotientGroup.mk y⁻¹ : W ⧸ E.comap φ).out⁻¹ := by rw [hh]; group
      rw [hy]
      exact ((Representation.mem_coindV _ _ _).1 f.2 (QuotientGroup.mk h)
        (QuotientGroup.mk _)).trans ((congrArg _ (hf _)).trans (map_zero _)))
    have hm : 0 < n := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
    have hc : ∀ y : W, y * x ^ n * y⁻¹ ∈ E.comap φ := fun y =>
      (E.comap φ).normalCore_le ((Subgroup.normalCore_normal _).conj_mem _
        ((E.comap φ).normalCore.pow_index_mem x) y)
    let A : W ⧸ E.comap φ → Module.End ℂ X := fun q =>
      ρ.toRepresentation (QuotientGroup.mk ⟨q.out⁻¹ * x ^ n * q.out⁻¹⁻¹, hc _⟩)
    have hbase : ∀ (f : Representation.coindV α ρ.toRepresentation) q,
        ((σ (QuotientGroup.mk x) ^ n) f : φ.RelativeWeilGroup U → X) (QuotientGroup.mk q.out⁻¹) =
          A q ((f : φ.RelativeWeilGroup U → X) (QuotientGroup.mk q.out⁻¹)) := fun f q => by
      rw [← map_pow, ← QuotientGroup.mk_pow]
      show (f : φ.RelativeWeilGroup U → X) (QuotientGroup.mk (q.out⁻¹ * x ^ n)) = _
      rw [show q.out⁻¹ * x ^ n = q.out⁻¹ * x ^ n * q.out⁻¹⁻¹ * q.out⁻¹ by group]
      exact (Representation.mem_coindV _ _ _).1 f.2
        (QuotientGroup.mk ⟨q.out⁻¹ * x ^ n * q.out⁻¹⁻¹, hc _⟩) (QuotientGroup.mk q.out⁻¹)
    have hpow : ∀ (i : ℕ) (f : Representation.coindV α ρ.toRepresentation) q,
        (((σ (QuotientGroup.mk x) ^ n) ^ i) f : φ.RelativeWeilGroup U → X)
          (QuotientGroup.mk q.out⁻¹) =
        (A q ^ i) ((f : φ.RelativeWeilGroup U → X) (QuotientGroup.mk q.out⁻¹)) := by
      intro i
      induction i with
      | zero => intro f q; rfl
      | succ i ih => intro f q; rw [pow_succ, pow_succ, Module.End.mul_apply, ih,
          Module.End.mul_apply, hbase]
    have hpoly : ∀ (P : Polynomial ℂ) (f : Representation.coindV α ρ.toRepresentation) q,
        (Polynomial.aeval (σ (QuotientGroup.mk x) ^ n) P f : φ.RelativeWeilGroup U → X)
          (QuotientGroup.mk q.out⁻¹) =
        Polynomial.aeval (A q) P ((f : φ.RelativeWeilGroup U → X) (QuotientGroup.mk q.out⁻¹)) := by
      intro P f q
      rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
      simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
        Submodule.coe_smul, Pi.smul_apply, hpow]
    let R : Finset ℂ := Finset.univ.biUnion fun q => (minpoly ℂ (A q)).roots.toFinset
    have hR : ∀ μ ∈ R, μ ≠ 0 := by
      intro μ hμ h0
      obtain ⟨q, -, hq⟩ := Finset.mem_biUnion.1 hμ
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (minpoly.ne_zero
        (Algebra.IsIntegral.isIntegral _)), ← Module.End.hasEigenvalue_iff_isRoot] at hq
      obtain ⟨v, hv⟩ := hq.exists_hasEigenvector
      refine hv.2 ?_
      have e := congrArg (ρ.toRepresentation
        (QuotientGroup.mk ⟨q.out⁻¹ * x ^ n * q.out⁻¹⁻¹, hc _⟩)⁻¹) hv.apply_eq_smul
      rwa [h0, zero_smul, map_zero, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
        Module.End.one_apply] at e
    have hA : ∀ q, Polynomial.aeval (A q) (∏ μ ∈ R, (Polynomial.X - Polynomial.C μ)) = 0 := by
      intro q
      have hsq := (ρ.isSemisimple
        (QuotientGroup.mk ⟨q.out⁻¹ * x ^ n * q.out⁻¹⁻¹, hc _⟩)).minpoly_squarefree
      have hmin : minpoly ℂ (A q) =
          ∏ μ ∈ (minpoly ℂ (A q)).roots.toFinset, (Polynomial.X - Polynomial.C μ) := by
        conv_lhs => rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
          (minpoly.monic (Algebra.IsIntegral.isIntegral _)) IsAlgClosed.card_roots_eq_natDegree]
        rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
          (Polynomial.nodup_roots (PerfectField.separable_iff_squarefree.2 hsq)).dedup]
      obtain ⟨c, hc'⟩ : minpoly ℂ (A q) ∣ ∏ μ ∈ R, (Polynomial.X - Polynomial.C μ) := by
        rw [hmin]
        exact Finset.prod_dvd_prod_of_subset _ _ _
          (Finset.subset_biUnion_of_mem (fun q => (minpoly ℂ (A q)).roots.toFinset)
            (Finset.mem_univ q))
      rw [hc', map_mul, minpoly.aeval, zero_mul]
    have hsep : (∏ μ ∈ R, (Polynomial.X - Polynomial.C μ)).Separable :=
      (Polynomial.separable_prod_X_sub_C_iff' (f := id)).2 (Set.injOn_id _)
    have h0 : (Polynomial.expand ℂ n
        (∏ μ ∈ R, (Polynomial.X - Polynomial.C μ))).coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_expand hm, if_pos (dvd_zero _), Nat.zero_div,
        Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
      intro μ hμ
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, neg_ne_zero]
      exact hR μ hμ
    have hu : IsUnit (n : Polynomial ℂ) := by
      rw [← map_natCast Polynomial.C]
      exact Polynomial.isUnit_C.2 (Nat.cast_ne_zero.2 hm.ne').isUnit
    have hsep' : (Polynomial.expand ℂ n
        (∏ μ ∈ R, (Polynomial.X - Polynomial.C μ))).Separable := by
      rw [Polynomial.separable_def, Polynomial.derivative_expand]
      exact IsCoprime.mul_right (((Polynomial.separable_def _).1 hsep).map
        (Polynomial.expand ℂ n : Polynomial ℂ →+* Polynomial ℂ))
        ((isCoprime_mul_unit_left_right hu _ _).2
          (((Irreducible.coprime_iff_not_dvd Polynomial.irreducible_X).2
            fun h => h0 (Polynomial.X_dvd_iff.1 h)).symm.pow_right))
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep'.squarefree ?_
    rw [Polynomial.expand_aeval]
    refine LinearMap.ext fun f => hT _ fun q => ?_
    rw [hpoly, hA, LinearMap.zero_apply]

/-- The *determinant* `g ↦ det σ(g)`, a one-dimensional representation of `Γ`.
See more: Jacquet–Langlands, Automorphic forms on GL(2), §12, unnumbered, p. 205.
Catalogue: nt-con-determinant-of-a-weil-group-representation-as-a-generalized. -/
def det (σ : WeilRepresentation Γ V) : WeilRepresentation Γ ℂ :=
  ofChar ((Units.map (LinearMap.det : Module.End ℂ V →* ℂ)).comp
      σ.toRepresentation.asGroupHom) <| by
    let b := Module.finBasis ℂ V
    have h : Continuous fun g => (LinearMap.toMatrix b b (σ.toRepresentation g)).det :=
      (continuous_matrix fun i j => by
        simpa only [LinearMap.toMatrix_apply, Module.Basis.coord_apply]
          using σ.continuous_coeff (b j) (b.coord i)).matrix_det
    simpa only [LinearMap.det_toMatrix, MonoidHom.coe_comp, Function.comp_apply, Units.coe_map,
      Representation.asGroupHom_apply, MonoidHom.coe_coe] using h

/-- The generalized character `det σ` of `C_F`: `det ∘ σ` factors through `W_{K/F} ↠ W_{F/F}`
(`ℂˣ` is abelian and `det ∘ σ` continuous), composed with the reciprocity `r : C_F ≃ W_{F/F}`.
See more: Jacquet–Langlands, Automorphic forms on GL(2), §12, unnumbered, p. 205.
Catalogue: nt-con-determinant-of-a-weil-group-representation-as-a-generalized. -/
def detCharacter {C : Type*} [Group C] [TopologicalSpace C] (φ : W →* G) {U : Subgroup G}
    [U.Normal] (r : C ≃ₜ* φ.RelativeWeilGroup ⊤)
    (σ : WeilRepresentation (φ.RelativeWeilGroup U) V) : C →* ℂˣ :=
  let χ := (Units.map (LinearMap.det : Module.End ℂ V →* ℂ)).comp
    (σ.toRepresentation.asGroupHom.comp (QuotientGroup.mk' _))
  (QuotientGroup.lift (φ.weilCommutator ⊤) χ (Subgroup.topologicalClosure_minimal _
    (by rw [Subgroup.comap_top]; exact Abelianization.commutator_subset_ker χ) (by
      let b := Module.finBasis ℂ V
      have hd : Continuous fun g => LinearMap.det (σ.toRepresentation g) := by
        have h : Continuous fun g => (LinearMap.toMatrix b b (σ.toRepresentation g)).det :=
          (continuous_matrix fun i j => by
            simpa only [LinearMap.toMatrix_apply, Module.Basis.coord_apply]
              using σ.continuous_coeff (b j) (b.coord i)).matrix_det
        simpa only [LinearMap.det_toMatrix] using h
      have e : (χ.ker : Set W) =
          (fun w => LinearMap.det (σ.toRepresentation (QuotientGroup.mk w))) ⁻¹' {1} := by
        ext w
        simp only [χ, SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage,
          Set.mem_singleton_iff, Units.ext_iff, MonoidHom.coe_comp, Function.comp_apply,
          Units.coe_map, Representation.asGroupHom_apply, QuotientGroup.coe_mk', Units.val_one]
      rw [e]
      exact isClosed_singleton.preimage
        (hd.comp (QuotientGroup.isQuotientMap_mk _).continuous)))).comp
    r.toMulEquiv.toMonoidHom

/-- The *local Artin L-factor* `L(s, σ) = det(1 - q^{-s}σ(Φ) | V^I)⁻¹` of a representation `σ` of
the Weil group `Γ` of a nonarchimedean local field, `I ⊴ Γ` the inertia subgroup, `Φ` a geometric
Frobenius and `q` the residue cardinality; `σ(Φ)` preserves `V^I` as `I` is normal.
See more: Jacquet–Langlands, Automorphic forms on GL(2), §12, unnumbered, p. 204.
Catalogue: nt-def-artin-l-function-2. -/
def lFactor (σ : WeilRepresentation Γ V) (I : Subgroup Γ) [I.Normal] (Φ : Γ) (q : ℕ) (s : ℂ) :
    ℂ :=
  (LinearMap.det (1 - ((q : ℂ) ^ (-s)) • (σ.toRepresentation Φ).restrict
    (p := Representation.invariants (σ.toRepresentation.comp I.subtype))
    (q := Representation.invariants (σ.toRepresentation.comp I.subtype)) fun v hv =>
      (Representation.mem_invariants _ _).2 fun i => by
        have h := (Representation.mem_invariants _ _).1 hv ⟨Φ⁻¹ * i * Φ⁻¹⁻¹,
          ‹I.Normal›.conj_mem _ i.2 _⟩
        simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype, inv_inv] at h ⊢
        calc σ.toRepresentation i (σ.toRepresentation Φ v)
            = σ.toRepresentation (Φ * (Φ⁻¹ * i * Φ)) v := by
              rw [mul_assoc Φ⁻¹, mul_inv_cancel_left, map_mul, Module.End.mul_apply]
          _ = σ.toRepresentation Φ v := by rw [map_mul, Module.End.mul_apply, h]))⁻¹

end WeilRepresentation

namespace ComplementaryLemmas

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The space of vectors on which `ℂ^×` acts by the character `χ`. -/
def complexWeightSpace (σ : Representation ℂ ℂˣ V) (χ : ℂˣ →* ℂˣ) : Submodule ℂ V :=
  ⨅ z, Module.End.eigenspace (σ z) (χ z : ℂ)

/-- The space of vectors on which `W_ℝ` acts by the character `μ` of `W_ℝ^ab = ℝ^×`. -/
def realWeightSpace (σ : Representation ℂ Real.weilGroup V) (μ : ℝˣ →* ℂˣ) : Submodule ℂ V :=
  ⨅ (x : ℝˣ) (w : Real.weilGroup) (_ : (w : Real.weilGroupToGal.RelativeWeilGroup ⊤) =
    Real.weilReciprocity x), Module.End.eigenspace (σ w) (μ x : ℂ)

/-- The *`L`-factor* `L(s, σ)` of a representation `σ` of `W_ℂ = ℂ^×`: the product of Tate's factors
`L(s, χ)` of the characters `χ` in `σ`, with multiplicity. -/
def complexLFactor (σ : WeilRepresentation ℂˣ V) (s : ℂ) : ℂ :=
  ∏ᶠ χ : ℂˣ →* ℂˣ, Complex.tateLFactor χ s ^
    Module.finrank ℂ (complexWeightSpace σ.toRepresentation χ)

/-- The *`L`-factor* `L(s, σ)` of a representation `σ` of `W_ℝ`: the product of the factors of its
irreducible constituents, with multiplicity. These are the characters `μ` of `W_ℝ^ab = ℝ^×`, with
Tate's factor `L(s, μ)`, and the representations induced from the characters `χ` of `ℂ^×` with
`χ(z) = z^k` for `|z| = 1`, `k > 0`, with Tate's factor `L(s, χ)`. -/
def realLFactor (σ : WeilRepresentation Real.weilGroup V) (s : ℂ) : ℂ :=
  (∏ᶠ μ : ℝˣ →* ℂˣ, Real.tateLFactor μ s ^
      Module.finrank ℂ (realWeightSpace σ.toRepresentation μ)) *
    ∏ᶠ (χ : ℂˣ →* ℂˣ) (_ : ∃ k : ℕ, 0 < k ∧ ∀ z : ℂˣ, ‖(z : ℂ)‖ = 1 → χ z = z ^ k),
      Complex.tateLFactor χ s ^ Module.finrank ℂ
        (complexWeightSpace (σ.toRepresentation.comp Real.weilGroupOfComplex) χ)

end ComplementaryLemmas

namespace WeilRepresentation

variable {Γ V : Type*} [Group Γ] [TopologicalSpace Γ] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

/-- The *global Artin L-function* `L(s, σ) = ∏_v L(s, σ_v)` over all places `v`, `σ_v = σ ∘ α_v`.
The nonarchimedean places `v ∈ P` are given by `α_v : Γ_v → Γ` (`MonoidHom.relativeWeilGroupMap`)
with inertia `I_v`, geometric Frobenius `Φ_v` and residue cardinality `q_v`, the real places `v ∈ R`
by `β_v : W_ℝ → Γ` and the complex places `v ∈ C` by `γ_v : ℂ^× → Γ`. The product over `P` is
Mathlib's unconditional product (value `1` when not multipliable).
See more: Jacquet–Langlands, Automorphic forms on GL(2), §12, unnumbered, p. 204.
Catalogue: nt-def-artin-l-function. -/
def artinLFunction {P R C : Type*} [Fintype R] [Fintype C] (Γv : P → Type*) [∀ v, Group (Γv v)]
    [∀ v, TopologicalSpace (Γv v)] (α : ∀ v, Γv v →* Γ) (hα : ∀ v, Continuous (α v))
    (I : ∀ v, Subgroup (Γv v)) [∀ v, (I v).Normal] (Φ : ∀ v, Γv v) (q : P → ℕ)
    (β : R → Real.weilGroup →ₜ* Γ) (γ : C → ℂˣ →ₜ* Γ) (σ : WeilRepresentation Γ V) (s : ℂ) : ℂ :=
  (∏' v, (σ.comap (α v) (hα v)).lFactor (I v) (Φ v) (q v) s) *
    (∏ v, ComplementaryLemmas.realLFactor (σ.comap (β v).toMonoidHom (β v).continuous) s) *
      ∏ v, ComplementaryLemmas.complexLFactor (σ.comap (γ v).toMonoidHom (γ v).continuous) s

end WeilRepresentation

end
