import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.SupClosed
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RingTheory.TensorProduct.Basic

open TensorProduct

/-- A family `𝓗` of subgroups of `G` as in Fontaine §1.8.1: nonempty, and `H₁, H₂ ∈ 𝓗` implies
`H₁ ∩ H₂ ∈ 𝓗`; it indexes the direct limits `lim.ind_{H∈𝓗}`.
See more: Fontaine, Représentations p-adiques semi-stables, §1.8.1, unnumbered.
Catalogue: nt-con-the-functor-d-b-h-and-the-comparison-map-b-h-relative-to-a-s. -/
structure Subgroup.InfClosedFamily (G : Type*) [Group G] where
  /-- The subgroups of the family. -/
  sets : Set (Subgroup G)
  /-- `𝓗` is nonempty. -/
  nonempty : sets.Nonempty
  /-- `𝓗` is stable under pairwise intersection. -/
  infClosed : InfClosed sets

namespace Subgroup.InfClosedFamily

variable {G : Type*} [Group G] (𝓗 : InfClosedFamily G) (E B : Type*) [Field E] [CommRing B]
  [Algebra E B] [MulSemiringAction G B] [SMulCommClass G E B]

/-- `F = lim.ind_{H∈𝓗} B^H`: the elements of `B` fixed by some `H ∈ 𝓗`, an `E`-subalgebra.
See more: Fontaine, Représentations p-adiques semi-stables, §1.8.1, unnumbered.
Catalogue: nt-con-the-functor-d-b-h-and-the-comparison-map-b-h-relative-to-a-s. -/
def fixedSubalgebra : Subalgebra E B where
  carrier := {b | ∃ H ∈ 𝓗.sets, ∀ h ∈ H, h • b = b}
  mul_mem' := by
    rintro a b ⟨H₁, h₁, ha⟩ ⟨H₂, h₂, hb⟩
    exact ⟨H₁ ⊓ H₂, 𝓗.infClosed h₁ h₂, fun h hh => by rw [smul_mul', ha h hh.1, hb h hh.2]⟩
  add_mem' := by
    rintro a b ⟨H₁, h₁, ha⟩ ⟨H₂, h₂, hb⟩
    exact ⟨H₁ ⊓ H₂, 𝓗.infClosed h₁ h₂, fun h hh => by rw [smul_add, ha h hh.1, hb h hh.2]⟩
  algebraMap_mem' c := ⟨_, 𝓗.nonempty.some_mem, fun h _ => smul_algebraMap h c⟩

/-- `B_𝓗 = lim.ind_{H∈𝓗} B_H`, `B_H` the ring of `f : G → B` with `f(hx) = h(f(x))` (`h ∈ H`): the
functions equivariant for some `H ∈ 𝓗`, an `E`-subalgebra of `G → B`.
See more: Fontaine, Représentations p-adiques semi-stables, §1.8.4, Remarque.
Catalogue: nt-con-the-ring-b-h-of-h-equivariant-b-valued-functions-on-g-and-it. -/
def inducedSubalgebra : Subalgebra E (G → B) where
  carrier := {f | ∃ H ∈ 𝓗.sets, ∀ h ∈ H, ∀ x, f (h * x) = h • f x}
  mul_mem' := by
    rintro f f' ⟨H₁, h₁, hf⟩ ⟨H₂, h₂, hf'⟩
    exact ⟨H₁ ⊓ H₂, 𝓗.infClosed h₁ h₂, fun h hh x => by
      simp only [Pi.mul_apply, hf h hh.1, hf' h hh.2, smul_mul']⟩
  add_mem' := by
    rintro f f' ⟨H₁, h₁, hf⟩ ⟨H₂, h₂, hf'⟩
    exact ⟨H₁ ⊓ H₂, 𝓗.infClosed h₁ h₂, fun h hh x => by
      simp only [Pi.add_apply, hf h hh.1, hf' h hh.2, smul_add]⟩
  algebraMap_mem' c := ⟨_, 𝓗.nonempty.some_mem, fun h _ x => by
    simp only [Pi.algebraMap_apply, smul_algebraMap]⟩

/-- The action of `G` on `B_𝓗` by right translation, `(g f)(x) = f(xg)`.
See more: Fontaine, Représentations p-adiques semi-stables, §1.8.4, Remarque.
Catalogue: nt-con-the-ring-b-h-of-h-equivariant-b-valued-functions-on-g-and-it. -/
instance instMulSemiringAction : MulSemiringAction G (𝓗.inducedSubalgebra E B) where
  smul g f := ⟨fun x => (f : G → B) (x * g), by
    obtain ⟨H, hH, hf⟩ := f.2
    exact ⟨H, hH, fun h hh x => by simp only [mul_assoc, hf h hh]⟩⟩
  one_smul f := Subtype.ext <| funext fun x => congrArg (f : G → B) (mul_one x)
  mul_smul g g' f := Subtype.ext <| funext fun x => congrArg (f : G → B) (mul_assoc x g g').symm
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

/-- Right translation commutes with the `E`-scalars: `B_𝓗` is an `(E,G)`-ring.
See more: Fontaine, Représentations p-adiques semi-stables, §1.8.4, Remarque.
Catalogue: nt-con-the-ring-b-h-of-h-equivariant-b-valued-functions-on-g-and-it. -/
instance instSMulCommClass : SMulCommClass G E (𝓗.inducedSubalgebra E B) :=
  ⟨fun _ _ _ => rfl⟩

end Subgroup.InfClosedFamily

namespace Representation

variable {E G : Type*} (B : Type*) [Field E] [Group G] [CommRing B] [Algebra E B]
  [MulSemiringAction G B] [SMulCommClass G E B] (𝓗 : Subgroup.InfClosedFamily G)
  {V : Type*} [AddCommGroup V] [Module E V] (ρ : Representation E G V)

local notation "𝔽" => Subgroup.InfClosedFamily.fixedSubalgebra 𝓗 E B

/-- `D_B^𝓗(V) = lim.ind_{H∈𝓗} (B ⊗_E V)^H`: the vectors of `B ⊗_E V` fixed, under
`g(b ⊗ v) = g(b) ⊗ ρ(g)(v)`, by some `H ∈ 𝓗`; a module over `F = lim.ind_{H∈𝓗} B^H`.
See more: Fontaine, Représentations p-adiques semi-stables, §1.8.1, unnumbered.
Catalogue: nt-con-the-functor-d-b-h-and-the-comparison-map-b-h-relative-to-a-s. -/
def relPeriodModule : Submodule 𝔽 (B ⊗[E] V) where
  carrier := {x | ∃ H ∈ 𝓗.sets, ∀ h ∈ H, (ofDistribMulAction E G B).tprod ρ h x = x}
  add_mem' := by
    rintro x y ⟨H₁, h₁, hx⟩ ⟨H₂, h₂, hy⟩
    exact ⟨H₁ ⊓ H₂, 𝓗.infClosed h₁ h₂, fun h hh => by rw [map_add, hx h hh.1, hy h hh.2]⟩
  zero_mem' := ⟨_, 𝓗.nonempty.some_mem, fun _ _ => map_zero _⟩
  smul_mem' c x := by
    rintro ⟨H₂, h₂, hx⟩
    obtain ⟨H₁, h₁, hc⟩ := c.2
    refine ⟨H₁ ⊓ H₂, 𝓗.infClosed h₁ h₂, fun h hh => ?_⟩
    have key (y : B ⊗[E] V) : (ofDistribMulAction E G B).tprod ρ h (c • y) =
        c • (ofDistribMulAction E G B).tprod ρ h y := by
      induction y using TensorProduct.induction_on with
      | zero => simp only [smul_zero, map_zero]
      | tmul b v => simp only [tprod_apply, Subalgebra.smul_def, smul_tmul', smul_eq_mul, map_tmul,
          ofDistribMulAction_apply_apply, smul_mul', hc h hh.1]
      | add y z hy hz => simp only [smul_add, map_add, hy, hz]
    exact (key x).trans (congrArg _ (hx h hh.2))

variable {ρ} in
/-- `D_B^𝓗` on morphisms: `f : V → W` induces the restriction of `id_B ⊗ f`.
See more: Fontaine, Représentations p-adiques semi-stables, §1.8.1, unnumbered.
Catalogue: nt-con-the-functor-d-b-h-and-the-comparison-map-b-h-relative-to-a-s. -/
def relPeriodModule.map {W : Type*} [AddCommGroup W] [Module E W] {σ : Representation E G W}
    (f : ρ.IntertwiningMap σ) :
    relPeriodModule B 𝓗 ρ →ₗ[𝔽] relPeriodModule B 𝓗 σ :=
  have equiv (g : G) (x : B ⊗[E] V) :
      (ofDistribMulAction E G B).tprod σ g (f.toLinearMap.baseChange B x) =
        f.toLinearMap.baseChange B ((ofDistribMulAction E G B).tprod ρ g x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul b v => simp only [LinearMap.baseChange_tmul, tprod_apply, map_tmul,
        IntertwiningMap.coe_toLinearMap, f.isIntertwining]
    | add x y hx hy => simp only [map_add, hx, hy]
  ((f.toLinearMap.baseChange B).restrictScalars 𝔽).restrict fun x hx => by
    obtain ⟨H, hH, hx⟩ := hx
    exact ⟨H, hH, fun h hh => (equiv h x).trans (congrArg _ (hx h hh))⟩

/-- The comparison map `α_B^𝓗(V) : B ⊗_F D_B^𝓗(V) → B ⊗_E V`, `b ⊗ d ↦ b · d`: the `B`-linear
extension of the inclusion `D_B^𝓗(V) ⊆ B ⊗_E V`.
See more: Fontaine, Représentations p-adiques semi-stables, §1.8.1, unnumbered.
Catalogue: nt-con-the-functor-d-b-h-and-the-comparison-map-b-h-relative-to-a-s. -/
noncomputable def relPeriodComparison : B ⊗[𝔽] relPeriodModule B 𝓗 ρ →ₗ[B] B ⊗[E] V :=
  (relPeriodModule B 𝓗 ρ).subtype.liftBaseChange B

/-- `V` is `(B,𝓗)`-admissible (potentially `B`-admissible relative to `𝓗`): `α_B^𝓗(V)` is bijective.
See more: Fontaine, Représentations p-adiques semi-stables, §1.8.3, unnumbered.
Catalogue: nt-def-potentially-admissible-representation. -/
def IsPotentiallyPeriodAdmissible : Prop :=
  Function.Bijective (relPeriodComparison B 𝓗 ρ)

end Representation

/-- `ρ` is unipotent: every `ρ(g) − 1` is nilpotent (for `G` infinite cyclic with generator `h`:
`ρ(h)` is unipotent); `Rep^u(G)` is the full subcategory of these.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.1, unnumbered.
See more: Lusztig, Hecke algebras with unequal parameters, §0.2 (different notion).
See more: Lusztig, Hecke algebras with unequal parameters, §0.2 (different notion).
Catalogue: nt-def-unipotent-representation. -/
def Representation.IsPointwiseUnipotent {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V]
    [Module k V] (ρ : Representation k G V) : Prop :=
  ∀ g : G, IsNilpotent (ρ g - 1)

/-- The action of `M` on `α^` extended by continuity is by ring maps: for `α = K̄`, `M = Gal(K̄/K)`
it makes `C = K̄^` (for `K = ℚ_p`, `ℂ_[p]`) a `(ℚ_p,G)`-ring.
See more: Fontaine, Représentations p-adiques semi-stables, §3.2, unnumbered.
Catalogue: nt-con-c-p-completion-of-an-algebraic-closure-of-a-p-adic-field. -/
noncomputable instance UniformSpace.Completion.instMulSemiringAction (M α : Type*) [Monoid M]
    [Ring α] [UniformSpace α] [IsUniformAddGroup α] [IsTopologicalRing α] [MulSemiringAction M α]
    [UniformContinuousConstSMul M α] : MulSemiringAction M (UniformSpace.Completion α) :=
  { (inferInstance : DistribMulAction M (UniformSpace.Completion α)) with
    smul_one := fun g => by
      rw [← UniformSpace.Completion.coe_one, ← UniformSpace.Completion.coe_smul, smul_one]
    smul_mul := fun g x y => by
      refine UniformSpace.Completion.induction_on₂ x y
        (isClosed_eq ((continuous_const_smul g).comp (continuous_fst.mul continuous_snd))
          (((continuous_const_smul g).comp continuous_fst).mul
            ((continuous_const_smul g).comp continuous_snd))) fun a b => ?_
      rw [← UniformSpace.Completion.coe_mul, ← UniformSpace.Completion.coe_smul,
        ← UniformSpace.Completion.coe_smul, ← UniformSpace.Completion.coe_smul, smul_mul',
        UniformSpace.Completion.coe_mul] }

/-- `Gal(L/K)` acts by isometries, hence uniformly continuously, on an algebraic normed extension
`L` of a complete nonarchimedean `K` (its norm is the spectral norm), e.g. on `PadicAlgCl p`; so the
action extends to `L^`.
See more: Fontaine, Représentations p-adiques semi-stables, §3.2, unnumbered.
Catalogue: nt-con-c-p-completion-of-an-algebraic-closure-of-a-p-adic-field. -/
instance AlgEquiv.instUniformContinuousConstSMulGal {K L : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [NormedField L] [NormedAlgebra K L]
    [Algebra.IsAlgebraic K L] : UniformContinuousConstSMul Gal(L/K) L :=
  ⟨fun σ => (AddMonoidHomClass.isometry_of_norm σ fun x => by
    rw [NormedAlgebra.norm_eq_spectralNorm K, NormedAlgebra.norm_eq_spectralNorm K,
      ← spectralNorm_eq_of_equiv]).uniformContinuous⟩
