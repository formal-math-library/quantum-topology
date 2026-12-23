import Canon.NumberTheory.PAdicHodge.Admissible
import Canon.NumberTheory.PAdicHodge.CrystallinePeriodRing.Acris
import Canon.NumberTheory.LocalField.RamificationFiltration
import Canon.RingTheory.Almost.Basic
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter

noncomputable section

/-- A ramified `ℤ_p`-extension `K_∞ ⊆ K̄` of `K`: `K_∞/K` Galois with `Γ = Gal(K_∞/K) ≅ ℤ_p` as
topological groups, and ramified: some `x ∈ K_∞` has `‖x‖ ∉ ‖K‖`, i.e. `e(K_∞/K) > 1`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §3.2, p. 44, prose.
Catalogue: nt-con-the-ramified-p-extension-tower-k-k-and-its-layers. -/
structure RamifiedZpExtension (p : ℕ) [Fact p.Prime] (K Kbar : Type*) [NormedField K]
    [NormedField Kbar] [NormedAlgebra K Kbar] where
  /-- The field `K_∞ ⊆ K̄`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §3.2, p. 44, prose.
  Catalogue: nt-con-the-ramified-p-extension-tower-k-k-and-its-layers. -/
  toIntermediateField : IntermediateField K Kbar
  /-- `K_∞/K` is Galois.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §3.2, p. 44, prose.
  Catalogue: nt-con-the-ramified-p-extension-tower-k-k-and-its-layers. -/
  isGalois : IsGalois K toIntermediateField
  /-- `Γ = Gal(K_∞/K) ≅ ℤ_p` (Krull topology; `ℤ_p` written multiplicatively).
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §3.2, p. 44, prose.
  Catalogue: nt-con-the-ramified-p-extension-tower-k-k-and-its-layers. -/
  galEquiv : Gal(toIntermediateField/K) ≃ₜ* Multiplicative ℤ_[p]
  /-- Ramification: the value group of `K_∞` is strictly larger than that of `K`.
  See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §3.2, p. 44, prose.
  Catalogue: nt-con-the-ramified-p-extension-tower-k-k-and-its-layers. -/
  ramified : ∃ x : toIntermediateField, ∀ y : K, ‖(x : Kbar)‖ ≠ ‖algebraMap K Kbar y‖

namespace RamifiedZpExtension

variable {p : ℕ} [Fact p.Prime] {K Kbar : Type*} [NormedField K] [NormedField Kbar]
  [NormedAlgebra K Kbar] (E : RamifiedZpExtension p K Kbar)

/-- `H = G_{K_∞} = Gal(K̄/K_∞)`, the automorphisms of `K̄/K` fixing `K_∞` pointwise.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §3.2, p. 44, prose.
Catalogue: nt-con-the-ramified-p-extension-tower-k-k-and-its-layers. -/
def fixingSubgroup : Subgroup Gal(Kbar/K) :=
  E.toIntermediateField.fixingSubgroup

/-- `Γ_m = Γ^{p^m}`, the subgroup of `Γ` corresponding to `p^m ℤ_p`; `Γ_0 = Γ`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §3.2, p. 44, prose.
Catalogue: nt-con-the-ramified-p-extension-tower-k-k-and-its-layers. -/
def galSubgroup (m : ℕ) : Subgroup Gal(E.toIntermediateField/K) :=
  (powMonoidHom (p ^ m) : Multiplicative ℤ_[p] →* _).range.comap E.galEquiv.toMulEquiv.toMonoidHom

/-- The layer `K_m = K_∞^{Γ_m} ⊆ K̄`; `K_0 = K`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §3.2, p. 44, prose.
Catalogue: nt-con-the-ramified-p-extension-tower-k-k-and-its-layers. -/
def layer (m : ℕ) : IntermediateField K Kbar :=
  IntermediateField.lift (IntermediateField.fixedField (E.galSubgroup m))

/-- `γ_m = γ^{p^m}`, a topological generator of `Γ_m`, where `γ = γ_0 = galEquiv⁻¹(1)` is the
topological generator of `Γ` fixed by the identification `Γ ≅ ℤ_p`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §3.2, p. 44, prose.
Catalogue: nt-con-the-ramified-p-extension-tower-k-k-and-its-layers. -/
def topGenerator (m : ℕ) : Gal(E.toIntermediateField/K) :=
  E.galEquiv.symm (Multiplicative.ofAdd ((p : ℤ_[p]) ^ m))

end RamifiedZpExtension

namespace SemilinearRep

variable {G : Type*} {B : Type*} {X : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
  [MulSemiringAction G B] [ContinuousSMul G B] [AddCommGroup X] [Module B X]
  [TopologicalSpace X] [IsModuleTopology B X] (ρ : SemilinearRep G B X)

/-- The `H`-fixed part `X^H = {x ∈ X | h(x) = x for all h ∈ H}` of a semilinear representation,
for a subgroup `H ⊆ G`, as a module over `B^H`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §3.2.2, p. 48, prose.
Catalogue: nt-con-h-fixed-subspace-of-a-c-representation. -/
def subgroupInvariants (H : Subgroup G) : Submodule (FixedPoints.subring B H) X where
  carrier := {x | ∀ h : H, ρ.act h x = x}
  add_mem' hx hy h := by rw [map_add, hx h, hy h]
  zero_mem' h := map_zero _
  smul_mem' c x hx h := show ρ.act h ((c : B) • x) = (c : B) • x by
    rw [ρ.act_smul, show (h : G) • (c : B) = c from c.2 h, hx h]

end SemilinearRep

namespace RamifiedZpExtension

variable {p : ℕ} [Fact p.Prime] {K Kbar : Type*} [NormedField K] [NormedField Kbar]
  [NormedAlgebra K Kbar] (E : RamifiedZpExtension p K Kbar) {C W : Type*} [Field C]
  [TopologicalSpace C] [IsTopologicalRing C] [MulSemiringAction Gal(Kbar/K) C]
  [ContinuousSMul Gal(Kbar/K) C] [AddCommGroup W] [Module C W] [TopologicalSpace W]
  [IsModuleTopology C W]

/-- `Ŵ_∞ = W^H` for a `C`-representation `W` of `G = Gal(K̄/K)` and `H = G_{K_∞}`: a module over
`C^H` (which is `K̂_∞` by Ax–Sen–Tate).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §3.2.2, p. 48, prose.
Catalogue: nt-con-h-fixed-subspace-of-a-c-representation. -/
def fixedSubspace (ρ : SemilinearRep Gal(Kbar/K) C W) :=
  ρ.subgroupInvariants E.fixingSubgroup

end RamifiedZpExtension

/-- `log ∘ χ : Gal(L/K) → ℚ_p`, `σ ↦ log_p(χ(σ))`, `χ` the `p`-adic cyclotomic character of `L`
and `log_p` the Iwasawa logarithm `iwasawaLog` on `ℤ_p^× ⊆ ℚ_p` (on units it is the series
`log_p(u) = (p-1)⁻¹ log(u^{p-1})`, and it vanishes on the roots of unity).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 49, prose (paragraph preceding
Definition 3.23).
Catalogue: nt-not-notation-log-for-the-p-adic-logarithm-of-the-cyclotomic-char. -/
def cyclotomicCharacter.log (p : ℕ) [Fact p.Prime] (K L : Type*) [Field K] [Field L]
    [Algebra K L] (σ : Gal(L/K)) : ℚ_[p] :=
  iwasawaLog p
    (((cyclotomicCharacter L p (MulSemiringAction.toRingAut Gal(L/K) L σ) : ℤ_[p]) : ℚ_[p]))

/-- `ℚ_p(η)`: the line `ℚ_p` on which `g ∈ G` acts by multiplication by `η(g)`, for a character
`η : G → ℤ_p^×`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §3.5, p. 65, prose.
Catalogue: nt-con-rank-one-p-adic-representation-attached-to-a-character. -/
def Representation.ofPadicCharacter {p : ℕ} [Fact p.Prime] {G : Type*} [Monoid G]
    (η : G →* ℤ_[p]ˣ) : Representation ℚ_[p] G ℚ_[p] where
  toFun g := ((η g : ℤ_[p]) : ℚ_[p]) • LinearMap.id
  map_one' := by
    ext
    simp only [map_one, Units.val_one, PadicInt.coe_one, one_smul, LinearMap.id_coe, id_eq,
      Module.End.one_apply]
  map_mul' g h := by
    ext
    simp only [map_mul, Units.val_mul, PadicInt.coe_mul, LinearMap.smul_apply, LinearMap.id_coe,
      id_eq, smul_eq_mul, mul_comm, one_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Module.End.mul_apply]

namespace SemilinearRep

variable {p : ℕ} [Fact p.Prime] {G : Type*} {B : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
  [MulSemiringAction G B] [ContinuousSMul G B] [Algebra ℚ_[p] B] [ContinuousSMul ℚ_[p] B]
  [SMulCommClass G ℚ_[p] B]

/-- `C(η) = C ⊗_{ℚ_p} ℚ_p(η)` for a continuous `η : G → ℤ_p^×`, realised on `C` through
`c ⊗ a ↦ a c`: `g` acts by `c ↦ η(g) · g(c)`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §3.5, p. 65, prose.
Catalogue: nt-con-character-twist-of-c-by-a-p-adic-character. -/
def twist (η : G →ₜ* ℤ_[p]ˣ) : SemilinearRep G B B where
  act :=
    { toFun g := AddMonoidHom.mk' (fun c => ((η g : ℤ_[p]) : ℚ_[p]) • g • c)
        (fun c d => by simp only [smul_add])
      map_one' := by
        ext c
        change ((η 1 : ℤ_[p]) : ℚ_[p]) • (1 : G) • c = c
        simp only [map_one, Units.val_one, PadicInt.coe_one, one_smul]
      map_mul' g h := by
        ext c
        change ((η (g * h) : ℤ_[p]) : ℚ_[p]) • (g * h) • c =
          ((η g : ℤ_[p]) : ℚ_[p]) • g • (((η h : ℤ_[p]) : ℚ_[p]) • h • c)
        simp only [map_mul, Units.val_mul, PadicInt.coe_mul, mul_smul,
          smul_comm g (((η h : ℤ_[p]) : ℚ_[p]))] }
  finite := inferInstance
  act_smul g b c := by
    change ((η g : ℤ_[p]) : ℚ_[p]) • g • (b • c) = (g • b) • (((η g : ℤ_[p]) : ℚ_[p]) • g • c)
    simp only [smul_eq_mul, smul_mul', mul_smul_comm]
  continuous_act := by
    have hc : Continuous fun a : ℤ_[p] => (a : ℚ_[p]) := continuous_subtype_val
    have hη : Continuous fun g : G => ((η g : ℤ_[p]) : ℚ_[p]) :=
      hc.comp (Units.continuous_val.comp η.continuous)
    exact (hη.comp continuous_fst).smul continuous_smul

end SemilinearRep
