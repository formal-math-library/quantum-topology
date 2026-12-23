import Canon.NumberTheory.PAdicHodge.EtalePhiModule
import Canon.RingTheory.Perfectoid.Tilt.Units
import Canon.NumberTheory.LocalField.RamificationFiltration
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.Torsion
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.RingTheory.WittVector.Isocrystal

noncomputable section

variable (p : ℕ) [Fact p.Prime] (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]

namespace cyclotomicCharacter

/-- The cyclotomic character `χ : G_K → ℤ_p^×` of `G_K = Gal(K̄/K)`, Mathlib's
`cyclotomicCharacter` of `K̄` on `K`-automorphisms; `g(ζ) = ζ^{χ(g)}` for `ζ ∈ μ_{p^∞}(K̄)`.
Regime: `K` of characteristic `0` and `K̄` an algebraic closure of `K`. Outside it, where `K̄`
lacks a primitive `p^i`-th root of unity for some `i`, Mathlib's `cyclotomicCharacter` is `1`, so
this map is `1`
and its kernel is all of `G_K`, which need not be `Gal(K̄/K^cyc)`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.3.1, p. 77, prose.
Catalogue: nt-def-the-torsion-subgroup-k-of-k-and-the-rank-one-quotient-k. -/
def galHom : Gal(Kbar/K) →* ℤ_[p]ˣ :=
  (cyclotomicCharacter Kbar p).comp (MulSemiringAction.toRingAut Gal(Kbar/K) Kbar)

/-- `Γ_K' = G_K/H_K' = Gal(K^cyc/K)`, with `H_K' = ker χ = Gal(K̄/K^cyc)`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.3.1, p. 77, prose.
Catalogue: nt-def-the-torsion-subgroup-k-of-k-and-the-rank-one-quotient-k. -/
abbrev galQuot : Type _ := Gal(Kbar/K) ⧸ (galHom p K Kbar).ker

/-- `Δ_K`, the torsion subgroup of `Γ_K'`: the `σ` with `χ(σ)` of finite order (`χ` injective).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.3.1, p. 77, prose.
Catalogue: nt-def-the-torsion-subgroup-k-of-k-and-the-rank-one-quotient-k. -/
def torsion : Subgroup (galQuot p K Kbar) :=
  (CommGroup.torsion ℤ_[p]ˣ).comap (QuotientGroup.kerLift (galHom p K Kbar))

/-- `Δ_K` is normal in `Γ_K'` (a preimage of a subgroup of the abelian `ℤ_p^×`).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.3.1, p. 77, prose.
Catalogue: nt-def-the-torsion-subgroup-k-of-k-and-the-rank-one-quotient-k. -/
instance torsion.normal : (torsion p K Kbar).Normal := by unfold torsion; infer_instance

/-- The rank-one quotient `Γ_K = Γ_K'/Δ_K` (`≅ ℤ_p` for a `p`-adic field `K`).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.3.1, p. 77, prose.
Catalogue: nt-def-the-torsion-subgroup-k-of-k-and-the-rank-one-quotient-k. -/
abbrev rankOneQuot : Type _ := galQuot p K Kbar ⧸ torsion p K Kbar

end cyclotomicCharacter

namespace IntermediateField

/-- `H_K = Gal(K̄/K^∞)`, the preimage of `Δ_K` in `G_K`: the `g` with `χ(g)` of finite order.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.3.1, pp. 77-78, prose.
Catalogue: nt-con-cyclotomic-p-extension. -/
def cyclotomicZpGal : Subgroup Gal(Kbar/K) :=
  (cyclotomicCharacter.torsion p K Kbar).comap (QuotientGroup.mk' _)

/-- The cyclotomic `ℤ_p`-extension `K^∞ = (K^cyc)^{Δ_K} = K̄^{H_K}` of `K`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.3.1, pp. 77-78, prose.
Catalogue: nt-con-cyclotomic-p-extension. -/
def cyclotomicZpExtension : IntermediateField K Kbar :=
  fixedField (cyclotomicZpGal p K Kbar)

end IntermediateField

namespace Subfield

variable {F : Type*} [Field F] [MulSemiringAction Gal(Kbar/K) F] (Es : Subfield F)

/-- `E_K' = (E^s)^{H_K'}`, `H_K' = ker χ`; for `K = K_0` it is `E_0' = E_{K_0}'`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.3.1, p. 78, (4.6).
Catalogue: nt-def-the-fields-e-ek0-and-e-ek-as-fixed-fields-inside-e0-s. -/
def cyclotomicInvariants : Subfield F :=
  Es ⊓ FixedPoints.subfield (cyclotomicCharacter.galHom p K Kbar).ker F

/-- `E = E_K = (E^s)^{H_K}`, which is `(E_K')^{Δ_K}`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.3.1, p. 78, (4.6).
Catalogue: nt-def-the-fields-e-ek0-and-e-ek-as-fixed-fields-inside-e0-s. -/
def zpInvariants : Subfield F :=
  Es ⊓ FixedPoints.subfield (IntermediateField.cyclotomicZpGal p K Kbar) F

/-- `ℰ = ℰ_E = (E_0^ur)^{H_K}`, for `E^ur = E_0^ur ⊆ B̃` (`UnramifiedCohenLifts.maxUnramified`).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.3.2, pp. 80-81, (4.12).
Catalogue: nt-con-the-field-e0-ur-hk-e-ur-e0-ur-and-ur-0-ur. -/
def unramifiedZpInvariants (Eur : Subfield F) : Subfield F :=
  Eur.zpInvariants p K Kbar

end Subfield

namespace WittVector

variable (G : Type*) [Monoid G] (F : Type*) [CommRing F]
  [MulSemiringAction G F]

/-- The action of `G` (`G_{K_0}`) on `W(Fr R)` coefficientwise, `g(a_n)_n = (g a_n)_n`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.3.2, p. 78, (4.7).
Catalogue: nt-con-fontaine-s-period-ring-b-b-inf-without-the-inf-adic-topology. -/
instance instMulSemiringAction : MulSemiringAction G (WittVector p F) where
  smul g := map (MulSemiringAction.toRingHom G F g)
  one_smul x := by ext n; exact (map_coeff _ x n).trans (one_smul G _)
  mul_smul g h x := by
    ext n
    change (map _ x).coeff n = (map _ (map _ x)).coeff n
    simp only [map_coeff, MulSemiringAction.toRingHom_apply, mul_smul]
  smul_zero g := map_zero (map (MulSemiringAction.toRingHom G F g))
  smul_add g := map_add (map (MulSemiringAction.toRingHom G F g))
  smul_one g := map_one (map (MulSemiringAction.toRingHom G F g))
  smul_mul g := map_mul (map (MulSemiringAction.toRingHom G F g))

end WittVector

/-- Fontaine's field `B̃ = Frac W(Fr R) = W(Fr R)[1/p]` (`F = Fr R`, perfect of characteristic `p`).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.3.2, p. 78, (4.7).
Catalogue: nt-con-fontaine-s-period-ring-b-b-inf-without-the-inf-adic-topology. -/
abbrev BTilde (F : Type*) [CommRing F] : Type _ := FractionRing (WittVector p F)

namespace BTilde

variable (F : Type*) [Field F] [CharP F p]

/-- The Frobenius `ϕ` of `B̃`, extending Witt vector Frobenius `ϕ(Σ p^n [a_n]) = Σ p^n [a_n^p]`:
an alias of Mathlib's `WittVector.FractionRing.frobenius`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.3.2, p. 78, (4.7).
Catalogue: nt-con-fontaine-s-period-ring-b-b-inf-without-the-inf-adic-topology. -/
def frobenius [PerfectRing F p] : BTilde p F ≃+* BTilde p F :=
  WittVector.FractionRing.frobenius p F

/-- The action of `G` (`G_{K_0}`) on `B̃`, extending its action on `W(Fr R)`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.3.2, p. 78, (4.7).
Catalogue: nt-con-fontaine-s-period-ring-b-b-inf-without-the-inf-adic-topology. -/
instance instMulSemiringAction (G : Type*) [Group G] [MulSemiringAction G F] :
    MulSemiringAction G (BTilde p F) :=
  IsFractionRing.mulSemiringAction G (WittVector p F) (BTilde p F)

end BTilde

namespace Subring

variable {A : Type*} [CommRing A]

/-- The `I`-adic closure `{x | ∀ n, x ∈ S + I^n}` of a subring `S`, used for `O_ℰ0`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.3.2, pp. 79-80, (4.8).
Catalogue: nt-con-the-ring-0-and-its-fraction-field-0. -/
def adicClosure (I : Ideal A) (S : Subring A) : Subring A where
  carrier := {x | ∀ n : ℕ, ∃ y ∈ S, x - y ∈ I ^ n}
  mul_mem' {x x'} hx hx' n := by
    obtain ⟨⟨y, hy, h⟩, ⟨y', hy', h'⟩⟩ := And.intro (hx n) (hx' n)
    refine ⟨y * y', S.mul_mem hy hy', ?_⟩
    rw [show x * x' - y * y' = x * (x' - y') + (x - y) * y' by ring]
    exact (I ^ n).add_mem ((I ^ n).mul_mem_left _ h') ((I ^ n).mul_mem_right _ h)
  one_mem' n := ⟨1, S.one_mem, by rw [sub_self]; exact (I ^ n).zero_mem⟩
  add_mem' {x x'} hx hx' n := by
    obtain ⟨⟨y, hy, h⟩, ⟨y', hy', h'⟩⟩ := And.intro (hx n) (hx' n)
    exact ⟨y + y', S.add_mem hy hy', by rw [add_sub_add_comm]; exact (I ^ n).add_mem h h'⟩
  zero_mem' n := ⟨0, S.zero_mem, by rw [sub_self]; exact (I ^ n).zero_mem⟩
  neg_mem' {x} hx n := by
    obtain ⟨y, hy, h⟩ := hx n
    exact ⟨-y, S.neg_mem hy, by rw [neg_sub_neg, ← neg_sub]; exact (I ^ n).neg_mem h⟩

/-- Membership in the `I`-adic closure.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.3.2, pp. 79-80, (4.8).
Catalogue: nt-con-the-ring-0-and-its-fraction-field-0. -/
@[simp] lemma mem_adicClosure (I : Ideal A) (S : Subring A) (x : A) :
    x ∈ S.adicClosure I ↔ ∀ n : ℕ, ∃ y ∈ S, x - y ∈ I ^ n := Iff.rfl

end Subring

namespace WittVector

variable {k R F : Type*} [CommRing k] [CommRing R] [CommRing F]
  [Algebra k R] [Algebra R F] (πε : WittVector p R)

/-- `W[[πε]] ⊆ W(R)`, `W = W(k)`: the `(p, πε)`-adic closure of `W[πε]` in `W(R)`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.3.2, pp. 79-80, (4.8).
Catalogue: nt-con-the-ring-0-and-its-fraction-field-0. -/
def powerSeriesSubring : Subring (WittVector p R) :=
  (Subring.closure (Set.range (map (algebraMap k R)) ∪ {πε})).adicClosure
    (Ideal.span {(p : WittVector p R), πε})

/-- `O_ℰ0 ⊆ W(Fr R)`, `p`-adic closure of `W[[πε]][1/πε]`: `Σ_{n∈ℤ} λ_n πε^n`, `λ_n → 0` at `-∞`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.3.2, pp. 79-80, (4.8).
Catalogue: nt-con-the-ring-0-and-its-fraction-field-0. -/
def cohenSubring : Subring (WittVector p F) :=
  (Subring.closure (((powerSeriesSubring p (k := k) πε).map (map (algebraMap R F)) : Set _) ∪
    {Ring.inverse (map (algebraMap R F) πε)})).adicClosure (Ideal.span {(p : WittVector p F)})

/-- `ℰ0 = O_ℰ0[1/p] ⊆ B̃`, the fraction field of `O_ℰ0`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.3.2, pp. 79-80, (4.8).
Catalogue: nt-con-the-ring-0-and-its-fraction-field-0. -/
def cohenField {F : Type*} [Field F] [CharP F p] [Algebra R F] : Subfield (BTilde p F) :=
  Subfield.closure
    (algebraMap (WittVector p F) (BTilde p F) '' cohenSubring p (k := k) (F := F) πε)

end WittVector
