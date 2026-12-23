import Canon.NumberTheory.PAdicHodge.CrystallinePeriodRing.Acris
import Canon.NumberTheory.PAdicHodge.SemistablePeriodRing

open Polynomial TensorProduct
noncomputable section

section BCris

universe u

variable (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]

/-- The crystalline period ring `B_cris = B⁺_cris[1/t]`, `B⁺_cris = A_cris ⊗ ℚ`, for the period
`t = log[ε] ∈ A_cris` (`ε^{(0)} = 1`, `ε^{(1)} ≠ 1`); the ambient ring of `B⁰_cris`.
See more: fontaine-ouyang, Theorem 6.25(1), statement (p. 129).
Catalogue: nt-con-the-ring-b-cris. -/
abbrev ACrys.BCris (t : ACrys O p) : Type u :=
  Localization.Away (algebraMap (ACrys O p) (ACrysRat O p) t)

end BCris

namespace PAdicHodge

variable (p : ℕ) [Fact p.Prime]

section Frobenius

variable {B : Type*} [CommRing B] [Algebra ℚ_[p] B] (φ : B →ₐ[ℚ_[p]] B)

/-- `B⁰_cris = {x ∈ B_cris | φ^n(x) ∈ Fil⁰ B_cris for all n ∈ ℕ}` (`n = 0` included), for
`B = B_cris` with its Frobenius `φ` and `Fil⁰ B_cris = B_cris ∩ Fil⁰ B_dR`.
See more: fontaine-ouyang, Theorem 6.25(1), statement (p. 129).
Catalogue: nt-con-the-ring-b-cris. -/
def frobeniusFilZero (fil0 : Subalgebra ℚ_[p] B) : Subalgebra ℚ_[p] B :=
  ⨅ n : ℕ, fil0.comap (φ ^ n)

/-- Fontaine's ring `B_e = B_cris^{φ=1} = {b ∈ B_cris | φ b = b}`, a sub-`ℚ_p`-algebra.
See more: fontaine-ouyang, p. 129, prose, immediately after Theorem 6.25.
Catalogue: nt-con-fontaine-s-ring-b-e. -/
def frobeniusFixed : Subalgebra ℚ_[p] B :=
  AlgHom.equalizer φ (AlgHom.id ℚ_[p] B)

/-- `U = {u ∈ B⁺_cris | φ u = p u}`, a `ℚ_p`-subspace of `B_cris`.
See more: fontaine-ouyang, §7.3, unnumbered (within the sketch of proof of Proposition A(f)/B(f)).
Catalogue: nt-con-tate-twist-of-u-by-a-period-element-t. -/
def frobeniusEigenP (Bplus : Subalgebra ℚ_[p] B) : Submodule ℚ_[p] B :=
  Subalgebra.toSubmodule Bplus ⊓ LinearMap.eqLocus φ.toLinearMap ((p : ℚ_[p]) • LinearMap.id)

/-- The Tate twist `U(-1) = {u/t | u ∈ U} ⊆ B_cris`, for a period `t` invertible in `B_cris`.
See more: fontaine-ouyang, §7.3, unnumbered (within the sketch of proof of Proposition A(f)/B(f)).
Catalogue: nt-con-tate-twist-of-u-by-a-period-element-t. -/
def tateTwistNeg (Bplus : Subalgebra ℚ_[p] B) (t : Bˣ) : Submodule ℚ_[p] B :=
  (frobeniusEigenP p φ Bplus).map (LinearMap.mulLeft ℚ_[p] (↑t⁻¹ : B))

end Frobenius

section Lambda

variable (W K₀ : Type*) [CommRing W] [CommRing K₀] [Algebra W K₀]

/-- `Λ_ε ⊆ K_0⟦t⟧`: the series `Σ_n a_n t⟨n⟩`, `t⟨n⟩ = t^n/(p^{q(n)} q(n)!)`,
`q(n) = ⌊n/(p-1)⌋`, with `a_n ∈ W = W(k)` tending to `0` `p`-adically (`p^m ∣ a_n` for `n ≫ 0`).
See more: fontaine-ouyang, §6.2.2, p. 124, prose.
Catalogue: nt-con-the-ring-k-0-t. -/
def lambdaEps : Set (PowerSeries K₀) :=
  {f | ∃ a : ℕ → W, (∀ m : ℕ, ∀ᶠ n in Filter.atTop, (p : W) ^ m ∣ a n) ∧
    ∀ n, ((p ^ (n / (p - 1)) * (n / (p - 1)).factorial : ℕ) : K₀) * PowerSeries.coeff n f =
      algebraMap W K₀ (a n)}

/-- `Λ = Λ_ε^{Δ_{K_0}}`: the elements of `Λ_ε` fixed by `t ↦ ζ t` for every `ζ ∈ W` with
`ζ^{p-1} = 1` (`ζ² = 1` if `p = 2`), i.e., when `W = W(k)`, the `Σ a_n t⟨n⟩` with `a_n = 0` unless
`(p-1) ∣ n` (unless `2 ∣ n` if `p = 2`).
See more: fontaine-ouyang, §6.2.2, p. 125, prose.
Catalogue: nt-con-the-ring-the-subring-of-fixed-by-k-0. -/
def lambdaEpsFixed : Set (PowerSeries K₀) :=
  {f | f ∈ lambdaEps p W K₀ ∧ ∀ ζ : W, ζ ^ (if p = 2 then 2 else p - 1) = 1 →
    PowerSeries.rescale (algebraMap W K₀ ζ) f = f}

end Lambda

/-- `C_cris = Frac(B_cris)` (the total ring of fractions; a field when `B_cris` is a domain).
See more: fontaine-ouyang, p. 119, prose, immediately after Definition 6.10.
Catalogue: nt-con-the-fraction-fields-c-cris-and-c-st. -/
abbrev CCris (Bcris : Type*) [CommRing Bcris] : Type _ := FractionRing Bcris

/-- `C_st = Frac(B_st)`, `B_st = B_cris[log[ϖ]]`.
See more: fontaine-ouyang, p. 119, prose, immediately after Definition 6.10.
Catalogue: nt-con-the-fraction-fields-c-cris-and-c-st. -/
abbrev CSt (Bcris : Type*) [CommRing Bcris] : Type _ := FractionRing (Bst Bcris)

/-- The extension of an injective Frobenius `φ` of a domain `B_cris` to `C_cris = Frac(B_cris)`.
See more: fontaine-ouyang, p. 119, prose, immediately after Definition 6.10.
Catalogue: nt-con-the-fraction-fields-c-cris-and-c-st. -/
def CCris.frobenius {Bcris : Type*} [CommRing Bcris] [IsDomain Bcris] [Algebra ℚ_[p] Bcris]
    (φ : Bcris →ₐ[ℚ_[p]] Bcris) (hφ : Function.Injective φ) : CCris Bcris →+* CCris Bcris :=
  IsLocalization.map _ (φ : Bcris →+* Bcris)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective (φ : Bcris →+* Bcris) hφ)

section Fundamental

variable {Kbar : Type*} [NormedField Kbar] [NormedAlgebra ℚ_[p] Kbar] {G : Type} [Group G]
  [MulSemiringAction G Kbar] {Bcris BdR K₀ K : Type*} [CommRing Bcris] [Algebra ℚ_[p] Bcris]
  [Field BdR] [Field K₀] [Field K] [Algebra Bcris BdR] [Algebra Kbar BdR] [Algebra K₀ Bcris]
  [Algebra K BdR] [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] {Γ : Type*} [Group Γ] [MulSemiringAction Γ K₀]
  [MulSemiringAction Γ K] {hΓ : ∀ (g : Γ) (a : K₀), algebraMap K₀ K (g • a) = g • algebraMap K₀ K a}
  {D : Type*} [AddCommGroup D] [Module K₀ D] (P : PeriodData p K₀ K Kbar G Bcris BdR)
  (M : FilteredPhiNModule p P.sigma Γ K hΓ D)

/-- `V⁰_st(D) = {b ∈ B_st ⊗_{K₀} D | N b = 0, φ b = b}`, `N = N_v ⊗ 1 + 1 ⊗ N`, `φ = φ ⊗ φ`.
See more: fontaine-ouyang, §7.3, unnumbered (introducing the proof of Proposition 2B).
Catalogue: nt-con-fundamental-complex-fontaine. -/
def PeriodData.vSt0 (v : KbarValuation p Kbar) : AddSubgroup (Bst Bcris ⊗[K₀] D) :=
  (LinearMap.ker (((Bst.monodromy p v).restrictScalars K₀).rTensor D +
    M.monodromy.lTensor (Bst Bcris))).toAddSubgroup ⊓
  AddMonoidHom.eqLocus (TensorProduct.map
    ({ toFun := P.bstFrobenius p
       map_add' := map_add _
       map_smul' := fun a b ↦ by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, Polynomial.algebraMap_apply,
          Polynomial.algebraMap_apply]
        congr 1
        simp only [PeriodData.bstFrobenius, map_natCast, AlgHom.coe_comp,
          AlgHom.coe_restrictScalars', coe_mapAlgHom, Function.comp_apply, map_C,
          RingHom.coe_coe, P.frobenius_algebraMap, aeval_C, algebraMap_eq] } :
      Bst Bcris →ₛₗ[P.sigma] Bst Bcris) M.phi).toAddMonoidHom (AddMonoidHom.id _)

/-- `V¹_st(D) = (B_dR ⊗_K D_K)/Fil⁰`, `Fil⁰(B_dR ⊗_K D_K) = Σ_{i ∈ ℤ} Fil^i B_dR ⊗ Fil^{-i} D_K`.
See more: fontaine-ouyang, §7.3, unnumbered (introducing the proof of Proposition 2B).
Catalogue: nt-con-fundamental-complex-fontaine. -/
abbrev PeriodData.VSt1 : Type _ :=
  (BdR ⊗[K] (K ⊗[K₀] D)) ⧸ FilteredPhiNModule.tensorFil P.fil M.fil 0

/-- The natural map `B_st ⊗_{K₀} D → V¹_st(D)`: `ι ⊗ 1` into `B_dR ⊗_{K₀} D = B_dR ⊗_K D_K`,
then the projection; its restriction to `V⁰_st(D)` is the map of the fundamental complex. It is
taken for any `B_cris`-algebra embedding `ι : B_st → B_dR`; the source's map is
`ι = ι_log = Bst.logEmbedding p log P.logQuot` (`u ↦ log([p̃]/p) + log p`), at which this is the
map `ι_log ⊗ 1` followed by the projection, definitionally.
See more: fontaine-ouyang, §7.3, unnumbered (introducing the proof of Proposition 2B).
Catalogue: nt-con-fundamental-complex-fontaine. -/
def PeriodData.fundamentalMap (ι : Bst Bcris →ₐ[Bcris] BdR) :
    Bst Bcris ⊗[K₀] D →+ P.VSt1 p M :=
  (FilteredPhiNModule.tensorFil P.fil M.fil 0).mkQ.toAddMonoidHom.comp <|
    (AlgebraTensorModule.cancelBaseChange K₀ K K BdR D).symm.toLinearMap.toAddMonoidHom.comp
      (TensorProduct.map (ι.restrictScalars K₀).toLinearMap LinearMap.id).toAddMonoidHom

/-- `V_st(D) = ker(V⁰_st(D) → V¹_st(D))`, so that `0 → V_st(D) → V⁰_st(D) → V¹_st(D)` is exact.
The map is `fundamentalMap` for a `B_cris`-algebra embedding `ι : B_st → B_dR`; the source's
`V_st(D)` is the case `ι = ι_log = Bst.logEmbedding p log P.logQuot`, definitionally.
See more: fontaine-ouyang, §7.3, unnumbered (introducing the proof of Proposition 2B).
Catalogue: nt-con-fundamental-complex-fontaine. -/
def PeriodData.vSt (v : KbarValuation p Kbar) (ι : Bst Bcris →ₐ[Bcris] BdR) :
    AddSubgroup (Bst Bcris ⊗[K₀] D) :=
  P.vSt0 p M v ⊓ (P.fundamentalMap p M ι).ker

end Fundamental

end PAdicHodge
