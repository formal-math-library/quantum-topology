import Canon.AlgebraicGeometry.Shtuka.Lafforgue.EichlerShimura
import Canon.AlgebraicGeometry.FundamentalGroup.DrinfeldLemma
import Canon.NumberTheory.Automorphic.FunctionField.Cuspidal
import Mathlib.Algebra.Colimit.Module
import Mathlib.LinearAlgebra.TensorProduct.Defs
import Mathlib.RingTheory.Finiteness.Basic

noncomputable section

open scoped TensorProduct

namespace AlgebraicGeometry.Chtouca

section HeckeFinite

variable {E V : Type*} [CommRing E] [AddCommGroup V] [Module E V]

/-- A vector `v` of the fibre `V = lim_µ H^{0,≤µ,E}_{N,I,W}|_x` is *Hecke-finite* for the Hecke
operators `T i = T(f)` (`f ∈ C_c(K_N\G(A)/K_N, O_E)`) when it belongs to a finitely generated
`O_E`-submodule `M ⊆ V` stable under every `T i`.
See more: lafforgue-v-chtoucas, Définition 8.19, p. 115.
See more: lafforgue-v-chtoucas, §12.3.4, unnumbered, p. 162.
Catalogue: nt-def-hecke-finite-element-of-the-cohomology-of-chtoucas,
nt-def-hecke-finite-subspace-of-the-generalized-cohomology-chapter. -/
def IsHeckeFinite (O : Type*) [CommRing O] [Algebra O E] [Module O V] [IsScalarTower O E V]
    {ι : Type*} (T : ι → Module.End E V) (v : V) : Prop :=
  ∃ M : Submodule O V, M.FG ∧ (∀ i, ∀ m ∈ M, T i m ∈ M) ∧ v ∈ M

/-- The Hecke-finite part `(lim_µ H^{0,≤µ,E}_{N,I,W}|_x)^{Hf}`: the sub-`E`-vector space of `V`
whose elements are the Hecke-finite vectors (`G` split, Définition 8.19, or as in chapter 12).
See more: lafforgue-v-chtoucas, Définition 8.19, p. 115.
See more: lafforgue-v-chtoucas, §12.3.4, unnumbered, p. 162.
Catalogue: nt-def-hecke-finite-element-of-the-cohomology-of-chtoucas,
nt-def-hecke-finite-subspace-of-the-generalized-cohomology-chapter. -/
def heckeFinitePart (O : Type*) [CommRing O] [Algebra O E] [Module O V] [IsScalarTower O E V]
    {ι : Type*} (T : ι → Module.End E V) : Submodule E V where
  carrier := {v | IsHeckeFinite O T v}
  zero_mem' := ⟨⊥, Submodule.fg_bot, fun i m hm => by
    rw [Submodule.mem_bot] at hm ⊢
    rw [hm, map_zero], Submodule.zero_mem _⟩
  add_mem' := by
    rintro v w ⟨M, hM, hTM, hv⟩ ⟨N, hN, hTN, hw⟩
    refine ⟨M ⊔ N, hM.sup hN, fun i m hm => ?_, Submodule.add_mem_sup hv hw⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hm
    rw [map_add]
    exact Submodule.add_mem_sup (hTM i a ha) (hTN i b hb)
  smul_mem' := by
    rintro c v ⟨M, hM, hTM, hv⟩
    refine ⟨M.map (DistribSMul.toLinearMap _ V c), hM.map _, fun i m hm => ?_,
      Submodule.mem_map_of_mem hv⟩
    obtain ⟨n, hn, rfl⟩ := Submodule.mem_map.1 hm
    rw [DistribSMul.toLinearMap_apply, map_smul]
    exact Submodule.mem_map_of_mem (hTM i n hn)

/-- The Hecke-finite `O_E`-submodule `(lim_µ H^{0,≤µ,O_E}_{N,I,W}|_x)^{Hf}
= (lim_µ H^{0,≤µ,E}_{N,I,W}|_x)^{Hf} ∩ lim_µ H^{0,≤µ,O_E}_{N,I,W}|_x`, for the integral structure
`L = lim_µ H^{0,≤µ,O_E}_{N,I,W}|_x ⊆ V`.
See more: lafforgue-v-chtoucas, proof of Proposition 13.1, unnumbered, p. 167.
Catalogue: nt-def-hecke-finite-o-e-submodule-of-the-o-e-integral-cohomology-sh. -/
def heckeFiniteIntegralPart (O : Type*) [CommRing O] [Algebra O E] [Module O V]
    [IsScalarTower O E V] {ι : Type*} (T : ι → Module.End E V) (L : Submodule O V) :
    Submodule O V :=
  (heckeFinitePart O T).restrictScalars O ⊓ L

end HeckeFinite

section Diagonal

variable {E : Type*} [CommRing E] (O : Type*) [CommRing O] [Algebra O E] {ι X I Λ : Type*}
  [Preorder Λ] [DecidableEq Λ] (H : (I → X) → Λ → Type*) [∀ x μ, AddCommGroup (H x μ)]
  [∀ x μ, Module E (H x μ)] (tr : ∀ x μ ν, μ ≤ ν → H x μ →ₗ[E] H x ν)

/-- The `E`-vector space `H_{I,W} = colim_µ H^{0,≤µ,E,Hf}_{N,I,W,Δ(η̄)}`: the Hecke-finite part of
the direct limit over the truncations `µ` of the stalks `H x µ = H^{0,≤µ,E}_{N,I,W}|_x` (transition
maps `tr x`) at the diagonal point `x = Δ(η̄) = (η̄)_{i ∈ I}`, for Hecke operators `T` on it.
See more: lafforgue-v-chtoucas, Définition 9.3, p. 130.
Catalogue: nt-def-the-e-vector-space-h-i-w. -/
def diagonalHeckeFinitePart (η : X)
    [Module O (Module.DirectLimit (H fun _ => η) (tr fun _ => η))]
    [IsScalarTower O E (Module.DirectLimit (H fun _ => η) (tr fun _ => η))]
    (T : ι → Module.End E (Module.DirectLimit (H fun _ => η) (tr fun _ => η))) :
    Submodule E (Module.DirectLimit (H fun _ => η) (tr fun _ => η)) :=
  heckeFinitePart O T

end Diagonal

section Integral

variable (O E : Type*) [CommRing O] [CommRing E] [Algebra O E] (M : Type*) [AddCommGroup M]
  [Module O M]

/-- The `O_E`-integral structure `H^{0,≤µ,O_E}_{N,I,W} ⊆ H^{0,≤µ,E}_{N,I,W}`: the image of the
integral cohomology `M = R^0 p_!(F_{O_E})` in `E ⊗_{O_E} M` under `m ↦ 1 ⊗ m`, an
`O_E`-submodule that kills the torsion of `M`.
See more: lafforgue-v-chtoucas, proof of Proposition 13.1, p. 167.
Catalogue: nt-con-o-e-integral-structure-on-the-cohomology-sheaves-h-0-e-n-i-w. -/
def integralStructure : Submodule O (E ⊗[O] M) :=
  LinearMap.range (TensorProduct.mk O E M 1)

end Integral

end AlgebraicGeometry.Chtouca
