/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.BigGens
import Canon.Lemmas.Subfactor.Connection.MonObj
import Canon.Lemmas.Subfactor.Connection.Stability
import Canon.Lemmas.Subfactor.SectorModel.Model
import Canon.Lemmas.Subfactor.StringAlgebra.StabilityUnit

/-!
# The algebraic model of a biunitary connection

A biunitary connection `α` from a graph `K` to a graph `L` gives an algebraic model, in the sense
of `Subfactor.SectorModel`, of a subfactor: the small algebra is the string algebra of `K`, the
large algebra is the large algebra `α.Big` of the connection with its trace, its levels, its
generators and its expectation, the category is the category `Subfactor.ConnCat K` of the
connections of `K` to itself with its sector functor, the dimension function is the dimension of
a connection, and the algebra object is the product `α ᾱ` of the connection with its conjugate,
with the vertical strings as its basis. The stability estimates are those of the flat fields and
of the centres of the levels.

## Main results

* `Subfactor.Connection.nonempty_sectorModel`: the algebraic model of a connection.
-/

open Matrix CategoryTheory MonoidalCategory

namespace Subfactor

namespace Connection

variable {K L : StringGraph} (α : Connection K L)

/-- The sector of a connection of `K` to itself multiplies the trace of the large algebra, read
on the string algebra of `K`, by the dimension of the connection. -/
theorem sum_bigTr_ι_sector [Nonempty {v // K.start v}] (γ : Connection K K) (x : K.Alg) :
    ∑ e, α.bigTr (α.ι (γ.sector x e e)) = (γ.dim : ℂ) * α.bigTr (α.ι x) := by
  have h := γ.sum_tr_sector x
  rw [mul_div_assoc, div_self K.mass_pos.ne', mul_one] at h
  simpa only [bigTr_ι] using h

/-- The squared two-norm of a matrix over the string algebra of `K` for the trace of the large
algebra is its squared two-norm for the trace of the string algebra. -/
theorem matNormSq_bigTr [Nonempty {v // K.start v}] {J' J : Type*} [Fintype J'] [Fintype J]
    (ξ : Matrix J' J K.Alg) : matNormSq α.bigTr α.ι ξ = K.normSq ξ := by
  unfold matNormSq StringGraph.normSq
  simp only [bigTr_ι]

/-- **The algebraic model of a connection.** A biunitary connection `α : K → L`, with `K`
connected of eigenvalue `> 1`, gives a `Subfactor.SectorModel` for the category of connections
of `K`, the algebra `α ᾱ` and the dimension function `Subfactor.Connection.dim`. -/
theorem nonempty_sectorModel (hK : K.IsConnected) (hβ : 1 < K.β) [Nonempty {v // K.start v}] :
    Nonempty (SectorModel.{0, 1, 0, 0} (ConnCat K) (α.comp α.dual)
      (fun γ : ConnCat K => Connection.dim γ)) := by
  refine ⟨{
    N₀ := K.Alg
    R₀ := α.Big
    ι := α.ι
    ι_injective := α.ι_injective
    Nl := K.level
    Rl := α.bigLevel
    Nl_mono := K.level_mono
    Rl_mono := α.bigLevel_mono
    Nl_exhaust := K.exists_mem_level
    Rl_exhaust := α.exists_mem_bigLevel
    Rl_finite := α.finiteDimensional_bigLevel
    ι_mem := fun n x hx => α.ι_mem_bigLevel hx
    N₀_infinite := K.not_finiteDimensional_alg hβ
    τ := α.bigTr
    τ_one := α.bigTr_one
    τ_comm := α.bigTr_mul_comm
    τ_star := α.bigTr_star
    τ_nonneg := α.bigTr_star_mul_self_nonneg
    τ_faithful := α.eq_zero_of_bigTr_star_mul_self
    gens := α.bigGens
    adjoin_gens := α.adjoin_bigGens
    gens_idem := fun x hx => α.bigGens_idem hx
    Φ := ConnCat.toSect K
    Φ_star := fun c x => Connection.sector_star c x
    Φ_trace := fun c x => α.sum_bigTr_ι_sector c x
    Φ_level := fun c => ⟨0, fun n _ x hx j k => Connection.sector_mem_level c hx j k⟩
    stab := ?_
    stab_unit := ?_
    e := α.expect
    τ_e := α.bigTr_expect
    q := α.basis
    p := fun j => (α.dim : ℂ) • α.basis j
    expand := α.sum_basis_mul
    gram := α.expect_star_basis_mul_basis_eq_sector
    left := α.ι_mul_basis
    unit := α.isBasis.sum_basis_mul_ε_map_one (ConnCat.toSect K) (α.comp α.dual)
    mul := α.isBasis.basis_mul_basis (ConnCat.toSect K) (α.comp α.dual) }⟩
  · intro c d
    obtain ⟨C, hC⟩ := Connection.exists_stability c d
    refine ⟨C, 2, 0, fun n _ ξ hξ hξ1 hξc ζ hζ hζ1 hζc => ?_⟩
    obtain ⟨f, hf, hle⟩ := hC n ξ hξ hξ1 hξc ζ hζ hζ1 hζc
    refine ⟨InducedCategory.homMk (flatEquivHom hK c d ⟨f, hf⟩), ?_⟩
    rw [matNormSq_bigTr, matNormSq_bigTr]
    have hmat : ((ConnCat.toSect K).map
        (InducedCategory.homMk (flatEquivHom hK c d ⟨f, hf⟩))).mat = flatMat c d f :=
      flatEquivHom_mat hK c d ⟨f, hf⟩
    rw [hmat]
    exact hle
  · obtain ⟨C, hC⟩ := K.exists_stability_unit hK
    refine ⟨C, 2, fun n ξ hξ hξc ζ hζ hζc => ?_⟩
    obtain ⟨z, hz⟩ := hC n ξ hξ hξc ζ hζ hζc
    exact ⟨z, by simpa only [bigTr_ι] using hz⟩

end Connection

end Subfactor
