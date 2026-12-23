import Canon.Lemmas.Subfactor.SectorModel.Dagger
import Canon.Lemmas.Subfactor.SectorModel.DualBasis
import Canon.Lemmas.Subfactor.SectorModel.TraceExpectation

/-!
# From the data of a fusion category to the algebraic model of a subfactor

A fusion category `D` with an algebra object `a` supplies the structure
`Subfactor.SectorPreModel D a dim` directly: there the map `e` of the large algebra onto the small
one is only known to be linear over the small algebra on both sides, and the elements of the large
algebra have coordinates in the basis `q`. If every morphism `a ⟶ 𝟙` is a multiple of a
retraction `ε₀` of the unit of `a`, the map `e` preserves the trace and the coordinates are given
by a dual family, so that the structure `Subfactor.SectorModel D a dim` is inhabited.

## Main results

* `Subfactor.SectorPreModel.τ_e`: the map `e` preserves the trace.
* `Subfactor.SectorPreModel.exists_dual_family`: the dual family of the basis `q`.
* `Subfactor.SectorPreModel.exists_sectorModel_toSectorCore_eq`: the algebraic model, with the
  core of the pre-model.
* `Subfactor.SectorPreModel.exists_sectorModel_isDagger`: the algebraic model, when the functor
  to sectors is compatible with a dagger.
-/

universe v₁ u₁ v v'

open CategoryTheory MonoidalCategory Matrix

namespace Subfactor

namespace SectorPreModel

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  {a : D} [MonObj a] {dim : D → ℝ} (S : SectorPreModel.{v₁, u₁, v, v'} D a dim)

/-- The map `e` of a pre-model preserves the trace, when every morphism `a ⟶ 𝟙` is a multiple of
a retraction `ε₀` of the unit of the algebra `a`. -/
theorem τ_e (ε₀ : a ⟶ 𝟙_ D) (hε₀ : (MonObj.one : 𝟙_ D ⟶ a) ≫ ε₀ = 𝟙 _)
    (hline : ∀ g : a ⟶ 𝟙_ D, ∃ z : ℂ, g = z • ε₀) (x : S.R₀) (b : S.N₀) :
    S.τ (S.ι (S.e x) * S.ι b) = S.τ (x * S.ι b) :=
  trace_expectation_of_sector_stability S.ι S.ι_injective S.Nl S.Rl S.Nl_mono S.Rl_mono
    S.Nl_exhaust S.Rl_exhaust S.Rl_finite S.ι_mem S.τ S.τ_one S.τ_comm S.τ_star S.τ_nonneg
    S.τ_faithful S.gens S.adjoin_gens S.gens_idem S.e S.e_ι (map_add S.e) S.e_mul_ι S.e_ι_mul
    S.Φ (S.Φ_level a) S.q (fun x => ⟨fun j => S.coord j x, (S.expand x).symm⟩) S.left S.unit ε₀
    hε₀ hline (S.stab a (𝟙_ D)) x b

/-- The coordinates of a pre-model whose map `e` preserves the trace are given by a dual
family. -/
theorem exists_dual_family (hτ : ∀ x b, S.τ (S.ι (S.e x) * S.ι b) = S.τ (x * S.ι b)) :
    ∃ p : (S.Φ.obj a).J → S.R₀, ∀ j x, S.e (star (p j) * x) = S.coord j x :=
  Subfactor.exists_dual_family S.ι_injective S.τ_comm S.τ_faithful S.Rl_mono S.Rl_exhaust
    S.Rl_finite S.ι_mem S.e_mul_ι S.e_level hτ S.coord_mul_ι S.coord_level S.expand

/-- A pre-model gives a model with the same core (the same algebras, levels, trace, functor to
sectors and stability estimates), when every morphism `a ⟶ 𝟙` is a multiple of a retraction `ε₀`
of the unit of the algebra `a`. -/
theorem exists_sectorModel_toSectorCore_eq (ε₀ : a ⟶ 𝟙_ D)
    (hε₀ : (MonObj.one : 𝟙_ D ⟶ a) ≫ ε₀ = 𝟙 _) (hline : ∀ g : a ⟶ 𝟙_ D, ∃ z : ℂ, g = z • ε₀) :
    ∃ S' : SectorModel.{v₁, u₁, v, v'} D a dim, S'.toSectorCore = S.toSectorCore := by
  obtain ⟨p, hp⟩ := S.exists_dual_family (S.τ_e ε₀ hε₀ hline)
  exact ⟨{ S.toSectorCore with
    e := S.e
    τ_e := S.τ_e ε₀ hε₀ hline
    q := S.q
    p := p
    expand := fun x => by simp only [hp]; exact S.expand x
    gram := fun j k => by rw [hp]; exact S.coord_q j k
    left := S.left
    unit := S.unit
    mul := S.mul }, rfl⟩

include S in
/-- A pre-model whose functor to sectors is compatible with a dagger of `D` gives a model whose
functor to sectors is compatible with it, when every morphism `a ⟶ 𝟙` is a multiple of a
retraction `ε₀` of the unit of the algebra `a`. -/
theorem exists_sectorModel_isDagger [TensorCat.DaggerCategory D] (hS : S.toSectorCore.IsDagger)
    (ε₀ : a ⟶ 𝟙_ D) (hε₀ : (MonObj.one : 𝟙_ D ⟶ a) ≫ ε₀ = 𝟙 _)
    (hline : ∀ g : a ⟶ 𝟙_ D, ∃ z : ℂ, g = z • ε₀) :
    ∃ S' : SectorModel.{v₁, u₁, v, v'} D a dim, S'.toSectorCore.IsDagger := by
  obtain ⟨S', h⟩ := S.exists_sectorModel_toSectorCore_eq ε₀ hε₀ hline
  exact ⟨S', h ▸ hS⟩

end SectorPreModel

end Subfactor
