import Canon.Lemmas.Subfactor.EvenFrobeniusClass
import Canon.Lemmas.Subfactor.SectorModel.CarriesAlgebra
import Canon.Subfactor.Extremal

/-!
# Irreducibility from a one-dimensional space of morphisms `𝟙 ⟶ a`

If a full linear monoidal functor `Φ` to the bimodules over `N` carries an algebra object `a` to
the algebra `R ⊇ N`, and the morphisms `𝟙 ⟶ a` form a line, then `N' ∩ R = ℂ`: an element `x` of
the relative commutant gives the map of bimodules `N → R`, `n ↦ n x`, which is the image of a
multiple of the unit of `a`.

## Main results

* `Subfactor.exists_eq_smul_one_of_full_of_finrank_unit_hom`: the algebraic form, for a
  subalgebra `N` of a complex algebra `M`.
* `Subfactor.isIrreducible_of_carriesAlgebra`: the inclusion `N ≤ R` of von Neumann algebras is
  irreducible.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w v₁ u₁ u

namespace Subfactor

section Algebraic

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}
  {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  (a : D) [MonObj a] (Φ : D ⥤ BimodCatB ℂ N) [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ] [Φ.Full]

/-- Let a full linear monoidal functor `Φ` to the bimodules over a subalgebra `N` of `M` carry an
algebra object `a` to the bimodule `M` and its unit to the inclusion of `N`. If the morphisms
`𝟙 ⟶ a` form a line, every element of `M` that commutes with `N` is a scalar. No faithfulness
of `Φ` is needed. -/
theorem exists_eq_smul_one_of_full_of_finrank_unit_hom
    (e : Φ.obj a ≅ inclusionBimodule N)
    (he : Functor.LaxMonoidal.ε Φ ≫ Φ.map (MonObj.one : 𝟙_ D ⟶ a) ≫ e.hom =
      inclusionBimodule.unit N)
    (ha : Module.finrank ℂ (𝟙_ D ⟶ a) = 1) (x : M) (hx : ∀ n ∈ N, n * x = x * n) :
    ∃ c : ℂ, x = c • (1 : M) := by
  -- the morphism `𝟙 ⟶ Φ a` defined by `x` is the image of a morphism `g : 𝟙 ⟶ a`
  obtain ⟨g, hg⟩ := Φ.map_surjective
    (inv (Functor.LaxMonoidal.ε Φ) ≫ inclusionBimodule.unitMul x hx ≫ e.inv)
  have hfx : inclusionBimodule.unitMul x hx = Functor.LaxMonoidal.ε Φ ≫ Φ.map g ≫ e.hom := by
    rw [hg]; simp
  -- evaluation at the unit of `N`
  have h1 : (inclusionBimodule.unitMul x hx).hom (regularBimod.equiv ℂ N 1) =
      inclusionBimodule.equiv N x := by
    rw [inclusionBimodule.unitMul_apply, OneMemClass.coe_one, one_mul]
  by_cases h0 : (MonObj.one : 𝟙_ D ⟶ a) = 0
  · -- degenerate case: the unit of `a` vanishes, so `1 = 0` in `M`
    have hu : inclusionBimodule.unit N = 0 := by rw [← he, h0]; simp
    have h10 : (1 : M) = 0 := by
      have := inclusionBimodule.unit_apply N 1
      rw [hu] at this
      exact (inclusionBimodule.equiv N).map_eq_zero_iff.1 this.symm
    exact ⟨0, by rw [zero_smul, ← mul_one x, h10, mul_zero]⟩
  · obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h0).1 ha g
    refine ⟨c, ?_⟩
    have hfx' : inclusionBimodule.unitMul x hx = c • inclusionBimodule.unit N := by
      rw [hfx, ← hc, ← he, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
    have h2 : (c • inclusionBimodule.unit N).hom (regularBimod.equiv ℂ N 1) =
        inclusionBimodule.equiv N (c • (1 : M)) := by
      rw [← inclusionBimodule.base_smul_equiv]
      rfl
    rw [hfx', h2] at h1
    exact ((inclusionBimodule.equiv N).injective h1).symm

end Algebraic

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  (a : D) [MonObj a]
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N R : VonNeumannAlgebra H)
  (Φ : D ⥤ BimodCatB ℂ (Subalgebra.comap R.toSubalgebra.val N.toSubalgebra))
  [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ] [Φ.Full]

/-- The relative commutant `N' ∩ R` is trivial when a full linear monoidal functor to the
bimodules over `N` carries an algebra object `a` with a one-dimensional space of morphisms
`𝟙 ⟶ a` to the algebra `R`. -/
theorem isIrreducible_of_carriesAlgebra (hNR : N ≤ R)
    (hΦ : CarriesAlgebra a N R Φ) (ha : Module.finrank ℂ (𝟙_ D ⟶ a) = 1) :
    IsIrreducible N R := by
  refine ⟨hNR, fun x hxR hxN => ?_⟩
  obtain ⟨e, he, -⟩ := hΦ
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_full_of_finrank_unit_hom a Φ e he ha (⟨x, hxR⟩ : R)
    (fun n hn => Subtype.ext (VonNeumannAlgebra.mem_commutant_iff.1 hxN _ hn))
  exact ⟨c, congrArg Subtype.val hc⟩

end Subfactor
