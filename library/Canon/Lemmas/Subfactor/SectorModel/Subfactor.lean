import Canon.Lemmas.Subfactor.SectorModel.Algebra
import Canon.Lemmas.Subfactor.SectorModel.Factors
import Canon.Lemmas.Subfactor.SectorModel.Full
import Canon.Lemmas.Subfactor.SectorModel.Irreducible
import Canon.Lemmas.VonNeumann.TracialAF.Model

/-!
# The subfactor of an algebraic model

An algebraic model `S : Subfactor.SectorModel D a dim` of a linear monoidal category `D` with an
algebra object `a` gives, in the representation of its trace, von Neumann algebras `N ≤ R` and a
monoidal functor from `D` to the bimodules over `N` that carries `a` to the bimodule `R`.  This
file assembles the properties of this pair for a category `D` that need not be semisimple: if
the spaces of morphisms of `D` are finite-dimensional and the morphisms `𝟙 ⟶ a` form a space of
dimension at most `1`, then `N` and `R` are factors of type `II₁`, `R` is hyperfinite, the index
of `N` in `R` is `dim a`, and the functor is full and faithful.

## Main results

* `Subfactor.SectorModel.one_ne_zero`: the unit of the algebra object of a model is not zero.
* `Subfactor.SectorModel.bimFunctor_full`: the bimodule functor of a model is full when the
  spaces of morphisms are finite-dimensional and the trace is faithful.
* `Subfactor.SectorModel.exists_subfactor`: the subfactor of a model.
-/

universe w v₁ u₁ v v'

open CategoryTheory MonoidalCategory

namespace Subfactor

namespace SectorModel


variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  {a : D} [MonObj a] {dim : D → ℝ} (S : SectorModel.{v₁, u₁, v, v'} D a dim)

include S in
/-- The unit of the algebra object of an algebraic model is not zero: the unit of the large
algebra is a combination of the basis `q` with coefficients the entries of its image, and the
trace of the unit is `1`. -/
theorem one_ne_zero : (MonObj.one : 𝟙_ D ⟶ a) ≠ 0 := by
  intro h0
  have h1 := S.unit
  rw [h0, Functor.map_zero, Limits.comp_zero, Sect.zero_mat] at h1
  simp only [Matrix.zero_apply, map_zero, mul_zero, Finset.sum_const_zero] at h1
  have h2 := S.τ_one
  rw [← h1, map_zero] at h2
  exact zero_ne_one h2

include S in
/-- The morphisms from the unit to the algebra object of an algebraic model form a line, when
they form a space of dimension at most `1`. -/
theorem finrank_unit_hom_eq_one (hfin : ∀ c d : D, Module.Finite ℂ (c ⟶ d))
    (ha : Module.finrank ℂ (𝟙_ D ⟶ a) ≤ 1) : Module.finrank ℂ (𝟙_ D ⟶ a) = 1 := by
  have := hfin (𝟙_ D) a
  have h1 : 0 < Module.finrank ℂ (𝟙_ D ⟶ a) :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨MonObj.one, S.one_ne_zero⟩
  omega

variable {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (T : TracialData K) (π : S.R₀ ≃⋆ₐ[ℂ] T.alg)

/-- The bimodule functor of an algebraic model is full, when the spaces of morphisms of the
category are finite-dimensional and the trace of the data is faithful: every map of bimodules
over `N` between the bimodules of two objects comes from a morphism.  No semisimplicity is
asked. -/
theorem bimFunctor_full (hfin : ∀ c d : D, Module.Finite ℂ (c ⟶ d))
    (hπ : ∀ x, T.tr (π x) = S.τ x) (hfaith : ∀ x : T.alg, T.tr (star x * x) = 0 → x = 0) :
    (S.bimFunctor T π hπ).Full :=
  have : (S.extension T π hπ).functor.Full :=
    S.extension_functor_full T π hfin hπ hfaith (S.extension T π hπ)
      { toFun := fun y => ((y : (T.subAlg ⊤).toSubalgebra) : T.Space →L[ℂ] T.Space)
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
      (fun _ _ h => Subtype.ext (Subtype.ext h)) (fun y => y.2) (fun _ => rfl)
  Functor.Full.comp _ _

include S in
/-- **The subfactor of an algebraic model.**  For a sector model `S` of a linear monoidal
category `D` with finite-dimensional spaces of morphisms (no semisimplicity is asked) in which
the space of morphisms from the unit to the algebra object `a` has dimension at most `1` (it is
then a line, the unit of `a` being not zero), there are von Neumann algebras `N ≤ R` on a
Hilbert space, both factors of type `II₁`, `R` hyperfinite, of index `dim a`, and a linear
monoidal full faithful functor from `D` to the bimodules over `N` that carries `a` to the
bimodule `R`. -/
theorem exists_subfactor (hfin : ∀ c d : D, Module.Finite ℂ (c ⟶ d))
    (ha : Module.finrank ℂ (𝟙_ D ⟶ a) ≤ 1) :
    ∃ (H : Type w) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N R : VonNeumannAlgebra H),
      N ≤ R ∧ N.IsIIOneFactor ∧ R.IsIIOneFactor ∧ R.IsHyperfiniteB ∧
        VonNeumannAlgebra.jonesIndex N R = ENNReal.ofReal (dim a) ∧
        ∃ (Φ : D ⥤ BimodCatB ℂ ↥(Subalgebra.comap R.toSubalgebra.val N.toSubalgebra))
          (_ : Φ.Monoidal) (_ : Φ.Additive) (_ : Φ.Linear ℂ) (_ : Φ.Full) (_ : Φ.Faithful),
          Nonempty (Φ.obj a ≅
            inclusionBimodule (Subalgebra.comap R.toSubalgebra.val N.toSubalgebra)) := by
  obtain ⟨K, _, _, _, T, π, hπ, hfaith⟩ := TracialData.exists_of_af.{v', w} (L := S.R₀) S.Rl
    S.Rl_mono S.Rl_finite S.Rl_exhaust S.τ S.τ_one S.τ_comm S.τ_star
    (fun x => Complex.nonneg_iff.mpr ⟨(S.τ_nonneg x).1, (S.τ_nonneg x).2.symm⟩) S.τ_faithful
    S.gens S.adjoin_gens S.gens_idem
  have hNR := S.vnN_le_vnR T π
  have hfull := S.bimFunctor_full T π hfin hπ hfaith
  have hfaithful := S.bimFunctor_faithful T π hπ hfaith
  have hΦ := S.carriesAlgebra_bimFunctor T π hπ
  have hirr := isIrreducible_of_carriesAlgebra a (S.vnN T π) (T.subAlg ⊤)
    (S.bimFunctor T π hπ) hNR hΦ (S.finrank_unit_hom_eq_one hfin ha)
  obtain ⟨e, -, -⟩ := hΦ
  exact ⟨T.Space, inferInstance, inferInstance, inferInstance, S.vnN T π, T.subAlg ⊤, hNR,
    S.isIIOneFactor_vnN T π hπ hfaith, S.isIIOneFactor_vnR T π hfaith hirr.2,
    S.isHyperfiniteB_vnR T π, S.jonesIndex_vnN_vnR T π hπ hfaith, S.bimFunctor T π hπ,
    inferInstance, inferInstance, inferInstance, hfull, hfaithful, ⟨e⟩⟩

end SectorModel

end Subfactor
