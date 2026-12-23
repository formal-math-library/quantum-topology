/-
Deformation retractions from quasi-isomorphic inclusions of simplicial sets.
-/
import Canon.Lemmas.StatementNotions.ChainPairing.SimplexPairing
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-!
# Deformation retractions from quasi-isomorphic inclusions

Let `i : B ⟶ M` be a quasi-isomorphism of complexes in non-negative degrees that splits in each
degree, where the objects of `M` are projective.  Then `B` is a deformation retract of `M`: the
cokernel is an acyclic complex of projective objects, so it has a contraction.  The chains of an
inclusion of simplicial sets are of this kind.

## Main results

* `StatementNotions.DerivedInduction.exists_contraction_of_acyclic`: an acyclic complex of projective
  objects has a contraction.
* `StatementNotions.DerivedInduction.exists_retraction_of_projective`: the deformation retraction.
* `StatementNotions.DerivedInduction.exists_retraction_of_quasiIso`: the case of an inclusion of
  simplicial sets.
-/

open CategoryTheory Limits Simplicial ZeroObject

universe u

noncomputable section

namespace StatementNotions.DerivedInduction

open ChainPairing

section Abelian

variable {C : Type*} [Category* C] [Abelian C]

/-- An acyclic complex of projective objects in non-negative degrees has a contraction. -/
theorem exists_contraction_of_acyclic (Q : ChainComplex C ℕ) (hQ : Q.Acyclic)
    (h : ∀ n, Projective (Q.X n)) : Nonempty (Homotopy (𝟙 Q) 0) := by
  let P : ProjectiveResolution (0 : C) :=
    { complex := Q
      projective := h
      π := 0
      quasiIso := ⟨fun n => (quasiIsoAt_iff_exactAt _ n (hQ n)).2
        (ShortComplex.exact_of_isZero_X₂ _ ((HomologicalComplex.eval C _ n).map_isZero
          ((ChainComplex.single₀ C).map_isZero (isZero_zero C))))⟩ }
  exact ⟨ProjectiveResolution.liftHomotopyZero (P := P) (Q := P) (𝟙 Q) comp_zero⟩

/-- A quasi-isomorphism that splits in each degree is the inclusion of a deformation retract when
its target is a complex of projective objects in non-negative degrees. -/
theorem exists_retraction_of_projective {B M : ChainComplex C ℕ} (i : B ⟶ M) (hi : QuasiIso i)
    (p : ∀ n, M.X n ⟶ B.X n) (hp : ∀ n, i.f n ≫ p n = 𝟙 _) (hM : ∀ n, Projective (M.X n)) :
    ∃ r : M ⟶ B, i ≫ r = 𝟙 B ∧ Nonempty (Homotopy (r ≫ i) (𝟙 M)) := by
  have : ∀ n, Mono (i.f n) := fun n => mono_of_mono_fac (hp n)
  have : Mono i := HomologicalComplex.mono_of_mono_f i inferInstance
  let E : ShortComplex (ChainComplex C ℕ) := .mk i (cokernel.π i) (by simp)
  have hE : E.ShortExact := { exact := ShortComplex.exact_cokernel i }
  have hs (n : ℕ) : ∃ s : (cokernel i).X n ⟶ M.X n, s ≫ (cokernel.π i).f n = 𝟙 _ :=
    have h := hE.map_of_exact (HomologicalComplex.eval _ _ n)
    have σ := ShortComplex.Splitting.ofExactOfRetraction _ h.exact (p n) (hp n) h.epi_g
    ⟨σ.s, σ.s_g⟩
  choose s hs using hs
  obtain ⟨H⟩ := exists_contraction_of_acyclic (cokernel i) (hE.acyclic_X₃ hi) fun n =>
    (Retract.mk (s n) _ (hs n)).projective (p := hM n)
  have hH : 𝟙 (cokernel i) = Homotopy.nullHomotopicMap H.hom := by
    ext n : 1
    exact (H.comm n).trans (add_zero _)
  -- the contraction of the cokernel, moved to the target along the sections
  let T (a b : ℕ) : M.X a ⟶ M.X b := (cokernel.π i).f a ≫ H.hom a b ≫ s b
  have hiT : i ≫ Homotopy.nullHomotopicMap T = 0 := by
    have (a b : ℕ) : i.f a ≫ T a b = 0 := by
      rw [← Category.assoc, ← HomologicalComplex.comp_f, cokernel.condition,
        HomologicalComplex.zero_f_apply, zero_comp]
    rw [Homotopy.comp_nullHomotopicMap]
    simp only [this]
    ext n : 1
    exact (congrArg₂ (· + ·) (map_zero (dNext n)) (map_zero (prevD n))).trans (add_zero 0)
  have hTg : Homotopy.nullHomotopicMap T ≫ cokernel.π i = cokernel.π i := by
    rw [Homotopy.nullHomotopicMap_comp]
    simp only [T, Category.assoc, hs, Category.comp_id]
    rw [← Homotopy.comp_nullHomotopicMap, ← hH, Category.comp_id]
  have h0 : (𝟙 M - Homotopy.nullHomotopicMap T) ≫ E.g = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp]
    exact sub_eq_zero.2 hTg.symm
  have hr : hE.exact.lift _ h0 ≫ i = 𝟙 M - Homotopy.nullHomotopicMap T := hE.exact.lift_f _ _
  refine ⟨hE.exact.lift _ h0, ?_, ⟨.trans (.ofEq hr) (.symm (Homotopy.equivSubZero.symm
    (.trans (.ofEq (sub_sub_cancel _ _)) (Homotopy.nullHomotopy T fun a b h => ?_))))⟩⟩
  · rw [← cancel_mono i, Category.assoc, hr, Preadditive.comp_sub, hiT, sub_zero,
      Category.comp_id, Category.id_comp]
  · simp only [T, H.zero a b h, zero_comp, comp_zero]

end Abelian

open Classical in
/-- The chains of an inclusion of simplicial sets that is a quasi-isomorphism are a deformation
retract. -/
theorem exists_retraction_of_quasiIso {R : Type u} [CommRing R] {S T : SSet.{u}} (φ : S ⟶ T)
    (hφ : ∀ n, Function.Injective (φ.app n))
    (h : QuasiIso (SSet.chainComplexMap φ (ModuleCat.of R R))) :
    ∃ r : T.chainComplex (ModuleCat.of R R) ⟶ S.chainComplex (ModuleCat.of R R),
      SSet.chainComplexMap φ (ModuleCat.of R R) ≫ r = 𝟙 _ ∧
        Nonempty (Homotopy (r ≫ SSet.chainComplexMap φ (ModuleCat.of R R)) (𝟙 _)) := by
  -- the linear map that forgets the simplices outside of the subset
  let p (n : ℕ) (τ : T _⦋n⦌) : (S.chainComplex (ModuleCat.of R R)).X n :=
    if h : ∃ σ, φ.app _ σ = τ then simplexChain R h.choose else 0
  have hp (n : ℕ) (σ : S _⦋n⦌) : p n (φ.app _ σ) = simplexChain R σ := by
    have h : ∃ σ', φ.app _ σ' = φ.app _ σ := ⟨σ, rfl⟩
    rw [show p n (φ.app _ σ) = _ from dif_pos h, hφ _ h.choose_spec]
  refine exists_retraction_of_projective _ h (fun n => ModuleCat.ofHom (chainLift R (p n)))
    (fun n => ModuleCat.hom_ext (chain_ext R fun σ => ?_)) fun n => ?_
  · refine (congrArg (chainLift R (p n)) (chainComplexMap_simplexChain R φ σ)).trans ?_
    exact (chainLift_simplexChain R (p n) _).trans (hp n σ)
  · exact inferInstanceAs (Projective (∐ fun _ : T _⦋n⦌ => ModuleCat.of R R))

end StatementNotions.DerivedInduction

end
