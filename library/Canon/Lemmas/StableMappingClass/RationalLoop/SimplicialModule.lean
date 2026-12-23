import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.Data.Rat.Defs

/-!
# Homology of simplicial rational vector spaces

Short exact sequences, linearity, tensor products of simplicial homotopies and the vanishing of
the homology of contractible simplicial rational vector spaces.

## Main definitions

* `StableMappingClass.RationalLoop.SMod`, `StableMappingClass.RationalLoop.homol`: simplicial vector
  spaces and their homology.
* `StableMappingClass.RationalLoop.SES`: short exact sequences, with the connecting map.

## Main results

* `StableMappingClass.RationalLoop.homolMap_eq_of_homotopy`: homotopy invariance.
* `StableMappingClass.RationalLoop.SES.δ_natural`: naturality of the connecting map.
-/

open CategoryTheory Limits AlgebraicTopology Opposite Simplicial MonoidalCategory

noncomputable section

namespace StableMappingClass.RationalLoop

/-- Simplicial rational vector spaces. -/
abbrev SMod := SimplicialObject (ModuleCat.{0} ℚ)

/-- The chains of a simplicial rational vector space. -/
abbrev chains (M : SMod) : ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  (alternatingFaceMapComplex _).obj M

/-- The homology of a simplicial rational vector space. -/
abbrev homol (M : SMod) (n : ℕ) : ModuleCat.{0} ℚ := (chains M).homology n

/-- The linear map on homology of a map of simplicial rational vector spaces. -/
def homolMap {M N : SMod} (f : M ⟶ N) (n : ℕ) : homol M n →ₗ[ℚ] homol N n :=
  (HomologicalComplex.homologyMap ((alternatingFaceMapComplex _).map f) n).hom

/-- Homology takes composites to composites. -/
theorem homolMap_comp {M N P : SMod} (f : M ⟶ N) (g : N ⟶ P) (n : ℕ) :
    homolMap (f ≫ g) n = homolMap g n ∘ₗ homolMap f n := by
  simp [homolMap, HomologicalComplex.homologyMap_comp]

/-- Homology takes identities to identities. -/
theorem homolMap_id (M : SMod) (n : ℕ) : homolMap (𝟙 M) n = LinearMap.id := by
  simp [homolMap]

/-- Homology is additive on maps. -/
theorem homolMap_add {M N : SMod} (f g : M ⟶ N) (n : ℕ) :
    homolMap (f + g) n = homolMap f n + homolMap g n := by
  rw [homolMap, show (alternatingFaceMapComplex _).map (f + g) =
    (alternatingFaceMapComplex _).map f + (alternatingFaceMapComplex _).map g by
      ext k : 1; rfl, HomologicalComplex.homologyMap_add]
  rfl

/-- The zero map induces zero. -/
theorem homolMap_zero {M N : SMod} (n : ℕ) : homolMap (0 : M ⟶ N) n = 0 := by
  rw [homolMap, show (alternatingFaceMapComplex _).map (0 : M ⟶ N) = 0 by ext k : 1; rfl,
    HomologicalComplex.homologyMap_zero]
  rfl

/-- Homotopic maps induce the same map on homology. -/
theorem homolMap_eq_of_homotopy {M N : SMod} {f g : M ⟶ N} (h : SimplicialObject.Homotopy f g)
    (n : ℕ) : homolMap f n = homolMap g n :=
  congrArg ModuleCat.Hom.hom (h.toChainHomotopy.homologyMap_eq n)

/-- A short exact sequence of simplicial rational vector spaces, degree by degree. -/
structure SES where
  /-- The sub-object. -/
  sub : SMod
  /-- The middle object. -/
  mid : SMod
  /-- The quotient. -/
  quo : SMod
  /-- The inclusion. -/
  incl : sub ⟶ mid
  /-- The projection. -/
  proj : mid ⟶ quo
  incl_injective (n : ℕ) : Function.Injective (incl.app (op ⦋n⦌))
  proj_surjective (n : ℕ) : Function.Surjective (proj.app (op ⦋n⦌))
  comp_eq_zero : incl ≫ proj = 0
  exists_of_proj_eq_zero (n : ℕ) (x : mid.obj (op ⦋n⦌)) :
    proj.app (op ⦋n⦌) x = 0 → ∃ a, incl.app (op ⦋n⦌) a = x

namespace SES

variable (S : SES)

/-- The short complex of chains. -/
def complexes : ShortComplex (ChainComplex (ModuleCat.{0} ℚ) ℕ) :=
  ShortComplex.mk ((alternatingFaceMapComplex _).map S.incl)
    ((alternatingFaceMapComplex _).map S.proj) (by
      rw [← Functor.map_comp, S.comp_eq_zero]
      ext k : 1
      rfl)

/-- The complexes of chains of a short exact sequence are a short exact sequence. -/
theorem shortExact : S.complexes.ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  have hm : Mono (S.incl.app (op ⦋n⦌)) := (ModuleCat.mono_iff_injective _).2 (S.incl_injective n)
  have he : Epi (S.proj.app (op ⦋n⦌)) := (ModuleCat.epi_iff_surjective _).2 (S.proj_surjective n)
  exact { exact := (ShortComplex.moduleCat_exact_iff _).2 (S.exists_of_proj_eq_zero n)
          mono_f := hm
          epi_g := he }

/-- The connecting map. -/
def δ (n : ℕ) : homol S.quo (n + 1) →ₗ[ℚ] homol S.sub n :=
  (S.shortExact.δ (n + 1) n rfl).hom

/-- Exactness at the middle. -/
theorem exists_incl_eq {n : ℕ} (x : homol S.mid n) (h : homolMap S.proj n x = 0) :
    ∃ a, homolMap S.incl n a = x :=
  (ShortComplex.moduleCat_exact_iff _).1 (S.shortExact.homology_exact₂ n) x h

/-- Exactness at the quotient. -/
theorem exists_proj_eq {n : ℕ} (x : homol S.quo (n + 1)) (h : S.δ n x = 0) :
    ∃ b, homolMap S.proj (n + 1) b = x :=
  (ShortComplex.moduleCat_exact_iff _).1 (S.shortExact.homology_exact₃ (n + 1) n rfl) x h

/-- Exactness at the sub-object. -/
theorem exists_δ_eq {n : ℕ} (x : homol S.sub n) (h : homolMap S.incl n x = 0) :
    ∃ c, S.δ n c = x :=
  (ShortComplex.moduleCat_exact_iff _).1 (S.shortExact.homology_exact₁ (n + 1) n rfl) x h

/-- The projection kills the image of the inclusion. -/
theorem proj_incl (n : ℕ) (x : homol S.sub n) :
    homolMap S.proj n (homolMap S.incl n x) = 0 := by
  rw [← LinearMap.comp_apply, ← homolMap_comp, S.comp_eq_zero, homolMap_zero]
  rfl

/-- In degree `0` the projection is onto. -/
theorem proj_zero_surjective : Function.Surjective (homolMap S.proj 0) :=
  have : Epi (((alternatingFaceMapComplex _).map S.proj).f 0) :=
    (ModuleCat.epi_iff_surjective _).2 (S.proj_surjective 0)
  (ModuleCat.epi_iff_surjective _).1
    (HomologicalComplex.epi_homologyMap_of_epi_of_not_rel ((alternatingFaceMapComplex _).map S.proj)
      0 (fun j h => by simp at h))

/-- A map of short exact sequences. -/
structure Hom (S T : SES) where
  /-- On the sub-objects. -/
  sub : S.sub ⟶ T.sub
  /-- On the middle objects. -/
  mid : S.mid ⟶ T.mid
  /-- On the quotients. -/
  quo : S.quo ⟶ T.quo
  comm_incl : sub ≫ T.incl = S.incl ≫ mid
  comm_proj : mid ≫ T.proj = S.proj ≫ quo

/-- The connecting map is natural. -/
theorem δ_natural {S T : SES} (φ : Hom S T) (n : ℕ) (x : homol S.quo (n + 1)) :
    T.δ n (homolMap φ.quo (n + 1) x) = homolMap φ.sub n (S.δ n x) := by
  let Φ : S.complexes ⟶ T.complexes :=
    { τ₁ := (alternatingFaceMapComplex _).map φ.sub
      τ₂ := (alternatingFaceMapComplex _).map φ.mid
      τ₃ := (alternatingFaceMapComplex _).map φ.quo
      comm₁₂ := by
        simp only [complexes]
        rw [← Functor.map_comp, ← Functor.map_comp, φ.comm_incl]
      comm₂₃ := by
        simp only [complexes]
        rw [← Functor.map_comp, ← Functor.map_comp, φ.comm_proj] }
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (HomologicalComplex.HomologySequence.δ_naturality Φ S.shortExact T.shortExact
      (n + 1) n rfl)) x).symm

end SES

/-- Homotopic maps stay homotopic after tensoring with a fixed map, degree by degree. -/
def homotopyTensor {M N T U : SMod} {f g : M ⟶ N} (h : SimplicialObject.Homotopy f g)
    (u : T ⟶ U) : SimplicialObject.Homotopy (f ⊗ₘ u) (g ⊗ₘ u) where
  h {n} i := h.h i ⊗ₘ (T.σ i ≫ u.app _)
  h_zero_comp_δ_zero n := by
    have e := (SimplicialObject.Homotopy.refl u).h_zero_comp_δ_zero n
    simp only [SimplicialObject.Homotopy.refl_h] at e
    exact (tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ tensorHom (h.h_zero_comp_δ_zero n) e)
  h_last_comp_δ_last n := by
    have e := (SimplicialObject.Homotopy.refl u).h_last_comp_δ_last n
    simp only [SimplicialObject.Homotopy.refl_h] at e
    exact (tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ tensorHom (h.h_last_comp_δ_last n) e)
  h_succ_comp_δ_castSucc_of_lt i j hij := by
    have e := (SimplicialObject.Homotopy.refl u).h_succ_comp_δ_castSucc_of_lt i j hij
    simp only [SimplicialObject.Homotopy.refl_h] at e
    exact (tensorHom_comp_tensorHom _ _ _ _).trans
      ((congrArg₂ tensorHom (h.h_succ_comp_δ_castSucc_of_lt i j hij) e).trans
        (tensorHom_comp_tensorHom _ _ _ _).symm)
  h_succ_comp_δ_castSucc_succ j := by
    have e := (SimplicialObject.Homotopy.refl u).h_succ_comp_δ_castSucc_succ j
    simp only [SimplicialObject.Homotopy.refl_h] at e
    exact (tensorHom_comp_tensorHom _ _ _ _).trans
      ((congrArg₂ tensorHom (h.h_succ_comp_δ_castSucc_succ j) e).trans
        (tensorHom_comp_tensorHom _ _ _ _).symm)
  h_castSucc_comp_δ_succ_of_lt i j hij := by
    have e := (SimplicialObject.Homotopy.refl u).h_castSucc_comp_δ_succ_of_lt i j hij
    simp only [SimplicialObject.Homotopy.refl_h] at e
    exact (tensorHom_comp_tensorHom _ _ _ _).trans
      ((congrArg₂ tensorHom (h.h_castSucc_comp_δ_succ_of_lt i j hij) e).trans
        (tensorHom_comp_tensorHom _ _ _ _).symm)
  h_comp_σ_castSucc_of_le i j hij := by
    have e := (SimplicialObject.Homotopy.refl u).h_comp_σ_castSucc_of_le i j hij
    simp only [SimplicialObject.Homotopy.refl_h] at e
    exact (tensorHom_comp_tensorHom _ _ _ _).trans
      ((congrArg₂ tensorHom (h.h_comp_σ_castSucc_of_le i j hij) e).trans
        (tensorHom_comp_tensorHom _ _ _ _).symm)
  h_comp_σ_succ_of_lt i j hij := by
    have e := (SimplicialObject.Homotopy.refl u).h_comp_σ_succ_of_lt i j hij
    simp only [SimplicialObject.Homotopy.refl_h] at e
    exact (tensorHom_comp_tensorHom _ _ _ _).trans
      ((congrArg₂ tensorHom (h.h_comp_σ_succ_of_lt i j hij) e).trans
        (tensorHom_comp_tensorHom _ _ _ _).symm)

end StableMappingClass.RationalLoop
