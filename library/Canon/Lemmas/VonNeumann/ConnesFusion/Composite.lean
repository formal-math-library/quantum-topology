/-
Composites in the bicategory of bimodules.
-/
import Canon.Analysis.VonNeumannAlgebra.Subfactor.Bimodule.Bicategory
import Canon.Lemmas.FurtherNotions.VonNeumann.BimoduleMaps
import Canon.Lemmas.VonNeumann.ConnesFusion.ChangeStandard
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Composites in the bicategory of bimodules

A bimodule isomorphic to a Connes fusion is a Connes fusion of the same two bimodules, along every
standard form of the middle algebra. So the composites in the bicategory of bimodules are the Connes
fusions.

## Main results

* `VonNeumannAlgebra.RelativeTensorProduct.exists_toBimodule_eq_iff`: the bimodules that are Connes
  fusions of two given ones.
* `BimoduleBicategory.nonempty_iso_comp_iff`: the composites in the bicategory.
* `BimoduleBicategory.nonempty_equivalence_standardForm`: objects with one algebra are equivalent.
-/

universe u

open CategoryTheory VonNeumannAlgebra

namespace VonNeumannAlgebra.RelativeTensorProduct

variable {H K L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}
  {S : StandardForm N} {X : Bimodule M N} {Y : Bimodule N P}

/-- **A bimodule is a Connes fusion exactly if it is isomorphic to one**, along any standard
form. -/
theorem exists_toBimodule_eq_iff (F : RelativeTensorProduct S X Y) (T : StandardForm N)
    {Z : Bimodule M P} :
    (∃ G : RelativeTensorProduct T X Y, G.toBimodule = Z) ↔ Nonempty (Z ≅ F.toBimodule) := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨G, rfl⟩
    obtain ⟨e, hl, hr⟩ := G.exists_unitary_change F
    exact ⟨Bimodule.isoOfUnitary e hl hr⟩
  · obtain ⟨G⟩ := T.nonempty_relativeTensorProduct X Y
    obtain ⟨e, hl, hr⟩ := F.exists_unitary_change G
    obtain ⟨U, hl', hr'⟩ := FurtherNotions.BimoduleMaps.nonempty_iso_iff.1 h
    let W : G.toBimodule.space ≃ₗᵢ[ℂ] Z.space := (U.trans e).symm
    have hW : ∀ w, W (e (U w)) = w := (U.trans e).symm_apply_apply
    refine ⟨{
      toBimodule := Z
      tmul := fun ξ η => W (G.tmul ξ η)
      inner_tmul := fun ξ ξ' η η' => (W.inner_map_map _ _).trans (G.inner_tmul ξ ξ' η η')
      dense_span := ?_
      left_tmul := fun x ξ ξ' η h => ?_
      tmul_right := fun z ξ η => ?_ }, rfl⟩
    · refine (W.surjective.denseRange.dense_image W.continuous G.dense_span).mono ?_
      rintro _ ⟨v, hv, rfl⟩
      refine Submodule.span_induction (fun v hv => ?_) ?_ (fun v w _ _ hv hw => ?_)
        (fun c v _ hv => ?_) hv
      · obtain ⟨p, rfl⟩ := hv
        exact Submodule.subset_span ⟨p, rfl⟩
      · rw [map_zero]
        exact Submodule.zero_mem _
      · rw [map_add]
        exact Submodule.add_mem _ hv hw
      · rw [map_smul]
        exact Submodule.smul_mem _ c hv
    · rw [← G.left_tmul x ξ ξ' η h]
      obtain ⟨w, hw⟩ := (U.trans e).surjective (G.tmul ξ η)
      rw [← hw]
      show Z.left x (W (e (U w))) = W (G.toBimodule.left x (e (U w)))
      rw [hW, ← hl, ← hl', hW]
    · rw [← G.tmul_right z ξ η]
      obtain ⟨w, hw⟩ := (U.trans e).surjective (G.tmul ξ η)
      rw [← hw]
      show (Z.right z).unop (W (e (U w))) = W ((G.toBimodule.right z).unop (e (U w)))
      rw [hW, ← hr, ← hr', hW]

end VonNeumannAlgebra.RelativeTensorProduct

/-- **The composites in the bicategory of bimodules are the Connes fusions**: a bimodule `Z` is
isomorphic to `X ≫ Y` exactly if it is a Connes fusion of `X` and `Y` along `S`, for every standard
form `S` of the middle algebra. -/
theorem BimoduleBicategory.nonempty_iso_comp_iff {P Q R : BimoduleBicategory.Obj.{u}} (X : P ⟶ Q)
    (Y : Q ⟶ R) (Z : P ⟶ R) (S : StandardForm Q.alg) :
    Nonempty (Z ≅ X ≫ Y) ↔
      ∃ F : RelativeTensorProduct S (X : Bimodule P.alg Q.alg) (Y : Bimodule Q.alg R.alg),
        F.toBimodule = Z :=
  ((BimoduleBicategory.fusion X Y).exists_toBimodule_eq_iff S).symm

/-- **The standard form of an object does not matter**: two objects of the bicategory of bimodules
with the same von Neumann algebra are equivalent. -/
theorem BimoduleBicategory.nonempty_equivalence_standardForm {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} (S T : StandardForm M) :
    Nonempty (Bicategory.Equivalence (BimoduleBicategory.of S) (BimoduleBicategory.of T)) :=
  ⟨.mkOfAdjointifyCounit (f := S.toBimodule) (g := T.toBimodule)
    (rightUnitor (P := of S) (Q := of T) S.toBimodule).symm
    (rightUnitor (P := of T) (Q := of S) T.toBimodule)⟩
