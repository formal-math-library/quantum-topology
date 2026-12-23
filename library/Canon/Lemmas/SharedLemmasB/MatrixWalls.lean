/-
The lines at a single wall, and the matrices over a field.
-/
import Canon.Lemmas.SharedLemmasB.SurfaceAlgebras
import Canon.Lemmas.FurtherNotions.RTDefect.SourceLines
import Mathlib.LinearAlgebra.Matrix.Module

/-!
# Lines at a single wall

The cyclic multimodules over a single positive algebra are its modules.  In the category of
finite-dimensional vector spaces, with the algebra of `n × n` matrices, these are the spaces whose
dimension is a multiple of `n`.

## Main results

* `exists_multimodule_iff`: cyclic multimodules over one algebra.
* `nonempty_modObj_iff`: modules over an algebra of vector spaces.
* `nonempty_algHom_matrix_iff`: the spaces on which the matrices act.
-/

noncomputable section

namespace SharedLemmasB.MatrixWalls

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.RTDefect FurtherTheory.RTDefect
open scoped TensorProduct MonObj

universe u v w t

section Single

variable {k : Type u} [CommRing k] {B : LinearRibbonCat.{v, w} k} {L : Type t}
  {alg : L → Mon B.Obj}

/-- An action on an isomorphic object. -/
@[instance_reducible]
def modObjOfIso {A M N : B.Obj} [MonObj A] (e : M ≅ N) (m : ModObj A N) : ModObj A M where
  smul := A ◁ e.hom ≫ m.smul ≫ e.inv
  one_smul := by
    have h := m.one_smul
    change η[A] ▷ M ≫ A ◁ e.hom ≫ m.smul ≫ e.inv = (λ_ M).hom
    change η[A] ▷ N ≫ m.smul = (λ_ N).hom at h
    rw [← whisker_exchange_assoc, reassoc_of% h]
    simp
  mul_smul := by
    have h := m.mul_smul
    change μ[A] ▷ M ≫ A ◁ e.hom ≫ m.smul ≫ e.inv =
      (α_ A A M).hom ≫ A ◁ (A ◁ e.hom ≫ m.smul ≫ e.inv) ≫ A ◁ e.hom ≫ m.smul ≫ e.inv
    change μ[A] ▷ N ≫ m.smul = (α_ A A N).hom ≫ A ◁ m.smul ≫ m.smul at h
    rw [← whisker_exchange_assoc, reassoc_of% h]
    simp

/-- The cyclic multimodules over a single positive algebra are its modules. -/
theorem exists_multimodule_iff (a : L) (X : B.Obj) :
    (∃ M : CyclicMultimodule B alg ![(a, 1)], Nonempty (X ≅ M.obj)) ↔
      Nonempty (ModObj (alg a).X X) := by
  refine ⟨fun ⟨M, ⟨e⟩⟩ => ⟨modObjOfIso e (M.act 0 rfl)⟩, fun ⟨m⟩ => ?_⟩
  exact ⟨.ofActions one_ne_zero (fun _ h0 h1 => absurd h0 (by omega)) X
    (fun i _ h => h ▸ match i with
      | 0 => m)
    fun i j hij => absurd hij (by omega), ⟨Iso.refl X⟩⟩

end Single

section VectorSpaces

variable {K : Type u} [Field K]

attribute [local instance] SurfaceAlgebras.pivotal

/-- The modules over a Δ-separable symmetric Frobenius algebra in the category of
finite-dimensional vector spaces are the vector spaces on which it acts. -/
theorem nonempty_modObj_iff (A : DefectTQFT.SurfaceAlgebra K) (X : FGModuleCat.{u} K) :
    Nonempty (ModObj (SurfaceAlgebras.toCategory A).obj X) ↔
      Nonempty (A.carrier →ₐ[K] Module.End K X) := by
  refine ⟨fun ⟨m⟩ => ?_, fun ⟨φ⟩ => ?_⟩
  · let s : A.carrier ⊗[K] X →ₗ[K] X := m.smul.hom.hom
    refine ⟨AlgHom.ofLinearMap (TensorProduct.curry s) (LinearMap.ext fun x => ?_) fun a b =>
      LinearMap.ext fun x => ?_⟩
    · have h := LinearMap.congr_fun (congrArg (fun f : 𝟙_ (FGModuleCat K) ⊗ X ⟶ X => f.hom.hom)
        m.one_smul) ((1 : K) ⊗ₜ[K] x)
      exact (congrArg (fun a : A.carrier => s (a ⊗ₜ[K] x))
        (map_one (algebraMap K A.carrier)).symm).trans (h.trans (one_smul K x))
    · exact LinearMap.congr_fun (congrArg
        (fun f : (FGModuleCat.of K A.carrier ⊗ FGModuleCat.of K A.carrier) ⊗ X ⟶ X => f.hom.hom)
        m.mul_smul) ((a ⊗ₜ[K] b) ⊗ₜ[K] x)
  · refine ⟨{ smul := ObjectProperty.homMk (ModuleCat.ofHom (TensorProduct.lift φ.toLinearMap))
              one_smul := ?_
              mul_smul := ?_ }⟩
    · refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun c x => ?_))
      exact LinearMap.congr_fun (φ.commutes c) x
    · refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext_threefold
        fun a b x => ?_))
      exact LinearMap.congr_fun (φ.map_mul' a b) x

/-- The matrices of size `n` act on a finite-dimensional vector space exactly when `n` divides its
dimension. -/
theorem nonempty_algHom_matrix_iff {n : ℕ} (hn : n ≠ 0) (X : Type*) [AddCommGroup X] [Module K X]
    [Module.Finite K X] :
    Nonempty (Matrix (Fin n) (Fin n) K →ₐ[K] Module.End K X) ↔ n ∣ Module.finrank K X := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine ⟨fun ⟨φ⟩ => ?_, fun ⟨d, hd⟩ => ?_⟩
  · let e (i j : Fin (m + 1)) : Module.End K X := φ (Matrix.single i j 1)
    have he (i j l : Fin (m + 1)) (x : X) : e i j (e j l x) = e i l x := by
      rw [← Module.End.mul_apply, ← map_mul, Matrix.single_mul_single_same, one_mul]
    have he' (i j l r : Fin (m + 1)) (h : j ≠ l) (x : X) : e i j (e l r x) = 0 := by
      rw [← Module.End.mul_apply, ← map_mul, Matrix.single_mul_single_of_ne _ _ _ _ h, map_zero,
        LinearMap.zero_apply]
    have hs (x : X) : ∑ i, e i i x = x := by
      rw [← LinearMap.sum_apply, ← map_sum, Matrix.sum_single_one, map_one, Module.End.one_apply]
    let Y := LinearMap.range (e 0 0)
    let E : X ≃ₗ[K] (Fin (m + 1) → Y) :=
      { toFun x i := ⟨e 0 i x, e 0 i x, he 0 0 i x⟩
        map_add' x y := funext fun i => Subtype.ext (map_add _ x y)
        map_smul' c x := funext fun i => Subtype.ext (map_smul _ c x)
        invFun y := ∑ i, e i 0 (y i)
        left_inv x := by simp only [he, hs]
        right_inv y := by
          refine funext fun i => Subtype.ext ?_
          obtain ⟨z, hz⟩ := (y i).2
          change e 0 i (∑ j, e j 0 (y j)) = y i
          rw [map_sum, Finset.sum_eq_single i (fun j _ hj => he' _ _ _ _ hj.symm _) (by simp), he,
            ← hz, he] }
    rw [E.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    exact dvd_mul_right _ _
  · let E : X ≃ₗ[K] (Fin (m + 1) → Fin d → K) := LinearEquiv.ofFinrankEq _ _ (by
      rw [hd, Module.finrank_pi_fintype]
      simp)
    open Matrix.Module in
    exact ⟨(E.symm.conjAlgEquiv K).toAlgHom.comp (Algebra.lsmul K K (Fin (m + 1) → Fin d → K))⟩

end VectorSpaces

end SharedLemmasB.MatrixWalls

end
