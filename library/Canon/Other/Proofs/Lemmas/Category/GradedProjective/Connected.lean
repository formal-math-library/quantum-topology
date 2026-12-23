import Canon.Other.Proofs.Lemmas.Category.GradedProjective
import Canon.Other.Proofs.Lemmas.Category.GradedProjective.TensorK0
import Mathlib.CategoryTheory.Conj

/-!
# Projective modules of connected and of tensored graded algebras

Over a connected graded algebra, one whose part of degree zero consists of scalars, every
indecomposable projective is a shift of the free module and so is absolutely local. Absolute
locality of all indecomposables passes to tensor products.

## Main statements

* `Canon.GradedProjective.isAbsolutelyLocal_of_scalars`: the connected case.
* `Canon.GradedProjective.isAbsolutelyLocal_tensor`: the case of a tensor product.
-/

noncomputable section

namespace Canon.GradedProjective

open CategoryTheory TensorProduct

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [SetLike.GradedMonoid 𝒜]

/-- Absolute locality passes along isomorphisms. -/
lemma IsAbsolutelyLocal.of_iso {X Y : GradedProjective 𝒜} (hX : IsAbsolutelyLocal X) (e : X ≅ Y) :
    IsAbsolutelyLocal Y := by
  refine ⟨fun h => hX.1 ?_, fun f => ?_⟩
  · rw [← e.hom_inv_id, ← Category.comp_id e.hom, h, Limits.comp_zero, Limits.zero_comp]
  obtain ⟨c, hc⟩ := hX.2 (e.symm.conj f)
  refine ⟨c, ?_⟩
  have h := hc.map e.conj
  rwa [show e.conj (e.symm.conj f - algebraMap k (End X) c) = f - algebraMap k (End Y) c by
    simp only [Algebra.algebraMap_eq_smul_one, Iso.conj_apply, Iso.symm_hom, Iso.symm_inv]
    show e.inv ≫ (e.hom ≫ End.asHom f ≫ e.inv - c • 𝟙 X) ≫ e.hom = End.asHom f - c • 𝟙 Y
    simp [Preadditive.comp_sub, Preadditive.sub_comp]] at h

variable (h0 : ∀ a ∈ 𝒜 0, ∃ c : k, c • (1 : A) = a) [Nontrivial A]

include h0 in
/-- A free module of rank one is absolutely local if the part of degree zero is the scalars. -/
lemma isAbsolutelyLocal_free (a : ℤ) : IsAbsolutelyLocal (free (𝒜 := 𝒜) a) := by
  refine ⟨fun h => one_ne_zero (α := A) (congrFun (congrFun (congrArg matrix h) ()) ()),
    fun f => ?_⟩
  obtain ⟨c, hc⟩ := h0 (matrix f () ()) (by
    have := matrix_mem f () ()
    rwa [sub_self] at this)
  refine ⟨c, 1, ?_⟩
  rw [pow_one, sub_eq_zero, Algebra.algebraMap_eq_smul_one]
  exact hom_ext (Matrix.ext fun _ _ => hc.symm)

include h0 in
/-- Over such an algebra every module with local endomorphism ring is free of rank one. -/
theorem exists_iso_free_of_scalars (Z : GradedProjective 𝒜) (hZ : IsLocalRing (End Z)) :
    ∃ a, Nonempty (free (𝒜 := 𝒜) a ≅ Z) := by
  classical
  let f : ∀ j : Z.index, Z ⟶ free (Z.deg j) := fun j =>
    homMk (Matrix.of fun r _ => Z.idem r j) (fun r _ => Z.idem_mem r j)
      (Matrix.ext fun r p => (Matrix.mul_apply).trans
        ((Matrix.mul_apply (M := Z.idem) (N := Z.idem)).symm.trans
          (congrFun (congrFun Z.idem_mul_idem r) j)))
      (Matrix.ext fun r _ => by
        show ∑ _q : Unit, Z.idem r j * (1 : A) = Z.idem r j
        simp)
  let g : ∀ j : Z.index, free (Z.deg j) ⟶ Z := fun j =>
    homMk (Matrix.of fun _ s => Z.idem j s) (fun _ s => Z.idem_mem j s)
      (Matrix.ext fun _ s => by
        show ∑ _q : Unit, (1 : A) * Z.idem j s = Z.idem j s
        simp)
      (Matrix.ext fun p s => (Matrix.mul_apply).trans
        ((Matrix.mul_apply (M := Z.idem) (N := Z.idem)).symm.trans
          (congrFun (congrFun Z.idem_mul_idem j) s)))
  have hsum : ∑ j, f j ≫ g j = 𝟙 Z := hom_ext <| Matrix.ext fun r s => by
    rw [show matrix (∑ j, f j ≫ g j) = ∑ j, matrix (f j ≫ g j) from map_sum (matrixHom Z Z) _ _,
      Matrix.sum_apply, matrix_id]
    conv_rhs => rw [← Z.idem_mul_idem, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    show ∑ _p : Unit, Z.idem r j * Z.idem j s = _
    simp
  obtain ⟨j, -, hj⟩ := exists_isUnit_of_sum_eq_id Finset.univ f g hsum
  have := (isAbsolutelyLocal_free h0 (Z.deg j)).isLocalRing
  obtain ⟨e⟩ := nonempty_iso_of_retract (inv (f j ≫ g j) ≫ f j) (g j)
    (by rw [Category.assoc, IsIso.inv_hom_id]) (one_ne_zero (α := End Z))
  exact ⟨Z.deg j, ⟨e.symm⟩⟩

include h0 in
/-- Over such an algebra every module with local endomorphism ring is absolutely local. -/
theorem isAbsolutelyLocal_of_scalars (Z : GradedProjective 𝒜) (hZ : IsLocalRing (End Z)) :
    IsAbsolutelyLocal Z :=
  let ⟨a, ⟨e⟩⟩ := exists_iso_free_of_scalars h0 Z hZ
  (isAbsolutelyLocal_free h0 a).of_iso e

end Canon.GradedProjective

namespace Canon.GradedProjective

open CategoryTheory TensorProduct

variable {k A B : Type*} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
  [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ]

/-- If all indecomposables over two algebras are absolutely local, so are those over their tensor
product. -/
theorem isAbsolutelyLocal_tensor (hfA : ∀ n, (𝒜 n).FG) (hbA : ∃ b, ∀ n < b, 𝒜 n = ⊥)
    (hfB : ∀ n, (ℬ n).FG) (hbB : ∃ b, ∀ n < b, ℬ n = ⊥)
    (hA : ∀ X : GradedProjective 𝒜, IsLocalRing (End X) → IsAbsolutelyLocal X)
    (hB : ∀ Y : GradedProjective ℬ, IsLocalRing (End Y) → IsAbsolutelyLocal Y)
    (Z : GradedProjective (tensorPiece 𝒜 ℬ)) (hZ : IsLocalRing (End Z)) : IsAbsolutelyLocal Z := by
  obtain ⟨X, Y, n, hX, hY, ⟨e⟩⟩ := exists_iso_boxObj hfA hbA hfB hbB hA hB Z hZ
  exact ((isAbsolutelyLocal_boxObj hfA hbA hbB (hA X hX) (hB Y hY)).shift n).of_iso e

end Canon.GradedProjective

end
