import Canon.ClassicalLanglands.ConnectionModuli
import Canon.Lemmas.ClassicalLanglands.Connection.TensorFamily
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.Biextension

/-!
# The map forgetting the connection is a homomorphism

For an abelian variety with dual `B` and a family of line bundles with connection over a group `S`
whose law is the tensor product, a map `S ⟶ B` forgetting the connection takes the sum of two
points to the sum of their images: both give the tensor product of the two bundles, and a point of
the dual is determined by its bundle.

## Main statements

* `ClassicalLanglands.ConnectionLineBundle.IsForgetfulMap.isMonHom`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
  DerivedGeometry

variable {k : Type u} [Field k] {A S B : Over (Spec (CommRingCat.of k))}
  [GrpObj A] [IsAbelianVariety A] {Pd : RigidifiedLineBundle η[A] B}

namespace SatakeTheory.RankOne.ClassicalLanglands.ConnectionLineBundle

open SatakeTheory.RankOne _root_.ClassicalLanglands

variable [GrpObj S] [GrpObj B] {P : ConnectionLineBundle A S} {π : S ⟶ B}

/-- The forgetful map takes the sum of two points to the sum of their images. -/
theorem IsForgetfulMap.mul_comp (hπ : P.IsForgetfulMap Pd π) (hP : P.IsTensorLaw)
    (hd : IsDualAbelianVariety A B Pd) (ht : Pd.IsTensorLaw)
    {T : Over (Spec (CommRingCat.of k))} (a b : T ⟶ S) :
    (a * b) ≫ π = (a ≫ π) * (b ≫ π) := by
  obtain ⟨L₁, L₂, L, h₁, h₂, h, hten⟩ := hP T a b
  obtain ⟨e₁⟩ := hπ T a L₁ h₁
  obtain ⟨e₂⟩ := hπ T b L₂ h₂
  obtain ⟨e⟩ := hπ T (a * b) L h
  obtain ⟨φ⟩ := hten.nonempty_tensorObj_iso
  obtain ⟨ψ⟩ := ht T (a ≫ π) (b ≫ π)
  exact hd.eq_of_iso ht (e.symm ≪≫ φ.symm ≪≫ Scheme.Modules.tensorMapIso e₁ e₂ ≪≫ ψ.symm)

/-- The map forgetting the connection is a homomorphism. -/
theorem IsForgetfulMap.isMonHom (hπ : P.IsForgetfulMap Pd π) (hP : P.IsTensorLaw)
    (hd : IsDualAbelianVariety A B Pd) (ht : Pd.IsTensorLaw) : IsMonHom π where
  one_hom := by
    have h := hπ.mul_comp hP hd ht (1 : 𝟙_ _ ⟶ S) 1
    rw [_root_.one_mul, left_eq_mul] at h
    simpa [Hom.one_def, Subsingleton.elim (toUnit (𝟙_ (Over (Spec (CommRingCat.of k))))) (𝟙 _)]
      using h
  mul_hom := by
    have h := hπ.mul_comp hP hd ht (fst S S) (snd S S)
    simpa [Hom.mul_def, lift_fst_snd, lift_fst_comp_snd_comp] using h

end SatakeTheory.RankOne.ClassicalLanglands.ConnectionLineBundle
