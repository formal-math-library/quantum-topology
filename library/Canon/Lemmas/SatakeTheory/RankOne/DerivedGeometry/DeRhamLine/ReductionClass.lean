import Canon.Lemmas.DerivedGeometry.ToDeRham
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.ElementsOver
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverBaseChange
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.LinearAdjoint.MateComparison
import Canon.Lemmas.InfinityCat.LinearRelativeAdjoint

/-!
# The map to the reduced components of the line

All natural transformations `A ⟶ (π₀ A)_red` that induce quotients by nilradicals induce the
same map on `π₀` at an algebra equivalent to the discrete polynomial algebra in one variable over
an infinite field: two of them differ by an automorphism of `k[X]` that commutes with all its
endomorphisms, and the constants show that it is the identity.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

namespace SatakeTheory.RankOne.DerivedGeometry

variable {k : Type u}

/-- An endomorphism of the polynomial algebra over an infinite field that commutes with all
endomorphisms is the identity. -/
theorem eq_id_of_forall_comm [Field k] [Infinite k] {U : CommAlgCat.{u} k}
    (i : U ≅ CommAlgCat.of k (Polynomial k)) (σ : U ⟶ U) (h : ∀ u : U ⟶ U, u ≫ σ = σ ≫ u) :
    σ = 𝟙 U := by
  let τ := i.inv ≫ σ ≫ i.hom
  have hτ : ∀ u : CommAlgCat.of k (Polynomial k) ⟶ CommAlgCat.of k (Polynomial k),
      u ≫ τ = τ ≫ u := fun u => by
    have := congrArg (fun φ => i.inv ≫ φ ≫ i.hom) (h (i.hom ≫ u ≫ i.inv))
    simpa [τ] using this
  have hX : τ.hom (Polynomial.X : Polynomial k) = Polynomial.X := by
    refine Polynomial.funext fun c => ?_
    have hu := congrArg (fun φ : CommAlgCat.of k (Polynomial k) ⟶ CommAlgCat.of k (Polynomial k) =>
      φ.hom (Polynomial.X : Polynomial k))
        (hτ (CommAlgCat.ofHom (Polynomial.aeval (Polynomial.C c))))
    change τ.hom (Polynomial.aeval (Polynomial.C c) (Polynomial.X : Polynomial k)) =
      Polynomial.aeval (Polynomial.C c) (τ.hom Polynomial.X) at hu
    rw [Polynomial.aeval_X, Polynomial.C_eq_algebraMap, AlgHom.commutes,
      Polynomial.aeval_algebraMap_apply] at hu
    simpa using (congrArg (Polynomial.eval c) hu).symm
  have hid : τ = 𝟙 _ := CommAlgCat.hom_ext (Polynomial.algHom_ext hX)
  have := congrArg (fun φ => i.hom ≫ φ ≫ i.inv) hid
  simpa [τ] using this

end SatakeTheory.RankOne.DerivedGeometry

end
