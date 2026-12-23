/-
The tower of the skein algebras of oriented tangles is the tower of the skein algebras of braids.
-/
import Canon.Homfly.SkeinTower
import Canon.Lemmas.ComparisonTheorems.TangleSkein.BraidPresentation
import Canon.Lemmas.Hecke.TowerInjective
import Canon.Lemmas.Homfly.SkeinLimit
import Canon.Lemmas.MixedLemmas.HomflyTangle.AddStrands

/-!
# The tower of the skein algebras of oriented tangles

The isomorphisms from the skein algebras of braids onto the skein algebras of oriented tangles
commute with the maps that add straight strands.

## Main results

* `MixedLemmas.tangleAlgebraEquiv`: the isomorphisms.
* `MixedLemmas.tangleAlgebraEquiv_ofBraid`: their values at the braids.
* `MixedLemmas.existsUnique_tangleAlgebraEquiv`: the theorem of Morton and Traczyk. No other
  isomorphism takes each braid to itself as a tangle.
* `MixedLemmas.tangleAlgebraEquiv_incl`: they commute with adding strands.
* `MixedLemmas.injective_tangleAlgebra_incl`: adding strands is **injective**.
-/

open ComparisonTheorems.TangleSkein Homfly MixedLemmas.Homfly

universe w

noncomputable section

namespace MixedLemmas

section Ring

variable {R : Type w} [CommRing R] (t v : Rˣ) {z : R} (hz : IsUnit z)

/-- Over a commutative ring in which `z` is invertible, the skein algebra of braids is the skein
algebra of oriented tangles. -/
def tangleAlgebraEquiv (n : ℕ) :
    SkeinAlgebra R (t : R) z n ≃ₐ[R] Homfly.TangleAlgebra R t⁻¹ v z n :=
  braidPresentationEquiv t⁻¹ v hz n

/-- The class of a braid goes to the class of the braid as a tangle. -/
theorem tangleAlgebraEquiv_ofBraid {n : ℕ} (b : Braid.BraidGroup n) :
    tangleAlgebraEquiv t v hz n (SkeinAlgebra.ofBraid (t : R) z b) =
      Homfly.TangleAlgebra.ofBraid t⁻¹ v z b :=
  braidPresentationEquiv_ofBraid t⁻¹ v hz b

include hz in
/-- **The theorem of Morton and Traczyk**: the skein algebra `Homfly.SkeinAlgebra` of braids on `n`
strands is the skein algebra of oriented tangles on `n` strands, in which closed curves may occur,
by exactly one isomorphism that takes the class of each braid to its class as a tangle. -/
theorem existsUnique_tangleAlgebraEquiv (n : ℕ) :
    ∃! e : SkeinAlgebra R (t : R) z n ≃ₐ[R] Homfly.TangleAlgebra R t⁻¹ v z n,
      ∀ b, e (SkeinAlgebra.ofBraid (t : R) z b) = Homfly.TangleAlgebra.ofBraid t⁻¹ v z b := by
  refine ⟨tangleAlgebraEquiv t v hz n, tangleAlgebraEquiv_ofBraid t v hz, fun e he =>
    AlgEquiv.coe_toAlgHom_injective (RingQuot.ringQuot_ext' R _ _
      ((MonoidAlgebra.lift R _ (Braid.BraidGroup n)).symm.injective (MonoidHom.ext fun b => ?_)))⟩
  exact (he b).trans (tangleAlgebraEquiv_ofBraid t v hz b).symm

include hz in
/-- **Each skein algebra of tangles is a subalgebra of the next one**: adding straight strands on
the right is injective. -/
theorem injective_tangleAlgebra_incl {m n : ℕ} (h : m ≤ n) :
    Function.Injective (TangleAlgebra.incl t v z h) := by
  have key : (TangleAlgebra.incl t v z h).comp (heckeHom t v z m) =
      (heckeHom t v z n).comp (HeckeAlgebraB.incl z 1 h) := HeckeAlgebraB.algHom_ext _ _ fun i => by
    simp [heckeHom_T, HeckeAlgebraB.incl_T, incl_ofBraid_σ]
  refine .of_comp_right (g := heckeHom t v z m) ?_ (heckeHom_surjective t v hz m)
  rw [← AlgHom.coe_comp, key, AlgHom.coe_comp]
  exact (heckeHom_injective t v hz n).comp (HeckeAlgebraB.incl_injective z 1 h)

end Ring

/-- Over a field, adding straight strands to braids corresponds to adding them to tangles. -/
theorem tangleAlgebraEquiv_incl {K : Type w} [Field K] (t v : Kˣ) {z : K} (hz : IsUnit z) {m n : ℕ}
    (h : m ≤ n) (a : SkeinAlgebra K (t : K) z m) :
    tangleAlgebraEquiv t v hz n (SkeinAlgebra.incl (t : K) z h a) =
      TangleAlgebra.incl t⁻¹ v z h (tangleAlgebraEquiv t v hz m a) := by
  refine DFunLike.congr_fun (SkeinAlgebra.algHom_ext (t : K) z
    (f := (tangleAlgebraEquiv t v hz n).toAlgHom.comp (SkeinAlgebra.incl (t : K) z h))
    (g := (TangleAlgebra.incl t⁻¹ v z h).comp (tangleAlgebraEquiv t v hz m).toAlgHom)
    fun i => ?_) a
  refine (congrArg _ (SkeinAlgebra.incl_ofBraid_σ (t : K) z h i)).trans
    ((tangleAlgebraEquiv_ofBraid t v hz _).trans ?_)
  refine (incl_ofBraid_σ t⁻¹ v z h i).symm.trans (congrArg _ ?_)
  exact (tangleAlgebraEquiv_ofBraid t v hz _).symm

end MixedLemmas

end
