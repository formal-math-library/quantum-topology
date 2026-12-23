import Canon.Lemmas.LanglandsTheory.Tori.Proofs.Relative.EveryBase
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ExteriorGenerators
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ExteriorTransform
import Canon.Lemmas.SatakeTheory.Tori.Proofs.TorusTransform

/-!
# Exterior products generate the target of a kernel transform

Let `W` be a perfect stack with a rational point and let a line bundle on `W × D` have an
invertible transform.  Over a base `T` with a presentable category of sheaves the transform is
invertible too and keeps exterior products, so the exterior products of sheaves on `T` and on `D`
generate the sheaves on `T × D` under small colimits, although neither factor is perfect.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4; Ben-Zvi,
Francis and Nadler, *Integral transforms and Drinfeld centers*, Proposition 3.24.

## Main results

* `SatakeTheory.Tori.IsTransformKernel.generatesUnderColimits`: the generation.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory LanglandsTheory

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **Exterior products generate** the sheaves on a product with the target of an invertible kernel
transform. -/
theorem IsTransformKernel.generatesUnderColimits {W D T : Prestack k} (hW : IsPerfectArtinStack W)
    (w : point k ⟶ W) {K : (QCoh (prod W D) : SSet.{u + 1}) _⦋0⦌} (hK : IsLineBundle (prod W D) K)
    (h : IsTransformKernel hq K) {hT₀ : Quasicategory (QCoh T : SSet.{u + 1})}
    (hT : InfinityCat.IsPresentable.{u} (QCoh T : SSet.{u + 1})) :
    GeneratesUnderColimits (fun K : SSet.{u + 1} => ∀ n, Small.{u} (K.obj n))
      {M : (QCoh (prod T D) : SSet.{u + 1}) _⦋0⦌ | ∃ E G, sheafClass M =
        pullbackClass (prod.fst T D) (sheafClass E) *
          pullbackClass (prod.snd T D) (sheafClass G)} := by
  have hQ : ∀ Z : Prestack k, Quasicategory (QCoh Z : SSet.{u + 1}) :=
    fun Z => (underlyingQCat (qcohMonoidal hq Z)).property
  have := hQ (prod T W)
  have := hQ (prod T D)
  obtain ⟨S₀, adj₀, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hW D
  obtain ⟨S, adj, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hW (prod T D)
  obtain ⟨T₀, hT₀⟩ := Operators.exists_tensorProduct (qcohMonoidal hq (prod W D))
  obtain ⟨T₁, hT₁⟩ := Operators.exists_tensorProduct (qcohMonoidal hq (prod W (prod T D)))
  obtain ⟨K₁, hK₁⟩ := exists_sheafClass_eq
    (pullbackClass (prod.map (𝟙 W) (prod.snd T D)) (sheafClass K))
  have hΦ := isEquivalence_relativeKernel hq hW w hK adj₀ hT₀ (h adj₀ hT₀) T hT₁ hK₁ adj
  refine (generatesUnderColimits_image hΦ (generatesUnderColimits_exteriorProducts hW hT)).mono ?_
  rintro _ ⟨M, ⟨E, N, hM⟩, rfl⟩
  exact ⟨E, _, IsTransform.sheafClass_exteriorProduct hW
    ⟨S₀, adj₀, T₀, hT₀, K, rfl, areNaturallyEquivalent_refl _⟩
    ⟨S, adj, T₁, hT₁, K₁, hK₁, areNaturallyEquivalent_refl _⟩ hM⟩

end SatakeTheory.Tori

end
