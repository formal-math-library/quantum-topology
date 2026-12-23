/-
Fusion subcategories of the bimodules of a Galois presentation.
-/
import Canon.Lemmas.Bimod.AlgebraDualSubcategory
import Canon.Lemmas.Bimod.FreeClass
import Canon.Lemmas.DrinfeldCenter.PointedBoson
import Canon.Lemmas.GaloisPresentation.Restriction
import Canon.Lemmas.TensorCat.SolvableSubcategory.Hereditary
import Canon.Lemmas.TensorCat.SolvableSubcategory.SimpleTensor
import Canon.Lemmas.TensorCat.SolvableSubcategory.TensorPow

/-!
# Fusion subcategories of the bimodules of a Galois presentation

Let `𝔅` be a connected special Frobenius algebra of a fusion category `𝔇` with a faithful
grading by a group of prime order `p`, as in a Galois presentation
(`TensorCat.HasGaloisPresentation`), and let `P` be a fusion subcategory of the bimodules over
`𝔅`. If the component of degree `1` of `𝔇` is hereditarily solvable, then `P` is solvable
(`TensorCat.IsHereditarilySolvable.bimodCat_of_galois`):

* if `P` contains the free bimodule on the unit object, the objects of `𝔇` whose free bimodule
  lies in `P` form a fusion subcategory `Q` of `𝔇`, and `P` is the category of bimodules over
  `𝔅` in `Q` (`TensorCat.isSolvable_fullSubcategory_of_free_mem`);
* otherwise `P` contains no non-trivial power of the invertible bimodule `Z` of the Galois
  lemma, and the functor `Res` to the component of degree `1` is fully faithful on `P`
  (`TensorCat.isSolvable_fullSubcategory_of_not_mem`).
-/

universe w v u u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k]

/-- The case of a fusion subcategory that does not contain the sum of the powers of `Z`: the
functor `Res` is fully faithful on it. -/
theorem isSolvable_fullSubcategory_of_not_mem {𝒜 : Type u₂} [Category.{v} 𝒜] [Preadditive 𝒜]
    [Linear k 𝒜] [MonoidalCategory 𝒜] [IsFusion k 𝒜] {𝒟 : Type u} [Category.{v} 𝒟]
    [Preadditive 𝒟] [Linear k 𝒟] [MonoidalCategory 𝒟] (h : IsHereditarilySolvable k 𝒟)
    (Res : 𝒜 ⥤ 𝒟) [Res.Monoidal] (hRes : IsTensorFunctor k Res) (p : ℕ) (hp : p.Prime) (Z : 𝒜)
    (hZ : IsInvertible Z) (hZp : Nonempty (BraidRep.tensorPow Z p ≅ 𝟙_ 𝒜))
    (c : Bicone fun j : Fin p => BraidRep.tensorPow Z j) (hc : c.IsBilimit)
    (hfull : ∀ N N' : 𝒜,
      (∀ j : ℕ, 0 < j → j < p → ∀ f : BraidRep.tensorPow Z j ⊗ N ⟶ N', f = 0) →
      Function.Surjective fun f : N ⟶ N' => Res.map f)
    (P : ObjectProperty 𝒜) [IsThickMonoidal P] (hF : ¬ P c.pt) :
    IsSolvable k P.FullSubcategory := by
  have : IsFusion k P.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory k P
  obtain ⟨hadd, hlin, hfaith, -, -⟩ := hRes
  have hfullP : (P.ι ⋙ Res).Full :=
    ⟨fun {X Y} g => by
      have hs := hfull X.obj Y.obj (fun j hj0 hjp f => by
        have := (hZ.tensorPow k j).simple k
        exact IsThickMonoidal.eq_zero_of_simple_tensor k P
          (IsThickMonoidal.not_prop_tensorPow k p hp Z hZp c hc P hF j hj0 hjp)
          X.property Y.property f)
      obtain ⟨f, hf⟩ := hs g
      exact ⟨ObjectProperty.homMk f, hf⟩⟩
  exact h.isSolvable_of_fullyFaithful k (P.ι ⋙ Res)

section Free

variable {𝔇 : Type (max u v)} [Category.{v} 𝔇] [Preadditive 𝔇] [Linear k 𝔇]
  [MonoidalCategory 𝔇] [IsFusion k 𝔇] [MonoidalPreadditive 𝔇] [MonoidalLinear k 𝔇]
  [HasCoequalizers 𝔇] [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The case of a fusion subcategory that contains the free bimodule on the unit object: it is
the category of bimodules over the algebra in a fusion subcategory of `𝔇`. -/
theorem isSolvable_fullSubcategory_of_free_mem (𝔅 : Mon 𝔇) (hfrob : IsSpecialFrobenius 𝔅.X)
    (hconn : Module.finrank k (𝟙_ 𝔇 ⟶ 𝔅.X) = 1) (hfus : IsFusion k (BimodCatB 𝔅))
    (h : IsHereditarilySolvable k 𝔇) (P : ObjectProperty (BimodCatB 𝔅)) [IsThickMonoidal P]
    (hF : P (Bimod.free 𝔅 𝔅 (𝟙_ 𝔇))) : IsSolvable k P.FullSubcategory := by
  have hQ : IsThickMonoidal (BimodCatB.freeClass 𝔅 P) :=
    BimodCatB.isThickMonoidal_freeClass k 𝔅 hfrob hfus P hF
  have : IsFusion k (BimodCatB.freeClass 𝔅 P).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k _
  exact (IsAlgebraDual.isSolvable_iff k
    (isAlgebraDual_fullSubcategory k 𝔅 hfrob hconn (BimodCatB.freeClass 𝔅 P)
      (BimodCatB.freeClass_X k 𝔅 hfrob hfus P hF) P
      (BimodCatB.prop_iff_freeClass_X k 𝔅 hfrob hfus P hF))).2 (h (BimodCatB.freeClass 𝔅 P))

/-- The bimodules of a Galois presentation are hereditarily solvable when the component of
degree `1` is. -/
theorem IsHereditarilySolvable.bimodCat_of_galois [CharZero k] (p : ℕ) (hp : p.Prime)
    (γ : Grading (Multiplicative (ZMod p)) 𝔇) (hγ : γ.IsFaithful) (𝔅 : Mon 𝔇)
    (hfrob : IsSpecialFrobenius 𝔅.X) (hconn : Module.finrank k (𝟙_ 𝔇 ⟶ 𝔅.X) = 1)
    (hfus : IsFusion k (BimodCatB 𝔅)) (z : 𝔇) (hz : γ.component (Multiplicative.ofAdd 1) z)
    (hinv : IsInvertible z) (b : Bicone fun j : Fin p => BraidRep.tensorPow z j)
    (hb : b.IsBilimit) (e : 𝔅.X ≅ b.pt)
    (h : IsHereditarilySolvable k (γ.component 1).FullSubcategory) :
    IsHereditarilySolvable k (BimodCatB 𝔅) := by
  intro P hP
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Res, hM, Z, hRes, hZ, -, ⟨hZp⟩, -, ⟨c, ⟨hc⟩, ⟨ec⟩⟩, hfull, -⟩ :=
    BimodCatB.exists_res_of_galois k p hp γ hγ 𝔅 hfrob hconn hfus z hz hinv b hb e
  by_cases hF : P (Bimod.free 𝔅 𝔅 (𝟙_ 𝔇))
  · exact isSolvable_fullSubcategory_of_free_mem k 𝔅 hfrob hconn hfus
      (IsHereditarilySolvable.of_grading k inferInstance γ h) P hF
  · exact isSolvable_fullSubcategory_of_not_mem k h Res hRes p hp Z hZ ⟨hZp⟩ c hc hfull P
      (fun hcP => hF (IsThickMonoidal.prop_of_iso P ec hcP))

end Free

end TensorCat
