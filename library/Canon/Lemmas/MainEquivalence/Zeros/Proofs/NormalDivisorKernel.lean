import Canon.Lemmas.MainEquivalence.Kernels.DualImages
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.DivisorKernel
import Canon.Lemmas.SatakeTheory.Tori.Localisation.UniversalCounits

/-!
# The normalised Poincaré kernel at the lines of divisors

The kernel of geometric class field theory can be chosen trivial at a given constant local system:
divide it by the inverse image of its value there.

## Main results

* `SatakeTheory.MainEquivalence.HasTransform.tensorRight`: kernels multiplied with an inverse image.
* `SatakeTheory.MainEquivalence.exists_normalDivisorKernel`: there is such a kernel.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Simplicial Opposite SSet ClassicalLanglands
open DerivedGeometry DerivedGeometry.Prestack LanglandsTheory LanglandsTheory.BunPicard
open LanglandsSpectral LanglandsStatement SatakeTheory.Tori MainEquivalence Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **A kernel multiplied with an inverse image** has the transform multiplied with the object. -/
theorem HasTransform.tensorRight {X Y H : Prestack k} {a : H ⟶ X} {b : H ⟶ Y}
    {K K₁ : sheafColours H} {Φ : sheafColours X ⥤ sheafColours Y} (h : HasTransform a b K Φ)
    (N' N : sheafColours Y) [ExactPairing N' N] (i : K ⊗ (colourPullback b).obj N ≅ K₁) :
    HasTransform a b K₁ (Φ ⋙ MonoidalCategory.tensorRight N) := by
  obtain ⟨ε, hε⟩ := h
  let e (A : sheafColours X) : ((colourPullback a).obj A ⊗ K) ⊗ (colourPullback b).obj N ≅
      (colourPullback a).obj A ⊗ K₁ := α_ _ _ _ ≪≫ whiskerLeftIso _ i
  refine ⟨{ app := fun A => (δ (colourPullback b) (Φ.obj A) N ≫ ε.app A ▷ _) ≫ (e A).hom
            naturality := fun A A' f => ?_ }, fun A B => bijective_map_comp_iso
    (Functor.bijective_map_comp_whiskerRight (colourPullback b) (hε A) N' N) _ B⟩
  have h := congrArg (· ▷ (colourPullback b).obj N) (ε.naturality f)
  dsimp at h
  simp only [comp_whiskerRight] at h
  simp [e, ← δ_natural_left_assoc, reassoc_of% h, whisker_exchange]

/-- Sheaves with an invertible class are invertible. -/
theorem exists_tensorIso_of_isUnit {W : Prestack k} {N : sheafColours W}
    (h : IsUnit (toSkeleton N)) : ∃ N' : sheafColours W, Nonempty (N' ⊗ N ≅ 𝟙_ _) := by
  obtain ⟨c, hc⟩ := h.exists_left_inv
  obtain ⟨N', rfl⟩ : ∃ N' : sheafColours W, toSkeleton N' = c := Quotient.exists_rep c
  exact ⟨N', CategoryTheory.toSkeleton_eq_toSkeleton_iff.1
    ((Skeleton.toSkeleton_tensorObj _ _).trans hc)⟩

variable [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
  [IsSmoothProjectiveCurve X.hom] {Z : Prestack k}
  {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}

/-- **The normalised Poincaré kernel**: the kernel of `exists_divisorKernel` can be chosen trivial
at the constant local system of a point `π`. -/
theorem exists_normalDivisorKernel (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ)
    {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (hL : IsGeneratingLineBundle Z L) (π : point k ⟶ Z) :
    ∃ K K' : sheafColours (prod (localSystems X Z) (bunStack X (lineUnits k)).deRham),
      Nonempty (ExactPairing K' K) ∧
      pullbackClass (prod.lift (toPoint _ ≫ (localSystemsPointIso X).inv ≫ localSystemsMap X π)
        (𝟙 _)) (toSkeleton K) = 1 ∧
      (∀ (κ : Type u) [Fintype κ],
        pullbackClass (prod.map (𝟙 _) (divisorOfTuple X κ)) (toSkeleton K) =
          valuesClass (universalMap X Z) fun _ => sheafClass L) ∧
      ∀ {T V : Prestack k} (q : V ⟶ T) (r : V ⟶ (bunStack X (lineUnits k)).deRham)
        [IsIso (prod.lift q r)] {K₁ : sheafColours (prod (localSystems X Z) V)},
        toSkeleton K₁ = pullbackClass (prod.map (𝟙 _) r) (toSkeleton K) →
          ∃ Φ : sheafColours (prod (localSystems X Z) T) ⥤ sheafColours V,
            Φ.IsEquivalence ∧
              HasTransform (prod.map (𝟙 _) q) (prod.snd (localSystems X Z) V) K₁ Φ := by
  obtain ⟨K, hK, hd, hT⟩ := exists_divisorKernel X hζ hL
  let s := prod.lift (toPoint (bunStack X (lineUnits k)).deRham ≫ (localSystemsPointIso X).inv ≫
    localSystemsMap X π) (𝟙 _)
  obtain ⟨N, hi⟩ := exists_tensorIso_of_isUnit (N := (colourPullback s).obj K)
    (toSkeleton_colourPullback s K ▸ hK.map (pullbackClass s))
  have hN : toSkeleton N * pullbackClass s (toSkeleton K) = 1 := by
    rw [← toSkeleton_colourPullback, ← Skeleton.toSkeleton_tensorObj]
    exact CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 hi
  have hNu : IsUnit (toSkeleton N) := IsUnit.of_mul_eq_one _ hN
  have hc : toSkeleton (K ⊗ (colourPullback (prod.snd _ _)).obj N) =
      toSkeleton K * pullbackClass (prod.snd _ _) (toSkeleton N) := by
    rw [Skeleton.toSkeleton_tensorObj, toSkeleton_colourPullback]
  obtain ⟨K', ⟨j⟩⟩ := exists_tensorIso_of_isUnit (N := K ⊗ (colourPullback (prod.snd _ _)).obj N)
    (hc ▸ hK.mul (hNu.map _))
  refine ⟨_, K', ⟨(ExactPairing.exists_of_tensorIso j.symm (β_ _ _ ≪≫ j)).choose⟩, ?_,
    fun κ _ => ?_, fun {T V} q r _ {K₁} hK₁ => ?_⟩
  · rw [hc, map_mul, pullbackClass_pullbackClass, prod.lift_snd,
      LanglandsSpectral.RankOne.DerivedPoint.pullbackClass_id_apply, mul_comm]
    exact hN
  · rw [hc, map_mul, hd κ, pullbackClass_pullbackClass, prod.map_snd, ← pullbackClass_pullbackClass]
    have h₀ : pullbackClass (divisorOfTuple X κ) (pullbackClass s (toSkeleton K)) = 1 := by
      have e : divisorOfTuple X κ ≫ s =
          (prod.lift (toPoint _ ≫ (localSystemsPointIso X).inv) (𝟙 _) ≫
            prod.map (localSystemsMap X π) (𝟙 _)) ≫ prod.map (𝟙 _) (divisorOfTuple X κ) := by
        refine prod.hom_ext ?_ ?_
        · rw [Category.assoc, prod.lift_fst, Category.assoc, prod.map_fst, Category.comp_id,
            Category.assoc, prod.map_fst, ← Category.assoc (prod.lift _ _), prod.lift_fst,
            Category.assoc, ← Category.assoc]
          exact congrArg (· ≫ _ ≫ _) (toPoint_ext _ _)
        · rw [Category.assoc, prod.lift_snd, Category.comp_id, Category.assoc, prod.map_snd,
            Category.assoc, reassoc_of% prod.map_snd, ← Category.assoc, prod.lift_snd,
            Category.id_comp, Category.id_comp]
      rw [pullbackClass_pullbackClass, e, ← pullbackClass_pullbackClass, hd κ,
        ← pullbackClass_pullbackClass, ← valuesClass_prodMap, prodMap_localSystemsMap_universal,
        valuesClass_comp, RK1.pullbackClass_point_eq_one hL.1 π, valuesClass,
        Finset.prod_eq_one fun i _ => map_one _, map_one]
    have h := congrArg (pullbackClass (divisorOfTuple X κ)) hN
    rw [map_mul, h₀, mul_one, map_one] at h
    rw [h, map_one, mul_one]
  · let N₁ := (colourPullback r).obj N
    obtain ⟨N', ⟨l⟩⟩ := exists_tensorIso_of_isUnit (N := N₁)
      (toSkeleton_colourPullback r N ▸ hNu.map (pullbackClass r))
    obtain ⟨p, -⟩ := ExactPairing.exists_of_tensorIso l.symm (β_ _ _ ≪≫ l)
    obtain ⟨Φ, hΦ, h⟩ := hT q r (K₁ := (colourPullback (prod.map (𝟙 _) r)).obj K)
      (toSkeleton_colourPullback _ K)
    have := Functor.RepresentableBy.isEquivalence_tensorRight_of_iso (β_ _ _ ≪≫ l) l
    have e : toSkeleton ((colourPullback (prod.map (𝟙 _) r)).obj K ⊗
        (colourPullback (prod.snd _ _)).obj N₁) = toSkeleton K₁ := by
      rw [hK₁, hc, map_mul, Skeleton.toSkeleton_tensorObj, toSkeleton_colourPullback,
        toSkeleton_colourPullback, toSkeleton_colourPullback, pullbackClass_pullbackClass,
        pullbackClass_pullbackClass, prod.map_snd]
    obtain ⟨j'⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 e
    exact ⟨_, inferInstance, h.tensorRight N' N₁ j'⟩

end SatakeTheory.MainEquivalence

end
