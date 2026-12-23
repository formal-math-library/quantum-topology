import Canon.Lemmas.InfinityCat.Operators.Proofs.PerfectFromProjections
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SheafTransforms
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.ClassTensor
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.ClassTransform
import Canon.Lemmas.SatakeTheory.Tori.Proofs.TorusTransform

/-!
# Relative transforms on homotopy categories

A kernel on `W × C` with an invertible transform, between the `∞`-categories of sheaves, has an
invertible transform between their monoidal homotopy categories. It follows that a line bundle on
`W × D` with an invertible transform has an invertible transform over every base `T`, with values in
the sheaves on `T × D`.

## Main results

* `SatakeTheory.MainEquivalence.hasTransform_of_adjunction`: a right adjoint of pullback gives the
  transforms by all kernels.
* `SatakeTheory.MainEquivalence.exists_hasTransform_of_isTransform`: invertible transforms of
  `∞`-categories give invertible transforms of homotopy categories.
* `SatakeTheory.MainEquivalence.exists_relativeTransform`: the invertible transform over a base.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite SSet
open Simplicial DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
open InfinityCat.SymmetricMonoidalInfinityCategory LanglandsTheory LanglandsSpectral SatakeTheory.Tori

namespace SatakeTheory.MainEquivalence

/-- If a composite of three functors is an equivalence, then so is a composite of three functors to
which it is compared, when the comparisons of the two outer categories are equivalences. -/
theorem isEquivalence_comp_of_comparisons {A A' B B' C C' : Type*} [Category* A] [Category* A']
    [Category* B] [Category* B'] [Category* C] [Category* C'] {U : A ⥤ A'} {V : B ⥤ B'} {W : C ⥤ C'}
    [U.IsEquivalence] [W.IsEquivalence] {f : A ⥤ B} {t : B ⥤ B} {r : B ⥤ C} {f' : A' ⥤ B'}
    {t' : B' ⥤ B'} {r' : B' ⥤ C'} (hf : Nonempty (U ⋙ f' ≅ f ⋙ V)) (ht : Nonempty (V ⋙ t' ≅ t ⋙ V))
    (hr : Nonempty (V ⋙ r' ≅ r ⋙ W)) (h : (f ⋙ t ⋙ r).IsEquivalence) :
    ((f' ⋙ t') ⋙ r').IsEquivalence := by
  obtain ⟨i⟩ := hf
  obtain ⟨j⟩ := ht
  obtain ⟨l⟩ := hr
  let e : (f ⋙ t ⋙ r) ⋙ W ≅ U ⋙ (f' ⋙ t') ⋙ r' :=
    Functor.isoWhiskerLeft f
      (Functor.isoWhiskerLeft t l.symm ≪≫ Functor.isoWhiskerRight j.symm r') ≪≫
        Functor.isoWhiskerRight i.symm (t' ⋙ r')
  have := Functor.isEquivalence_of_iso e
  exact Functor.isEquivalence_of_comp_left U _

variable {k : Type u} [Field k] [CharZero k]

/-- A right adjoint of pullback gives the transforms by all kernels. -/
theorem hasTransform_of_adjunction {X Y H : Prestack k} (a : H ⟶ X) {b : H ⟶ Y}
    {R : sheafColours H ⥤ sheafColours Y} (adj : colourPullback b ⊣ R) (K : sheafColours H) :
    HasTransform a b K ((colourPullback a ⋙ tensorRight K) ⋙ R) :=
  ⟨Functor.whiskerLeft (colourPullback a ⋙ tensorRight K) adj.counit,
    fun _ _ => (adj.homEquiv _ _).symm.bijective⟩

variable [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}
  {W C E : Prestack k} {q : prod W C ⟶ E}

/-- **Invertible transforms of `∞`-categories** give invertible transforms of their monoidal
homotopy categories. -/
theorem exists_hasTransform_of_isTransform {K : sheafColours (prod W C)}
    {Φ : (QCoh E : SSet.{u + 1}) ⟶ (QCoh C : SSet.{u + 1})} (h : IsTransform hq q (toSkeleton K) Φ)
    (hΦ : InfinityCat.IsEquivalence Φ) : ∃ Ψ : sheafColours E ⥤ sheafColours C,
      Ψ.IsEquivalence ∧ HasTransform q (prod.snd W C) K Ψ := by
  obtain ⟨S, adj, T, hT, K', hK, e⟩ := h
  obtain ⟨R, ⟨adjR⟩, ⟨ρ⟩⟩ := exists_adjunction_homotopyColours (C := sheafTensor C)
    (D := sheafTensor (prod W C)) (isSymmetricMonoidalFunctor_pullback (prod.snd W C)) adj
  refine ⟨_, ?_, hasTransform_of_adjunction q adjR K⟩
  have := quasicategory_qcoh E
  have := quasicategory_qcoh C
  obtain ⟨i⟩ := e.nonempty_iso_hoFunctor
  obtain ⟨τ⟩ := nonempty_twist_iso_tensorClass hq hT K'
  obtain ⟨t⟩ := nonempty_toSheafColours_comp_tensorRight_iso K
  rw [← hK] at t
  rw [hoFunctor.map_comp, hoFunctor.map_comp] at i
  have : (toSheafColours E).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor E)
  have : (toSheafColours C).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor C)
  exact isEquivalence_comp_of_comparisons (U := toSheafColours E) (W := toSheafColours C)
    ⟨underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback q)⟩
    ⟨t ≪≫ Functor.isoWhiskerRight τ.symm _⟩ ⟨ρ⟩
    (@Functor.isEquivalence_of_iso _ _ _ _ _ _ i (isEquivalence_hoFunctor_map hΦ))

/-- **Relative transforms**: a line bundle on `W × D` with an invertible transform has an invertible
transform from the sheaves on `W × T` to those on `V = T × D`, for every `T`. -/
theorem exists_relativeTransform {D T V : Prestack k}
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) (hW : IsPerfectArtinStack W) (w : point k ⟶ W)
    {P : (QCoh (prod W D) : SSet.{u + 1}) _⦋0⦌} (hP : IsLineBundle _ P) (h : IsTransformKernel hq P)
    (q : V ⟶ T) (r : V ⟶ D) [IsIso (prod.lift q r)] {K : sheafColours (prod W V)}
    (hK : toSkeleton K = pullbackClass (prod.map (𝟙 W) r) (sheafClass P)) :
    ∃ Φ : sheafColours (prod W T) ⥤ sheafColours V,
      Φ.IsEquivalence ∧ HasTransform (prod.map (𝟙 W) q) (prod.snd W V) K Φ := by
  obtain ⟨S, adj, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hW (prod T D)
  obtain ⟨T₁, hT₁⟩ := exists_tensorProduct (qcohMonoidal hq (prod W (prod T D)))
  obtain ⟨K₁, hK₁⟩ := exists_sheafClass_eq
    (pullbackClass (prod.map (𝟙 W) (prod.snd T D)) (sheafClass P))
  have h₁ := isEquivalence_relativeKernel_of_forall hq hW w hP @h T adj hT₁ K₁ hK₁
  let s : prod T W ⟶ prod W T := prod.lift (prod.snd T W) (prod.fst T W)
  have : IsIso s := isIso_prodSwap T W
  have h₀ : IsTransform hq (middleMap W T D) _ _ :=
    ⟨S, adj, T₁, hT₁, K₁, hK₁, areNaturallyEquivalent_refl _⟩
  have h₂ := (h₀.restrict hW (prod.lift q r)).comp_pullback s
  have e₀ : middleMap W T D ≫ s = prod.map (𝟙 W) (prod.fst T D) := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, prod.lift_fst, prod.lift_snd, prod.map_fst, Category.comp_id]
    · rw [Category.assoc, prod.lift_snd, prod.lift_fst, prod.map_snd]
  have e₁ : (prod.map (𝟙 W) (prod.lift q r) ≫ middleMap W T D) ≫ s = prod.map (𝟙 W) q := by
    rw [Category.assoc, e₀, prod.map_map, Category.id_comp, prod.lift_fst]
  have e₂ : pullbackClass (prod.map (𝟙 W) (prod.lift q r))
      (pullbackClass (prod.map (𝟙 W) (prod.snd T D)) (sheafClass P)) = toSkeleton K := by
    rw [hK, pullbackClass_pullbackClass, prod.map_map, Category.id_comp, prod.lift_snd]
  rw [e₁, e₂] at h₂
  exact exists_hasTransform_of_isTransform h₂ ((isEquivalence_underlyingPullback_of_isIso hq s).comp
    (h₁.comp (isEquivalence_underlyingPullback_of_isIso hq _)))

end SatakeTheory.MainEquivalence

end
