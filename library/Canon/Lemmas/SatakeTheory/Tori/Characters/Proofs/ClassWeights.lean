import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.LineFunctor
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SheafWeights
import Canon.Lemmas.SatakeTheory.Tori.Characters.SplitFamilySum

/-!
# Sheaves as sums of their weights

Let sheaves on `Y` split into weights along `p : Y ⟶ D`.  On homotopy categories the functors
`N ↦ O ⊗ p^* N`, for `O` of the given classes, split the sheaves on `Y`, and when `Y` is the product
of `D` with a perfect stack every sheaf on `Y` is the sum of its parts.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10.

## Main results

* `SatakeTheory.Tori.HasWeightsAlong.isSplitFamily`: the functors split the sheaves;
* `SatakeTheory.Tori.exists_pushforward_of_perfect`: pushforward preserves coproducts;
* `SatakeTheory.Tori.HasWeightsAlong.nonempty_isColimit`: sheaves are the sums of their parts.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory
open InfinityCat InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
open InfinityFoundations DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {B D Y : Prestack k} {L : Type*}

/-- Sheaves on `Y` that split into weights along `p` are split by the twists of pullback with the
given classes. -/
theorem HasWeightsAlong.isSplitFamily {p : Y ⟶ D} {c : L → SheafClasses Y}
    (h : HasWeightsAlong p c) : IsSplitFamily fun l => sheafPullback p ⋙ tensorClass (c l) := by
  obtain ⟨o, ho⟩ := exists_toSkeleton_eq c
  have hz := hasZeroObject_sheafColours D
  have : Quasicategory (QCoh Y : SSet.{u + 1}) := (isStableCategory_qcoh Y).quasicategory
  have : HasZeroObject (qcohHo.obj (op Y)) :=
    hasZeroObject_hoFunctor (C := (QCoh Y : SSet.{u + 1})) (isStableCategory_qcoh Y).exists_zero
  have : (toSheafColours D).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor D)
  have : (toSheafColours Y).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Y)
  refine ((((isSplitFamily_of_isEquivalence (I := Unit) (toSheafColours D)).comp (h o ho)).comp
    (isSplitFamily_of_isEquivalence (I := Unit) (toSheafColours Y).inv)).reindex
      ((Equiv.punitProd L).symm.trans (Equiv.prodPUnit _).symm)).of_iso fun l => ?_
  obtain ⟨i⟩ := nonempty_toSheafColours_comp_tensorRight_iso (o l)
  rw [ho] at i
  let e : toSheafColours D ⋙ colourPullback p ⋙ tensorRight (o l) ≅
      (sheafPullback p ⋙ tensorClass (c l)) ⋙ toSheafColours Y :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback p)) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (sheafPullback p) i ≪≫
        (Functor.associator _ _ _).symm
  exact ⟨Functor.isoWhiskerRight e _ ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
      (toSheafColours Y).asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor _⟩

/-- Pushforward along the projection from a product with a perfect stack, which preserves
coproducts. -/
theorem exists_pushforward_of_perfect {q : Y ⟶ B} {p : Y ⟶ D} (hB : IsPerfectArtinStack B)
    (h : IsPointwiseEquivalence (prod.lift q p)) :
    ∃ R, Nonempty (sheafPullback p ⊣ R) ∧
      ∀ J : Type u, PreservesColimitsOfShape (Discrete J) R := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨c, hc₁, hc₂⟩ := exists_iso_fibreProduct_prod (W := B) (toPoint D)
  obtain ⟨G, adjG, hG⟩ := exists_cocontinuous_pushforward_fst hq (toPoint B) hB
    (isPerfectArtinStack_pointPrestack k) (toPoint D) (leftFibrations_dgPointsMap _ D.property)
  let e := prod.lift q p ≫ c.inv
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have := quasicategory_moduleFamily k
  have := (h.comp (isPointwiseEquivalence_of_isIso c.inv)).isEquivalence_qcohHo_map
  have hp : e ≫ fibreProduct.fst (toPoint D) (toPoint B) = p := by
    rw [← hc₂, Category.assoc, Iso.inv_hom_id_assoc, Prestack.prod.lift_snd]
  have := fun V : Prestack k => (isStableCategory_qcoh V).quasicategory
  let G₀ : qcohHo.obj (op (fibreProduct (toPoint D) (toPoint B))) ⥤ qcohHo.obj (op D) :=
    (hoFunctor.map G.hom).toFunctor
  have hG₀ : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) G₀ :=
    DiscreteDiagram.preservesCoproducts G.hom (isCocomplete_qcoh _)
      (fun S _ => (preservesSmallColimits_iff _).1 hG _ fun _ => ‹Small.{u} S›)
  let E := (sheafPullback e).asEquivalence
  let a : sheafPullback (fibreProduct.fst (toPoint D) (toPoint B)) ⊣ G₀ :=
    adjG.homotopyCategoryAdjunction
  exact ⟨E.inverse ⋙ G₀, ⟨(a.comp E.toAdjunction).ofNatIsoLeft
    (eqToIso ((sheafPullback_comp _ _).symm.trans (congrArg sheafPullback hp)))⟩,
    fun J => have := hG₀ J; inferInstance⟩

/-- **Sheaves are the sums of their weights**: morphisms to `V` out of twists of pullbacks through
which all such morphisms factor uniquely make `V` a coproduct. -/
theorem HasWeightsAlong.nonempty_isColimit {L : Type u} {c : L → (SheafClasses Y)ˣ} {q : Y ⟶ B}
    {p : Y ⟶ D} (hc : HasWeightsAlong p fun l => (c l : SheafClasses Y))
    (hB : IsPerfectArtinStack B) (h : IsPointwiseEquivalence (prod.lift q p))
    {V : qcohHo.obj (op Y)} {E : L → qcohHo.obj (op D)}
    (a : ∀ l, (sheafPullback p ⋙ tensorClass (c l : SheafClasses Y)).obj (E l) ⟶ V)
    (ha : ∀ l N, Function.Bijective fun f : N ⟶ E l =>
      (sheafPullback p ⋙ tensorClass (c l : SheafClasses Y)).map f ≫ a l) :
    Nonempty (IsColimit (Cofan.mk V a)) := by
  obtain ⟨_, _, _, _, _, _, -, -, _, -, hψ⟩ := exists_triangulated_qcohHo (k := k)
  have hs := fun l => (nonempty_commShift_tensorClass hψ (c l)).some
  obtain ⟨R, ⟨adj⟩, hR⟩ := exists_pushforward_of_perfect hB h
  let A : ∀ l, sheafPullback p ⋙ tensorClass (c l : SheafClasses Y) ⊣
      (tensorClass (c l : SheafClasses Y)).inv ⋙ R := fun l =>
    adj.comp (tensorClass (c l : SheafClasses Y)).asEquivalence.toAdjunction
  exact hc.isSplitFamily.nonempty_isColimit A a ha

end SatakeTheory.Tori

end
