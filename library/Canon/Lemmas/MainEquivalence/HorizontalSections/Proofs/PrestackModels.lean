import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LiftsAlongDgPoints
import Canon.Lemmas.SSet.DiscreteOfNullSpheres

/-!
# Left fibrations over the dg points of a prestack

A left fibration over the dg points of a prestack is equivalent to the dg points of a prestack over
it.  So a map of left fibrations is an equivalence as soon as it is bijective on lifts along maps of
prestacks.

## Main results

* `MainEquivalence.exists_isEquivalence_dgPointsMap`: the prestack.
* `MainEquivalence.exists_isEquivalence_of_bijective_postcomp`: maps bijective on lifts.
* `MainEquivalence.bijective_postcomp_of_prestack`: lifts along maps of prestacks suffice.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits
open InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral

noncomputable section

namespace MainEquivalence

/-- **A map of left fibrations that does not change lifts along them is an equivalence** with an
inverse over the base. -/
theorem exists_isEquivalence_of_bijective_postcomp {P R K : SSet.{u}} [Quasicategory K] {q : P ⟶ K}
    {q' : R ⟶ K} (hq : SSet.leftFibrations q) (hq' : SSet.leftFibrations q') (m : P ⟶ R)
    (hm : m ≫ q' = q) (h₁ : Function.Surjective (SSet.mapπ₀ (mapOver.postcomp q' m hm)))
    (h₂ : Function.Injective (SSet.mapπ₀ (mapOver.postcomp q m hm))) :
    ∃ n : R ⟶ P, n ≫ q = q' ∧ InfinityCat.IsEquivalence n := by
  have hom : ∀ {U : SSet.{u}} {a : U ⟶ K} (ha : SSet.leftFibrations a) (E : U ⟶ U)
      (hE : E ≫ a = a), π₀.mk (vertexOfMap (r := a) (𝟙 U) (Category.id_comp a)) =
        π₀.mk (vertexOfMap E hE) → InfinityCat.AreNaturallyEquivalent (𝟙 U) E := by
    intro U a ha E hE h
    have := ha.kanComplex_mapOver a
    obtain ⟨H, hH, h₀, h₁⟩ := exists_homotopy_of_mapOverEdge (SSet.exists_edge_of_π₀_eq h).some
    refine SSet.leftFibrations.areNaturallyEquivalent_of_homotopy ha H (p := a) hH ?_ ?_
    · rw [h₀]
      simp [mapOverVertex]
    · rw [h₁]
      simp [mapOverVertex]
  obtain ⟨l, hl⟩ := h₁ (π₀.mk (vertexOfMap (𝟙 R) (Category.id_comp q')))
  obtain ⟨l, rfl⟩ := π₀.mk_surjective l
  have hn := mapOverVertex_comp l
  rw [← vertexOfMap_mapOverVertex l hn, SSet.mapπ₀_mk] at hl
  generalize mapOverVertex l = n at hn hl
  have hpost : ∀ {T : SSet.{u}} {z : T ⟶ K} (x : T ⟶ P) (hx : x ≫ q = z),
      (mapOver.postcomp z m hm).app _ (vertexOfMap x hx) =
        vertexOfMap (x ≫ m) (by rw [Category.assoc, hm, hx]) := fun x hx =>
    Subtype.ext (Category.assoc _ _ _)
  rw [hpost] at hl
  have hpre : ∀ (x : R ⟶ R) (hx : x ≫ q' = q'),
      (mapOver.precomp m hm q').app _ (vertexOfMap x hx) =
        vertexOfMap (m ≫ x) (by rw [Category.assoc, hx, hm]) := fun x hx =>
    Subtype.ext (whiskerRight_fst_assoc _ _ _)
  have hl' := congrArg (SSet.mapπ₀ (mapOver.precomp m hm q')) hl
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hpre, hpre] at hl'
  have := hq.innerFibration
  have := hq'.innerFibration
  have := SSet.quasicategory_of_innerFibration q
  refine ⟨n, hn, SSet.quasicategory_of_innerFibration q', this, m, hom hq' _ _ hl.symm,
    (hom hq (m ≫ n) (by rw [Category.assoc, hn, hm]) (h₂ ?_)).symm⟩
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hpost, hpost]
  simpa only [Category.comp_id, Category.id_comp, Category.assoc] using hl'.symm

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **A left fibration over the dg points of a prestack is that of a prestack over it.** -/
theorem exists_isEquivalence_dgPointsMap (Y : Prestack k) {A : SSet.{u + 1}}
    (z : A ⟶ (dgPoints Y : SSet.{u + 1})) (hz : SSet.leftFibrations z) :
    ∃ (T : Prestack k) (τ : T ⟶ Y) (e : (dgPoints T : SSet.{u + 1}) ⟶ A),
      SSet.leftFibrations (Hom.points τ) ∧ e ≫ z = dgPointsMap τ ∧
        InfinityCat.IsEquivalence e := by
  have := animatedAlgebras.quasicategory k
  have hT := isEquivalence_toAnimated k
  obtain ⟨hdY, hYq, G, hG, -⟩ := id (isEquivalence_dgPoints_fst hT Y)
  let T : Prestack k := ⟨Over.mk (pullback.snd z G ≫ Y.proj),
    MorphismProperty.comp_mem (W := SSet.leftHornInclusions.rlp) _ _
      (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ hz) Y.property⟩
  let τ : T ⟶ Y := ObjectProperty.homMk (Over.homMk (pullback.snd z G) rfl)
  have hτ : SSet.leftFibrations (Hom.points τ) :=
    MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ hz
  have hτd := leftFibrations_dgPointsMap τ hτ
  obtain ⟨e, he, -⟩ := (leftFibrations.isCoCartesianFibration
    hz).exists_isEquivalenceOver_of_areNaturallyEquivalent hG.symm
    ((isPullback_dgPointsMap τ).paste_horiz (IsPullback.of_hasPullback z G))
    (IsPullback.of_horiz_isIso (fst := 𝟙 A) (g := 𝟙 _) ⟨by simp⟩ : IsPullback (𝟙 A) z z (𝟙 _))
  have : InnerFibration (dgPointsMap τ) := hτd.innerFibration
  have : InnerFibration z := hz.innerFibration
  have := quasicategory_of_innerFibration (dgPointsMap τ)
  have := quasicategory_of_innerFibration z
  exact ⟨T, τ, e, hτ, he.1, he.isEquivalence⟩

/-- Whether composition does not change lifts is read on prestacks over the base. -/
theorem bijective_postcomp_of_prestack {Y : Prestack k} {P R : SSet.{u + 1}}
    {q : P ⟶ (dgPoints Y : SSet.{u + 1})} {q' : R ⟶ (dgPoints Y : SSet.{u + 1})}
    (hq : SSet.leftFibrations q) (hq' : SSet.leftFibrations q') (m : P ⟶ R) (hm : m ≫ q' = q)
    (H : ∀ {T : Prestack k} (τ : T ⟶ Y), SSet.leftFibrations (Hom.points τ) →
      Function.Bijective (SSet.mapπ₀ (mapOver.postcomp (dgPointsMap τ) m hm)))
    {A : SSet.{u + 1}} (z : A ⟶ (dgPoints Y : SSet.{u + 1})) (hz : SSet.leftFibrations z) :
    Function.Bijective (SSet.mapπ₀ (mapOver.postcomp z m hm)) := by
  obtain ⟨T, τ, e, hτ, he, hee⟩ := exists_isEquivalence_dgPointsMap Y z hz
  have : Quasicategory (dgPoints Y : SSet.{u + 1}) := (isEquivalence_dgPoints_fst
    (isEquivalence_toAnimated k) Y).1
  exact bijective_mapπ₀_of_square (b := mapOver.postcomp (dgPointsMap τ) m hm)
    (l := mapOver.precomp e he q) (r := mapOver.precomp e he q')
    (mapOver.postcomp_precomp e he m hm)
    (mapOver.isWeakEquivalence_precomp_of_isEquivalence hq hee he).bijective_mapπ₀
    (mapOver.isWeakEquivalence_precomp_of_isEquivalence hq' hee he).bijective_mapπ₀ (H τ hτ)

end MainEquivalence

end
