import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DistinctSums
import Canon.Lemmas.SatakeTheory.Existence.Middle.FibreProductCube
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Determined
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.EvaluationFibres

/-!
# The spread prestack of one label

For one label the spread prestack `B_{X^κ}` is the product of `B` and the points of the curve.  So
its projection has fibres with perfect sheaves if `B` is a perfect stack, and sheaves over one point
of the curve split into weights if those on products with `B` do.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.CoarseFunctor.isPointwiseEquivalence_lift_baseChange`: base changes of products.
* `SatakeTheory.CoarseFunctor.hasPerfectFibres_of_isPointwiseEquivalence`: projections of products.
* `SatakeTheory.CoarseFunctor.isPointwiseEquivalence_entryValue`: the spread prestack of one label.
* `SatakeTheory.CoarseFunctor.isIso_of_weights`: isomorphisms over one point.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- **Base changes of products are products.** -/
theorem isPointwiseEquivalence_lift_baseChange {k : Type u} [CommRing k] {B D Y P U : Prestack k}
    {q : Y ⟶ B} {p : Y ⟶ D} (h : IsPointwiseEquivalence (prod.lift q p)) {b : P ⟶ Y} {f : P ⟶ U}
    {u : U ⟶ D} (hu : leftFibrations (Hom.points u))
    (sq : IsPullback (Hom.points b) (Hom.points f) (Hom.points p) (Hom.points u)) :
    IsPointwiseEquivalence (prod.lift (b ≫ q) f) := by
  have hB := isPullback_prodMap_id B u
  refine isPointwiseEquivalence_baseChange h (a := b) (b := prod.map (𝟙 B) u)
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hB.flip hu) ?_
  refine IsPullback.of_bot (v₂₁ := Hom.points (prod.snd B U)) (v₂₂ := Hom.points (prod.snd B D))
    (h₃₁ := Hom.points u) ?_ (congrArg Hom.points (?_ : b ≫ prod.lift q p = _ ≫ _)) hB
  · have h₁ : Hom.points (prod.lift (b ≫ q) f) ≫ Hom.points (prod.snd B U) = Hom.points f :=
      congrArg Hom.points (prod.lift_snd _ _)
    have h₂ : Hom.points (prod.lift q p) ≫ Hom.points (prod.snd B D) = Hom.points p :=
      congrArg Hom.points (prod.lift_snd _ _)
    rw [h₁, h₂]
    exact sq
  · refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, prod.lift_fst, prod.map_fst, ← Category.assoc,
        prod.lift_fst, Category.comp_id]
    · rw [Category.assoc, Category.assoc, prod.lift_snd, prod.map_snd, ← Category.assoc,
        prod.lift_snd]
      exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)

variable {k : Type u} [Field k] [CharZero k]

/-- **The projection of a product with a perfect stack** to a prestack with discrete points has
perfect fibres. -/
theorem hasPerfectFibres_of_isPointwiseEquivalence {B D Y : Prestack k} {q : Y ⟶ B} {p : Y ⟶ D}
    (hB : IsPerfectArtinStack B) (hD : IsDiscreteLeftFibration D.proj)
    (h : IsPointwiseEquivalence (prod.lift q p)) : HasPerfectFibres p :=
  qcoh_perfect_fibres_of_affine q p hB fun U u _ => by
    have hl {Z : Prestack k} (s : Z ⟶ D) : leftFibrations (Hom.points s) :=
      hD.leftFibrations_of_comp (Hom.points_proj s) Z.property
    have := animatedAlgebras.quasicategory k
    have := quasicategory_dgAlgebra k
    have := innerFibration_moduleFamilyProj k
    have := quasicategory_moduleFamily k
    have := pointSlice.quasicategory_base (prod B U)
    have := pointSlice.quasicategory_base (fibreProduct u p)
    have sq := strictPullback.isPullback_points u p (hl p)
    have w := strictPullback.condition u p (hl p)
    let i : strictPullback u p (hl p) ⟶ fibreProduct u p := fibreProduct.lift _ _ w
    have hi : InfinityCat.IsEquivalence (Hom.points i) :=
      isEquivalence_points_of_isPointwiseEquivalence
        (isPointwiseEquivalence_lift_right (hl p) sq w)
    have e : i ≫ fibreToProd q u p = prod.lift (strictPullback.snd u p (hl p) ≫ q)
        (strictPullback.fst u p (hl p)) := by
      refine prod.hom_ext ?_ ?_
      · rw [Category.assoc, prod.lift_fst, prod.lift_fst, ← Category.assoc, fibreProduct.lift_snd]
      · rw [Category.assoc, prod.lift_snd, prod.lift_snd, fibreProduct.lift_fst]
    refine IsAffineMorphism.of_isEquivalence_comp (i := Hom.points i)
      (isAffineMorphism_of_isEquivalence ?_) hi
    rw [show Hom.points i ≫ Hom.points (fibreToProd q u p) = Hom.points (prod.lift _ _) from
      congrArg Hom.points e]
    exact isEquivalence_points_of_isPointwiseEquivalence
      (isPointwiseEquivalence_lift_baseChange h (hl u) sq.flip)

variable (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom] {B : Prestack k}
  (hB : IsDerivedStack B.obj) {κ : Type u} [Unique κ]

include hB

/-- **The spread prestack of one label** is a product. -/
theorem isPointwiseEquivalence_entryValue :
    IsPointwiseEquivalence (prod.lift (entryValue X B (default : κ)) (spreadProj X B κ)) := by
  have hκ : distinctPoints X κ = Set.univ :=
    Set.eq_univ_of_forall fun _ _ _ _ => Function.injective_of_subsingleton _
  have hiso {Y Z : Prestack k} (f : Y ⟶ Z) [IsIso f] : IsIso (Hom.points f) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map f))
  have h₁ : IsIso (distinctInclusion X κ) := isIso_subprestackMap distinctPoints_closed hκ
  have h₂ : IsIso (distinctSpreadInclusion X B κ) := isIso_subprestackMap
    (subprestack.preimage_closed distinctPoints_closed (spreadProj X B κ)) (by rw [hκ]; rfl)
  have hF : Limits.IsLimit (Limits.Fan.mk B fun _ : κ => 𝟙 B) :=
    Limits.Fan.IsLimit.mk _ (fun s => s.proj default) (fun s j => by
      rw [Unique.eq_default j]
      exact Category.comp_id _) fun s m hm => by
        rw [← hm default]
        exact (Category.comp_id _).symm
  have w : spreadProj X B κ ≫ inv (distinctInclusion X κ) =
      inv (distinctSpreadInclusion X B κ) ≫ distinctSpreadProj X B κ := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact (subprestack.map_ι distinctPoints_closed (spreadProj X B κ)
      (subprestack.preimage_closed distinctPoints_closed (spreadProj X B κ)) fun _ h => h).symm
  have key := isPointwiseEquivalence_lift_baseChange
    (isPointwiseEquivalence_distinctSpread (X := X) hB hF)
    (b := inv (distinctSpreadInclusion X B κ)) (f := spreadProj X B κ)
    (u := inv (distinctInclusion X κ)) (MorphismProperty.of_isIso leftHornInclusions.rlp _)
      (IsPullback.of_horiz_isIso ⟨(congrArg Hom.points w).symm⟩)
  have e : inv (distinctSpreadInclusion X B κ) ≫ hF.lift (Limits.Fan.mk _ fun i =>
      distinctSpreadInclusion X B κ ≫ entryValue X B i) = entryValue X B default := by
    rw [IsIso.inv_comp_eq]
    exact (Category.comp_id _).symm.trans (hF.fac _ ⟨default⟩)
  rwa [e] at key

variable {X} {x : point k ⟶ tuplesDeRham X κ} {B₀ : Prestack k} {β : B₀ ⟶ spreadPrestack X B κ}
  {π : B₀ ⟶ point k}
  (hβ : IsPullback (Hom.points β) (Hom.points π) (Hom.points (spreadProj X B κ)) (Hom.points x))
  {L : Type u} {c : L → SheafClasses B} (hc : HasWeights B c)

include hβ hc

/-- **Families of sheaves with weights see isomorphisms** over one point of the curve. -/
theorem isIso_of_weights {M P : qcohHo.obj (op B₀)} (w : M ⟶ P)
    (hw : ∀ (l : κ → L) Z, Function.Bijective fun g : (sheafPullback π ⋙
      tensorClass (pullbackClass β (spreadClass X (c ∘ l)))).obj Z ⟶ M => g ≫ w) : IsIso w := by
  have h := isPointwiseEquivalence_lift_baseChange (isPointwiseEquivalence_entryValue X hB (κ := κ))
    ((isDiscreteLeftFibration_nerveElements _ _).leftFibrations_of_comp (Hom.points_proj x)
      (point k).property) hβ
  obtain ⟨_, _, _, _, _, _, -, _, -, -, hψ⟩ := exists_triangulated_qcohHo (k := k)
  obtain ⟨C, g, d, hT⟩ := Pretriangulated.distinguished_cocone_triangle w
  refine (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hT).1
    ((hc _ _ h).isSplitFamily.isZero _ fun l N => ?_)
  have e : pullbackClass (β ≫ entryValue X B default) (c l) =
      pullbackClass β (spreadClass X (c ∘ fun _ : κ => l)) := by
    rw [spreadClass, Fintype.prod_unique, pullbackClass_pullbackClass]
    rfl
  have := (exists_commShift_tensorClass hψ
    (pullbackClass β (spreadClass X (c ∘ fun _ : κ => l)))).some
  rw [e]
  exact subsingleton_hom_cone (sheafPullback π ⋙ tensorClass
    (pullbackClass β (spreadClass X (c ∘ fun _ : κ => l)))) (hw _) hT N

end SatakeTheory.CoarseFunctor

end
