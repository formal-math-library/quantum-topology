import Canon.Bridge.Proofs.DerivedGeometry.IndProper.LineChartMaps
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.LineScalars
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.ProperMaps
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointablePoints
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableSquares
import Canon.Lemmas.DerivedGeometry.IndProper.LineAtlas
import Canon.Lemmas.DerivedGeometry.IndProper.LineProjection
import Canon.Lemmas.DerivedGeometry.IndProper.Proofs.LineConservative

/-!
# The de Rham prestack of the projective line

Two de Rham lines that meet in a Laurent chart make a prestack universally left adjointable over
the point.  This is proved with the charts as variables, so that the checks of the values compare
maps between variables and do not unfold the affine prestacks, and then applied to the standard
charts of the projective line.

## Main results

* `SatakeTheory.ProjectiveLine.isUniversallyLeftAdjointable_of_charts`: the general form.
* `SatakeTheory.ProjectiveLine.isUniversallyLeftAdjointable_projectiveLine`: the projective line.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.ProjectiveLine

variable {k : Type u}

/-- A map to the point is the structure map. -/
theorem hom_eq_toPoint [CommRing k] {Y : Prestack k} (f : Y ⟶ point k) : f = toPoint Y :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((Category.comp_id _).symm.trans (Over.w f.hom)))

variable [Field k] [CharZero k]

/-- The path replacement of an affine prestack over the point has a strongly initial dg point. -/
theorem exists_dgPoint_pathReplacement_point {A : (animatedAlgebras k) _⦋0⦌}
    (g : Spec A ⟶ point k) :
    ∃ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (y : (dgPoints (pathReplacement g) : SSet.{u + 1}) _⦋0⦌),
      (dgPoints.algebra (pathReplacement g)).app _ y = algebraVertex R ∧
        InfinityCat.IsStronglyInitial y := by
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  obtain ⟨y₀, hy₀⟩ := exists_isStronglyInitial_dgPoints_of_point (isEquivalence_toAnimated (k := k))
    (Y := Spec A) ⟨_, InfinityCat.HomInitial.isStronglyInitial_identity A⟩
  have := isIso_dgPointsMap_snd_point g
  let v := inv (dgPointsMap (fibreProduct.snd (𝟙 (point k)) g))
  obtain ⟨R, hR⟩ :=
    exists_algebraVertex_eq ((dgPoints.algebra (pathReplacement g)).app _ (v.app _ y₀))
  exact ⟨R, _, hR.symm, (isStronglyInitial_app_iff_of_isIso v y₀).2 hy₀⟩

/-- A prestack covered by two de Rham lines that meet in a Laurent chart is universally left
adjointable over the point. -/
theorem isUniversallyLeftAdjointable_of_charts {Y U U' V W : Prestack k}
    {i j : U ⟶ Y} {a b : U' ⟶ U} {q : V ⟶ U} {q' : W ⟶ U'} {v₀ v₁ : W ⟶ V}
    (w : a ≫ i = b ≫ j) (w₀ : v₀ ≫ q = q' ≫ a) (w₁ : v₁ ≫ q = q' ≫ b)
    (mi : Mono (Hom.points i)) (mj : Mono (Hom.points j)) (mb : Mono (Hom.points b))
    (cover : ∀ (Δ : SimplexCategoryᵒᵖ) (x : Y.points.obj Δ),
      (∃ y, (Hom.points i).app Δ y = x) ∨ ∃ y, (Hom.points j).app Δ y = x)
    (inter : ∀ (Δ : SimplexCategoryᵒᵖ) (x : U.points.obj Δ) (y : U.points.obj Δ),
      (Hom.points i).app Δ x = (Hom.points j).app Δ y →
        ∃ z, (Hom.points a).app Δ z = x ∧ (Hom.points b).app Δ z = y)
    (hp₀ : IsPointwiseEquivalence (fibreProduct.lift v₀ q' w₀))
    (hp₁ : IsPointwiseEquivalence (fibreProduct.lift v₁ q' w₁))
    (hline : IsUniversallyLeftAdjointable q)
    (hcons : ∀ (r : V ⟶ point k) (h : q ≫ toPoint U = r)
      {S : Prestack k} (s : S ⟶ point k) (M),
      IsZero ((sheafPullback (fibreProduct.mapLeft (g := s) q h)).obj M) → IsZero M)
    {A B : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {x : (dgPoints V : SSet.{u + 1}) _⦋0⦌} (hx : (dgPoints.algebra V).app _ x = algebraVertex A)
    (hxi : InfinityCat.IsStronglyInitial x)
    {z : (dgPoints W : SSet.{u + 1}) _⦋0⦌} (hz : (dgPoints.algebra W).app _ z = algebraVertex B)
    (hzi : InfinityCat.IsStronglyInitial z)
    {ψ₀ ψ₁ : A.1 ⟶ B.1} (hf₀ : CommDGAlgCat.IsFlatMap ψ₀) (hf₁ : CommDGAlgCat.IsFlatMap ψ₁)
    {c : CommDGAlgCat.zeroCycles A.1}
    (hl₀ : letI := (CommDGAlgCat.zeroHomologyMap ψ₀).toRingHom.toAlgebra
      IsLocalization.Away (CommDGAlgCat.toZeroHomology _ c) B.1.zeroHomology)
    (hl₁ : letI := (CommDGAlgCat.zeroHomologyMap ψ₁).toRingHom.toAlgebra
      IsLocalization.Away (CommDGAlgCat.toZeroHomology _ c) B.1.zeroHomology)
    (hmul : CommDGAlgCat.zeroHomologyMap ψ₀ (CommDGAlgCat.toZeroHomology _ c) *
      CommDGAlgCat.zeroHomologyMap ψ₁ (CommDGAlgCat.toZeroHomology _ c) = 1)
    (ξ₀ : SSet.Edge x ((dgPointsMap v₀).app _ z))
    (hξ₀ : (dgPoints.algebra V).app _ ξ₀.edge = (algebraEdge ψ₀).edge)
    (ξ₁ : SSet.Edge x ((dgPointsMap v₁).app _ z))
    (hξ₁ : (dgPoints.algebra V).app _ ξ₁.edge = (algebraEdge ψ₁).edge)
    {η : groundAlgebra k ⟶ A.1} (hη : CommDGAlgCat.IsFlatMap η)
    (hpoly : Function.Bijective (Polynomial.eval₂ (CommDGAlgCat.zeroHomologyMap η).toRingHom
      (CommDGAlgCat.toZeroHomology A.1 c))) :
    IsUniversallyLeftAdjointable (toPoint Y) := by
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have hfam := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hfam.1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hψ⟩ := exists_triangulated_qcohHo (k := k)
  obtain ⟨O, hO⟩ := exists_sheaf_hasUnitValue (k := k)
  let L : LineAtlas (toPoint Y) :=
    { p₀ := toPoint U
      p₁ := toPoint U
      p₀₁ := toPoint U'
      r₀ := toPoint V
      r₁ := toPoint V
      r₀₁ := toPoint W
      i := i
      j := j
      a := a
      b := b
      q₀ := q
      q₁ := q
      q₀₁ := q'
      α := v₀
      β := v₁
      hi := hom_eq_toPoint _
      hj := hom_eq_toPoint _
      ha := hom_eq_toPoint _
      hb := hom_eq_toPoint _
      hq₀ := hom_eq_toPoint _
      hq₁ := hom_eq_toPoint _
      hq₀₁ := hom_eq_toPoint _
      hα := hom_eq_toPoint _
      hβ := hom_eq_toPoint _
      w := w
      w₀ := w₀
      w₁ := w₁
      mono_i := mi
      mono_j := mj
      mono_b := mb
      cover := cover
      inter := inter
      preimage₀ := hp₀
      preimage₁ := hp₁ }
  have hM : HasUnitValue hx ((sheafPullback (toPoint V)).obj O) := hO (toPoint V) hx
  obtain ⟨τ, hτ, -⟩ := exists_scalarEndomorphism hxi hM c
  refine L.isUniversallyLeftAdjointable (U := O) (t₀ := τ) (t₁ := τ) ?_
    (fun A s => hline.isLeftAdjointableAt_field _) (fun A s => hline.isLeftAdjointableAt_field _)
    fun A s => ?_
  · exact pullEnd_comp_pullEnd_eq_id hz hzi _ _ hξ₀ hξ₁ hM hτ hmul
  · obtain ⟨R, y, hy, hyi⟩ := exists_dgPoint_pathReplacement_point s
    obtain ⟨a', ha', hai', -, -⟩ :=
      exists_dgPoint_fibreProduct_point (toPoint V) s hx hxi hy hyi
    obtain ⟨c', hc', hci', -, -⟩ :=
      exists_dgPoint_fibreProduct_point (toPoint W) s hz hzi hy hyi
    have hU : HasUnitValue hy ((sheafPullback (pathReplacement.proj s)).obj O) :=
      hO (pathReplacement.proj s) hy
    have hVz : HasUnitValue ha'
        ((sheafPullback (fibreProduct.fst (toPoint V) s)).obj
          ((sheafPullback (toPoint V)).obj O)) :=
      (sheafPullback_obj_eq rfl O).symm ▸ hO (fibreProduct.fst (toPoint V) s ≫ toPoint V) ha'
    have hWz : HasUnitValue hc'
        ((sheafPullback (fibreProduct.fst (toPoint W) s)).obj
          ((sheafPullback (toPoint W)).obj O)) :=
      (sheafPullback_obj_eq rfl O).symm ▸ hO (fibreProduct.fst (toPoint W) s ≫ toPoint W) hc'
    exact
      { poly₀ := polynomialAt_pullEnd_fst hy hxi hyi hM hτ hη hpoly hU _
        poly₁ := polynomialAt_pullEnd_fst hy hxi hyi hM hτ hη hpoly hU _
        localizes₀ := localizesAt_pullEnd_fst hy hxi hyi hM hτ L.hα hz hzi hf₀ hl₀ ξ₀ hξ₀ rfl
        localizes₁ := localizesAt_pullEnd_fst hy hxi hyi hM hτ L.hβ hz hzi hf₁ hl₁ ξ₁ hξ₁ rfl
        compact₀ := factorsFiniteSums_of_hasUnitValue ha' hai' hVz
        compact₁ := factorsFiniteSums_of_hasUnitValue ha' hai' hVz
        compact₀₁ := factorsFiniteSums_of_hasUnitValue hc' hci' hWz
        small₀ := locallySmall_qcohHo_of_isStronglyInitial ha' hai'
        small₁ := locallySmall_qcohHo_of_isStronglyInitial ha' hai'
        small₀₁ := locallySmall_qcohHo_of_isStronglyInitial hc' hci'
        detect₀ := fun X h => isZero_of_forall_hom_shift_eq_zero (hψ _) ha' hai' hVz h
        detect₁ := fun X h => isZero_of_forall_hom_shift_eq_zero (hψ _) ha' hai' hVz h
        conservative₀ := fun M h => hcons _ L.hq₀ s M h
        conservative₁ := fun M h => hcons _ L.hq₁ s M h }

/-- **The union of the two charts is universally left adjointable over the point.** -/
theorem isUniversallyLeftAdjointable_toPoint_union :
    IsUniversallyLeftAdjointable
      (toPoint (deRhamOfFunctor.obj (⨆ j, LineCover.chartImage k j).toFunctor)) := by
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have hfam := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hfam.1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨_, _, _, _, _, _, _, _, _, _, -⟩ := exists_triangulated_qcohHo (k := k)
  have hT := isEquivalence_toAnimated (k := k)
  obtain ⟨B, ψ₀, ψ₁, t, q, v₀, v₁, q', hf₀, hf₁, hl₀, hl₁, ⟨htX, hmul⟩, hq, hbij, ⟨ξ₀, hξ₀⟩,
    ⟨ξ₁, hξ₁⟩, w₀, w₁, hp₀, hp₁⟩ := exists_lineChartMaps (k := k)
  obtain ⟨η, a, haX, hη, hpoly⟩ := exists_polynomialDGAlgebra_coordinate (k := k)
  obtain rfl : a = t := Subtype.ext (haX.trans htX.symm)
  refine isUniversallyLeftAdjointable_of_charts (k := k)
    (i := deRhamOfFunctor.map (LineCover.toUnion k 0))
    (j := deRhamOfFunctor.map (LineCover.toUnion k 1)) ?_ w₀ w₁
    (mono_deRhamMap_ofFunctorMap _ (LineCover.injective_toUnion k 0))
    (mono_deRhamMap_ofFunctorMap _ (LineCover.injective_toUnion k 1))
    (mono_deRhamMap_ofFunctorMap _ (LineCover.injective_inverseCoordinate k))
    (LineCover.exists_points_eq k) (LineCover.exists_points_inter k) hp₀ hp₁
    (isUniversallyLeftAdjointable_lineToDeRham q a hq hbij) ?_
    (x := Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1))) rfl
    (isStronglyInitial_dgPoint_of_point hT _
      (InfinityCat.HomInitial.isStronglyInitial_identity _))
    (z := Spec.dgIdentityPoint (algebraVertex B)) rfl
    (isStronglyInitial_dgPoint_of_point hT _
      (InfinityCat.HomInitial.isStronglyInitial_identity _))
    hf₀ hf₁ hl₀ hl₁ hmul ξ₀ hξ₀ ξ₁ hξ₁ hη hpoly
  · rw [← Functor.map_comp, ← Functor.map_comp, LineCover.toUnion_square]
  · rintro r rfl S s M hM
    exact isZero_of_pullback_mapLeft_line q a hq hbij
      (toPoint (deRhamOfFunctor.obj (forget (CommAlgCat.{u} k)))) s
      (fun T => isStableCategory_qcoh T)
      (fun T => (qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
        exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
        exists_adjunction_baseChange T).2.2) M hM

/-- A map along which sheaves pull back by equivalences carries universal left adjointability over
the point from its source to its target. -/
private theorem isUniversallyLeftAdjointable_toPoint_of_isEquivalence {U Y : Prestack k} (i : U ⟶ Y)
    (hi : ∀ {T : Prestack k} (t : T ⟶ point k),
      (sheafPullback (fibreProduct.mapLeft (g := t) i
        (hom_eq_toPoint (i ≫ toPoint Y)))).IsEquivalence)
    (hU : IsUniversallyLeftAdjointable (toPoint U)) : IsUniversallyLeftAdjointable (toPoint Y) :=
  (isUniversallyLeftAdjointable_comp_iff_of_isEquivalence (hom_eq_toPoint _) hi).1 hU

/-- **The de Rham prestack of the projective line is universally left adjointable over that of the
point.** -/
theorem isUniversallyLeftAdjointable_projectiveLine :
    IsUniversallyLeftAdjointable ((schemeDeRham k).map
      (Over.homMk (projectiveLine k).hom (Category.comp_id _) :
        Over.mk (projectiveLine k).hom ⟶
        Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))))) := by
  have := quasicategory_dgAlgebra k
  have hfam := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hfam.1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  let X := (schemeDeRham k).obj (Over.mk (projectiveLine k).hom)
  let Z := (schemeDeRham k).obj (Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))))
  have h₁ : IsUniversallyLeftAdjointable (toPoint X) :=
    isUniversallyLeftAdjointable_toPoint_of_isEquivalence
      (deRhamOfFunctor.map (⨆ j, LineCover.chartImage k j).ι)
      (fun t => LineCover.isEquivalence_sheafPullback_union k (isEquivalence_toAnimated k) t
        (hom_eq_toPoint _)) isUniversallyLeftAdjointable_toPoint_union
  have := isIso_proj_schemeDeRham_final (k := k)
  have hb : IsPointwiseEquivalence (toPoint Z) := isPointwiseEquivalence_of_rlp
    (have : IsIso (Hom.points (toPoint Z)) := inferInstanceAs (IsIso Z.proj)
    MorphismProperty.rlp_of_isIso _ _)
  have hid : IsPointwiseEquivalence (𝟙 X) := isPointwiseEquivalence_of_rlp
    (have : IsIso (Hom.points (𝟙 X)) := inferInstanceAs (IsIso (𝟙 X.points))
    MorphismProperty.rlp_of_isIso _ _)
  exact h₁.of_square hid hb ((hom_eq_toPoint _).trans (hom_eq_toPoint _).symm)

end SatakeTheory.ProjectiveLine

end
