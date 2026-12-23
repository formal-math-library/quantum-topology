import Canon.Bridge.Proofs.DerivedGeometry.FibreProductArtin
import Canon.Lemmas.InfinityCat.UnitVertexObject
import Canon.Lemmas.IntegralTransform.SplitUnitPushforward
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.DerivedPointModel.UnitMaps
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.BaseChange.AffineLineSelfIntersection
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.DerivedPointModel.Splitting

/-!
# The self-intersection of a point of the affine line as a derived point

The fibre product by paths with itself of a point of the affine line over a field of
characteristic zero is affine, and the pushforward of its structure sheaf to the point is the sum
of the unit, by the unit map, and the unit shifted by one: its algebra has an exterior algebra on
one class of degree one for homology, and the diagonal retracts the point off it.

See more: Ben-Zvi, Francis and Nadler, Section 3.1; Gaitsgory–Rozenblyum,
*A study in derived algebraic geometry* I.2, 1.1.

## Main results

* `DerivedGeometry.Prestack.isAffineMorphism_pointSelfIntersection`: affineness.
* `DerivedGeometry.Prestack.unitPushforwardSplits_of_point`: the criterion.
* `DerivedGeometry.Prestack.unitPushforwardSplits_pointSelfIntersection`: the pushforward.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial MonoidalCategory
  Opposite SSet InfinityCat SatakeTheory.RankOne.InfinityCat InfinityCat.Operators InfinityFoundations
  CommDGAlgCat
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]
  {V : Over (animatedAlgebras k : SSet.{u + 1})} (hV : SSet.leftFibrations V.hom)
  (o : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ V)

/-- The self-intersection by paths of a point of a left fibration, as a prestack. -/
abbrev pointSelfIntersection : Prestack k :=
  ⟨InfinityCat.pathFibreProduct o o, InfinityCat.pathFibreProduct.leftFibrations_hom o o
    (MorphismProperty.rlp_of_isIso _ (𝟙 _)) (MorphismProperty.rlp_of_isIso _ (𝟙 _)) hV⟩

variable {x : V.left _⦋0⦌} (hx : IsStronglyInitial x)
  (hxB : V.hom.app _ x = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (nerveEquiv.symm (CommAlgCat.of k (Polynomial k))))

include hx hxB in
/-- **The self-intersection of a point of the affine line is affine.** -/
theorem isAffineMorphism_pointSelfIntersection :
    IsAffineMorphism (pointSelfIntersection hV o).proj := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨P, z, hz, -⟩ := exists_isStronglyInitial_selfIntersection_affineLine
    (isEquivalence_toAnimated (k := k)) hV hx hxB o
  exact isAffineMorphism_of_isStronglyInitial (animatedAlgebras.hasPushouts k) _ (q := 𝟙 _)
    (MorphismProperty.id_mem leftHornInclusions.{u + 1}.rlp _)
    (by rw [Category.comp_id]; exact (pointSelfIntersection hV o).2) ⟨z, hz⟩
    (animatedAlgebras.exists_isStronglyInitial k)

variable [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- **A derived point with the homology of an exterior algebra on one class of degree one splits.**
If a prestack with a point has an initial dg point over an algebra whose classes of degree zero
form a field, with one generator in degree one and no other homology, the pushforward of its
structure sheaf is the sum of the unit and its shift by one. -/
theorem unitPushforwardSplits_of_point {O : Prestack k} (s : Prestack.point k ⟶ O)
    {c : (dgPoints O : SSet.{u + 1}) _⦋0⦌} (hc : IsStronglyInitial c)
    {P : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hP : (dgPoints.algebra O).app _ c = algebraVertex P)
    (hfP : ∀ a ∈ homogeneousCycles P.1 0, a ∉ homogeneousBoundaries P.1 0 →
      ∃ a' ∈ homogeneousCycles P.1 0, a * a' - 1 ∈ homogeneousBoundaries P.1 0)
    (hvP : ∀ n : ℤ, n ≠ 0 → n ≠ 1 → homogeneousCycles P.1 n ≤ homogeneousBoundaries P.1 n)
    {g : P.1.obj.carrier} (hg : g ∈ homogeneousCycles P.1 1)
    (hg₀ : g ∉ homogeneousBoundaries P.1 1)
    (hgen : ∀ b ∈ homogeneousCycles P.1 1, ∃ a ∈ homogeneousCycles P.1 0,
      b - g * a ∈ homogeneousBoundaries P.1 1) :
    UnitPushforwardSplits hm O := by
  intro Γ adj
  have := animatedAlgebras.quasicategory k
  have hT := isEquivalence_toAnimated (k := k)
  let pt := Prestack.point k
  let p : O ⟶ pt := toPoint O
  have hsp : s ≫ p = 𝟙 pt := ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Over.w s.hom))
  let K := groundSemifree k
  let c₁ : (dgPoints pt : SSet.{u + 1}) _⦋0⦌ :=
    ⟨((toAnimated k).app _ (algebraVertex K), algebraVertex K), rfl⟩
  have hc₁ : IsStronglyInitial c₁ := isStronglyInitial_dgPoint_of_point hT pt
    (hT.isStronglyInitial_app (isStronglyInitial_groundSemifree k))
  have : Nontrivial K.1.zeroHomology := ⟨⟨1, 0, one_ne_zero_zeroHomology_groundSemifree⟩⟩
  -- the homotopy categories
  have hstP : IsStableCategory (underlyingSSet (qcohMonoidal hm pt)) := isStableCategory_qcoh pt
  have hstO : IsStableCategory (underlyingSSet (qcohMonoidal hm O)) := isStableCategory_qcoh O
  have := hstP.quasicategory
  have := hstO.quasicategory
  have hcoP : SSet.IsCocomplete.{u} (underlyingSSet (qcohMonoidal hm pt)) := isCocomplete_qcoh pt
  have hcoO : SSet.IsCocomplete.{u} (underlyingSSet (qcohMonoidal hm O)) := isCocomplete_qcoh O
  let HP := hoFunctor.obj (underlyingSSet (qcohMonoidal hm pt))
  let HO := hoFunctor.obj (underlyingSSet (qcohMonoidal hm O))
  obtain ⟨_, _, _, _, _, φP, -, hdP⟩ :=
    exists_isTriangulated_hoFunctor (underlyingSSet (qcohMonoidal hm pt)) hstP
  obtain ⟨_, _, _, _, _, φO, -, hdO⟩ :=
    exists_isTriangulated_hoFunctor (underlyingSSet (qcohMonoidal hm O)) hstO
  obtain ⟨_, _, _, _, _, _, _, LP, _, hLP, _, -, -, -, -⟩ :=
    exists_triangulated_monoidal_of_cocomplete hcoP
      (fun _ hT => preservesColimitsInEachVariable_qcoh_of_field hm pt hT)
      hstP.exists_zero φP hdP
  obtain ⟨_, _, _, _, _, _, _, LO, _, hLO, _, -, -, -, -⟩ :=
    exists_triangulated_monoidal_of_cocomplete hcoO
      (fun _ hT => preservesColimitsInEachVariable_qcoh_of_field hm O hT)
      hstO.exists_zero φO hdO
  have : LP.IsEquivalence := hLP ▸ isEquivalence_underlyingToColours _
  have : LO.IsEquivalence := hLO ▸ isEquivalence_underlyingToColours _
  -- pullback and its retraction
  let Q := pullbackColourMap hm p
  obtain ⟨_, hQt, -⟩ := exists_isTriangulated_colourMap.{u} (C := qcohMonoidal hm pt)
    (D := qcohMonoidal hm O) LP hLP LO hLO (isSymMonFunctor_pullback hm p) φP hdP φO hdO
    hstP.exists_zero hstO.exists_zero hcoP (preservesSmallColimits_underlyingPullback_field p)
  have : Q.IsTriangulated := hQt
  let F : HP ⥤ HO := (hoFunctor.map (underlyingPullback p)).toFunctor
  let G : HO ⥤ HP := (hoFunctor.map (underlyingPullback s)).toFunctor
  have hFG : F ⋙ G = 𝟭 HP := by
    show (hoFunctor.map (underlyingPullback p) ≫
      hoFunctor.map (underlyingPullback s)).toFunctor = _
    rw [← hoFunctor.map_comp, ← underlyingPullback_comp, hsp, underlyingPullback_id,
      hoFunctor.map_id]
    rfl
  obtain ⟨_, hFt⟩ := exists_isTriangulated_of_preservesSmallColimits.{u}
    (preservesSmallColimits_underlyingPullback_field p) hstO.exists_zero φP φO hstP.exists_zero
    (hasColimitsOfShape_of_isCocomplete hcoP fun _ => inferInstance) hdP hdO
  have : F.IsTriangulated := hFt
  have : G.Additive := additive_hoFunctor_map.{u} hstO hstP hcoO
    (preservesSmallColimits_underlyingPullback_field s)
  -- the structure sheaves
  let v₁ : (underlyingSSet (qcohMonoidal hm pt) : SSet.{u + 1}) _⦋0⦌ := structureSheaf pt
  let s₁ : HP := hoObj v₁
  have hv₀ : (underlyingPullback p).app _ v₁ = structureSheaf O :=
    Subtype.ext (pullback_structureSheaf p)
  have hfield₀ : ∀ v, v = structureSheaf O → ∀ f : (hoObj v : HO) ⟶ hoObj v, f ≠ 0 → IsIso f := by
    rintro v rfl
    exact isIso_of_ne_zero_end_structureSheaf hc hP hfP
  have hvan₀ : ∀ v, v = structureSheaf O → ∀ (n : ℤ) y, n ≠ 0 → n ≠ 1 →
      IsShift (QCoh O : SSet.{u + 1}) n v y → ∀ f : (hoObj y : HO) ⟶ hoObj v, f = 0 := by
    rintro v rfl n y h₀ h₁ hy
    exact eq_zero_of_hom_shift_structureSheaf hc hP (hvP n h₀ h₁) hy
  have hgen₀ : ∀ v, v = structureSheaf O → ∀ y, IsShift (QCoh O : SSet.{u + 1}) 1 v y →
      ∃ g₀ : (hoObj y : HO) ⟶ hoObj v, g₀ ≠ 0 ∧
        ∀ f : (hoObj y : HO) ⟶ hoObj v, ∃ a : (hoObj v : HO) ⟶ hoObj v, f = g₀ ≫ a := by
    rintro v rfl y hy
    exact exists_hom_shift_structureSheaf_generator hc hP hg hg₀ hgen hy
  -- the shifts of the unit of the point
  have hy : ∀ n : ℤ, ∃ y, hoObj y = s₁⟦n⟧ := fun n => by
    let x : HP := s₁⟦n⟧
    obtain ⟨y, hy⟩ : ∃ y, hoObj y = x := Truncated.HomotopyCategory.mk_surjective x
    exact ⟨y, hy⟩
  choose y hy using hy
  have hys : ∀ n, IsShift (underlyingSSet (qcohMonoidal hm pt)) n v₁ (y n) := fun n =>
    (isShift_iff φP hstP n v₁ (y n)).2 ⟨eqToIso (C := HP) (hy n).symm⟩
  have hys₀ : ∀ n, IsShift (underlyingSSet (qcohMonoidal hm O)) n
      ((underlyingPullback p).app _ v₁) ((underlyingPullback p).app _ (y n)) := fun n => by
    let j : (F.obj s₁)⟦n⟧ ≅ F.obj (hoObj (y n)) :=
      ((F.commShiftIso n).app s₁).symm ≪≫ F.mapIso (eqToIso (C := HP) (hy n).symm)
    exact (isShift_iff φO hstO n ((underlyingPullback p).app _ v₁)
      ((underlyingPullback p).app _ (y n))).2 ⟨j⟩
  have hz₁ : (qcohMonoidal hm pt).IsUnitObject v₁ :=
    IsUnitVertex.isUnitObject _ (isUnitVertex_structureSheaf pt)
  obtain ⟨iz⟩ := nonempty_objColour_iso_unit hz₁
  let i₁ : LP.obj s₁ ≅ 𝟙_ _ := eqToIso (congrArg (fun F => F.obj s₁) hLP) ≪≫ iz
  let γ : ∀ n : ℤ, LP.obj (hoObj (y n)) ≅
      (𝟙_ (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm pt))))⟦n⟧ := fun n =>
    LP.mapIso (eqToIso (hy n)) ≪≫ (LP.commShiftIso n).app s₁ ≪≫ (shiftFunctor _ n).mapIso i₁
  obtain ⟨e⟩ : Nonempty (LP ⋙ Q ≅ F ⋙ LO) := by
    subst hLP hLO
    exact ⟨underlyingToColoursIso (C := qcohMonoidal hm pt) (D := qcohMonoidal hm O)
      (isSymMonFunctor_pullback hm p)⟩
  let α : ∀ n : ℤ, LO.obj (F.obj (hoObj (y n))) ≅
      Q.obj ((𝟙_ (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm pt))))⟦n⟧) :=
    fun n => (e.app (hoObj (y n))).symm ≪≫ Q.mapIso (γ n)
  let β : LO.obj (F.obj s₁) ≅ 𝟙_ _ :=
    (e.app s₁).symm ≪≫ Q.mapIso i₁ ≪≫ (Functor.Monoidal.εIso Q).symm
  -- endomorphisms of the unit come from the point
  obtain ⟨g₀, hg₀', hg₁⟩ : ∃ g₀ : F.obj (hoObj (y 1)) ⟶ F.obj s₁, g₀ ≠ 0 ∧
      ∀ f : F.obj (hoObj (y 1)) ⟶ F.obj s₁, ∃ a : F.obj s₁ ⟶ F.obj s₁, f = g₀ ≫ a :=
    hgen₀ _ hv₀ _ (hys₀ 1)
  have hG : ∀ d : F.obj s₁ ⟶ F.obj s₁, G.map d = 0 → d = 0 := fun d hd => by
    by_contra h
    have hi : IsIso d := hfield₀ _ hv₀ d h
    have hGi : IsIso (G.map d) := @Functor.map_isIso _ _ _ _ _ _ G d hi
    rw [hd] at hGi
    have h0 : IsZero (G.obj (F.obj s₁)) := (IsZero.iff_id_eq_zero _).2
      ((IsIso.hom_inv_id (0 : G.obj (F.obj s₁) ⟶ G.obj (F.obj s₁))).symm.trans zero_comp)
    rw [← Functor.comp_obj, hFG] at h0
    exact hg₀' ((F.map_isZero h0).eq_of_tgt _ _)
  have hsur₀ : ∀ a : F.obj s₁ ⟶ F.obj s₁, ∃ b : s₁ ⟶ s₁, F.map b = a := fun a => by
    have hs : G.obj (F.obj s₁) = s₁ := Functor.congr_obj hFG s₁
    refine ⟨eqToHom hs.symm ≫ G.map a ≫ eqToHom hs, sub_eq_zero.1 (hG _ ?_)⟩
    rw [G.map_sub, sub_eq_zero]
    refine (Functor.congr_hom hFG _).trans ?_
    simp
  -- the criterion
  obtain ⟨ι, ⟨hι⟩⟩ := IntegralTransform.exists_isColimit_unit_shift adj
    (fun Z hZ => by
      obtain ⟨Z₀, ⟨iZ⟩⟩ := Functor.EssSurj.mem_essImage (F := LP) Z
      refine (LP.map_isZero (isZero_of_forall_hom_structureSheaf hc₁ rfl Z₀ fun n y' hy' f => ?_))
        |>.of_iso iZ.symm
      obtain ⟨j⟩ := (isShift_iff φP hstP n _ _).1 hy'
      let j' : (𝟙_ (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm pt))))⟦n⟧ ≅
          LP.obj (hoObj y') := (shiftFunctor _ n).mapIso i₁.symm ≪≫
        ((LP.commShiftIso n).app s₁).symm ≪≫ LP.mapIso j
      refine LP.map_injective ?_
      rw [LP.map_zero, ← cancel_epi j'.hom, ← cancel_mono iZ.hom, comp_zero, zero_comp]
      exact hZ n _)
    (fun b hb => by
      obtain ⟨b', hb'⟩ := LP.map_surjective (i₁.hom ≫ b ≫ i₁.inv)
      have := isIso_of_ne_zero_end_structureSheaf hc₁ rfl
        (fun a ha hb => exists_mul_sub_one_mem_boundaries
          ((zeroClassEquiv K.1).toRingHom.comp (algebraMap k K.1.zeroHomology))
          ((zeroClassEquiv K.1).surjective.comp algebraMap_zeroHomology_groundSemifree_surjective)
          ha hb)
        b' fun h => hb (by
          rw [← cancel_epi i₁.hom, ← cancel_mono i₁.inv, Category.assoc, ← hb', h, LP.map_zero,
            comp_zero, zero_comp])
      have : b = i₁.inv ≫ LP.map b' ≫ i₁.hom := by rw [hb']; simp
      rw [this]
      infer_instance)
    (fun n hn f => by
      obtain ⟨f', hf'⟩ := LP.map_surjective ((γ n).hom ≫ f ≫ i₁.inv)
      have := eq_zero_of_hom_shift_structureSheaf hc₁ rfl (homogeneousCycles_groundSemifree_le hn)
        (hys n) f'
      rw [← cancel_epi (γ n).hom, ← cancel_mono i₁.inv, Category.assoc, ← hf', this, LP.map_zero,
        comp_zero, zero_comp])
    (fun n hn hn' f => by
      obtain ⟨f', hf'⟩ := LO.map_surjective ((α n).hom ≫ f ≫ β.inv)
      have := hvan₀ _ hv₀ n _ hn hn' (hys₀ n) f'
      rw [← cancel_epi (α n).hom, ← cancel_mono β.inv, Category.assoc, ← hf', comp_zero, zero_comp]
      exact (congrArg LO.map this).trans (LO.map_zero _ _))
    (fun a => by
      obtain ⟨a', ha'⟩ := LO.map_surjective (β.hom ≫ a ≫ β.inv)
      obtain ⟨b', rfl⟩ := hsur₀ a'
      refine ⟨i₁.inv ≫ LP.map b' ≫ i₁.hom, ?_⟩
      have hn : Q.map (LP.map b') = e.hom.app s₁ ≫ LO.map (F.map b') ≫ e.inv.app s₁ :=
        (NatIso.naturality_2 e b').symm
      rw [Functor.map_comp, Functor.map_comp, hn, ha']
      simp [β]
      rfl)
    ((α 1).inv ≫ LO.map g₀ ≫ β.hom)
    (fun h => hg₀' (LO.map_injective (by
      rw [LO.map_zero, ← cancel_epi (α 1).inv, ← cancel_mono β.hom, Category.assoc, h, comp_zero,
        zero_comp])))
    (fun f => by
      obtain ⟨f', hf'⟩ := LO.map_surjective ((α 1).hom ≫ f ≫ β.inv)
      obtain ⟨a, rfl⟩ := hg₁ f'
      refine ⟨β.inv ≫ LO.map a ≫ β.hom, ?_⟩
      rw [← cancel_epi (α 1).hom, ← cancel_mono β.inv, Category.assoc, ← hf']
      simp)
  let i : colourAt (qcohMonoidal hm pt) (y 1) ≅
      (𝟙_ (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm pt))))⟦(1 : ℤ)⟧ :=
    eqToIso (congrArg (fun F => F.obj (hoObj (y 1))) hLP.symm) ≪≫ γ 1
  exact ⟨v₁, y 1, i.hom ≫ ι, hz₁, hys 1, ⟨BinaryCofan.isColimitCompRightIso _ i.hom hι⟩⟩

include hx hxB in
/-- **The pushforward of the structure sheaf of the self-intersection of a point of the affine
line to the point is the sum of the unit and its shift by one.** -/
theorem unitPushforwardSplits_pointSelfIntersection :
    UnitPushforwardSplits hm (pointSelfIntersection hV o) := by
  have := animatedAlgebras.quasicategory k
  have hT := isEquivalence_toAnimated (k := k)
  obtain ⟨P, z, hz, hzP, hfP, hvP, g, hg, hg₀, hgen⟩ :=
    exists_isStronglyInitial_selfIntersection_affineLine hT hV hx hxB o
  let c : (dgPoints (pointSelfIntersection hV o) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(z, algebraVertex P), hzP.trans (congrArg ((toAnimated k).app _)
      (CoherentNerve.eq_vertexOf_obj (algebraVertex P)).symm)⟩
  let s : Prestack.point k ⟶ pointSelfIntersection hV o := ObjectProperty.homMk
    (InfinityCat.pathFibreProduct.lift (T := Over.mk (𝟙 _)) (𝟙 _) (𝟙 _) rfl)
  intro Γ adj
  exact unitPushforwardSplits_of_point hm s (c := c) (isStronglyInitial_dgPoint_of_point hT _ hz)
    rfl hfP hvP hg hg₀ hgen adj

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
