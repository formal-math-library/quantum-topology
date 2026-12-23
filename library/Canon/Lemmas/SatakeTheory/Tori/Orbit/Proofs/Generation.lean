import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ClassData
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ProductClosedPoint
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ColourRightAdjoint
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ThickIdeal

/-!
# Maps whose pushforwards generate

A family of maps to a prestack generates if pushforward preserves coproducts and every triangulated
property of sheaves on the target that is closed under direct summands and holds for all
pushforwards holds for all sheaves.  Such maps compose, and an affine left fibration with the
pushforward of its unit generating the unit has this property after every base change.

See more: Mathew, *The Galois group of a stable homotopy theory*, Section 3.3; Ben-Zvi, Francis
and Nadler, *Integral transforms and Drinfeld centers*, Proposition 3.10.

## Main definitions and results

* `SatakeTheory.IsGenerating`, with `SatakeTheory.IsGenerating.comp`;
* `SatakeTheory.isGenerating_of_isPullback`: base changes of affine left fibrations;
* `SatakeTheory.exists_isGenerating_prod`, `SatakeTheory.exists_isGenerating_derivedPoint`: the
  inclusion of `W` in `W × B`.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators InfinityFoundations DerivedGeometry DerivedGeometry.Prestack
open LanglandsSpectral LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {ι : Type*} {U : ι → Prestack k}
  {V T : Prestack k}

/-- A family of maps to a prestack is generating if the pullbacks have right adjoints that preserve
coproducts and every triangulated property of sheaves on the target that is closed under direct
summands and holds for the values of the right adjoints holds for all sheaves. -/
def IsGenerating (g : ∀ i, U i ⟶ V) : Prop :=
  ∃ (S : ∀ i, ColoursQCoh hm (U i) ⥤ ColoursQCoh hm V) (_ : ∀ i, pullbackColourMap hm (g i) ⊣ S i),
    (∀ i (J : Type u), PreservesColimitsOfShape (Discrete J) (S i)) ∧
    ∀ Q : ObjectProperty (ColoursQCoh hm V), Q.IsTriangulated → Q.IsStableUnderRetracts →
      (∀ i N, Q ((S i).obj N)) → ∀ M, Q M

variable {hm}

/-- Pushforward along an affine left fibration preserves coproducts. -/
theorem preservesCoproducts_affinePushforward {p : T ⟶ V} (hp : leftFibrations (Hom.points p))
    (ha : IsAffineMorphism (Hom.points p)) {S : ColoursQCoh hm T ⥤ ColoursQCoh hm V}
    (adj : pullbackColourMap hm p ⊣ S) (J : Type u) : PreservesColimitsOfShape (Discrete J) S := by
  obtain ⟨G, adjG, -, -, hG, -⟩ := exists_affinePushforward p (leftFibrations_dgPointsMap p hp)
    (isAffineMorphism_dgPointsMap p hp (isEquivalence_toAnimated k) ha)
    (underlyingQCat (qcohMonoidal hm V)).property (underlyingQCat (qcohMonoidal hm T)).property
  exact preservesCoproducts_colourRightAdjoint (C := qcohMonoidal hm V) (D := qcohMonoidal hm T)
    (isSymMonFunctor_pullback hm p) (isCocomplete_qcoh T) adjG hG adj J

/-- An equivalence is generating. -/
theorem isGenerating_of_isEquivalence {g : T ⟶ V} (hg : InfinityCat.IsEquivalence (Hom.points g)) :
    IsGenerating hm fun _ : Unit => g :=
  have := isEquivalence_pullbackColourMap hm g hg
  ⟨fun _ => _, fun _ => (pullbackColourMap hm g).asEquivalence.toAdjunction,
    fun _ _ => inferInstance, fun Q _ _ hQ M =>
      Q.prop_of_iso ((pullbackColourMap hm g).asEquivalence.unitIso.app M).symm (hQ ⟨⟩ _)⟩

/-- A generating family stays generating when its sources are replaced by equivalent ones. -/
theorem IsGenerating.precomp {U' : ι → Prestack k} {g : ∀ i, U i ⟶ V} (hg : IsGenerating hm g)
    (e : ∀ i, U' i ⟶ U i) (he : ∀ i, InfinityCat.IsEquivalence (Hom.points (e i))) :
    IsGenerating hm fun i => e i ≫ g i := by
  obtain ⟨S, adj, hS, h⟩ := hg
  have := fun i => isEquivalence_pullbackColourMap hm (e i) (he i)
  let E := fun i => (pullbackColourMap hm (e i)).asEquivalence
  exact ⟨fun i => (E i).inverse ⋙ S i, fun i => ((adj i).comp (E i).toAdjunction).ofNatIsoLeft
    (pullbackColourMapComp hm (e i) (g i)),
    fun i J => have := hS i J; comp_preservesColimitsOfShape _ _,
    fun Q hQ hQ' hN => h Q hQ hQ' fun i N =>
      Q.prop_of_iso ((S i).mapIso ((E i).unitIso.app N).symm) (hN i _)⟩

/-- **Generating maps compose.** -/
theorem IsGenerating.comp {f : ∀ i, U i ⟶ V} {g : V ⟶ T} (hf : IsGenerating hm f)
    (hg : IsGenerating hm fun _ : Unit => g) : IsGenerating hm fun i => f i ≫ g := by
  obtain ⟨S, adj, hS, h⟩ := hf
  obtain ⟨S', adj', hS', h'⟩ := hg
  refine ⟨fun i => S i ⋙ S' ⟨⟩, fun i => ((adj' ⟨⟩).comp (adj i)).ofNatIsoLeft
    (pullbackColourMapComp hm (f i) g),
    fun i J => have := hS i J; have := hS' ⟨⟩ J; comp_preservesColimitsOfShape _ _,
    fun Q hQ hQ' hN => h' Q hQ hQ' fun _ => ?_⟩
  let := (adj' ⟨⟩).rightAdjointCommShift ℤ
  have := (adj' ⟨⟩).commShift_of_leftAdjoint ℤ
  have : (S' ⟨⟩).IsTriangulated := (adj' ⟨⟩).isTriangulated_rightAdjoint
  exact h (Q.inverseImage (S' ⟨⟩)) inferInstance
    ⟨fun r h => Q.prop_of_retract (r.map (S' ⟨⟩)) h⟩ hN

/-- **Base changes of an affine left fibration are generating** if the pushforward of its unit
generates the unit. -/
theorem isGenerating_of_isPullback {P B Y Z : Prestack k} (p : P ⟶ B)
    (hp : leftFibrations (Hom.points p)) (ha : IsAffineMorphism (Hom.points p))
    {S : ColoursQCoh hm P ⥤ ColoursQCoh hm B} (adj : pullbackColourMap hm p ⊣ S)
    (hS : GeneratesUnit fun _ : Unit => S.obj (𝟙_ _)) (f : Z ⟶ B) {a : Y ⟶ P} {q : Y ⟶ Z}
    (w : a ≫ p = q ≫ f)
    (hsq : IsPullback (Hom.points a) (Hom.points q) (Hom.points p) (Hom.points f)) :
    IsGenerating hm fun _ : Unit => q := by
  have hql : leftFibrations (Hom.points q) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hsq hp
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base B
  have hqa : IsAffineMorphism (Hom.points q) :=
    ha.of_isPullback_over hp B.property (by rw [Hom.points_proj f]; exact Z.property) hsq
  obtain ⟨Γ, adjΓ, hΓ⟩ := exists_affineProjection hm q hql hqa
  obtain ⟨e, -, -, he⟩ := exists_baseChangeSquare hm p hp ha f w hsq
  refine ⟨fun _ => Γ, fun _ => adjΓ, fun _ => preservesCoproducts_affinePushforward hql hqa adjΓ,
    fun Q hQ hQ' hN M => ?_⟩
  have h : GeneratesUnit fun _ : Unit => Γ.obj (𝟙_ _) :=
    hS.map (pullbackColourMap hm f) fun _ => @asIso _ _ _ _ _ (he adj adjΓ (𝟙_ _)) ≪≫
      Γ.mapIso (Functor.Monoidal.εIso (pullbackColourMap hm a)).symm
  exact h.prop (fun _ => adjΓ) (fun _ => hΓ) Q hN M

omit [CharZero k] [Quasicategory (DGAlgebra k)] in
/-- The slice under a point over the ground field is trivially fibred over the algebras. -/
theorem rlp_monomorphisms_pointSlice_proj (B : Prestack k) (z : B.points _⦋0⦌)
    (hz : IsStronglyInitial (B.proj.app _ z)) :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (pointSlice B z).proj := by
  have := animatedAlgebras.quasicategory k
  have hid : leftFibrations (𝟙 (animatedAlgebras k : SSet.{u + 1})) :=
    MorphismProperty.id_mem SSet.leftHornInclusions.{u + 1}.rlp _
  have h : InfinityCat.IsEquivalence (pointSlice B z).proj :=
    ((Category.comp_id _).symm.trans (Hom.points_proj (pointSlice.toBase B z ≫ toPoint B))) ▸
      isEquivalence_points_pointSlice B z hz
  exact pathFibreProduct.rlp_monomorphisms_of_isEquivalenceOver (pointSlice B z).property hid
    (h.isEquivalenceOver (leftFibrations.isCoCartesianFibration (pointSlice B z).property)
      (leftFibrations.isCoCartesianFibration hid) (Category.comp_id _))

/-- **The inclusion of a factor.**  Let `z` be a point of `B` over the ground field such that the
slice under `z` is affine over `B` and the pushforward of its unit generates the unit.  Then every
prestack `W` has a generating map to `W × B`. -/
theorem exists_isGenerating_prod {B : Prestack k} (z : B.points _⦋0⦌)
    (hz : IsStronglyInitial (B.proj.app _ z))
    (ha : IsAffineMorphism (Hom.points (pointSlice.toBase B z)))
    {S : ColoursQCoh hm (pointSlice B z) ⥤ ColoursQCoh hm B}
    (adj : pullbackColourMap hm (pointSlice.toBase B z) ⊣ S)
    (hS : GeneratesUnit fun _ : Unit => S.obj (𝟙_ _)) (W : Prestack k) :
    ∃ c : W ⟶ Prestack.prod W B, IsGenerating hm fun _ : Unit => c := by
  have := animatedAlgebras.quasicategory k
  let p := pointSlice.toBase B z
  have hp : leftFibrations (Hom.points p) := pointSlice.leftFibrations_points B z
  let v := Prestack.prod.snd W B
  let Y := strictPullback v p hp
  let q : Y ⟶ Prestack.prod W B := strictPullback.fst v p hp
  have hsq := (strictPullback.isPullback_points v p hp).flip
  let e : Y ⟶ W := q ≫ Prestack.prod.fst W B
  have he : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (Hom.points e) :=
    MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
      (hsq.paste_vert (DerivedPoint.isPullback_points_prod W B).flip)
      (by rw [Hom.points_proj]; exact rlp_monomorphisms_pointSlice_proj B z hz)
  have := quasicategory_of_leftFibrations Y.property
  have := quasicategory_of_leftFibrations W.property
  have hf := fun n => he _ (MorphismProperty.monomorphisms.infer_property
    (∂Δ[n] : (Δ[n] : SSet.{u + 1}).Subcomplex).ι)
  obtain ⟨s₀, -, hs, -⟩ := exists_section_homotopy_over (Hom.points e) hf
  let s : W ⟶ Y := ObjectProperty.homMk (Over.homMk s₀ (by
    change s₀ ≫ Y.proj = W.proj
    rw [← Hom.points_proj e, reassoc_of% hs]))
  refine ⟨s ≫ q, IsGenerating.comp (isGenerating_of_isEquivalence
    ((isEquivalence_of_trivialFibration _ hf).of_comp_right ?_))
    (isGenerating_of_isPullback p hp ha adj hS v (strictPullback.condition v p hp).symm hsq)⟩
  change InfinityCat.IsEquivalence (s₀ ≫ Hom.points e)
  rw [hs]
  exact isEquivalence_of_isIso _

/-- **The derived point**: every prestack `W` has a generating map to its product with a derived
point. -/
theorem exists_isGenerating_derivedPoint {O : Prestack k} (D : DerivedPoint hm O) (W : Prestack k) :
    ∃ c : W ⟶ Prestack.prod W O, IsGenerating hm fun _ : Unit => c :=
  have ha := isAffineMorphism_pointSlice_toBase O D.point D.exists_initial
  exists_isGenerating_prod D.point D.initial_proj ha D.baseAdj
    (generatesUnit_of_unitTriangle D.baseTriangle (exists_affineProjection hm D.baseIncl
      (pointSlice.leftFibrations_points O D.point) ha).choose_spec.choose_spec) W

end SatakeTheory

end
