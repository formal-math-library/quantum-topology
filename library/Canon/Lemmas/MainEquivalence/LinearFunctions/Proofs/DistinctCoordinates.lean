import Canon.Lemmas.InfinityCat.PathFibreProduct.StrictCones
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.DistinctValues
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.SpreadMapAffine
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.CoordinatesOfLifts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.FibreProductEquivalences

/-!
# Coordinates near distinct points

Let `f : Z ⟶ B` be an affine map of derived stacks.  Near a tuple of distinct points of a curve a
map to `B` is the family of its values at the points, and its lifts along `f` are families of lifts
of the values.  So coordinates for `f` at each of the points are coordinates for the lifts.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `MainEquivalence.isPointwiseEquivalence_lifts`: lifts near distinct points.
* `MainEquivalence.hasCoordinates_spreadMap`: their coordinates.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor
  InfinityCat
open Limits (Fan productIsProduct)

noncomputable section

namespace MainEquivalence

/-- Pullbacks of equivalent left fibrations are equivalent. -/
theorem isPointwiseEquivalence_of_isPullback {k : Type u} [CommRing k]
    {X V X' V' U S S' : Prestack k} {f : X ⟶ V} {f' : X' ⟶ V'}
    (hf : SSet.leftFibrations (Hom.points f))
    (hf' : SSet.leftFibrations (Hom.points f')) {x : X ⟶ X'} (hx : IsPointwiseEquivalence x)
    {v : V ⟶ V'} (hv : IsPointwiseEquivalence v) (h : f ≫ v = x ≫ f') {g : U ⟶ V} {a : S ⟶ X}
    {b : S ⟶ U} (sq : IsPullback (Hom.points a) (Hom.points b) (Hom.points f) (Hom.points g))
    {a' : S' ⟶ X'} {b' : S' ⟶ U}
    (sq' : IsPullback (Hom.points a') (Hom.points b') (Hom.points f') (Hom.points (g ≫ v)))
    {e : S ⟶ S'} (ha : e ≫ a' = a ≫ x) (hb : e ≫ b' = b) : IsPointwiseEquivalence e := by
  obtain ⟨θ, hθ, h₁, h₂, h₃⟩ := exists_isPointwiseEquivalence_of_comm (g := g) (g' := g ≫ v) hx
    (isPointwiseEquivalence_id U) hv h (Category.id_comp _).symm
  have w : a ≫ f = b ≫ g := ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)
  have w' : a' ≫ f' = b' ≫ g ≫ v := ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq'.w)
  have hw : e ≫ a' ≫ f' = (a ≫ f) ≫ v := by rw [reassoc_of% ha, ← h, Category.assoc]
  have key : e ≫ fibreProduct.lift a' b' w' = fibreProduct.lift a b w ≫ θ := by
    refine fibreProduct.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, fibreProduct.lift_fst, Category.assoc, h₁, fibreProduct.lift_fst_assoc,
        ha]
    · rw [Category.assoc, fibreProduct.lift_snd, Category.assoc, h₂, Category.comp_id,
        fibreProduct.lift_snd, hb]
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fibreProduct.lift_path _ _ _)).trans
        (Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₃)).symm))
      refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (fibreProduct.lift_path a b w))).symm
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (SSet.VerticalPath.refl_map _ (Over.w v.hom)))).symm
      exact (Category.assoc _ _ _).symm.trans ((congrArg (fun m : S ⟶ V' => Hom.points m ≫
        SSet.VerticalPath.refl V'.obj.hom) hw).trans (Category.assoc _ _ _))
  refine (isPointwiseEquivalence_lift_left hf' sq' w').of_comp_right ?_
  rw [key]
  exact (isPointwiseEquivalence_lift_left hf sq w).comp hθ

/-- A map into a product followed by a product of maps. -/
theorem prodLift_comp_prodMap {k : Type u} [Field k] {V A A' D D' : Prestack k} (a : V ⟶ A)
    (d : V ⟶ D) (f : A ⟶ A') (g : D ⟶ D') :
    prod.lift a d ≫ prod.map f g = prod.lift (a ≫ f) (d ≫ g) := by
  rw [prod.map, comp_prodLift, ← Category.assoc, ← Category.assoc, prod.lift_fst, prod.lift_snd]

section Lifts

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {B Z : Prestack k}
  {f : Z ⟶ B} {K : Type u}

/-- Over tuples of distinct points composition with a map is a base change. -/
theorem isPullback_distinctSpreadMap : IsPullback (distinctSpreadMap X f K)
    (distinctSpreadInclusion X Z K) (distinctSpreadInclusion X B K) (spreadMap X f K) := by
  have h (Z : Prestack k) := isPullback_of_points
    (subprestack.isPullback_map distinctPoints_closed (spreadProj X Z K))
  refine .of_right ?_ (distinctSpreadMap_inclusion X f K) (h B)
  rw [distinctSpreadMap_proj, spreadMap_proj]
  exact h Z

variable [CharZero k] [IsSeparated X.hom] [Finite K] (hf : SSet.leftFibrations (Hom.points f))
  (hZ : IsDerivedStack Z.obj) (hB : IsDerivedStack B.obj)

include hf hZ hB in
/-- **Near distinct points** lifts of a map are families of lifts of its values. -/
theorem isPointwiseEquivalence_lifts {T W S : Prestack k} {t : T ⟶ spreadPrestack X B K}
    {d : T ⟶ distinctTuples X K} (hd : t ≫ spreadProj X B K = d ≫ distinctInclusion X K)
    {w : W ⟶ T} {q : K → (W ⟶ Z)} (hW : IsUniversalLifts f (fun i => t ≫ entryValue X B i) w q)
    {s : S ⟶ T} {s' : S ⟶ spreadPrestack X Z K} (sq : IsPullback s' s (spreadMap X f K) t)
    {e : S ⟶ W} (he : e ≫ w = s) (he' : ∀ i, e ≫ q i = s' ≫ entryValue X Z i) :
    IsPointwiseEquivalence e := by
  have := hasFiniteProducts_prestack k
  have hB' := productIsProduct fun _ : K => B
  obtain ⟨Z', f', z, hz, hf', -⟩ := exists_isUniversalLifts hf (Limits.Pi.π fun _ : K => B)
  obtain ⟨hZ'⟩ := hz.nonempty_isLimit hB'
  let b := hB'.lift (Fan.mk _ fun i => distinctSpreadInclusion X B K ≫ entryValue X B i)
  let b' := hZ'.lift (Fan.mk _ fun i => distinctSpreadInclusion X Z K ≫ entryValue X Z i)
  have hb (i) : b ≫ Limits.Pi.π _ i = distinctSpreadInclusion X B K ≫ entryValue X B i :=
    hB'.fac _ ⟨i⟩
  have hb' (i) : b' ≫ z i = distinctSpreadInclusion X Z K ≫ entryValue X Z i := hZ'.fac _ ⟨i⟩
  have sqB := isPullback_of_points
    (subprestack.isPullback_map distinctPoints_closed (spreadProj X B K))
  have sqf := isPullback_distinctSpreadMap X (f := f) (K := K)
  let t' : T ⟶ distinctSpread X B K := sqB.lift d t hd.symm
  have ht : t' ≫ distinctSpreadInclusion X B K = t := sqB.lift_snd _ _ _
  have ht' : t' ≫ distinctSpreadProj X B K = d := sqB.lift_fst _ _ _
  let σ : S ⟶ distinctSpread X Z K := sqf.lift (s ≫ t') s' (by rw [Category.assoc, ht, sq.w])
  have hσ : σ ≫ distinctSpreadMap X f K = s ≫ t' := sqf.lift_fst _ _ _
  have hσ' : σ ≫ distinctSpreadInclusion X Z K = s' := sqf.lift_snd _ _ _
  have sqS : IsPullback σ s (distinctSpreadMap X f K) t' :=
    .of_right (by rwa [hσ', ht]) hσ sqf.flip
  have hv (i) : t ≫ entryValue X B i = (t' ≫ b) ≫ Limits.Pi.π _ i := by
    rw [Category.assoc, hb, reassoc_of% ht]
  obtain ⟨ζ, ⟨hζ, hζ'⟩, -⟩ := hz.existsUnique (w ≫ t' ≫ b) q fun i => by
    rw [hW.comm, hv, Category.assoc, Category.assoc, Category.assoc]
  simp only [hv] at hW
  have sqW : IsPullback (prod.lift ζ (w ≫ d)) w (prod.map f' (𝟙 _))
      (t' ≫ prod.lift b (distinctSpreadProj X B K)) := by
    refine .of_right (h₁₂ := prod.fst _ _) (v₁₃ := f') (h₂₂ := prod.fst _ _) ?_ ?_
      (isPullback_of_points (isPullback_prodMap_fst f' _)).flip
    · rw [prod.lift_fst, Category.assoc, prod.lift_fst]
      exact hW.isPullback hz hζ hζ'
    · rw [prodLift_comp_prodMap, comp_prodLift, comp_prodLift, hζ, Category.comp_id, ht']
  have hm := leftFibrations_spreadMap X hf K
  have hm' : SSet.leftFibrations (Hom.points (distinctSpreadMap X f K)) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
      (isPullback_points_of_isPullback hm sqf).flip hm
  have hF : SSet.leftFibrations (Hom.points (prod.map f' (𝟙 (distinctTuples X K)))) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
      (isPullback_prodMap_fst f' _).flip hf'
  refine isPointwiseEquivalence_of_isPullback hm' hF
    (isPointwiseEquivalence_distinctSpread hZ hZ') (isPointwiseEquivalence_distinctSpread hB hB')
    ?_ (isPullback_points_of_isPullback hm' sqS.flip).flip
    (isPullback_points_of_isPullback hF sqW.flip).flip ?_ he
  · rw [prodLift_comp_prodMap, comp_prodLift, distinctSpreadMap_proj, Category.comp_id]
    refine congrArg (prod.lift · _) (hB'.hom_ext fun ⟨i⟩ => ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hb i)).trans ?_)
    rw [← Category.assoc, distinctSpreadMap_inclusion, Category.assoc, spreadMap_entryValue,
      ← Category.assoc]
    refine (congrArg (· ≫ f) (hb' i)).symm.trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (b' ≫ ·) (hz.comm i)).trans (Category.assoc _ _ _).symm
  · rw [comp_prodLift, comp_prodLift, reassoc_of% he, ← distinctSpreadMap_proj X f,
      reassoc_of% hσ, ht']
    refine congrArg (prod.lift · _) (hZ'.hom_ext fun ⟨i⟩ => ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (e ≫ ·) (hζ' i)).trans ?_)
    refine (he' i).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (congrArg (σ ≫ ·) (hb' i)).symm
    rw [← Category.assoc, hσ']

end Lifts

attribute [local instance] additiveColours monoidalPreadditive_colours additive_colourPullback

variable {k : Type u} [Field k] [CharZero k] {B Z P : Prestack k} {f : Z ⟶ B}
  (hf : SSet.leftFibrations (Hom.points f)) (ha : IsAffineMorphism (Hom.points f)) {p : P ⟶ B}
  {J : Type u}

include ha in
/-- **Coordinates near distinct points.** -/
theorem hasCoordinates_spreadMap (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom]
    [SmoothOfRelativeDimension 1 X.hom] (hZ : IsDerivedStack Z.obj) (hB : IsDerivedStack B.obj)
    {x : J → End (𝟙_ (sheafColours (strictPullback p f hf)))}
    (hx : HasCoordinates (colourPullback (strictPullback.fst p f hf)) x) {K : Type u} [Finite K]
    {T : Prestack k} {t : T ⟶ spreadPrestack X B K} {d : T ⟶ distinctTuples X K}
    (hd : t ≫ spreadProj X B K = d ≫ distinctInclusion X K) {a : K → (T ⟶ P)}
    (hta : ∀ i, a i ≫ p = t ≫ entryValue X B i)
    {q : K → (strictPullback t (spreadMap X f K) (leftFibrations_spreadMap X hf K) ⟶
      strictPullback p f hf)}
    (hq : ∀ i, q i ≫ strictPullback.fst p f hf = strictPullback.fst t _ _ ≫ a i)
    (hq' : ∀ i, q i ≫ strictPullback.snd p f hf = strictPullback.snd t _ _ ≫ entryValue X Z i) :
    HasCoordinates (colourPullback (strictPullback.fst t (spreadMap X f K)
      (leftFibrations_spreadMap X hf K))) fun i : J × K =>
        mapUnit (colourPullback (q i.2)) (x i.1) := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base B
  have sq := (strictPullback.isPullback_points p f hf).flip
  have hg : SSet.leftFibrations (Hom.points (strictPullback.fst p f hf)) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) sq hf
  have hg' : IsAffineMorphism (Hom.points (strictPullback.fst p f hf)) :=
    ha.of_isPullback_over hf B.property (by rw [Hom.points_proj p]; exact P.property) sq
  obtain ⟨W, w, r, hW, -, h⟩ := exists_isUniversalLifts hg a
  obtain ⟨h₁, h₂⟩ := h hg' hx
  obtain ⟨e, ⟨he, he'⟩, -⟩ := hW.existsUnique _ q hq
  have hW' := hW.of_isPullback (isPullback_of_points sq.flip)
  simp only [hta] at hW'
  have := isEquivalence_colourPullback (isPointwiseEquivalence_lifts X hf hZ hB hd hW'
    (isPullback_of_points (strictPullback.isPullback_points t _ _)).flip he fun i => by
      rw [reassoc_of% he', hq'])
  have h₃ := (h₂.comp_pullback h₁ he (hasCoordinates_of_isEquivalence PEmpty.elim)).reindex
    (Equiv.sumEmpty _ _).symm
  refine (congrArg (HasCoordinates _) (funext fun i => ?_)).mp h₃
  exact mapUnit_colourPullback (he' i.2) _

end MainEquivalence

end
