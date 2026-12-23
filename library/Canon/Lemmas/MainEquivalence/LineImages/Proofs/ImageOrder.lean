import Canon.Lemmas.MainEquivalence.LineImages.EquivalentImages
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.Transfer
import Canon.Lemmas.MainEquivalence.LineImages.TowerSections

/-!
# Direct images along several affine lines in either order

Direct images along two families of affine spaces over the same base can be taken in either order.
We complete one affine line by a point at infinity.  Then its direct image is an adjoint functor,
which commutes with direct images along the other lines.

## Main results

* `SatakeTheory.MainEquivalence.exists_lineImage_iso`: a line and a family of affine spaces.
* `SatakeTheory.MainEquivalence.exists_towerImage_iso`: two families of affine spaces.
-/

noncomputable section

universe u

open CategoryTheory Limits LanglandsSpectral SatakeTheory.OneLabel
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack (deRhamMap pointsMap leftFibrations_pointsMap_elementsProj)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- Two functors that agree with others on an extension. -/
theorem nonempty_iso_of_extension {A B P Q U V W Y : Type*} [Category* A] [Category* B]
    [Category* P] [Category* Q] [Category* U] [Category* V] [Category* W] [Category* Y]
    {E : A ⥤ P} {z : P ⥤ A} (e : E ⋙ z ≅ 𝟭 A) {m : P ⥤ Q} {z' : Q ⥤ B} {l : A ⥤ B}
    (i : m ⋙ z' ≅ z ⋙ l) {R : Q ⥤ U} {j : U ⥤ V} {R' : B ⥤ V} (i' : R ⋙ j ≅ z' ⋙ R')
    {F : U ⥤ W} {F' : Q ⥤ Y} {S : Y ⥤ W} (c : R ⋙ F ≅ F' ⋙ S) {G : P ⥤ Y} (c' : m ⋙ F' ≅ G)
    {T : A ⥤ Y} (h : E ⋙ G ≅ (E ⋙ z) ⋙ T) {T' : V ⥤ W}
    (h' : ((E ⋙ m) ⋙ R) ⋙ F ≅ (((E ⋙ m) ⋙ R) ⋙ j) ⋙ T') : Nonempty (l ⋙ R' ⋙ T' ≅ T ⋙ S) :=
  let a : (E ⋙ m) ⋙ z' ≅ l := Functor.isoWhiskerLeft E i ≪≫ Functor.isoWhiskerRight e l
  let b : (E ⋙ m) ⋙ F' ≅ T := Functor.isoWhiskerLeft E c' ≪≫ h ≪≫ Functor.isoWhiskerRight e T
  let d : ((E ⋙ m) ⋙ R) ⋙ j ≅ l ⋙ R' :=
    Functor.isoWhiskerLeft (E ⋙ m) i' ≪≫ Functor.isoWhiskerRight a R'
  ⟨Functor.isoWhiskerRight d.symm T' ≪≫ h'.symm ≪≫ Functor.isoWhiskerLeft (E ⋙ m) c ≪≫
    Functor.isoWhiskerRight b S⟩

/-- Pullback along an isomorphism. -/
theorem isEquivalence_colourPullback_of_inverse {X Y : ClassicalPrestack k}
    {l : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} {m : Y.toBasedCategory ⥤ᵇ X.toBasedCategory}
    (h : l.comp m = BasedFunctor.id _) (h' : m.comp l = BasedFunctor.id _) :
    (colourPullback (deRhamMap l)).IsEquivalence := by
  obtain ⟨i⟩ := nonempty_colourPullback_deRhamMap_id X
  obtain ⟨j⟩ := nonempty_colourPullback_deRhamMap_id Y
  exact .mk' (colourPullback (deRhamMap m))
    (j.symm ≪≫ eqToIso ((congrArg (fun f => colourPullback (deRhamMap f)) h').symm.trans
      (colourPullback_deRhamMap_comp m l)))
    (eqToIso ((colourPullback_deRhamMap_comp l m).symm.trans
      (congrArg (fun f => colourPullback (deRhamMap f)) h)) ≪≫ i)

/-- Direct images of sheaves that vanish at infinity. -/
theorem nonempty_pushforward_iso_lineImage {X : ClassicalPrestack k} {F}
    (hF : IsPushforward (timesFunctorProj X (unionLine k).points) F) {D : Type*} [Category* D]
    {T : D ⥤ sheafColours (timesFunctor X (unionLine k).points).deRham}
    (hT : ∀ K, (unionLine k).vanishesAtInfinity X (T.obj K)) :
    Nonempty (T ⋙ F ≅
      (T ⋙ colourPullback (deRhamMap (timesFunctorIncl X ((unionLine k).chart 0)))) ⋙
        lineImage X) := by
  obtain ⟨ζ, hζ⟩ := (isLineImage_lineImage X).exists_natTrans hT
  obtain ⟨i⟩ := hF.nonempty_iso (fun _ => trivial) hζ
  exact ⟨i.symm⟩

/-- Direct images along maps that are isomorphic. -/
theorem nonempty_pushforward_comp {V W Y : ClassicalPrestack k}
    {m : V.toBasedCategory ⥤ᵇ W.toBasedCategory} {m' : W.toBasedCategory ⥤ᵇ V.toBasedCategory}
    (h : m.comp m' = BasedFunctor.id _) (h' : m'.comp m = BasedFunctor.id _)
    {p : W.toBasedCategory ⥤ᵇ Y.toBasedCategory} {F F'} (hF : IsPushforward p F)
    (hF' : IsPushforward (m.comp p) F') : Nonempty (colourPullback (deRhamMap m) ⋙ F' ≅ F) := by
  have := isEquivalence_colourPullback_of_inverse h h'
  let K := colourPullback (deRhamMap m)
  exact (hF'.comap (K := K) (U := K) (T := 𝟭 _) (z' := 𝟭 _) (R' := K ⋙ F') (Iso.refl K)
    (eqToIso (colourPullback_deRhamMap_comp m p).symm) (Iso.refl _)).unique hF
      ⟨fun _ _ => Function.bijective_id, fun _ => ⟨_, trivial, ⟨Iso.refl _⟩⟩⟩

/-- **Direct images along a line and along a family of affine spaces** in either order. -/
theorem exists_lineImage_iso (X : ClassicalPrestack k) (r : ℕ) :
    ∃ (l : (affineTower (timesFunctor X (forget (CommAlgCat.{u} k))) r).toBasedCategory ⥤ᵇ
        (timesFunctor (affineTower X r) (forget (CommAlgCat.{u} k))).toBasedCategory)
      (l' : (timesFunctor (affineTower X r) (forget (CommAlgCat.{u} k))).toBasedCategory ⥤ᵇ
        (affineTower (timesFunctor X (forget (CommAlgCat.{u} k))) r).toBasedCategory),
      l.comp l' = BasedFunctor.id _ ∧ l'.comp l = BasedFunctor.id _ ∧
        l'.comp (affineTowerProj _ r) = timesFunctorMap _ (affineTowerProj X r) ∧
          Nonempty (colourPullback (deRhamMap l) ⋙ towerImage _ r ⋙ lineImage X ≅
            lineImage (affineTower X r) ⋙ towerImage X r) := by
  let L := unionLine k
  let A := forget (CommAlgCat.{u} k)
  let Y := affineTower X r
  let q := affineTowerProj X r
  let f := timesFunctorProj X L.points
  let j := timesFunctorIncl X (L.chart 0)
  let jY := timesFunctorIncl Y (L.chart 0)
  let z := L.lineSection 1 (CompletedLine.zeroSection X)
  obtain ⟨l, l', h₁, h₂, ⟨h₃, h₄⟩, h₅, -⟩ := exists_inverse_of_isPullback
    (isPullback_affineTowerMap (timesFunctorProj X A) r).flip (isPullback_timesFunctorMap q A)
  obtain ⟨m, m', g₁, g₂, ⟨g₃, g₄⟩, -⟩ := exists_inverse_of_isPullback
    (isPullback_affineTowerMap f r).flip (isPullback_timesFunctorMap q L.points)
  have e₀ : jY.comp (timesFunctorMap L.points q) = (timesFunctorMap A q).comp j :=
    based_ext (timesFunctorIncl_comp_map q (L.chart 0))
  have e₁ : (affineTowerMap j r).comp m = l.comp jY :=
    ext_of_isPullback (isPullback_timesFunctorMap q L.points)
      ((congrArg (affineTowerMap j r).comp g₃).trans ((affineTowerMap_comp_proj j r).trans
        ((congrArg (fun F => F.comp j) h₃).symm.trans (congrArg l.comp e₀).symm)))
      ((congrArg (affineTowerMap j r).comp g₄).trans
        ((affineTowerMap_comp j f r).symm.trans h₄.symm))
  have e₂ : (affineTowerMap z r).comp m = L.lineSection 1 (CompletedLine.zeroSection Y) :=
    ext_of_isPullback (isPullback_timesFunctorMap q L.points)
      ((congrArg (affineTowerMap z r).comp g₃).trans ((affineTowerMap_comp_proj z r).trans
        (CompletedLine.lineSection_zeroSection_comp q 1).symm))
      ((congrArg (affineTowerMap z r).comp g₄).trans ((affineTowerMap_comp z f r).symm.trans
        (affineTowerMap_id X r)))
  obtain ⟨E, hE, ⟨e⟩⟩ := (CompletedLine.isEquivalenceOnto_chart (L := L) Y).exists_lift
    (C := 𝟭 _) fun _ => trivial
  let G := E ⋙ colourPullback (deRhamMap m)
  let T := G ⋙ towerImage (timesFunctor X L.points) r
  have e₃ : colourPullback (deRhamMap m) ⋙ colourPullback (deRhamMap (affineTowerMap z r)) =
      colourPullback (deRhamMap (L.lineSection 1 (CompletedLine.zeroSection Y))) :=
    (colourPullback_deRhamMap_comp (affineTowerMap z r) m).symm.trans
      (congrArg (fun ρ => colourPullback (deRhamMap ρ)) e₂)
  have e₄ : colourPullback (deRhamMap m) ⋙ colourPullback (deRhamMap (affineTowerMap j r)) =
      colourPullback (deRhamMap jY) ⋙ colourPullback (deRhamMap l) :=
    (colourPullback_deRhamMap_comp (affineTowerMap j r) m).symm.trans
      ((congrArg (fun ρ => colourPullback (deRhamMap ρ)) e₁).trans
        (colourPullback_deRhamMap_comp l jY))
  obtain ⟨i₀⟩ := nonempty_towerImage_comp z r
  have hT (K) : L.vanishesAtInfinity X (T.obj K) :=
    (isZero_towerImage ((show IsZero _ from hE K).of_iso ((eqToIso e₃).app (E.obj K)))).of_iso
      (i₀.app (G.obj K))
  have hf := isUniversallyLeftAdjointable_timesFunctorProj X
  have hf' : SSet.leftFibrations (pointsMap f) := leftFibrations_pointsMap_elementsProj _ _
  obtain ⟨F, hF⟩ := exists_isPushforward hf
  obtain ⟨FY, hFY⟩ := exists_isPushforward (isUniversallyLeftAdjointable_timesFunctorProj Y)
  obtain ⟨F', hF'⟩ := exists_isPushforward (isUniversallyLeftAdjointable_baseChange
    (affineTowerMap_comp_proj f r).symm hf hf' (isPullback_affineTowerMap f r).flip).1
  obtain ⟨i₁⟩ := nonempty_towerImage_pushforward hf hf' hF r hF'
  obtain ⟨i₂⟩ := nonempty_pushforward_comp g₁ g₂ hFY (g₄.symm ▸ hF')
  obtain ⟨i₃⟩ := nonempty_pushforward_iso_lineImage hFY hE
  obtain ⟨i₄⟩ := nonempty_pushforward_iso_lineImage hF hT
  obtain ⟨i₅⟩ := nonempty_towerImage_comp j r
  exact ⟨l, l', h₁, h₂, h₅, nonempty_iso_of_extension e (eqToIso e₄) i₅ i₁ i₂ i₃ i₄⟩

/-- **Direct images along two families of affine spaces** in either order. -/
theorem exists_towerImage_iso (X : ClassicalPrestack k) (r : ℕ) : ∀ n,
    ∃ (l : (affineTower (affineTower X n) r).toBasedCategory ⥤ᵇ
        (affineTower (affineTower X r) n).toBasedCategory)
      (l' : (affineTower (affineTower X r) n).toBasedCategory ⥤ᵇ
        (affineTower (affineTower X n) r).toBasedCategory),
      l.comp l' = BasedFunctor.id _ ∧ l'.comp l = BasedFunctor.id _ ∧
        l'.comp (affineTowerProj _ r) = affineTowerMap (affineTowerProj X r) n ∧
          Nonempty (colourPullback (deRhamMap l) ⋙ towerImage _ r ⋙ towerImage X n ≅
            towerImage (affineTower X r) n ⋙ towerImage X r)
  | 0 => by
    obtain ⟨i⟩ := nonempty_colourPullback_deRhamMap_id (affineTower X r)
    exact ⟨BasedFunctor.id _, BasedFunctor.id _, rfl, rfl, rfl,
      ⟨Functor.isoWhiskerRight i (towerImage X r)⟩⟩
  | n + 1 => by
    obtain ⟨l, l', h₁, h₂, h₃, ⟨i⟩⟩ := exists_towerImage_iso X r n
    obtain ⟨m, m', g₁, g₂, g₃, ⟨j⟩⟩ := exists_lineImage_iso (affineTower X n) r
    obtain ⟨c⟩ := nonempty_lineImage_comp l (isLineImage_lineImage _) (isLineImage_lineImage _)
    let A := forget (CommAlgCat.{u} k)
    have t₁ : (timesFunctorMap A l).comp (timesFunctorMap A l') = BasedFunctor.id _ :=
      (timesFunctorMap_comp l l').symm.trans
        ((congrArg (timesFunctorMap A) h₁).trans (timesFunctorMap_id A _))
    have t₂ : (timesFunctorMap A l').comp (timesFunctorMap A l) = BasedFunctor.id _ :=
      (timesFunctorMap_comp l' l).symm.trans
        ((congrArg (timesFunctorMap A) h₂).trans (timesFunctorMap_id A _))
    refine ⟨m.comp (timesFunctorMap A l), (timesFunctorMap A l').comp m', ?_, ?_,
      (congrArg (timesFunctorMap A l').comp g₃).trans ((timesFunctorMap_comp l' _).symm.trans
        (congrArg (timesFunctorMap A) h₃)), ⟨?_⟩⟩
    · change m.comp (((timesFunctorMap A l).comp (timesFunctorMap A l')).comp m') = _
      rw [t₁]
      exact g₁
    · change (timesFunctorMap A l').comp ((m'.comp m).comp (timesFunctorMap A l)) = _
      rw [g₂]
      exact t₂
    exact Functor.isoWhiskerRight (eqToIso (colourPullback_deRhamMap_comp m _))
        (towerImage _ r ⋙ towerImage X (n + 1)) ≪≫
      Functor.isoWhiskerLeft (colourPullback (deRhamMap (timesFunctorMap A l)))
        (Functor.isoWhiskerRight j (towerImage X n)) ≪≫
      Functor.isoWhiskerRight c.symm (towerImage _ r ⋙ towerImage X n) ≪≫
      Functor.isoWhiskerLeft (lineImage _) i

end SatakeTheory.MainEquivalence

end
