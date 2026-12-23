import Canon.Lemmas.LanglandsTheory.Tori.PointId
import Canon.Lemmas.MainEquivalence.Centre.Proofs.HalfTwistedCentre
import Canon.Lemmas.MainEquivalence.Contraction.Proofs.TwistedExtension
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.AffineFibres
import Canon.Lemmas.MainEquivalence.Lines.GerbeLoci
import Canon.Lemmas.MainEquivalence.Lines.GerbeSquares
import Canon.Lemmas.MainEquivalence.UniversalPoints.LinesOverParts

/-!
# Direct images over a part of the base that a smaller part reaches

Let a part of the points of a prestack be reached by a smaller one, smooth locally. Then crystals on
the first part are those on the second one, also on gerbes of square roots, and direct images to the
first part are seen on the second one.

## Main results

* `CategoryTheory.exists_couniversal_of_localisation`
* `SatakeTheory.MainEquivalence.nonempty_pullbackCrystals_comp_iso`: composites of pullbacks.
* `SatakeTheory.MainEquivalence.isEquivalence_pullbackCrystals_of_coversLocus`
* `SatakeTheory.MainEquivalence.exists_couniversal_of_smaller_part`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory (areNaturallyEquivalent_underlyingPullback_deRhamMap)
open SatakeTheory.OneLabel (ZeroOver)

/-- **Couniversal maps are seen after localisation.** -/
theorem CategoryTheory.exists_couniversal_of_localisation {𝒞 𝒞' 𝒟 𝒟' ℰ ℰ' : Type*} [Category* 𝒞]
    [Category* 𝒞'] [Category* 𝒟] [Category* 𝒟'] [Category* ℰ] [Category* ℰ'] {P : 𝒞 ⥤ ℰ} {Q : 𝒟 ⥤ ℰ}
    {P' : 𝒞' ⥤ ℰ'} {Q' : 𝒟' ⥤ ℰ'} {H : 𝒞 ⥤ 𝒞'} {I : 𝒟 ⥤ 𝒟'} {J : ℰ ⥤ ℰ'} [I.Full] [I.Faithful]
    [J.Full] [J.Faithful] (i : Q ⋙ J ≅ I ⋙ Q') (j : P ⋙ J ≅ H ⋙ P') {𝒯 : ObjectProperty 𝒞}
    {𝒯' : ObjectProperty 𝒞'} (h𝒯 : ∀ S, 𝒯 S → 𝒯' (H.obj S))
    (hH : ∀ S', 𝒯' S' → ∃ S, 𝒯 S ∧ Nonempty (H.obj S ≅ S') ∧
      ∀ A, Function.Bijective (H.map : (A ⟶ S) → _))
    {F : 𝒞} {Y : 𝒟} (c : ∀ S, 𝒯 S → ((F ⟶ S) ≃ (Q.obj Y ⟶ P.obj S)))
    (hc : ∀ {S S'} (hS : 𝒯 S) (hS' : 𝒯 S') (g : F ⟶ S) (m : S ⟶ S'),
      c S' hS' (g ≫ m) = c S hS g ≫ P.map m)
    (h : ∀ c' : ∀ S, 𝒯' S → ((H.obj F ⟶ S) ≃ (Q'.obj (I.obj Y) ⟶ P'.obj S)),
      (∀ {S S'} (hS : 𝒯' S) (hS' : 𝒯' S') (g : H.obj F ⟶ S) (m : S ⟶ S'),
        c' S' hS' (g ≫ m) = c' S hS g ≫ P'.map m) →
      ∃ ε : Q'.obj (I.obj Y) ⟶ P'.obj (H.obj F),
        (∀ K, Function.Bijective fun φ : K ⟶ I.obj Y => Q'.map φ ≫ ε) ∧
          ∀ S hS (g : H.obj F ⟶ S), ε ≫ P'.map g = c' S hS g) :
    ∃ ε : Q.obj Y ⟶ P.obj F, (∀ K, Function.Bijective fun φ : K ⟶ Y => Q.map φ ≫ ε) ∧
      ∀ S hS (g : F ⟶ S), ε ≫ P.map g = c S hS g := by
  choose M hM a hM' using hH
  let b (S) (hS : 𝒯' S) : (H.obj F ⟶ S) ≃ (F ⟶ M S hS) :=
    (a S hS).some.symm.homToEquiv.trans (Equiv.ofBijective _ (hM' S hS F)).symm
  let c' (S) (hS : 𝒯' S) : (H.obj F ⟶ S) ≃ (Q'.obj (I.obj Y) ⟶ P'.obj S) :=
    (b S hS).trans ((c _ (hM S hS)).trans ((Functor.FullyFaithful.ofFullyFaithful J).homEquiv.trans
      ((i.app Y).homCongr (j.app _ ≪≫ P'.mapIso (a S hS).some))))
  have hc' {S : 𝒞} {S' : 𝒞'} (hS : 𝒯 S) (hS' : 𝒯' S') (u : F ⟶ S) (n : H.obj S ⟶ S') :
      c' S' hS' (H.map u ≫ n) =
        i.inv.app Y ≫ J.map (c S hS u) ≫ j.hom.app S ≫ P'.map n := by
    obtain ⟨v, hv⟩ := (hM' S' hS' S).2 (n ≫ (a S' hS').some.inv)
    have h₁ : b S' hS' (H.map u ≫ n) = u ≫ v :=
      (Equiv.symm_apply_eq (Equiv.ofBijective _ (hM' S' hS' F))).2 ((Category.assoc _ _ _).trans
        ((congrArg (H.map u ≫ ·) hv.symm).trans (H.map_comp u v).symm))
    have h₂ : n = H.map v ≫ (a S' hS').some.hom := by simp [hv]
    have h₃ := j.hom.naturality v
    simp only [Functor.comp_map] at h₃
    change i.inv.app Y ≫ J.map (c _ (hM S' hS') (b S' hS' (H.map u ≫ n))) ≫ j.hom.app _ ≫
      P'.map _ = _
    rw [h₁, hc hS, J.map_comp, Category.assoc, reassoc_of% h₃, ← P'.map_comp, ← h₂]
  obtain ⟨ε', h₁, h₂⟩ := h c' fun {S S'} hS hS' g m => by
    obtain ⟨u, hu⟩ := (hM' S hS F).2 (g ≫ (a S hS).some.inv)
    have h₁ : g = H.map u ≫ (a S hS).some.hom := by simp [hu]
    rw [h₁, Category.assoc, hc' (hM S hS), hc' (hM S hS)]
    simp
  obtain ⟨ε, hε⟩ := J.map_surjective (i.hom.app Y ≫ ε' ≫ j.inv.app F)
  refine ⟨ε, fun K => ?_, fun S hS g => J.map_injective ?_⟩
  · have h₃ (φ : K ⟶ Y) :
        J.map (Q.map φ ≫ ε) = i.hom.app K ≫ (Q'.map (I.map φ) ≫ ε') ≫ j.inv.app F := by
      have h := i.hom.naturality φ
      simp only [Functor.comp_map] at h
      rw [J.map_comp, hε, reassoc_of% h, Category.assoc]
    have h₄ := ((i.app K).symm.homCongr (j.app F).symm).bijective.comp
      ((h₁ (I.obj K)).comp (Functor.FullyFaithful.map_bijective (.ofFullyFaithful I) K Y))
    refine (Function.Bijective.of_comp_iff' (Functor.FullyFaithful.map_bijective
      (.ofFullyFaithful J) _ _) _).1 ?_
    exact (funext h₃ : J.map ∘ _ = fun φ => _) ▸ h₄
  · have h₃ := hc' hS (h𝒯 S hS) g (𝟙 _)
    rw [Category.comp_id, ← h₂] at h₃
    have h₄ := j.inv.naturality g
    simp only [Functor.comp_map] at h₄
    rw [J.map_comp, hε, Category.assoc, Category.assoc, ← h₄, reassoc_of% h₃]
    simp

namespace SatakeTheory.MainEquivalence

/-- Isomorphisms of lines are equal if their values are. -/
theorem _root_.LanglandsStatement.StackLine.Iso.ext_app {k : Type u} [CommRing k]
    {X : ClassicalPrestack k} {L L' : StackLine X} {i j : L.Iso L'}
    (h : ∀ a x, i.app a x = j.app a x) : i = j := by
  obtain ⟨i, _⟩ := i
  obtain ⟨j, _⟩ := j
  obtain rfl : i = j := funext fun a => LinearEquiv.ext (h a)
  rfl

/-- **Pullback of crystals on gerbes along a composite.** -/
theorem nonempty_pullbackCrystals_comp_iso {k : Type u} [Field k] [CharZero k]
    {V W W' : ClassicalPrestack k} {L : StackLine V} {M : StackLine W} {M' : StackLine W'}
    {F : W'.toBasedCategory ⥤ᵇ V.toBasedCategory} {t : W.toBasedCategory ⥤ᵇ W'.toBasedCategory}
    (e' : M'.Iso (L.pullback F)) (e₀ : M.Iso (M'.pullback t)) (e : M.Iso (L.pullback (t.comp F)))
    (h : ∀ a x, e.app a x = e'.app (t.obj a) (e₀.app a x)) :
    Nonempty (pullbackCrystals (squareRootGerbeMap F e') ⋙
      pullbackCrystals (squareRootGerbeMap t e₀) ≅
        pullbackCrystals (squareRootGerbeMap (t.comp F) e)) := by
  have h₁ : sideIso e e' (𝟙 (t.comp F)) = e₀ := StackLine.Iso.ext_app fun a x =>
    (congrArg (e'.app (t.obj a)).symm ((L.map_id _ _).trans (h a x))).trans
      ((e'.app (t.obj a)).symm_apply_apply _)
  have h₂ := areNaturallyEquivalent_underlyingPullback_deRhamMap (gerbeSquare e e' (𝟙 (t.comp F)))
  rw [h₁] at h₂
  have hC := isStableCategory_qcoh (squareRootGerbe M).deRham
  have := hC.quasicategory
  rw [pullbackCrystals_comp rfl]
  exact StableHomotopy.nonempty_iso h₂.symm

variable {k : Type u} [Field k] [CharZero k] {B P M : ClassicalPrestack k}

/-- **Crystals on gerbes over a prestack that covers all points.** -/
theorem isEquivalence_pullbackCrystals_of_coversLocus {F : P.toBasedCategory ⥤ᵇ B.toBasedCategory}
    {L : StackLine B} {K : StackLine P} (e : K.Iso (L.pullback F)) (hF : CoversLocus F Set.univ)
    (hff : ∀ a b : P.obj, IsReduced (P.p.obj b) → Function.Bijective (F.map : (a ⟶ b) → _)) :
    (pullbackCrystals (squareRootGerbeMap F e)).IsEquivalence :=
  StableHomotopy.isEquivalence_map (isEquivalence_dmodPullback_of_smooth
    (fun _ _ hb => bijective_map_squareRootGerbeMap e (hff _ _ hb))
      fun a ha => (coversLocus_squareRootGerbeMap e hF).exists_smooth a trivial ha)

variable {p : P.toBasedCategory ⥤ᵇ B.toBasedCategory} {q : P.toBasedCategory ⥤ᵇ M.toBasedCategory}
  {T T₀ : ObjectProperty M.obj} (hT : ∀ {a b : M.obj}, (a ⟶ b) → T a → T b)
  (hT₀ : ∀ {a b : M.obj}, (a ⟶ b) → T₀ a → T₀ b) (hTT : ∀ x, T₀ x → T x)
  {W : ObjectProperty B.obj} (h : ∀ y, T₀ (q.obj y) → W (p.obj y)) {L : StackLine B}
  {N : StackLine M}

/-- **Direct images on a part of the base** are seen on a smaller part that reaches it, and on an
open part of the source. -/
theorem exists_couniversal_of_smaller_part (e : (N.pullback q).Iso (L.pullback p))
    (hcov : ∀ a : M.obj, T a → IsReduced (M.p.obj a) → ∀ 𝔭 : PrimeSpectrum (M.p.obj a),
      ∃ (b : M.obj) (m : a ⟶ b), T₀ b ∧ (M.p.map m).hom.toRingHom.Smooth ∧
        𝔭 ∈ Set.range (PrimeSpectrum.comap (M.p.map m).hom.toRingHom))
    {U : ObjectProperty B.obj} (hU : B.IsOpenPart U) (hW : B.IsOpenPart W)
    (hX : ∀ a : (squareRootGerbe L).obj, IsReduced ((squareRootGerbe L).p.obj a) →
      ∃ x : (squareRootGerbe L).obj,
        Algebra.FiniteType k ((squareRootGerbe L).p.obj x) ∧ Nonempty (x ⟶ a))
    {F : StableHomotopy (isStableCategory_halfTwisted L)}
    {Z : StableHomotopy (isStableCategory_halfTwisted (N.pullback (restrictPointsι M T hT)))}
    (c : ∀ S, ZeroOver {y | U (SquareRootPoint.point y)} ((ofHalfTwisted L).obj S) → ((F ⟶ S) ≃
      ((pullbackCrystals (squareRootGerbeMap (overPartToBase q hT) (.refl _))).obj
        ((ofHalfTwisted _).obj Z) ⟶
          (pullbackCrystals (squareRootGerbeMap _ (overPartBaseIso hT e))).obj
            ((ofHalfTwisted L).obj S))))
    (hc : ∀ {S S'} (hS : ZeroOver _ ((ofHalfTwisted L).obj S))
      (hS' : ZeroOver _ ((ofHalfTwisted L).obj S')) (g : F ⟶ S) (m : S ⟶ S'),
      c S' hS' (g ≫ m) = c S hS g ≫
        (pullbackCrystals (squareRootGerbeMap _ (overPartBaseIso hT e))).map
          ((ofHalfTwisted L).map m))
    (hε : ∀ c : ∀ S, ZeroOver
        {y | U ((restrictPointsι B W hW.of_hom).obj (SquareRootPoint.point y))}
        ((ofHalfTwisted _).obj S) →
          (((pullHalfTwisted (restrictPointsι B W hW.of_hom) (.refl _)).obj F ⟶ S) ≃
      ((pullbackCrystals (squareRootGerbeMap (overPartToBase q hT₀) (.refl _))).obj
        ((ofHalfTwisted (N.pullback (restrictPointsι M T₀ hT₀))).obj
          ((pullHalfTwisted (restrictPointsMono hT hT₀ hTT)
            (restrictPointsMonoIso hT hT₀ hTT N)).obj Z)) ⟶
          (pullbackCrystals (squareRootGerbeMap (overPartToWhole hT₀ hW.of_hom h)
            (overPartLineIso hT₀ hW.of_hom h e))).obj ((ofHalfTwisted _).obj S))),
      (∀ {S S'} (hS : ZeroOver _ ((ofHalfTwisted _).obj S))
        (hS' : ZeroOver _ ((ofHalfTwisted _).obj S')) (g : _ ⟶ S) (m : S ⟶ S'),
        c S' hS' (g ≫ m) = c S hS g ≫
          (pullbackCrystals (squareRootGerbeMap (overPartToWhole hT₀ hW.of_hom h)
            (overPartLineIso hT₀ hW.of_hom h e))).map ((ofHalfTwisted _).map m)) →
      ∃ ε : (pullbackCrystals (squareRootGerbeMap (overPartToBase q hT₀) (.refl _))).obj
          ((ofHalfTwisted (N.pullback (restrictPointsι M T₀ hT₀))).obj
            ((pullHalfTwisted (restrictPointsMono hT hT₀ hTT)
              (restrictPointsMonoIso hT hT₀ hTT N)).obj Z)) ⟶
            (pullbackCrystals (squareRootGerbeMap (overPartToWhole hT₀ hW.of_hom h)
              (overPartLineIso hT₀ hW.of_hom h e))).obj ((ofHalfTwisted _).obj
                ((pullHalfTwisted (restrictPointsι B W hW.of_hom) (.refl _)).obj F)),
        (∀ K, Function.Bijective fun φ : K ⟶ _ =>
          (pullbackCrystals (squareRootGerbeMap (overPartToBase q hT₀) (.refl _))).map φ ≫ ε) ∧
        ∀ S hS (g : _ ⟶ S), ε ≫
          (pullbackCrystals (squareRootGerbeMap (overPartToWhole hT₀ hW.of_hom h)
            (overPartLineIso hT₀ hW.of_hom h e))).map ((ofHalfTwisted _).map g) = c S hS g) :
    ∃ ε : (pullbackCrystals (squareRootGerbeMap (overPartToBase q hT) (.refl _))).obj
        ((ofHalfTwisted _).obj Z) ⟶
          (pullbackCrystals (squareRootGerbeMap _ (overPartBaseIso hT e))).obj
            ((ofHalfTwisted _).obj F),
      (∀ K, Function.Bijective fun φ : K ⟶ _ =>
        (pullbackCrystals (squareRootGerbeMap (overPartToBase q hT) (.refl _))).map φ ≫ ε) ∧
      ∀ S hS (g : F ⟶ S), ε ≫ (pullbackCrystals (squareRootGerbeMap _ (overPartBaseIso hT e))).map
        ((ofHalfTwisted _).map g) = c S hS g := by
  let i := restrictPointsMono hT hT₀ hTT
  let a := restrictPointsMonoIso hT hT₀ hTT N
  let j : (overPart q hT₀).toBasedCategory ⥤ᵇ (overPart q hT).toBasedCategory :=
    restrictPointsMono (fun f => hT (q.map f)) (fun f => hT₀ (q.map f)) fun y => hTT (q.obj y)
  let b : ((N.pullback (restrictPointsι M T₀ hT₀)).pullback (overPartToBase q hT₀)).Iso
      (((N.pullback (restrictPointsι M T hT)).pullback (overPartToBase q hT)).pullback j) :=
    (a.pullback (overPartToBase q hT₀)).trans (((N.pullback _).pullbackCompIso _ i).trans
      ((N.pullback _).pullbackCompIso j (overPartToBase q hT)).symm)
  have hi : CoversLocus i Set.univ := ⟨fun _ _ => trivial, fun x _ hx 𝔭 => by
    obtain ⟨y, m, hy, hm⟩ := hcov x.obj x.property hx 𝔭
    exact ⟨⟨y, hy⟩, T.homMk m, hm⟩⟩
  have hj : CoversLocus j Set.univ := ⟨fun _ _ => trivial, fun x _ hx 𝔭 => by
    have hx : IsReduced (P.p.obj x.obj) := hx
    obtain ⟨y, m, hy, hm, h𝔭⟩ := hcov (q.obj x.obj) x.property (q.w_obj x.obj ▸ hx)
      (PrimeSpectrum.comap (eqToHom (q.w_obj x.obj)).hom.toRingHom 𝔭)
    obtain ⟨y', n, f, h', hn⟩ := exists_map_eq_of_hom q m
    have h₁ := smooth_eqToHom_comp (q.w_obj x.obj).symm h' hm h𝔭
    exact ⟨⟨y', hT₀ f hy⟩, ObjectProperty.homMk n, hn ▸ h₁⟩⟩
  have := isEquivalence_pullbackCrystals_of_coversLocus a hi fun _ _ _ =>
    ⟨fun _ _ h => T₀.hom_ext (congrArg (·.hom) h), fun f => ⟨T₀.homMk f.hom, rfl⟩⟩
  have := isEquivalence_pullbackCrystals_of_coversLocus b hj fun _ _ _ =>
    ⟨fun _ _ h => ObjectProperty.hom_ext _ (congrArg (·.hom) h),
      fun f => ⟨ObjectProperty.homMk f.hom, rfl⟩⟩
  obtain ⟨α⟩ := nonempty_pullbackCrystals_comp_iso a (.refl _)
    ((a.pullback (overPartToBase q hT₀)).trans ((N.pullback _).pullbackCompIso _ i)) fun _ _ => rfl
  obtain ⟨β⟩ := nonempty_pullbackCrystals_comp_iso (.refl _) b
    ((a.pullback (overPartToBase q hT₀)).trans ((N.pullback _).pullbackCompIso _ i)) fun _ _ => rfl
  obtain ⟨γ⟩ := nonempty_pullbackCrystals_comp_iso (overPartBaseIso hT e) b
    (overPartBaseIso hT₀ e) fun _ _ => rfl
  let ι := restrictPointsι B W hW.of_hom
  obtain ⟨δ⟩ := nonempty_pullbackCrystals_comp_iso (.refl (L.pullback ι))
    (overPartLineIso hT₀ hW.of_hom h e) (overPartBaseIso hT₀ e) fun _ _ => rfl
  have hH : pullHalfTwisted ι (.refl _) ⋙ ofHalfTwisted (L.pullback ι) =
      ofHalfTwisted L ⋙ pullbackCrystals (squareRootGerbeMap ι (.refl _)) :=
    pullHalfTwisted_comp_ofHalfTwisted ι (.refl (L.pullback ι))
  exact exists_couniversal_of_localisation (I := pullbackCrystals (squareRootGerbeMap i a))
    (J := pullbackCrystals (squareRootGerbeMap j b)) (β ≪≫ α.symm)
    (P := ofHalfTwisted L ⋙ pullbackCrystals (squareRootGerbeMap _ (overPartBaseIso hT e)))
    (P' := ofHalfTwisted _ ⋙ pullbackCrystals (squareRootGerbeMap (overPartToWhole hT₀ hW.of_hom h)
      (overPartLineIso hT₀ hW.of_hom h e))) (H := pullHalfTwisted ι (.refl _))
    (Functor.isoWhiskerLeft (ofHalfTwisted L) (γ ≪≫ δ.symm) ≪≫
      Functor.isoWhiskerRight (eqToIso hH.symm) (pullbackCrystals (squareRootGerbeMap _ _)))
    (𝒯 := fun S => ZeroOver {y | U (SquareRootPoint.point y)} ((ofHalfTwisted L).obj S))
    (𝒯' := fun S => ZeroOver {y | U (ι.obj (SquareRootPoint.point y))} ((ofHalfTwisted _).obj S))
    (fun S hS => (Functor.congr_obj hH S).symm ▸ (zeroOver_pullback_iff
      (G := squareRootGerbeMap ι (.refl (L.pullback ι)))
      (O := {y | U (SquareRootPoint.point y)})).2 fun y hy => hS y hy.1)
    (fun S hS => exists_pullHalfTwisted_iso hU hW hX hS) c hc hε

end SatakeTheory.MainEquivalence

end
