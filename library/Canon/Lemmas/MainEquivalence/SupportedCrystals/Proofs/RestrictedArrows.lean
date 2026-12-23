import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FibreValues
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairsOver
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.EmbeddedParts
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.SeenAtFields
import Canon.Lemmas.MainEquivalence.Truncation.FiniteTypePoints
import Canon.Lemmas.MainEquivalence.UniversalPoints.SliceBases

/-!
# Universal arrows on an embedded part of a base change

Let `b : W → V` be a morphism of prestacks in groupoids along which crystals have images, and let
`Φ : E → P` be an embedded part of its base change `P`.  An arrow universal to pullback along `b`
restricts to one universal to pullback along the part over an open part of the base, if its source
vanishes at the points over fields of `P` that lie over the open part and off `E`.

## Main definitions

* `MainEquivalence.openPartι`: the points whose images lie in an open part.

## Main results

* `MainEquivalence.isSeenAtFields_openPart`: base changes to open parts are seen at fields.
* `MainEquivalence.exists_partArrow`: restricted universal arrows.
* `MainEquivalence.exists_directPartArrow`: those on a part of the source itself.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral LanglandsStatement SatakeTheory
  SatakeTheory.MainEquivalence SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProduct fiberProductFst fiberProductSnd
  fiberProductMap restrictPoints restrictPointsι restrictPointsLift)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)
open SatakeTheory.Tori (toSkeleton_colourPullback)

namespace MainEquivalence

/-- Universal arrows are carried by functors that are bijective on the arrows out of their
source. -/
theorem isUniversalArrowTo_map_of_bijective {C D E : Type*} [Category* C] [Category* D]
    [Category* E] {G : D ⥤ C} {K : C ⥤ E} {M : C} {N : D} {η : M ⟶ G.obj N}
    (hη : G.IsUniversalArrowTo η) (hK : ∀ Z, Function.Bijective (K.map : (M ⟶ G.obj Z) → _)) :
    (G ⋙ K).IsUniversalArrowTo (K.map η) := fun Z => by
  have h : Function.Bijective fun f : N ⟶ Z => K.map (η ≫ G.map f) := (hK Z).comp (hη Z)
  simpa using h

variable {k : Type u} [Field k] [CharZero k] {E P V W U Y Y' : ClassicalPrestack k}
  {Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory} {b : W.toBasedCategory ⥤ᵇ V.toBasedCategory}
  {c : P.toBasedCategory ⥤ᵇ W.toBasedCategory}

/-- **Universal arrows restrict** to an embedded part of a base change off which their source
vanishes. -/
theorem IsEmbeddedPart.exists_restrictedArrow {y : U.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {g : P.toBasedCategory ⥤ᵇ U.toBasedCategory} {β : c.comp b ⟶ g.comp y} (hΦ : IsEmbeddedPart Φ)
    (hP : IsSeenAtFields P) (hβ : IsPointEquivalence (pairLift c g β))
    (hb : IsUniversallyLeftAdjointable (deRhamMap b)) :
    ∃ e : colourPullback (deRhamMap b) ⋙ colourPullback (deRhamMap (Φ.comp c)) ≅
        colourPullback (deRhamMap y) ⋙ colourPullback (deRhamMap (Φ.comp g)),
      ∀ {M N} (u : M ⟶ (colourPullback (deRhamMap b)).obj N),
        (colourPullback (deRhamMap b)).IsUniversalArrowTo u →
        (∀ q ∈ pointsOff Φ, IsField (P.p.obj q) → VanishesAt (toSkeleton M) (c.obj q)) →
          (colourPullback (deRhamMap (Φ.comp g))).IsUniversalArrowTo
            ((colourPullback (deRhamMap (Φ.comp c))).map u ≫ e.hom.app N) := by
  obtain ⟨e, he⟩ := exists_iso_isUniversalArrowTo_of_isPointEquivalence hβ hb
  rw [colourPullback_deRhamMap_comp, colourPullback_deRhamMap_comp]
  refine ⟨Functor.isoWhiskerRight e (colourPullback (deRhamMap Φ)), fun u hu hv => ?_⟩
  have h := isUniversalArrowTo_map_of_bijective (K := colourPullback (deRhamMap Φ)) (he u hu)
    fun Z => hΦ.bijective_colourPullback_map hP (fun q hq hf =>
      toSkeleton_colourPullback (deRhamMap c) _ ▸
        (vanishesAt_pullbackClass_iff c).2 (hv q hq hf)) _
  simpa using h

variable {f : E.toBasedCategory ⥤ᵇ Y.toBasedCategory}

/-- Universal arrows over a prestack have base changes. -/
theorem exists_baseChangeArrow {U' : ClassicalPrestack k}
    {F : E.toBasedCategory ⥤ᵇ W.toBasedCategory} {t : U.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    {y : U.toBasedCategory ⥤ᵇ V.toBasedCategory}
    (ht : IsUniversallyLeftAdjointable (deRhamMap (fiberProductSnd f t)))
    (s : U'.toBasedCategory ⥤ᵇ U.toBasedCategory) {C : sheafColours W.deRham → Prop}
    (h : ∃ e : colourPullback (deRhamMap b) ⋙
          colourPullback (deRhamMap ((fiberProductFst f t).comp F)) ≅
        colourPullback (deRhamMap y) ⋙ colourPullback (deRhamMap (fiberProductSnd f t)),
      ∀ {M N} (u : M ⟶ (colourPullback (deRhamMap b)).obj N),
        (colourPullback (deRhamMap b)).IsUniversalArrowTo u → C M →
          (colourPullback (deRhamMap (fiberProductSnd f t))).IsUniversalArrowTo
            ((colourPullback (deRhamMap ((fiberProductFst f t).comp F))).map u ≫ e.hom.app N)) :
    ∃ e : colourPullback (deRhamMap b) ⋙
          colourPullback (deRhamMap ((fiberProductFst f (s.comp t)).comp F)) ≅
        colourPullback (deRhamMap (s.comp y)) ⋙
          colourPullback (deRhamMap (fiberProductSnd f (s.comp t))),
      ∀ {M N} (u : M ⟶ (colourPullback (deRhamMap b)).obj N),
        (colourPullback (deRhamMap b)).IsUniversalArrowTo u → C M →
          (colourPullback (deRhamMap (fiberProductSnd f (s.comp t)))).IsUniversalArrowTo
            ((colourPullback (deRhamMap ((fiberProductFst f (s.comp t)).comp F))).map u ≫
              e.hom.app N) := by
  obtain ⟨e₀, h₀⟩ := h
  obtain ⟨e₁, h₁⟩ := exists_iso_isUniversalArrowTo_of_isPointEquivalence
    (isPointEquivalence_fiberProductMap f t s) ht
  have hF : colourPullback (deRhamMap ((fiberProductFst f (s.comp t)).comp F)) =
      colourPullback (deRhamMap ((fiberProductFst f t).comp F)) ⋙
        colourPullback (deRhamMap (fiberProductMap f t s)) :=
    colourPullback_deRhamMap_comp (fiberProductMap f t s) ((fiberProductFst f t).comp F)
  rw [hF, colourPullback_deRhamMap_comp s y]
  refine ⟨(Functor.isoWhiskerRight e₀ (colourPullback (deRhamMap (fiberProductMap f t s))) : _) ≪≫
    Functor.isoWhiskerLeft (colourPullback (deRhamMap y)) e₁, fun u hu hC => ?_⟩
  simpa using h₁ _ (h₀ u hu hC)

variable {p : P.toBasedCategory ⥤ᵇ Y'.toBasedCategory} {q : Y.toBasedCategory ⥤ᵇ Y'.toBasedCategory}
  {O : ObjectProperty Y'.obj}

/-- The points whose images lie in an open part. -/
abbrev openPartι (hO : Y'.IsOpenPart O) (q : Y.toBasedCategory ⥤ᵇ Y'.toBasedCategory) :
    (restrictPoints Y (fun y => O (q.obj y)) (hO.inverseImage q).of_hom).toBasedCategory ⥤ᵇ
      Y.toBasedCategory :=
  restrictPointsι Y _ _

/-- **Base changes to open parts are seen at fields**, if the points over reduced algebras come from
algebras of finite type. -/
theorem isSeenAtFields_openPart (hP : ∀ b : P.obj, IsReduced (P.p.obj b) →
      ∃ a : P.obj, Nonempty (a ⟶ b) ∧ Algebra.FiniteType k (P.p.obj a))
    (hO : Y'.IsOpenPart O) (hq : IsPointEquivalence q) :
    IsSeenAtFields (fiberProduct p ((openPartι hO q).comp q)) := by
  refine isSeenAtFields_of_exists_hom fun b hb => ?_
  obtain ⟨a₁, ⟨m⟩, ha₁⟩ := hP b.fst hb
  obtain ⟨a, ha, ha', ⟨n⟩⟩ := (hO.inverseImage p).exists_finiteType m
    (hO.of_hom b.iso.inv b.snd.property)
  obtain ⟨y, φ, hφ⟩ := hq.2 (p.obj a)
  have := LanglandsTheory.BunPicard.isIso_of_isHomLift_id Y' φ (R := Y'.p.obj (p.obj a))
  have h₂ := IsHomLift.lift_id_inv_isIso Y'.p (Y'.p.obj (p.obj a)) φ
  let i : p.obj b.fst ⟶ q.obj b.snd.obj := b.iso.hom
  obtain ⟨ψ, hψ⟩ := (hq.1 y b.snd.obj).2 (φ ≫ p.map n ≫ i)
  have hw : p.map n ≫ i = inv φ ≫ q.map ψ := by rw [hψ, IsIso.inv_hom_id_assoc]
  exact ⟨⟨a, ⟨y, hO.of_hom (inv φ) ha⟩, (asIso φ).symm, p.w_obj a ▸ h₂⟩,
    ⟨⟨n, ObjectProperty.homMk ψ, hw⟩⟩, ha'⟩

section Part

variable {y : Y'.toBasedCategory ⥤ᵇ V.toBasedCategory} {θ : c.comp b ⟶ p.comp y}
  (hθ : IsPointEquivalence (pairLift c p θ)) (hb : IsUniversallyLeftAdjointable (deRhamMap b))
  (hΦ : IsEmbeddedPart Φ) (hq : IsPointEquivalence q) (ε : Φ.comp p ⟶ f.comp q)
  (hP : ∀ b : P.obj, IsReduced (P.p.obj b) →
    ∃ a : P.obj, Nonempty (a ⟶ b) ∧ Algebra.FiniteType k (P.p.obj a))
  (hO : Y'.IsOpenPart O)

include hθ hb hΦ hq ε hP hO

/-- The restricted universal arrows over an open part of the base. -/
theorem exists_openPartArrow :
    IsUniversallyLeftAdjointable (deRhamMap (fiberProductSnd f (openPartι hO q))) ∧
    ∃ e : colourPullback (deRhamMap b) ⋙
          colourPullback (deRhamMap ((fiberProductFst f (openPartι hO q)).comp (Φ.comp c))) ≅
        colourPullback (deRhamMap (((openPartι hO q).comp q).comp y)) ⋙
          colourPullback (deRhamMap (fiberProductSnd f (openPartι hO q))),
      ∀ {M N} (u : M ⟶ (colourPullback (deRhamMap b)).obj N),
        (colourPullback (deRhamMap b)).IsUniversalArrowTo u →
        (∀ a ∈ pointsOff Φ, IsField (P.p.obj a) → O (p.obj a) →
          VanishesAt (toSkeleton M) (c.obj a)) →
            (colourPullback (deRhamMap (fiberProductSnd f (openPartι hO q)))).IsUniversalArrowTo
              ((colourPullback (deRhamMap ((fiberProductFst f (openPartι hO q)).comp
                (Φ.comp c)))).map u ≫ e.hom.app N) := by
  have hΦ₀ := hΦ.baseChange ε (openPartι hO q) hq.1
  refine ⟨?_, ?_⟩
  · have := quasicategory_dgAlgebra k
    have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
    have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
    have h := Prestack.IsUniversallyLeftAdjointable.comp
      (fun _ _ => hΦ₀.2.isLeftAdjointableAt_field _)
        (LanglandsTheory.Hecke.isUniversallyLeftAdjointable_deRhamMap_fiberProductSnd
          (isUniversallyLeftAdjointable_of_isPointEquivalence hθ hb) ((openPartι hO q).comp q))
    exact deRhamMap_comp' (baseChangeMap ε (openPartι hO q)) (fiberProductSnd p _) ▸ h
  · obtain ⟨e, he⟩ := hΦ₀.exists_restrictedArrow (isSeenAtFields_openPart hP hO hq)
      (isPointEquivalence_pairOverMap ((openPartι hO q).comp q) hθ) hb
    exact ⟨e, fun u hu hM => he u hu fun x hx hx' =>
      hM x.fst (fst_mem_pointsOff hq.1 hx) hx' (hO.of_hom x.iso.inv x.snd.property)⟩

/-- **Universal arrows restrict** to an embedded part of a base change whose base lies over an open
part, if their source vanishes there off the embedded part. -/
theorem exists_partArrow {t : U.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (ht : ∀ u, O (q.obj (t.obj u))) :
    ∃ e : colourPullback (deRhamMap b) ⋙
          colourPullback (deRhamMap ((fiberProductFst f t).comp (Φ.comp c))) ≅
        colourPullback (deRhamMap ((t.comp q).comp y)) ⋙
          colourPullback (deRhamMap (fiberProductSnd f t)),
      ∀ {M N} (u : M ⟶ (colourPullback (deRhamMap b)).obj N),
        (colourPullback (deRhamMap b)).IsUniversalArrowTo u →
        (∀ a ∈ pointsOff Φ, IsField (P.p.obj a) → O (p.obj a) →
          VanishesAt (toSkeleton M) (c.obj a)) →
            (colourPullback (deRhamMap (fiberProductSnd f t))).IsUniversalArrowTo
              ((colourPullback (deRhamMap ((fiberProductFst f t).comp (Φ.comp c)))).map u ≫
                e.hom.app N) := by
  obtain ⟨h₀, h⟩ := exists_openPartArrow hθ hb hΦ hq ε hP hO
  obtain ⟨s, rfl⟩ : ∃ s, s.comp (openPartι hO q) = t :=
    ⟨restrictPointsLift (hP := (hO.inverseImage q).of_hom) t ht, rfl⟩
  exact exists_baseChangeArrow (F := Φ.comp c) (y := ((openPartι hO q).comp q).comp y)
    (C := fun M => ∀ a ∈ pointsOff Φ, IsField (P.p.obj a) → O (p.obj a) →
      VanishesAt (toSkeleton M) (c.obj a)) h₀ s h

end Part

/-- **Universal arrows restrict to an embedded part** of their source over an open part of the
base, if their source vanishes there off the embedded part. -/
theorem exists_directPartArrow {Φ : E.toBasedCategory ⥤ᵇ W.toBasedCategory}
    (hb : IsUniversallyLeftAdjointable (deRhamMap b)) (hΦ : IsEmbeddedPart Φ)
    (hW : ∀ a : W.obj, IsReduced (W.p.obj a) →
      ∃ w : W.obj, Nonempty (w ⟶ a) ∧ Algebra.FiniteType k (W.p.obj w))
    {O : ObjectProperty V.obj} (hO : V.IsOpenPart O)
    {t : U.toBasedCategory ⥤ᵇ V.toBasedCategory} (ht : ∀ u, O (t.obj u)) :
    ∃ e : colourPullback (deRhamMap b) ⋙
          colourPullback (deRhamMap ((fiberProductFst (Φ.comp b) t).comp Φ)) ≅
        colourPullback (deRhamMap t) ⋙ colourPullback (deRhamMap (fiberProductSnd (Φ.comp b) t)),
      ∀ {M N} (u : M ⟶ (colourPullback (deRhamMap b)).obj N),
        (colourPullback (deRhamMap b)).IsUniversalArrowTo u →
        (∀ a ∈ pointsOff Φ, IsField (W.p.obj a) → O (b.obj a) → VanishesAt (toSkeleton M) a) →
          (colourPullback (deRhamMap (fiberProductSnd (Φ.comp b) t))).IsUniversalArrowTo
            ((colourPullback (deRhamMap ((fiberProductFst (Φ.comp b) t).comp Φ))).map u ≫
              e.hom.app N) :=
  exists_partArrow (isPointEquivalence_pairLift_id b) hb hΦ (q := BasedFunctor.id _)
    ⟨fun _ _ => Function.bijective_id, fun z => ⟨z, 𝟙 z, IsHomLift.id rfl⟩⟩ (𝟙 (Φ.comp b)) hW hO ht

end MainEquivalence

end
