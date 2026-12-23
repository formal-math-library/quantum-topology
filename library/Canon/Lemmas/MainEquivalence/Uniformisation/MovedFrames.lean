import Canon.Lemmas.MainEquivalence.Uniformisation.FrameLoops
import Canon.Lemmas.MainEquivalence.Uniformisation.Versal

/-!
# Rational frames of a bundle changed by a loop

A loop at a rational point of a curve changes a bundle with a frame on the disc there into another
one, which is the same off the point. So a rational frame of the first bundle is one of the second.
The loops between it and frames on discs are the old ones at the other points of the curve.

## Main results

* `SatakeTheory.MainEquivalence.exists_rationalFrame_move`: **the rational frame of the new bundle.**
* `SatakeTheory.MainEquivalence.exists_isLoop_eq_one_off`: each loop is that of a bundle.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  Opposite ClassicalLanglands
open LanglandsStatement (hopfGroup)
open scoped MonObj

namespace SatakeTheory.MainEquivalence

/-- Maps into an open subset lift to it. -/
theorem exists_comp_openInclusion_eq {B : Scheme.{u}} {Y Z : Over B} {U : Y.left.Opens} {f : Z ⟶ Y}
    (h : ∀ z, f.left z ∈ U) : ∃ j : Z ⟶ Over.mk (U.ι ≫ Y.hom), j ≫ openInclusion U = f := by
  have h' : Set.range f.left ⊆ Set.range U.ι := by
    rintro _ ⟨z, rfl⟩
    simpa using h z
  exact ⟨Over.homMk (IsOpenImmersion.lift U.ι f.left h') (by
    rw [← Over.w f]
    exact IsOpenImmersion.lift_fac_assoc _ _ h' _),
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩

section MapOver

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' Z : Over B} {f : Y' ⟶ Y} [Mono f]
  {N : SchemeTorsor G Y'} {T T' : SchemeTorsor G Y} (m : SchemeTorsor.MapOver f N T)
  (m' : SchemeTorsor.MapOver f N T')

include m in
/-- Translates in one torsor are translates in another one with the same restriction. -/
theorem comp_hom_eq_of_mono {z z' : Z ⟶ N.tot} {a : Z ⟶ G}
    (h : z ≫ m.hom = lift (z' ≫ m.hom) a ≫ T.act) :
    z ≫ m'.hom = lift (z' ≫ m'.hom) a ≫ T'.act := by
  obtain rfl : z = lift z' a ≫ N.act := by
    refine m.isPullback.hom_ext ?_ ((cancel_mono f).1 ?_)
    · rw [h, SchemeTorsor.lift_act_comp_hom]
    · have e (w : Z ⟶ N.tot) : (w ≫ N.proj) ≫ f = (w ≫ m.hom) ≫ T.proj := by
        rw [Category.assoc, Category.assoc, m.isPullback.w]
      have e' : (lift z' a ≫ N.act) ≫ N.proj = z' ≫ N.proj := by
        rw [Category.assoc, N.act_proj, lift_fst_assoc]
      rw [e', e, e, h, Category.assoc, T.act_proj, lift_fst_assoc]
  exact SchemeTorsor.lift_act_comp_hom m' _ _

end MapOver

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t}

/-- The generic point lies off a rational point. -/
theorem exists_generic_comp_eq (ht : IsUniformizerAt x t) :
    ∃ j, j ≫ (pointCover ht).offMap.app (op (.of k k)) =
      genericMap X ▷ (algSpec (.of k)).obj (op (.of k k)) := by
  have := CurveBridge.isIntegral X.hom
  refine exists_comp_openInclusion_eq fun z hz => ?_
  obtain ⟨q, hq, -⟩ := exists_toGeneric ht
  have : Subsingleton (genericOver X).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum (FunctionField X)))
  let w : (puncturedDiscOver k k).left := (⊥ : PrimeSpectrum (LaurentSeries k))
  have hw := range_puncturedDiscInclusion_discMapOver k ht ⟨w, rfl⟩
  let S : Over (Spec (CommRingCat.of k)) := (algSpec (.of k)).obj (op (.of k k))
  have e (z : (genericOver X ⊗ S).left) : (fst X S).left ((genericMap X ▷ S).left z) =
      (genericMap X).left ((fst (genericOver X) S).left z) :=
    congrArg (fun f : _ ⟶ X => f.left z) (whiskerRight_fst (genericMap X) S)
  refine hw ?_
  rw [← hq]
  exact (e (q.left w)).trans ((congrArg _ (Subsingleton.elim _ _)).trans ((e z).symm.trans hz))

/-- The disc at a rational point lies off the other ones. -/
theorem exists_disc_comp_eq (ht : IsUniformizerAt x t)
    {y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {u : X.left.presheaf.stalk (ratPointImage y)}
    (hu : IsUniformizerAt y u) (h : y ≠ x) :
    ∃ j, j ≫ (pointCover ht).offMap.app (op (.of k k)) = discMapOver hu k := by
  refine exists_comp_openInclusion_eq fun z hz => h (Over.OverMorphism.ext
    (ext_of_apply_closedPoint_eq X.hom (Over.w y) (Over.w x) ?_))
  have e : (discMap hu).left z = ratPointImage x :=
    (congrArg (fun f : _ ⟶ X => f.left z) (discMapOver_fst hu)).symm.trans hz
  have hz' : (discMap hu).left z ⤳ ratPointImage y :=
    Scheme.range_fromSpecStalk.le ⟨Spec.map (CommRingCat.ofHom hu.expansion) z, rfl⟩
  exact (e ▸ hz').mem_closed (isClosed_singleton_ratPointImage x) rfl

/-- **The rational frame of a bundle changed by a loop** has the old loops at the other points. -/
theorem exists_rationalFrame_move
    {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
    (s : RationalFrame X ⟨.of k k, T⟩) {r : DiscFrame ht ⟨.of k k, T⟩} {g : LoopGroup k H k}
    (F : Glueing ((OffPoint.ofFrame (C := pointCover ht) ⟨.of k k, T⟩ r.hom r.hom_proj).move
      (loopSection k H (.of k k) g))) :
    ∃ s' : RationalFrame X ⟨.of k k, F.torsor⟩,
      (∀ h, IsLoop s r h →
        IsLoop s' (⟨F.frame, F.frame_proj⟩ : DiscFrame ht ⟨.of k k, F.torsor⟩) (g⁻¹ * h)) ∧
      ∀ {y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
        {u : X.left.presheaf.stalk (ratPointImage y)} (hu : IsUniformizerAt y u), y ≠ x →
          ∀ r : DiscFrame hu ⟨.of k k, T⟩, ∃ r' : DiscFrame hu ⟨.of k k, F.torsor⟩,
            ∀ h, IsLoop s r h → IsLoop s' r' h := by
  let C := pointCover ht
  let P := OffPoint.ofFrame (C := C) ⟨.of k k, T⟩ r.hom r.hom_proj
  let m : SchemeTorsor.MapOver (C.offMap.app (op (.of k k))) P.torsor T := .ofPullback _ _
  have : Mono (C.offMap.app (op (.of k k))) := ⟨fun _ _ h => hom_ext_openInclusion h⟩
  obtain ⟨j, hj⟩ := exists_generic_comp_eq ht
  let z := m.isPullback.lift s.hom j (s.hom_proj.trans hj.symm)
  have hz : z ≫ m.hom = s.hom := m.isPullback.lift_fst _ _ _
  refine ⟨⟨z ≫ F.off.hom, ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, F.off.isPullback.w, m.isPullback.lift_snd_assoc, hj]
  · rintro h ⟨q, hq, e⟩
    refine ⟨q, hq, ?_⟩
    have h₁ := comp_hom_eq_of_mono m F.off (z := q ≫ z) (z' := P.point)
      (a := loopSection k H (.of k k) h) (by
        rw [Category.assoc, hz, e]
        exact congrArg (fun p => lift p _ ≫ T.act) (m.isPullback.lift_fst _ _ _).symm)
    have h₂ : lift (P.point ≫ F.off.hom) (loopSection k H (.of k k) g) ≫ F.torsor.act =
        puncturedDiscInclusion k k ≫ F.frame :=
      (SchemeTorsor.lift_act_comp_hom F.off _ _).symm.trans F.comm
    refine (Category.assoc _ _ _).symm.trans (h₁.trans ?_)
    refine Eq.trans ?_ (congrArg (fun p => lift p (loopSection k H (.of k k) (g⁻¹ * h)) ≫
      F.torsor.act) h₂)
    refine Eq.trans ?_ (F.torsor.action.act_mul _ _ _)
    rw [← loopSection_mul, mul_inv_cancel_left]
    rfl
  · intro y u hu hy r
    obtain ⟨i, hi⟩ := exists_disc_comp_eq ht hu hy
    let w := m.isPullback.lift r.hom i (r.hom_proj.trans hi.symm)
    refine ⟨⟨w ≫ F.off.hom, ?_⟩, ?_⟩
    · rw [Category.assoc, F.off.isPullback.w, m.isPullback.lift_snd_assoc, hi]
    · rintro h ⟨q, hq, e⟩
      refine ⟨q, hq, ?_⟩
      have h₁ := comp_hom_eq_of_mono m F.off (z := q ≫ z) (z' := puncturedDiscInclusion k k ≫ w)
        (a := loopSection k H (.of k k) h) (by
          rw [Category.assoc, hz, e, Category.assoc, m.isPullback.lift_fst])
      exact (Category.assoc _ _ _).symm.trans (h₁.trans
        (congrArg (fun p => lift p _ ≫ F.torsor.act) (Category.assoc _ _ _)))

/-- **Each loop at a point is that of a bundle** with a rational frame which is a frame on the discs
at the other points. -/
theorem exists_isLoop_eq_one_off [Algebra.FiniteType k H] (ht : IsUniformizerAt x t)
    (g : LoopGroup k H k) :
    ∃ (T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k))))
      (s : RationalFrame X ⟨.of k k, T⟩), (∃ r : DiscFrame ht ⟨.of k k, T⟩, IsLoop s r g) ∧
        ∀ {y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
          {u : X.left.presheaf.stalk (ratPointImage y)} (hu : IsUniformizerAt y u), y ≠ x →
            ∃ r : DiscFrame hu ⟨.of k k, T⟩, IsLoop s r 1 := by
  let Y := X ⊗ (algSpec (.of k)).obj (op (.of k k))
  let T := SchemeTorsor.trivial (hopfGroup k H) Y
  let e : Y ⟶ T.tot := lift (𝟙 Y) 1
  have he : e ≫ T.proj = 𝟙 Y := lift_fst _ _
  let s : RationalFrame X ⟨.of k k, T⟩ :=
    ⟨genericMap X ▷ _ ≫ e, by rw [Category.assoc, he, Category.comp_id]⟩
  let r {y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
      {u : X.left.presheaf.stalk (ratPointImage y)} (hu : IsUniformizerAt y u) :
      DiscFrame hu ⟨.of k k, T⟩ :=
    ⟨discMapOver hu k ≫ e, (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) he).trans (Category.comp_id _))⟩
  have h {y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
      {u : X.left.presheaf.stalk (ratPointImage y)} (hu : IsUniformizerAt y u) :
      IsLoop s (r hu) 1 := by
    obtain ⟨q, hq, -⟩ := exists_toGeneric hu
    have h₁ : loopSection k H (.of k k) 1 = 1 := algHomEquivSpec_one
    refine ⟨q, hq, ?_⟩
    rw [h₁, T.action.act_one_point, reassoc_of% hq]
    exact Category.assoc _ _ _
  obtain ⟨F⟩ := Glueing.nonempty ((OffPoint.ofFrame (C := pointCover ht) ⟨.of k k, T⟩ (r ht).hom
    (r ht).hom_proj).move (loopSection k H (.of k k) g⁻¹))
  obtain ⟨s', h₁, h₂⟩ := exists_rationalFrame_move s F
  refine ⟨F.torsor, s', ⟨_, by simpa using h₁ 1 (h ht)⟩, fun hu hy => ?_⟩
  obtain ⟨r', hr⟩ := h₂ hu hy (r hu)
  exact ⟨r', hr 1 (h hu)⟩

end SatakeTheory.MainEquivalence

end
