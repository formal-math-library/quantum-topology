import Canon.Lemmas.MainEquivalence.Contraction.CommonReflection
import Canon.Lemmas.MainEquivalence.Contraction.Proofs.SliceVanishing
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.HalfTwistedArrows
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.CoverTriangles
import Canon.Lemmas.MainEquivalence.UniversalPoints.Proofs.DirectImages
import Canon.Lemmas.MainEquivalence.UniversalPoints.RootedSlices

/-!
# Direct images of crystals with given maps to a stratum

Let the points of a prestack `P` over charts of `M` be slices of `B` whose zero section is the
complement of an open part of `B`, and let the crystals on this stratum be those on its inverse
image in `P`.  If the maps from a half-twisted crystal on `B` to those on the stratum are maps from
a crystal on `M` to their inverse images on `P`, then the latter crystal is the direct image of the
former one.

## Main results

* `DerivedGeometry.ClassicalPrestack.IsOpenPart.comap`: inverse images of open parts.
* `SatakeTheory.MainEquivalence.full_and_faithful_squareRootGerbeMap`: crystals and slices.
* `SatakeTheory.MainEquivalence.exists_couniversal_of_sliceChart`: the direct image.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.OneLabel (ZeroOver)

/-- **Inverse images of open parts** are open. -/
theorem DerivedGeometry.ClassicalPrestack.IsOpenPart.comap {k : Type u} [CommRing k]
    {X Y : ClassicalPrestack k} {U : ObjectProperty Y.obj} (hU : Y.IsOpenPart U)
    (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) : X.IsOpenPart fun x => U (F.obj x) where
  of_hom f := hU.of_hom (F.map f)
  exists_ideal := by
    have h (p : X.obj ⥤ CommAlgCat k) (w : F.toFunctor ⋙ Y.p = p) (x : X.obj)
        (hx : Algebra.FiniteType k (p.obj x)) :
        ∃ I : Ideal (p.obj x), ∀ (y : X.obj) (f : x ⟶ y),
          U (F.obj y) ↔ I.map (p.map f).hom = ⊤ := by
      subst w
      exact (@IsOpenPart.exists_ideal _ _ _ _ hU (F.obj x) hx).imp fun I hI y f => hI _ (F.map f)
    exact h _ F.w

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- Crystals with half-twisted pullback are half-twisted if pullback sees their endomorphisms. -/
theorem essImage_ofHalfTwisted_of_injective {X Y : ClassicalPrestack k} {L : StackLine X}
    {M : StackLine Y} (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory) (e : M.Iso (L.pullback F))
    {A : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)}
    (hA : Function.Injective ((pullbackCrystals (squareRootGerbeMap F e)).map : (A ⟶ A) → _))
    (h : (ofHalfTwisted M).essImage ((pullbackCrystals (squareRootGerbeMap F e)).obj A)) :
    (ofHalfTwisted L).essImage A := by
  have := (isStableCategory_qcoh (squareRootGerbe L).deRham).quasicategory
  have := (isStableCategory_qcoh (squareRootGerbe M).deRham).quasicategory
  obtain ⟨_, _⟩ := exists_isTriangulated_pullbackCrystals (squareRootGerbeMap F e)
  obtain ⟨W, ⟨i⟩⟩ := h
  let s := crystalAction (squareRootGerbe M) (gerbeCentre M)
  have hW : s.app ((ofHalfTwisted M).obj W) = -𝟙 _ :=
    (mem_halfTwisted_iff_eq_neg M ((ofHalfTwisted M).obj W)).1 W.as.as.2
  have hs : s.app ((pullbackCrystals (squareRootGerbeMap F e)).obj A) = -𝟙 _ :=
    (cancel_epi i.hom).1 ((s.naturality i.hom).trans ((congrArg (· ≫ i.hom) hW).trans
      ((Preadditive.neg_comp _ _).trans ((congrArg _ ((Category.id_comp _).trans
        (Category.comp_id _).symm)).trans (Preadditive.comp_neg _ _).symm))))
  refine ⟨SSet.hoObj ⟨A.as.as, (mem_halfTwisted_iff_eq_neg L A).2 (hA ?_)⟩, ⟨Iso.refl _⟩⟩
  refine (LanglandsTheory.sheafPullback_map_hoCentre_app (squareRootGerbeMap F e) (gerbeCentre M)
      (gerbeCentre L) (squareRootGerbeMap_negHom F e) A).trans (hs.trans ?_)
  rw [CategoryTheory.Functor.map_neg, CategoryTheory.Functor.map_id]

variable {B P M : ClassicalPrestack k} {p : P.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {q : P.toBasedCategory ⥤ᵇ M.toBasedCategory} {U : ObjectProperty B.obj} {L : StackLine B}
  {N : StackLine M}

/-- **Pullback of crystals to slices** is fully faithful, also on gerbes of square roots. -/
theorem full_and_faithful_squareRootGerbeMap
    (hM : ∀ x : M.obj, ∃ S : SliceChart p q U, Nonempty (S.base ⟶ x)) :
    (pullbackCrystals (squareRootGerbeMap q (.refl (N.pullback q)))).Full ∧
      (pullbackCrystals (squareRootGerbeMap q (.refl (N.pullback q)))).Faithful := by
  refine full_and_faithful_of_polynomial (hasUniversalPoints_squareRootGerbeMap hM) fun x _ 𝔭 =>
    ⟨x, 𝟙 x, ?_, ?_, fun b hb => ?_⟩
  · rw [CategoryTheory.Functor.map_id]
    exact .id _
  · rw [CategoryTheory.Functor.map_id]
    exact ⟨𝔭, rfl⟩
  · obtain ⟨c, hc, n, ε, hε⟩ := exists_isInitial_polynomial hM x
    let i : b ≅ c := hb.uniqueUpToIso hc
    have h := algebraMapOver_comp_map i.hom.right (StructuredArrow.w i.hom)
    exact ⟨n, (CommAlgCat.algEquivOfIso ((squareRootGerbe (N.pullback q)).p.mapIso
      ((StructuredArrow.proj _ _).mapIso i))).trans ε, fun a =>
        (congrArg (fun φ => ε (φ.hom a)) h).trans (hε a)⟩

/-- **Direct images of crystals with given maps to a stratum.** -/
theorem exists_couniversal_of_sliceChart (e : StackLine.Iso (N.pullback q) (L.pullback p))
    (hL : ∀ (t : (squareRootGerbe L).obj) [Algebra.Smooth k ((squareRootGerbe L).p.obj t)],
      (squareRootGerbe L).HasInfinitesimalLifting t → ∀ x : (squareRootGerbe L).obj,
        ∃ (d : (squareRootGerbe L).obj) (m : x ⟶ d) (n : t ⟶ d),
          ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
          ∀ {y : (squareRootGerbe L).obj} (f : x ⟶ y) (g : t ⟶ y), ∃! s : d ⟶ y,
            m ≫ s = f ∧ n ≫ s = g)
    (hK : ∀ (t : (squareRootGerbe (N.pullback q)).obj)
      [Algebra.Smooth k ((squareRootGerbe (N.pullback q)).p.obj t)],
      (squareRootGerbe (N.pullback q)).HasInfinitesimalLifting t →
        ∀ x : (squareRootGerbe (N.pullback q)).obj,
        ∃ (d : (squareRootGerbe (N.pullback q)).obj) (m : x ⟶ d) (n : t ⟶ d),
          ((squareRootGerbe (N.pullback q)).p.map m).hom.toRingHom.Smooth ∧
          ∀ {y : (squareRootGerbe (N.pullback q)).obj} (f : x ⟶ y) (g : t ⟶ y), ∃! s : d ⟶ y,
            m ≫ s = f ∧ n ≫ s = g)
    (hU : B.IsOpenPart U)
    (hM : ∀ x : M.obj, ∃ S : SliceChart p q U,
      (∃ ω : N.module S.base, Submodule.span (M.p.obj S.base) {ω} = ⊤) ∧ Nonempty (S.base ⟶ x))
    (hS : ∀ {A A' : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)},
      ZeroOver {y | U (SquareRootPoint.point y)} A → ZeroOver {y | U (SquareRootPoint.point y)} A' →
        Function.Bijective ((pullbackCrystals (squareRootGerbeMap p e)).map : (A ⟶ A') → _))
    (hS' : ∀ Z : StableHomotopy (isStableCategory_qcoh (squareRootGerbe (N.pullback q)).deRham),
      ZeroOver {y | U (p.obj (SquareRootPoint.point y))} Z →
        ∃ A, ZeroOver {y | U (SquareRootPoint.point y)} A ∧
          Nonempty ((pullbackCrystals (squareRootGerbeMap p e)).obj A ≅ Z))
    (ht : ∃ t : Triangulated.TStructure
        (StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)),
      ∀ n Z, t.ge n Z ↔ ZeroOver {y | U (SquareRootPoint.point y)} Z)
    {F : StableHomotopy (isStableCategory_halfTwisted L)}
    {Y : StableHomotopy (isStableCategory_halfTwisted N)}
    (c : ∀ S, ZeroOver {y | U (SquareRootPoint.point y)} ((ofHalfTwisted L).obj S) → ((F ⟶ S) ≃
      ((pullbackCrystals (squareRootGerbeMap q (.refl (N.pullback q)))).obj
        ((ofHalfTwisted N).obj Y) ⟶
          (pullbackCrystals (squareRootGerbeMap p e)).obj ((ofHalfTwisted L).obj S))))
    (hc : ∀ {S S'} (hS : ZeroOver _ ((ofHalfTwisted L).obj S))
      (hS' : ZeroOver _ ((ofHalfTwisted L).obj S')) (g : F ⟶ S) (m : S ⟶ S'),
      c S' hS' (g ≫ m) = c S hS g ≫
        (pullbackCrystals (squareRootGerbeMap p e)).map ((ofHalfTwisted L).map m)) :
    ∃ ε : (pullbackCrystals (squareRootGerbeMap q (.refl (N.pullback q)))).obj
        ((ofHalfTwisted N).obj Y) ⟶
          (pullbackCrystals (squareRootGerbeMap p e)).obj ((ofHalfTwisted L).obj F),
      (∀ K, Function.Bijective fun φ : K ⟶ (ofHalfTwisted N).obj Y =>
        (pullbackCrystals (squareRootGerbeMap q (.refl (N.pullback q)))).map φ ≫ ε) ∧
      ∀ S hS (g : F ⟶ S),
        ε ≫ (pullbackCrystals (squareRootGerbeMap p e)).map ((ofHalfTwisted L).map g) =
          c S hS g := by
  have (R : Type u) [CommRing R] [Algebra k R] :
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
    (DerivedCategory.nonempty_hasDerivedCategory _).some
  have hM' (x : M.obj) : ∃ S : SliceChart p q U, Nonempty (S.base ⟶ x) :=
    (hM x).imp fun S h => h.2
  let Q := pullbackCrystals (squareRootGerbeMap q (.refl (N.pullback q)))
  let P' := pullbackCrystals (squareRootGerbeMap p e)
  obtain ⟨_, _⟩ : Q.Full ∧ Q.Faithful := full_and_faithful_squareRootGerbeMap hM'
  obtain ⟨_, _⟩ : ∃ _ : Q.CommShift ℤ, Q.IsTriangulated := exists_isTriangulated_pullbackCrystals _
  obtain ⟨_, _⟩ : ∃ _ : P'.CommShift ℤ, P'.IsTriangulated :=
    exists_isTriangulated_pullbackCrystals _
  obtain ⟨R, ⟨adj⟩⟩ := exists_rightAdjoint_of_hasUniversalPoints
    (hasUniversalPoints_squareRootGerbeMap (N := N) hM')
  let _ := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have : R.IsTriangulated := adj.isTriangulated_rightAdjoint
  -- crystals that vanish over the open part and over its inverse image are kernels
  have hO {a b : (squareRootGerbe L).obj} (f : a ⟶ b) :
    U (SquareRootPoint.point a) → U (SquareRootPoint.point b) := hU.of_hom f.point
  have hO' {a b : (squareRootGerbe (N.pullback q)).obj} (f : a ⟶ b) :
    U (p.obj (SquareRootPoint.point a)) → U (p.obj (SquareRootPoint.point b)) :=
      hU.of_hom (p.map f.point)
  let V := restrictCrystals (X := squareRootGerbe L) (fun y => U (SquareRootPoint.point y)) hO
  let V' := restrictCrystals (X := squareRootGerbe (N.pullback q))
    (fun y => U (p.obj (SquareRootPoint.point y))) hO'
  obtain ⟨_, _⟩ : ∃ _ : V.CommShift ℤ, V.IsTriangulated := exists_isTriangulated_pullbackCrystals _
  obtain ⟨_, _⟩ : ∃ _ : V'.CommShift ℤ, V'.IsTriangulated :=
    exists_isTriangulated_pullbackCrystals _
  have := Triangulated.isTriangulated_kernel (ofHalfTwisted L ⋙ V)
  have := Triangulated.isTriangulated_kernel V'
  have hV (S) : (ofHalfTwisted L ⋙ V).kernel S ↔
      ZeroOver {y | U (SquareRootPoint.point y)} ((ofHalfTwisted L).obj S) :=
    isZero_restrictCrystals_iff hO
  have hV' (S) : V'.kernel S ↔ ZeroOver {y | U (p.obj (SquareRootPoint.point y))} S :=
    isZero_restrictCrystals_iff hO'
  obtain ⟨t, ht⟩ := ht
  obtain ⟨s, hs⟩ := exists_tStructure_halfTwisted L t
  obtain ⟨A, T, hA, hT, i, r, δ, h⟩ := s.exists_triangle_zero_one F
  have hA' : (ofHalfTwisted L ⋙ V).kernel.leftOrthogonal A := fun S f hS =>
    s.zero' f hA ((hs 1 S).2.2 ((ht 1 _).2 ((hV S).1 hS)))
  refine (exists_couniversal_of_reflection (ofHalfTwisted L ⋙ P') adj
    (𝒯 := (ofHalfTwisted L ⋙ V).kernel) (𝒬 := (ofHalfTwisted (N.pullback q)).essImage)
    (𝒵 := (ofHalfTwisted (N.pullback q)).essImage ⊓ V'.kernel)
    (fun h₁ h₂ => (hS ((hV _).1 h₁) ((hV _).1 h₂)).comp
      ((Functor.FullyFaithful.ofFullyFaithful (ofHalfTwisted L)).map_bijective _ _))
    (fun Z hZ => ?_) (fun C hC hC' => ?_) h ((hV T).2 ((ht 1 _).1 ((hs 1 T).2.1 hT))) hA'
    (isZero_obj_of_sliceChart hL e hU hM adj fun Z hZ f => hA' f ((hV Z).2 hZ))
    (Y := (ofHalfTwisted N).obj Y) ⟨(pullHalfTwisted q (.refl _)).obj Y, ⟨eqToIso (Functor.congr_obj
      (pullHalfTwisted_comp_ofHalfTwisted q (.refl (N.pullback q))) Y)⟩⟩
    ⟨(pullHalfTwisted p e).obj T,
      ⟨eqToIso (Functor.congr_obj (pullHalfTwisted_comp_ofHalfTwisted p e) T)⟩⟩
    (fun S hS => c S ((hV S).1 hS)) fun hS hS' g m => hc _ _ g m).imp
      fun _ h => ⟨h.1, fun S hS => h.2 S ((hV S).2 hS)⟩
  · obtain ⟨A, hA, ⟨z⟩⟩ := hS' Z ((hV' Z).1 hZ.2)
    obtain ⟨S, ⟨i⟩⟩ := essImage_ofHalfTwisted_of_injective p e (hS hA hA).1
      (ObjectProperty.prop_of_iso _ z.symm hZ.1)
    exact ⟨S, ((isZero_restrictCrystals_iff hO).2 hA).of_iso (V.mapIso i), ⟨P'.mapIso i ≪≫ z⟩⟩
  · obtain ⟨C', ⟨i⟩⟩ := hC
    have h := isZero_obj_of_sliceChart (p := BasedFunctor.id P.toBasedCategory) (L := N.pullback q)
      hK (.refl (N.pullback q)) (hU.comap p) (fun x => by
        obtain ⟨S, hω, hv⟩ := hM x
        exact ⟨{ S with
          hasInfinitesimalLifting := S.chart.hasInfinitesimalLifting
          iff_map_eq_top := S.iff_map_eq_top }, hω, hv⟩) adj (A := C') fun Z hZ f =>
        (ofHalfTwisted (N.pullback q)).map_injective
          (((Preadditive.IsIso.comp_left_eq_zero i.inv _).1
            (hC' (i.inv ≫ (ofHalfTwisted (N.pullback q)).map f)
              ⟨⟨Z, ⟨Iso.refl _⟩⟩, (hV' _).2 hZ⟩)).trans (Functor.map_zero _ _ _).symm)
    exact h.of_iso (R.mapIso (i.symm ≪≫ eqToIso (Functor.congr_obj (pullbackCrystals_eq_id
      (F := squareRootGerbeMap (BasedFunctor.id P.toBasedCategory) (.refl (N.pullback q))) rfl)
        ((ofHalfTwisted (N.pullback q)).obj C')).symm))

end SatakeTheory.MainEquivalence

end
