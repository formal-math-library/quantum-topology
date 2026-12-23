import Canon.Lemmas.MainEquivalence.Crystals.Proofs.GluedShifts
import Canon.Lemmas.MainEquivalence.DirectImage.Complement
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.LocalCovectors
import Canon.Lemmas.MainEquivalence.LocallyClosed.Proofs.PartTriangle

/-!
# Crystals on a closed subscheme and on its complement

Let a scheme be the union of a closed subscheme and an open one.  Maps out of a crystal that is zero
on the open part are seen on the closed one, and maps into a crystal that is zero on the closed part
are seen on the open one.  If inverse image from a base to each of the two parts is fully faithful,
as for a section of a projective line and its complement, then the part of `p^* N` on the closed
subscheme has the universal arrow to `p^* N`, and all maps to `p^* N` are sums.

## Main results

* `SatakeTheory.MainEquivalence.bijective_hoPullback_map_of_open`,
  `SatakeTheory.MainEquivalence.isLeftAdjoint_hoPullback_of_open`: covers of the complement of a
  cut-out locus.
* `SatakeTheory.CoarseFunctor.Joint.bijective_inverse_map_of_isZero_open`,
  `SatakeTheory.CoarseFunctor.Joint.bijective_inverse_map_of_isZero_closed`: the two parts of a
  scheme.
* `SatakeTheory.CoarseFunctor.Joint.exists_isComplement_of_immersions`: inverse images.
-/

universe u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry Opposite DerivedGeometry
  DerivedGeometry.ClassicalPrestack LanglandsTheory
open DerivedGeometry.ClosedSupport (pointRange)
open LanglandsTheory.Kashiwara (CutOut cutOut_pointRange locusPoints locusPoints_of_hom
  isReduced_obj_classicalPointAt)
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X E : ClassicalPrestack k} {S O : Set X.obj}
  {Φ : E.toBasedCategory ⥤ᵇ X.toBasedCategory} (h : CutOut X S O) (hΦ : CoversLocus Φ O)
  (hff : ∀ a b : E.obj, _root_.IsReduced (E.p.obj b) → Function.Bijective (Φ.map : (a ⟶ b) → _))

include h hΦ hff

/-- Pullback to a cover of the complement of a cut-out locus is restriction to the complement. -/
theorem exists_hoPullback_eq_restrictOpen : ∃ Ψ, (hoPullback Ψ).IsEquivalence ∧ hoPullback Φ =
    hoPullback (restrictPointsι X (locusPoints O) locusPoints_of_hom) ⋙ hoPullback Ψ := by
  let ι := restrictPointsι X (locusPoints O) locusPoints_of_hom
  have hO := locusPoints_obj_of_inter (S := Set.univ) h (Φ := Φ) (by rwa [Set.univ_inter])
  let Ψ : E.toBasedCategory ⥤ᵇ _ := restrictPointsLift (hP := locusPoints_of_hom) Φ hO
  have := Prestack.quasicategory_qcoh (deRham (restrictPoints X (locusPoints O) locusPoints_of_hom))
  have := Prestack.quasicategory_qcoh E.deRham
  have := InfinityCat.isEquivalence_hoFunctor_map (isEquivalence_dmodPullback_of_smooth (Φ := Ψ)
    (fun a b hb => bijective_map_restrictPointsLift hff hO a b hb) fun a ha p => by
      obtain ⟨b, m, hm⟩ := hΦ.exists_smooth a.obj (a.property _ (𝟙 _) ha) ha p
      exact ⟨b, ObjectProperty.homMk m, hm⟩)
  have h₁ : (hoPullback Ψ).IsEquivalence := inferInstance
  have h₂ : hoPullback Φ = hoPullback ι ⋙ hoPullback Ψ := (hoPullback_comp Ψ ι).symm
  exact ⟨Ψ, h₁, h₂⟩

/-- **Maps into a crystal that vanishes over a cut-out locus** are seen on a cover of the
complement. -/
theorem bijective_hoPullback_map_of_open {M N : HoCrystals X} (hN : ZeroOver S N) :
    Function.Bijective ((hoPullback Φ).map : (M ⟶ N) → _) := by
  obtain ⟨Ψ, _, hΨ⟩ := exists_hoPullback_eq_restrictOpen h hΦ hff
  rw [hΨ]
  exact (Functor.FullyFaithful.map_bijective (.ofFullyFaithful (hoPullback Ψ)) _ _).comp
    (bijective_restrictOpen h hN)

/-- **Pullback to a cover of the complement** has a right adjoint. -/
theorem isLeftAdjoint_hoPullback_of_open : (hoPullback Φ).IsLeftAdjoint := by
  obtain ⟨Ψ, _, hΨ⟩ := exists_hoPullback_eq_restrictOpen h hΦ hff
  have := mono_dgPointsMap_restrictPointsι (X := X) (locusPoints O) locusPoints_of_hom
  obtain ⟨R, adj, -⟩ := exists_rightAdjoint_of_cutOut _ (cutOut_locusPoints h)
    (range_dgPointsMap_restrictPointsι (locusPoints O) locusPoints_of_hom)
  have : (hoPullback (restrictPointsι X (locusPoints O) locusPoints_of_hom)).IsLeftAdjoint :=
    adj.isLeftAdjoint
  rw [hΨ]
  infer_instance

/-- The crystals that restrict to zero on a cover of the complement. -/
theorem isZero_hoPullback_iff_of_open {M : HoCrystals X} :
    IsZero ((hoPullback Φ).obj M) ↔ ZeroOver O M := by
  obtain ⟨Ψ, _, hΨ⟩ := exists_hoPullback_eq_restrictOpen h hΦ hff
  rw [hΨ]
  let P : StableHomotopy (Prestack.isStableCategory_qcoh (restrictPoints X (locusPoints O)
    locusPoints_of_hom).deRham) ⥤ StableHomotopy (Prestack.isStableCategory_qcoh E.deRham) :=
    hoPullback Ψ
  have : P.IsEquivalence := ‹(hoPullback Ψ).IsEquivalence›
  exact Iff.trans ⟨fun hM => IsZero.of_full_of_faithful_of_isZero P _ hM, fun hM => P.map_isZero hM⟩
    (isZero_locus_iff h.mem_open_of_hom)

end SatakeTheory.MainEquivalence

namespace SatakeTheory.CoarseFunctor.Joint

open SatakeTheory.MainEquivalence

attribute [local instance] commShiftHoPull

variable {k : Type u} [Field k]

section Immersion

variable {X Y : Over (Spec (CommRingCat.of k))} (g : X ⟶ Y) [IsImmersion g.left]

/-- Points of an immersed scheme have the maps of their images. -/
theorem bijective_map_pointsMap (a b) :
    Function.Bijective ((ofFunctorMap (pointsMap g)).map : (a ⟶ b) → _) :=
  have : Mono g := Over.mono_of_mono_left _
  bijective_map_ofFunctorMap _ (fun _ _ _ h => (cancel_mono g).1 h) a b

/-- The reduced points with image in an immersed scheme come from its points. -/
theorem exists_pointsMap_obj {a} (hred : _root_.IsReduced ((ofFunctor
    ((Scheme.schemePoints (.of k)).obj Y)).p.obj a)) (ha : pointRange a ⊆ Set.range g.left) :
    ∃ b, (ofFunctorMap (pointsMap g)).obj b = a := by
  have : AlgebraicGeometry.IsReduced (unop ((algSpec (CommRingCat.of k)).rightOp.obj a.1)).left :=
    have : _root_.IsReduced a.1 := hred
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of a.1)))
  obtain ⟨t, ht⟩ := exists_lift_over_of_range_subset g a.2 ha
  exact ⟨((Scheme.schemePoints (CommRingCat.of k)).obj X).elementsMk a.1 t,
    Sigma.ext rfl (heq_of_eq ht)⟩

/-- An immersed scheme covers its image. -/
theorem coversLocus_pointsMap :
    CoversLocus (ofFunctorMap (pointsMap g)) {a | pointRange a ⊆ Set.range g.left} where
  mem b _ := by
    rintro _ ⟨y, rfl⟩
    exact ⟨(b.2 : _ ⟶ X).left y, rfl⟩
  exists_smooth a ha hred p := by
    obtain ⟨b, rfl⟩ := exists_pointsMap_obj g hred ha
    refine ⟨b, 𝟙 _, ?_⟩
    rw [CategoryTheory.Functor.map_id]
    exact ⟨RingHom.Smooth.id _, p, rfl⟩

/-- The crystals that restrict to zero on an immersed scheme. -/
theorem isZero_inverse_iff [CharZero k] {M : Crystals ((Scheme.schemePoints (.of k)).obj Y)} :
    IsZero ((inverse (pointsMap g)).obj M) ↔ ZeroOver {a | pointRange a ⊆ Set.range g.left} M := by
  refine isZero_iff_zeroOver_univ.trans ((zeroOver_pullback_iff (O := Set.univ)).trans
    (forall_congr' fun y => imp_congr_left ?_))
  have hy := isReduced_obj_classicalPointAt y
  exact ⟨fun ⟨_, z, hz⟩ => hz ▸ (coversLocus_pointsMap g).mem z (hz.symm ▸ hy :),
    fun ha => ⟨trivial, exists_pointsMap_obj g hy ha⟩⟩

end Immersion

variable {X Y U Z : Over (Spec (CommRingCat.of k))} (p : X ⟶ Y) (i : Z ⟶ X) (j : U ⟶ X)
  [IsOpenImmersion j.left] (h : Set.range i.left = (Set.range j.left)ᶜ) [IsSeparated X.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]

include h

/-- The points of a closed subscheme and of its complement. -/
theorem cutOut_immersions : CutOut (ofFunctor ((Scheme.schemePoints (.of k)).obj X))
    {a | pointRange a ⊆ Set.range i.left} {a | pointRange a ⊆ Set.range j.left} := by
  rw [h]
  exact cutOut_pointRange X.hom j.left.isOpenEmbedding.isOpen_range

variable [CharZero k] [IsClosedImmersion i.left]
  {M N : Crystals ((Scheme.schemePoints (.of k)).obj X)}

/-- **Maps out of a crystal that is zero on the complement** of a closed subscheme are seen on the
subscheme. -/
theorem bijective_inverse_map_of_isZero_open (hM : IsZero ((inverse (pointsMap j)).obj M)) :
    Function.Bijective ((inverse (pointsMap i)).map : (M ⟶ N) → _) :=
  (coversLocus_pointsMap i).bijective_hoPullback_map (fun a b _ => bijective_map_pointsMap i a b)
    (cutOut_immersions i j h) (OneLabel.mem_zeroCrystals_iff.2 ((isZero_inverse_iff j).1 hM))

/-- **Maps into a crystal that is zero on a closed subscheme** are seen on the complement. -/
theorem bijective_inverse_map_of_isZero_closed (hN : IsZero ((inverse (pointsMap i)).obj N)) :
    Function.Bijective ((inverse (pointsMap j)).map : (M ⟶ N) → _) :=
  bijective_hoPullback_map_of_open (cutOut_immersions i j h) (coversLocus_pointsMap j)
    (fun a b _ => bijective_map_pointsMap j a b) ((isZero_inverse_iff i).1 hN)

/-- **The part of an inverse image on a closed subscheme** has the universal arrow to it, and all
morphisms to the inverse image are sums, if the base has the sheaves of the subscheme and the
complement is homotopy invariant over it. -/
theorem exists_isComplement_of_immersions
    (hi : (inverse (pointsMap p) ⋙ inverse (pointsMap i)).FullyFaithful)
    (hj : (inverse (pointsMap p) ⋙ inverse (pointsMap j)).FullyFaithful)
    (N : Crystals ((Scheme.schemePoints (.of k)).obj Y)) :
    ∃ (A : Crystals ((Scheme.schemePoints (.of k)).obj X)) (a : A ⟶ (inverse (pointsMap p)).obj N),
      IsZero ((inverse (pointsMap j)).obj A) ∧ IsIso ((inverse (pointsMap i)).map a) ∧
        (inverse (pointsMap p)).IsUniversalArrowTo a ∧ (inverse (pointsMap p)).IsComplement a := by
  have := isTriangulated_hoPull (deRhamMap (ofFunctorMap (pointsMap i)))
  have := isTriangulated_hoPull (deRhamMap (ofFunctorMap (pointsMap j)))
  obtain ⟨A, C, a, b, d, hT, hA, hC⟩ := exists_partTriangle (cutOut_immersions i j h)
    ((inverse (pointsMap p)).obj N)
  have hA' := (isZero_inverse_iff j).2 hA
  have hC' := (isZero_inverse_iff i).2 hC
  exact ⟨A, a, hA', (Triangle.isZero₃_iff_isIso₁ _ ((inverse (pointsMap i)).map_distinguished _
    hT)).1 hC', Functor.isComplement_of_parts _ _ hi hj hT hA' hC'
      (fun _ => bijective_inverse_map_of_isZero_open i j h hA')
      (fun _ => bijective_inverse_map_of_isZero_closed i j h hC')⟩

end SatakeTheory.CoarseFunctor.Joint
