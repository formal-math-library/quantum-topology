import Canon.Lemmas.CategoryTheory.Triangulated.IsoLocus
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.SplitStrata
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.DiagonalMorphisms
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.StratumInduction
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.StratumMorphisms

/-!
# Crystals on the tuples form a full subcategory

Let invariants split off on products with `B`, as for the classifying stack of a reductive group.
Then pullback from the tuples of points to the spread prestack `B_{X^J}` is fully faithful.  Over
the tuples of distinct points it is a split embedding.  Morphisms between sheaves on one stratum are
those over the tuples of distinct points, and all sheaves are extensions of such sheaves.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.Tori.exists_map_eq_of_stratum`: fullness on a stratum;
* `SatakeTheory.Tori.isIso_unit_spreadProj`: pullback is fully faithful if pushforward keeps supports.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite DerivedGeometry
  LanglandsStatement

noncomputable section

namespace SatakeTheory.Tori

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara

/-- Let `P` and `Q` have retractions that correspond along `t` and `t₀`, and let `Q` be full.  Then
morphisms of values of `P` are values of `P` after `t`. -/
theorem exists_map_map_eq {A S A' S' : Type*} [Category* A] [Category* S] [Category* A']
    [Category* S'] {P : A ⥤ S} {R : S ⥤ A} (i : P ⋙ R ≅ 𝟭 A) {t : S ⥤ S'} {t₀ : A ⥤ A'}
    {Q : A' ⥤ S'} [Q.Full] {R' : S' ⥤ A'} (j : Q ⋙ R' ≅ 𝟭 A') (α : P ⋙ t ≅ t₀ ⋙ Q)
    (β : t ⋙ R' ≅ R ⋙ t₀) {Z N : A} (f : P.obj Z ⟶ P.obj N) :
    ∃ g : Z ⟶ N, t.map (P.map g) = t.map f := by
  obtain ⟨h, hh⟩ := Q.map_surjective (α.inv.app Z ≫ t.map f ≫ α.hom.app N)
  let w : t₀ ≅ t₀ := t₀.leftUnitor.symm ≪≫ Functor.isoWhiskerRight i.symm t₀ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft P β.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α R' ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft t₀ j ≪≫ t₀.rightUnitor
  have hw : ∀ Z, w.hom.app Z = t₀.map (i.inv.app Z) ≫ β.inv.app (P.obj Z) ≫
    R'.map (α.hom.app Z) ≫ j.hom.app (t₀.obj Z) := fun Z => by simp [w]
  let g : Z ⟶ N := i.inv.app Z ≫ R.map f ≫ i.hom.app N
  have hg : t₀.map g = h := by
    rw [← cancel_epi (w.hom.app Z), ← w.hom.naturality, hw, hw]
    have h₁ := j.hom.naturality h
    have h₂ : t₀.map (R.map f) ≫ β.inv.app (P.obj N) = β.inv.app (P.obj Z) ≫ R'.map (t.map f) :=
      β.inv.naturality f
    simp only [Functor.comp_map, Functor.id_map] at h₁
    simp only [g, Functor.map_comp, Category.assoc, ← h₁, hh]
    have e₁ : t₀.map (i.hom.app N) ≫ t₀.map (i.inv.app N) = 𝟙 _ := by
      rw [← t₀.map_comp, Iso.hom_inv_id_app, t₀.map_id]
    have e₂ : R'.map (α.hom.app Z) ≫ R'.map (α.inv.app Z) = 𝟙 _ := by
      rw [← R'.map_comp, Iso.hom_inv_id_app, R'.map_id]
    rw [reassoc_of% e₁, reassoc_of% h₂, reassoc_of% e₂]
  refine ⟨g, ?_⟩
  have h₁ := α.hom.naturality g
  rw [← cancel_mono (α.hom.app N)]
  exact h₁.trans (by simp [hg, hh])

/-- Pullbacks are zero on a locus if the sheaf is. -/
theorem isZero_restrictTo_sheafPullback {k : Type u} [Field k] [CharZero k]
    {W : ClassicalPrestack k} {S O : Set W.obj} (h : CutOut W S O) {U V : Prestack k}
    {t : U ⟶ deRham W} {N : qcohHo.obj (op U)} (hN : IsZero ((restrictTo t h).obj N)) (f : V ⟶ U) :
    IsZero ((restrictTo (f ≫ t) h).obj ((sheafPullback f).obj N)) :=
  (isZero_sheafPullback_subprestackMap_iff _ _).2 fun y hy n =>
    (homologyVanishes_sheafPullback_iff f N y n).2
      ((isZero_sheafPullback_subprestackMap_iff _ N).1 hN _ hy n)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {B : Prestack k} (hB : IsDerivedStack B.obj)
  (hI : CoarseFunctor.SplitsInvariants B)

variable {J : Type u} [Fintype J] {s : tuplesDeRham X J ⟶ spreadPrestack X B J}
  (hs : s ≫ spreadProj X B J = 𝟙 _)

include hs in
omit [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] [Fintype J] [CharZero k] in
/-- A section over the tuples of points restricts to one over the tuples of distinct points. -/
theorem exists_distinctSection (r : Setoid J) :
    ∃ s' : distinctTuples X (Quotient r) ⟶ distinctSpread X B (Quotient r),
      s' ≫ distinctSpreadProj X B (Quotient r) = 𝟙 _ ∧
        s' ≫ distinctSpreadInclusion X B (Quotient r) ≫
          spreadDiagonal X B (Quotient.mk r : J → Quotient r) =
            (distinctInclusion X (Quotient r) ≫
              tuplesDiagonal X (Quotient.mk r : J → Quotient r)) ≫ s := by
  have h := isPullback_distinct_diagonal (B := B) X r
  let t₀ := distinctInclusion X (Quotient r) ≫ tuplesDiagonal X (Quotient.mk r : J → Quotient r)
  have w := congrArg (fun φ : distinctTuples X (Quotient r) ⟶ tuplesDeRham X J => φ.hom.left)
    (show 𝟙 _ ≫ t₀ = (t₀ ≫ s) ≫ spreadProj X B J by
      rw [Category.assoc, hs, Category.id_comp, Category.comp_id])
  refine ⟨ObjectProperty.homMk (Over.homMk (h.lift _ _ w) ?_), ?_, ?_⟩
  · rw [← Over.w (distinctSpreadProj X B (Quotient r)).hom]
    exact (h.lift_fst_assoc _ _ w _).trans (Category.id_comp _)
  · exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (h.lift_fst _ _ w))
  · exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (h.lift_snd _ _ w))

include hB hI hs in
/-- **Pullback to the spread prestack is full on strata.** -/
theorem exists_map_eq_of_stratum {r : Setoid J} {Z N : qcohHo.obj (op (tuplesDeRham X J))}
    (hN : ∀ s : Setoid J, r < s →
      IsZero ((restrictTo (tuplesToPower X J) (cutOut_constantOn s)).obj N))
    (hZ : AcyclicOver (tuplesToPower X J) (avoidingOn X J r) Z)
    (f : (sheafPullback (spreadProj X B J)).obj Z ⟶ (sheafPullback (spreadProj X B J)).obj N) :
    ∃ g : Z ⟶ N, (sheafPullback (spreadProj X B J)).map g = f := by
  obtain ⟨s', hs', hs''⟩ := exists_distinctSection hs r
  have := (CoarseFunctor.isSplitEmbedding_distinctSpreadProj X hB hI (Quotient r)).full
  let t := distinctSpreadInclusion X B (Quotient r) ≫
    spreadDiagonal X B (Quotient.mk r : J → Quotient r)
  let t₀ := distinctInclusion X (Quotient r) ≫ tuplesDiagonal X (Quotient.mk r : J → Quotient r)
  have w : distinctSpreadProj X B (Quotient r) ≫ t₀ = t ≫ spreadProj X B J :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (isPullback_distinct_diagonal X r).w)
  have e {Y Y' Z Z' : Prestack k} {a : Y ⟶ Y'} {b : Y' ⟶ Z} {c : Y ⟶ Z'} {d : Z' ⟶ Z}
      (h : a ≫ b = c ≫ d) :
      sheafPullback b ⋙ sheafPullback a = sheafPullback d ⋙ sheafPullback c :=
    (sheafPullback_comp _ _).symm.trans ((congrArg sheafPullback h).trans (sheafPullback_comp _ _))
  have e' {Y Z : Prestack k} {a : Y ⟶ Z} {b : Z ⟶ Y} (h : a ≫ b = 𝟙 Y) :
      sheafPullback b ⋙ sheafPullback a = 𝟭 _ :=
    (sheafPullback_comp _ _).symm.trans ((congrArg sheafPullback h).trans (sheafPullback_id _))
  obtain ⟨g, hg⟩ := exists_map_map_eq (eqToIso (e' hs)) (eqToIso (e' hs')) (eqToIso (e w.symm))
    (eqToIso (e hs'')) f
  exact ⟨g, (bijective_map_stratum (fun s hs => isZero_restrictTo_sheafPullback _ (hN s hs) _)
    (hZ.sheafPullback_obj _)).1 hg⟩

/-- A unit is invertible if the counit of the value is a value. -/
theorem isIso_unit_of_map_eq {A S : Type*} [Category* A] [Category* S] {P : A ⥤ S} {G : S ⥤ A}
    (adj : P ⊣ G) [P.Faithful] {N : A} {g : G.obj (P.obj N) ⟶ N}
    (hg : P.map g = adj.counit.app (P.obj N)) : IsIso (adj.unit.app N) :=
  ⟨g, P.map_injective (by simp [hg]), (adj.homEquiv _ _).symm.injective
    (by simp [adj.homEquiv_counit, hg])⟩

include hB hI hs in
/-- **Pullback to the spread prestack is fully faithful.** -/
theorem isIso_unit_spreadProj
    {G : qcohHo.obj (op (spreadPrestack X B J)) ⥤ qcohHo.obj (op (tuplesDeRham X J))}
    (adj : sheafPullback (spreadProj X B J) ⊣ G)
    (hG : ∀ (r : Setoid J) N, AcyclicOver (tuplesToPower X J) (avoidingOn X J r) N →
      AcyclicOver (tuplesToPower X J) (avoidingOn X J r)
        (G.obj ((sheafPullback (spreadProj X B J)).obj N))) (N) : IsIso (adj.unit.app N) := by
  obtain ⟨_, _, _, _, _, _, -, _, -, -, hψ⟩ := exists_triangulated_qcohHo (k := k)
  have : (sheafPullback (spreadProj X B J)).Faithful := by
    have h : sheafPullback (spreadProj X B J) ⋙ sheafPullback s = 𝟭 _ :=
      (sheafPullback_comp _ _).symm.trans ((congrArg sheafPullback hs).trans (sheafPullback_id _))
    have : (sheafPullback (spreadProj X B J) ⋙ sheafPullback s).Faithful := h ▸ inferInstance
    exact Functor.Faithful.of_comp _ (sheafPullback s)
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  have : Finite (Setoid J) := Finite.of_injective (fun r : Setoid J => r.r)
    fun _ _ h => Setoid.ext fun i j => iff_of_eq (congrFun₂ h i j)
  have h := induction_strata (tuplesToPower X J) hψ cutOut_constantOn constantOn_sup
    (Set.eq_univ_of_forall fun _ {_ _} hij => congrArg _ hij)
    (P := NatTrans.shiftInvertible adj.unit) (fun T hT h₁ h₃ =>
      ObjectProperty.ext_of_isTriangulatedClosed₂ _ T hT h₁ h₃) (fun r M hM hM' n => ?_) N
  · exact (NatTrans.isIso_app_iff_of_iso adj.unit ((shiftFunctorZero _ ℤ).app N)).1 (h 0)
  · have hz {Y : Prestack k} (f : Y ⟶ tuplesDeRham X J) (h : IsZero ((sheafPullback f).obj M)) :
        IsZero ((sheafPullback f).obj (M⟦n⟧)) :=
      (((sheafPullback f).commShiftIso n).app M).isZero_iff.2 ((shiftFunctor _ n).map_isZero h)
    have hMn : AcyclicOver (tuplesToPower X J) (avoidingOn X J r) (M⟦n⟧) :=
      (isZero_sheafPullback_subprestackMap_iff (subprestack.preimage_closed
        (cutOut_constantOn r).deRhamSet_open_closed _) _).1 (hz _
          ((isZero_sheafPullback_subprestackMap_iff _ M).2 hM))
    obtain ⟨g, hg⟩ := exists_map_eq_of_stratum hB hI hs (fun s hs => hz _ (hM' s hs))
      (hG r _ hMn) (adj.counit.app _)
    exact isIso_unit_of_map_eq adj hg

end SatakeTheory.Tori
