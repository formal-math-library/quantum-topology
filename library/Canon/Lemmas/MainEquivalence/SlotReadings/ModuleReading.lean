import Canon.Lemmas.LanglandsTheory.ModuleLabels.FromSheaves
import Canon.Lemmas.MainEquivalence.SlotReadings.SlotReading
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.ReadingSections

/-!
# Sheaves on local systems with points are their own readings

A sheaf on local systems with `n` points of a curve is a sheaf on the spectral spaces of the module
with `n` labels.  Its reading on local systems with `n` points is the sheaf itself.

## Main definitions and results

* `SatakeTheory.MainEquivalence.CommonSlots.moduleAlone`: the module with its own labels.
* `SatakeTheory.MainEquivalence.exists_moduleSection`: the readings.
-/

universe u w

open CategoryTheory AlgebraicGeometry Limits CartesianMonoidalCategory DerivedGeometry InfinityCat
  LanglandsStatement SSet Simplicial LanglandsStatement.HeckeActionOperad LanglandsSpectral
  LanglandsTheory.SpectralFibration LanglandsTheory.ModuleLabels SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

variable (n : ℕ)

namespace CommonSlots

/-- The module with `n` labels, with its own labels. -/
@[simps operator]
def moduleAlone : CommonSlots.{w} (Fin n) where
  operator := moduleObject n
  cluster s := match s with
    | .module => fun _ _ => trivial
  mark s := match s with
    | .module => id

theorem mark_moduleAlone (s : Slot (moduleObject.{w} n)) (h : s = .module) (i : Fin s.labels) :
    (moduleAlone.{w} n).mark s i = Fin.cast (congrArg Slot.labels h) i := by
  subst h
  rfl

/-- The identity of the module. -/
abbrev aloneIdentity : nerve (Operations.{u} n) _⦋0⦌ :=
  nerveEquiv.symm (InfinityCat.Operation.identity
    (π := forget.{u + 1} (Fin n) ⋙ HeckeActionOperad.toFinPtd) (moduleAlone n) (labelRoot.{u} n))

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (W : Prestack k)

/-- Local systems with `n` points at the identity of the module. -/
theorem aloneIdentity_points :
    lift (SSet.const (aloneIdentity.{u} n)) (𝟙 _) ≫ points x₀ W n ≫ pullback.fst _ _ =
      toPoints X W n := by
  have h := (isMove_points (n := n) x₀ W).comp (lift (SSet.const (aloneIdentity.{u} n)) (𝟙 _))
  rw [lift_snd_assoc, Category.id_comp] at h
  refine h.unique (isMove_toPoints X W n) ?_
  rw [toPoints_hom]
  refine tuples_ext_of_fst (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) fun v _ => ?_
  · have h₁ := points_toOperation x₀ W n
    have h₂ := labelTuples_operations X n
    simp only [Category.assoc] at h₁ h₂ ⊢
    refine (congrArg (_ ≫ ·) h₁).trans (Eq.trans ?_ (congrArg (_ ≫ ·) h₂).symm)
    rw [lift_fst_assoc, SSet.const_comp]
    exact (congrArg SSet.const (ComposableArrows.ext₀ rfl)).trans (SSet.comp_const _ _).symm
  · have h₁ : points x₀ W n ≫ pullback.fst _ _ ≫ localSystemPoints.toAlgebras X W =
        snd _ _ ≫ Prestack.dgPoints.algebra _ ≫ toAnimated k := by
      rw [pullback.condition, ← Category.assoc, points_algebra, Category.assoc]
    have h₂ := (congrArg (systemTuples X W n ≫ ·) (labelTuples_toAlgebras X n)).trans
      (systemTuples_proj X W n)
    simp only [Category.assoc] at h₂ ⊢
    refine (congrArg (_ ≫ ·) h₁).trans (Eq.trans ?_ h₂.symm)
    rw [lift_snd_assoc, Category.id_comp]
    rfl
  · obtain ⟨_, e⟩ := exists_points_app x₀ W n
      ((lift (SSet.const (aloneIdentity.{u} n)) (𝟙 _)).app _ v) rfl
    have e' : (systemTuples X W n ≫ labelTuples X n) ≫ tupleChains X =
        systemElements W n ≫ nerveMap (labelTupleFunctor X n) :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (labelTuples_chains X n)).trans
        (Category.assoc _ _ _).symm)
    rw [e']
    refine e.trans (Eq.trans (tuple_element_ext rfl fun i i' hi => ?_)
      (rfl : (labelTupleFunctor X n).obj (nerveEquiv ((systemElements W n).app _ v)) = _))
    refine congrArg (nerveEquiv ((systemElements W n).app _ v)).2.down (congrArg ULift.up ?_)
    exact (mark_moduleAlone n _ (outputSlot_labelIdentity n) i).trans (Fin.ext hi)

/-- These are the points over the identity of the module. -/
theorem toLabelPoints_snd : toLabelPoints X W n ≫ pullback.snd _ _ =
    lift (SSet.const (aloneIdentity.{u} n)) (𝟙 _) ≫ points x₀ W n := by
  refine (pullback.lift_snd _ _ _).trans (pullback.hom_ext ((pullback.lift_fst _ _ _).trans ?_)
    ((pullback.lift_snd _ _ _).trans ?_))
  · rw [Category.assoc, aloneIdentity_points]
  · rw [Category.assoc, points_algebra, lift_snd_assoc, Category.id_comp]

end CommonSlots

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (W : Prestack k)

/-- **The reading of a sheaf** on local systems with points, as a module, is the sheaf. -/
theorem exists_moduleSection :
    ∃ s : (Prestack.QCoh (localSystemsWithTuples X W (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
        pullback (nerveMap (CommonSlots.forget.{u + 1} (Fin n))) (spectralFamily.proj X W),
      s ≫ pullback.fst _ _ = SSet.const (nerveEquiv.symm (CommonSlots.moduleAlone n)) ∧
      s ≫ pullback.snd _ _ = fromTupleSheaves X W n ≫ (fibre _ _).ι ∧
      s ≫ slotReading x₀ W n =
        constantFamily.ofSections (systemAlgebras X W n) (moduleFamilyProj k) := by
  let v : nerve (CommonSlots.{u + 1} (Fin n)) _⦋0⦌ := nerveEquiv.symm (CommonSlots.moduleAlone n)
  have hs : SSet.const v ≫ nerveMap (CommonSlots.forget.{u + 1} (Fin n)) =
      (fromTupleSheaves X W n ≫ (fibre _ _).ι) ≫ spectralFamily.proj X W := by
    refine (SSet.const_comp _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans (SSet.comp_const _ _))).symm)
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  let s := pullback.lift (SSet.const v) _ hs
  have hs' : s ≫ pullback.snd _ _ = fromTupleSheaves X W n ≫ (fibre _ _).ι :=
    pullback.lift_snd _ _ _
  refine ⟨s, pullback.lift_fst _ _ _, hs', ?_⟩
  have hl : fromTupleSheaves X W n ≫ (fibre _ _).ι = correspondenceFamily.ofSections
      (eq_labelRoot.{u} n) _ _ (moduleFamilyProj k) _ (labelPointsToDgPoints X W n)
      (labelPointsToDgPoints_algebra X W n) :=
    Subcomplex.lift_ι _ (correspondenceFamily.range_ofSections_le _ _ _ _ _ _ _)
  refine (ofSections_familyReading (CommonSlots.points_toOperation x₀ W n)
    (CommonSlots.points_algebra x₀ W n) (d := CommonSlots.moduleAlone n) (eq_labelRoot.{u} n)
    (labelPointsToDgPoints_algebra X W n) (f := 𝟙 _) (Category.id_comp _)
    (CommonSlots.toLabelPoints_snd n x₀ W) (CommonSlots.toLabelPoints_toDgPoints W n) (s := s)
    (pullback.lift_fst _ _ _) (hs'.trans hl)).trans ?_
  refine (congrArg (· ≫ constantFamily.ofSections _ _) ((cancel_mono (Subcomplex.ι _)).1
    ((underlyingMap_ι _ _).trans ?_))).trans (Category.id_comp _)
  rw [sectionsPullback_id]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end SatakeTheory.MainEquivalence

end
