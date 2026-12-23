import Canon.Lemmas.SatakeTheory.Tori.Mates.ColourMates
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.ColourWords

/-!
# Base colours that act on colours

Crystals on the power of the curve are the base colours with the labels of a module.  Beside a new
colour they act by the tensor product with their pullbacks to the spread prestack.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.CoarseFunctor.isEquivalence_crystalColour`: crystals are the base colours.
* `SatakeTheory.CoarseFunctor.exists_actedColour`: a crystal beside a new colour, on which it acts.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsStatement SSet LanglandsSpectral
open LanglandsTheory.RanTuples (Labels wholeObj)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open LabelledOperator ModuleFibre ColourEmbedding

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  (m : ℕ)

/-- **Crystals are the representations over a base colour.** -/
theorem isEquivalence_crystalColour : IsEquivalence (crystalColour X W m) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have := InfinityCat.quasicategory_tensorObj (DGAlgebra k) NFin.{u + 1}
  have hR := isCoCartesianFibration_representationFamily X W
  have := hR.1
  have : Quasicategory (tupleFibre
      (pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
        representationPoints.toOperation X W)
      (pullback.snd (representationPoints.toAlgebras X W) (toAnimated k))
      (moduleFamilyProj k) (ComposableArrows.mk₀ (oneColour.{u} m false))) :=
    quasicategory_fibre (representationFamily.proj X W) (nerveEquiv.symm (oneColour.{u} m false))
  rw [crystalColour_eq]
  have h := isIso_colourPoint (X := X) (W := W) (n := m)
  exact LanglandsTheory.LevelFibre.isEquivalence_sectionsToFibre (π := FactorisationOperad.toFinPtd)
    (X := oneColour.{u} m false) (r := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _)
    _ _ _ _ _ (colourPoint_algebra X W _ _) (isCoCartesianFamily_moduleFamilyProj k).1
      (@MarkedPair.descends_of_isIso _ _ _ _ _ _ (isCoCartesianFibration_moduleFamilyProj k).1 _ h)

variable {X W m} {K : SSet.{u + 1}} {M : K ⟶ (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1})}
  {V N : K ⟶ (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1})}

/-- **A Hecke colour and a base colour with the same labels**: an operation that keeps the Hecke
colour and the labels forgets the base colour or gives the tensor product with its pullback. -/
theorem exists_besideBase
    (h : IsTensorOfSheaves ![V, M ≫ underlyingPullback (spreadProj X W (Labels.{u} m))] N)
    {Z : FactorisationOperad.{u + 1}} (hZ : wholeObj.{u} m = Z)
    {E : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (representationFamily.proj X W) (nerveEquiv.symm Z)}
    (hE : E ≫ (fibre _ _).ι = fromSpreadSheaves X W m ≫ (fibre _ _).ι) :
    ∃ w : K ⟶ (fibre (representationFamily.proj X W) (nerveEquiv.symm
        (SatakeTheory.withModule (baseColour m) m)) : SSet.{u + 1}),
      Carries (representationFamily.proj X W) (forgetFirst (baseColour m) m) w
          (M ≫ crystalColour X W m) ∧
        ∀ f : SatakeTheory.withModule (baseColour m) m ⟶ Z,
          (∀ i b h j, (FactorisationOperad.Hom.label f i b h j).val = j.val) →
          (FactorisationOperad.Hom.index f (0 : Fin 2)).isSome →
            (FactorisationOperad.Hom.index f (1 : Fin 2) = none →
              Carries (representationFamily.proj X W) f w (V ≫ E)) ∧
            ((FactorisationOperad.Hom.index f (1 : Fin 2)).isSome →
              Carries (representationFamily.proj X W) f w (N ≫ E)) := by
  subst hZ
  obtain rfl := (cancel_mono (fibre (representationFamily.proj X W)
    (nerveEquiv.symm (wholeObj.{u} m))).ι).1 hE
  let Y := SatakeTheory.withModule.{u + 1} (baseColour m) m
  have hY (i : Fin 2) (j j') : (Y.colour i).cluster j j' := by
    match i with
    | 0 => trivial
    | 1 => trivial
  have hs (i : Fin 2) : (Y.colour i).size + 1 = m + 1 := by
    match i with
    | 0 => rfl
    | 1 => rfl
  obtain ⟨w, hw, hw'⟩ := exists_colours (Y := Y) hY
    (fun i => (finCongr (hs i)).trans Equiv.ulift.symm)
    (V := ![V, M ≫ underlyingPullback (spreadProj X W (Labels.{u} m))])
    (M := fun _ _ => M) (fun (i : Fin 2) hi => by
      match i with
      | 0 => exact nomatch hi
      | 1 => rfl)
  have hn {o : Option (Fin 1)} (h : o.isSome) : o = some 0 := by
    obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.1 h
    exact congrArg some (Subsingleton.elim b 0)
  refine ⟨w, hw' (f := forgetFirst (baseColour m) m) (fun (i : Fin 2) h j => ?_)
    (Subsingleton.strictMono fun _ : Fin 1 => (1 : Fin 2)) (fun (i : Fin 2) => ?_) (fun _ => rfl)
    (isTensorOfSheaves_one (areNaturallyEquivalent_refl _)), fun f hf h₀ => ?_⟩
  · match i, h with
    | 1, _ => rfl
  · match i with
    | 0 => exact ⟨(nomatch ·), fun ⟨_, h⟩ => nomatch h⟩
    | 1 => exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  have hf' : KeepsLabels (fun i => (finCongr (hs i)).trans Equiv.ulift.symm) f := fun i h j =>
    congrArg ULift.up (Fin.ext (hf i (0 : Fin 1) h j))
  refine ⟨fun h₁ => hw hf' (Subsingleton.strictMono fun _ : Fin 1 => (0 : Fin 2))
      (fun (i : Fin 2) => ?_) (isTensorOfSheaves_one (areNaturallyEquivalent_refl _)),
    fun h₁ => hw hf' (i₀ := id) strictMono_id (fun (i : Fin 2) => ?_) h⟩
  · match i with
    | 0 => exact iff_of_true (hn h₀) ⟨0, rfl⟩
    | 1 => exact iff_of_false (fun h => nomatch h₁.symm.trans h) fun ⟨_, h⟩ => nomatch h
  · match i with
    | 0 => exact iff_of_true (hn h₀) ⟨(0 : Fin 2), rfl⟩
    | 1 => exact iff_of_true (hn h₁) ⟨(1 : Fin 2), rfl⟩

/-- A base colour acts on a module with its labels. -/
abbrev actBase (m : ℕ) :
    labelled.{u + 1} (baseColour m) m ⟶ labelled ⟨FinPtd.of 0, Fin.elim0⟩ m :=
  (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m).restrictMap (R := ⟨baseColour m, m + 1⟩) (baseAction m id)

variable {E : SSet.{u + 1}} {q : E ⟶ nerve PlainOperator.{u + 1}}
  {col : E ⟶ representationFamily X W} (Y : ColourEmbedding q (representationFamily.proj X W) col)

/-- **A crystal beside a new colour**, on which it acts. -/
theorem exists_actedColour
    (hN : IsTensorOfSheaves ![V, M ≫ underlyingPullback (spreadProj X W (Labels.{u} m))] N)
    {p : newColours (representationFamily.proj X W) ⟶ nerve LabelledOperator.{u + 1}}
    (hp : Y.keptMap ≫ pullback.snd _ _ = p)
    {P : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (relabelledProj (representationFamily.proj X W))
          (nerveEquiv.symm (labelled (baseColour m) m))}
    (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = crystalColour X W m ≫ (fibre _ _).ι)
    {J : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre p (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
    (hJ : J ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W m ≫ (fibre _ _).ι) :
    ∃ w : K ⟶ fibre p (nerveEquiv.symm (labelled (baseColour m) m)),
      AreNaturallyEquivalent (w ≫ InfinityCat.fibreMap Y.keptMap hp _) (M ≫ P) ∧
        Carries p (toModuleAlone (labelled.{u + 1} (baseColour m) m)) w (V ≫ J) ∧
          Carries p (actBase m) w (N ≫ J) := by
  have hR := isCoCartesianFibration_representationFamily X W
  -- the colours over the labels of a module, as those of the family
  have sN : IsPullback (pullback.fst (representationFamily.proj X W)
      (nerveMap LabelledOperator.colours)) p (representationFamily.proj X W)
        (nerveMap LabelledOperator.colours) :=
    (Y.keptMap_comp.symm.trans hp) ▸ .of_hasPullback _ _
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sN
    (s := nerveEquiv.symm (labelled (baseColour m) m))
    (v := nerveEquiv.symm (SatakeTheory.withModule (baseColour m) m)) (ComposableArrows.ext₀ rfl)
  obtain ⟨e', he'⟩ := exists_fibre_iso_of_isPullback sN
    (s := nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))
    (v := nerveEquiv.symm (SatakeTheory.withModule ⟨FinPtd.of 0, Fin.elim0⟩ m))
    (ComposableArrows.ext₀ rfl)
  obtain ⟨c, hc⟩ := exists_fibre_iso_of_isPullback (IsPullback.of_hasPullback
    (representationFamily.proj X W) (nerveMap (relabel ⋙ PlainOperator.colours)))
    (s := nerveEquiv.symm (labelled (baseColour m) m))
    (v := nerveEquiv.symm (baseColour m)) (ComposableArrows.ext₀ rfl)
  have hE : (J ≫ e'.hom) ≫ (fibre _ _).ι = fromSpreadSheaves X W m ≫ (fibre _ _).ι := by
    rw [Category.assoc, he']
    exact hJ
  obtain ⟨w, hkept, hw⟩ := exists_besideBase hN (colours_moduleObject _).symm hE
  have h₀ := hw (LabelledOperator.colours.map (toModuleAlone (labelled (baseColour m) m)))
    (fun (i : Fin 2) (b : Fin 1) h j => by
      match i, b with
      | 0, 0 => rfl) rfl
  have h₁ := hw (LabelledOperator.colours.map (actBase m))
    (fun (i : Fin 2) (b : Fin 1) h j => by
      match i, b with
      | 0, 0 => rfl
      | 1, 0 => rfl) rfl
  have hge : (w ≫ e.inv) ≫ (fibre _ _).ι ≫ pullback.fst _ _ = w ≫ (fibre _ _).ι := by
    rw [Category.assoc, ← he, e.inv_hom_id_assoc]
  have hJe (N : K ⟶ (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1})) :
      (N ≫ J) ≫ (fibre _ _).ι ≫ pullback.fst _ _ = (N ≫ J ≫ e'.hom) ≫ (fibre _ _).ι := by
    rw [Category.assoc, Category.assoc, Category.assoc, he']
  refine ⟨w ≫ e.inv, ?_, .of_isPullback_of_heq sN hR rfl rfl HEq.rfl hge (hJe _) (h₀.1 rfl),
    .of_isPullback_of_heq sN hR rfl rfl HEq.rfl hge (hJe _) (h₁.2 rfl)⟩
  have hPc : P ≫ c.hom = crystalColour X W m := by
    refine (cancel_mono (fibre _ _).ι).1 ?_
    rw [Category.assoc, hc, hP]
  have hk : Carries (representationFamily.proj X W) (PlainOperator.colours.map
      (LabelledOperator.act.app (labelled (baseColour m) m))) w
        (((w ≫ e.inv) ≫ InfinityCat.fibreMap Y.keptMap hp _) ≫ c.hom) := by
    have hκ : Y.keptMap ≫ pullback.fst _ _ = Y.kept := pullback.lift_fst _ _ _
    have h₀ : ((w ≫ e.inv) ≫ (fibre _ _).ι) ≫ pullback.snd _ _ = SSet.const
        (nerveEquiv.symm (labelled (baseColour m) m)) :=
      (congrArg (((w ≫ e.inv) ≫ (fibre _ _).ι) ≫ ·) (Y.keptMap_comp.symm.trans hp)).trans
        ((Category.assoc _ _ _).trans ((congrArg ((w ≫ e.inv) ≫ ·)
          (fibre_ι_comp p _)).trans (comp_const _ _)))
    have h₁ : ((w ≫ e.inv) ≫ (fibre _ _).ι) ≫ Y.kept =
        (((w ≫ e.inv) ≫ InfinityCat.fibreMap Y.keptMap hp _) ≫ c.hom) ≫ (fibre _ _).ι := by
      rw [Category.assoc _ c.hom, hc, ← hκ, Category.assoc (w ≫ e.inv), Category.assoc (w ≫ e.inv)]
      exact congrArg ((w ≫ e.inv) ≫ ·) (Straightening.fibreMap_ι_assoc Y.keptMap hp _ _).symm
    have h := Y.isTransportOf_kept.comp_left ((w ≫ e.inv) ≫ (fibre _ _).ι)
    exact (h.of_eq h₀ ((Category.assoc _ _ _).trans hge) h₁).carries
  refine areNaturallyEquivalent_of_comp_isIso c.isIso_hom ?_
  rw [Category.assoc M, hPc]
  exact hk.unique hR hkept

end SatakeTheory.CoarseFunctor
