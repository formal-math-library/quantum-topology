import Canon.Lemmas.MainEquivalence.Commutators.Proofs.SameLabels
import Canon.Lemmas.MainEquivalence.Local.Proofs.LocalColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.RepresentationReading
import Canon.Lemmas.SatakeTheory.Unique.Final.Proofs.ImageFunctors
import Canon.Lemmas.SatakeTheory.Unique.Proofs.EquivalentModules

/-!
# Representations joined after sheaves

Let the colours of sheaves be read as tuples of sheaves.  Joining a colour with one label after the
colour of a sheaf `J`, at one of its labels, gives the colour of the tensor product with `J`,
naturally in `J`.  In particular a representation joined after the structure sheaf is its sheaf at
this label.

## Main results

* `SatakeTheory.MainEquivalence.exists_attachStep_colour`: joins with the colours of sheaves.
* `SatakeTheory.MainEquivalence.exists_attachStep_representation`: joins of representations.
* `SatakeTheory.MainEquivalence.exists_attachStep_spread`: joins with the structure sheaf.
-/

universe w u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement InfinityCat LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
  FactorisationOperad SSet TensorCat Simplicial
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)
open LanglandsTheory.UnitAssociative (steps)
open FactorisationColour (whole)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- A step attached to a colour, as the join of two colours. -/
theorem comp_attachStep {s : ℕ} {j : Fin (s + 1)}
    (h : AreJointlySurjective id fun _ : Fin 1 => j)
    {g : pairColours.{w} s 0 ⟶ addStep (single (whole s true))}
    (h₀ : g ≫ forgetStep _ = positionMap (pairColours s 0) (0 : Fin 2))
    (h₁ : g ≫ addedStep _ = positionMap (pairColours s 0) (1 : Fin 2)) :
    g ≫ attachStep (c := whole s true) rfl j (Equiv.swap 0 1) = joinPair h (Equiv.refl _) := by
  have hr (b : Fin 2) (p) : FollowsRank (positionMap (pairColours.{w} s 0) b) p :=
    followsRank_of_injective
      (fun _ _ _ h h' => (index_positionMap.1 h).trans (index_positionMap.1 h').symm) p
  refine hom_ext_of_sends (fun (a : Fin 2) => ?_) (fun a : Fin 2 => a.val)
    (.attachStep rfl j _ (h₀ ▸ hr 0 _) (h₁ ▸ hr 1 _) fun a a' h h' => ?_) fun _ _ _ _ h => h.2.2
  · match a with
    | 0 => exact fun i => ⟨(0 : Fin 1), i, .attachStep_of_forgetStep rfl j _
        (h₀ ▸ sends_positionMap (Y := pairColours s 0) (0 : Fin 2) i 0), rfl, rfl⟩
    | 1 => exact fun i => ⟨(0 : Fin 1), j, .attachStep rfl j _ (h₁ ▸ index_positionMap.2 rfl),
        rfl, rfl⟩
  · rw [h₀] at h
    rw [h₁] at h'
    obtain rfl := index_positionMap.1 h
    obtain rfl := index_positionMap.1 h'
    exact ⟨fun _ => Nat.one_pos, fun h => absurd h (by decide)⟩

section Reading

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {Q : SheafReading hm X W P O}
  {C : Type*} [Category* C] [MonoidalCategory C] {R : OneLabelFunctor C P} (hP : HasTuples P)
  {s : ℕ} {A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} 0))} {U : C}
  (e : (Q.colour 0).obj A ≅ R.toFunctor.obj U) (he : P.IsHomLift (𝟙 (steps 1)) e.hom)

include he

/-- A tuple of two colours, as a colour with an added value. -/
theorem exists_toAdd_pair {J : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s))}
    (E : SheafPair Q J A) :
    ∃ (g : pairColours s 0 ⟶ addStep (single (whole s true)))
      (θ : E.tuple ⟶ R.add hP ((Q.colour s).obj J) U), P.IsStronglyCocartesian g θ ∧
        (g ≫ forgetStep _ = positionMap (pairColours s 0) (0 : Fin 2) ∧
          g ≫ addedStep _ = positionMap (pairColours s 0) (1 : Fin 2)) ∧
        θ ≫ R.base hP _ U = E.fst ∧ θ ≫ R.added hP _ U = E.snd ≫ e.hom := by
  obtain ⟨g, hg₀, hg₁⟩ := exists_toAddStep (positionMap (pairColours.{u + 1} s 0) (0 : Fin 2))
    (positionMap (pairColours s 0) (1 : Fin 2)) fun a b h h' =>
      absurd ((index_positionMap.1 h).symm.trans (index_positionMap.1 h'))
        (show (0 : Fin 2) ≠ 1 by decide)
  have hJ : P.obj ((Q.colour s).obj J) = single (whole s true) := ((Q.point s).obj J).obj_total
  have h₀ : P.IsStronglyCocartesian (g ≫ forgetStep _) E.fst := hg₀ ▸ E.isStronglyCocartesian_fst
  have h₁ : P.IsStronglyCocartesian (g ≫ addedStep _) (E.snd ≫ e.hom) :=
    hg₁ ▸ isStronglyCocartesian_comp E.isStronglyCocartesian_snd
      (.of_isIso P (𝟙 (steps 1)) e.hom) (Category.comp_id _).symm
  obtain ⟨θ, ⟨hθ, e₀, e₁⟩, -⟩ := hP.existsUnique_added (R.isStronglyCocartesian_base hP hJ)
    (R.isStronglyCocartesian_added hP hJ) h₀.toIsHomLift h₁.toIsHomLift
  exact ⟨g, θ, hP.isStronglyCocartesian_added (R.isStronglyCocartesian_base hP hJ)
    (R.isStronglyCocartesian_added hP hJ) hθ (e₀.symm ▸ h₀) (e₁.symm ▸ h₁), ⟨hg₀, hg₁⟩, e₀, e₁⟩

/-- **A value joined after the colour of a sheaf** `J` at one of its labels gives the colour of the
tensor product, naturally in `J`. -/
theorem exists_attachStep_colour (j : Fin (s + 1)) :
    ∃ i : ∀ J : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s)),
      R.add hP ((Q.colour s).obj J) U ⟶ (Q.colour s).obj ((sheafRelabel fun _ => j).obj A ⊗ J),
      (∀ J, P.IsStronglyCocartesian (attachStep (c := whole s true) rfl j (Equiv.swap 0 1)) (i J)) ∧
        ∀ ⦃J J' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s))⦄ (t : J ⟶ J'),
          R.addMap hP ((Q.colour s).map t) (𝟙 U) ≫ i J' = i J ≫ (Q.colour s).map (_ ◁ t) := by
  have h : AreJointlySurjective id fun _ : Fin 1 => j := fun i => .inl ⟨i, rfl⟩
  let E (J : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s))) : SheafPair Q J A :=
    (SheafPair.nonempty Q hP J A).some
  choose g θ hθ hg e₀ e₁ using fun J => exists_toAdd_pair hP e he (E J)
  have hi (J : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s))) :
      ∃ i : R.add hP ((Q.colour s).obj J) U ⟶
        (Q.colour s).obj ((sheafRelabel fun _ => j).obj A ⊗ (sheafRelabel id).obj J),
        P.IsStronglyCocartesian (attachStep (c := whole s true) rfl j (Equiv.swap 0 1)) i ∧
          θ J ≫ i = ((E J).join h (Equiv.refl _)).total := by
    have hj := (E J).isStronglyCocartesian_join h (Equiv.refl _)
    have hc := (comp_attachStep h (hg J).1 (hg J).2).symm
    obtain ⟨i, hi, e⟩ := exists_fac (hθ J) hj.toIsHomLift hc
    exact ⟨i, isStronglyCocartesian_of_fac (hθ J) hi (e.symm ▸ hj) hc, e⟩
  choose i hi hθi using hi
  refine ⟨fun J => i J ≫ (Q.colour s).map (_ ◁ relabelId.hom.app J), fun J => ?_, fun J J' t => ?_⟩
  · have := Q.isHomLift_colour ((sheafRelabel fun _ => j).obj A ◁ relabelId.hom.app J)
    exact isStronglyCocartesian_comp (hi J) (.of_isIso P (𝟙 (wholeObj.{u} s)) ((Q.colour s).map
      ((sheafRelabel fun _ => j).obj A ◁ relabelId.hom.app J))) (Category.comp_id _).symm
  · obtain ⟨v, -, h₀, h₁, h₂⟩ := (E J).exists_map hP (E J') t (𝟙 A)
    have key : θ J ≫ R.addMap hP ((Q.colour s).map t) (𝟙 U) = v ≫ θ J' := by
      refine OneLabelFunctor.add_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, OneLabelFunctor.addMap_base, reassoc_of% e₀, e₀, h₀]
      · rw [Category.assoc, Category.assoc, OneLabelFunctor.addMap_added, reassoc_of% e₁, e₁,
          reassoc_of% h₁, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.comp_id, Category.id_comp]
    have e₂ : ((sheafRelabel fun _ => j).map (𝟙 A) ⊗ₘ (sheafRelabel id).map t) ≫
        (sheafRelabel fun _ => j).obj A ◁ relabelId.hom.app J' =
      (sheafRelabel fun _ => j).obj A ◁ relabelId.hom.app J ≫ _ ◁ t := by
      rw [CategoryTheory.Functor.map_id, id_tensorHom, ← MonoidalCategory.whiskerLeft_comp,
        ← MonoidalCategory.whiskerLeft_comp, relabelId.hom.naturality, Functor.id_map]
    have e₃ : v ≫ θ J' ≫ i J' = θ J ≫ i J ≫ (Q.colour s).map
        ((sheafRelabel fun _ => j).map (𝟙 A) ⊗ₘ (sheafRelabel id).map t) :=
      (congrArg (v ≫ ·) (hθi J')).trans ((h₂ h (Equiv.refl _)).trans
        ((congrArg (· ≫ _) (hθi J).symm).trans (Category.assoc _ _ _)))
    have := epi_of_isStronglyCocartesian (fun (b : Fin 2) => by fin_cases b <;> rfl) (hθ J)
    refine (cancel_epi (θ J)).1 ?_
    rw [reassoc_of% key, reassoc_of% e₃, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, e₂]

end Reading

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {BG : Prestack k}

private theorem exists_of_eq {C : Type*} [Category* C] [MonoidalCategory C] {𝒴 : Type*}
    [Category* 𝒴] {P : 𝒴 ⥤ FactorisationOperad.{w}} {R : OneLabelFunctor C P} {hP : HasTuples P}
    {a a' b b' : 𝒴} {U : C} (h : a = a') (h' : b = b') {S T : FactorisationOperad.{w}} {f : S ⟶ T}
    {i : R.add hP a U ⟶ b} (hi : P.IsStronglyCocartesian f i) :
    ∃ i' : R.add hP a' U ⟶ b', P.IsStronglyCocartesian f i' := by
  subst h h'
  exact ⟨i, hi⟩

/-- The colour of a sheaf on the spread prestack. -/
theorem obj_colour [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))
    {n : ℕ} (F : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌) :
    ((representationReading X BG hm).colour n).obj ((hoToColours hm _).obj (hoObj F)) =
      hoObj ((fromSpreadSheaves X BG n).app _ F).1 :=
  Functor.congr_obj (toColours_comp_sheafColour X BG hm n) (hoObj F)

variable {A : Type u} [CommRing A] [HopfAlgebra k A] {η : classifyingPoints k A ⟶ BG.obj}
  {R : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (representationFamily.proj X BG))}
  (hη : IsClassifyingStack k A η) (hR : ∀ V : FDComod.{u, u} k A,
    ∃ v : (representationFamily X BG) _⦋0⦌, R.toFunctor.obj V = Truncated.HomotopyCategory.mk v ∧
      IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v)
  {V : FDComod.{u, u} k A} {F : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
  (hV : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V)
    ((fromSpreadSheaves X BG 0).app _ F).1)

include hη hR hV

/-- **A representation joined after a sheaf** `J` at one of its labels gives the tensor product of
`J` and the sheaf of the representation there, naturally in `J`. -/
theorem exists_attachStep_representation [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k)) {s : ℕ} (j : Fin (s + 1)) :
    ∃ i : ∀ J : ColoursQCoh hm (spreadPrestack X BG (Labels.{u} s)),
      R.add (hasSheafTuples_representationPoints X BG).hasTuples
          (((representationReading X BG hm).colour s).obj J) V ⟶
        ((representationReading X BG hm).colour s).obj
          ((sheafRelabel fun _ => j).obj ((hoToColours hm _).obj (hoObj F)) ⊗ J),
      (∀ J, (indexFunctor (representationFamily.proj X BG)).IsStronglyCocartesian
        (attachStep (c := whole s true) rfl j (Equiv.swap 0 1)) (i J)) ∧
        ∀ ⦃J J' : ColoursQCoh hm (spreadPrestack X BG (Labels.{u} s))⦄ (t : J ⟶ J'),
          R.addMap (hasSheafTuples_representationPoints X BG).hasTuples
              (((representationReading X BG hm).colour s).map t) (𝟙 V) ≫ i J' =
            i J ≫ ((representationReading X BG hm).colour s).map (_ ◁ t) := by
  obtain ⟨v, hv, hv'⟩ := hR V
  obtain ⟨e, he⟩ := exists_iso_of_isGivenByRepresentation hη hV hv'
  refine exists_attachStep_colour (hasSheafTuples_representationPoints X BG).hasTuples
    (eqToIso (obj_colour hm F) ≪≫ e ≪≫ eqToIso hv.symm) ?_ j
  have : (indexFunctor (representationFamily.proj X BG)).IsHomLift (𝟙 (steps 1)) e.hom := he
  simp only [Iso.trans_hom, eqToIso.hom]
  infer_instance

/-- **A representation joined after the structure sheaf** at one of two labels is its sheaf at this
label. -/
theorem exists_attachStep_spread [IsSmoothProjectiveCurve X.hom]
    [InnerFibration (representationFamily.proj X BG)]
    {hr : IsCoCartesianFibration (representationFamily.proj X BG)} (j : Fin 2) :
    ∃ i : R.add (hasSheafTuples_representationPoints X BG).hasTuples
        (((spectralRealisation hr).incl (single twoLabels)).obj
          (hoObj ((fromSpreadSheaves X BG 1).app _ (structureSheaf _)))) V ⟶
        ((spectralRealisation hr).incl (single twoLabels)).obj
          (hoObj ((fromSpreadSheaves X BG 1).app _ ((underlyingPullback
            (spreadDiagonal X BG fun _ => ⟨j⟩)).app _ F))),
      (indexFunctor (representationFamily.proj X BG)).IsStronglyCocartesian
        (attachStep (c := twoLabels) rfl j (Equiv.swap 0 1)) i := by
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  let J := (hoToColours hm (spreadPrestack X BG (Labels.{u} 1))).obj (hoObj (structureSheaf _))
  obtain ⟨i, hi, -⟩ := exists_attachStep_representation hη hR hV hm j
  obtain ⟨o⟩ : Nonempty (J ≅ 𝟙_ _) :=
    InfinityCat.Operators.nonempty_objColour_iso_unit (C := qcohMonoidal hm _)
      ((isUnitVertex_structureSheaf _).isUnitObject (isSymmetricMonoidal_qcohProj hm _))
  let r : (sheafRelabel fun _ => j).obj ((hoToColours hm _).obj (hoObj F)) ⊗ J ≅
    (hoToColours hm _).obj (hoObj ((underlyingPullback
      (spreadDiagonal X BG fun _ => ⟨j⟩)).app _ F)) := whiskerLeftIso _ o ≪≫ ρ_ _
  have := (representationReading X BG hm).isHomLift_colour r.hom
  exact exists_of_eq (obj_colour hm _) (obj_colour hm _) (isStronglyCocartesian_comp (hi J)
    (.of_isIso _ (𝟙 (wholeObj.{u} 1)) (((representationReading X BG hm).colour 1).map r.hom))
      (Category.comp_id _).symm)

end SatakeTheory.MainEquivalence
