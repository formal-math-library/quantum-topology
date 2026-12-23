import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.MarkedDescent.Sections
import Canon.Lemmas.SatakeTheory.PowerFamily.Basic

/-!
# Sections of a family of functors

CoCartesian sections of the family of functors from `L` to the fibres of `p` are the functors from
`L` to the coCartesian sections of `p`.

## Main definitions and results

* `SatakeTheory.evalSections`: the value at an object of `L` of a section of the family of functors.
* `SatakeTheory.exists_evalSections_eq`, `SatakeTheory.evalSections_hom_ext`: functors from `L` to the
  sections of `p` are sections of the family of functors.
* `SatakeTheory.isCoCartesianEdge_sectionsAtObject_iff`: coCartesian edges are those with coCartesian
  values.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.MarkedPair

noncomputable section

namespace SatakeTheory

/-- The exchange of the first two factors of a triple product. -/
abbrev exchangeFirst (K L T : SSet.{u}) : K ⊗ (L ⊗ T) ⟶ L ⊗ (K ⊗ T) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))

/-- The value of a composite with a map of the last factor. -/
theorem whiskerLeft_comp_app {K X Y Z : SSet.{u}} (f : X ⟶ Y) (g : K ⊗ Y ⟶ Z)
    {d : SimplexCategoryᵒᵖ} (k : K.obj d) (x : X.obj d) :
    (K ◁ f ≫ g).app d (k, x) = g.app d (k, f.app d x) :=
  rfl

variable {X S Z T K K' L : SSet.{u}} {p : X ⟶ S} {g : K ⊗ Z ⟶ S}

/-- The exchange is natural in the last factor. -/
theorem exchangeFirst_natural {T' : SSet.{u}} (f : T' ⟶ T) :
    K ◁ L ◁ f ≫ exchangeFirst K L T = exchangeFirst K L T' ≫ L ◁ K ◁ f := by
  ext d ⟨k, l, t⟩ <;> rfl

/-- The exchange is natural in the first factor. -/
@[reassoc]
theorem exchangeFirst_natural_left (f : K' ⟶ K) :
    f ▷ (L ⊗ T) ≫ exchangeFirst K L T = exchangeFirst K' L T ≫ L ◁ f ▷ T := by
  ext d ⟨k, l, t⟩ <;> rfl

/-- The exchange is its own inverse. -/
theorem exchangeFirst_exchangeFirst : exchangeFirst K L T ≫ exchangeFirst L K T = 𝟙 _ := by
  ext d ⟨k, l, t⟩ <;> rfl

variable [Quasicategory S] (hp : IsCoCartesianFibration p)

include hp in
variable (L g) in
/-- The sections of the family of functors have values. -/
theorem exists_evalSections :
    ∃ Φ : L ⊗ (coCartesianSections (powerProj p L) g : SSet.{u}) ⟶ coCartesianSections p g,
      K ◁ Φ ≫ familiesMap p g = exchangeFirst K L _ ≫
        relativeDiagrams.diagram (familiesMap (powerProj p L) g) ∧
      Φ ≫ coCartesianSectionsProj p _ = snd _ _ ≫ coCartesianSectionsProj _ _ := by
  obtain ⟨Φ, h, h'⟩ := exists_hom_coCartesianFamilies (q := p) (g := g)
    (exchangeFirst K L _ ≫ relativeDiagrams.diagram (familiesMap (powerProj p L) g))
    (snd L (coCartesianSections (powerProj p L) g : SSet.{u}) ≫ coCartesianSectionsProj _ _) (by
      rw [Category.assoc, relativeDiagrams.diagram_comp, relativeDiagrams.base, familiesMap_comp]
      rfl) fun e y => (isCoCartesianEdge_power_iff hp (familiesMap (powerProj p L) g)
        (e, (coCartesianSections (powerProj p L) g : SSet.{u}).σ 0 y.2)).1
          (isCoCartesianEdge_familiesMap e y.2) y.1
  exact ⟨Φ, (uncurry_eq_familiesMap Φ).symm.trans h, h'⟩

variable (L g) in
/-- The value of a section of the family of functors at an object of `L`. -/
def evalSections :
    L ⊗ (coCartesianSections (powerProj p L) g : SSet.{u}) ⟶ coCartesianSections p g :=
  (exists_evalSections L g hp).choose

/-- Its family. -/
theorem evalSections_family :
    K ◁ evalSections L g hp ≫ familiesMap p g = exchangeFirst K L _ ≫
      relativeDiagrams.diagram (familiesMap (powerProj p L) g) :=
  (exists_evalSections L g hp).choose_spec.1

/-- Its parameter. -/
theorem evalSections_proj :
    evalSections L g hp ≫ coCartesianSectionsProj p _ = snd _ _ ≫ coCartesianSectionsProj _ _ :=
  (exists_evalSections L g hp).choose_spec.2

/-- The family of the values of a map to the sections of the family of functors. -/
theorem whiskerLeft_evalSections_family
    (h : T ⟶ (coCartesianSections (powerProj p L) g : SSet.{u})) :
    K ◁ (L ◁ h ≫ evalSections L g hp) ≫ familiesMap p g = exchangeFirst K L T ≫
      relativeDiagrams.diagram (K ◁ h ≫ familiesMap (powerProj p L) g) := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, evalSections_family,
    relativeDiagrams.diagram_natural, ← Category.assoc, exchangeFirst_natural, Category.assoc]

/-- **Functors from `L` to the sections are sections of the family of functors.** -/
theorem exists_evalSections_eq (H : L ⊗ T ⟶ (coCartesianSections p g : SSet.{u})) (c : T ⟶ Z)
    (hH : H ≫ coCartesianSectionsProj p _ = snd _ _ ≫ c) :
    ∃ h : T ⟶ (coCartesianSections (powerProj p L) g : SSet.{u}),
      L ◁ h ≫ evalSections L g hp = H ∧ h ≫ coCartesianSectionsProj _ _ = c := by
  obtain ⟨d, hd, hdb⟩ := relativeDiagrams.exists_hom (p := p) (L := L)
    (exchangeFirst L K T ≫ K ◁ H ≫ familiesMap p g) (K ◁ c ≫ g) (by
      rw [Category.assoc, Category.assoc, familiesMap_comp, ← whiskerLeft_comp_assoc, hH]
      rfl)
  obtain ⟨h, hh, hc⟩ := exists_hom_coCartesianFamilies (q := powerProj p L) (g := g) d c
    hdb fun e y => by
      refine (isCoCartesianEdge_power_iff hp d _).2 fun l => ?_
      rw [hd]
      exact (congrArg (fun z => IsCoCartesianEdge p ((familiesMap p g).app _ (e, z)))
        (σ_naturality_apply H 0 (l, y))).mpr (isCoCartesianEdge_familiesMap e _)
  refine ⟨h, coCartesianFamilies_hom_ext ?_ ?_, hc⟩
  · rw [uncurry_eq_familiesMap, uncurry_eq_familiesMap, whiskerLeft_evalSections_family,
      ← uncurry_eq_familiesMap, hh, hd, reassoc_of% (exchangeFirst_exchangeFirst (K := K))]
  · change (_ ≫ _) ≫ coCartesianSectionsProj p _ = H ≫ coCartesianSectionsProj p _
    rw [Category.assoc, evalSections_proj, whiskerLeft_snd_assoc, hH]
    exact congrArg (snd L T ≫ ·) hc

/-- Maps to the sections of the family of functors are determined by their values. -/
theorem evalSections_hom_ext {h h' : T ⟶ (coCartesianSections (powerProj p L) g : SSet.{u})}
    (e : L ◁ h ≫ evalSections L g hp = L ◁ h' ≫ evalSections L g hp)
    (e' : h ≫ coCartesianSectionsProj _ _ = h' ≫ coCartesianSectionsProj _ _) : h = h' := by
  refine coCartesianFamilies_hom_ext ?_ e'
  rw [uncurry_eq_familiesMap, uncurry_eq_familiesMap]
  refine relativeDiagrams.hom_ext ?_ ?_
  · have h₁ := congrArg (fun H => exchangeFirst L K T ≫ K ◁ H ≫ familiesMap p g) e
    simpa only [whiskerLeft_evalSections_family,
      reassoc_of% (exchangeFirst_exchangeFirst (K := L) (L := K))] using h₁
  · rw [relativeDiagrams.base, relativeDiagrams.base, Category.assoc, Category.assoc]
    refine (congrArg (K ◁ h ≫ ·) familiesMap_comp).trans (Eq.trans ?_
      (congrArg (K ◁ h' ≫ ·) familiesMap_comp).symm)
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, e']

/-! ### The value at one object -/

variable (g) in
/-- The value at an object of `L`. -/
def sectionsAtObject (l : L _⦋0⦌) :
    (coCartesianSections (powerProj p L) g : SSet.{u}) ⟶ coCartesianSections p g :=
  lift (SSet.const l) (𝟙 _) ≫ evalSections L g hp

/-- Values keep the parameters. -/
theorem sectionsAtObject_proj (l : L _⦋0⦌) :
    sectionsAtObject g hp l ≫ coCartesianSectionsProj p _ = coCartesianSectionsProj _ _ := by
  rw [sectionsAtObject, Category.assoc, evalSections_proj, lift_snd_assoc, Category.id_comp]

/-- The family of the value at an object. -/
theorem sectionsAtObject_family (l : L _⦋0⦌) :
    K ◁ sectionsAtObject g hp l ≫ familiesMap p g =
      familiesMap (powerProj p L) g ≫ powerValue p l := by
  rw [sectionsAtObject, MonoidalCategory.whiskerLeft_comp, Category.assoc, evalSections_family,
    ← Category.comp_id (familiesMap (powerProj p L) g),
    relativeDiagrams.diagram_natural, powerValue, Category.comp_id]
  rfl

/-- **CoCartesian edges of sections** of the family of functors are those with coCartesian
values. -/
theorem isCoCartesianEdge_sectionsAtObject_iff [Quasicategory Z]
    (e : (coCartesianSections (powerProj p L) g : SSet.{u}) _⦋1⦌) :
    IsCoCartesianEdge (coCartesianSectionsProj (powerProj p L) g) e ↔
      ∀ l : L _⦋0⦌, IsCoCartesianEdge (coCartesianSectionsProj p g)
        ((sectionsAtObject g hp l).app _ e) := by
  have h : ∀ (k : K _⦋0⦌) (l : L _⦋0⦌),
      (familiesMap p g).app _ (K.σ 0 k, (sectionsAtObject g hp l).app _ e) =
        (powerValue p l).app _ ((familiesMap (powerProj p L) g).app _ (K.σ 0 k, e)) := fun k l => by
    rw [← whiskerLeft_comp_app, sectionsAtObject_family]
    exact NatTrans.comp_app_apply _ _ _ _
  rw [(isCoCartesianFibration_power hp).isCoCartesianEdge_familiesProj_iff]
  simp only [hp.isCoCartesianEdge_familiesProj_iff, h, isCoCartesianEdge_iff_powerValue hp]
  exact forall_comm

/-! ### Sections at one parameter -/

variable {t : Z _⦋0⦌}

omit [Quasicategory S] in
/-- The family of the sections at one parameter. -/
theorem sectionFamily_eq :
    sectionFamily p g t = K ◁ (sectionsAt p g t).ι ≫ familiesMap p g :=
  MonoidalClosed.uncurry_natural_left _ _

variable (L g t) in
/-- The value at an object of `L` of a section of the family of functors at one parameter. -/
def evalSectionsAt :
    L ⊗ (sectionsAt (powerProj p L) g t : SSet.{u}) ⟶ sectionsAt p g t :=
  Subcomplex.lift (L ◁ (sectionsAt (powerProj p L) g t).ι ≫ evalSections L g hp)
    (range_le_fibre _ _ _ (by
      rw [Category.assoc, evalSections_proj, whiskerLeft_snd_assoc, fibre_ι_comp,
        SSet.comp_const]))

/-- It is the value of the section. -/
@[reassoc]
theorem evalSectionsAt_ι : evalSectionsAt L g hp t ≫ (sectionsAt p g t).ι =
    L ◁ (sectionsAt (powerProj p L) g t).ι ≫ evalSections L g hp :=
  Subcomplex.lift_ι _ _

/-- The family of the values of a map to the sections of the family of functors. -/
theorem whiskerLeft_evalSectionsAt_family
    (h : T ⟶ (sectionsAt (powerProj p L) g t : SSet.{u})) :
    K ◁ (L ◁ h ≫ evalSectionsAt L g hp t) ≫ sectionFamily p g t = exchangeFirst K L T ≫
      relativeDiagrams.diagram (K ◁ h ≫ sectionFamily (powerProj p L) g t) := by
  rw [sectionFamily_eq, sectionFamily_eq, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
    Category.assoc, evalSectionsAt_ι, ← whiskerLeft_comp_assoc, whiskerLeft_evalSections_family]

/-- **Functors from `L` to the sections** at one parameter are sections of the family of
functors. -/
theorem exists_evalSectionsAt_eq (H : L ⊗ T ⟶ (sectionsAt p g t : SSet.{u})) :
    ∃ h : T ⟶ (sectionsAt (powerProj p L) g t : SSet.{u}), L ◁ h ≫ evalSectionsAt L g hp t = H := by
  obtain ⟨h, hh, hc⟩ := exists_evalSections_eq hp (H ≫ (sectionsAt p g t).ι) (SSet.const t) (by
    rw [Category.assoc, fibre_ι_comp, SSet.comp_const, SSet.comp_const])
  refine ⟨Subcomplex.lift h (range_le_fibre _ _ _ hc), ?_⟩
  rw [← cancel_mono (sectionsAt p g t).ι, Category.assoc, evalSectionsAt_ι,
    ← whiskerLeft_comp_assoc, Subcomplex.lift_ι, hh]

/-- Maps to the sections at one parameter are determined by their values. -/
theorem evalSectionsAt_hom_ext {h h' : T ⟶ (sectionsAt (powerProj p L) g t : SSet.{u})}
    (e : L ◁ h ≫ evalSectionsAt L g hp t = L ◁ h' ≫ evalSectionsAt L g hp t) : h = h' := by
  rw [← cancel_mono (sectionsAt (powerProj p L) g t).ι]
  refine evalSections_hom_ext hp ?_ ?_
  · simpa only [Category.assoc, evalSectionsAt_ι, ← whiskerLeft_comp_assoc] using
      congrArg (· ≫ (sectionsAt p g t).ι) e
  · rw [Category.assoc, Category.assoc, fibre_ι_comp, SSet.comp_const, SSet.comp_const]

end SatakeTheory

end
