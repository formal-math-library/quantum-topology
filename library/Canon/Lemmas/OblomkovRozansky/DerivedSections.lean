import Canon.Lemmas.CategoryTheory.Functor.RightDeformation
import Canon.Lemmas.OblomkovRozansky.CechSections
import Canon.Lemmas.OblomkovRozansky.FixedHomologyCech
import Canon.Lemmas.OblomkovRozansky.GlobalSections

/-!
# Hypercohomology as the right derived functor of the sections

The sections of a periodic complex on the free flag Hilbert scheme, families of sections over the
charts which agree on the overlaps and which `B` fixes, form a complex; its homology maps to the
hypercohomology.  On a Čech resolution this map is bijective, so the hypercohomology is the right
derived functor of the homology of the sections, along the maps of complexes that are
quasi-isomorphisms on the stable locus.

## Main results

* `OblomkovRozansky.PeriodicComplex.isRightDerivedFunctor_derivedHypercohomology`
* `OblomkovRozansky.PeriodicComplex.bijective_toRightDerived`, natural by `toRightDerived_map`
* `OblomkovRozansky.PeriodicComplex.exists_hypercohomology_equiv_derivedSections`
-/

noncomputable section

open CategoryTheory MatrixFactorization

namespace OblomkovRozansky.PeriodicComplex

open FreeTriple

variable {n : ℕ} {P : PeriodicComplex n} {q t : ℤ} {ε : ZMod 2}

variable (P) in
/-- The section over the stable locus given by an element. -/
def toSections : P.carrier →ₗ[ℂ] ∀ w : ChartIndex n, P.Local {w} :=
  LinearMap.pi fun w => (P.toLocal {w}).restrictScalars ℂ

theorem toSections_apply (m : P.carrier) (w : ChartIndex n) :
    P.toSections m w = P.toLocal {w} m :=
  rfl

theorem toSections_agree (m : P.carrier) (v w : ChartIndex n) :
    P.restriction {v} {v, w} (P.toSections m v) = P.restriction {w} {v, w} (P.toSections m w) :=
  (LocalizedCech.restrict_apply _ P.toLocal (by simp) m).trans
    (LocalizedCech.restrict_apply _ P.toLocal (by simp) m).symm

theorem sectionDifferential_toSections (m : P.carrier) :
    P.sectionDifferential (P.toSections m) = P.toSections (P.differential m) :=
  funext fun w => LocalizedCech.localEnd_apply _ P.toLocal {w} P.differential m

theorem toSections_mem {m : P.carrier} (hm : m ∈ P.homogeneous q t ε) :
    P.toSections m ∈ P.globalSections q t ε := by
  have h1 : ∀ w h, P.localRep {w} h (P.toSections m w) =
      (gradeCharacter n q t h : ℂ) • P.toSections m w := fun w h => by
    rw [toSections_apply, localRep_toLocal, hm.2, LinearMap.map_smul_of_tower]
  refine ⟨toSections_agree m, fun w => ⟨fun b => ?_, ?_, fun s => ?_⟩⟩
  · rw [h1, coe_gradeCharacter]
    simp [borelElement]
  · rw [toSections_apply, ← LinearMap.map_smul_of_tower, ← hm.1]
    exact LocalizedCech.localEnd_apply _ P.toLocal {w} P.sign m
  · rw [h1, coe_gradeCharacter]

/-- An element of the Čech resolution is fixed and homogeneous when its section is. -/
theorem mem_homogeneous_of_toSections {m : P.cechResolution.carrier}
    (hm : P.cechResolution.toSections m ∈ P.cechResolution.globalSections q t ε) :
    m ∈ P.cechResolution.homogeneous q t ε := by
  have h0 : ∀ {x y : P.cechResolution.carrier},
      (∀ w, P.cechResolution.toLocal {w} x = P.cechResolution.toLocal {w} y) → x = y :=
    fun h => sub_eq_zero.1 (eq_zero_of_toLocal_eq_zero fun w => by rw [map_sub, h, sub_self])
  refine ⟨h0 fun w => ?_, fun h => h0 fun w => ?_⟩
  · rw [LinearMap.map_smul_of_tower]
    exact (LocalizedCech.localEnd_apply _ _ {w} _ m).symm.trans (hm.2 w).2.1
  · have e : h = ((), 1, h.2.2) * borelElement (h.2.1 0) :=
      Prod.ext rfl (Prod.ext (funext fun k => by
        obtain rfl : k = 0 := Subsingleton.elim _ _
        simp [borelElement]) (by simp [borelElement]))
    rw [LinearMap.map_smul_of_tower, ← localRep_toLocal]
    conv_lhs => rw [e, map_mul, Module.End.mul_apply]
    exact (congrArg _ ((hm.2 w).1 _)).trans (((hm.2 w).2.2 h.2.2).trans
      (congrArg (· • _) (coe_gradeCharacter q t h).symm))

/-- The map to the Čech resolution restricts an element to the charts. -/
theorem coe_toCech (m : P.carrier) :
    (P.toCech.linear m).1 = P.ofSections (P.toSections (P.sign m)) := by
  funext J
  show P.restrictToCharts (P.sign m) J = _
  rw [restrictToCharts_apply, Pi.sub_apply, augmentedDifferential_apply]
  by_cases h0 : J = ∅
  · subst h0
    rw [ofSections_of_card_ne _ (by simp), ← augmentedDifferential_apply, ← Pi.sub_apply,
      ← restrictToCharts_apply, restrictToCharts_empty]
  rw [augmentation_of_ne P h0, augmentation_of_ne P h0, map_zero, smul_zero, zero_add, sub_zero]
  by_cases hJ : J.card = 1
  · obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 hJ
    have h : ∀ K, K = ∅ → P.restriction K {w} (P.augmentation (P.sign m) K) =
        P.toLocal {w} (P.sign m) := by
      rintro _ rfl
      rw [augmentation_empty]
      exact LocalizedCech.restrict_apply _ P.toLocal (Finset.empty_subset _) _
    rw [ofSections_singleton, Finset.sum_singleton, h _ (by simp), Finset.filter_singleton,
      if_neg (lt_irrefl w), Finset.card_empty, pow_zero, one_smul, toSections_apply]
  · rw [ofSections_of_card_ne _ hJ]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [augmentation_of_ne P, map_zero, smul_zero]
    intro h
    exact hJ (by rw [← Finset.card_erase_add_one hi, h, Finset.card_empty])

variable (P) in
/-- On the Čech resolution the homology of the sections is the hypercohomology. -/
theorem bijective_ofSectionHomology :
    Function.Bijective (P.cechResolution.ofSectionHomology q t ε) := by
  let β := P.cechResolution.fixedHomologyCech q t ε ∘ₗ
    fixedHomologyMap q t ε P.cechResolution.toCech
  have hβ : Function.Bijective β :=
    bijective_fixedHomologyCech.comp P.bijective_fixedHomologyMap_toCech
  have hsq : (-1 : ℂ) ^ ε.val * (-1 : ℂ) ^ ε.val = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hs : ∀ (m : P.cechResolution.fixedCycles q t ε)
      (h : P.cechResolution.toSections m ∈ P.cechResolution.sectionCycles q t ε),
      β (Submodule.Quotient.mk m) = (-1 : ℂ) ^ ε.val • P.cechResolution.ofSectionHomology q t ε
        (Submodule.Quotient.mk ⟨P.cechResolution.toSections m, h⟩) := fun m h => by
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    show (P.cechResolution.toCech.linear m).1 =
      (-1 : ℂ) ^ ε.val • P.cechResolution.ofSections (P.cechResolution.toSections m)
    rw [coe_toCech, m.2.1.1, map_smul, map_smul]
  have hz : ∀ {m : P.cechResolution.carrier}, P.cechResolution.toSections m = 0 → m = 0 :=
    fun h => eq_zero_of_toLocal_eq_zero fun w => congrFun h w
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun c => ?_⟩
  · obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨m, hm⟩ := exists_forall_toLocal_eq hx.1.1
    obtain rfl : P.cechResolution.toSections m = x := funext hm
    have hd : P.cechResolution.differential m = 0 := hz (by
      rw [← sectionDifferential_toSections]
      exact hx.2)
    have h0 := hs ⟨m, mem_homogeneous_of_toSections hx.1, hd⟩ hx
    rw [hc, smul_zero] at h0
    obtain ⟨y, hy, hyd⟩ := (Submodule.Quotient.mk_eq_zero _).1
      (hβ.1 (h0.trans (map_zero β).symm))
    refine (Submodule.Quotient.mk_eq_zero _).2
      ⟨P.cechResolution.toSections y, toSections_mem hy, ?_⟩
    rw [sectionDifferential_toSections]
    exact congrArg P.cechResolution.toSections hyd
  · obtain ⟨b, hb⟩ := hβ.2 ((-1 : ℂ) ^ ε.val • c)
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    have hm : P.cechResolution.toSections m ∈ P.cechResolution.sectionCycles q t ε :=
      ⟨toSections_mem m.2.1, by
        show P.cechResolution.sectionDifferential (P.cechResolution.toSections m) = 0
        rw [sectionDifferential_toSections, show P.cechResolution.differential m = 0 from m.2.2,
          map_zero]⟩
    refine ⟨Submodule.Quotient.mk ⟨_, hm⟩, ?_⟩
    have h := (hs m hm).symm.trans hb
    rw [← one_smul ℂ c, ← hsq, mul_smul, ← h, smul_smul, hsq, one_smul]

variable (n) in
/-- The hypercohomology on the derived category. -/
abbrev derivedHypercohomology (q t : ℤ) (ε : ZMod 2) : DerivedCategory n ⥤ ModuleCat ℂ :=
  Localization.lift (hypercohomologyFunctor n q t ε) (isInvertedBy_hypercohomologyFunctor q t ε)
    (stableQuasiIsos n).Q

variable (n) in
/-- The hypercohomology of a complex is that of its image in the derived category. -/
abbrev derivedHypercohomologyIso (q t : ℤ) (ε : ZMod 2) :
    (stableQuasiIsos n).Q ⋙ derivedHypercohomology n q t ε ≅ hypercohomologyFunctor n q t ε :=
  Localization.fac _ _ _

/-- The hypercohomology, with the map from the sections, is a right derived functor. -/
instance isRightDerivedFunctor_derivedHypercohomology (q t : ℤ) (ε : ZMod 2) :
    (derivedHypercohomology n q t ε).IsRightDerivedFunctor
      (sectionsToHypercohomology n q t ε ≫ (derivedHypercohomologyIso n q t ε).inv)
      (stableQuasiIsos n) := by
  refine Functor.isRightDerivedFunctor_of_resolution (cechUnit n) _ stableQuasiIsos_toCech
    fun P => ?_
  have : IsIso ((sectionsToHypercohomology n q t ε).app ((cechFunctor n).obj P)) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      (bijective_ofQuotientHypercohomology.comp P.bijective_ofSectionHomology)
  rw [NatTrans.comp_app]
  infer_instance

instance (q t : ℤ) (ε : ZMod 2) :
    (sectionHomologyFunctor n q t ε).HasRightDerivedFunctor (stableQuasiIsos n) :=
  Functor.HasRightDerivedFunctor.mk' (derivedHypercohomology n q t ε)
    (sectionsToHypercohomology n q t ε ≫ (derivedHypercohomologyIso n q t ε).inv)

variable (n) in
/-- The right derived functor of the sections on the free flag Hilbert scheme. -/
abbrev derivedSections (q t : ℤ) (ε : ZMod 2) : DerivedCategory n ⥤ ModuleCat ℂ :=
  (sectionHomologyFunctor n q t ε).totalRightDerived (stableQuasiIsos n).Q (stableQuasiIsos n)

variable (n) in
/-- The identification of the hypercohomology with the right derived functor of the sections. -/
def toRightDerivedIso (q t : ℤ) (ε : ZMod 2) :
    hypercohomologyFunctor n q t ε ≅ (stableQuasiIsos n).Q ⋙ derivedSections n q t ε :=
  (derivedHypercohomologyIso n q t ε).symm ≪≫ Functor.isoWhiskerLeft (stableQuasiIsos n).Q
    (Functor.rightDerivedUnique (derivedHypercohomology n q t ε) (derivedSections n q t ε)
      (sectionsToHypercohomology n q t ε ≫ (derivedHypercohomologyIso n q t ε).inv)
      ((sectionHomologyFunctor n q t ε).totalRightDerivedUnit (stableQuasiIsos n).Q
        (stableQuasiIsos n)) (stableQuasiIsos n))

/-- The element of the right derived functor of the sections given by a class. -/
def toRightDerived (c : P.Hypercohomology q t ε) :
    (derivedSections n q t ε).obj ((stableQuasiIsos n).Q.obj P) :=
  ((toRightDerivedIso n q t ε).hom.app P).hom c

/-- **The hypercohomology is the right derived functor of the sections** on the free flag Hilbert
scheme. -/
theorem bijective_toRightDerived (P : PeriodicComplex n) :
    Function.Bijective (toRightDerived : P.Hypercohomology q t ε → _) :=
  (ConcreteCategory.isIso_iff_bijective ((toRightDerivedIso n q t ε).hom.app P)).1 inferInstance

/-- The identification is natural in the complex. -/
theorem toRightDerived_map {P' : PeriodicComplex n} (f : P ⟶ P') (c : P.Hypercohomology q t ε) :
    toRightDerived (hypercohomologyMap f q t ε c) =
      (derivedSections n q t ε).map ((stableQuasiIsos n).Q.map f) (toRightDerived c) :=
  ConcreteCategory.congr_hom ((toRightDerivedIso n q t ε).hom.naturality f) c

/-- The identification is compatible with the maps from the sections. -/
theorem sectionsToHypercohomology_toRightDerivedIso (q t : ℤ) (ε : ZMod 2) :
    sectionsToHypercohomology n q t ε ≫ (toRightDerivedIso n q t ε).hom =
      (sectionHomologyFunctor n q t ε).totalRightDerivedUnit (stableQuasiIsos n).Q
        (stableQuasiIsos n) :=
  (Category.assoc _ _ _).symm.trans ((Functor.rightDerivedNatTrans_fac
    (derivedHypercohomology n q t ε) (derivedSections n q t ε)
    (sectionsToHypercohomology n q t ε ≫ (derivedHypercohomologyIso n q t ε).inv) _
    (stableQuasiIsos n) (𝟙 _)).trans (Category.id_comp _))

/-- The hypercohomology is the right derived functor of the sections, naturally in the complex. -/
theorem exists_hypercohomology_equiv_derivedSections (q t : ℤ) (ε : ZMod 2) :
    ∃ Φ : ∀ P : PeriodicComplex n, P.Hypercohomology q t ε ≃ₗ[ℂ]
        (derivedSections n q t ε).obj ((stableQuasiIsos n).Q.obj P),
      ∀ {P P' : PeriodicComplex n} (f : P ⟶ P') c, Φ P' (hypercohomologyMap f q t ε c) =
        (derivedSections n q t ε).map ((stableQuasiIsos n).Q.map f) (Φ P c) :=
  ⟨fun P => ((toRightDerivedIso n q t ε).app P).toLinearEquiv, toRightDerived_map⟩

end OblomkovRozansky.PeriodicComplex
