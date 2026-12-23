import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.PowerClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.PunctureAcyclic

/-!
# Existence of Chern classes

The Kummer sequence of a line bundle without its zero section gives the Chern class of a character
and its Gysin sequence.

## Main results

* `WebsterWilliamson.QuotientStack.Character.isGysin_chernExtension`: the Gysin sequence.
* `WebsterWilliamson.QuotientStack.Character.map_extClass_chernExtension`: inverse images.
* `WebsterWilliamson.QuotientStack.exists_chernClasses`: the Kummer sequences define Chern classes.
-/

universe w w'

open CategoryTheory StatementNotions.EtaleCohomology Limits StatementNotions.WebsterWilliamson Abelian

noncomputable section

namespace StatementNotions.EtaleCohomology

theorem mk₀_zsmul_comp {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] {X Y Z : C} (m : ℤ)
    (f : X ⟶ Y) {n : ℕ} (x : Ext Y Z n) : (Ext.mk₀ (m • f)).comp x (zero_add n) =
      m • (Ext.mk₀ f).comp x (zero_add n) :=
  map_zsmul (AddMonoidHom.mk' (fun f : X ⟶ Y ↦ (Ext.mk₀ f).comp x (zero_add n)) fun f g ↦ by
    rw [Ext.mk₀_add, Ext.add_comp]) m f

/-- The image of the class of a sequence of four terms that maps to another one. -/
theorem mapExactFunctor_extClass_comp {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] [HasExt.{w} C] [HasExt.{w'} D] {L : C ⥤ D} [L.Additive] [PreservesFiniteLimits L]
    [PreservesFiniteColimits L] {R K : C} {R' K' : D} {E : TwoExtension R K}
    {E' : TwoExtension R' K'} {k : L.obj K ⟶ K'} {a : L.obj E.A ⟶ E'.A} {b : L.obj E.B ⟶ E'.B}
    {r : L.obj R ⟶ R'} {m : ℤ} (hka : L.map E.i ≫ a = k ≫ E'.i)
    (hab : L.map E.p ≫ L.map E.j ≫ b = a ≫ E'.p ≫ E'.j) (hbr : L.map E.q ≫ (m • r) = b ≫ E'.q) :
    (E.extClass.mapExactFunctor L).comp (Ext.mk₀ k) (add_zero 2) =
      m • (Ext.mk₀ r).comp E'.extClass (zero_add 2) := by
  rw [← TwoExtension.extClass_map, ← mk₀_zsmul_comp]
  exact TwoExtension.extClass_comp hka hab hbr

theorem map_comp_inv_comp_zsmul {C D : Type*} [Category* C] [Category* D] [Preadditive D]
    {L : C ⥤ D} {R' Q' B' : C} {R Q B : D} {κ' : R' ≅ Q'} {κ : R ≅ Q} {ρ : L.obj Q' ⟶ Q}
    {c : L.obj R' ⟶ R} {m : ℤ} (h : L.map κ'.hom ≫ ρ = c ≫ (m • κ.hom)) {π' : B' ⟶ Q'}
    {π : B ⟶ Q} {β : L.obj B' ⟶ B} (hρ : L.map π' ≫ ρ = β ≫ π) :
    L.map (π' ≫ κ'.inv) ≫ (m • c) = β ≫ π ≫ κ.inv := by
  have h' : ρ = L.map κ'.inv ≫ c ≫ (m • κ.hom) := by
    rw [← h, ← L.map_comp_assoc, Iso.inv_hom_id, L.map_id, Category.id_comp]
  rw [← Category.assoc, ← hρ, h', L.map_comp]
  simp

/-- The map in the middle of the direct image of a short exact sequence. -/
theorem p_comp_j_of_eq_direct {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {L : C ⥤ D} {G : D ⥤ C} {adj : L ⊣ G} [G.PreservesZeroMorphisms] {S : ShortComplex D}
    {hS : S.ShortExact} {R K : C} {r : R ≅ cokernel (G.map S.g)} {e : K ≅ G.obj S.X₁}
    {E : TwoExtension R K} (hE : E = (TwoExtension.direct adj hS).ofIso r e) {f : E.A ⟶ E.B}
    (hf : HEq f (G.map S.g)) : E.p ≫ E.j = f := by
  subst hE
  exact (Abelian.image.fac _).trans (eq_of_heq hf).symm

end StatementNotions.EtaleCohomology

namespace WebsterWilliamson.QuotientStack.Character

open Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] (χ : Character S) (J : UnitsResolution.{0, 0} k) (ℓ : ℕ)
  [Fact ℓ.Prime] [NeZero (ℓ : k)] {b b' : ℤ} (h : b + 1 = b')

/-- **The Gysin sequence** of a line bundle without its zero section. -/
theorem isGysin_chernExtension [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
    [HasExt.{w'} (Sheaf (etaleTopology χ.puncture F) (ModuleCat.{0} ℤ_[ℓ]))] :
    IsGysin (adjointSectionsAdjunction ℤ_[ℓ] χ.adjunction)
      (torsionCycles χ.puncture F ∅ ((isUnit_natCard k ℓ).unit ^ (1 - b')) J.toFlasqueComplex 0)
      (χ.chernExtension F J ℓ h) (χ.constantRoots J ℓ b') := by
  let u := (isUnit_natCard k ℓ).unit ^ (1 - b')
  have h₁ := isGysin_direct (adj := adjointSectionsAdjunction ℤ_[ℓ] χ.adjunction)
    isSeparating_freeYoneda liftsLocally_freeYoneda
    (hS := shortExact_torsionCycles χ.puncture F ∅ u J 0) (χ.isPushAcyclic_torsionCycles u J) (by
      rintro _ ⟨q⟩ x
      exact ext_inverseImage_torsionSheaf_eq_zero χ.adjunction x)
  let r : constantSheaf F ℓ ∅ b ≅ cokernel ((adjointSections ℤ_[ℓ] χ.adjunction).map
    (kernelSheafLift (torsionDifferential_comp ∅ u J.toFlasqueComplex 0))) := χ.kummerIso J ℓ h
  have h₂ := h₁.of_iso (χ.constantRoots J ℓ b') r.hom
    (TwoExtension.extClass_ofIso (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) _ r
      (asIso (χ.constantRoots J ℓ b')))
  rwa [Category.comp_id] at h₂

variable {T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth) {χ} {χ' : Character T} {m : ℤ}
  (hχ : ∀ (A : Type) [CommRing A] [Algebra k A] (g : S.Group A),
    χ'.value A (φ.onGroup A g) = χ.value A g ^ m)

theorem constantRoots_comp_powerTorsion :
    (inverseImage hφ ℤ_[ℓ]).map (χ'.chernExtension F J ℓ h).i ≫ powerTorsion F hφ hχ J _ 0 =
      (constantIso F hφ ℓ b').hom ≫ (χ.chernExtension F J ℓ h).i :=
  (congrArg (· ≫ powerTorsion F hφ hχ J _ 0) ((inverseImage hφ ℤ_[ℓ]).map_comp
    (χ'.constantRoots J ℓ b') ((adjointSections ℤ_[ℓ] χ'.adjunction).map (kernelSheafι _)))).trans
      ((Category.assoc _ _ _).trans ((congrArg ((inverseImage hφ ℤ_[ℓ]).map
        (χ'.constantRoots J ℓ b') ≫ ·) (kernelSheafι_powerTorsion hφ hχ J _ 0)).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (adjointSections ℤ_[ℓ]
            χ.adjunction).map (kernelSheafι _)) (constantRoots_powerHom hφ hχ J b')).trans
              (Category.assoc _ _ _)))))

theorem chernExtension_q_comp :
    (inverseImage hφ ℤ_[ℓ]).map (χ'.chernExtension F J ℓ h).q ≫ (m • (constantIso F hφ ℓ b).hom) =
      powerCycles F hφ hχ J 1 _ ≫ (χ.chernExtension F J ℓ h).q := by
  obtain ⟨ρ, hρ⟩ := exists_powerQuotient (F := F) hφ hχ J ((isUnit_natCard k ℓ).unit ^ (1 - b'))
  exact map_comp_inv_comp_zsmul (κ' := χ'.kummerIso J ℓ h) (κ := χ.kummerIso J ℓ h)
    (kummerHom_powerQuotient hφ hχ J _ hρ (congrArg _ (by rw [← h]; ring))) hρ

theorem chernExtension_p_comp_j :
    (inverseImage hφ ℤ_[ℓ]).map (χ'.chernExtension F J ℓ h).p ≫
      (inverseImage hφ ℤ_[ℓ]).map (χ'.chernExtension F J ℓ h).j ≫ powerCycles F hφ hχ J 1 _ =
        powerTorsion F hφ hχ J _ 0 ≫ (χ.chernExtension F J ℓ h).p ≫
          (χ.chernExtension F J ℓ h).j := by
  have h₁ (T : QuotientStack k) (χ : Character T) :
      (χ.chernExtension F J ℓ h).p ≫ (χ.chernExtension F J ℓ h).j = χ.kummerDifferential F _ J :=
    p_comp_j_of_eq_direct rfl .rfl
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ powerCycles F hφ hχ J 1 _)
    (((inverseImage hφ ℤ_[ℓ]).map_comp _ _).symm.trans (congrArg _ (h₁ T χ')))).trans
      ((kummerDifferential_powerCycles hφ hχ J _).trans (congrArg _ (h₁ S χ).symm)))

include hχ in
/-- The inverse image of the class of a character, for a map that takes it to a power. -/
theorem map_extClass_chernExtension
    [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
    [HasExt.{w'} (Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))] :
    ((χ'.chernExtension F J ℓ h).extClass.mapExactFunctor (inverseImage hφ ℤ_[ℓ])).comp
      (Ext.mk₀ (constantIso F hφ ℓ b').hom) (add_zero 2) =
        m • (Ext.mk₀ (constantIso F hφ ℓ b).hom).comp (χ.chernExtension F J ℓ h).extClass
          (zero_add 2) :=
  mapExactFunctor_extClass_comp (constantRoots_comp_powerTorsion J ℓ h hφ hχ)
    (chernExtension_p_comp_j J ℓ h hφ hχ) (chernExtension_q_comp J ℓ h hφ hχ)

end WebsterWilliamson.QuotientStack.Character

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] [Fintype k] (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

/-- The Kummer sequences define Chern classes. -/
theorem exists_chernClasses (J : UnitsResolution.{0, 0} k) : ∃ c : ChernClasses.{w} k F ℓ,
    ∀ {S : QuotientStack k} (χ : Character S) {b b' : ℤ} (h : b + 1 = b'),
      c.chern χ h = (χ.chernExtension F J ℓ h).extClass :=
  ⟨{
    chern χ _ _ h := (χ.chernExtension F J ℓ h).extClass
    map_chern hφ _ _ _ hχ _ _ h := Character.map_extClass_chernExtension J ℓ h @hφ hχ
    bijective_map χ b X := bijective_map_of_isIso
      (adj := adjointSectionsAdjunction ℤ_[ℓ] χ.adjunction) (χ.constantRoots J ℓ b) X
    injective_map_one χ b X :=
      (χ.isGysin_chernExtension J ℓ (sub_add_cancel b 1)).injective_map_one X
    map_eq_zero_iff χ _ _ h _ _ x := (χ.isGysin_chernExtension J ℓ h).map_eq_zero_iff x
    surjective_map_iff χ _ _ h X n := (χ.isGysin_chernExtension J ℓ h).surjective_map_iff X n },
    fun _ _ _ _ ↦ rfl⟩

variable (k) in
/-- Chern classes exist. -/
theorem nonempty_chernClasses : Nonempty (ChernClasses.{w} k F ℓ) := by
  obtain ⟨J⟩ := exists_unitsResolution k
  exact (exists_chernClasses F ℓ J).nonempty

end WebsterWilliamson.QuotientStack
