import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.PowerRoots

/-!
# Kummer classes and powers of characters

The map of line bundles without their zero sections that raises to the `m`-th power takes the
coordinate to its `m`-th power. So it takes the Kummer class of the coordinate to its multiple by
`m`.

## Main results

* `WebsterWilliamson.QuotientStack.Character.exists_powerQuotient`: the map of the quotients in the
  Kummer sequences.
* `WebsterWilliamson.QuotientStack.Character.kummerHom_powerQuotient`: it is the multiplication by
  `m`.
-/

open CategoryTheory StatementNotions.EtaleCohomology Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace StatementNotions.EtaleCohomology

open Limits in
/-- Maps from the image of a cokernel under an exact functor. -/
theorem exists_map_cokernel_comp_eq {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] (L : C ⥤ D) [L.PreservesZeroMorphisms] [PreservesFiniteColimits L] {X Y : C}
    {f : X ⟶ Y} {Z : D} (g : L.obj Y ⟶ Z) (hg : L.map f ≫ g = 0) :
    ∃ ρ : L.obj (cokernel f) ⟶ Z, L.map (cokernel.π f) ≫ ρ = g :=
  ⟨(PreservesCokernel.iso L f).hom ≫ cokernel.desc _ g hg, by
    rw [← Category.assoc, PreservesCokernel.π_iso_hom, cokernel.π_desc]⟩

end StatementNotions.EtaleCohomology

namespace WebsterWilliamson.QuotientStack.ChartAlgHom

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {D : Type*} [Category* D] {v : D ⥤ Chart S F} {w : D ⥤ Chart T F}
  (φ : ChartAlgHom v w) (J : FlasqueComplex.{0, 0} k) (n : ℕ) {ℓ : ℕ} [Fact ℓ.Prime]

theorem val_torsionApp (p : D)
    (x : PowerTorsion ℓ (v.obj p).level (J.obj n ((v.obj p).locusRing ∅))) :
    (φ.torsionApp J n p x).val = J.map n (φ.locusAlgHom p) x.val := by
  rw [torsionApp, PowerTorsion.val_map, φ.level_eq, Nat.sub_self, pow_zero, one_smul]

omit [Fact ℓ.Prime] in
theorem map_mem_rootGroup {J : UnitsResolution.{0, 0} k} {p : D}
    {x : J.obj 0 ((v.obj p).locusRing ∅)} (hx : x ∈ rootGroup J ℓ (v.obj p).level _) :
    J.map 0 (φ.locusAlgHom p) x ∈ rootGroup J ℓ (w.obj p).level _ := by
  obtain ⟨a, ha⟩ := mem_rootGroup.1 hx
  refine mem_rootGroup.2
    ⟨.ofMul (Units.map (φ.locusAlgHom p : _ →* (w.obj p).locusRing ∅) a.toMul), ?_⟩
  rw [← J.map_ε, ofMul_toMul, ha, map_nsmul, φ.level_eq]

theorem cyclesMap_kummerCocycle (J : UnitsResolution.{0, 0} k) (u : ℤ_[ℓ]ˣ) (p : D)
    (x : rootGroup J ℓ (v.obj p).level ((v.obj p).locusRing ∅)) :
    (φ.cyclesMap J.toFlasqueComplex 1 u).app (.op p) (kummerCocycle J ℓ (v.obj p).level _ x) =
      kummerCocycle J ℓ (w.obj p).level _ ⟨_, φ.map_mem_rootGroup x.2⟩ :=
  Subtype.ext (PowerTorsion.ext ((φ.val_torsionApp J.toFlasqueComplex 1 p
    (PowerTorsion.mk (J.d 0 _ x.1) (pow_smul_d x.2))).trans (J.d_map 0 _ _).symm))

end WebsterWilliamson.QuotientStack.ChartAlgHom

namespace WebsterWilliamson.QuotientStack.Character

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {φ : Map S T} (hφ : φ.IsSmooth) {χ : Character S}
  {χ' : Character T} {m : ℤ} (hχ : ∀ (A : Type) [CommRing A] [Algebra k A] (g : S.Group A),
    χ'.value A (φ.onGroup A g) = χ.value A g ^ m) (J : UnitsResolution.{0, 0} k) {ℓ : ℕ}
  [Fact ℓ.Prime] (u : ℤ_[ℓ]ˣ)

variable (F) in
/-- The map of torsion elements that the power map induces. -/
def powerTorsion (n : ℕ) : (inverseImage hφ ℤ_[ℓ]).obj
    ((adjointSections ℤ_[ℓ] χ'.adjunction).obj
      (torsionSheaf χ'.puncture F ∅ J.toFlasqueComplex n u)) ⟶
    (adjointSections ℤ_[ℓ] χ.adjunction).obj
      (torsionSheaf χ.puncture F ∅ J.toFlasqueComplex n u) :=
  ⟨{ app p := ((powerHom hφ hχ).torsionMap J.toFlasqueComplex n u).app p
     naturality _ _ f := ((powerHom hφ hχ).torsionMap J.toFlasqueComplex n u).naturality f }⟩

theorem kummerDifferential_powerCycles :
    (inverseImage hφ ℤ_[ℓ]).map (χ'.kummerDifferential F u J) ≫ powerCycles F hφ hχ J 1 u =
      powerTorsion F hφ hχ J u 0 ≫ χ.kummerDifferential F u J :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
    Subtype.ext ((powerHom hφ hχ).d_torsionApp J.toFlasqueComplex 0 p.unop x).symm)))

theorem kernelSheafι_powerTorsion (n : ℕ) :
    (inverseImage hφ ℤ_[ℓ]).map ((adjointSections ℤ_[ℓ] χ'.adjunction).map
      (kernelSheafι (torsionDifferential χ'.puncture F ∅ u J.toFlasqueComplex n))) ≫
        powerTorsion F hφ hχ J u n = powerCycles F hφ hχ J n u ≫
          (adjointSections ℤ_[ℓ] χ.adjunction).map
            (kernelSheafι (torsionDifferential χ.puncture F ∅ u J.toFlasqueComplex n)) :=
  rfl

theorem exists_powerQuotient : ∃ ρ : (inverseImage hφ ℤ_[ℓ]).obj (χ'.kummerQuotient F u J) ⟶
    χ.kummerQuotient F u J, (inverseImage hφ ℤ_[ℓ]).map (χ'.kummerProjection F u J) ≫ ρ =
      powerCycles F hφ hχ J 1 u ≫ χ.kummerProjection F u J := by
  refine exists_map_cokernel_comp_eq (inverseImage hφ ℤ_[ℓ]) _ ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ χ.kummerProjection F u J)
    (kummerDifferential_powerCycles hφ hχ J u)).trans ((Category.assoc _ _ _).trans
      ((congrArg _ (χ.kummerDifferential_projection F u J)).trans Limits.comp_zero)))

variable (p : Chart S F)

/-- The power map on the functions without equations. -/
def locusPower : (χ'.chart ((chartMap hφ).obj p)).locusRing ∅ →ₐ[k] (χ.chart p).locusRing ∅ :=
  (powerHom hφ hχ).locusAlgHom p

theorem map_locusPower_locusCoordinate : Units.map (locusPower hφ hχ p :
    (χ'.chart ((chartMap hφ).obj p)).locusRing ∅ →* (χ.chart p).locusRing ∅)
      (χ'.locusCoordinate ((chartMap hφ).obj p)) = χ.locusCoordinate p ^ m := by
  have h := congrArg (Units.map (Ideal.Quotient.mk ((χ.chart p).locusIdeal ∅)).toMonoidHom)
    (map_powerAlgHom_coordinate hφ χ χ' m p)
  rw [map_zpow] at h
  exact h

variable {J u} in
theorem pow_smul_map_coordinateRoot : ℓ ^ p.level • J.map 0 (locusPower hφ hχ p)
    (χ'.coordinateRoot ℓ J ((chartMap hφ).obj p)).1 = J.ε _ (.ofMul (Units.map (χ.locusConstants p :
      p.locusRing ∅ →* (χ.chart p).locusRing ∅) 1 * χ.locusCoordinate p ^ m)) := by
  rw [← map_nsmul, map_one, one_mul, ← map_locusPower_locusCoordinate hφ hχ, ← J.map_ε]
  exact congrArg (J.map 0 (locusPower hφ hχ p))
    (χ'.pow_smul_coordinateRoot (q := (chartMap hφ).obj p))

theorem kummerProjection_powerCycles
    (v : rootGroup J ℓ p.level ((χ'.chart ((chartMap hφ).obj p)).locusRing ∅))
    (hv : J.map 0 (locusPower hφ hχ p) v.1 ∈ rootGroup J ℓ p.level ((χ.chart p).locusRing ∅)) :
    (χ.kummerProjection F u J).hom.app (op p) ((powerCycles F hφ hχ J 1 u).hom.app (op p)
      (kummerCocycle J ℓ p.level _ v)) = χ.kummerClass u p ⟨_, hv⟩ :=
  congrArg ((χ.kummerProjection F u J).hom.app (op p))
    ((powerHom hφ hχ).cyclesMap_kummerCocycle J u p v)

variable {J u} in
theorem powerQuotient_coordinateRoot [NeZero (ℓ : k)]
    {ρ : (inverseImage hφ ℤ_[ℓ]).obj (χ'.kummerQuotient F u J) ⟶ χ.kummerQuotient F u J}
    (hρ : (inverseImage hφ ℤ_[ℓ]).map (χ'.kummerProjection F u J) ≫ ρ =
      powerCycles F hφ hχ J 1 u ≫ χ.kummerProjection F u J) :
    ρ.hom.app (op p) (χ'.kummerClass u ((chartMap hφ).obj p) (χ'.coordinateRoot ℓ J _)) =
      m • χ.kummerClass u p (χ.coordinateRoot ℓ J p) := by
  have h := pow_smul_map_coordinateRoot hφ hχ (J := J) (ℓ := ℓ) p
  have hv := mem_rootGroup.2 ⟨_, h.symm⟩
  rw [← χ.kummerClass_eq_zsmul u (v := ⟨_, hv⟩) h]
  exact (congr(($hρ).hom.app (op p) (kummerCocycle J ℓ p.level _
    (χ'.coordinateRoot ℓ J ((chartMap hφ).obj p))))).trans
      (kummerProjection_powerCycles hφ hχ J u p _ hv)

variable {J u} in
theorem powerQuotient_multiplesClass [NeZero (ℓ : k)]
    {ρ : (inverseImage hφ ℤ_[ℓ]).obj (χ'.kummerQuotient F u J) ⟶ χ.kummerQuotient F u J}
    (hρ : (inverseImage hφ ℤ_[ℓ]).map (χ'.kummerProjection F u J) ≫ ρ =
      powerCycles F hφ hχ J 1 u ≫ χ.kummerProjection F u J)
    (r : ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])} ^ p.level) :
    ρ.hom.app (op p) (χ'.multiplesClass u J ((chartMap hφ).obj p) r) =
      m • χ.multiplesClass u J p r := by
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ r
  refine (map_smul (ρ.hom.app (op p)).hom r _).trans
    ((congrArg (r • ·) (powerQuotient_coordinateRoot hφ hχ p hρ)).trans (smul_comm _ _ _))

theorem kummerHom_powerQuotient [NeZero (ℓ : k)]
    {ρ : (inverseImage hφ ℤ_[ℓ]).obj (χ'.kummerQuotient F u J) ⟶ χ.kummerQuotient F u J}
    (hρ : (inverseImage hφ ℤ_[ℓ]).map (χ'.kummerProjection F u J) ≫ ρ =
      powerCycles F hφ hχ J 1 u ≫ χ.kummerProjection F u J) {b : ℤ}
    (hu : (isUnit_natCard k ℓ).unit ^ (-b) = u) :
    (inverseImage hφ ℤ_[ℓ]).map (χ'.kummerHom J ℓ hu) ≫ ρ =
      (constantIso F hφ ℓ b).hom ≫ (m • χ.kummerHom J ℓ hu) := by
  rw [← Iso.inv_comp_eq]
  refine (bijective_constantHom _ _ _).1 (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext
    (LinearMap.ext fun r ↦ ?_)))
  refine (congrArg (ρ.hom.app p) (χ'.kummerHom_const J ℓ hu ((chartMap hφ).obj p.unop) r)).trans
    ((powerQuotient_multiplesClass hφ hχ p.unop hρ r).trans ?_)
  exact congrArg (m • ·) (χ.kummerHom_const J ℓ hu p.unop r).symm

end WebsterWilliamson.QuotientStack.Character
