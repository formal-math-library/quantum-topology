import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ChernExtension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.PowerMap

/-!
# Roots of unity and powers of characters

A homomorphism over `F` of the functions on charts does not change the exponents of the roots of
unity. So the locally constant functions, as roots of unity on a line bundle without its zero
section, do not see the map that raises to a power on the fibres.

## Main results

* `WebsterWilliamson.QuotientStack.ChartAlgHom.rootIndex_eq_mk`: the exponents of the images of the
  roots of unity.
* `WebsterWilliamson.QuotientStack.Character.constantRoots_powerHom`: constant functions and the
  power map.
-/

open CategoryTheory StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime]

namespace ChartAlgHom

variable {D : Type*} [Category* D] {v : D ⥤ Chart S F} {w : D ⥤ Chart T F} (φ : ChartAlgHom v w)
  (p : D)

/-- The map of the torsion cocycles of degree zero is the map of the roots of unity. -/
theorem cyclesMap_rootCocycles (J : UnitsResolution.{0, 0} k) (u : ℤ_[ℓ]ˣ)
    (x : PowerTorsion ℓ (v.obj p).level (Additive ((v.obj p).locusRing ∅)ˣ)) :
    (φ.cyclesMap J.toFlasqueComplex 0 u).app (.op p) (rootCocycles ℓ (v.obj p).level J _ x) =
      rootCocycles ℓ (w.obj p).level J _ (PowerTorsion.map (φ.level_eq p).le
        (Units.map (φ.locusAlgHom p).toMonoidHom).toAdditive x) := by
  refine Subtype.ext ?_
  change φ.torsionApp J.toFlasqueComplex 0 p (rootCocycles ℓ _ J _ x).1 = _
  have h : (J.map 0 (φ.locusAlgHom p)).comp (J.ε _) =
      (J.ε _).comp (Units.map (φ.locusAlgHom p).toMonoidHom).toAdditive :=
    AddMonoidHom.ext fun c ↦ J.map_ε (φ.locusAlgHom p) c.toMul
  rw [coe_rootCocycles, coe_rootCocycles, torsionApp, PowerTorsion.map_map, PowerTorsion.map_map, h]

variable {p} [IsAlgClosed F] [NeZero (ℓ : k)]

/-- The exponent of the image of a root of unity. -/
theorem rootIndex_eq_mk (hφ : ∀ c : F, φ.algHom p (algebraMap F _ c) = algebraMap F _ c)
    {P : (w.obj p).locus ∅} {Q : (v.obj p).locus ∅} (hQ : P.1.comap (φ.algHom p).toRingHom = Q.1)
    {x : PowerTorsion ℓ (v.obj p).level (Additive ((v.obj p).locusRing ∅)ˣ)} {r : ℤ_[ℓ]}
    (h : rootIndex Q x = Submodule.Quotient.mk r) : rootIndex P (PowerTorsion.map (φ.level_eq p).le
      (Units.map (φ.locusAlgHom p).toMonoidHom).toAdditive x) = Submodule.Quotient.mk r := by
  rw [rootIndex_eq_mk_iff] at h ⊢
  let g : (v.obj p).ring ⧸ Q.1.asIdeal →+* (w.obj p).ring ⧸ P.1.asIdeal :=
    Ideal.quotientMap P.1.asIdeal (φ.algHom p).toRingHom (hQ ▸ le_rfl)
  have hg : (Ideal.Quotient.factor (((w.obj p).mem_locus_iff ∅).1 P.2)).comp
      (φ.locusAlgHom p).toRingHom =
        g.comp (Ideal.Quotient.factor (((v.obj p).mem_locus_iff ∅).1 Q.2)) :=
    Ideal.Quotient.ringHom_ext rfl
  have hl : ∀ m, m = (v.obj p).level → (r • rootOfUnity k F ℓ m).val =
      (r • rootOfUnity k F ℓ (v.obj p).level).val := by
    rintro _ rfl
    rfl
  rw [PowerTorsion.val_map, hl _ (φ.level_eq p), φ.level_eq, Nat.sub_self, pow_zero, one_smul]
  exact (congr($hg x.val.toMul.val)).trans ((congrArg g h).trans
    (congrArg (Ideal.Quotient.mk P.1.asIdeal) (hφ _)))

end ChartAlgHom

namespace Character

variable {χ : Character S} {χ' : Character T}

/-- The exponents of a locally constant function, as a root of unity. -/
theorem rootIndex_constantRoots [IsAlgClosed F] [NeZero (ℓ : k)] {J : UnitsResolution.{0, 0} k}
    {b : ℤ} {q : Chart S F}
    {s : LocallyConstant (q.locus ∅) (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])} ^ q.level)}
    {y : PowerTorsion ℓ (χ.chart q).level (Additive ((χ.chart q).locusRing ∅)ˣ)}
    (hy : rootCocycles ℓ _ J _ y = (χ.constantRoots J ℓ b).hom.app (.op q) s)
    (P : (χ.chart q).locus ∅) :
    rootIndex P y = s ⟨P.1.comap (χ.constants q).toRingHom, fun _ h ↦ h.elim⟩ := by
  let a := adjointSectionsAdjunction ℤ_[ℓ] (χ.adjunction (F := F))
  have h : χ.constantRoots (F := F) J ℓ b ≫ (adjointSections ℤ_[ℓ] χ.adjunction).map
      (cocycleFunction F ℓ ∅ J b) = a.unit.app _ ≫ (adjointSections ℤ_[ℓ] χ.adjunction).map
        (constantIso F χ.isSmooth_projection ℓ b).hom := by
    rw [constantRoots, a.homEquiv_unit, Category.assoc, ← Functor.map_comp, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]
  have h₁ := ConcreteCategory.congr_hom (congr(($h).hom.app (.op q))) s
  have h₂ := (congrArg (rootFunction ℓ ∅ (χ.chart q)) (LinearEquiv.symm_apply_apply
    (rootCocycles ℓ (χ.chart q).level J _) y)).symm.trans
      ((congrArg ((cocycleFunction F ℓ ∅ J b).hom.app (.op (χ.chart q))) hy).trans h₁)
  refine (DFunLike.congr_fun (F := LocallyConstant ((χ.chart q).locus ∅)
    (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])} ^ (χ.chart q).level)) h₂ P).trans ?_
  let M := localCohomology.ringModIdeals
    (localCohomology.idealPowersDiagram (Ideal.span {(ℓ : ℤ_[ℓ])}))
  let θ := scalarAut M ((isUnit_natCard k ℓ).unit ^ (-b))
  let P' : ((chartMap χ.isSmooth_projection).obj (χ.chart q)).locus ∅ := ⟨P.1, fun _ h ↦ h.elim⟩
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _
    (s (Chart.locusMap ∅ (χ.chartProjection q) P'))
  have h₃ := valueMap_scalarAut_mk (χ.chartProjection q) ((isUnit_natCard k ℓ).unit ^ (-b)) r
  rw [power_chartProjection, zpow_zero, Units.val_one, one_smul] at h₃
  exact (congrArg (fun f ↦ valueMap M θ f (s (Chart.locusMap ∅ f P')))
    (χ.counit_adjunction q)).trans ((congrArg (valueMap M θ _) hr.symm).trans (h₃.trans hr))

variable {φ : Map S T} (hφ : φ.IsSmooth) {m : ℤ}
  (hχ : ∀ (A : Type) [CommRing A] [Algebra k A] (g : S.Group A),
    χ'.value A (φ.onGroup A g) = χ.value A g ^ m) (J : UnitsResolution.{0, 0} k)

variable (F) in
/-- The map of the torsion cocycles that raises to a power on the fibres. -/
def powerCycles (n : ℕ) (u : ℤ_[ℓ]ˣ) :
    (inverseImage hφ ℤ_[ℓ]).obj ((adjointSections ℤ_[ℓ] χ'.adjunction).obj
      (torsionCycles χ'.puncture F ∅ u J.toFlasqueComplex n)) ⟶
        (adjointSections ℤ_[ℓ] χ.adjunction).obj
          (torsionCycles χ.puncture F ∅ u J.toFlasqueComplex n) :=
  ⟨(powerHom hφ hχ).cyclesMap J.toFlasqueComplex n u⟩

/-- Locally constant functions, as roots of unity, do not change under the map that raises to a
power on the fibres. -/
theorem constantRoots_powerHom [IsAlgClosed F] [NeZero (ℓ : k)] (b : ℤ) :
    (inverseImage hφ ℤ_[ℓ]).map (χ'.constantRoots J ℓ b) ≫ powerCycles F hφ hχ J 0 _ =
      (constantIso F hφ ℓ b).hom ≫ χ.constantRoots J ℓ b := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
    ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)))
  let q := (chartMap hφ).obj p.unop
  obtain ⟨y, hy⟩ := (rootCocycles ℓ (χ'.chart q).level J _).surjective
    ((χ'.constantRoots J ℓ b).hom.app (.op q) s)
  obtain ⟨z, hz⟩ := (rootCocycles ℓ (χ.chart p.unop).level J _).surjective
    ((χ.constantRoots J ℓ b).hom.app p ((constantIso F hφ ℓ b).hom.hom.app p s))
  have h := (powerHom hφ hχ).cyclesMap_rootCocycles p.unop J
    ((isUnit_natCard k ℓ).unit ^ (1 - b)) y
  refine (congrArg (((powerHom hφ hχ).cyclesMap J.toFlasqueComplex 0 _).app p) hy.symm).trans
    (h.trans (Eq.trans ?_ hz))
  refine congrArg (rootCocycles ℓ (χ.chart p.unop).level J _)
    (injective_rootFunction (LocallyConstant.ext fun P ↦ ?_))
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (rootIndex P z)
  let Q : (χ'.chart q).locus ∅ :=
    ⟨P.1.comap ((powerHom hφ hχ).algHom p.unop).toRingHom, fun _ h ↦ h.elim⟩
  refine ((powerHom hφ hχ).rootIndex_eq_mk (fun c ↦ ?_) rfl (Q := Q) ?_).trans hr
  · exact congr($(powerAlgHom_constants hφ χ χ' m p.unop) (algebraMap F q.ring c))
  · let s' : LocallyConstant (q.locus ∅) (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])} ^ q.level) := s
    have hP : Q.1.comap (χ'.constants q).toRingHom = P.1.comap (χ.constants p.unop).toRingHom :=
      PrimeSpectrum.ext (Ideal.ext fun a ↦
        iff_of_eq congr($(powerAlgHom_constants hφ χ χ' m p.unop) a ∈ P.1.asIdeal))
    exact (rootIndex_constantRoots hy Q).trans ((congrArg s' (Subtype.ext hP)).trans
      ((rootIndex_constantRoots hz P).symm.trans hr.symm))

end Character

end WebsterWilliamson.QuotientStack
