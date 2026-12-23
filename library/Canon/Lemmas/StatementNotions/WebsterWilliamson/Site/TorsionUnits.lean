import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LociExact
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.TorsionResolution
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.UnitFunctions

/-!
# Roots of unity on a quotient stack

The torsion cocycles of degree zero of a resolution of the units are roots of unity. At each point
of a chart these are multiples of a primitive root of the algebraically closed field `F`, and the
multiple is a locally constant function of the point. So the torsion cocycles are the twists of the
constant sheaf.

## Main definitions

* `WebsterWilliamson.rootCocycles`: the roots of unity as cocycles.
* `WebsterWilliamson.QuotientStack.cocycleFunction`: the isomorphism with the twists of the constant
  sheaf.
-/

open CategoryTheory StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts

section

variable (ℓ m : ℕ) [Fact ℓ.Prime] {k : Type} [CommRing k] (J : UnitsResolution.{0, 0} k) (R : Type)
  [CommRing R] [Algebra k R]

/-- The roots of unity of an algebra, as torsion cocycles of degree zero of a resolution. -/
def rootCocycles : PowerTorsion ℓ m (Additive Rˣ) ≃ₗ[ℤ_[ℓ]]
    LinearMap.ker (PowerTorsion.map (ℓ := ℓ) (le_refl m) (J.d 0 R)) :=
  .ofBijective ((PowerTorsion.map le_rfl (J.ε R)).codRestrict _ fun a ↦ by
    refine PowerTorsion.ext ?_
    rw [PowerTorsion.val_map_rfl, PowerTorsion.val_map_rfl]
    exact (J.d_eq_zero_iff _).2 ⟨_, rfl⟩) <| by
      refine ⟨fun a b h ↦ PowerTorsion.ext (J.ε_injective R ?_), fun ⟨x, hx⟩ ↦ ?_⟩
      · exact (PowerTorsion.val_map_rfl _ a).symm.trans
          ((congr_arg (fun x ↦ PowerTorsion.val x.1) h).trans (PowerTorsion.val_map_rfl _ b))
      · obtain ⟨a, ha⟩ := (J.d_eq_zero_iff x.val).1
          ((PowerTorsion.val_map_rfl _ x).symm.trans (congr_arg PowerTorsion.val hx))
        refine ⟨.mk a (J.ε_injective R ?_), Subtype.ext (PowerTorsion.ext ?_)⟩
        · rw [map_nsmul, ha, x.pow_smul_val, map_zero]
        · exact (PowerTorsion.val_map_rfl _ _).trans ha

theorem coe_rootCocycles (x : PowerTorsion ℓ m (Additive Rˣ)) :
    (rootCocycles ℓ m J R x).1 = PowerTorsion.map le_rfl (J.ε R) x := rfl

end

namespace QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] {Z : Set (SemiInvariant S)}
  (J : UnitsResolution.{0, 0} k)

theorem map_rootCocycles {p q : Chart S F} (f : p ⟶ q) (u : ℤ_[ℓ]ˣ)
    (x : PowerTorsion ℓ q.level (Additive (q.locusRing Z)ˣ)) :
    (torsionCycles S F Z u J.toFlasqueComplex 0).obj.map f.op (rootCocycles ℓ q.level J _ x) =
      rootCocycles ℓ p.level J _ ((u ^ f.power : ℤ_[ℓ]ˣ) • PowerTorsion.map f.level_le
        (Units.map (Chart.locusAlgHom Z f).toMonoidHom).toAdditive x) := by
  refine Subtype.ext ?_
  change torsionRestriction Z J.toFlasqueComplex 0 u f (rootCocycles ℓ q.level J _ x).1 = _
  have h : (J.map 0 (Chart.locusAlgHom Z f)).comp (J.ε (q.locusRing Z)) =
      (J.ε _).comp (Units.map (Chart.locusAlgHom Z f).toMonoidHom).toAdditive :=
    AddMonoidHom.ext fun c ↦ J.map_ε (Chart.locusAlgHom Z f) c.toMul
  rw [coe_rootCocycles, coe_rootCocycles, torsionRestriction, LinearMap.smul_apply,
    Units.smul_def, map_smul, PowerTorsion.map_map, PowerTorsion.map_map, h]

variable [IsAlgClosed F] [NeZero (ℓ : k)] (b : ℤ)

variable (F ℓ Z) in
/-- The torsion cocycles of degree zero as locally constant functions. -/
def cocycleFunction : torsionCycles S F Z ((isUnit_natCard k ℓ).unit ^ (1 - b))
    J.toFlasqueComplex 0 ⟶ constantSheaf F ℓ Z b :=
  ⟨{ app p := ModuleCat.ofHom
      (rootFunction ℓ Z p.unop ∘ₗ (rootCocycles ℓ p.unop.level J _).symm.toLinearMap)
     naturality p q f := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      obtain ⟨x, rfl⟩ := (rootCocycles ℓ p.unop.level J (p.unop.locusRing Z)).surjective x
      refine Eq.trans ?_ (congr_arg (fun x ↦ (constantSheaf F ℓ Z b).obj.map f
        (rootFunction ℓ Z p.unop x)) (LinearEquiv.symm_apply_apply _ x)).symm
      refine (congr_arg (rootFunction ℓ Z q.unop) ((congr_arg (rootCocycles ℓ q.unop.level J _).symm
        (map_rootCocycles J f.unop _ x)).trans (LinearEquiv.symm_apply_apply _ _))).trans ?_
      exact LocallyConstant.ext fun P ↦ rootIndex_restriction f.unop b x P }⟩

instance : IsIso (cocycleFunction F ℓ Z J b) := by
  have : Mono (cocycleFunction F ℓ Z J b) := mono_of_injective fun p ↦
    injective_rootFunction.comp (rootCocycles ℓ p.unop.level J _).symm.injective
  have : Epi (cocycleFunction F ℓ Z J b) := epi_of_locally fun p s ↦ by
    let s' : LocallyConstant (p.locus Z) (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])} ^ p.level) := s
    refine ⟨Presheaf.imageSieve (cocycleFunction F ℓ Z J b).hom s, fun P ↦ ?_, fun q f hf ↦ hf⟩
    obtain ⟨c, U, hU, hPU, hc⟩ : ∃ c, ∃ U : Set (PrimeSpectrum p.ring), IsOpen U ∧ P ∈ U ∧
        ∀ Q : p.locus Z, Q.1 ∈ U → s' Q = c := by
      by_cases hP : P ∈ p.locus Z
      · obtain ⟨_, ⟨U, hU, rfl⟩, hPU, h⟩ :=
          (IsLocallyConstant.iff_exists_open _).1 s'.isLocallyConstant ⟨P, hP⟩
        exact ⟨s' ⟨P, hP⟩, U, hU, hPU, fun Q hQ ↦ h Q hQ⟩
      · exact ⟨0, _, (Chart.isClosed_locus Z p).isOpen_compl, hP, fun Q hQ ↦ (hQ Q.2).elim⟩
    obtain ⟨_, ⟨a, rfl⟩, haP, ha⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hPU hU
    have : Algebra.Etale p.ring (Localization.Away a) := .of_isLocalizationAway a
    have e := PrimeSpectrum.localization_away_comap_range (Localization.Away a) a
    let f := p.ofEtaleMap (Localization.Away a)
    let c' : ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])} ^ (p.ofEtale (Localization.Away a)).level :=
      valueMap (localCohomology.ringModIdeals (localCohomology.idealPowersDiagram
        (Ideal.span {(ℓ : ℤ_[ℓ])}))) (scalarAut _ ((isUnit_natCard k ℓ).unit ^ (-b))) f c
    obtain ⟨y, hy⟩ := exists_rootFunction_eq_const (Z := Z) c'
    refine ⟨_, f, ⟨rootCocycles ℓ _ J _ y, ?_⟩, p.isEtale_ofEtaleMap _, e.ge haP⟩
    refine (congr_arg (rootFunction ℓ Z _) (LinearEquiv.symm_apply_apply _ y)).trans (hy.trans ?_)
    refine LocallyConstant.ext fun Q ↦ congr_arg (valueMap (localCohomology.ringModIdeals
      (localCohomology.idealPowersDiagram (Ideal.span {(ℓ : ℤ_[ℓ])})))
        (scalarAut _ ((isUnit_natCard k ℓ).unit ^ (-b))) f) (hc (Chart.locusMap Z f Q) ?_).symm
    exact ha (e.le ⟨Q.1, rfl⟩)
  exact isIso_of_mono_of_epi _

end QuotientStack

end WebsterWilliamson
