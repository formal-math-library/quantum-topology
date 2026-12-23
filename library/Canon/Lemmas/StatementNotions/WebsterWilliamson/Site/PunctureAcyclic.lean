import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.AffineAcyclic
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LaurentCohomology

/-!
# Direct images from a line bundle without its zero section

The torsion sheaves of a flasque complex have no higher cohomology on the inverse images of charts.
So the roots of unity on a line bundle without its zero section have no direct images in degrees at
least two.

## Main results

* `WebsterWilliamson.QuotientStack.ext_inverseImage_torsionSheaf_eq_zero`
* `WebsterWilliamson.QuotientStack.Character.isPushAcyclic_torsionCycles`
-/

universe w

open CategoryTheory Opposite StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

open Abelian (Ext)

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime]

/-- The torsion sheaves have no higher cohomology on the fibre products with charts. -/
theorem ext_inverseImage_torsionSheaf_eq_zero {S T : QuotientStack k} {φ : Map S T}
    {hφ : φ.IsSmooth} {v : Chart T F ⥤ Chart S F} (adj : chartMap hφ ⊣ v)
    [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] {Z : Set (SemiInvariant S)}
    {u : ℤ_[ℓ]ˣ} {J : FlasqueComplex.{0, 0} k} {n i : ℕ} {q : Chart T F}
    (x : Ext ((inverseImage hφ ℤ_[ℓ]).obj (Sheaf.freeYoneda (etaleTopology T F) q
      (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]))) (torsionSheaf S F Z J n u) (i + 1)) : x = 0 := by
  let e := inverseImageFreeIso ℤ_[ℓ] adj q
  simpa using (congrArg ((Ext.mk₀ e.inv).comp · (zero_add _)) (ext_freeYoneda_torsionSheaf_eq_zero
    ((Ext.mk₀ e.hom).comp x (zero_add _)))).trans (Ext.comp_zero ..)

variable {S : QuotientStack k} (χ : Character S) [IsAlgClosed F] [NeZero (ℓ : k)] (u : ℤ_[ℓ]ˣ)
  (J : UnitsResolution.{0, 0} k)

/-- The roots of unity on a line bundle without its zero section have no direct images in degrees at
least two. -/
theorem Character.isPushAcyclic_torsionCycles
    [HasExt.{w} (Sheaf (etaleTopology χ.puncture F) (ModuleCat.{0} ℤ_[ℓ]))] :
    IsPushAcyclic (inverseImage χ.isSmooth_projection ℤ_[ℓ])
      (ObjectProperty.ofObj fun q : Chart S F ↦
        Sheaf.freeYoneda (etaleTopology S F) q (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])) 1
          (torsionCycles χ.puncture F ∅ u J.toFlasqueComplex 0) := by
  refine isPushAcyclic_of_exact (adjointSectionsAdjunction ℤ_[ℓ] χ.adjunction)
    liftsLocally_freeYoneda (torsionResolution χ.puncture F ∅ u J) ?_ fun n ↦
      exact_of_locally _ fun q x hx ↦ ⟨Presheaf.imageSieve ((adjointSections ℤ_[ℓ]
        χ.adjunction).map (torsionDifferential χ.puncture F ∅ u J.toFlasqueComplex (n + 1))).hom x,
          fun P ↦ ?_, fun q' f hf ↦ hf⟩
  · rintro _ ⟨q⟩ m n x
    exact ext_inverseImage_torsionSheaf_eq_zero χ.adjunction x
  · let x' : PowerTorsion ℓ q.level (J.obj (n + 2) ((χ.chart q).locusRing ∅)) := x
    have hx' : J.d (n + 2) _ x'.val = 0 :=
      (PowerTorsion.val_map_rfl _ x').symm.trans (congr_arg PowerTorsion.val hx)
    obtain ⟨q', f, hf, hP, y, hNy, hy⟩ := χ.exists_isEtale_isTorsionBoundary J (N := ℓ ^ q.level)
      (by rw [Nat.cast_pow]; exact pow_ne_zero _ (NeZero.ne _)) x'.pow_smul_val hx'
    let y' : PowerTorsion ℓ q'.level (J.obj (n + 1) ((χ.chart q').locusRing ∅)) :=
      .mk y (hf.level_eq.symm ▸ hNy)
    refine ⟨q', f, ⟨y', PowerTorsion.ext ((PowerTorsion.val_map_rfl _ y').trans (hy.trans ?_))⟩, hf,
      hP P⟩
    exact (val_torsionRestriction_of_power_eq _ u (f := χ.chartHom f) hf.power_eq hf.level_eq
      x').symm

end WebsterWilliamson.QuotientStack
