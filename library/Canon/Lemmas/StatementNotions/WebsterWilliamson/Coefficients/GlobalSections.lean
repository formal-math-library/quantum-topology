import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.Representation
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.ScalarExtension
import Canon.StatementNotions.WebsterWilliamson.Charts.GlobalSections
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Hypercohomology with extended coefficients

Hypercohomology commutes with the twisted extension of scalars.

## Main results

* `WebsterWilliamson.preservesFiniteLimits_pushforward`: global sections are left exact.
* `WebsterWilliamson.nonempty_hypercohomology_twistedExtension_iso`
-/

open CategoryTheory Limits ModuleCat StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]

section Pushforward

variable [Algebra.IsAlgebraic k F] (R : Type) [CommRing R]

/-- The sections of Weil sheaves on a chart. -/
abbrev chartSections (p : Chart S F) : WeilSheaf S F R ⥤ ModuleCat.{0} R :=
  sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (.op p)

variable (S F) in
theorem preservesFiniteLimits_pushforward : PreservesFiniteLimits (pushforward S F R) := by
  refine ((pushforward S F R).preservesFiniteLimits_tfae.out 1 3 rfl rfl).1 fun X hX ↦ ?_
  have h (p : Chart S F) : (X.map (chartSections R p)).Exact ∧ Mono ((chartSections R p).map X.f) :=
    ((chartSections R p).preservesFiniteLimits_tfae.out 1 3 rfl rfl).2 inferInstance X hX
  have h₁ (p : Chart S F) := (ModuleCat.mono_iff_injective _).1 (h p).2
  have h₂ (p : Chart S F) := ((X.map (chartSections R p)).moduleCat_exact_iff).1 (h p).1
  let U := forget₂ (Rep.{1} R (Multiplicative ℤ)) (ModuleCat.{1} R)
  refine ⟨((X.map (pushforward S F R)).exact_map_iff_of_faithful U).1
    (((X.map (pushforward S F R)).map U).moduleCat_exact_iff.2 fun (s : geometricSections X.X₂) hs ↦
      ?_), (Rep.mono_iff_injective _).2 fun (s : geometricSections X.X₁) t hst ↦
        Subtype.ext (funext fun p ↦ h₁ p (congrFun (congrArg Subtype.val hst) p))⟩
  choose t ht using fun p ↦ h₂ p (s.1 p) (congrFun (congrArg Subtype.val hs) p)
  refine ⟨(⟨t, fun p q f hf ↦ h₁ p ?_⟩ : geometricSections X.X₁), Subtype.ext (funext ht)⟩
  exact (congr($(X.f.hom.naturality f.op) (t q))).trans
    ((congrArg (X.X₂.obj.map f.op) (ht q)).trans ((s.2 f hf).trans (ht p).symm))

variable {A O : Type} [CommRing A] [CommRing O] [Algebra A O] (u : Oˣ)

/-- The value of a global section on a chart. -/
def Charts.geometricSections.eval (E : WeilSheaf S F A) (p : Chart S F) :
    geometricSections E →ₗ[A] E.obj.obj (.op p) :=
  LinearMap.proj p ∘ₗ Submodule.subtype _

variable {E : WeilSheaf S F A} {p q : Chart S F} (f : p ⟶ q)

theorem twistedExtension_map_apply {n : ℤ} (hf : f.power = n)
    (x : (coextendScalars.{0, 0, 0} (algebraMap A O)).obj (E.obj.obj (.op q))) :
    ((twistedExtension S F A u).obj E).obj.map f.op x =
      (u ^ n : Oˣ).1 • (coextendScalars.{0, 0, 0} (algebraMap A O)).map (E.obj.map f.op) x :=
  hf ▸ rfl

theorem twistedExtension_map_apply_of_power_eq_zero (hf : f.power = 0)
    (x : (coextendScalars.{0, 0, 0} (algebraMap A O)).obj (E.obj.obj (.op q))) :
    ((twistedExtension S F A u).obj E).obj.map f.op x =
      (coextendScalars.{0, 0, 0} (algebraMap A O)).map (E.obj.map f.op) x :=
  (twistedExtension_map_apply u f hf x).trans (by rw [zpow_zero, Units.val_one, one_smul])

variable (E) in
/-- The global sections of a twisted extension of scalars. -/
def coextendGeometricSections :
    (coextendScalars.{0, 0, 1} (algebraMap A O)).obj (.of A (geometricSections E)) ≃ₗ[O]
      geometricSections ((twistedExtension S F A u).obj E) where
  toFun g := ⟨fun p ↦ (CoextendScalars.equiv (algebraMap A O) (E.obj.obj (.op p))).symm
    (geometricSections.eval E p ∘ₗ CoextendScalars.equiv _ _ g), fun _ _ f hf ↦
      (twistedExtension_map_apply_of_power_eq_zero u f hf _).trans
        (CoextendScalars.ext (LinearMap.ext fun o ↦ (CoextendScalars.equiv _ _ g o).2 f hf))⟩
  invFun s := (CoextendScalars.equiv _ _).symm
    { toFun o := ⟨fun p ↦ CoextendScalars.equiv (algebraMap A O) (E.obj.obj (.op p)) (s.1 p) o,
        fun _ _ f hf ↦
          have h : (coextendScalars.{0, 0, 0} (algebraMap A O)).map (E.obj.map f.op) (s.1 _) =
              s.1 _ :=
            (twistedExtension_map_apply_of_power_eq_zero u f hf _).symm.trans (s.2 f hf)
          congr(CoextendScalars.equiv (algebraMap A O) (E.obj.obj _) $h o)⟩
      map_add' _ _ := Subtype.ext (funext fun p ↦
        map_add (CoextendScalars.equiv (algebraMap A O) (E.obj.obj (.op p)) (s.1 p)) _ _)
      map_smul' _ _ := Subtype.ext (funext fun p ↦
        map_smul (CoextendScalars.equiv (algebraMap A O) (E.obj.obj (.op p)) (s.1 p)) _ _) }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable (S F) in
/-- The direct image to a point commutes with the twisted extension of scalars. -/
def pushforwardExtensionIso : pushforward S F A ⋙ repExtension.{1} A u ≅
    twistedExtension S F A u ⋙ pushforward S F O :=
  NatIso.ofComponents (fun E ↦ Rep.mkIso (.mk (coextendGeometricSections u E) fun n ↦
    LinearMap.ext fun g ↦ Subtype.ext (funext fun p ↦
      (twistedExtension_map_apply (E := E) u (p.toConj n.toAdd) rfl
        ((coextendGeometricSections u E g).1 (p.conj n.toAdd))).symm))) fun _ ↦ rfl

end Pushforward

variable (S F) [IsAlgClosure k F] (A : Type) {O : Type} [CommRing A] [CommRing O] [Algebra A O]
  [Module.Finite A O] [Module.Projective A O] [HasFrobeniusForm A O] (u : Oˣ) (j : ℤ)

/-- Hypercohomology commutes with the twisted extension of scalars. -/
theorem nonempty_hypercohomology_twistedExtension_iso :
    Nonempty ((twistedExtension S F A u).mapDerivedPlus ⋙ derivedPushforward S F O j ≅
      derivedPushforward S F A j ⋙ repExtension.{1} A u) := by
  let _ := HasDerivedCategory.standard (Rep.{1} A (Multiplicative ℤ))
  let _ := HasDerivedCategory.standard (Rep.{1} O (Multiplicative ℤ))
  have := enoughInjectives_rep.{1} A
  have := preservesFiniteLimits_pushforward S F O
  have := (twistedExtensionAdjunction S F A u).rightAdjoint_preservesLimits
  obtain ⟨e⟩ := nonempty_rightDerived_mapDerivedPlus_iso (pushforwardExtensionIso S F (A := A) u)
    fun X _ ↦ (twistedRestrictionAdjunction S F A u).map_injective X ‹_›
  exact ⟨Functor.isoWhiskerRight e.symm (DerivedCategory.Plus.homologyFunctor _ j) ≪≫
    Functor.isoWhiskerLeft (pushforward S F A).rightDerivedFunctorPlus
      ((repExtension.{1} A u).mapDerivedPlusHomologyIso j)⟩

end WebsterWilliamson
