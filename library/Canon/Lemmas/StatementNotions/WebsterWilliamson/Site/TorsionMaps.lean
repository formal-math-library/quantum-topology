import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LociExact
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.TorsionUnits

/-!
# Restriction of torsion sheaves

Let `Z ⊆ Z'` be sets of semi-invariant functions. The functions on the closed subscheme of `Z` on a
chart restrict to the closed subscheme of `Z'`. So the torsion sheaves of a flasque complex and the
torsion cocycles restrict to the smaller closed substack.

## Main definitions

* `WebsterWilliamson.QuotientStack.torsionSheafMap`, `torsionCyclesMap`, `constantRestriction`: the
  restrictions of torsion elements, of torsion cocycles and of the constant sheaf.

## Main results

* `WebsterWilliamson.QuotientStack.torsionCyclesMap_comp_cocycleFunction`: the restrictions of the
  torsion cocycles of degree zero and of the constant sheaf agree.
-/

open CategoryTheory StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F] {ℓ : ℕ}
  {Z Z' : Set (SemiInvariant S)} (h : Z ⊆ Z')

namespace Chart

/-- The restriction of functions to a smaller closed subscheme. -/
def locusRestriction (p : Chart S F) : p.locusRing Z →ₐ[k] p.locusRing Z' :=
  Ideal.Quotient.factorₐ k (Ideal.span_mono (Set.image_mono h))

theorem locusRestriction_mk (p : Chart S F) (a : p.ring) :
    locusRestriction h p (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a := rfl

variable [Fintype k] [Algebra.IsAlgebraic k F]

theorem locusRestriction_comp {p q : Chart S F} (f : p ⟶ q) :
    (locusRestriction h p).comp (locusAlgHom Z f) =
      (locusAlgHom Z' f).comp (locusRestriction h q) :=
  Ideal.Quotient.algHom_ext _ rfl

end Chart

open Chart

variable [Fintype k] [Algebra.IsAlgebraic k F] [Fact ℓ.Prime]

section Restriction

variable (u : ℤ_[ℓ]ˣ) (J : FlasqueComplex.{0, 0} k) (n : ℕ)

theorem torsionRestriction_map_locusRestriction {p q : Chart S F} (f : p ⟶ q)
    (x : PowerTorsion ℓ q.level (J.obj n (q.locusRing Z))) :
    torsionRestriction Z' J n u f (PowerTorsion.map le_rfl (J.map n (locusRestriction h q)) x) =
      PowerTorsion.map le_rfl (J.map n (locusRestriction h p))
        (torsionRestriction Z J n u f x) := by
  have e : (J.map n (locusRestriction h p)).comp (J.map n (locusAlgHom Z f)) =
      (J.map n (locusAlgHom Z' f)).comp (J.map n (locusRestriction h q)) :=
    AddMonoidHom.ext fun y ↦ by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← J.map_comp, ← J.map_comp,
        locusRestriction_comp]
  simp only [torsionRestriction, LinearMap.smul_apply, map_smul, PowerTorsion.map_map, e]

variable (F) in
/-- The restriction of torsion elements to a smaller closed substack. -/
def torsionSheafMap : torsionSheaf S F Z J n u ⟶ torsionSheaf S F Z' J n u :=
  ⟨{ app p := ModuleCat.ofHom (PowerTorsion.map le_rfl (J.map n (locusRestriction h p.unop)))
     naturality _ _ f := ModuleCat.hom_ext <| LinearMap.ext fun x ↦
      (torsionRestriction_map_locusRestriction h u J n f.unop x).symm }⟩

theorem torsionSheafMap_comp_differential :
    torsionSheafMap F h u J n ≫ torsionDifferential S F Z' u J n =
      torsionDifferential S F Z u J n ≫ torsionSheafMap F h u J (n + 1) := by
  ext p x
  let x' : PowerTorsion ℓ p.unop.level (J.obj n (p.unop.locusRing Z)) := x
  have e : PowerTorsion.map le_rfl (J.d n _)
      (PowerTorsion.map le_rfl (J.map n (locusRestriction h p.unop)) x') =
    PowerTorsion.map le_rfl (J.map (n + 1) (locusRestriction h p.unop))
      (PowerTorsion.map le_rfl (J.d n _) x') := PowerTorsion.ext (by
        rw [PowerTorsion.val_map_rfl, PowerTorsion.val_map_rfl, PowerTorsion.val_map_rfl,
          PowerTorsion.val_map_rfl, J.d_map])
  exact e

variable (F) in
/-- The restriction of torsion cocycles to a smaller closed substack. -/
def torsionCyclesMap : torsionCycles S F Z u J n ⟶ torsionCycles S F Z' u J n :=
  kernelSheafLift (φ := kernelSheafι _ ≫ torsionSheafMap F h u J n) (by
    rw [Category.assoc, torsionSheafMap_comp_differential, ← Category.assoc, kernelSheafι_comp,
      Limits.zero_comp])

theorem torsionSheafMap_comp_lift :
    torsionSheafMap F h u J n ≫ kernelSheafLift (torsionDifferential_comp Z' u J n) =
      kernelSheafLift (torsionDifferential_comp Z u J n) ≫ torsionCyclesMap F h u J (n + 1) :=
  (cancel_mono (kernelSheafι _)).1 (torsionSheafMap_comp_differential h u J n)

end Restriction

variable [NeZero (ℓ : k)] (b : ℤ)

variable (F ℓ) in
/-- The restriction of the constant sheaf to a smaller closed substack. -/
abbrev constantRestriction : constantSheaf F ℓ Z b ⟶ constantSheaf F ℓ Z' b :=
  locallyConstantRestriction F _ (scalarAut _ ((isUnit_natCard k ℓ).unit ^ (-b))) h

variable [IsAlgClosed F]

omit [Fintype k] [Algebra.IsAlgebraic k F] in
theorem rootIndex_locusRestriction {p : Chart S F} (P : p.locus Z')
    (x : PowerTorsion ℓ p.level (Additive (p.locusRing Z)ˣ)) :
    rootIndex P (PowerTorsion.map le_rfl (Units.map (locusRestriction h p).toMonoidHom).toAdditive
      x) = rootIndex (⟨P.1, fun c hc ↦ P.2 c (h hc)⟩ : p.locus Z) x := by
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _
    (rootIndex (⟨P.1, fun c hc ↦ P.2 c (h hc)⟩ : p.locus Z) x)
  rw [← hr, rootIndex_eq_mk_iff, PowerTorsion.val_map_rfl]
  have e (y : p.locusRing Z) : Ideal.Quotient.factor ((p.mem_locus_iff Z').1 P.2)
      (locusRestriction h p y) =
        Ideal.Quotient.factor ((p.mem_locus_iff Z).1 fun c hc ↦ P.2 c (h hc)) y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [locusRestriction_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk]
  have h₁ := (rootIndex_eq_mk_iff _ x r).1 hr.symm
  exact (e x.val.toMul.val).trans h₁

/-- The isomorphism between the torsion cocycles of degree zero and the twists of the constant sheaf
is compatible with restriction. -/
theorem torsionCyclesMap_comp_cocycleFunction (J : UnitsResolution.{0, 0} k) :
    torsionCyclesMap F h _ J.toFlasqueComplex 0 ≫ cocycleFunction F ℓ Z' J b =
      cocycleFunction F ℓ Z J b ≫ constantRestriction F ℓ h b := by
  ext p x
  obtain ⟨x, rfl⟩ := (rootCocycles ℓ p.unop.level J (p.unop.locusRing Z)).surjective x
  let y : PowerTorsion ℓ p.unop.level (Additive (p.unop.locusRing Z')ˣ) :=
    PowerTorsion.map le_rfl (Units.map (locusRestriction h p.unop).toMonoidHom).toAdditive x
  have e : (torsionCyclesMap F h ((isUnit_natCard k ℓ).unit ^ (1 - b)) J.toFlasqueComplex 0).hom.app
      p (rootCocycles ℓ p.unop.level J (p.unop.locusRing Z) x) =
        rootCocycles ℓ p.unop.level J (p.unop.locusRing Z') y := by
    refine Subtype.ext ?_
    change PowerTorsion.map le_rfl (J.map 0 (locusRestriction h p.unop))
      (rootCocycles ℓ p.unop.level J _ x).1 = _
    have e : (J.map 0 (locusRestriction h p.unop)).comp (J.ε (p.unop.locusRing Z)) =
        (J.ε _).comp (Units.map (locusRestriction h p.unop).toMonoidHom).toAdditive :=
      AddMonoidHom.ext fun c ↦ J.map_ε (locusRestriction h p.unop) c.toMul
    rw [coe_rootCocycles, coe_rootCocycles, PowerTorsion.map_map, PowerTorsion.map_map, e]
  refine (congr_arg ((cocycleFunction F ℓ Z' J b).hom.app p) e).trans ?_
  refine (congr_arg (rootFunction ℓ Z' p.unop) (LinearEquiv.symm_apply_apply _ y)).trans ?_
  refine Eq.trans ?_ (congr_arg ((constantRestriction F ℓ h b).hom.app p) (congr_arg
    (rootFunction ℓ Z p.unop) (LinearEquiv.symm_apply_apply _ x))).symm
  exact LocallyConstant.ext fun P ↦ rootIndex_locusRestriction h P x

variable (F ℓ) in
/-- The constant sheaves are torsion cocycles, naturally in the closed substack. -/
theorem exists_constantSheaf_iso {u : ℤ_[ℓ]ˣ} (hu : u = (isUnit_natCard k ℓ).unit ^ (1 - b))
    (J : UnitsResolution.{0, 0} k) :
    ∃ e : ∀ Z : Set (SemiInvariant S),
      constantSheaf F ℓ Z b ≅ torsionCycles S F Z u J.toFlasqueComplex 0,
    ∀ {Z Z' : Set (SemiInvariant S)} (h : Z ⊆ Z'), constantRestriction F ℓ h b ≫ (e Z').hom =
      (e Z).hom ≫ torsionCyclesMap F h u J.toFlasqueComplex 0 := by
  subst hu
  refine ⟨fun Z ↦ (asIso (cocycleFunction F ℓ Z J b)).symm, fun {Z Z'} h ↦ ?_⟩
  exact (IsIso.comp_inv_eq _).2 ((Category.assoc _ _ _).trans
    ((congr_arg _ (torsionCyclesMap_comp_cocycleFunction h b J)).trans
      (IsIso.inv_hom_id_assoc _ _))).symm

end WebsterWilliamson.QuotientStack
