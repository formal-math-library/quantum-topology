import Canon.Lemmas.LanglandsSatake.Fibre.FamilyTransport
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ParityDegrees
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapSigns

/-!
# The projection to the odd degrees of the products of Satake modules

A member of an object of the Satake category has an endomorphism that fixes its classes of odd
degree and kills those of even degree.  On a product of two modules with such endomorphisms the
same holds of the products of classes.  The parity of the degree of a class and that of its
dimension shift determine one another on each component, and the Gysin map of a fundamental
family keeps the latter, so the direct image of the product has such an endomorphism as well.

## Main results

* `LanglandsSatake.exists_odd_endomorphism_satake`: on a member.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace DerivedGeometry
  ClassicalLanglands SatakePackage.ClassicalLanglands LanglandsStatement

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] SheafOfModules.hasExt

section Abstract

universe w v u'

variable {C : Type u'} [Category.{v} C] [Abelian C] [HasExt.{w} C] {O M : C} {n : ℕ}
  {x : Ext.{w} O M n}

universe v₂ u₂

/-- A map preceded by another fixes or kills what it fixes or kills. -/
theorem gradedPre_comp_mk₀_eq_ite {O' : C} (v : O' ⟶ O) {w : ∀ n, Ext.{w} O M n} {f : M ⟶ M}
    {Q : Prop} [Decidable Q] (h : (w n).comp (Ext.mk₀ f) (add_zero n) = if Q then w n else 0) :
    (gradedPre v w n).comp (Ext.mk₀ f) (add_zero n) = if Q then gradedPre v w n else 0 := by
  simp only [gradedPre, Ext.comp_assoc_of_third_deg_zero, h]
  split_ifs <;> simp

/-- What fixes and kills the images of pure tensors by parity does so to all classes. -/
theorem comp_mk₀_eq_ite_of_tmul {k : Type*} [Field k] [Linear k C] {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    (e : V₁ ⊗[k] V₂ ≃ₗ[k] ∀ n, Ext.{w} O M n) {π : M ⟶ M} {Q : ℕ → Prop} [DecidablePred Q]
    (h : ∀ a b p, (e (a ⊗ₜ b) p).comp (Ext.mk₀ π) (add_zero p) =
      if Q p then e (a ⊗ₜ b) p else 0) (p : ℕ) (z : Ext.{w} O M p) :
    z.comp (Ext.mk₀ π) (add_zero p) = if Q p then z else 0 := by
  suffices H : ∀ t p, (e t p).comp (Ext.mk₀ π) (add_zero p) = if Q p then e t p else 0 by
    simpa using H (e.symm (Pi.single p z)) p
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    intro p
    rw [map_add, Pi.add_apply, Ext.add_comp, ha, hb]
    split_ifs <;> simp
  | tmul a b => exact h a b

end Abstract

section Products

universe t w v₁ v₂ v₃ u₁ u₂ u₃

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w} C₁] [EnoughInjectives C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂]
  [Linear k C₂] [HasExt.{w} C₂] [EnoughInjectives C₂]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [Linear k D] [HasExt.{w} D]
  (E : C₁ ⥤ C₂ ⥤ D) [∀ X, (E.obj X).Additive] [∀ X, (E.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (E.obj X)] [∀ X, PreservesFiniteColimits (E.obj X)]
  [∀ Y, (E.flip.obj Y).Additive] [∀ Y, (E.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (E.flip.obj Y)] [∀ Y, PreservesFiniteColimits (E.flip.obj Y)]

/-- Some endomorphism of a product fixes the products of classes in odd degrees and kills those in
even degrees. -/
theorem exists_odd_endomorphism_products {O₁ A : C₁} {O₂ B : C₂} {πA : A ⟶ A} {πB : B ⟶ B}
    (hπA : ∀ (p : ℕ) (a : Ext.{w} O₁ A p),
      a.comp (Ext.mk₀ πA) (add_zero p) = if Odd p then a else 0)
    (hπB : ∀ (q : ℕ) (b : Ext.{w} O₂ B q),
      b.comp (Ext.mk₀ πB) (add_zero q) = if Odd q then b else 0) :
    ∃ π : (E.obj A).obj B ⟶ (E.obj A).obj B,
      ∀ (a : ∀ n, Ext.{w} O₁ A n) (b : ∀ n, Ext.{w} O₂ B n) (n : ℕ),
        (productClasses k E O₁ A O₂ B a b n).comp (Ext.mk₀ π) (add_zero n) =
          if Odd n then productClasses k E O₁ A O₂ B a b n else 0 := by
  refine ⟨(E.map πA).app B ≫ (E.obj A).map (𝟙 B - πB) +
    (E.map (𝟙 A - πA)).app B ≫ (E.obj A).map πB, fun a b n => ?_⟩
  have hB' : ∀ q, (b q).comp (Ext.mk₀ (𝟙 B - πB)) (add_zero q) =
      if Odd q then 0 else b q := fun q => by
    rw [sub_eq_add_neg, Ext.mk₀_add, Ext.comp_add, Ext.comp_mk₀_id, Ext.mk₀_neg, Ext.comp_neg,
      hπB]
    split_ifs <;> simp
  have hA' : ∀ p, (a p).comp (Ext.mk₀ (𝟙 A - πA)) (add_zero p) =
      if Odd p then 0 else a p := fun p => by
    rw [sub_eq_add_neg, Ext.mk₀_add, Ext.comp_add, Ext.comp_mk₀_id, Ext.mk₀_neg, Ext.comp_neg,
      hπA]
    split_ifs <;> simp
  have key : ∀ x : ℕ × ℕ, ∀ h : x.1 + x.2 = n,
      (ExtExternal.pairing (k := k) E h (a x.1) (b x.2)).comp
        (Ext.mk₀ ((E.map πA).app B ≫ (E.obj A).map (𝟙 B - πB) +
          (E.map (𝟙 A - πA)).app B ≫ (E.obj A).map πB)) (add_zero n) =
      if Odd n then ExtExternal.pairing (k := k) E h (a x.1) (b x.2) else 0 := fun x h => by
    rw [Ext.mk₀_add, Ext.comp_add, pairing_comp_mk₀_map, pairing_comp_mk₀_map, hπA, hπB, hA',
      hB']
    have hn : Odd n ↔ (Odd x.1 ↔ ¬ Odd x.2) := by
      rw [← h, Nat.odd_add, Nat.not_odd_iff_even]
    by_cases hp : Odd x.1 <;> by_cases hq : Odd x.2 <;> simp [hp, hq, hn]
  simp only [productClasses, LinearMap.mk₂_apply, gradedComp_eq, finset_sum_comp]
  split_ifs with hn
  · refine Finset.sum_congr rfl fun x hx => ?_
    have h := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    simp only [compIn, dif_pos h]
    exact (key x h).trans (if_pos hn)
  · refine Finset.sum_eq_zero fun x hx => ?_
    have h := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    simp only [compIn, dif_pos h]
    exact (key x h).trans (if_neg hn)

end Products

section Satake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (hG : HopfAlgebra.IsReductive k H) (ρ : MatrixRealisation k H)
  {B : HopfAlgebra.BorelTorus k H Λ}

include hG

/-- **The projection to the odd degrees of a member.** -/
theorem exists_odd_endomorphism_satake {N : ℕ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : ρ.IsSatakeModule B N M) :
    ∃ π : M ⟶ M, ∀ (p : ℕ) (a : Ext (structureModule (ρ.latticeAmbient N k)) M p),
      a.comp (Ext.mk₀ π) (add_zero p) = if Odd p then a else 0 := by
  have := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  obtain ⟨Y, i, q, hiq, hsum, hY⟩ := exists_parity_splitting_level B ρ hG hM
  have hSY : ∀ e, ρ.IsSatakeModule B N (Y e) := fun e =>
    have : IsSplitMono (i e) := IsSplitMono.mk' ⟨q e, hiq e⟩
    isSatakeModule_of_mono hM (i e)
      (isQuasicoherentDModule_of_retract ⟨i e, q e, hiq e⟩ hM.1.isQuasicoherent)
  exact exists_odd_endomorphism_of_sum (ρ.latticeAmbient N k) Y i q
    ((Fin.sum_univ_two fun e : ZMod 2 => q e ≫ i e).trans hsum) id fun e d hd =>
      subsingleton_pointPushforward_of_isParityModule hG B ρ (hSY e) (hY e) hd

end Satake

end SatakePackage.LanglandsSatake

end
