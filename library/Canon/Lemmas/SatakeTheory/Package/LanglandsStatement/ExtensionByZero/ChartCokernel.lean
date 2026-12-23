import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.LocalizingCokernel
import Canon.Lemmas.ClassicalLanglands.DModule.Exact
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.ChartCover
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.OperatorRing

/-!
# Modules over the operators of a chart as sheaves

Over an affine open of a smooth scheme with Noetherian ring of differential operators every
finitely generated module is the module of sections of a chart module: the cokernel of the map of
free sheaves on the open given by a presentation.

## Main results

* `LanglandsStatement.exists_isChartModule_iso`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands SheafOfModules

noncomputable section

namespace SatakePackage.LanglandsStatement

open _root_.LanglandsStatement

/-- The cokernel of a map of free modules given by a presentation is the module presented. -/
theorem nonempty_linearEquiv_of_presentation {A : Type*} [Ring A] {F₁ F₂ F₃ P : Type*}
    [AddCommGroup F₁] [Module A F₁] [AddCommGroup F₂] [Module A F₂] [AddCommGroup F₃] [Module A F₃]
    [AddCommGroup P] [Module A P] {m n : ℕ} {v₁ : Fin m → F₁} {v₂ : Fin n → F₂} {φ : F₁ →ₗ[A] F₂}
    {π : F₂ →ₗ[A] F₃} (hex : Function.Exact φ π) (hπ : Function.Surjective π)
    (h₁ : Function.Surjective (Fintype.linearCombination A v₁))
    (h₂ : Function.Bijective (Fintype.linearCombination A v₂)) {b : (Fin n → A) →ₗ[A] P}
    (hb : Function.Surjective b) {a : Fin m → Fin n → A}
    (ha : Submodule.span A (Set.range a) = LinearMap.ker b)
    (hφ : ∀ j, φ (v₁ j) = Fintype.linearCombination A v₂ (a j)) : Nonempty (F₃ ≃ₗ[A] P) := by
  let e := Fintype.linearCombination A v₂
  have hker : LinearMap.ker b = LinearMap.ker (π.comp e) := by
    refine le_antisymm ?_ fun c hc => ?_
    · rw [← ha, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact (congrArg π (hφ j).symm).trans ((hex _).2 ⟨_, rfl⟩)
    · obtain ⟨y, hy⟩ := (hex _).1 hc
      obtain ⟨d, rfl⟩ := h₁ y
      have hc' : c = ∑ j, d j • a j := h₂.1 (hy.symm.trans (by
        rw [Fintype.linearCombination_apply, map_sum, map_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul, hφ]))
      rw [← ha, hc']
      exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hq : Function.Surjective (π.comp e) := hπ.comp h₂.2
  exact ⟨(LinearMap.quotKerEquivOfSurjective (π.comp e) hq).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hker.symm ≪≫ₗ LinearMap.quotKerEquivOfSurjective b hb⟩

/-- A finitely generated module over a Noetherian ring has a finite presentation. -/
theorem exists_finite_presentation {A : Type*} [Ring A] [IsNoetherianRing A] (P : Type*)
    [AddCommGroup P] [Module A P] [Module.Finite A P] :
    ∃ (m n : ℕ) (b : (Fin n → A) →ₗ[A] P) (a : Fin m → Fin n → A), Function.Surjective b ∧
      Submodule.span A (Set.range a) = LinearMap.ker b := by
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin' A P
  obtain ⟨m, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    ((isNoetherian_of_isNoetherianRing_of_finite A (Fin n → A)).noetherian (LinearMap.ker b))
  exact ⟨m, n, b, a, hb, ha⟩

attribute [local instance] sectionsAlgebra ClassicalLanglands.opRing Abelian.hasFiniteBiproducts

attribute [local instance low] SubmonoidClass.instPow OneMemClass.one ZeroMemClass.zero
  AddSubgroupClass.sub

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} (U : X.left.Opens)

/-- A finite sum of copies of the free sheaf on the open. -/
abbrev freeSum (m : ℕ) : SheafOfModules.{u} (differentialOperatorSheaf X) :=
  ⨁ fun _ : Fin m => freeOn (differentialOperatorSheaf X) U

/-- The universal section of a summand. -/
def freeSumSection {m : ℕ} (i : Fin m) : sectionsModule X (freeSum U m) U :=
  sectionsMapLinear (biproduct.ι (fun _ : Fin m => freeOn (differentialOperatorSheaf X) U) i) U
    (freeOnSection _ U)

omit [CharZero k] in
/-- The sections of a finite sum of free sheaves are free on the universal sections. -/
theorem bijective_linearCombination_freeSumSection (m : ℕ) :
    Function.Bijective
      (Fintype.linearCombination (differentialOperatorsOn X U) (freeSumSection U (m := m))) := by
  refine ⟨fun c c' h => funext fun j => ?_, fun y => ?_⟩
  · refine (bijective_smul_freeOnSection (R := differentialOperatorSheaf X) U).1 ?_
    have hπ : ∀ c : Fin m → differentialOperatorsOn X U,
        sectionsMapLinear (biproduct.π (fun _ : Fin m => freeOn (differentialOperatorSheaf X) U) j)
          U (Fintype.linearCombination _ (freeSumSection U) c) = c j • freeOnSection _ U := by
      intro c
      rw [Fintype.linearCombination_apply, map_sum, Finset.sum_eq_single j]
      · rw [map_smul]
        exact congrArg (c j • ·)
          congr(($(biproduct.ι_π_self
            (fun _ : Fin m => freeOn (differentialOperatorSheaf X) U) j)).val.app (op U)
              (freeOnSection _ U))
      · intro i _ hij
        rw [map_smul]
        exact (congrArg (c i • ·)
          congr(($(biproduct.ι_π_ne (fun _ : Fin m => freeOn (differentialOperatorSheaf X) U)
            hij)).val.app (op U) (freeOnSection _ U))).trans
              (smul_zero (A := sectionsModule X (freeOn (differentialOperatorSheaf X) U) U) (c i))
      · simp
    exact ((hπ c).symm.trans (congrArg _ h)).trans (hπ c')
  · have hy : ∀ i : Fin m, ∃ c : differentialOperatorsOn X U, c • freeOnSection _ U =
        sectionsMapLinear (biproduct.π (fun _ : Fin m => freeOn (differentialOperatorSheaf X) U) i)
          U y :=
      fun i => (bijective_smul_freeOnSection (R := differentialOperatorSheaf X) U).2 _
    choose c hc using hy
    refine ⟨c, ?_⟩
    rw [Fintype.linearCombination_apply]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (sectionsMapLinear_biproduct_total _ U y).symm
    exact ((sectionsMapLinear (biproduct.ι _ i) U).map_smul (c i) _).symm.trans
      (congrArg _ (hc i))

/-- A finitely generated module over the operators of an affine open is the module of sections of
a chart module. -/
theorem exists_isChartModule_linearEquiv [Smooth X.hom] (hU : IsAffineOpen U)
    [IsNoetherianRing (differentialOperatorsOn X U)] (P : Type u) [AddCommGroup P]
    [Module (differentialOperatorsOn X U) P] [Module.Finite (differentialOperatorsOn X U) P] :
    ∃ N : SheafOfModules.{u} (differentialOperatorSheaf X), IsChartModule U N ∧
      Nonempty (sectionsModule X N U ≃ₗ[differentialOperatorsOn X U] P) := by
  obtain ⟨m, n, b, a, hb, ha⟩ := exists_finite_presentation (A := differentialOperatorsOn X U) P
  let e := Fintype.linearCombination (differentialOperatorsOn X U) (freeSumSection U (m := n))
  let ψ : freeSum U m ⟶ freeSum U n := biproduct.desc fun j => sectionHom U (e (a j))
  have hψ : ∀ j, sectionsMapLinear ψ U (freeSumSection U j) = e (a j) := fun j =>
    (congrArg (fun f : freeOn _ U ⟶ freeSum U n => sectionsMapLinear f U (freeOnSection _ U))
      (biproduct.ι_desc (fun j => sectionHom U (e (a j))) j)).trans (sectionHom_app U _)
  let S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
    ShortComplex.mk ψ (cokernel.π ψ) (cokernel.condition ψ)
  have hS : (S.map (forgetAction X)).Exact := (ShortComplex.exact_cokernel ψ).map (forgetAction X)
  have : Epi (S.map (forgetAction X)).g := inferInstanceAs (Epi ((forgetAction X).map _))
  have hF : ∀ l, ((forgetAction X).obj (freeSum U l)).IsLocalizingOn U := fun l =>
    isLocalizingOn_biproduct U _ fun _ => isLocalizingOn_freeOn U hU
  obtain ⟨hex, hsurj⟩ := Scheme.Modules.IsLocalizingOn.exact_sections hU hS (hF m) (hF n) hU le_rfl
  obtain ⟨E⟩ := nonempty_linearEquiv_of_presentation (A := differentialOperatorsOn X U)
    (φ := sectionsMapLinear ψ U) (π := sectionsMapLinear (cokernel.π ψ) U) hex hsurj
    (bijective_linearCombination_freeSumSection U m).2
    (bijective_linearCombination_freeSumSection U n) hb ha hψ
  exact ⟨cokernel ψ, ⟨Scheme.Modules.IsLocalizingOn.cokernel hU hS (hF m) (hF n),
    Module.Finite.equiv E.symm⟩, ⟨E⟩⟩

end SatakePackage.LanglandsStatement
