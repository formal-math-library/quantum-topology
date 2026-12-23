import Canon.Topology.Sheaves.Constructible
import Mathlib.Topology.Sheaves.Skyscraper
import Mathlib.Topology.Instances.Real.Lemmas


universe u

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf
open ZeroObject

namespace NT.Witnesses.Topology.Sheaves.Constructible

variable {R : Type u} [Ring R] {X : TopCat.{u}}

theorem isFine_of_subsingleton_sections (F : TopCat.Sheaf (ModuleCat.{u} R) X)
    (hF : ∀ V : Opens X, Subsingleton (F.presheaf.obj (op V))) : IsFine F := by
  intro ι U _ _ V s
  refine ⟨fun _ ↦ 0, fun _ _ _ _ ↦ map_zero _, fun y hy ↦
    ⟨V, le_rfl, hy, ∅, fun _ _ ↦ map_zero _, Subsingleton.elim _ _⟩⟩

theorem isFine_zero : IsFine (0 : TopCat.Sheaf (ModuleCat.{u} R) X) := by
  refine isFine_of_subsingleton_sections _ fun V ↦ ModuleCat.subsingleton_of_isZero ?_
  have h : IsZero ((TopCat.Sheaf.forget (ModuleCat.{u} R) X).obj 0) :=
    Functor.map_isZero _ (isZero_zero _)
  exact Functor.map_isZero ((evaluation _ _).obj (op V)) h

theorem isFine_skyscraperSheaf [T1Space X] (p : X) [∀ U : Opens X, Decidable (p ∈ U)]
    (M : ModuleCat.{u} R) : IsFine (skyscraperSheaf p M) := by
  classical
  intro ι U hU _ V s
  obtain ⟨α₀, hα₀⟩ : ∃ α, p ∈ U α := Opens.mem_iSup.1 (by rw [hU]; trivial)
  refine ⟨fun α ↦ if α = α₀ then s else 0, fun α y hy hyU ↦ ?_,
    fun z hz ↦ ⟨V, le_rfl, hz, {α₀}, fun α hα ↦ ?_, ?_⟩⟩
  · by_cases hα : α = α₀
    · subst hα
      have hsp : ¬ p ⤳ y := fun h ↦ hyU (by rw [← h.eq]; exact hα₀)
      have : Subsingleton ((skyscraperSheaf p M).presheaf.stalk y) :=
        ModuleCat.subsingleton_of_isZero
          (skyscraperPresheafStalkOfNotSpecializesIsTerminal p M hsp).isZero
      exact Subsingleton.elim _ _
    · simp only [if_neg hα, map_zero]
  · have hne : α ≠ α₀ := fun h ↦ hα (h ▸ Finset.mem_singleton_self _)
    simp only [if_neg hne, map_zero]
  · simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, ModuleCat.hom_id,
      LinearMap.id_coe, id_eq, Finset.sum_ite_eq', Finset.mem_singleton, ↓reduceIte]

noncomputable instance decidableMemZero (U : Opens (TopCat.of ℝ)) :
    Decidable ((0 : ℝ) ∈ U) :=
  Classical.dec _

noncomputable def skyscraperZero : TopCat.Sheaf (ModuleCat.{0} ℤ) (TopCat.of ℝ) :=
  skyscraperSheaf (X := TopCat.of ℝ) (0 : ℝ) (ModuleCat.of ℤ ℤ)

noncomputable def skyscraperZeroComplex :
    CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℤ) (TopCat.of ℝ)) ℤ :=
  (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj skyscraperZero

theorem isFine_skyscraperZeroComplex_X (n : ℤ) : IsFine (skyscraperZeroComplex.X n) := by
  change IsFine (if n = 0 then skyscraperZero else 0)
  split_ifs
  · exact isFine_skyscraperSheaf _ _
  · exact isFine_zero

noncomputable def skyFineRes : FineResolution skyscraperZeroComplex where
  T := skyscraperZeroComplex
  ι := 𝟙 _
  isFine := isFine_skyscraperZeroComplex_X

theorem skyscraperZero_not_isZero : ¬ IsZero skyscraperZero := by
  intro h
  have h' := Functor.map_isZero ((evaluation _ _).obj (op (⊤ : Opens (TopCat.of ℝ))))
    (Functor.map_isZero (TopCat.Sheaf.forget (ModuleCat.{0} ℤ) (TopCat.of ℝ)) h)
  have hs : Subsingleton (ModuleCat.of ℤ ℤ) := by
    have e : (skyscraperZero.presheaf.obj (op ⊤)) = ModuleCat.of ℤ ℤ :=
      if_pos (show (0 : ℝ) ∈ (⊤ : Opens (TopCat.of ℝ)) from trivial)
    exact e ▸ ModuleCat.subsingleton_of_isZero h'
  exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)

end NT.Witnesses.Topology.Sheaves.Constructible
