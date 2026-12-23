import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Sums of injective modules over a noetherian ring

Over a noetherian ring a direct sum of injective modules is injective, and a module is finitely
generated if each map from it to a countable sum of injective modules meets finitely many summands.

## Main results

* `Module.Injective.dfinsupp`
* `Module.finite_of_forall_dfinsupp`
-/

universe v u

namespace Module

open CategoryTheory

variable {R : Type u} [Ring R] [IsNoetherianRing R] [Small.{v} R]

/-- **Sums of injective modules** over a noetherian ring are injective. -/
theorem Injective.dfinsupp {ι : Type v} {Q : ι → Type v} [∀ i, AddCommGroup (Q i)]
    [∀ i, Module R (Q i)] (h : ∀ i, Module.Injective R (Q i)) :
    Module.Injective R (Π₀ i, Q i) := by
  classical
  refine Baer.injective fun I g => ?_
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  choose e he using fun i => Baer.of_injective (h i) I (DFinsupp.lapply i ∘ₗ g)
  have hsI : ∀ x ∈ s, x ∈ I := fun x hx => hs ▸ Submodule.subset_span hx
  let T : Finset ι := s.attach.biUnion fun x => (g ⟨x.1, hsI _ x.2⟩).support
  have hT : ∀ x : I, ∀ i ∉ T, g x i = 0 := by
    rintro ⟨x, hx⟩ i hi
    have key : ∀ y (hy : y ∈ Submodule.span R (s : Set R)) (hy' : y ∈ I), g ⟨y, hy'⟩ i = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        intro hy'
        by_contra hne
        exact hi (Finset.mem_biUnion.2 ⟨⟨y, hy⟩, Finset.mem_attach _ _,
          DFinsupp.mem_support_iff.2 hne⟩)
      | zero =>
        intro hy'
        have : (⟨0, hy'⟩ : I) = 0 := rfl
        rw [this, map_zero]; rfl
      | add a b ha hb iha ihb =>
        intro hy'
        have : (⟨a + b, hy'⟩ : I) = ⟨a, hs ▸ ha⟩ + ⟨b, hs ▸ hb⟩ := rfl
        rw [this, map_add, DFinsupp.add_apply, iha, ihb, add_zero]
      | smul r a ha iha =>
        intro hy'
        have : (⟨r • a, hy'⟩ : I) = r • ⟨a, hs ▸ ha⟩ := rfl
        rw [this, map_smul, DFinsupp.smul_apply, iha, smul_zero]
    exact key x (hs ▸ hx) hx
  refine ⟨∑ i ∈ T, DFinsupp.lsingle i ∘ₗ e i, fun x hx => DFinsupp.ext fun j => ?_⟩
  rw [LinearMap.sum_apply, DFinsupp.finsetSum_apply]
  by_cases hj : j ∈ T
  · rw [Finset.sum_eq_single j]
    · simpa using he j x hx
    · intro i _ hij
      simp [DFinsupp.single_eq_of_ne hij.symm]
    · exact fun h => (h hj).elim
  · rw [hT ⟨x, hx⟩ j hj]
    refine Finset.sum_eq_zero fun i hi => ?_
    have : i ≠ j := fun h => hj (h ▸ hi)
    simp [DFinsupp.single_eq_of_ne this.symm]

/-- **A module over a noetherian ring is finitely generated** if each map from it to a countable sum
of injective modules meets finitely many summands. -/
theorem finite_of_forall_dfinsupp (X : Type v) [AddCommGroup X] [Module R X]
    (h : ∀ I : ULift.{v} ℕ → ModuleCat.{v} R, (∀ n, Module.Injective R (I n)) →
      ∀ φ : X →ₗ[R] Π₀ n, I n, ∃ n, ∀ x, φ x n = 0) : Module.Finite R X := by
  by_contra hX
  have hne (U : {U : Submodule R X // U.FG}) : ∃ y : X, y ∉ U.1 := by
    by_contra hU
    push Not at hU
    exact hX ⟨(Submodule.eq_top_iff'.2 hU) ▸ U.2⟩
  choose y hy using hne
  let next (U : {U : Submodule R X // U.FG}) : {U : Submodule R X // U.FG} :=
    ⟨U.1 ⊔ Submodule.span R {y U}, U.2.sup (Submodule.fg_span_singleton _)⟩
  let U : ℕ → {U : Submodule R X // U.FG} := fun n => next^[n] ⟨⊥, Submodule.fg_bot⟩
  have hU (n : ℕ) : (U (n + 1)).1 = (U n).1 ⊔ Submodule.span R {y (U n)} := by
    simp only [U, Function.iterate_succ_apply']
    rfl
  have hmono : Monotone fun n => (U n).1 := monotone_nat_of_le_succ fun n => by
    rw [hU]
    exact le_sup_left
  let Q (n : ULift.{v} ℕ) : ModuleCat.{v} R := ModuleCat.of R (X ⧸ (U n.down).1)
  let I (n : ULift.{v} ℕ) : ModuleCat.{v} R := CategoryTheory.Injective.under (Q n)
  let j (n : ULift.{v} ℕ) : Q n ⟶ I n := CategoryTheory.Injective.ι (Q n)
  let φ (n : ULift.{v} ℕ) : X →ₗ[R] I n := (j n).hom ∘ₗ (U n.down).1.mkQ
  have hφ (n : ULift.{v} ℕ) (x : X) : φ n x = 0 ↔ x ∈ (U n.down).1 := by
    have hinj : Function.Injective (j n).hom :=
      (ModuleCat.mono_iff_injective _).1 (inferInstanceAs (Mono (CategoryTheory.Injective.ι _)))
    rw [← Submodule.Quotient.mk_eq_zero, ← map_eq_zero_iff (j n).hom hinj]
    rfl
  let W : Submodule R X := ⨆ n, (U n).1
  have hW (w : W) : ∃ f : Π₀ n, I n, ∀ n, f n = φ n w := by
    classical
    obtain ⟨m, hm⟩ := (Submodule.mem_iSup_of_directed _ hmono.directed_le).1 w.2
    refine ⟨DFinsupp.mk ((Finset.range m).map ⟨ULift.up, ULift.up_injective⟩)
      fun n => φ n.1 w, fun n => ?_⟩
    rw [DFinsupp.mk_apply]
    split_ifs with hn
    · rfl
    · refine ((hφ n w).2 (hmono (?_ : m ≤ n.down) hm)).symm
      by_contra hlt
      exact hn (Finset.mem_map.2 ⟨n.down, Finset.mem_range.2 (not_le.1 hlt), rfl⟩)
  choose g hg using hW
  let g' : W →ₗ[R] Π₀ n, I n :=
    { toFun := g
      map_add' := fun a b => DFinsupp.ext fun n => by
        rw [DFinsupp.add_apply, hg, hg, hg]; exact map_add _ _ _
      map_smul' := fun r a => DFinsupp.ext fun n => by
        rw [DFinsupp.smul_apply, hg, hg]; exact map_smul _ _ _ }
  have hI (n) : Module.Injective R (I n) := (injective_iff_injective_object R (I n)).2
    (inferInstanceAs (CategoryTheory.Injective (CategoryTheory.Injective.under (Q n))))
  obtain ⟨Φ, hΦ⟩ := (Injective.dfinsupp hI).out W.subtype W.injective_subtype g'
  obtain ⟨n, hn⟩ := h I hI Φ
  have hyW : y (U n.down) ∈ W := Submodule.mem_iSup_of_mem (n.down + 1) (by
    rw [hU]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  refine hy (U n.down) ((hφ n _).1 ?_)
  rw [← hn (y (U n.down))]
  exact (hg ⟨_, hyW⟩ n).symm.trans (congrArg (fun f : Π₀ n, I n => f n) (hΦ ⟨_, hyW⟩).symm)

end Module
