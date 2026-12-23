import Canon.Lemmas.RootDatum.HighestWeight.Semisimple
import Canon.Lemmas.Lie.ReductiveDecomposition
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Complete reducibility of weighted representations

Every stable subspace of a finite-dimensional weighted representation of a reduced based root
datum has a stable complement. Weyl's theorem for the Lie algebra of the operators gives a
projection that commutes with them, and its weight-preserving part commutes with them as well.

## Main results

* `RootPairing.Base.WeightRep.exists_isCompl_isStable`: complete reducibility.
-/

noncomputable section

open Function

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RootPairing.Base.WeightRep

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {k : Type*} [Field k] {b : P.Base} {V : Type*} [AddCommGroup V] [Module k V]
  (ρ : WeightRep k b V)

open Classical in
/-- The weight spaces form an internal direct sum. -/
theorem isInternal_wt : DirectSum.IsInternal ρ.wt :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ρ.iSupIndep_wt ρ.iSup_wt

open Classical in
/-- A vector as the family of its components. -/
def decomposeWt : V ≃ₗ[k] DirectSum X fun ν => ρ.wt ν :=
  (LinearEquiv.ofBijective (DirectSum.coeLinearMap ρ.wt) ρ.isInternal_wt :
    (DirectSum X fun ν => ρ.wt ν) ≃ₗ[k] V).symm

open Classical in
/-- The family of components of a weight vector. -/
theorem decomposeWt_of_mem {ν : X} {x : V} (hx : x ∈ ρ.wt ν) :
    ρ.decomposeWt x = DirectSum.lof k X (fun ν => ρ.wt ν) ν ⟨x, hx⟩ := by
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  exact (DirectSum.coeLinearMap_of ρ.wt ν ⟨x, hx⟩).symm

open Classical in
/-- The component of weight `μ`. -/
def component (μ : X) : Module.End k V :=
  (ρ.wt μ).subtype ∘ₗ DirectSum.component k X (fun ν => ρ.wt ν) μ ∘ₗ
    ρ.decomposeWt.toLinearMap

/-- A component is a weight vector. -/
theorem component_mem (μ : X) (x : V) : ρ.component μ x ∈ ρ.wt μ := Submodule.coe_mem _

open Classical in
/-- The components of a weight vector. -/
theorem component_apply_of_mem (μ : X) {ν : X} {x : V} (hx : x ∈ ρ.wt ν) :
    ρ.component μ x = if ν = μ then x else 0 := by
  simp only [component, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ρ.decomposeWt_of_mem hx, DirectSum.component.of]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- The components of a vector of a stable subspace are in it. -/
theorem component_mem_of_isStable {S : Submodule k V} (hS : ρ.IsStable S) (μ : X) {x : V}
    (hx : x ∈ S) : ρ.component μ x ∈ S := by
  have hle : (⨆ ν, S ⊓ ρ.wt ν) ≤ S.comap (ρ.component μ) := iSup_le fun ν y hy => by
    classical
    rw [Submodule.mem_comap, ρ.component_apply_of_mem μ hy.2]
    split_ifs
    · exact hy.1
    · exact S.zero_mem
  exact hle (hS.le_iSup hx)

variable [CharZero k] [Fintype ι] [P.IsReduced]

/-- **Complete reducibility**: a stable subspace has a stable complement. -/
theorem exists_isCompl_isStable [FiniteDimensional k V] {W : Submodule k V}
    (hW : ρ.IsStable W) : ∃ W' : Submodule k V, ρ.IsStable W' ∧ IsCompl W W' := by
  classical
  have : Module.Finite k ρ.lieAlgebra :=
    inferInstanceAs (Module.Finite k ρ.lieAlgebra.toSubmodule)
  have := ρ.hasTrivialRadical_lieAlgebra
  let W₀ : LieSubmodule k ρ.lieAlgebra V :=
    { W with
      lie_mem := fun {x m} hm => by
        obtain ⟨x, hx⟩ := x
        show x m ∈ W
        induction hx using LieSubalgebra.lieSpan_induction generalizing m with
        | mem y hy =>
          rcases hy with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · exact hW.e_mem i m hm
          · exact hW.f_mem i m hm
        | zero => exact W.zero_mem
        | add y z _ _ hy hz => exact W.add_mem (hy hm) (hz hm)
        | smul c y _ hy => exact W.smul_mem c (hy hm)
        | lie y z _ _ hy hz =>
          rw [Ring.lie_def, LinearMap.sub_apply]
          exact W.sub_mem (hy (hz hm)) (hz (hy hm)) }
  obtain ⟨W₁, hW₁⟩ := LieAlgebra.IsKilling.exists_isCompl_lieSubmodule k ρ.lieAlgebra W₀
  have hc : IsCompl W W₁.toSubmodule := (LieSubmodule.isCompl_toSubmodule (N := W₀)).2 hW₁
  set p : Module.End k V := W.subtype ∘ₗ W.projectionOnto _ hc with hp
  have hpW : ∀ x, p x ∈ W := fun x => Submodule.coe_mem _
  have hpid : ∀ x ∈ W, p x = x := fun x hx => by
    rw [hp, LinearMap.comp_apply]
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hc ⟨x, hx⟩)
  have hcomm : ∀ g : Module.End k V, g ∈ ρ.lieAlgebra → ∀ x, p (g x) = g (p x) := by
    intro g hg x
    obtain ⟨a, ha, c, hc', rfl⟩ := Submodule.mem_sup.1
      (hc.sup_eq_top ▸ Submodule.mem_top : x ∈ W ⊔ W₁.toSubmodule)
    have hc0 : ∀ y ∈ W₁.toSubmodule, p y = 0 := fun y hy => by
      rw [hp, LinearMap.comp_apply, Submodule.projectionOnto_apply_of_mem_right hc hy, map_zero]
    have hga : g a ∈ W := W₀.lie_mem (x := ⟨g, hg⟩) ha
    have hgc : g c ∈ W₁.toSubmodule := W₁.lie_mem (x := ⟨g, hg⟩) hc'
    simp [map_add, hpid a ha, hpid _ hga, hc0 c hc', hc0 _ hgc]
  set p₀ : Module.End k V := DirectSum.toModule k X V (fun μ =>
      ρ.component μ ∘ₗ p ∘ₗ (ρ.wt μ).subtype) ∘ₗ
    ρ.decomposeWt.toLinearMap with hp₀
  have hp₀apply : ∀ μ, ∀ x ∈ ρ.wt μ, p₀ x = ρ.component μ (p x) := by
    intro μ x hx
    rw [hp₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ρ.decomposeWt_of_mem hx,
      DirectSum.toModule_lof]
    rfl
  have hp₀mem : ∀ x, p₀ x ∈ W := by
    intro x
    have hle : (⨆ μ, ρ.wt μ) ≤ W.comap p₀ := iSup_le fun μ y hy => by
      rw [Submodule.mem_comap, hp₀apply μ y hy]
      exact ρ.component_mem_of_isStable hW μ (hpW y)
    exact hle (ρ.iSup_wt ▸ Submodule.mem_top)
  have hp₀id : ∀ x ∈ W, p₀ x = x := by
    intro x hx
    have hle : (⨆ μ, W ⊓ ρ.wt μ) ≤ LinearMap.eqLocus p₀ LinearMap.id :=
      iSup_le fun μ y hy => by
        show p₀ y = y
        rw [hp₀apply μ y hy.2, hpid y hy.1, ρ.component_apply_of_mem μ hy.2, if_pos rfl]
    exact hle (hW.le_iSup hx)
  have hshift : ∀ (g : Module.End k V) (d : X), g ∈ ρ.lieAlgebra → g ∈ ρ.shift d →
      p₀ * g = g * p₀ := by
    intro g d hg hd
    refine ρ.hom_ext fun μ x hx => ?_
    rw [Module.End.mul_apply, Module.End.mul_apply, hp₀apply _ _ (hd μ x hx), hp₀apply μ x hx,
      hcomm g hg x]
    suffices ρ.component (μ + d) ∘ₗ g = g ∘ₗ ρ.component μ from LinearMap.congr_fun this (p x)
    refine ρ.hom_ext fun ν y hy => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ρ.component_apply_of_mem _ (hd ν y hy),
      ρ.component_apply_of_mem _ hy]
    by_cases h : ν = μ <;> simp [h]
  refine ⟨LinearMap.ker p₀, ⟨fun x hx => ?_, fun i x hx => ?_, fun i x hx => ?_⟩, ?_⟩
  · have hcomp : ∀ μ, ρ.component μ x ∈ LinearMap.ker p₀ := fun μ => by
      suffices p₀ ∘ₗ ρ.component μ = ρ.component μ ∘ₗ p₀ by
        rw [LinearMap.mem_ker]
        refine (LinearMap.congr_fun this x).trans ?_
        rw [LinearMap.comp_apply, LinearMap.mem_ker.1 hx, map_zero]
      refine ρ.hom_ext fun ν y hy => ?_
      show p₀ (ρ.component μ y) = ρ.component μ (p₀ y)
      rw [ρ.component_apply_of_mem μ hy, hp₀apply ν y hy,
        ρ.component_apply_of_mem μ (ρ.component_mem ν (p y))]
      split_ifs with h
      · rw [hp₀apply ν y hy]
      · rw [map_zero]
    obtain ⟨g, hg, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1
      (ρ.iSup_wt ▸ Submodule.mem_top : x ∈ ⨆ μ, ρ.wt μ)
    have hgc : ∀ μ, g μ = ρ.component μ x := fun μ => by
      rw [← hsum, Finsupp.sum, map_sum,
        Finset.sum_congr rfl fun ν _ => ρ.component_apply_of_mem μ (hg ν), Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · exact Finsupp.notMem_support_iff.1 h
    rw [← hsum]
    exact Submodule.sum_mem _ fun μ _ =>
      Submodule.mem_iSup_of_mem μ ⟨hgc μ ▸ hcomp μ, hg μ⟩
  · rw [LinearMap.mem_ker] at hx ⊢
    have h := LinearMap.congr_fun (hshift _ _ (ρ.e_mem_lieAlgebra i) (ρ.e_mem_shift i)) x
    rw [Module.End.mul_apply, Module.End.mul_apply] at h
    rw [h, hx, map_zero]
  · rw [LinearMap.mem_ker] at hx ⊢
    have h := LinearMap.congr_fun (hshift _ _ (ρ.f_mem_lieAlgebra i) (ρ.f_mem_shift i)) x
    rw [Module.End.mul_apply, Module.End.mul_apply] at h
    rw [h, hx, map_zero]
  · have h := LinearMap.isCompl_of_proj (f := p₀.codRestrict W hp₀mem)
      (fun w => Subtype.ext (hp₀id w w.2))
    rwa [LinearMap.ker_codRestrict] at h

end RootPairing.Base.WeightRep
