/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ConformalBlock.Coordinates.SpecialLinear
import Canon.Lemmas.FurtherProofs.BasicBundle.Words
import Canon.Lemmas.FurtherProofs.LaszloLoops.Regular

/-!
# The vacuum module in another coordinate

A change of variable acts on the vacuum module of `sl(N)` and keeps the vacuum vector.  So the vacua
of the half-plane, in the coordinate `z - i`, are those of the curve in the coordinate of a disc.

## Main results

* `LaszloLoops.exists_vacuumModule_equiv`: the action of a change of variable.
* `LaszloLoops.mem_vacuaFibre_iff_comp_symm`: the vacua in the other coordinate.
-/

noncomputable section

open CFT FlatConnection HopfAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear
open FarTopology.ConformalBlocks LaurentSeries QuantumRep.SUn
open ClassicalLanglands.Picard (TwoChartCurve)
open scoped MatrixGroups

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloLoops

variable {N : ℕ} (hN : 2 ≤ N) (K : ℕ)

/-- **A change of variable acts on the vacuum module** and keeps the vacuum vector. -/
theorem exists_vacuumModule_equiv {σ : LaurentSeries ℂ →ₐ[ℂ] LaurentSeries ℂ}
    (hσ : ∀ M, ∀ f ∈ orderFrom ℂ M, σ f ∈ orderFrom ℂ M)
    (hσ1 : (σ (HahnSeries.single 1 1)).coeff 1 ≠ 0) :
    ∃ T : vacuumModule hN K ≃ₗ[ℂ] vacuumModule hN K,
      T (slHighestVector hN (vacuumWeight hN K)) = slHighestVector hN (vacuumWeight hN K) ∧
      ∀ f x u, T ((vacuumRep hN K).toLieHom (loop _ _ (f ⊗ₜ x)) u) =
        (vacuumRep hN K).toLieHom (loop _ _ (σ f ⊗ₜ x)) (T u) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  set v := slHighestVector hN (vacuumWeight hN K)
  have h := isIntegrableHighestWeight_slRep hN (vacuumWeight hN K)
  have hv0 : v ≠ 0 := h.2.1
  have hv (f : LaurentSeries ℂ) (hf : f ∈ orderFrom ℂ 0) (x : sl (Fin (n + 2)) ℂ) :
      (vacuumRep hN K).toLieHom (loop _ _ (f ⊗ₜ x)) v = 0 :=
    slRep_apply_eq_zero_of_weight_zero hN (vacuumWeight hN K) rfl f (mem_orderFrom.1 hf) x
  have hone : (1 : LaurentSeries ℂ) ∈ orderFrom ℂ 0 := single_mem_orderFrom 1
  obtain ⟨T, hT⟩ := exists_intertwiner_sl (ρ := vacuumRep hN K) (fun _ _ => rfl)
    (level_add_ne_zero K n) (isSmoothModule_slRep hN _) hv0 (fun f x hf => h.2.2.1 f hf x)
    (fun i j _ hij => h.2.2.2.1 i j hij) (fun i => ⟨_, h.2.2.2.2.1 i⟩) h.2.2.2.2.2 σ hσ hσ1
  have hkill (f : LaurentSeries ℂ) (hf : f ∈ orderFrom ℂ 0) (x : sl (Fin (n + 2)) ℂ) :
      (vacuumRep hN K).toLieHom (loop _ _ (f ⊗ₜ x)) (T.symm v) = 0 := by
    refine T.injective ((hT f x _).trans ?_)
    rw [T.apply_symm_apply, map_zero]
    exact hv _ (hσ 0 f hf) x
  have h1 : T.symm v ∈ Submodule.span ℂ {v} :=
    mem_span_singleton_of_highest (ρ := vacuumRep hN K) (fun _ _ => rfl) h.2.2.2.2.2 hv0
      (fun f x hf => h.2.2.1 f hf x) (fun i j _ hij => h.2.2.2.1 i j hij)
      (fun i => ⟨_, h.2.2.2.2.1 i⟩) (fun f x hf => hkill f (fun k hk => hf k hk.le) x)
      (fun i j _ _ => hkill 1 hone _) fun i => ⟨0, (hkill 1 hone _).trans (zero_smul ℂ _).symm⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
  have hc0 : c ≠ 0 := fun h0 => hv0 (T.symm.injective (by rw [← hc, h0, zero_smul, map_zero]))
  refine ⟨T.trans (LinearEquiv.smulOfNeZero ℂ _ c hc0), ?_, fun f x u => ?_⟩
  · change c • T v = v
    rw [← map_smul, hc, T.apply_symm_apply]
  · exact (congrArg (c • ·) (hT f x u)).trans (map_smul _ _ _).symm

/-- **The vacua in the other coordinate**: an isomorphism of vacuum modules which changes the
coordinate carries the vacua of the half-plane to those of the curve. -/
theorem mem_vacuaFibre_iff_comp_symm {g : ℕ} {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H]
    [AddCommGroup X] [AddCommGroup Y] {D : CellDatum ℂ H ι X Y}
    {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
    {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm} {V : D.VacuumModule hκ hκs K}
    {C : TwoChartCurve ℂ} (E : C.Disc) {σ : LaurentSeries ℂ → LaurentSeries ℂ}
    {L : C.A → LaurentSeries ℂ} (hL : ∀ a, σ (L a) = E.exp a)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hreg : ∀ c : LaurentSeries ℂ, (∃ f, IsRegularOffOrbit h f ∧
      c.IsExpansionAtZero fun s => f (Complex.I + s)) ↔ ∃ a, L (C.i₀ a) = c)
    (ψ : sl (Fin N) ℂ ≃ PointDerivation ℂ H) {G : vacuumModule hN K ≃ₗ[ℂ] V.V}
    (hG : ∀ f x u, G ((vacuumRep hN K).toLieHom (loop _ _ (f ⊗ₜ x)) u) =
      V.ρ.toLieHom (loop hκ hκs (σ f ⊗ₜ ψ x)) (G u)) (φ : Module.Dual ℂ (vacuumModule hN K)) :
    φ ∈ vacuaFibre hN K h ↔ φ ∘ₗ G.symm.toLinearMap ∈ V.vacua E := by
  have key (a : C.A₀) (x : sl (Fin N) ℂ) (u : vacuumModule hN K) :
      G.symm (V.ρ.toLieHom (loop hκ hκs (E.exp (C.i₀ a) ⊗ₜ ψ x)) (G u)) =
        (vacuumRep hN K).toLieHom (loop _ _ (L (C.i₀ a) ⊗ₜ x)) u := by
    rw [LinearEquiv.symm_apply_eq, hG, hL]
  constructor
  · intro hφ a x v
    obtain ⟨f, hf, hc⟩ := (hreg _).2 ⟨a, rfl⟩
    have h1 := (Submodule.mem_dualAnnihilator φ).1 hφ _
      (Submodule.subset_span ⟨ψ.symm x, f, _, G.symm v, hf, hc, rfl⟩)
    rwa [← key, ψ.apply_symm_apply, G.apply_symm_apply] at h1
  · intro hφ
    refine (Submodule.mem_dualAnnihilator φ).2 fun w hw => ?_
    have h1 : vacuumRelations hN K h ≤ LinearMap.ker φ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, f, c, u, hf, hc, rfl⟩
      obtain ⟨a, rfl⟩ := (hreg c).1 ⟨f, hf, hc⟩
      rw [← key]
      exact hφ a (ψ x) (G u)
    exact h1 hw

end LaszloLoops

end
