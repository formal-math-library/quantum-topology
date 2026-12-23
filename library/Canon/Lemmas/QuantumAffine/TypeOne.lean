import Canon.Lemmas.QuantumAffine.ModuleMonomial
import Canon.QuantumGroup.QuantumAffineRepGroup

/-!
# Submodules and quotients of type 1 modules

On a type 1 module the zero modes are diagonalisable, so submodules and quotients of
finite-dimensional type 1 modules are of type 1.
-/

open Module

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]

/-- On a type 1 module a generalised eigenvector of a zero mode is an eigenvector. -/
theorem phiMode_zero_apply_of_mem_maxGenEigenspace (h1 : IsTypeOne C q V) {i : I} {c : ℂ} {u : V}
    (hu : u ∈ (phiMode C q V 1 i 0).maxGenEigenspace c) : phiMode C q V 1 i 0 u = c • u := by
  set k := phiMode C q V 1 i 0
  have hle : (⊤ : Submodule ℂ V) ≤
      k.eigenspace c ⊔ ⨆ (e) (_ : e ≠ c), k.maxGenEigenspace e := by
    rw [← h1.2]
    refine iSup_le fun y v hv => ?_
    have hev : v ∈ k.eigenspace ((qPow C q i : ℂ) ^ y i) := End.mem_eigenspace_iff.mpr (by
      simpa [k, phiMode, phi_zero] using! hv i)
    rcases eq_or_ne ((qPow C q i : ℂ) ^ y i) c with h | h
    · exact Submodule.mem_sup_left (h ▸ hev)
    · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem _
        (Submodule.mem_iSup_of_mem h (End.eigenspace_le_maxGenEigenspace hev)))
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hle Submodule.mem_top : u ∈ _)
  have hb0 : b = 0 := Submodule.disjoint_def.mp (k.independent_maxGenEigenspace c) b
    ((Submodule.add_mem_iff_right _ (End.eigenspace_le_maxGenEigenspace ha)).mp hu) hb
  rw [hb0, add_zero]
  exact End.mem_eigenspace_iff.mp ha

/-- A module from which there is an injective map to a finite-dimensional type 1 module is of
type 1. -/
theorem isTypeOne_of_injective [FiniteDimensional ℂ V] {W : Type*} [AddCommGroup W] [Module ℂ W]
    [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W]
    (hq : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0)
    (f : W →ₗ[QuantumAffine C q] V) (hf : Function.Injective f) (h1 : IsTypeOne C q V) :
    IsTypeOne C q W := by
  have hc : ∀ w : W, cHalf C q 1 • w = w := fun w => hf (by rw [map_smul, h1.1])
  have : FiniteDimensional ℂ W := FiniteDimensional.of_injective (f.restrictScalars ℂ) hf
  refine ⟨hc, eq_top_iff.mpr ?_⟩
  rw [← (loopAction C q W hc hq).iSup_lSpace]
  refine iSup_le fun p w hw => ?_
  by_cases h0 : w = 0
  · rw [h0]; exact Submodule.zero_mem _
  have hmem : ∀ i, f w ∈ (phiMode C q V 1 i 0).maxGenEigenspace (p (.inl (i, 0))) := fun i => by
    obtain ⟨n, hn⟩ := (End.mem_maxGenEigenspace _ _ _).mp ((Submodule.mem_iInf _).mp hw (.inl (i, 0)))
    refine (End.mem_maxGenEigenspace _ _ _).mpr ⟨n, ?_⟩
    have key : ∀ (n : ℕ) (u : W), f ((((loopAction C q W hc hq).cartan (.inl (i, 0))) -
        p (.inl (i, 0)) • 1) ^ n • u) =
        ((phiMode C q V 1 i 0 - p (.inl (i, 0)) • 1) ^ n) (f u) := by
      intro n
      induction n with
      | zero => exact fun u => rfl
      | succ n ih =>
        intro u
        rw [pow_succ, pow_succ, Module.End.mul_apply, ← Module.End.smul_def, mul_smul, ih]
        congr 1
        simp [loopAction, phiMode, map_sub, LinearMap.map_smul_of_tower]
    rw [← key, Module.End.smul_def, hn, map_zero]
  choose z hz using fun i => exists_zpow_of_maxGenEigenspace_ne_bot h1 (i := i)
    (c := p (.inl (i, 0))) fun h => h0 (hf (by
      rw [map_zero]; exact (Submodule.mem_bot ℂ).mp (h ▸ hmem i)))
  refine Submodule.mem_iSup_of_mem z fun i => hf ?_
  rw [map_smul, LinearMap.map_smul_of_tower, ← phi_zero, Units.val_zpow_eq_zpow_val, ← hz]
  simpa [phiMode] using! phiMode_zero_apply_of_mem_maxGenEigenspace h1 (hmem i)

/-- A module onto which a type 1 module maps is of type 1. -/
theorem isTypeOne_of_surjective {W : Type*} [AddCommGroup W] [Module ℂ W]
    [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W]
    (f : V →ₗ[QuantumAffine C q] W) (hf : Function.Surjective f) (h1 : IsTypeOne C q V) :
    IsTypeOne C q W := by
  refine ⟨fun w => by obtain ⟨v, rfl⟩ := hf w; rw [← map_smul, h1.1], eq_top_iff.mpr ?_⟩
  rw [← LinearMap.range_eq_top.mpr (show Function.Surjective (f.restrictScalars ℂ) from hf),
    LinearMap.range_eq_map, ← h1.2, Submodule.map_iSup]
  refine iSup_le fun y => le_iSup_of_le y ?_
  rintro _ ⟨v, hv, rfl⟩ i
  show k C q 1 i • f v = _ • f v
  rw [← map_smul, hv i, LinearMap.map_smul_of_tower]

namespace TypeOneModule

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- A submodule of a type 1 module. -/
noncomputable def ofSubmodule (M : TypeOneModule C q) (hq : ¬ IsOfFinOrder q)
    (W : Submodule (QuantumAffine C q) M) : TypeOneModule C q where
  carrier := W
  finite := FiniteDimensional.of_injective (W.subtype.restrictScalars ℂ) W.subtype_injective
  typeOne := isTypeOne_of_injective (qPow_sub_inv_ne_zero hq) W.subtype W.subtype_injective
    M.typeOne

/-- A quotient of a type 1 module. -/
noncomputable def ofQuotient (M : TypeOneModule C q) (W : Submodule (QuantumAffine C q) M) :
    TypeOneModule C q where
  carrier := M ⧸ W
  finite := Module.Finite.of_surjective (W.mkQ.restrictScalars ℂ) W.mkQ_surjective
  typeOne := isTypeOne_of_surjective W.mkQ W.mkQ_surjective M.typeOne

end TypeOneModule

end QuantumGroup.QuantumAffine
