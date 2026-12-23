/-
The simple highest weight modules of the quantum group of `gl_N` as quotients of Verma modules.
-/
import Canon.Lemmas.Hopf.IrreducibleSimple
import Canon.Lemmas.QuantumInvariant.GeneralLinear.SimpleModule

/-!
# The simple highest weight modules of `U_q(gl_N)`

Let `q` be no root of unity and `l` a family of integers.  The simple module of `U_q(gl_N)` of
highest weight `l` is the simple quotient of the Verma module of `l`.  Hence it is unique up to
isomorphism, and it exists exactly when `l` weakly decreases.

## Main results

* `QuantumGroup.isGlHighestWeightModule_iff`: the simple quotient of the Verma module.
* `QuantumGroup.IsGlHighestWeightModule.nonempty_iso`: uniqueness.
* `QuantumGroup.exists_isGlHighestWeightModule_iff`: existence.
-/

namespace QuantumGroup

open QuantumSchurWeyl

variable {k : Type*} [Field k] {q : kˣ} {N : ℕ} {l : Fin N → ℤ}
  {L L' : Hopf.FDRep k (Uq k q (glLattice N))}

/-- **The simple quotient of the Verma module.**  For `q` no root of unity a finite-dimensional
representation of `U_q(gl_N)` is the simple highest weight module of highest weight `l` exactly when
it is isomorphic to the Verma module of `l` modulo its greatest proper submodule. -/
theorem isGlHighestWeightModule_iff (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) :
    IsGlHighestWeightModule q l L ↔
      Nonempty (RepModule L.ρ ≃ₗ[Uq k q (glLattice N)]
        SimpleModule q (glLattice N) (glWeight l)) := by
  have hsep := Uq.serreDatum_wt_ne_one (k := k) (fun m hm => hq m (Nat.pos_of_ne_zero hm))
    (glLattice_separates N)
  constructor
  · rintro ⟨hirr, v, hv, hE, hK⟩
    have : IsSimpleModule (Uq k q (glLattice N)) (RepModule L.ρ) :=
      (Hopf.isIrreducibleRep_iff_isSimpleModule L.ρ).1 hirr
    exact nonempty_equiv_simpleModule hsep (v := RepModule.of L.ρ v)
      (isHighestWeightVector_glWeight hv hE fun j => by
        rw [Units.val_zpow_eq_zpow_val]
        exact hK j)
  · rintro ⟨e⟩
    have : IsSimpleModule (Uq k q (glLattice N)) (SimpleModule q (glLattice N) (glWeight l)) :=
      isSimpleModule_simpleModule hsep
    have hs : IsSimpleModule (Uq k q (glLattice N)) (RepModule L.ρ) := IsSimpleModule.congr e
    refine ⟨(Hopf.isIrreducibleRep_iff_isSimpleModule L.ρ).2 hs,
      e.symm (simpleVac q (glLattice N) (glWeight l)), ?_, fun i => ?_, fun j => ?_⟩
    · exact (map_ne_zero_iff _ e.symm.injective).2 (simpleVac_ne_zero q (glLattice N) (glWeight l))
    · refine (e.symm.map_smul _ _).symm.trans ?_
      rw [E_smul_simpleVac, map_zero]
      rfl
    · refine (e.symm.map_smul _ _).symm.trans ?_
      rw [K_smul_simpleVac, glWeight_single, Units.val_zpow_eq_zpow_val]
      exact (e.symm.restrictScalars k).map_smul _ _

/-- **Uniqueness.**  For `q` no root of unity the highest weight determines the module. -/
theorem IsGlHighestWeightModule.nonempty_iso (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1)
    (h : IsGlHighestWeightModule q l L) (h' : IsGlHighestWeightModule q l L') :
    Nonempty (L ≅ L') := by
  obtain ⟨e⟩ := (isGlHighestWeightModule_iff hq).1 h
  obtain ⟨e'⟩ := (isGlHighestWeightModule_iff hq).1 h'
  exact ⟨Hopf.FDRep.isoOfLinearEquiv ((e.trans e'.symm).restrictScalars k) fun a =>
    LinearMap.ext fun x => (e.trans e'.symm).map_smul a x⟩

/-- **Existence.**  For `q` no root of unity a family of integers is the highest weight of a simple
module exactly when it weakly decreases. -/
theorem exists_isGlHighestWeightModule_iff (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) :
    (∃ L, IsGlHighestWeightModule q l L) ↔ Antitone l := by
  refine ⟨fun ⟨L, _, v, hv, hE, hK⟩ => ?_, fun h => ?_⟩
  · have : FiniteDimensional k (RepModule L.ρ) := L.finite
    have h := antitone_of_isHighestWeightVector hq (v := RepModule.of L.ρ v)
      (isHighestWeightVector_glWeight hv hE fun j => by
        rw [Units.val_zpow_eq_zpow_val]
        exact hK j)
    cases N with
    | zero => exact fun a => a.elim0
    | succ N => exact Fin.antitone_iff_succ_le.2 h
  · obtain ⟨d, ρ, hρ⟩ := QuantumInvariant.exists_isGlHighestWeightModule hq (l := l)
      fun i => sub_nonneg.2 (h (Fin.le_def.2 (Nat.le_succ i)))
    exact ⟨_, hρ⟩

end QuantumGroup
