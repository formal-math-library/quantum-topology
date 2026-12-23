import Canon.Lemmas.RootDatum.HighestWeight.Representation

/-!
# Subrepresentations

A subspace that is stable under the raising and lowering operators and spanned by weight vectors
is a weighted representation.

## Main definitions

* `RootPairing.Base.WeightRep.IsStable`: such subspaces.
* `RootPairing.Base.WeightRep.restrict`: the representation on one.
-/

noncomputable section

open Function

namespace RootPairing.Base.WeightRep

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {k : Type*} [Field k] {b : P.Base} {V : Type*} [AddCommGroup V] [Module k V]
  (ρ : WeightRep k b V)

/-- A subspace stable under the operators and spanned by its weight vectors. -/
structure IsStable (S : Submodule k V) : Prop where
  le_iSup : S ≤ ⨆ μ, S ⊓ ρ.wt μ
  e_mem : ∀ i, ∀ x ∈ S, ρ.e i x ∈ S
  f_mem : ∀ i, ∀ x ∈ S, ρ.f i x ∈ S

variable {ρ} {S : Submodule k V}

/-- The representation on a stable subspace. -/
def restrict (hS : ρ.IsStable S) : WeightRep k b S where
  wt μ := (ρ.wt μ).comap S.subtype
  e i := (ρ.e i).restrict (hS.e_mem i)
  f i := (ρ.f i).restrict (hS.f_mem i)
  iSupIndep_wt μ := by
    rw [Submodule.disjoint_def]
    intro x hx hx'
    refine Subtype.ext ((Submodule.disjoint_def.1 (ρ.iSupIndep_wt μ)) _ hx ?_)
    have hle : (⨆ ν, ⨆ (_ : ν ≠ μ), (ρ.wt ν).comap S.subtype) ≤
        (⨆ ν, ⨆ (_ : ν ≠ μ), ρ.wt ν).comap S.subtype :=
      iSup₂_le fun ν hν => Submodule.comap_mono (le_iSup₂_of_le ν hν le_rfl)
    exact hle hx'
  iSup_wt := by
    refine Submodule.map_injective_of_injective S.subtype_injective ?_
    rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
    refine le_antisymm (iSup_le fun μ => ?_) (hS.le_iSup.trans (iSup_mono fun μ => ?_))
    · rw [Submodule.map_comap_eq, Submodule.range_subtype]; exact inf_le_left
    · rw [Submodule.map_comap_eq, Submodule.range_subtype]
  e_mem i μ x hx := ρ.e_mem i μ x hx
  f_mem i μ x hx := ρ.f_mem i μ x hx
  comm i j μ x hx := by
    refine Subtype.ext ?_
    refine (ρ.comm i j μ x hx).trans ?_
    split_ifs <;> rfl

/-- The powers of a restricted raising operator are restricted powers. -/
theorem coe_restrict_e_pow (hS : ρ.IsStable S) (i : b.support) (n : ℕ) (x : S) :
    (((restrict hS).e i ^ n) x : V) = (ρ.e i ^ n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
    rfl

/-- The powers of a restricted lowering operator are restricted powers. -/
theorem coe_restrict_f_pow (hS : ρ.IsStable S) (i : b.support) (n : ℕ) (x : S) :
    (((restrict hS).f i ^ n) x : V) = (ρ.f i ^ n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
    rfl

end RootPairing.Base.WeightRep
