import Canon.Lemmas.Supergeometry.Line.LabelPoint
import Canon.Lemmas.Supergeometry.Line.PartTwist
import Canon.Lemmas.Supergeometry.Line.PointSpinor
import Canon.Lemmas.Supergeometry.Line.PointTarget
import Canon.Lemmas.Supergeometry.TensorFrames

/-!
# The dimension of the algebra of a point

## Main definitions

* `Supermanifold.LineTwist.HasRank T n`: the algebra of a point is free with `n` even generators.

## Main results

* `Supermanifold.LineTwist.HasRank.finrank_eq`: the rank is the dimension.
* `Supermanifold.hasRank_labelTwist`: for the twist of a set of labels it is the number of labels.
* `Supermanifold.finrank_partTwist`: the twist of the empty part of the one-point manifold gives it
  zero.
-/

open TopologicalSpace Set Module
open scoped Manifold

noncomputable section

namespace Supermanifold

open ModuleSheaf LineBordism.Over

theorem one_ne_zero_functions {S : Supermanifold.{0}} (s : S.space) : (1 : S.functions ⊤) ≠ 0 :=
  fun h => one_ne_zero ((map_one (S.evalAt (U := ⊤) ⟨s, trivial⟩)).symm.trans
    ((congrArg _ h).trans (map_zero _)))

theorem finrank_functions_point : finrank ℝ ((superDomain 0 0 ⊤).functions ⊤) = 1 := by
  have : Subsingleton (superDomain 0 0 ⊤).space :=
    let ⟨h⟩ := isPoint_superDomain.2.2
    inferInstance
  refine finrank_eq_one 1 (one_ne_zero_functions ⟨0, trivial⟩) fun w => ?_
  obtain ⟨r, rfl⟩ := exists_eq_algebraMap isPoint_superDomain.2.1 w
  exact ⟨r, (Algebra.algebraMap_eq_smul_one r).symm⟩

/-- The algebra that the twist `T` gives to a point is free with `n` even generators. -/
def LineTwist.HasRank (T : LineTwist.{0} 𝓘(ℝ, PUnit.{1}) PUnit.{1}) (n : ℕ) : Prop :=
  ∃ e : Fin n → (T.obj (refl pointObject.overPoint)).sections ⊤,
    (T.obj (refl pointObject.overPoint)).IsFrame e

theorem LineTwist.HasRank.finrank_eq {T : LineTwist.{0} 𝓘(ℝ, PUnit.{1}) PUnit.{1}} {n : ℕ}
    (h : T.HasRank n) : finrank ℝ ((T.obj (refl pointObject.overPoint)).sections ⊤) = n := by
  obtain ⟨e, he⟩ := h
  have : Module.Finite ℝ ((superDomain 0 0 ⊤).functions ⊤) :=
    Module.finite_of_finrank_pos (finrank_functions_point ▸ one_pos)
  rw [← ((LinearEquiv.ofBijective _ (he.bijective le_rfl)).restrictScalars ℝ).finrank_eq,
    finrank_pi_fintype]
  simp [finrank_functions_point]

/-- If the algebra of a point is free on an even element, then its rank is one. -/
theorem LineTwist.hasRank_one {T : LineTwist.{0} 𝓘(ℝ, PUnit.{1}) PUnit.{1}}
    {e : (T.obj (refl pointObject.overPoint)).sections ⊤}
    (he : (T.obj (refl pointObject.overPoint)).IsFreeOn e)
    (hp : (T.obj (refl pointObject.overPoint)).parity ⊤ e = e) : T.HasRank 1 :=
  ⟨_, he.isFrame hp⟩

theorem hasRank_labelTwist (F : Type) [Finite F] : (labelTwist F _ _).HasRank (Nat.card F) :=
  let ⟨e, he, _⟩ := exists_idempotents (Finite.equivFin F).symm pointObject.overPoint
    (connectedSpace_line 0 ⊤)
  ⟨e, he⟩

theorem finrank_partTwist : finrank ℝ
    (((partTwist 𝓘(ℝ, PUnit.{1}) ⊥).obj (refl pointObject.overPoint)).sections ⊤) = 0 := by
  have : Subsingleton
      (((partTwist 𝓘(ℝ, PUnit.{1}) ⊥).obj (refl pointObject.overPoint)).sections ⊤) :=
    subsingleton_cutFunctions (within_bot fun s =>
      let ⟨x, hx⟩ := (connectedSpace_line 0 ⊤ s).toNonempty
      ⟨x, hx⟩) ⊤
  exact finrank_zero_of_subsingleton

end Supermanifold

end
