import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Schubert
import Canon.Lemmas.MainEquivalence.Regular.PrincipalTriple
import Canon.Lemmas.MainEquivalence.Torsors.OppositeBase

/-!
# Coweights for the opposite base

## Main results

* `RootPairing.Base.IsDominantCoweight.neg`, `RootPairing.Base.neg_mem_corootCone`: dominant
  coweights and sums of simple coroots change their sign.
* `RootPairing.Base.toLinearMap_twoRho_pos`: the sum of the positive roots is positive on sums of
  simple coroots.
* `HopfAlgebra.CellDatum.inv_mem_schubertUnion`: inverses of bounded loops.
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup)

universe u

namespace RootPairing.Base

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {b b' : P.Base} (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i)

include hb'

/-- The simple roots of the opposite base. -/
theorem reflectionPerm_mem_support {i : ι} (hi : i ∈ b.support) :
    P.reflectionPerm i i ∈ b'.support := by
  let := P.indexNeg
  refine b'.mem_support_of_height_eq_one ?_
  change b'.height (-i) = 1
  rw [height_eq_neg hb', height_reflectionPerm_self, b.height_one_of_mem_support hi, neg_neg]

/-- **Dominant coweights for the opposite base.** -/
theorem IsDominantCoweight.neg {y : Y} (hy : b.IsDominantCoweight y) :
    b'.IsDominantCoweight (-y) := fun i hi => by
  have h := hy _ (reflectionPerm_mem_support (b := b') (b' := b) (fun i => by rw [hb', not_not]) hi)
  simpa [RootPairing.root'] using h

/-- **The cone of coroots for the opposite base.** -/
theorem neg_mem_corootCone {y : Y} (hy : y ∈ b.corootCone) : -y ∈ b'.corootCone := by
  refine AddSubmonoid.closure_induction (motive := fun y _ => -y ∈ b'.corootCone) ?_ (by simp)
    (fun x y _ _ hx hy => ?_) hy
  · rintro _ ⟨i, hi, rfl⟩
    refine AddSubmonoid.subset_closure ⟨_, reflectionPerm_mem_support hb' hi, ?_⟩
    simp
  · rw [neg_add]
    exact add_mem hx hy

end RootPairing.Base

/-- Sums of simple coroots are positive on the sum of the positive roots. -/
theorem RootPairing.Base.toLinearMap_twoRho_pos {ι X Y : Type*} [Fintype ι] [AddCommGroup X]
    [AddCommGroup Y] {P : RootDatum ι X Y} [P.IsReduced] {b : P.Base} {y : Y}
    (hy : y ∈ b.corootCone) (hy₀ : y ≠ 0) : 0 < P.toLinearMap b.twoRho y := by
  suffices h : y = 0 ∨ 0 < P.toLinearMap b.twoRho y from h.resolve_left hy₀
  refine AddSubmonoid.closure_induction (motive := fun y _ => y = 0 ∨ 0 < P.toLinearMap b.twoRho y)
    ?_ (.inl rfl) (fun x y _ _ hx hy => ?_) hy
  · rintro _ ⟨i, hi, rfl⟩
    exact .inr (two_pos.trans_eq (b.coroot'_twoRho hi).symm)
  · rcases hx with rfl | hx
    · simpa using hy
    · rcases hy with rfl | hy
      · simpa using Or.inr hx
      · exact .inr (by rw [map_add]; exact add_pos hx hy)

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} [Finite ι] {b b' : D.P.Base}

/-- **Inverses of bounded loops** are bounded for the opposite base. -/
theorem inv_mem_schubertUnion (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i) {g : LoopGroup k H k} {μ : Y}
    (hg : g ∈ D.schubertUnion b μ) : g⁻¹ ∈ D.schubertUnion b' (-μ) := by
  obtain ⟨ν, hν, hle, h, hh, c, hc, rfl⟩ := hg
  refine ⟨-ν, hν.neg hb', ?_, c⁻¹, inv_mem hc, h⁻¹, inv_mem hh, ?_⟩
  · have := RootPairing.Base.neg_mem_corootCone hb' hle
    rwa [neg_sub'] at this
  · rw [ofAdd_neg, map_inv]
    group

end HopfAlgebra.CellDatum
