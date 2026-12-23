import Canon.Lemmas.SatakeTheory.Existence.OneLabel.ClassLoops
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LoopPrestack

/-!
# Pairs of the trivial loop and another one

## Main definitions and results

* `SatakeTheory.MainEquivalence.unitPair`: the pair.
* `SatakeTheory.MainEquivalence.exists_unitPair_hom`: changes of coordinate and arcs.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra SatakeTheory.OneLabel
open LaurentSeries (mapCoeffAlgHom)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] {R S : CommAlgCat.{u} k}

/-- The pair of the trivial loop and the loop `u`. -/
def unitPair (u : LoopGroup k H R) : (loopPrestack k H (Fin 2)).obj :=
  (⟨R, Fin.cons 1 fun _ => u⟩ : LoopChain k H (Fin 2))

/-- A pair over a smooth algebra. -/
theorem smooth_unitPair [h : Algebra.Smooth k R] (u : LoopGroup k H R) :
    Algebra.Smooth k ((loopPrestack k H (Fin 2)).p.obj (unitPair u)) := h

/-- **Changes of the coordinate and arcs on both sides** give maps of pairs. -/
theorem exists_unitPair_hom (σ : DiscChange R S) {u : LoopGroup k H R} {v : LoopGroup k H S}
    {a c : ArcGroup k H S} (h : v = ArcGroup.toLoopGroup k H S a * σ.loops H u *
      ArcGroup.toLoopGroup k H S c) :
    ∃ f : unitPair u ⟶ unitPair v, (loopPrestack k H (Fin 2)).p.map f = σ.base := by
  refine ⟨(⟨σ, ArcGroup.toLoopGroup k H S a, Fin.forall_fin_two.2 ⟨⟨a, ?_⟩, ⟨c⁻¹, ?_⟩⟩⟩ :
    LoopChain.Hom ⟨R, Fin.cons 1 fun _ => u⟩ ⟨S, Fin.cons 1 fun _ => v⟩), rfl⟩
  · change _ = (1 : LoopGroup k H S)⁻¹ * _ * σ.loops H 1
    rw [map_one, inv_one, one_mul, mul_one]
  · change _ = v⁻¹ * _ * σ.loops H u
    rw [h, map_inv]
    group

end SatakeTheory.MainEquivalence
