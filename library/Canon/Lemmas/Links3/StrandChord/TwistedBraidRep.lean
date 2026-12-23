/-
Values of the twisted braid representation.
-/
import Canon.Lemmas.StrandChord.LieWeight.TwistedBraidRep
import Canon.Published3.StrandChord.TwistedBraidRep

/-!
# Values of the twisted braid representation

* `Published3.iteratedTwist_eq_twistPower`: the iterated twist as a product of copies of the twist.
* `Published3.twistedBraidRep_eq`: the representation for the invariant family of the basis.
-/

namespace Published3

open Braid StrandChord UniversalEnvelopingAlgebra
open scoped TensorProduct

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]

/-- The iterated twist on the first of `n` factors is the product of the copies of the twist. -/
theorem seriesPullU_iteratedTwist
    (F : (PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K L))ˣ) (n m : ℕ) :
    seriesPullU K L (fun c : Fin n => if h : c.val < m then some ⟨c.val, h⟩ else none)
      (iteratedTwist F m) = twistPower K L F n m := by
  induction m with
  | zero => rw [iteratedTwist, map_one, twistPower]
  | succ m ih =>
    rw [iteratedTwist, map_mul, twistPower, ← ih]
    congr 1 <;> refine seriesPullU_seriesPullU K L _ _ (fun c => ?_) _
    · by_cases h : c.val < m + 1
      · rw [dif_pos h]
        rfl
      · rw [dif_neg h, dif_neg (by omega)]
        rfl
    · unfold BraidRep.nest
      by_cases h : c.val < m + 1
      · rw [dif_pos h, Option.bind_some]
        by_cases h' : c.val < m
        · simp [Fin.snoc, h']
        · simp [Fin.snoc, show c.val = m by omega]
      · rw [dif_neg h, if_neg (by omega), if_neg (by omega)]
        rfl

/-- The iterated twist is the product of the copies of the twist. -/
theorem iteratedTwist_eq_twistPower
    (F : (PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K L))ˣ) (n : ℕ) :
    iteratedTwist F n = twistPower K L F n n := by
  rw [← seriesPullU_iteratedTwist, show (fun c : Fin n => if h : c.val < n then
    some (⟨c.val, h⟩ : Fin n) else none) = some from funext fun c => dif_pos c.isLt]
  exact Units.ext (map_pull_some K L _).symm

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {B : LinearMap.BilinForm K L}
  {hB : B.lieInvariant L} {b : Module.Basis κ K L}
  {hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0} [Algebra ℚ K]
  {Φ : CompletedChordAlgebra K (Fin 3)}

/-- The twisted braid representation for the invariant family of the basis. -/
theorem twistedBraidRep_eq {m : ℕ} (e : κ ≃ Fin m)
    (hx : Raw.IsInvariantFamily K fun a => UniversalEnvelopingAlgebra.ι K (b (e.symm a)))
    (h : IsAssociator K Φ)
    (F : (PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K L))ˣ) (n : ℕ) :
    twistedBraidRep B hB b hb h F n = StrandChord.twistedBraidRep hx h F n := by
  have hw : twistedBraidRep.weight B hB b hb n = lieWeightSemidirect hx n := by
    refine MonoidHom.ext fun p => SemidirectProduct.ext (Units.ext ?_) rfl
    exact congrArg (fun w => w p.left.val) (strandLieWeightSeries_eq_lieWeightSeries e hx)
  rw [twistedBraidRep, hw, iteratedTwist_eq_twistPower]
  rfl

end Published3
