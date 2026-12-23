import Canon.Bridge.Proofs.TensorCat.Pivotal
import Canon.Lemmas.TemperleyLieb.MarkovTrace
import Canon.Lemmas.TemperleyLieb.Pivotal
import Canon.Lemmas.TemperleyLieb.TLBasic
import Canon.Lemmas.TensorCat.PivotalCyclic

/-!
# Negligible morphisms of the Temperley–Lieb category

`TemperleyLiebB.IsNegligible` is defined with the Markov trace, by closing up diagrams, and
`Canon.IsNegligible` with the trace of any pivotal category. The first notion is the second one for
the Temperley–Lieb category, over every commutative ring and for every loop value, with the pivotal
structure in which each object is its own dual through the nested cups and caps.

## Main results

* `SharedLemmasB.catTrace_eq_markovTrace_smul`: the trace of this pivotal structure is the Markov
  trace.
* `SharedLemmasB.isNegligible_iff_temperleyLieb`: the two notions of negligible morphism agree.
-/

open CategoryTheory MonoidalCategory TemperleyLiebB

namespace SharedLemmasB

universe u

variable {k : Type u} [CommRing k] {δ : k}

/-- The left trace of an endomorphism of `n` points is its Markov trace, times the empty
diagram. -/
theorem leftTrace_eq_markovTrace_smul {n : ℕ} (x : TL k δ n) :
    PivotalCategoryB.leftTrace (X := TLCat.obj k δ n) x =
      markovTrace k δ n x • 𝟙 (𝟙_ (TLCat k δ)) := by
  induction x using TL.induction_on with
  | zero => exact (PivotalCategoryB.leftTrace_zero _).trans (by rw [map_zero, zero_smul])
  | add x y hx hy =>
    exact (PivotalCategoryB.leftTrace_add _ _).trans (by rw [hx, hy, map_add, add_smul])
  | smul r x hx =>
    exact (PivotalCategoryB.leftTrace_smul r _).trans (by rw [hx, map_smul, smul_eq_mul, mul_smul])
  | basis a =>
    obtain ⟨e, he, hc⟩ := TLCat.exists_leftTrace_single (δ := δ) a
    have h := sum_colMatrix_diag (C := Bool) a.isPairing
    rw [Fintype.card_bool, ← hc] at h
    have hm := markovTrace_single (δ := δ) a (1 : k)
    rw [one_mul, Diagram.closureLoops, ← Nat.pow_right_injective le_rfl h] at hm
    rw [TL.basis_apply]
    exact he.trans (congrArg (· • 𝟙 (𝟙_ (TLCat k δ))) hm.symm)

/-- The trace of the pivotal Temperley–Lieb category, in the sense of `Canon.catTrace`, is the
Markov trace, times the empty diagram. -/
theorem catTrace_eq_markovTrace_smul {n : ℕ} (x : TL k δ n) :
    letI := PivotalCategoryB.toOther (TLCat k δ)
    Canon.catTrace (X := TLCat.obj k δ n) x = markovTrace k δ n x • 𝟙 (𝟙_ (TLCat k δ)) :=
  (IsSpherical.leftTrace_eq_rightTrace (X := TLCat.obj k δ n) x).symm.trans
    (leftTrace_eq_markovTrace_smul x)

/-- A morphism of the Temperley–Lieb category is negligible for the Markov trace exactly when it is
negligible in the pivotal Temperley–Lieb category. -/
theorem isNegligible_iff_temperleyLieb {m n : ℕ} (x : TLCat.obj k δ m ⟶ TLCat.obj k δ n) :
    letI := PivotalCategoryB.toOther (TLCat k δ)
    Canon.IsNegligible x ↔ TemperleyLiebB.IsNegligible k δ x := by
  have h0 : ∀ c : k, c • 𝟙 (𝟙_ (TLCat k δ)) = 0 ↔ c = 0 := fun c => by
    refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
    have h1 := DFunLike.congr_fun
      (show (Finsupp.single (Diagram.id 0) c : Diagram 0 0 →₀ k) = 0 from
        (Finsupp.smul_single_one _ c).symm.trans h) (Diagram.id 0)
    rwa [Finsupp.single_eq_same] at h1
  exact forall_congr' fun y =>
    (Eq.congr_left (catTrace_eq_markovTrace_smul (n := n) (y ≫ x))).trans (h0 _)

end SharedLemmasB
