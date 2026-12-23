/-
The edges inside a set of regions and a count from orthogonal changes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.PushoffKey
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Counting mod two along the edges inside

An edge inside a set of regions has two ends in the set. If two linear maps into the functions on
a finite set have orthogonal images, and their kernels come from functions on smaller sets, then
their sources are at most the finite set and the smaller sets together.

## Main definitions

* `PatternedComplex.InnerEnd`, `PatternedComplex.innerEdgeSetoid`: the ends and the edges inside.

## Main results

* `card_add_card_le_of_orth`: the count.
* `PatternedComplex.innerEdgeEnds_eq`: two ends for each edge.
-/

namespace NormalSurfaces.Knottedness

/-- **Orthogonal changes bound their sources.** -/
theorem card_add_card_le_of_orth {F A B E K K' : Type*} [Field F] [Finite A] [Finite B]
    [Fintype E] [Finite K] [Finite K'] (Φ : (A → F) →ₗ[F] (E → F)) (δ : (B → F) →ₗ[F] (E → F))
    (π : A → K) (ρ : B → K') (horth : ∀ a b, ∑ q, Φ a q * δ b q = 0)
    (hΦ : LinearMap.ker Φ ≤ LinearMap.range (LinearMap.funLeft F F π))
    (hδ : LinearMap.ker δ ≤ LinearMap.range (LinearMap.funLeft F F ρ)) :
    Nat.card A + Nat.card B ≤ Nat.card E + Nat.card K + Nat.card K' := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  have := Fintype.ofFinite K
  have := Fintype.ofFinite K'
  let D : (E → F) →ₗ[F] Module.Dual F (E → F) :=
    { toFun := fun v => ∑ q, v q • LinearMap.proj q
      map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [mul_smul, Finset.smul_sum] }
  have hD : Function.Injective D := fun v w e => funext fun q => by
    have := congrArg (fun φ : Module.Dual F (E → F) => φ (Pi.single q 1)) e
    simpa [D, Pi.single_apply] using this
  have hann : (LinearMap.range Φ).map D ≤ (LinearMap.range δ).dualAnnihilator := by
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    refine (Submodule.mem_dualAnnihilator _).2 ?_
    rintro _ ⟨g, rfl⟩
    simpa [D] using horth a g
  have h₁ := LinearMap.finrank_range_add_finrank_ker Φ
  have h₂ := LinearMap.finrank_range_add_finrank_ker δ
  have h₃ := (Submodule.finrank_mono hΦ).trans (LinearMap.finrank_range_le _)
  have h₄ := (Submodule.finrank_mono hδ).trans (LinearMap.finrank_range_le _)
  have h₅ := Submodule.finrank_mono hann
  rw [← ((LinearMap.range Φ).equivMapOfInjective D hD).finrank_eq] at h₅
  have h₆ := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range δ)
  simp only [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h₁ h₂ h₃ h₄ h₆
  omega

namespace PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex} {L : Finset (Fin C.size)}

/-- The ends of edges inside. -/
abbrev InnerEnd (L : Finset (Fin C.size)) : Type :=
  {x : {d : Fin C.size // d ∈ L} // C.flip x.1 ∈ L}

/-- The other end of the edge. -/
def otherEnd (x : InnerEnd L) : InnerEnd L :=
  ⟨⟨C.flip x.1.1, x.2⟩, by rw [C.flip_flip]; exact x.1.2⟩

/-- The other end of the other end is the end. -/
theorem otherEnd_otherEnd (x : InnerEnd L) : otherEnd (otherEnd x) = x :=
  Subtype.ext (Subtype.ext (C.flip_flip _))

/-- The other end is another. -/
theorem otherEnd_ne (x : InnerEnd L) : otherEnd x ≠ x := fun e =>
  C.flip_ne x.1.1 (congrArg (fun z : InnerEnd L => z.1.1) e)

/-- The edges inside. -/
abbrev innerEdgeSetoid (L : Finset (Fin C.size)) : Setoid (InnerEnd L) :=
  circleSetoid otherEnd otherEnd

open scoped Classical in
/-- An edge inside has its two ends. -/
theorem innerEdge_fiber (x : InnerEnd L) :
    Finset.univ.filter (fun y : InnerEnd L => (⟦y⟧ : Quotient (innerEdgeSetoid L)) = ⟦x⟧) =
      {x, otherEnd x} := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro e
    have hle : ∀ {a b : InnerEnd L}, innerEdgeSetoid L a b → b = a ∨ b = otherEnd a :=
      fun {a b} e => by
        induction e with
        | rel a b e => exact .inr (e.elim id id)
        | refl a => exact .inl rfl
        | symm a b _ ih =>
          rcases ih with rfl | rfl; exacts [.inl rfl, .inr (otherEnd_otherEnd a).symm]
        | trans a b c _ _ ih ih' =>
          rcases ih with rfl | rfl <;> rcases ih' with rfl | rfl
          exacts [.inl rfl, .inr rfl, .inr rfl, .inl (otherEnd_otherEnd a)]
    exact hle (Setoid.symm' _ (Quotient.exact e))
  · rintro (rfl | rfl)
    exacts [rfl, (Quotient.sound (circleSetoid_left otherEnd otherEnd x)).symm]

/-- There are two ends for each edge inside. -/
theorem innerEdgeEnds_eq :
    C.innerEdgeEnds L = 2 * Nat.card (Quotient (innerEdgeSetoid L)) := by
  classical
  have := Fintype.ofFinite (Quotient (innerEdgeSetoid L))
  show (L.filter fun d => C.flip d ∈ L).card = _
  have hcard : (L.filter fun d => C.flip d ∈ L).card = Fintype.card (InnerEnd L) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun d => ⟨⟨d.1, (Finset.mem_filter.1 d.2).1⟩, (Finset.mem_filter.1 d.2).2⟩
        invFun := fun x => ⟨x.1.1, Finset.mem_filter.2 ⟨x.1.2, x.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcard, ← Finset.card_univ, Nat.card_eq_fintype_card,
    Finset.card_eq_sum_card_fiberwise (f := fun x : InnerEnd L =>
      (⟦x⟧ : Quotient (innerEdgeSetoid L))) (t := Finset.univ)
      (fun x _ => Finset.mem_univ _), mul_comm, ← smul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const]
  refine Finset.sum_congr rfl fun q _ => ?_
  induction q using Quotient.ind with
  | _ x =>
    rw [innerEdge_fiber x]
    exact Finset.card_pair (otherEnd_ne x).symm

end PatternedComplex

end NormalSurfaces.Knottedness
