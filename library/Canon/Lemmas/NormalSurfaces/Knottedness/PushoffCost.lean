/-
The cost of a surface parallel to regions of the boundary.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Cost
import Canon.Lemmas.NormalSurfaces.Knottedness.PushoffBound

/-!
# The cost of a pushed surface

The double of a surface has at most two components over each of its own, and one only over one
with boundary. With the count of the polygons this bounds the cost of the surface parallel to a
connected set of regions by the key of the set and eight, less four for each component with
boundary, and so each of its components is at most the key.

## Main results

* `PatternedComplex.IsPushable.cost_pushoff_add_le`: the bound on the cost.
* `PatternedComplex.IsPushable.crossings_part_le`: the bound on one component.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles FlagSurface

variable {Φ : Type*} {r₀ r₁ r₂ : Perm Φ}

/-- **The components of the double.** There are at most two over each component, and one over
those with boundary. -/
theorem IsBorderedSurface.card_double_classes_add_le [Finite Φ] [DecidableEq Φ]
    (h : IsBorderedSurface r₀ r₁ r₂) :
    Nat.card (Quotient (flagSetoid (doublePerm r₀) (doublePerm r₁) (doubleSwap r₂ h.invol₂))) +
        Nat.card {q : Quotient (flagSetoid r₀ r₁ r₂) // ∃ φ, ⟦φ⟧ = q ∧ r₂ φ = φ} ≤
      2 * Nat.card (Quotient (flagSetoid r₀ r₁ r₂)) := by
  classical
  set S := flagSetoid (doublePerm r₀) (doublePerm r₁) (doubleSwap r₂ h.invol₂)
  let Q := Quotient (flagSetoid r₀ r₁ r₂)
  let B : Q → Prop := fun q => ∃ φ, ⟦φ⟧ = q ∧ r₂ φ = φ
  have hsame : ∀ s, flagSetoid r₀ r₁ r₂ ≤ S.comap fun φ => (φ, s) := fun s => by
    refine flagSetoid_le (fun φ => flagSetoid_apply₀ _ _ _ (φ, s))
      (fun φ => flagSetoid_apply₁ _ _ _ (φ, s)) fun φ => ?_
    by_cases hφ : r₂ φ = φ
    · rw [hφ]
    · have := flagSetoid_apply₂ (doublePerm r₀) (doublePerm r₁) (doubleSwap r₂ h.invol₂) (φ, s)
      rwa [doubleSwap_apply, if_neg hφ] at this
  let f : Q ⊕ {q : Q // ¬ B q} → Quotient S :=
    Sum.elim (fun q => ⟦(q.out, false)⟧) fun q => ⟦(q.1.out, true)⟧
  have hout : ∀ φ s, (⟦((Quotient.mk (flagSetoid r₀ r₁ r₂) φ).out, s)⟧ : Quotient S) = ⟦(φ, s)⟧ :=
    fun φ s => Quotient.sound (hsame s (Quotient.exact (Quotient.out_eq _)))
  have hf : Function.Surjective f := fun c => by
    induction c using Quotient.ind with
    | _ u =>
      obtain ⟨φ, _ | _⟩ := u
      · exact ⟨.inl ⟦φ⟧, hout φ false⟩
      by_cases hb : B ⟦φ⟧
      · obtain ⟨ψ, hψ, hfix⟩ := hb
        have hswap : S (ψ, true) (ψ, false) := by
          have := flagSetoid_apply₂ (doublePerm r₀) (doublePerm r₁) (doubleSwap r₂ h.invol₂)
            (ψ, true)
          rwa [doubleSwap_apply, if_pos hfix] at this
        refine ⟨.inl ⟦ψ⟧, (hout ψ false).trans (Quotient.sound ?_)⟩
        exact Setoid.trans' _ (Setoid.symm' _ hswap) (hsame true (Quotient.exact hψ))
      · exact ⟨.inr ⟨⟦φ⟧, hb⟩, hout φ true⟩
  have hle := Nat.card_le_card_of_surjective f hf
  have hsum : Nat.card Q = Nat.card {q // B q} + Nat.card {q // ¬ B q} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl B).symm
  rw [Nat.card_sum] at hle
  show _ + Nat.card {q // B q} ≤ 2 * Nat.card Q
  omega

namespace PatternedComplex

variable {C : PatternedComplex}

namespace Pattern

/-- The cost from the Euler characteristic and the components of the double. -/
theorem cost_eq (P : C.Pattern) :
    P.cost = P.crossings - 4 * P.eulerChar + 4 * Nat.card (Quotient (flagSetoid (doublePerm P.arc)
      (doublePerm P.flipPoint) (doubleSwap P.gluePoint P.gluePoint_gluePoint))) := by
  rw [cost, doubleDefect, FlagMove.defect, P.isBorderedSurface.eulerChar_double,
    show FlagSurface.eulerChar P.arc P.flipPoint P.gluePoint = P.eulerChar from rfl]
  ring

/-- Without boundary the cost is at least eight more than that measure. -/
theorem crossings_add_eight_le_cost {P : C.Pattern} (h : ∀ p, P.gluePoint p ≠ p)
    (hne : Nonempty (Point P.count)) : P.crossings + 8 - 4 * P.eulerChar ≤ P.cost := by
  have hswap : ∀ u, (doubleSwap P.gluePoint P.gluePoint_gluePoint u).2 = u.2 := fun u => by
    rw [doubleSwap_apply, if_neg (h u.1)]
  have hle : flagSetoid (doublePerm P.arc) (doublePerm P.flipPoint)
      (doubleSwap P.gluePoint P.gluePoint_gluePoint) ≤ Setoid.ker Prod.snd :=
    flagSetoid_le (fun _ => rfl) (fun _ => rfl) fun u => (hswap u).symm
  obtain ⟨p⟩ := hne
  have htwo := Nat.card_le_card_of_injective (fun s : Bool => (⟦(p, s)⟧ : Quotient
    (flagSetoid (doublePerm P.arc) (doublePerm P.flipPoint)
      (doubleSwap P.gluePoint P.gluePoint_gluePoint)))) fun s t e => hle (Quotient.exact e)
  rw [Nat.card_eq_fintype_card, Fintype.card_bool] at htwo
  rw [P.cost_eq]
  omega

end Pattern

namespace IsPushable

variable {L : Finset (Fin C.size)}

open scoped Classical in
/-- **The cost of a pushed surface.** It is at most the key and eight, less four for each
component with boundary and for each band region that is not glued. -/
theorem cost_pushoff_add_le (h : C.IsPushable L)
    (hfree : ∀ d ∈ L, C.flip d ∈ L → C.flip (C.next d) ∉ L)
    (hL : ∀ x y : {d // d ∈ L}, Relation.EqvGen (fun a b : {d // d ∈ L} => b.1 = C.next a.1 ∨
      b.1 = C.flip a.1 ∨ b.1 = C.flip (C.glue (C.flip a.1))) x y) :
    (pushoff h).cost + 4 * Nat.card {q : Quotient (flagSetoid (pushoff h).arc (pushoff h).flipPoint
        (pushoff h).gluePoint) // ∃ p, ⟦p⟧ = q ∧ (pushoff h).gluePoint p = p} +
      4 * Nat.card {q : Quotient (bandPairSetoid L) // ∃ n, ⟦n⟧ = q ∧ C.kind n.1 ≠ .glued} ≤
      pushoffKey h + 8 := by
  have h₁ := h.numCircles_add_regionCount_le hfree
  have h₂ := h.two_mul_card_components_le hfree hL
  have h₃ := (pushoff h).isBorderedSurface.card_double_classes_add_le
  have h₄ := (pushoff h).four_mul_eulerChar_eq
  rw [(pushoff h).cost_eq, pushoffKey]
  omega

/-- **A component of a pushed surface.** Its crossings less four times its Euler characteristic
are at most the key, and four less if the surface has boundary elsewhere. -/
theorem crossings_part_le (h : C.IsPushable L)
    (hfree : ∀ d ∈ L, C.flip d ∈ L → C.flip (C.next d) ∉ L)
    (hL : ∀ x y : {d // d ∈ L}, Relation.EqvGen (fun a b : {d // d ∈ L} => b.1 = C.next a.1 ∨
      b.1 = C.flip a.1 ∨ b.1 = C.flip (C.glue (C.flip a.1))) x y)
    {keep : Point (pushoff h).count → Prop} (hk : (pushoff h).IsPartition keep)
    (hc : (Pattern.part hk).IsConnected) (hne : ∃ p, keep p) :
    ((Pattern.part hk).crossings : ℤ) - 4 * (Pattern.part hk).eulerChar ≤ pushoffKey h ∧
      ((∃ p, ¬ keep p ∧ C.kind p.1 ≠ .glued) →
        ((Pattern.part hk).crossings : ℤ) - 4 * (Pattern.part hk).eulerChar ≤
          pushoffKey h - 4) := by
  classical
  let S := flagSetoid (pushoff h).arc (pushoff h).flipPoint (pushoff h).gluePoint
  let B := {q : Quotient S // ∃ p, ⟦p⟧ = q ∧ (pushoff h).gluePoint p = p}
  have hcost := h.cost_pushoff_add_le hfree hL
  change _ + 4 * (Nat.card B : ℤ) + _ ≤ _ at hcost
  rw [Pattern.cost_eq_add hk] at hcost
  have hrest := (Pattern.part hk.compl).cost_nonneg
  have hsat : S ≤ Setoid.ker keep := flagSetoid_le (fun p => propext (hk.arc p).symm)
    (fun p => propext (hk.flip p).symm) fun p => propext (hk.glue p).symm
  let bdry : ∀ p, (pushoff h).gluePoint p = p → B := fun p hp => ⟨⟦p⟧, p, rfl, hp⟩
  by_cases hfix : ∃ q, (Pattern.part hk).gluePoint q = q
  · obtain ⟨q, hq⟩ := hfix
    have hq' : C.kind q.1 ≠ .glued := fun e =>
      (C.glue_ne_iff q.1).2 e (by rw [← Pattern.fst_gluePoint, hq])
    have hc₁ := Pattern.cost_eq_of_isConnected hc hq'
    let b₁ := bdry (Pattern.oldPoint keep q) ((pushoff h).gluePoint_eq_self hq')
    refine ⟨?_, fun ⟨p, hp, hpk⟩ => ?_⟩
    · have : 0 < Nat.card B := Nat.card_pos_iff.2 ⟨⟨b₁⟩, inferInstance⟩
      omega
    · let b₂ := bdry p ((pushoff h).gluePoint_eq_self hpk)
      have hne' : b₁ ≠ b₂ := fun e => hp ((iff_of_eq (hsat (Quotient.exact
        (congrArg Subtype.val e)))).1 (Pattern.keep_oldPoint keep q))
      have : Nontrivial B := ⟨⟨b₁, b₂, hne'⟩⟩
      have := Finite.one_lt_card (α := B)
      omega
  · have hne₁ : Nonempty (Point (Pattern.part hk).count) := by
      obtain ⟨p, hp⟩ := hne
      exact ⟨(Pattern.exists_oldPoint keep hp).choose⟩
    have hc₁ := Pattern.crossings_add_eight_le_cost (fun q e => hfix ⟨q, e⟩) hne₁
    refine ⟨by omega, fun ⟨p, hp, hpk⟩ => ?_⟩
    have : 0 < Nat.card B :=
      Nat.card_pos_iff.2 ⟨⟨bdry p ((pushoff h).gluePoint_eq_self hpk)⟩, inferInstance⟩
    omega

end IsPushable

end PatternedComplex

end NormalSurfaces.Knottedness
