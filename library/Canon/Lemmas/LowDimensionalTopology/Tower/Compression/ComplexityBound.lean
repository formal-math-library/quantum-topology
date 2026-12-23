/-
The complexity of the surface parallel to a set of regions.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.Complexity
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.CutSurface
import Canon.Lemmas.NormalSurfaces.Knottedness.PushoffCost

/-!
# The complexity of a pushed surface

A component has Euler characteristic at most two, so four times the complexity of a surface
parallel to a set of regions joined through their edges and glued regions is at most its key and
four, and the key is at least minus eight.

## Main results

* `NormalSurfaces.Knottedness.eulerChar_eq_sum_classEuler`.
* `NormalSurfaces.Knottedness.classEuler_le_two`.
* `NormalSurfaces.Knottedness.PatternedComplex.IsPushable.four_mul_complexity_pushoff_le`.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles FlagSurface FlagMove

variable {Φ : Type*} {r₀ r₁ r₂ : Perm Φ}

/-- The classes of a finer relation are counted class by class of a coarser one.  It is private so
that the surgery of classes is not imported for its corollary. -/
private theorem card_quotient_eq_sum_comap [Finite Φ] {s t : Setoid Φ} (hle : s ≤ t)
    [Fintype (Quotient t)] :
    Nat.card (Quotient s) = ∑ q : Quotient t,
      Nat.card (Quotient (s.comap (Subtype.val : {x // t q.out x} → Φ))) := by
  rw [← Nat.card_sigma]
  refine (Nat.card_eq_of_bijective
    (fun v : Σ q : Quotient t, Quotient (s.comap (Subtype.val : {x // t q.out x} → Φ)) =>
      Quotient.map Subtype.val (fun _ _ h => h) v.2) ⟨?_, fun a => ?_⟩).symm
  · rintro ⟨q, u⟩ ⟨q', v⟩ e
    induction u using Quotient.inductionOn with
    | _ x =>
      induction v using Quotient.inductionOn with
      | _ y =>
        have hs : s x.1 y.1 := Quotient.exact e
        obtain rfl : q = q' := by
          rw [← q.out_eq, ← q'.out_eq]
          exact Quotient.sound (t.trans' x.2 (t.trans' (hle hs) (t.symm' y.2)))
        exact congrArg (Sigma.mk q) (Quotient.sound hs)
  · induction a using Quotient.inductionOn with
    | _ x => exact ⟨⟨Quotient.mk t x, Quotient.mk _ ⟨x, Quotient.exact (Quotient.out_eq _)⟩⟩, rfl⟩

/-- The Euler characteristic is the sum over the components. -/
theorem eulerChar_eq_sum_classEuler [Finite Φ]
    [Fintype (Quotient (flagSetoid r₀ r₁ r₂))] :
    eulerChar r₀ r₁ r₂ = ∑ q : Quotient (flagSetoid r₀ r₁ r₂),
      classEuler r₀ r₁ r₂ (Quotient.out q) := by
  have key : ∀ {a b : Perm Φ} (ha : ∀ x, flagSetoid r₀ r₁ r₂ x (a x))
      (hb : ∀ x, flagSetoid r₀ r₁ r₂ x (b x)),
      (numCircles a b : ℤ) = ∑ q : Quotient (flagSetoid r₀ r₁ r₂),
        (numCircles (a.subtypePerm (apply_mem_class_iff ha q.out))
          (b.subtypePerm (apply_mem_class_iff hb q.out)) : ℤ) := fun ha hb => by
    simp only [numCircles, circleSetoid_subtypePerm,
      card_quotient_eq_sum_comap (circleSetoid_le ha hb), Nat.cast_sum]
    rfl
  simp only [classEuler, eulerChar, componentPerm₀, componentPerm₁, componentPerm₂,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [key (flagSetoid_apply₁ r₀ r₁ r₂) (flagSetoid_apply₂ r₀ r₁ r₂),
    key (flagSetoid_apply₀ r₀ r₁ r₂) (flagSetoid_apply₂ r₀ r₁ r₂),
    key (flagSetoid_apply₀ r₀ r₁ r₂) (flagSetoid_apply₁ r₀ r₁ r₂)]

/-- **A component has Euler characteristic at most two.** -/
theorem classEuler_le_two [Finite Φ] (h : IsBorderedSurface r₀ r₁ r₂) (x : Φ) :
    classEuler r₀ r₁ r₂ x ≤ 2 := by
  have hc := h.component x
  have hconn := isConnected_component r₀ r₁ r₂ x
  by_cases hfix : ∃ u, componentPerm₂ r₀ r₁ r₂ x u = u
  · obtain ⟨u, hu⟩ := hfix
    exact (hc.eulerChar_le_one hconn hu).trans (by norm_num)
  · have hs : IsFlagSurface (componentPerm₀ r₀ r₁ r₂ x) (componentPerm₁ r₀ r₁ r₂ x)
        (componentPerm₂ r₀ r₁ r₂ x) :=
      ⟨hc.invol₀, hc.invol₁, hc.invol₂, hc.ne₀, hc.ne₁, fun u e => hfix ⟨u, e⟩, hc.comm, hc.ne₀₂⟩
    exact hs.eulerChar_le_two hconn

/-- The sum of two less the Euler characteristics bounds the complexity. -/
theorem flagComplexity_le_of_sum_le [Finite Φ] (h : IsBorderedSurface r₀ r₁ r₂) {k : ℤ}
    (hk : 8 * Nat.card (Quotient (flagSetoid r₀ r₁ r₂)) - 4 * eulerChar r₀ r₁ r₂ ≤ k + 8) :
    4 * (flagComplexity r₀ r₁ r₂ : ℤ) ≤ max 0 (k + 4) ∧ -8 ≤ k := by
  classical
  have := Fintype.ofFinite (Quotient (flagSetoid r₀ r₁ r₂))
  rw [Nat.card_eq_fintype_card] at hk
  have hsum := eulerChar_eq_sum_classEuler (r₀ := r₀) (r₁ := r₁) (r₂ := r₂)
  let w : Quotient (flagSetoid r₀ r₁ r₂) → ℤ := fun q => 2 - classEuler r₀ r₁ r₂ (Quotient.out q)
  have hw : ∀ q, 0 ≤ w q := fun q => sub_nonneg.2 (classEuler_le_two h q.out)
  have htot : 4 * ∑ q, w q ≤ k + 8 := by
    have e : ∑ q, w q = 2 * (Fintype.card (Quotient (flagSetoid r₀ r₁ r₂)) : ℤ) -
        eulerChar r₀ r₁ r₂ := by
      simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hsum, mul_comm]
    linarith
  refine ⟨?_, ?_⟩
  · rw [flagComplexity, finsum_eq_sum_of_fintype]
    push_cast
    by_cases hp : ∃ q₀, 2 ≤ w q₀
    · obtain ⟨q₀, hq₀⟩ := hp
      refine le_max_of_le_right ?_
      have hle : ∑ q : Quotient (flagSetoid r₀ r₁ r₂), ((1 - classEuler r₀ r₁ r₂ q.out).toNat : ℤ)
          ≤ (∑ q, w q) - 1 := by
        have e₁ := Finset.add_sum_erase Finset.univ
          (fun q : Quotient (flagSetoid r₀ r₁ r₂) => ((1 - classEuler r₀ r₁ r₂ q.out).toNat : ℤ))
          (Finset.mem_univ q₀)
        have e₂ := Finset.add_sum_erase Finset.univ w (Finset.mem_univ q₀)
        have hrest : ∑ q ∈ Finset.univ.erase q₀, ((1 - classEuler r₀ r₁ r₂ q.out).toNat : ℤ) ≤
            ∑ q ∈ Finset.univ.erase q₀, w q := Finset.sum_le_sum fun q _ => by
          have := hw q
          simp only [w] at this ⊢
          omega
        have hfirst : ((1 - classEuler r₀ r₁ r₂ (Quotient.out q₀)).toNat : ℤ) ≤ w q₀ - 1 := by
          simp only [w] at hq₀ ⊢
          omega
        linarith
      linarith
    · push Not at hp
      refine le_max_of_le_left (le_of_eq ?_)
      rw [Finset.sum_eq_zero fun q _ => ?_, mul_zero]
      have := hp q
      simp only [w] at this
      omega
  · have := Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) => hw q
    linarith

namespace PatternedComplex.IsPushable

variable {C : PatternedComplex} {L : Finset (Fin C.size)}

open scoped Classical in
/-- **The complexity of a pushed surface.** -/
theorem four_mul_complexity_pushoff_le (h : C.IsPushable L)
    (hfree : ∀ d ∈ L, C.flip d ∈ L → C.flip (C.next d) ∉ L)
    (hL : ∀ x y : {d // d ∈ L}, Relation.EqvGen (fun a b : {d // d ∈ L} => b.1 = C.next a.1 ∨
      b.1 = C.flip a.1 ∨ b.1 = C.flip (C.glue (C.flip a.1))) x y) :
    4 * ((pushoff h).complexity : ℤ) ≤ max 0 (pushoffKey h + 4) ∧ -8 ≤ pushoffKey h := by
  refine flagComplexity_le_of_sum_le (pushoff h).isBorderedSurface ?_
  have h₁ := h.numCircles_add_regionCount_le hfree
  have h₂ := h.two_mul_card_components_le hfree hL
  have h₄ := (pushoff h).four_mul_eulerChar_eq
  change 4 * FlagSurface.eulerChar _ _ _ = _ at h₄
  rw [pushoffKey]
  omega

end PatternedComplex.IsPushable

end NormalSurfaces.Knottedness
