/-
The part of the Euler characteristic and of the crossings of a pushed surface that is linear.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.EdgeClasses
import Canon.Lemmas.NormalSurfaces.Knottedness.Pushoff

/-!
# The key of a pushed surface

Four times the points less the sides of a surface is linear in its numbers of points. With the
regions of the pushed set less its inner edges in place of the curves this gives the key of a
pushed surface: the value of minus four times the Euler characteristic plus the crossings that the
set of regions itself would have.

## Main definitions

* `PatternedComplex.linKey`: four times points less sides, from the numbers of points.
* `PatternedComplex.regionCount`, `PatternedComplex.innerEdgeEnds`: the regions of a set of darts
  and the darts of its inner edges.
* `PatternedComplex.pushoffKey`: the key.

## Main results

* `PatternedComplex.Pattern.four_mul_eulerChar_eq`: the Euler characteristic through the key.
* `PatternedComplex.linKey_eq_neg`: the key of points on edges of the boundary.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable (C : PatternedComplex)

/-- Four times the points less the sides of a surface with given numbers of points. -/
noncomputable def linKey (g : Fin C.size → ℕ) : ℤ :=
  4 * ∑ d ∈ C.edgeReps, (g d : ℤ) - (∑ d, (g d : ℤ) + ∑ d with C.kind d ≠ .glued, (g d : ℤ))

/-- The number of regions of a set of whole regions. -/
noncomputable def regionCount (L : Finset (Fin C.size)) : ℕ :=
  Nat.card (Quotient ((Perm.SameCycle.setoid C.next).comap (Subtype.val : {d // d ∈ L} → _)))

/-- The darts of the edges with the set on both sides: two for each. -/
noncomputable def innerEdgeEnds (L : Finset (Fin C.size)) : ℕ :=
  (L.filter fun d => C.flip d ∈ L).card

variable {C}

/-- The key of the surface parallel to a set of regions: crossings less four times points, sides
and regions in their signs, plus four for each inner edge of the set. -/
noncomputable def pushoffKey {L : Finset (Fin C.size)} (h : C.IsPushable L) : ℤ :=
  ((pushoff h).crossings : ℤ) - C.linKey (pushoff h).count - 4 * C.regionCount L +
    2 * C.innerEdgeEnds L

/-- A set of whole regions holds all darts of a region or none. -/
theorem IsPushable.mem_iff_of_sameRegion {L : Finset (Fin C.size)}
    (h : C.IsPushable L) {d e : Fin C.size}
    (hde : C.SameRegion d e) : e ∈ L ↔ d ∈ L := by
  obtain ⟨n, rfl⟩ := hde.exists_nat_pow_eq
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, h.next_mem, ih ⟨n, by simp⟩]

/-- The key of numbers of points is additive. -/
theorem linKey_add (f g : Fin C.size → ℕ) : C.linKey (f + g) = C.linKey f + C.linKey g := by
  simp only [linKey, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib]
  ring

namespace Pattern

/-- The Euler characteristic from the key and the curves. -/
theorem four_mul_eulerChar_eq (P : C.Pattern) :
    4 * P.eulerChar = C.linKey P.count + 4 * numCircles P.arc P.flipPoint := by
  rw [four_mul_eulerChar, linKey]

end Pattern

/-- Numbers on edges of the boundary: an edge has two darts outside the glued regions. -/
theorem two_mul_sum_edgeReps {g : Fin C.size → ℕ}
    (hg : ∀ d e, circleSetoid C.flip C.glue d e → g d = g e)
    (hb : ∀ d, g d ≠ 0 → ∃ e, circleSetoid C.flip C.glue d e ∧ C.kind e ≠ .glued) :
    2 * ∑ d ∈ C.edgeReps, g d = ∑ d with C.kind d ≠ .glued, g d := by
  classical
  let rep : Fin C.size → Fin C.size := fun d =>
    (Quotient.mk (circleSetoid C.flip C.glue) d).out
  have hrep : ∀ d, circleSetoid C.flip C.glue (rep d) d := fun d =>
    Quotient.exact (Quotient.out_eq (Quotient.mk (circleSetoid C.flip C.glue) d))
  conv_rhs => rw [← Finset.sum_fiberwise_of_maps_to (t := C.edgeReps) (g := rep)
    (fun d _ => Finset.mem_image.2 ⟨d, Finset.mem_univ _, rfl⟩)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨r₀, -, hr₀⟩ := Finset.mem_image.1 hr
  have hrr : rep r = r := by
    show (Quotient.mk _ r).out = r
    rw [← hr₀, Quotient.out_eq]
  have hconst : ∀ d ∈ (Finset.univ.filter fun d => C.kind d ≠ .glued).filter (fun d => rep d = r),
      g d = g r := fun d hd => (hg _ _ (hrep d)).symm.trans (by rw [(Finset.mem_filter.1 hd).2])
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  rcases Nat.eq_zero_or_pos (g r) with h0 | hpos
  · rw [h0, Nat.mul_zero, Nat.mul_zero]
  obtain ⟨e, hre, he⟩ := hb r hpos.ne'
  have hfix := C.glue_eq_self he
  refine congrArg (· * g r) (Eq.symm ?_)
  suffices h : (Finset.univ.filter fun d => C.kind d ≠ .glued).filter (fun d => rep d = r) =
      {e, chainEnd C.flip C.glue C.flip_flip C.flip_ne C.glue_glue e} by
    rw [h, Finset.card_pair (chainEnd_ne C.flip_flip C.flip_ne C.glue_glue hfix).symm]
  have hrep_eq : ∀ d, rep d = r ↔ circleSetoid C.flip C.glue e d := fun d => by
    refine ⟨fun h => Setoid.trans' _ (Setoid.symm' _ hre) (h ▸ hrep d), fun h => ?_⟩
    rw [← hrr]
    exact congrArg Quotient.out (Quotient.sound (Setoid.symm' _ (Setoid.trans' _ hre h)))
  ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrep_eq, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hd, hed⟩
    exact eq_or_eq_chainEnd C.flip_flip C.flip_ne C.glue_glue hfix (C.glue_eq_self hd) hed
  · rintro (rfl | rfl)
    · exact ⟨he, Setoid.refl' _ _⟩
    · exact ⟨fun hk => (C.glue_ne_iff _).2 hk
        (apply_chainEnd C.flip_flip C.flip_ne C.glue_glue hfix),
        circleSetoid_chainEnd C.flip_flip C.flip_ne C.glue_glue hfix⟩

/-- The key of numbers on edges of the boundary is minus their sum in the glued regions. -/
theorem linKey_eq_neg {g : Fin C.size → ℕ}
    (hg : ∀ d e, circleSetoid C.flip C.glue d e → g d = g e)
    (hb : ∀ d, g d ≠ 0 → ∃ e, circleSetoid C.flip C.glue d e ∧ C.kind e ≠ .glued) :
    C.linKey g = -∑ d with C.kind d = .glued, (g d : ℤ) := by
  classical
  have h := congrArg (Nat.cast : ℕ → ℤ) (two_mul_sum_edgeReps hg hb)
  push_cast at h
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun d => C.kind d = .glued) fun d => (g d : ℤ)
  rw [linKey]
  linarith

end NormalSurfaces.Knottedness.PatternedComplex
