import Canon.Lemmas.Links3.Proofs.PolyhedralGluing.PatternedComplex
import Canon.Lemmas.NormalSurfaces.Knottedness.CarrierBlow
import Canon.Published3.PolyhedralGluing.Weight

/-!
# Carriers as systems of discs

A carrier in a patterned cell complex is an official system of discs.  Its weights that solve the
matching equations are the official solutions, and the pattern that such a weight gives is made of
the parallel copies of the discs.

## Main statements

* `Published3.Links.Carrier.pairWeight_eq`: numbers of arcs.
* `Published3.Links.Carrier.solvesMatching_iff`: the matching equations.
* `Published3.Links.Carrier.isParallelCopies_iff`: parallel copies.
-/

open NormalSurfaces.Knottedness PatternedComplex

namespace Published3.Links.Carrier

variable {C : PatternedComplex} (R : C.Carrier)

/-- The discs of a carrier. -/
def discSystem : (Links.PatternedComplex.gluing C).DiscSystem where
  count := R.count
  arc := R.arc
  count_flip := R.count_flip
  arc_arc := R.isArcSystem.arc_arc
  arc_ne := R.arc_ne
  sameCycle_arc := R.isArcSystem.sameRegion
  passes_arc := R.isArcSystem.between

/-- The other side of a point of a carrier. -/
theorem reverse_flip (p : Point R.count) : PolyhedralGluing.Crossing.reverse
    (Links.PatternedComplex.gluing C).flip (discSystem R).count_flip p = R.flipPoint p :=
  Point.ext_val (R.flipPoint_fst p).symm <| by
    rw [R.flipPoint_val, Nat.sub_sub, add_comm]
    exact Fin.val_rev p.2

/-- A weight is a number for each disc. -/
theorem isWeight_iff (w : Point R.count → ℕ) :
    R.IsWeight w ↔ ∃ x : (discSystem R).Disc → ℕ, w = fun p => x ((discSystem R).disc p) := by
  refine ⟨fun h => ⟨Quot.lift w ?_, rfl⟩, ?_⟩
  · rintro p _ (rfl | rfl)
    · exact (h.arc p).symm
    · exact (h.flip p).symm.trans (congrArg w (reverse_flip R p).symm)
  · rintro ⟨x, rfl⟩
    exact ⟨fun p => congrArg x (Quot.sound (.inl rfl)).symm,
      fun p => congrArg x (Quot.sound (.inr (reverse_flip R p).symm)).symm⟩

variable {R}

/-- **The number of arcs** between two darts, for a number of copies of each disc. -/
theorem pairWeight_eq (x : (discSystem R).Disc → ℕ) (d e : Fin C.size) :
    R.pairWeight (fun p => x ((discSystem R).disc p)) d e = (discSystem R).arcWeight x d e :=
  rfl

/-- **The matching equations.** A weight solves them exactly when it is a number of copies for each
disc which solves the official equations. -/
theorem solvesMatching_iff (w : Point R.count → ℕ) : R.SolvesMatching w ↔
    ∃ x ∈ (discSystem R).matchingSolutions ℕ, w = fun p => x ((discSystem R).disc p) := by
  constructor
  · rintro ⟨h, hm⟩
    obtain ⟨x, rfl⟩ := (isWeight_iff R w).1 h
    exact ⟨x, fun d e hd => (hm d ((C.glue_ne_iff d).1 hd) e).symm, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(isWeight_iff R _).2 ⟨x, rfl⟩, fun d hd e => (hx d e ((C.glue_ne_iff d).2 hd)).symm⟩

/-- In a system of parallel copies the crossings on a dart over given crossings of the carrier are
counted by the numbers of copies. -/
theorem card_filter_eq_sum {w : Point R.count → ℕ} {count : Fin C.size → ℕ}
    {π : Point count → Point R.count} (h₁ : ∀ p, (π p).1 = p.1)
    (h₂ : ∀ q, Nat.card {p // π p = q} = w q) (d : Fin C.size) (P : Point R.count → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun i : Fin (count d) => P (π ⟨d, i⟩)).card =
      ∑ i with P ⟨d, i⟩, w ⟨d, i⟩ := by
  have hf : ∀ j : Fin (count d), ∃ i, π ⟨d, j⟩ = ⟨d, i⟩ := fun j =>
    ⟨(π ⟨d, j⟩).2.cast (by rw [h₁]), Point.ext_val (h₁ _) rfl⟩
  choose f hf using hf
  simp only [hf]
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ.filter fun i => P ⟨d, i⟩)
    fun j hj => by simpa using hj]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← h₂, Finset.filter_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (.ofBijective (fun j => ⟨⟨d, j.1⟩, by rw [hf, j.2.2]⟩)
    ⟨fun j k h => ?_, ?_⟩)
  · exact Subtype.ext (by simpa using congrArg Subtype.val h)
  · rintro ⟨⟨e, j⟩, hj⟩
    obtain rfl : e = d := (h₁ _).symm.trans (congrArg Sigma.fst hj)
    have hji : f j = i := by simpa [hf] using hj
    exact ⟨⟨j, by simpa [hji] using hi⟩, rfl⟩

/-- **Parallel copies.** A system of discs is made of the given numbers of parallel copies exactly
when it has the crossings and the arcs of the pattern of the weight. -/
theorem isParallelCopies_iff {x : (discSystem R).Disc → ℕ}
    (h : R.SolvesMatching fun p => x ((discSystem R).disc p))
    (S : (Links.PatternedComplex.gluing C).DiscSystem) :
    (discSystem R).IsParallelCopies x S ↔
      (⟨S.count, S.arc⟩ : Σ c : Fin C.size → ℕ, Point c → Point c) =
        ⟨(Carrier.blow h).count, (Carrier.blow h).arc⟩ := by
  constructor
  · rintro ⟨π, h₁, -, h₃, h₄⟩
    obtain ⟨count, arc, hf, haa, hne, hsc, hpa⟩ := S
    have hcard := card_filter_eq_sum (w := fun p => x ((discSystem R).disc p)) h₁ h₄
    obtain rfl : count = R.blownCount fun p => x ((discSystem R).disc p) := funext fun d => by
      simpa [Carrier.blownCount] using hcard d fun _ => True
    have harc : ∀ p, (R.arc (π p)).1 = (arc p).1 := fun p =>
      (congrArg Sigma.fst (h₃ p)).symm.trans (h₁ _)
    have ha : IsArcSystem (Function.Involutive.toPerm arc haa) :=
      ⟨haa, hsc, hpa, fun p hp => R.isArcSystem.dart_ne (π p)
        ((harc p).trans (hp.trans (h₁ p).symm))⟩
    obtain rfl : arc = Carrier.blownArc h.toIsWeight := funext fun p =>
      ha.eq_of_arcNumber (Carrier.isArcSystem_blownArc _) p fun d _ e => by
        rw [Carrier.arcNumber_blownArc, arcNumber, Carrier.pairWeight,
          ← hcard d fun q => (R.arc q).1 = e]
        exact congrArg _ (Finset.filter_congr fun i _ => by rw [harc]; rfl)
    rfl
  · intro hS
    obtain ⟨count, arc, hf, haa, hne, hsc, hpa⟩ := S
    obtain ⟨rfl, hS⟩ := Sigma.mk.inj_iff.1 hS
    obtain rfl := eq_of_heq hS
    let E := R.copyPoint fun p => x ((discSystem R).disc p)
    refine ⟨fun p => (E.symm p).1, fun p => ?_, fun d i j hij => ?_, fun p => ?_, fun q => ?_⟩
    · obtain ⟨y, rfl⟩ := E.surjective p
      exact congrArg (fun z => z.1.1) (E.symm_apply_apply y)
    · obtain ⟨⟨p, a⟩, hp⟩ := E.surjective ⟨d, i⟩
      obtain ⟨⟨q, b⟩, hq⟩ := E.surjective ⟨d, j⟩
      change (E.symm ⟨d, i⟩).1.2.1 ≤ (E.symm ⟨d, j⟩).1.2.1
      rw [← hp, ← hq, E.symm_apply_apply, E.symm_apply_apply]
      by_contra hlt
      have h1 := R.copyPoint_lt (fun p => x ((discSystem R).disc p))
        ((congrArg Sigma.fst hq).trans (congrArg Sigma.fst hp).symm) (not_le.1 hlt) b a
      change (E ⟨q, b⟩).2.1 < (E ⟨p, a⟩).2.1 at h1
      rw [hp, hq] at h1
      exact h1.not_ge hij
    · obtain ⟨⟨p, c⟩, rfl⟩ := E.surjective p
      change (E.symm ((Carrier.blow h).arc (E ⟨p, c⟩))).1 = R.arc (E.symm (E ⟨p, c⟩)).1
      rw [Carrier.blow_arc_copyPoint, E.symm_apply_apply, E.symm_apply_apply]
    · exact (Nat.card_congr ((E.symm.subtypeEquiv fun _ => Iff.rfl).trans
        (Equiv.sigmaSubtype q))).trans (Nat.card_fin _)

end Published3.Links.Carrier
