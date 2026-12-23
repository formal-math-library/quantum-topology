/-
The cost of surfaces: crossings and twice the defect of the double.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.EdgeClasses
import Canon.Lemmas.NormalSurfaces.Knottedness.SubPattern
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Coorientation
import Canon.Lemmas.NormalSurfaces.Pattern.Birth

/-!
# The cost of a pattern

The double of a surface along its boundary is closed. Its defect, twice the components less the
Euler characteristic, is never negative and adds up over components, and so does the cost, the
crossings and twice that defect. For a connected surface with boundary the cost is four more than
the crossings less four times the Euler characteristic, so surfaces of least cost are the least
ones in that measure as well, and surfaces may be compared without asking for connectedness.

## Main definitions

* `PatternedComplex.Pattern.doubleDefect`, `PatternedComplex.Pattern.cost`.

## Main results

* `PatternedComplex.Pattern.cost_nonneg`, `PatternedComplex.Pattern.cost_eq_add`.
* `PatternedComplex.Pattern.cost_eq_of_isConnected`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

variable {C : PatternedComplex}

namespace Pattern

variable (P : C.Pattern)

/-- The defect of the double of the surface. -/
noncomputable def doubleDefect : ℤ :=
  FlagMove.defect (doublePerm P.arc) (doublePerm P.flipPoint)
    (doubleSwap P.gluePoint P.gluePoint_gluePoint)

/-- The crossings and twice the defect of the double. -/
noncomputable def cost : ℤ :=
  P.crossings + 2 * P.doubleDefect

/-- The defect of the double is not negative. -/
theorem doubleDefect_nonneg : 0 ≤ P.doubleDefect :=
  FlagMove.defect_nonneg P.isBorderedSurface.isFlagSurface_double

/-- The cost is not negative. -/
theorem cost_nonneg : 0 ≤ P.cost := by
  have := P.doubleDefect_nonneg
  unfold cost
  omega

/-- **The cost of a connected surface with boundary.** -/
theorem cost_eq_of_isConnected {P : C.Pattern} (h : P.IsConnected) {p : Point P.count}
    (hp : C.kind p.1 ≠ .glued) : P.cost = P.crossings + 4 - 4 * P.eulerChar := by
  have hfix := P.gluePoint_eq_self hp
  have hd := P.isBorderedSurface.isConnected_double h.flags hfix
  have hone : Nat.card (Quotient (FlagSurface.flagSetoid (doublePerm P.arc)
      (doublePerm P.flipPoint) (doubleSwap P.gluePoint P.gluePoint_gluePoint))) = 1 :=
    Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => by
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      exact Quotient.sound (hd _ _)⟩, ⟨Quotient.mk _ (p, false)⟩⟩
  have hχ : P.eulerChar = FlagSurface.eulerChar P.arc P.flipPoint P.gluePoint := rfl
  rw [cost, doubleDefect, FlagMove.defect, hone, P.isBorderedSurface.eulerChar_double, hχ]
  push_cast
  ring

/-- The rest of a union of components is one. -/
theorem IsPartition.compl {P : C.Pattern} {keep : Point P.count → Prop}
    (h : P.IsPartition keep) : P.IsPartition fun p => ¬ keep p :=
  ⟨fun p => not_congr (h.arc p), fun p => not_congr (h.flip p), fun p => not_congr (h.glue p)⟩

variable {P} {keep : Point P.count → Prop}

/-- The points of a part and of the rest make up all. -/
theorem count_eq_add (d : Fin C.size) :
    P.count d = partCount keep d + partCount (fun p => ¬ keep p) d := by
  classical
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (P.count d))))
    fun i => keep ⟨d, i⟩
  simpa [partCount, keptNumbers] using this.symm

/-- Crossings add up over unions of components. -/
theorem crossings_eq_add (h : P.IsPartition keep) :
    P.crossings = (part h).crossings + (part h.compl).crossings := by
  have e₁ := P.two_mul_crossings
  have e₂ := (part h).two_mul_crossings
  have e₃ := (part h.compl).two_mul_crossings
  rw [Finset.sum_congr rfl fun d _ => count_eq_add (keep := keep) d,
    Finset.sum_add_distrib] at e₁
  change _ = ∑ d with _, partCount keep d at e₂
  change _ = ∑ d with _, partCount (fun p => ¬ keep p) d at e₃
  omega

/-- The flags of the double of a part are those of the double over kept points. -/
theorem doubleDefect_part (h : P.IsPartition keep) {K : Set (Point P.count × Bool)}
    (hK : ∀ u, u ∈ K ↔ keep u.1) (h₀ : ∀ u, doublePerm P.arc u ∈ K ↔ u ∈ K)
    (h₁ : ∀ u, doublePerm P.flipPoint u ∈ K ↔ u ∈ K)
    (h₂ : ∀ u, doubleSwap P.gluePoint P.gluePoint_gluePoint u ∈ K ↔ u ∈ K) :
    (part h).doubleDefect = FlagMove.defect ((doublePerm P.arc).subtypePerm h₀)
      ((doublePerm P.flipPoint).subtypePerm h₁)
      ((doubleSwap P.gluePoint P.gluePoint_gluePoint).subtypePerm h₂) := by
  let e : Point (part h).count × Bool ≃ K :=
    Equiv.ofBijective (fun u => ⟨(oldPoint keep u.1, u.2), (hK _).2 (keep_oldPoint keep u.1)⟩)
      ⟨fun u v e => Prod.ext (oldPoint_injective keep (congrArg (fun x => x.1.1) e))
          (congrArg (fun x : K => x.1.2) e),
        fun ⟨⟨p, i⟩, hp⟩ => by
          obtain ⟨q, rfl⟩ := exists_oldPoint keep ((hK (p, i)).1 hp)
          exact ⟨(q, i), rfl⟩⟩
  refine FlagMove.defect_congr e (fun u => Subtype.ext ?_) (fun u => Subtype.ext ?_)
    fun u => Subtype.ext ?_
  · exact Prod.ext (oldPoint_partArc h u.1) rfl
  · exact Prod.ext (oldPoint_flipPoint h u.1) rfl
  · show ((oldPoint keep (doubleSwap (part h).gluePoint _ u).1, _) : Point P.count × Bool) =
      doubleSwap P.gluePoint _ (oldPoint keep u.1, u.2)
    have hg := oldPoint_gluePoint h u.1
    rw [doubleSwap_apply, doubleSwap_apply]
    by_cases hu : (part h).gluePoint u.1 = u.1
    · have hu' : P.gluePoint (oldPoint keep u.1) = oldPoint keep u.1 := by rw [← hg, hu]
      rw [if_pos hu, if_pos hu']
    · have hu' : P.gluePoint (oldPoint keep u.1) ≠ oldPoint keep u.1 := fun e =>
        hu (oldPoint_injective keep (hg.trans e))
      rw [if_neg hu, if_neg hu', hg]

/-- The defects of the doubles add up over unions of components. -/
theorem doubleDefect_eq_add (h : P.IsPartition keep) :
    P.doubleDefect = (part h).doubleDefect + (part h.compl).doubleDefect := by
  classical
  let K : Set (Point P.count × Bool) := {u | keep u.1}
  have h₂ : ∀ u, doubleSwap P.gluePoint P.gluePoint_gluePoint u ∈ K ↔ u ∈ K := fun u => by
    rw [doubleSwap_apply]
    split_ifs
    · exact Iff.rfl
    · exact h.glue u.1
  have h₀ : ∀ u, doublePerm P.arc u ∈ K ↔ u ∈ K := fun u => h.arc u.1
  have h₁ : ∀ u, doublePerm P.flipPoint u ∈ K ↔ u ∈ K := fun u => h.flip u.1
  rw [doubleDefect_part h (K := K) (fun _ => Iff.rfl) h₀ h₁ h₂,
    doubleDefect_part h.compl (K := Kᶜ) (fun _ => Iff.rfl)
      (FlagMove.apply_mem_compl_iff h₀) (FlagMove.apply_mem_compl_iff h₁)
      (FlagMove.apply_mem_compl_iff h₂)]
  exact FlagMove.defect_eq_add h₀ h₁ h₂

/-- **Costs add up over unions of components.** -/
theorem cost_eq_add (h : P.IsPartition keep) :
    P.cost = (part h).cost + (part h.compl).cost := by
  rw [cost, cost, cost, crossings_eq_add h, doubleDefect_eq_add h]
  push_cast
  ring

/-- A coorientation of the whole is one of a part. -/
theorem IsCoorientation.part {s : Point P.count → Bool} (hs : P.IsCoorientation s)
    (h : P.IsPartition keep) : (Pattern.part h).IsCoorientation (s ∘ oldPoint keep) where
  flip q := (congrArg s (oldPoint_flipPoint h q)).trans (hs.flip _)
  arc q := (congrArg s (oldPoint_partArc h q)).trans (hs.arc _)
  glue q hq := (congrArg s (oldPoint_gluePoint h q)).trans (hs.glue _ hq)

/-- Signed numbers add up over unions of components. -/
theorem signedCount_eq_add (h : P.IsPartition keep) (s : Point P.count → Bool) (d : Fin C.size) :
    P.signedCount s d = (part h).signedCount (s ∘ oldPoint keep) d +
      (part h.compl).signedCount (s ∘ oldPoint fun p => ¬ keep p) d := by
  classical
  have key : ∀ keep' : Point P.count → Prop,
      ∑ i : Fin (partCount keep' d), sideSign (s (oldPoint keep' ⟨d, i⟩)) =
        ∑ i ∈ keptNumbers keep' d, sideSign (s ⟨d, i⟩) := fun keep' => by
    show ∑ i : Fin (partCount keep' d),
      sideSign (s ⟨d, (keptNumbers keep' d).orderEmbOfFin rfl i⟩) = _
    conv_rhs => rw [← Finset.image_orderEmbOfFin_univ (keptNumbers keep' d) rfl,
      Finset.sum_image fun a _ b _ e => ((keptNumbers keep' d).orderEmbOfFin rfl).injective e]
    rfl
  show ∑ i, sideSign (s ⟨d, i⟩) =
      ∑ i : Fin (partCount keep d), sideSign (s (oldPoint keep ⟨d, i⟩)) +
    ∑ i : Fin (partCount (fun p => ¬ keep p) d),
      sideSign (s (oldPoint (fun p => ¬ keep p) ⟨d, i⟩))
  rw [key, key, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => keep ⟨d, i⟩)]
  simp [keptNumbers]

/-- A surface of non-zero class has a part of non-zero class, of whichever two it is made up. -/
theorem not_isNull_part_or {s : Point P.count → Bool} (hn : ¬ C.IsNull (P.signedCount s))
    (h : P.IsPartition keep) :
    ¬ C.IsNull ((part h).signedCount (s ∘ oldPoint keep)) ∨
      ¬ C.IsNull ((part h.compl).signedCount (s ∘ oldPoint fun p => ¬ keep p)) := by
  by_contra hc
  obtain ⟨h₁, h₂⟩ := not_or.1 hc
  refine hn ?_
  rw [show P.signedCount s = _ + _ from funext (signedCount_eq_add h s)]
  exact (not_not.1 h₁).add (not_not.1 h₂)

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
