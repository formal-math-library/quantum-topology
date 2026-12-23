/-
Neck cutting for a tube between two circles at the bottom.
-/
import Canon.Lemmas.BarNatan.DottedSpan
import Canon.Models.FurtherTheory.CobordismDual.Reflect

/-!
# The neck-cutting relation upside down

The local relation cuts a tube between two new loops at the top of a product cobordism.  The
relation for a tube between two loops at the bottom follows, by cutting next to one of them.

## Main results

* `FurtherTheory.CobordismDual.homMk_lowNeck`: a tube between two loops at the bottom is the sum of
  the two pairs of disks of which one has a dot.
-/

namespace FurtherTheory

namespace CobordismDual

open BarNatan BarNatan.Cobordism CategoryTheory

variable {k : ℕ} {O : Smoothing k}

/-- The component of a cap cobordism turned upside down through a port. -/
def lowLabel (O : Smoothing k) (f : Fin 2 → Fin 2) (p : Port (O.addLoops 2) O) :
    Fin k ⊕ O.Loop ⊕ Fin 2 :=
  capLabel O f (swapPort (O.addLoops 2) O p)

/-- A port of a cap cobordism turned upside down is a new loop, or it lies on a component of the
product cobordism. -/
theorem lowPort_cases (p : Port (O.addLoops 2) O) :
    (∃ j, p = newPort O O j) ∨
      (∀ f, lowLabel O f p = lowLabel O id p ∧ ∀ j, lowLabel O f p ≠ Sum.inr (Sum.inr j)) ∧
        ∀ g : Fin 2 → ℕ, capGenus O id g (swapPort (O.addLoops 2) O p) = 0 := by
  rcases p with i | m | l
  · exact Or.inr ⟨fun f => ⟨rfl, fun j h => by cases h⟩, fun g => rfl⟩
  · rcases O.addLoops_cases m with ⟨l, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inr ⟨fun f => ⟨rfl, fun j h => by cases h⟩, fun g => rfl⟩
    · exact Or.inl ⟨j, rfl⟩
  · exact Or.inr ⟨fun f => ⟨rfl, fun j h => by cases h⟩, fun g => rfl⟩

/-- The product cobordism together with a tube between two further loops at the bottom. -/
abbrev lowNeck (O : Smoothing k) : DottedCobordism (O.addLoops 2) O :=
  reflectDot (DottedCobordism.neck O)

/-- Cutting the tube next to its first circle puts its two circles on different sides. -/
theorem splitLabel_newPort (j : Fin 2) :
    (lowNeck O).splitLabel (newPort O O 0) (newPort O O j) = Sum.inl (decide (j = 0)) := by
  unfold DottedCobordism.splitLabel
  rw [if_pos (show (lowNeck O).rel.r (newPort O O 0) (newPort O O j) from
    show capLabel O _ _ = capLabel O _ _ from rfl)]
  refine congrArg Sum.inl (decide_eq_decide.2 ?_)
  change (Sum.inl (O.newLoop 0) : (O.addLoops 2).Loop ⊕ O.Loop) = Sum.inl (O.newLoop j) ↔ _
  constructor
  · intro h
    exact (Sum.inr_injective (Sum.inl_injective h)).symm
  · rintro rfl
    rfl

/-- Cutting the tube leaves the components of the product cobordism as they are. -/
theorem splitLabel_of_ne {p : Port (O.addLoops 2) O}
    (hp : ∀ f j, lowLabel O f p ≠ Sum.inr (Sum.inr j)) :
    (lowNeck O).splitLabel (newPort O O 0) p = Sum.inr ((lowNeck O).toCobordism.cls p) :=
  if_neg fun h => hp (fun _ => 0) 0 (show lowLabel O _ _ = lowLabel O _ _ from h).symm

/-- Cutting the tube next to its first circle and closing both sides by disks leaves disks. -/
theorem capOff_cutCircle_lowNeck (d : Fin 2 → ℕ) :
    ((lowNeck O).cutCircle (newPort O O 0)).capOff d = reflectDot (DottedCobordism.caps O d) := by
  let N := lowNeck O
  have hlab : ∀ p, (N.cutLabel (newPort O O 0)) (oldPort 2 p) = N.splitLabel (newPort O O 0) p :=
    N.cutLabel_oldPort (newPort O O 0)
  have hne : ∀ (j : Fin 2) (p : Port (O.addLoops 2) O),
      (∀ f j, lowLabel O f p ≠ Sum.inr (Sum.inr j)) →
        N.splitLabel (newPort O O 0) p ≠ Sum.inl (decide (j = 0)) := fun j p hp h => by
    rw [splitLabel_of_ne hp] at h
    exact Sum.inr_ne_inl h
  have hdec : ∀ i j : Fin 2, (Sum.inl (decide (i = 0)) :
      Bool ⊕ Finset (Port (O.addLoops 2) O)) = Sum.inl (decide (j = 0)) ↔ i = j := fun i j => by
    rw [Sum.inl.injEq]
    revert i j
    decide
  refine DottedCobordism.ext' (fun p q => ?_) (fun p => ?_) (fun p => ?_) ?_
  · change N.cutLabel _ (oldPort 2 p) = N.cutLabel _ (oldPort 2 q) ↔
      lowLabel O id p = lowLabel O id q
    rw [hlab, hlab]
    rcases lowPort_cases p with ⟨i, rfl⟩ | ⟨hp, -⟩ <;>
      rcases lowPort_cases q with ⟨j, rfl⟩ | ⟨hq, -⟩
    · rw [splitLabel_newPort, splitLabel_newPort, hdec]
      exact ⟨fun h => h ▸ rfl, fun h => Sum.inr_injective (Sum.inr_injective h)⟩
    · rw [splitLabel_newPort]
      exact ⟨fun h => absurd h.symm (hne i q fun f => (hq f).2),
        fun h => absurd h.symm ((hq id).2 i)⟩
    · rw [splitLabel_newPort]
      exact ⟨fun h => absurd h (hne j p fun f => (hp f).2), fun h => absurd h ((hp id).2 j)⟩
    · rw [splitLabel_of_ne fun f => (hp f).2, splitLabel_of_ne fun f => (hq f).2, Sum.inr.injEq,
        ← (hp fun _ => 0).1, ← (hq fun _ => 0).1]
      exact (cls_eq_iff_mem N.toCobordism).trans ((mem_cls _).trans
        ⟨fun h => (N.rel.symm h : _), fun h => N.rel.symm h⟩)
  · change N.cutGenus _ (N.cutLabel _ (oldPort 2 p)) = 0
    rw [hlab]
    have hg : ∀ q, N.genus q = 0 := by
      rintro (i | m | l)
      · rfl
      · rcases O.addLoops_cases m with ⟨l, rfl⟩ | ⟨j, rfl⟩ <;> rfl
      · rfl
    rcases N.splitLabel (newPort O O 0) p with b | K
    · exact (congrArg (ite _ 0) (hg _)).trans (ite_self 0)
    · exact Finset.sup_eq_bot_iff _ _ |>.2 fun q _ => hg q
  · change N.cutDots _ (N.cutLabel _ (oldPort 2 p)) + ∑ j ∈ Finset.univ.filter (fun j =>
        newPort (O.addLoops 2) O j ∈
          (N.cutCircle (newPort O O 0)).toCobordism.cls (oldPort 2 p)), d j =
      capGenus O id d (swapPort (O.addLoops 2) O p)
    have h0 : N.cutDots (newPort O O 0) (N.cutLabel (newPort O O 0) (oldPort 2 p)) = 0 := by
      rw [hlab]
      rcases N.splitLabel (newPort O O 0) p with b | K
      · exact ite_self 0
      · exact Finset.sup_eq_bot_iff _ _ |>.2 fun _ _ => rfl
    have hmem : ∀ j : Fin 2, newPort (O.addLoops 2) O j ∈
        (N.cutCircle (newPort O O 0)).toCobordism.cls (oldPort 2 p) ↔
          N.splitLabel (newPort O O 0) p = Sum.inl (decide (j = 0)) := fun j => by
      rw [mem_cls, ← hlab]
      exact Iff.rfl
    rw [h0, zero_add, Finset.filter_congr fun j _ => hmem j]
    rcases lowPort_cases p with ⟨i, rfl⟩ | ⟨hp, hp'⟩
    · rw [splitLabel_newPort, Finset.filter_congr fun j _ => hdec i j, Finset.filter_eq,
        if_pos (Finset.mem_univ i), Finset.sum_singleton]
      rfl
    · rw [hp' d, Finset.filter_false_of_mem fun j _ => hne j p fun f => (hp f).2, Finset.sum_empty]
  · change (0 : Multiset (ℕ × ℕ)) + Multiset.map _ (Finset.filter _ _).val = 0
    rw [Finset.filter_false_of_mem, zero_add]
    · rfl
    intro K hK h
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hK
    rcases exists_oldPort_or_newPort p with ⟨y, rfl⟩ | ⟨j, rfl⟩
    · exact h y ((mem_cls _).2 ((N.cutCircle _).rel.refl _))
    · refine h (newPort O O j) ((mem_cls _).2 ?_)
      change N.cutLabel _ (newPort (O.addLoops 2) O j) = N.cutLabel _ (oldPort 2 (newPort O O j))
      rw [hlab, splitLabel_newPort]
      rfl

variable (R : Type) [CommRing R]

/-- **Neck cutting at the bottom**: a tube between two loops at the bottom is the sum of the two
pairs of disks of which one has a dot. -/
theorem homMk_lowNeck (O : Smoothing k) :
    Cob3Dotl.homMk R (lowNeck O) =
      Cob3Dotl.homMk R (reflectDot (DottedCobordism.caps O ![1, 0])) +
        Cob3Dotl.homMk R (reflectDot (DottedCobordism.caps O ![0, 1])) := by
  have h := Cob3Dotl.homMk_neckOff (R := R) ((lowNeck O).cutCircle (newPort O O 0))
  rwa [DottedCobordism.neckOff_cutCircle, capOff_cutCircle_lowNeck, capOff_cutCircle_lowNeck] at h

end CobordismDual

end FurtherTheory
