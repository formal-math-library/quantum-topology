/-
A planar composition of complexes read in the other direction.
-/
import Canon.Khovanov.ColouredTangle

/-!
# Complexes read in the other direction

A complex with rising differentials is read with falling ones by negating its degrees
(`BarNatan.readAlong`).  This commutes with the operation of a planar arc diagram on complexes.

## Main results

* `FurtherTheory.CobordismDual.nonempty_readAlong_boundedAboveOperation_iso`: this isomorphism.
-/

namespace FurtherTheory

namespace CobordismDual

open BarNatan CategoryTheory Limits

/-- Reading degrees in the other direction twice changes nothing. -/
theorem next_mul_next {c : ComplexShape ℤ} (hc : StepsByOne c) (p : ℤ) :
    c.next 0 * (c.next 0 * p) = p := by
  rcases hc with rfl | rfl <;> simp

universe v v' u u'

section Slot

variable {A : Type u} [Category.{v} A] [Preadditive A] {c : ComplexShape ℤ} {hc : StepsByOne c}
  {K : CochainComplex (Mat_ A) ℤ}

/-- The summand of a complex that a summand of the complex read along `c` is. -/
noncomputable def unread (x : ComplexSummand (readAlong hc K)) : ComplexSummand K :=
  ⟨⟨c.next 0 * x.1.1, x.1.2⟩, x.2⟩

/-- Different summands of the complex read along `c` are different summands of the complex. -/
theorem unread_injective : Function.Injective (unread (hc := hc) (K := K)) := by
  rintro ⟨⟨p, hp⟩, x⟩ ⟨⟨q, hq⟩, y⟩ h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj h
  obtain rfl : p = q := by
    have h3 : c.next 0 * p = c.next 0 * q := congrArg Subtype.val h1
    rw [← next_mul_next hc p, h3, next_mul_next hc]
  obtain rfl := eq_of_heq h2
  rfl

/-- The identities of the summands do not depend on the direction of reading. -/
theorem summandId_readAlong (x y : ComplexSummand (readAlong hc K)) :
    summandId (readAlong hc K) x y = summandId K (unread x) (unread y) := by
  classical
  by_cases h : x = y
  · subst h
    rw [summandId, summandId, dif_pos rfl, dif_pos rfl]
    rfl
  · rw [summandId, summandId, dif_neg h, dif_neg fun e => h (unread_injective e)]
    rfl

end Slot

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
variable {C' : Type u'} [Category.{v'} C'] [Preadditive C'] {c : ComplexShape ℤ}

/-- **An operation on complexes read along `c`** is the result of the operation read along `c`. -/
theorem nonempty_readAlong_boundedAboveOperation_iso {F : (∀ i, C i) ⥤ C'} (hF : IsSlotAdditive F)
    (hc : StepsByOne c) (Ω : ∀ i, CochainComplex (Mat_ (C i)) ℤ) (hΩ : ∀ i, boundedAbove (Ω i))
    (hΩ' : ∀ i, boundedAbove (readAlong hc (Ω i))) :
    Nonempty (boundedAboveOperation F hF hc (fun i => readAlong hc (Ω i)) hΩ' ≅
      readAlong hc (boundedAboveOperation F hF (Or.inl rfl) Ω hΩ)) := by
  classical
  have hsum : ∀ x : ∀ i, ComplexSummand (readAlong hc (Ω i)), ∑ i, ((unread (x i)).1 : ℤ) =
      c.next 0 * ∑ i, ((x i).1 : ℤ) := fun x => (Finset.mul_sum _ _ _).symm
  refine ⟨HomologicalComplex.isoOfSummandCorrespondence
    (T := fun r => AboveIndex Ω (c.next 0 * r))
    (O := fun r t => F.obj fun i => ((Ω i).X (t.1 i).1).X (t.1 i).2)
    (fun r b => ⟨fun i => unread (b.1 i), (hsum b.1).trans (congrArg _ b.2)⟩) (fun r t => t)
    (fun r x y h => Subtype.ext (funext fun i => unread_injective
      (congrFun (congrArg Subtype.val h) i)))
    (fun r => Function.injective_id) (fun r b => Iso.refl _)
    (fun r t => Iso.refl _) (fun r t ht => ?_) (fun r t ht => absurd rfl (ht t))
    (fun r s t t' => aboveEntry F Ω t.1 t'.1)
    (fun r s hrs x y => ?_) (fun r s hrs t t' => ?_)⟩
  · let x : ∀ i, ComplexSummand (readAlong hc (Ω i)) := fun i =>
      ⟨⟨c.next 0 * (t.1 i).1, by
        change ¬ IsZero ((Ω i).X (c.next 0 * (c.next 0 * (t.1 i).1)))
        rw [next_mul_next hc]
        exact (t.1 i).1.2⟩, cast (by
          change _ = ((Ω i).X (c.next 0 * (c.next 0 * (t.1 i).1))).ι
          rw [next_mul_next hc]) (t.1 i).2⟩
    have hx : ∀ i, unread (x i) = t.1 i := fun i => by
      refine Sigma.ext (Subtype.ext (next_mul_next hc _)) ?_
      exact cast_heq _ _
    refine absurd (Subtype.ext (funext hx)) (ht ⟨x, ?_⟩)
    rw [← next_mul_next hc (∑ i, ((x i).1 : ℤ)), ← hsum, Finset.sum_congr rfl fun i _ =>
      congrArg (fun z : ComplexSummand (Ω i) => (z.1 : ℤ)) (hx i), t.2, next_mul_next hc]
  · refine (Category.comp_id _).trans ((boundedAboveOperation_d_eq hF hc _ x y).trans
      (Eq.trans ?_ (Category.id_comp _).symm))
    refine Finset.sum_congr rfl fun i _ => ?_
    refine congrArg₂ (· • ·) ?_ (congrArg F.map (funext fun l => ?_))
    · refine congrArg (fun n : ℕ => (-1 : ℤ) ^ n) ?_
      have h : (c.next 0).natAbs = 1 := by rcases hc with rfl | rfl <;> simp
      refine Eq.trans ?_ (congrArg Int.natAbs (Finset.mul_sum _ _ _))
      rw [Int.natAbs_mul, h, one_mul]
    · by_cases hl : l = i
      · subst hl
        exact (if_pos rfl).trans (if_pos rfl).symm
      · exact ((if_neg hl).trans (summandId_readAlong _ _)).trans (if_neg hl).symm
  · exact (Category.comp_id _).trans ((boundedAboveOperation_d_eq hF (Or.inl rfl) hΩ t t').trans
      (Category.id_comp _).symm)

end CobordismDual

end FurtherTheory
