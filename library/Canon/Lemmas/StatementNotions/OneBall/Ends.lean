/-
Homeomorphisms of intervals preserve the ends.
-/
import Canon.StatementNotions.OneBall

/-!
# The ends of intervals

An increasing homeomorphism of intervals maps the first end to the first end and the last end to the
last end; an increasing embedding of the unit interval determines the interval that it is onto.

## Main results

* `PLBlob.OneBall.map_first`, `PLBlob.OneBall.map_last`: homeomorphisms preserve the ends.
* `PLBlob.OneBall.eq_of_forall_eq`: homeomorphisms with the same values have the same target.
* `PLBlob.exists_embedding`: homeomorphisms to parts of the unit interval are embeddings.
-/

open CategoryTheory Set Simplicial

namespace PLBlob

namespace OneBall

variable {J J' J'' : OneBall}

theorem map_first (f : J ⟶ J') : f.1 J.first = J'.first := FurtherNotions.Interval.map_first f

theorem map_last (f : J ⟶ J') : f.1 J.last = J'.last := by
  obtain ⟨x, hx⟩ := EquivLike.surjective f.1 J'.last
  exact le_antisymm (f.1 J.last).2.2 (hx.ge.trans (f.2 x.2.2))

@[ext] theorem hom_ext {f g : J ⟶ J'} (h : ∀ x, f.1 x = g.1 x) : f = g :=
  Subtype.ext (PLHomeo.ext h)

/-- The inverse of an increasing homeomorphism is increasing. -/
theorem monotone_symm (f : J ⟶ J') : Monotone f.1.symm := fun x y hxy =>
  (f.2.strictMono_of_injective (EquivLike.injective f.1)).le_iff_le.1 (by simpa using hxy)

/-- Every map of intervals is an isomorphism. -/
theorem isIso (f : J ⟶ J') : IsIso f :=
  ⟨⟨f.1.symm, monotone_symm f⟩, hom_ext f.1.symm_apply_apply, hom_ext f.1.apply_symm_apply⟩

/-- Homeomorphisms from an interval that have the same values have the same target. -/
theorem eq_of_forall_eq {f : J ⟶ J'} {g : J ⟶ J''} (h : ∀ x, (f.1 x : ℝ) = g.1 x) : J' = J'' := by
  refine Subtype.ext (NonemptyInterval.ext (Prod.ext ?_ ?_))
  · have := h J.first
    rwa [map_first, map_first] at this
  · have := h J.last
    rwa [map_last, map_last] at this

end OneBall

/-- A homeomorphism of the unit interval to a part of it that fixes the points of `T` is a vertex of
the simplicial monoid of embeddings. -/
theorem exists_embedding {T : Set (Icc (0 : ℝ) 1)} {a b : ℝ} (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ 1)
    (f : OneBall.unit ⟶ .mk hab) (hf : ∀ x ∈ T, (f.1 x : ℝ) = x) :
    ∃ φ : (embeddings T) _⦋0⦌, ∀ p (x : Icc (0 : ℝ) 1), (φ.1 p x : ℝ) = f.1 x :=
  ⟨⟨fun _ x => ⟨f.1 x, ha.trans (f.1 x).2.1, (f.1 x).2.2.trans hb⟩,
    ((isPL_iff_val fun _ => rfl).1 f.1.isPL).isPLFamily,
    fun _ => f.2.strictMono_of_injective (EquivLike.injective f.1),
    fun _ x hx => Subtype.ext (hf x hx)⟩, fun _ _ => rfl⟩

end PLBlob
