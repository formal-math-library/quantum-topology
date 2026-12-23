/-
Restrictions to parts that are manifolds.
-/
import Canon.Lemmas.StatementNotions.PLTopology.DecompositionParts
import Canon.StatementNotions.PLBlobs

/-!
# Restrictions to parts that are manifolds

If two fields on `X` agree on the pieces into which a submanifold `V` of `X` is cut, then they agree
on `V` and on all parts of `V`, however these are cut.  This follows from the laws on composites and
gluing.

## Main results

* `PLBlob.SystemOfFields.Splits.restricts_of_comp_proj`: restrictions to the pieces of a submanifold
  are glued to the restriction to the submanifold.
* `PLBlob.SystemOfFields.restricts_of_injective`: restrictions to the parts of a submanifold.
-/

open Set Function

namespace PLBlob.SystemOfFields

variable {n k : ℕ} {S : SystemOfFields n} {W V X Z : Manifold k} {h : GluingSequence W V}
  {v : V → X} {y : S.Field V} {w : S.Field W}

/-- If a field `x` on `X` restricts to `w` on the pieces of `V`, and `w` is glued to `y`, then `x`
restricts to `y` on `V`. -/
theorem Splits.restricts_of_comp_proj (hy : S.Splits h y w) {x : S.Field X}
    (hx : S.Restricts (v ∘ h.proj) x w) : S.Restricts v x y := by
  induction h with
  | homeo e =>
    obtain rfl := S.restricts_homeo_iff.1 hy
    have := S.restricts_comp hx (S.restricts_map_symm e w)
    rwa [show (v ∘ GluingSequence.proj (.homeo e)) ∘ e.symm = v from
      funext fun p => congrArg v (e.apply_symm_apply p)] at this
  | glue g h ih =>
    obtain ⟨z, hz, hw⟩ := hy
    exact ih hz (S.restricts_glue g (f := v ∘ h.proj) hw hx)

/-- The field glued from a field is unique. -/
theorem Splits.eq_of_restricts (hy : S.Splits h y w) {y' : S.Field V}
    (hy' : S.Restricts h.proj y' w) : y' = y :=
  S.restricts_unique (S.restricts_id y') (hy.restricts_of_comp_proj (v := id) hy')

/-- **Fields that agree on a submanifold** of `X` agree on all parts of the submanifold. -/
theorem restricts_of_injective {l m : ℕ} {V : Manifold l} {X : Manifold k} {Z : Manifold m}
    {v : V → X} (hv : IsPL v) (hvi : Injective v) {f : Z → X} (hf : IsPL f)
    (hfv : range f ⊆ range v) {x x' : S.Field X} {y : S.Field V} {z : S.Field Z}
    (hx : S.Restricts v x y) (hx' : S.Restricts v x' y) (hz : S.Restricts f x z) :
    S.Restricts f x' z := by
  obtain ⟨e, he, hef⟩ := PLTopology.exists_lift hv hvi hf fun p => hfv ⟨p, rfl⟩
  obtain rfl : v ∘ e = f := funext hef
  exact S.restricts_comp hx' (S.restricts_of_comp he hx hz)

end PLBlob.SystemOfFields
