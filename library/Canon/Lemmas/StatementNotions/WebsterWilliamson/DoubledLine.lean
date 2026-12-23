import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-!
# The line with two origins

## Main definitions

* `WebsterWilliamson.doubledLine k`: the line with two origins over a field `k`. It is of finite
  type, but not separated.
-/

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace WebsterWilliamson

variable (k : Type) [Field k]

/-- The inclusion of the line without the origin in the line. -/
def puncture : Spec (.of (Localization.Away (X : k[X]))) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (algebraMap k[X] _))

instance : IsOpenImmersion (puncture k) := IsOpenImmersion.of_isLocalization (X : k[X])

/-- The line over the field. -/
def lineMap : Spec (.of k[X]) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k k[X]))

instance locallyOfFiniteType_lineMap : LocallyOfFiniteType (lineMap k) :=
  locallyOfFiniteType_specOverSpec (R := .of k) (A := .of k[X])

/-- The line with two origins. -/
def doubledLine : Over (Spec (.of k)) :=
  Over.mk (pushout.desc (f := puncture k) (g := puncture k) (lineMap k) (lineMap k) rfl)

theorem inl_doubledLine_hom :
    pushout.inl (puncture k) (puncture k) ≫ (doubledLine k).hom = lineMap k :=
  pushout.inl_desc _ _ _

theorem inr_doubledLine_hom :
    pushout.inr (puncture k) (puncture k) ≫ (doubledLine k).hom = lineMap k :=
  pushout.inr_desc _ _ _

/-- The two inclusions of the line. -/
def lineInclusion : Bool → ((algSpec (.of k)).obj (op (.of k k[X])) ⟶ doubledLine k)
  | true => Over.homMk (pushout.inl (puncture k) (puncture k)) (inl_doubledLine_hom k)
  | false => Over.homMk (pushout.inr (puncture k) (puncture k)) (inr_doubledLine_hom k)

/-- The two inclusions of the line agree away from the origin. -/
theorem puncture_lineInclusion :
    puncture k ≫ (lineInclusion k true).left = puncture k ≫ (lineInclusion k false).left :=
  pushout.condition (f := puncture k) (g := puncture k)

/-- The two inclusions of the line are different. -/
theorem lineInclusion_ne : lineInclusion k true ≠ lineInclusion k false := by
  intro h
  let o : PrimeSpectrum k[X] := ⟨Ideal.span {X}, (Ideal.span_singleton_prime X_ne_zero).2 prime_X⟩
  have ho (x) (hx : puncture k x = o) : False := x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
    ((congrArg PrimeSpectrum.asIdeal hx).ge (Ideal.mem_span_singleton_self _))
    (IsLocalization.Away.algebraMap_isUnit _))
  obtain ⟨_ | _ | _, f, g, x, hx, -⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff
    (span (puncture k) (puncture k)) (i := WalkingSpan.left) (j := WalkingSpan.right)).1
      congr(($h).left o)
  · obtain rfl : f = WalkingSpan.Hom.fst := Subsingleton.elim _ _
    exact ho x hx
  · cases g
  · cases f

/-- The open cover by the lines and their intersection. -/
def doubledLineCover : (doubledLine k).left.OpenCover :=
  Scheme.IsLocallyDirected.openCover (span (puncture k) (puncture k))

instance : LocallyOfFiniteType (doubledLine k).hom := by
  have : IsZariskiLocalAtSource @LocallyOfFiniteType.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType) (doubledLineCover k) ?_
  rintro (_ | _ | _)
  · exact (colimit.ι_desc _ _ : colimit.ι _ WalkingSpan.zero ≫ (doubledLine k).hom = _) ▸
      locallyOfFiniteType_comp (puncture k) (lineMap k)
  · exact inl_doubledLine_hom k ▸ locallyOfFiniteType_lineMap k
  · exact inr_doubledLine_hom k ▸ locallyOfFiniteType_lineMap k

instance : QuasiCompact (doubledLine k).hom := by
  have : Finite (doubledLineCover k).I₀ := inferInstanceAs (Finite WalkingSpan)
  have : ∀ i, CompactSpace ((doubledLineCover k).X i) := by
    rintro (_ | _ | _) <;> exact inferInstanceAs (CompactSpace (Spec _))
  have : CompactSpace (doubledLine k).left := (doubledLineCover k).compactSpace
  exact quasiCompact_of_compactSpace (Y := Spec (.of k)) _

end WebsterWilliamson
