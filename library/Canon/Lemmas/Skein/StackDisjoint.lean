/-
Framed links in a thickened surface: when stacking is union.
-/
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.StackUnion

/-!
# Stacking framed links that already lie one above the other

Let `L₁` and `L₂` be framed links in a thickened surface `F × ℝ` such that, wherever both lie
over the same point of `F`, the point of `L₁` is higher than the point of `L₂`.  Then the stack
of `L₁` above `L₂` is joined to the union `L₁ ∪ L₂` by an isotopy of bands
(`Skein.FramedLink.bandIsotopic_stack_union_of_above`), so that the product of the two isotopy
classes is the class of the union.  Two cases are used most: `L₁` lies above a height and `L₂`
below it; or the projections of `L₁` and `L₂` to `F` (their shadows) are disjoint, and then the
classes of `L₁` and `L₂` commute in the monoid of isotopy classes.

## Main results

* `Skein.LinkClass.mk_mul_mk_of_above`, `Skein.LinkClass.mk_mul_mk_of_disjoint`: the product of
  the two classes is the class of the union.
* `Skein.LinkClass.commute_of_disjoint`: for disjoint shadows the two classes commute.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open Height

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

namespace LinkClass

/-- In the monoid of isotopy classes of framed links in `F × ℝ`, the product of the classes of
two framed links `L₁`, `L₂`, with `L₁` above `L₂` wherever both lie over the same point of `F`,
is the class of their union. -/
theorem mk_mul_mk_of_above [IsManifold I ∞ F] [T2Space F]
    {L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hd : ∀ p ∈ (L₁ : Set (F × ℝ)), ∀ q ∈ (L₂ : Set (F × ℝ)), p.1 = q.1 → q.2 < p.2) :
    @HMul.hMul (LinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (LinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
        (LinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) instHMul
        (Quotient.mk (FramedLink.isotopySetoid (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) L₁)
        (Quotient.mk (FramedLink.isotopySetoid (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) L₂) =
      Quotient.mk (FramedLink.isotopySetoid (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L₁.union L₂) := by
  have hdisj : Disjoint (L₁ : Set (F × ℝ)) (L₂ : Set (F × ℝ)) :=
    Set.disjoint_left.2 fun p h1 h2 => lt_irrefl _ (hd p h1 p h2 rfl)
  rw [mk_mul_mk]
  exact Quotient.sound (FramedLink.bandIsotopic_stack_union_of_above hd
    (FramedLink.coe_stack L₁ L₂) (FramedLink.coe_union hdisj)).isotopic

/-- Framed links with disjoint projections to `F` are disjoint. -/
theorem disjoint_of_disjoint_fst {L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hd : Disjoint (Prod.fst '' (L₁ : Set (F × ℝ))) (Prod.fst '' (L₂ : Set (F × ℝ)))) :
    Disjoint (L₁ : Set (F × ℝ)) (L₂ : Set (F × ℝ)) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  exact Set.disjoint_left.1 hd ⟨x, h1, rfl⟩ ⟨x, h2, rfl⟩

/-- In the monoid of isotopy classes of framed links in `F × ℝ`, the product of the classes of
two framed links with disjoint projections to `F` is the class of their union. -/
theorem mk_mul_mk_of_disjoint [IsManifold I ∞ F] [T2Space F]
    {L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hd : Disjoint (Prod.fst '' (L₁ : Set (F × ℝ))) (Prod.fst '' (L₂ : Set (F × ℝ)))) :
    @HMul.hMul (LinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (LinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
        (LinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) instHMul
        (Quotient.mk (FramedLink.isotopySetoid (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) L₁)
        (Quotient.mk (FramedLink.isotopySetoid (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) L₂) =
      Quotient.mk (FramedLink.isotopySetoid (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L₁.union L₂) :=
  mk_mul_mk_of_above
    fun p hp q hq h => (Set.disjoint_left.1 hd ⟨p, hp, rfl⟩ ⟨q, hq, h.symm⟩).elim

/-- In the monoid of isotopy classes of framed links in `F × ℝ`, the classes of two framed links
with disjoint projections to `F` commute. -/
theorem commute_of_disjoint [T2Space F] [IsManifold I ∞ F]
    {L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hd : Disjoint (Prod.fst '' (L₁ : Set (F × ℝ))) (Prod.fst '' (L₂ : Set (F × ℝ)))) :
    @Commute (LinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) _
      (Quotient.mk (FramedLink.isotopySetoid (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) L₁)
      (Quotient.mk (FramedLink.isotopySetoid (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) L₂) :=
  (mk_mul_mk_of_disjoint hd).trans
    ((congrArg _ (FramedLink.union_comm L₁ L₂)).trans (mk_mul_mk_of_disjoint hd.symm).symm)

end LinkClass

end Skein
