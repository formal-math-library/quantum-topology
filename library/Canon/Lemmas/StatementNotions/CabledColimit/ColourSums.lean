/-
Sums over the colourings of cables.
-/
import Canon.Lemmas.FloerLinks.CabledHomology.ColouringBraids
import Canon.Lemmas.StatementNotions.CapCup.Colours
import Canon.Lemmas.StatementNotions.PairInsertion.Colours
import Canon.Lemmas.StatementNotions.StrandPermutation.Basic
import Canon.Lemmas.StatementNotions.StrandPermutation.TwoColours

/-!
# Sums over the colourings of cables

In the theory of colourings a class of a cable is a function on the colourings of its parallels.
The sum of its values is kept by dotted annuli, and by the permutations of the parallels if the
number of colours is zero in the ring.

## Main results

* `StatementNotions.total_of_isStrandPermutation`, `StatementNotions.total_of_isPairInsertion`.
-/

open scoped Manifold ContDiff DirectSum
open Lasagna Metric Set
open FloerLinks.ColouringTheory

noncomputable section

namespace StatementNotions

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m} {C : Type} [Fintype C] {R : Type} [CommRing R]

/-- The sum of the values of a function at all colourings of a cable. -/
def total (T : Knot.Tube L) : (LocallyConstant (cable T k).carrier C → R) →ₗ[R] R :=
  ∑ χ : Strand k → C, LinearMap.proj (R := R) (φ := fun _ => R) ((colours T).symm χ)

theorem total_apply (u : LocallyConstant (cable T k).carrier C → R) :
    total T u = ∑ χ : Strand k → C, u ((colours T).symm χ) := by
  simp [total]

/-- The sum over the colourings of the outer link of the sums over the colourings of the surface
that extend them is the sum over all colourings of the surface. -/
theorem total_stateSum {ι : Type} [Fintype ι] {L' : ι → SphereLink} (E : Diagram L' (cable T k))
    [Fintype (LocallyConstant E.surface.carrier C)]
    (u : ∀ i, LocallyConstant (L' i).carrier C → R) :
    total T (stateSum E u) =
      ∑ f : LocallyConstant E.surface.carrier C, ∏ i, u i (inp E i f) := by
  classical
  rw [total_apply, ← Finset.sum_fiberwise Finset.univ (fun f => colours T (out E f))]
  refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext f
  rw [mem_extensions, Finset.mem_filter, and_iff_right (Finset.mem_univ f), Equiv.eq_symm_apply]

/-- A braid cobordism keeps the sum of the values. -/
theorem total_braid {b : CableBraid k} {E : Diagram (fun _ : Unit => cable T k) (cable T k)}
    (hE : E.IsBraid T b) (u : LocallyConstant (cable T k).carrier C → R) :
    total T (stateSum E fun _ => u) = total T u := by
  classical
  let e : (Strand k → C) ≃ (Strand k → C) :=
    (colours T).symm.trans ((relabel T b.perm).trans (colours T))
  rw [total_apply, total_apply]
  refine (Finset.sum_congr rfl fun χ _ => (stateSum_braid hE u _).trans (congrArg u ?_)).trans
    (e.sum_comp fun χ => u ((colours T).symm χ))
  exact ((colours T).symm_apply_apply _).symm

/-- The cobordism `⌣ ∘ ⌢` multiplies by the number of colours. -/
theorem total_capCup [DecidableEq C]
    {E : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i))}
    (h : IsCapCup T i E) (u : LocallyConstant (cable T (addPair k i)).carrier C → R) :
    ∃ r, total T (stateSum E fun _ => u) = Fintype.card C * r := by
  classical
  let D : Finset (Strand (addPair k i) → C) :=
    {χ | χ (Strand.born k i true) = χ (Strand.born k i false)}
  refine ⟨∑ χ ∈ D, u ((colours T).symm χ), ?_⟩
  have h1 : total T (stateSum E fun _ => u) = ∑ p ∈ D ×ˢ (Finset.univ : Finset C),
      u ((colours T).symm (withPairColour k i p.1 p.2)) := by
    rw [total_apply, Finset.sum_product, Finset.sum_filter]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [stateSum_capCup h, Equiv.apply_symm_apply]
  have h2 : ∑ p ∈ D ×ˢ (Finset.univ : Finset C),
      u ((colours T).symm (withPairColour k i p.1 p.2)) =
        ∑ p ∈ D ×ˢ (Finset.univ : Finset C), u ((colours T).symm p.1) := by
    have hpair : ∀ (χ : Strand (addPair k i) → C) (x : C) (b : Bool),
        withPairColour k i χ x (Strand.born k i b) = x := fun χ x b =>
      TwoColours.withPairColour_born χ x b
    have hD : ∀ (χ : Strand (addPair k i) → C) x, withPairColour k i χ x ∈ D := fun χ x =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (hpair χ x true).trans (hpair χ x false).symm⟩
    have hback : ∀ χ ∈ D, ∀ x,
        withPairColour k i (withPairColour k i χ x) (χ (Strand.born k i true)) = χ := by
      refine fun χ hχ x => funext fun a => ?_
      rcases Strand.old_or_born a with ⟨a, rfl⟩ | ⟨_ | _, rfl⟩
      · rw [TwoColours.withPairColour_old, TwoColours.withPairColour_old]
      · exact (hpair _ _ _).trans (Finset.mem_filter.1 hχ).2
      · exact hpair _ _ _
    refine Finset.sum_bij' (fun p _ => (withPairColour k i p.1 p.2, p.1 (Strand.born k i true)))
      (fun p _ => (withPairColour k i p.1 p.2, p.1 (Strand.born k i true)))
      (fun p _ => Finset.mem_product.2 ⟨hD _ _, Finset.mem_univ _⟩)
      (fun p _ => Finset.mem_product.2 ⟨hD _ _, Finset.mem_univ _⟩)
      (fun p hp => Prod.ext (hback _ (Finset.mem_product.1 hp).1 _) (hpair _ _ _))
      (fun p hp => Prod.ext (hback _ (Finset.mem_product.1 hp).1 _) (hpair _ _ _)) fun _ _ => rfl
  rw [h1, h2, Finset.sum_product_right]
  simp

/-- **A dotted annulus multiplies the sum of the values** by that of the label of its ball. -/
theorem total_dottedAnnulus {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ =>
      cable T k) (cable T (addPair k i))} (hE : E.IsDottedAnnulus T i)
    (u : ∀ b : Option Unit, LocallyConstant
      (b.elim roundUnknot fun _ => cable T k : SphereLink).carrier C → R) :
    total T (stateSum E u) =
      (∑ y, u none (LocallyConstant.const _ y)) * total T (u (some ())) := by
  classical
  obtain ⟨e, he⟩ := exists_annulusColours (C := C) hE
  have : Fintype (LocallyConstant E.surface.carrier C) := Fintype.ofFinite _
  refine (total_stateSum E u).trans (Eq.trans ?_
    (congrArg (_ * ·) (total_apply (T := T) (k := k) (u (some ()))).symm))
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Fintype.sum_equiv (e.trans Equiv.piOptionEquivProd) _ _ fun f => ?_
  rw [Fintype.prod_option, Fintype.prod_unique, (he f).1]
  exact congrArg (_ * u (some ()) ·) (he f).2.1

/-- **Permutations of the parallels keep the sum of the values** if the number of colours is zero
in the ring. -/
theorem total_of_isStrandPermutation (hC : (Fintype.card C : R) = 0)
    {σ : ∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i))}
    {f : ∀ d, Module.End R ((colouringTheory C R).space (cable T k) d)}
    (hf : IsStrandPermutation.InTheory (colouringTheory C R) T σ f) (d : ℤ × ℤ)
    (v : (colouringTheory C R).space (cable T k) d) :
    total T (values C R _ d (f d v)) = total T (values C R _ d v) := by
  classical
  have key : ∀ {k : (Fin m → ℕ) × (Fin m → ℕ)} {E : Diagram (fun _ : Unit => cable T k) (cable T k)}
      {f : ∀ d, Module.End R ((colouringTheory C R).space (cable T k) d)},
      ActsBy (colouringTheory C R) E f → ∀ d v,
        values C R _ d (f d v) = stateSum E fun _ => values C R _ d v := fun hf d v =>
    (values_eq_of_of_eq (hf d v)).symm.trans (values_evaluation _ _ _)
  induction hf using IsStrandPermutation.InTheory.induction generalizing d with
  | braid b E f hE hf => rw [key hf, total_braid hE]
  | exchange i E f hE hf =>
    obtain ⟨r, hr⟩ := total_capCup hE (values C R _ d v)
    have h : values C R _ d ((1 - f) d v) = values C R _ d v - values C R _ d (f d v) :=
      map_sub _ _ _
    rw [h, map_sub, key hf, hr, hC, zero_mul, sub_zero]
  | mul _ _ h₁ h₂ => exact (h₁ d _).trans (h₂ d v)

/-- **Dotted annuli keep the sum of the values.** -/
theorem total_of_isPairInsertion
    {φ : ∀ d, (colouringTheory C R).space (cable T k) d →ₗ[R] (colouringTheory C R).space
      (cable T (k.1 + Pi.single i 1, k.2 + Pi.single i 1)) (d + (0, 2 * (((1 : ℕ) : ℤ) - 1)))}
    (hφ : IsPairInsertion.InTheory (colouringTheory C R) T i φ) (d : ℤ × ℤ)
    (v : (colouringTheory C R).space (cable T k) d) :
    total T (values C R (cable T (addPair k i)) _ (φ d v)) = total T (values C R _ d v) := by
  obtain ⟨E, x, hx, h⟩ := hφ
  refine (congrArg (total T) ((values_eq_of_of_eq (h d v)).symm.trans
    (values_evaluation E _ _))).trans ((total_dottedAnnulus hx.2 _).trans ?_)
  exact (congrArg (· * _) (isDot_iff.1 hx.1)).trans (one_mul _)

end StatementNotions

end
