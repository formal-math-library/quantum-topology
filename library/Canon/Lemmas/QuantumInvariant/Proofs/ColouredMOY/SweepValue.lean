/-
The quantum invariant of a link from the coloured invariant of its drawn diagram.
-/
import Canon.Lemmas.QuantumInvariant.Proofs.ContourSweep.SweepColouring
import Canon.Lemmas.QuantumInvariant.Proofs.SweepStateSum.LinkValue
import Canon.Lemmas.QuantumInvariant.Proofs.SweepStateSum.Signs

/-!
# The value of a drawn diagram coloured by quantum exterior powers

The sweep of a drawn diagram gives a word of slices.  If the braidings of the modules on its
components are, up to factors, the sums of ladders of the calculus of Murakami, Ohtsuki and Yamada,
then the value of the word is, up to a factor, the coloured invariant of the diagram.

## Main results

* `GlFoam.DrawnSweep.endScalar_linkValue_eq`
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat QuantumGroup Finset
open Canon.BeadCalculus.Sweep QuantumGroup.ExteriorWebs
open Canon.SlicedTangle (NoCoupon crossing formTensor)
open Published3.Links (CouponName slicedTangleEquiv)
open scoped Manifold TensorProduct

universe u v

namespace GlFoam

/-- The letters that come into a crossing are those that go out of it. -/
theorem union_inter_of_ladderSum_ne_zero {M : ℕ} {K : Type*} [Field K] {v : Kˣ} {ε : ℤ}
    {A B X Y : Finset (Fin M)} (h : ladderSum v ε A B X Y ≠ 0) : A ∪ B = X ∪ Y ∧ A ∩ B = X ∩ Y := by
  obtain ⟨S, hS, -⟩ := exists_ne_zero_of_sum_ne_zero h
  simp only [mem_filter, mem_powerset] at hS
  obtain ⟨hS, hX, hd, rfl⟩ := hS
  constructor
  all_goals
    ext i
    have h1 := @hS i
    have h2 := @hX i
    have h3 : i ∈ (A ∪ S) \ X → i ∉ B \ S := fun h => disjoint_left.1 hd h
    simp only [mem_union, mem_sdiff, mem_inter] at *
    tauto

/-- A link diagram has no coupons. -/
local instance {κ : Type*} : IsEmpty (CouponName (NoCoupon κ)) := ⟨fun k => k.2.2.elim⟩

namespace DrawnSweep

variable {I : Type v} [Fintype I] [DecidableEq I] {C : CartanDatum I} [Fact C.IsFiniteType]
  {k : Type u} [Field k] [Algebra ℚ k] {s : kˣ}
  {Q : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index)))}
  [Q.IsMonoidal] [Fact (∀ M, Q M → Q Mᘁ)] [BraidedCategory Q.FullSubcategory]
  {θ : 𝟭 Q.FullSubcategory ≅ 𝟭 Q.FullSubcategory} (hθ : IsRibbon θ) {w₀ : List I}
  (hβ : ∀ X Y : Q.FullSubcategory,
    (β_ X Y).hom.hom.1 = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w₀)
  (hθ' : ∀ X : Q.FullSubcategory,
    (θ.hom.app X).hom.1 = RestrictedUq.twist C s X.obj.ρ w₀)
  {D : DrawnDiagram} {n : ℕ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {S : HalfTimes D L h} (W : DrawnSweep S) {N : ℕ} {v : kˣ}
  {a : Fin n → ℕ} (ha : ∀ e, D.colour e = a (S.comp e)) {F : Fin n → Q.FullSubcategory}
  {b : ∀ i, Module.Basis {X : Finset (Fin N) // X.card = a i} k (F i).obj.V}
  (hb : ∀ i X, (F i).obj.ρ (RestrictedUq.K (RootDatum.rootLattice C) k (s ^ C.index) C.twoRho)
    (b i X) = ((v ^ letterWeight X.1 : kˣ) : k) • b i X)
  {g : Fin n → Fin n → ℤ} (hg : ∀ i j, g i j = g j i)
  (hU : ∀ i j (o : Bool) X Y Y' X', formTensor ((b j).coord Y') ((b i).coord X')
    ((crossing (F i) (F j) o).hom.1 (b i X ⊗ₜ[k] b j Y)) =
      (-1) ^ (a i * a j - min (a i) (a j)) * ((s ^ ((if o then 1 else -1) * g i j) : kˣ) : k) *
        (-1) ^ (cross X.1 Y.1 + cross Y'.1 X'.1) *
          ladderSum v (if o then 1 else -1) X.1 Y.1 Y'.1 X'.1)

include hθ hβ hθ' ha hb hg hU in
/-- **The value of a diagram coloured by quantum exterior powers** is the coloured invariant of
Murakami, Ohtsuki and Yamada, up to a power of `s` for every crossing.  The colour `i` has a basis
of sets of `a i` letters on which `K_{2ρ}` is diagonal, and the coefficients of the braidings are
sums of ladders. -/
theorem endScalar_linkValue_eq :
    endScalar k ((slicedTangleEquiv ⟨W.word, W.steps.isPath⟩).linkValue θ F) =
      ((∏ c, s ^ (D.crossingSign c * g (S.comp (D.overEdge c)) (S.comp (D.underEdge c))) : kˣ) :
        k) * LaurentPolynomial.eval₂ (Int.castRingHom k) v⁻¹ (D.colouredMOYInvariant N) := by
  classical
  obtain ⟨l, r, hl, hr⟩ := W.exists_strand_events
  have hkl := kind_left hl
  have hkr := kind_right hr
  have hlr := leftOver_eq_beq hl hr
  rw [QuantumInvariant.endScalar_linkValue_eq_sum hθ hβ hθ' hkl hkr hlr
    (p := fun i (X : Finset (Fin N)) => X.card = a i) (g := fun i X => v ^ letterWeight X) hb
    (U := fun i j o X Y Y' X' => (-1) ^ (a i * a j - min (a i) (a j)) *
      ((s ^ ((if o then 1 else -1) * g i j) : kˣ) : k) * (-1) ^ (cross X Y + cross Y' X') *
        ladderSum v (if o then 1 else -1) X Y Y' X')
    (fun i j o X Y Y' X' hX hY hY' hX' => hU i j o ⟨X, hX⟩ ⟨Y, hY⟩ ⟨Y', hY'⟩ ⟨X', hX'⟩) W.steps,
    W.eval₂_colouredMOYInvariant v hl hr, mul_sum]
  have hcol (e : Ev W.N) : D.colour (W.half e).1 = a e.1 := by rw [ha, W.comp_half]
  refine sum_congr (filter_congr fun μ _ => ?_) fun μ hμ => ?_
  · simp only [IsEdgeColouring, hcol]
  obtain ⟨hcard, hnone⟩ := (mem_filter.1 hμ).2
  simp only [hcol] at hcard
  have hε (c : Fin D.numCrossings) :
      (if decide (D.IsPositive c) = true then (1 : ℤ) else -1) = D.crossingSign c := by
    simp [DrawnDiagram.crossingSign]
  have hgc (c : Fin D.numCrossings) :
      g (l c).1 (r c).1 = g (S.comp (D.overEdge c)) (S.comp (D.underEdge c)) := by
    rw [← W.comp_half, ← W.comp_half, hl, hr]
    rcases D.strands c with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> rw [h1, h2]
    exact hg _ _
  have h1 : ∏ e with W.picture.kind e = none,
      (((v ^ letterWeight (μ e)) ^ (-W.picture.turn e) : kˣ) : k) =
        ((v ^ (-∑ e with W.picture.kind e = none, letterWeight (μ e) * W.picture.turn e) : kˣ) :
          k) := by
    rw [← sum_neg_distrib, ← Units.coe_prod]
    refine congrArg Units.val ((prod_congr rfl fun e _ => ?_).trans (map_prod (zpowersHom kˣ v)
      (fun e => .ofAdd (-(letterWeight (μ e) * W.picture.turn e))) _).symm)
    rw [zpowersHom_apply, toAdd_ofAdd, ← mul_neg, zpow_mul]
  have h2 (c : Fin D.numCrossings) : (if !W.picture.up (l c) && W.picture.up (r c) then
      ((v ^ letterWeight (μ (l c)) * (v ^ letterWeight (μ (predEv (l c))))⁻¹ : kˣ) : k) else 1) =
      ((v ^ ((letterWeight (μ (l c)) - letterWeight (μ (predEv (l c)))) *
        if !W.picture.up (l c) && W.picture.up (r c) then 1 else 0) : kˣ) : k) := by
    split_ifs
    · rw [mul_one, zpow_sub]
    · rw [mul_zero, zpow_zero, Units.val_one]
  simp only [Picture.strandWeight, h1, h2, hε, hgc, prod_mul_distrib, Units.coe_prod]
  by_cases h0 : ∏ c, ladderSum v (D.crossingSign c) (μ (predEv (l c))) (μ (predEv (r c)))
      (μ (r c)) (μ (l c)) = 0
  · simp only [h0, mul_zero]
  rw [W.steps.prod_neg_one_pow_cross hkl hkr hlr hcard hnone fun c =>
      union_inter_of_ladderSum_ne_zero (prod_ne_zero_iff.1 h0 c (mem_univ c)),
    W.steps.prod_neg_one_pow_curves hkl hkr hlr (f := fun i j => a i * a j - min (a i) (a j))
      (fun i j => by rw [mul_comm, min_comm]) fun i => by
        rw [min_self, ← Nat.mul_sub_one]
        exact Nat.even_mul_pred_self _]
  ring

end DrawnSweep

end GlFoam

end
