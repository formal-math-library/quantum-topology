/-
Signed complexes of paths that are made up of parts without homology.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CarriedPaths
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.ZeroGroups

/-!
# Parts without homology

A cycle of a complex with classes is the sum of its parts in the unions of classes.  So the complex
has no homology when each basis vector lies in a part without homology.  For paths of families of
circles the parts are complexes of other paths of the same circles.

## Main results

* `RefinedNotions.SignedNaturality.ClassComplex.isZero_group`: class complexes.
* `RefinedNotions.SignedNaturality.isZero_circleComplex`: paths.
-/

open CategoryTheory Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FurtherTheory.FloerNaturality Bruschlinsky
open FurtherProofs.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- **Class complexes made up of parts without homology** have no homology. -/
theorem ClassComplex.isZero_group {C : ClassComplex}
    (h : ∀ v : C.basis, ∃ (A : ClassComplex) (ι : A.basis → C.basis) (ε : A.basis → ℤˣ),
      A.IsCarriedBy C ι ε ∧ v ∈ range ι ∧ Limits.IsZero A.group) : Limits.IsZero C.group := by
  suffices key : ∀ (n : ℕ) (s : C.basis →₀ ℤ), s.support.card = n → C.differential s = 0 →
      s ∈ LinearMap.range C.differential by
    refine SignedGroup.isZero_iff_subsingleton.2 (subsingleton_of_forall_eq 0 fun x => ?_)
    obtain ⟨s, hs, rfl⟩ := exists_cycleClass (C := C) x
    exact (Submodule.Quotient.mk_eq_zero ((LinearMap.range C.differential).submoduleOf _)).2
      (key _ s rfl hs)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hn hs
    obtain rfl | ⟨v, hv⟩ := eq_or_ne s 0 |>.imp_right Finsupp.support_nonempty_iff.2
    · exact zero_mem _
    obtain ⟨A, ι, ε, hA, ⟨x, rfl⟩, h0⟩ := h v
    have h0 := SignedGroup.isZero_iff_subsingleton.1 h0
    let p := partChains hA.injective ε s
    have hp : A.differential p = 0 := by
      rw [← hA.partChains_differential, hs, map_zero]
    obtain ⟨q, hq⟩ : p ∈ LinearMap.range A.differential :=
      (Submodule.Quotient.mk_eq_zero ((LinearMap.range A.differential).submoduleOf _)).1
        (h0.elim (cycleClass p hp) 0)
    have hr : signedChains ι ε p = C.differential (signedChains ι ε q) := by
      rw [hA.differential_signedChains, hq]
    have he (y : A.basis) : (s - signedChains ι ε p) (ι y) = 0 := by
      rw [Finsupp.sub_apply, signedChains_apply hA.injective, partChains_apply]
      linear_combination -s (ι y) * Int.units_coe_mul_self (ε y)
    have hlt : (s - signedChains ι ε p).support.card < n := hn ▸ Finset.card_lt_card
      ⟨fun v hv => Finsupp.mem_support_iff.2 fun h₀ => Finsupp.mem_support_iff.1 hv ?_,
        fun h => Finsupp.mem_support_iff.1 (h hv) (he x)⟩
    · have := ih _ hlt _ rfl (by rw [map_sub, hs, hA.differential_signedChains, hp, map_zero,
        sub_zero])
      exact sub_add_cancel s (signedChains ι ε p) ▸ add_mem this (hr ▸ LinearMap.mem_range_self _ _)
    · by_cases hv : ∃ y, ι y = v
      · obtain ⟨y, rfl⟩ := hv
        exact he y
      · rw [Finsupp.sub_apply, h₀, signedChains_apply_of_notMem fun y hy => hv ⟨y, hy⟩, sub_zero]

variable {P Q : PointedDiagram} {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface}
  [Fact (1 ≤ (3 : ℝ≥0∞))] {a b : CircleFamily P} {ha : IsDiagramFamily P a}
  {hb : IsDiagramFamily P b} {hx : Crosses a b} {S' : TupleSystem Q} {a' b' : CircleFamily Q}
  {ha' : IsDiagramFamily Q a'} {hb' : IsDiagramFamily Q b'} {hx' : Crosses a' b'}
  {Z' : MarkedSurface Q.Surface} {r' : CirclePath S' ha' hb' hx' Z'} {W : C(P.Surface, Circle)}
  {W' : C(Q.Surface, Circle)} {m : Fin P.k} {m' : Fin Q.k}

/-- **Paths made up of parts without homology** have no homology. -/
theorem isZero_circleComplex (hW : AgreeOn Φ (circleSpan a ⊓ circleSpan b) (cls W) (cls W'))
    (h : ∀ y : (withCircles ha' hb' hx').Generator, y.1 ∈ S' a' b' →
      ∃ (S : TupleSystem P) (Z : MarkedSurface P.Surface) (r : CirclePath S ha hb hx Z),
        IsCarried Φ r r' ∧ (∃ x : (withCircles ha hb hx).Generator, x.1 ∈ S a b ∧
          Carries Φ x.1 y.1) ∧ Limits.IsZero (circleComplex W m r).group) :
    Limits.IsZero (circleComplex W' m' r').group :=
  ClassComplex.isZero_group fun v => by
    obtain ⟨S, Z, r, hr, ⟨x, hx, hv⟩, h0⟩ := h v.1 v.2
    obtain ⟨ε, hε⟩ := hr.exists_isCarrySign hW
    exact ⟨_, _, _, hε.isCarriedBy hr m m', ⟨⟨x, hx⟩, Subtype.ext (hr.diagram.carries_iff.1 hv)⟩,
      h0⟩

end RefinedNotions.SignedNaturality
