/-
Classes of triangles with the same corners differ by loops of discs at the corners.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.TranslatePair
import Canon.Lemmas.FloerTheory.TriangleEdges.FreeLoops
import Canon.Lemmas.RefinedNotions.SignedNaturality.JoinedTriangles.EqualEdges
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Turns

/-!
# Triangles with the same corners

The edges of two classes of triangles with the same corners differ by whole turns round the circles
of the three families, and in homology these have sum zero.  When the second and the third family
span the same windings, a class of discs at the second corner has the turns round the third family.
Then the two classes differ by it and by a class of discs at the first corner.

More generally let the windings of the third family that are sums of windings of the first two be
sums of windings that it shares with the first and of windings of the second.  Then the two classes
differ by classes of discs at the three corners.

## Main results

* `RefinedNotions.SignedNaturality.exists_eq_spliceFirst_spliceSecond`: discs at the first two corners.
* `RefinedNotions.SignedNaturality.exists_eq_spliceFirst_spliceSecond_spliceThird`: discs at the three
  corners.
* `RefinedNotions.SignedNaturality.inf_sup_le_of_inf_sup_le`: the condition, when the windings of the
  second family that are sums of windings of the other two are windings of the third.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Bruschlinsky
open FloerTheory.AbsoluteGrading (circleSum circleSum_cls circleSum_add_add_eq_zero)
open FurtherProofs.FloerNaturality (circleSum_mem_windingSpan exists_circleSum_eq)

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- In a modular lattice, if `c` contains what `b` has in common with `a ⊔ c`, then what it has in
common with `a ⊔ b` lies beneath what it has in common with `a`, and `b`. -/
theorem inf_sup_le_of_inf_sup_le {α : Type*} [Lattice α] [IsModularLattice α] {a b c : α}
    (h : b ⊓ (a ⊔ c) ≤ c) : c ⊓ (a ⊔ b) ≤ c ⊓ a ⊔ b := by
  have h' : (a ⊔ b) ⊓ (a ⊔ c) ≤ a ⊔ c ⊓ b :=
    (sup_inf_assoc_of_le b le_sup_left).trans_le (sup_le_sup_left (le_inf h inf_le_left) a)
  exact (le_inf inf_le_left ((le_inf inf_le_right (inf_le_left.trans le_sup_right)).trans h')).trans
    ((inf_sup_assoc_of_le a inf_le_left).ge.trans (sup_le_sup_left inf_le_right _))

variable {m : ℕ} {D : MultiDiagram m} {i j l : Fin m} {x : D.Generator i j} {y : D.Generator j l}
  {v : D.Generator i l}

/-- **The turns of the difference.**  The edges of two classes of triangles with the same corners
differ by whole turns round the circles of the third family, whose sum in homology is one of
windings of the first two. -/
theorem exists_turns (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (ψ ψ' : D.TriClass x y v) :
    ∃ (r : Fin D.d → ℤ) (f f' : D.Surface → ℤ),
      HS.IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ f ∧
      HS.IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ' f' ∧
      circleSum (D.curve l) (D.isCurveFamily_curve l).continuous r ∈
        windingSpan (range (range ∘ D.curve i)) ⊔ windingSpan (range (range ∘ D.curve j)) ∧
      ∀ k, ∃ t s, (∀ c, D.curve l k (Circle.exp t) ∉ range (D.curve i c)) ∧
        (∀ c, D.curve l k (Circle.exp t) ∉ range (D.curve j c)) ∧
          HasJump f (D.curve l k) t s ∧ HasJump f' (D.curve l k) t (r k + s) := by
  have ha := D.isCurveFamily_curve
  have he := fun i k => (D.curve_isSmoothEmbedding i k).isEmbedding
  obtain ⟨R, ⟨p, q, r, hR⟩, n, hn⟩ := FloerTheory.NegativeDefinite.exists_isTranslatedBy_of_vertices
    (ha i) (ha j) (ha l) (Classical.arbitrary _) ψ ψ'
  have hsum := circleSum_add_add_eq_zero (ha i) (ha j) (ha l) (D.transverse i j hij)
    (D.transverse i l hil) (D.transverse j l hjl) hR
  obtain ⟨f, hf⟩ := HS.exists_isTriangleMultiplicities ψ
  refine ⟨r, f, fun w => f w + R w + n, hf, fun w h₁ h₂ h₃ => ?_,
    eq_neg_of_add_eq_zero_right hsum ▸ neg_mem (Submodule.add_mem_sup
      (circleSum_mem_windingSpan (he i) p) (circleSum_mem_windingSpan (he j) q)), fun k => ?_⟩
  · obtain ⟨k, hk, hk'⟩ := hn w (by simpa [offTriple, Manifold3.circleSet, -mem_range] using
      ⟨⟨h₁, h₂⟩, h₃⟩)
    obtain rfl := (existsUnique_isTriangleMultiplicity h₁ h₂ h₃ ψ).unique hk (hf w h₁ h₂ h₃)
    exact hk'
  · obtain ⟨t, hti, htj⟩ := HS.exists_angle_notMem_two (ha i) (ha l) (ha j)
      (D.transverse l i hil.symm) (D.transverse l j hjl.symm) k
    obtain ⟨s, hs⟩ := HS.exists_hasJump_third (ha i) (ha j) (ha l) hf hti htj
    have ht : D.curve l k (Circle.exp t) ∉ Manifold3.circleSet (D.curve i) ∪
        Manifold3.circleSet (D.curve j) := by
      simpa [Manifold3.circleSet, -mem_range] using ⟨hti, htj⟩
    refine ⟨t, s, hti, htj, hs, ((Translates.hasJump_of_hasCircleJump (hR.2.2.2.2 k)
      ((notMem_otherCircles_iff (ha l).disjoint).2 ht)).add hs).mono fun ε h => ?_⟩
    simp only [Pi.add_apply] at h
    linarith

/-- Two classes of triangles with the same corners whose edges along the third family differ by
windings of the second one differ by a class of discs from the first corner to itself and one from
the second corner to itself. -/
theorem exists_eq_spliceFirst_spliceSecond_of_hasJump (hk : D.k = 1) {ψ ψ' : D.TriClass x y v}
    {r : Fin D.d → ℤ} {f f' : D.Surface → ℤ}
    (hf : HS.IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ f)
    (hf' : HS.IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ' f')
    (hr : circleSum (D.curve l) (D.isCurveFamily_curve l).continuous r ∈
      windingSpan (range (range ∘ D.curve j)))
    (hjump : ∀ k, ∃ t s, (∀ c, D.curve l k (Circle.exp t) ∉ range (D.curve i c)) ∧
      (∀ c, D.curve l k (Circle.exp t) ∉ range (D.curve j c)) ∧
        HasJump f (D.curve l k) t s ∧ HasJump f' (D.curve l k) t (r k + s)) :
    ∃ (φ₁ : D.DiscClass x x) (φ₂ : D.DiscClass y y), ψ' = spliceFirst φ₁ (spliceSecond φ₂ ψ) := by
  have ha := D.isCurveFamily_curve
  have := D.isOfType.compactSpace
  obtain ⟨q, hq⟩ := exists_circleSum_eq (fun k => (D.curve_isSmoothEmbedding j k).isEmbedding)
    (neg_mem hr)
  obtain ⟨φ₂, hφ⟩ := FloerTheory.TriangleEdges.exists_loop_of_combination D.isOfType
    (by have := D.d_add_one; have := D.d_pos; omega) (ha j) (ha l) y.2 (p := q) (q := r)
    fun u => by
      simpa [circleSum_cls] using LinearMap.congr_fun (eq_neg_iff_add_eq_zero.1 hq) (cls u)
  obtain ⟨g, hg⟩ := exists_isDomain φ₂
  have h₂ : HS.IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) (spliceSecond φ₂ ψ)
      (g + f) := fun w h₁ h₂ h₃ => isTriangleMultiplicity_spliceSecond (a := range ∘ D.curve i)
    (b := range ∘ D.curve j) (c := range ∘ D.curve l) h₁ h₂ h₃
    ((hg w (by simpa [offCurves, curveUnion, -mem_range] using ⟨h₂, h₃⟩) _).2 rfl) (hf w h₁ h₂ h₃)
  obtain ⟨φ₁, hφ₁⟩ := exists_eq_spliceFirst_of_hasJump (ha i) (ha j) (ha l) h₂ hf' fun k => by
    obtain ⟨t, s, hti, htj, hs, hs'⟩ := hjump k
    exact ⟨t, r k + s, hti, htj, hs', ((hφ g hg).2 k t htj).add hs⟩
  exact ⟨φ₁, φ₂, hφ₁⟩

variable (hk : D.k = 1) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (ψ ψ' : D.TriClass x y v)

include hk hij hjl hil

/-- **Triangles with the same corners.**  When the windings of the third family that are sums of
windings of the first two are windings of the second, any two classes differ by a class of discs
from the first corner to itself and one from the second corner to itself. -/
theorem exists_eq_spliceFirst_spliceSecond
    (h : windingSpan (range (range ∘ D.curve l)) ⊓ (windingSpan (range (range ∘ D.curve i)) ⊔
      windingSpan (range (range ∘ D.curve j))) ≤ windingSpan (range (range ∘ D.curve j))) :
    ∃ (φ₁ : D.DiscClass x x) (φ₂ : D.DiscClass y y), ψ' = spliceFirst φ₁ (spliceSecond φ₂ ψ) := by
  obtain ⟨r, f, f', hf, hf', hr, hjump⟩ := exists_turns hij hjl hil ψ ψ'
  exact exists_eq_spliceFirst_spliceSecond_of_hasJump hk hf hf' (h ⟨circleSum_mem_windingSpan
    (fun k => (D.curve_isSmoothEmbedding l k).isEmbedding) r, hr⟩) hjump

/-- When the windings of the third family that are sums of windings of the first two are sums of
windings that it shares with the first and of windings of the second, any two classes with the same
corners differ by a class of discs from each corner to itself. -/
theorem exists_eq_spliceFirst_spliceSecond_spliceThird
    (h : windingSpan (range (range ∘ D.curve l)) ⊓ (windingSpan (range (range ∘ D.curve i)) ⊔
      windingSpan (range (range ∘ D.curve j))) ≤ windingSpan (range (range ∘ D.curve l)) ⊓
        windingSpan (range (range ∘ D.curve i)) ⊔ windingSpan (range (range ∘ D.curve j))) :
    ∃ (φ₁ : D.DiscClass x x) (φ₂ : D.DiscClass y y) (φ₃ : D.DiscClass v v),
      ψ' = spliceFirst φ₁ (spliceSecond φ₂ (spliceThird ψ φ₃)) := by
  have ha := D.isCurveFamily_curve
  have he := fun i k => (D.curve_isSmoothEmbedding i k).isEmbedding
  have := D.isOfType.compactSpace
  obtain ⟨r, f, f', hf, hf', hr, hjump⟩ := exists_turns hij hjl hil ψ ψ'
  obtain ⟨a, ⟨hal, hai⟩, b, hbj, hab⟩ := Submodule.mem_sup.1
    (h ⟨circleSum_mem_windingSpan (he l) r, hr⟩)
  obtain ⟨r', rfl⟩ := exists_circleSum_eq (he l) hal
  obtain ⟨p, hp⟩ := exists_circleSum_eq (he i) (neg_mem hai)
  obtain ⟨φ₃, hφ⟩ := FloerTheory.TriangleEdges.exists_loop_of_combination D.isOfType
    (by have := D.d_add_one; have := D.d_pos; omega) (ha i) (ha l) v.2 (p := p) (q := r')
    fun u => by
      simpa [circleSum_cls] using LinearMap.congr_fun (eq_neg_iff_add_eq_zero.1 hp) (cls u)
  obtain ⟨g, hg⟩ := exists_isDomain φ₃
  obtain ⟨φ₁, φ₂, h'⟩ := exists_eq_spliceFirst_spliceSecond_of_hasJump (x := x) (y := y) (v := v) hk
    (ψ := spliceThird ψ φ₃) (r := r - r') (f := f + g)
    (fun w h₁ h₂ h₃ => isTriangleMultiplicity_spliceThird (a := range ∘ D.curve i)
      (b := range ∘ D.curve j) (c := range ∘ D.curve l) h₁ h₂ h₃ (hf w h₁ h₂ h₃)
      ((hg w (by simpa [offCurves, curveUnion, -mem_range] using ⟨h₁, h₃⟩) _).2 rfl)) hf'
    (by
      have e := eq_sub_of_add_eq' hab
      simpa [circleSum, sub_smul] using e ▸ hbj) fun k => by
      obtain ⟨t, s, hti, htj, hs, hs'⟩ := hjump k
      refine ⟨t, s + r' k, hti, htj, hs.add ((hφ g hg).2 k t hti), ?_⟩
      rwa [Pi.sub_apply, add_comm s, ← add_assoc, sub_add_cancel]
  exact ⟨φ₁, φ₂, φ₃, h'⟩

end RefinedNotions.SignedNaturality
