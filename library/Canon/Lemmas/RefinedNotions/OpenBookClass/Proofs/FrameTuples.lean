/-
Lemmas only: tuples with a point in each window of a frame are kept.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.KeptTuples
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.CornerGuard
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Squares

/-!
# Kept tuples of frames

Let a family of circles follow a frame.  Beside curves off the tether, domains keep the set of
tuples with a point in each window of the frame, if the family follows it lengthwise, and the
complement of this set, if the family follows it crosswise.

## Main results

* `RefinedNotions.keepsWindows_of_follows`: families that follow lengthwise.
* `RefinedNotions.keepsTuples_compl_of_follows`: families that follow crosswise.
-/

open Set HeegaardFloer FloerAnalysis Manifold3 FloerAnalysis.HS FurtherProofs.ContactClass
open Complex (I)
open scoped Manifold

namespace RefinedNotions

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {c : Fin d → Circle → S} {κ : Type*} {Z : Set S} {Ψ : κ → OpenPartialHomeomorph S ℂ} {w : S}

/-- Domains that vanish at the corners have ends with points in the same windows. -/
private theorem meetsSquares_iff (hF : IsFrame Z Ψ) (hc : CurveFamily.IsCurveFamily c) {ω : ℂ}
    (hω : ω ^ 4 = 1) (h : Follows Z Ψ ω (circleSet c)) {B : Set S} {f : S → ℤ}
    {x x' : SymmetricProductSpace S d} (hB : IsClosed B) (hd : Disjoint (tether Z Ψ ω) B)
    (hf : ∀ u ∈ (circleSet c ∪ B)ᶜ, ∀ v ∈ connectedComponentIn (circleSet c ∪ B)ᶜ u, f v = f u)
    (h0 : ∀ p ∈ corners Ψ, f p = 0)
    (hj : HasEdgeJumps f c B x x') (hx : ∀ p ∈ SymmetricProductSpace.points x, p ∈ B)
    (hx' : ∀ p ∈ SymmetricProductSpace.points x', p ∈ B) :
    MeetsSquares Ψ x' ↔ MeetsSquares Ψ x := by
  classical
  refine forall_congr' fun j => ?_
  obtain ⟨r, g, hr, hr', hg⟩ := h.exists_isGraphOn j
  have e := hg.sub_eq_of_hasEdgeJumps hc (hF.isWindow j) hω hr hr' hB
    (fun t y ht hy => disjoint_left.1 hd (Or.inr ⟨j, t, y, ht, hy, rfl⟩)) hf hj hx hx'
  have hI : (I * ω) ^ 4 = 1 := by rw [mul_pow, Complex.I_pow_four, hω, one_mul]
  rw [h0 _ ⟨j, _, hI, rfl⟩, h0 _ ⟨j, _, (Even.neg_pow (by decide) _).trans hI, rfl⟩,
    h0 _ ⟨j, _, hω, rfl⟩, h0 _ ⟨j, _, (Even.neg_pow (by decide) _).trans hω, rfl⟩] at e
  split_ifs at e with h1 h2 h2
  · exact iff_of_true h1 h2
  · omega
  · omega
  · exact iff_of_false h1 h2

/-- Families that follow a frame lengthwise keep the tuples with a point in each window. -/
private theorem keepsTuples_of_follows (hF : IsFrame Z Ψ) (hc : CurveFamily.IsCurveFamily c)
    (h : Follows Z Ψ 1 (circleSet c)) (hw : w ∈ Z) :
    KeepsTuples c w (tether Z Ψ 1) (corners Ψ) {x | MeetsSquares Ψ x} :=
  ⟨fun hB hd hf h0 hfw hj hx hx' =>
    hF.meetsSquares_lower_of_disjoint hc h hB hd hf h0 hw hfw hj hx hx',
    meetsSquares_iff hF hc (one_pow 4) h⟩

/-- **Families that follow a frame crosswise** keep the other tuples. -/
theorem keepsTuples_compl_of_follows (hF : IsFrame Z Ψ) (hc : CurveFamily.IsCurveFamily c)
    (h : Follows Z Ψ I (circleSet c)) (hw : w ∈ Z) :
    KeepsTuples c w (tether Z Ψ I) (corners Ψ) {x | MeetsSquares Ψ x}ᶜ :=
  ⟨fun hB hd hf h0 hfw hj hx hx' =>
    mt (hF.meetsSquares_upper_of_disjoint hc h hB hd hf h0 hw hfw hj hx' hx),
    fun hB hd hf h0 hj hx hx' =>
      not_congr (meetsSquares_iff hF hc Complex.I_pow_four h hB hd hf h0 hj hx hx')⟩

/-- **Families that follow a frame lengthwise** keep its windows. -/
theorem keepsWindows_of_follows [Finite κ] (hF : IsFrame Z Ψ) (hc : CurveFamily.IsCurveFamily c)
    (h : Follows Z Ψ 1 (circleSet c)) (hw : w ∈ Z) :
    KeepsWindows c w (tether Z Ψ 1) (corners Ψ) (fun j => square (Ψ j)) .id where
  basepoint_mem := .inl hw
  finite := finite_corners Ψ
  subset := corners_subset_tether Z Ψ (one_pow 4)
  disjoint := disjoint_corners h (one_pow 4)
  keepsTuples J := (keepsTuples_of_follows (Ψ := fun j : (OrderDual.ofDual J : Set κ) => Ψ j)
    ⟨hF.isClosed, hF.isPathConnected, fun j => hF.isWindow j, fun j => hF.corner_mem j⟩ hc
    ⟨h.disjoint, fun j => h.exists_isGraphOn j⟩ hw).mono
      (union_subset_union_right _ fun _ ⟨j, h⟩ => ⟨j, h⟩) fun _ ⟨j, h⟩ => ⟨j, h⟩
  map_mem_iff Φ hΦ p hp j := h.map_mem_square_iff (one_pow 4) (hF.isWindow j).target_eq Φ
    (fun t => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hp
      exact mem_iUnion.2 ⟨k, hΦ t k ▸ mem_image_of_mem _ hk⟩) 1

end RefinedNotions
