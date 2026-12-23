/-
The net of all operators on finite sets of inner points.
-/
import Canon.Models.FurtherNotions.ConformalNets.SiteNet

/-!
# The net of inner points

Every interval gets all operators on `ℓ²` of the finite sets of its inner points. When a circle is
cut into four intervals, the cuts lie in none of them, so the net is not strongly additive. The
operators on the `2 ^ 4` sets of cuts commute with the algebras of all four intervals, and two
opposite intervals have index `256` in what commutes with the two others.

## Main definitions

* `FurtherNotions.InnerNet.net`: the net.

## Main results

* `FurtherNotions.InnerNet.minimalIndex_quarters`: the index.
-/

open ConformalNet VonNeumannAlgebra FurtherNotions.SiteNet

noncomputable section

namespace FurtherNotions.InnerNet

/-- The inner points of intervals. -/
def sites : Sites where
  carrier K := Set.Ioo K.lo K.hi
  map {I J} f p := ⟨f ⟨p, Set.Ioo_subset_Icc_self p.2⟩, by
    have h1 : (⟨I.lo, I.lo_mem⟩ : I.carrier) < ⟨p, Set.Ioo_subset_Icc_self p.2⟩ := p.2.1
    have h2 : (⟨p, Set.Ioo_subset_Icc_self p.2⟩ : I.carrier) < ⟨I.hi, I.hi_mem⟩ := p.2.2
    rcases f.isPreserving_or_strictAnti with h | h
    · exact ⟨(f _).2.1.trans_lt (h h1), lt_of_lt_of_le (h h2) (f _).2.2⟩
    · exact ⟨(f _).2.1.trans_lt (h h2), lt_of_lt_of_le (h h1) (f _).2.2⟩⟩
  map_injective {I J} f p q h := by
    have hf : Function.Injective f.toFun :=
      f.isPreserving_or_strictAnti.elim (fun h => h.injective) fun h => h.injective
    have h' := hf (Subtype.ext (congrArg (fun r : Set.Ioo J.lo J.hi => (r : ℝ)) h))
    exact Subtype.ext (congrArg (fun r : I.carrier => (r : ℝ)) h')
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- The net of all operators on the finite sets of inner points. -/
def net : Net := sites.net

/-- The inner points of a subinterval. -/
theorem mem_range_incl {J K : Interval} (hl : K.lo ≤ J.lo) (hr : J.hi ≤ K.hi)
    (q : sites.carrier K) :
    q ∈ Set.range (sites.map (Interval.Emb.incl hl hr)) ↔ q.1 ∈ Set.Ioo J.lo J.hi :=
  ⟨by rintro ⟨p, rfl⟩; exact p.2, fun h => ⟨⟨q.1, h⟩, rfl⟩⟩

/-- **Two opposite intervals of a circle have index `256`** in what commutes with the two others. The
circle consists of an interval and its mirror image, and each of these is cut at two inner points. -/
theorem minimalIndex_quarters (U J₁ J₂ J₃ : Interval) (h₁ : J₁.lo = U.lo) (h₁₂ : J₁.hi = J₂.lo)
    (h₂₃ : J₂.hi = J₃.lo) (h₃ : J₃.hi = U.hi) {hl : U.lo ≤ J₁.lo} {hl' : J₁.hi ≤ U.hi}
    {hc : U.lo ≤ J₂.lo} {hc' : J₂.hi ≤ U.hi} {hr : U.lo ≤ J₃.lo} {hr' : J₃.hi ≤ U.hi} :
    minimalIndex (generated (sites.actions (Interval.Emb.incl hc hc')))
      (generated (sites.actions (Interval.Emb.incl hl hl') ∪
        sites.actions (Interval.Emb.incl hr hr'))).commutant = 256 := by
  classical
  have := J₁.lt
  have := J₂.lt
  have := J₃.lt
  let C : Finset (sites.carrier U) :=
    {⟨J₂.lo, by constructor <;> linarith⟩, ⟨J₂.hi, by constructor <;> linarith⟩}
  have hC : C.card = 2 := Finset.card_pair fun h => J₂.lt.ne (congrArg Subtype.val h)
  refine (sites.minimalIndex_actions (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
    (fun q hq => ?_) C fun q => ?_).trans (by rw [hC]; norm_num)
  · rw [mem_range_incl] at hq ⊢
    rw [mem_range_incl]
    exact ⟨fun h => by linarith [hq.1, h.2], fun h => by linarith [hq.2, h.1]⟩
  · have h1 : U.lo < q.1 ∧ q.1 < U.hi := q.2
    have hq : q ∈ C ↔ q.1 = J₂.lo ∨ q.1 = J₂.hi :=
      (Finset.mem_insert.trans (or_congr_right Finset.mem_singleton)).trans
        (or_congr Subtype.ext_iff Subtype.ext_iff)
    rw [hq, mem_range_incl, mem_range_incl, mem_range_incl]
    simp only [Set.mem_Ioo, not_and, not_lt]
    constructor
    · rintro (h | h) <;> exact ⟨fun _ => by linarith, fun _ => by linarith, fun _ => by linarith⟩
    · rintro ⟨h2, h3, h4⟩
      by_contra! h
      have h5 : J₂.lo < q.1 := lt_of_le_of_ne (h₁₂ ▸ h2 (by rw [h₁]; exact h1.1)) h.1.symm
      have h6 : J₂.hi < q.1 := lt_of_le_of_ne (h3 h5) h.2.symm
      linarith [h4 (by rw [← h₂₃]; exact h6), h1.2]

end FurtherNotions.InnerNet
