/-
Disjoint connected pieces in the plane, each with a function that is constant off it.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Nested pieces of a picture in the plane

Let `B i` be disjoint compact connected subsets of the plane, the pieces, and for each of them let
`w i` be a function on the plane which is constant on the preconnected sets that miss `B i` and
vanishes far away, such as a winding number.  Then the pieces are nested: a point of the plane
with some nonzero value has an innermost piece, from which it differs in the value of that piece
only.

## Main results

* `PlaneMap.IsPieceFamily.eq_zero_or_eq_zero`: of two pieces one at least lies outside the other.
* `PlaneMap.IsPieceFamily.exists_innermost`: the innermost piece about a point.
* `PlaneMap.IsPieceFamily.nestedValue_inj`: the values next to the pieces are different.
-/

open Set Bornology

namespace PlaneMap

variable {ι : Type*} {V : ι → Type*} [∀ i, Zero (V i)]

/-- Disjoint compact connected pieces of the plane, each with a function that is constant on the
preconnected sets missing it and vanishes far away. -/
structure IsPieceFamily (B : ι → Set ℂ) (w : ∀ i, ℂ → V i) : Prop where
  /-- A piece is compact. -/
  isCompact : ∀ i, IsCompact (B i)
  /-- A piece is connected. -/
  isConnected : ∀ i, IsConnected (B i)
  /-- Different pieces are disjoint. -/
  disjoint : ∀ i j, i ≠ j → Disjoint (B i) (B j)
  /-- The function of a piece is constant on preconnected sets that miss it. -/
  eq_of_isPreconnected : ∀ i (S : Set ℂ), IsPreconnected S → Disjoint S (B i) →
    ∀ x ∈ S, ∀ y ∈ S, w i x = w i y
  /-- The function of a piece vanishes far away. -/
  eventually_eq_zero : ∀ i, ∀ᶠ x in cobounded ℂ, w i x = 0

namespace IsPieceFamily

variable {B : ι → Set ℂ} {w : ∀ i, ℂ → V i} (h : IsPieceFamily B w)
include h

/-- The function of a piece is constant on every other piece. -/
theorem eq_of_mem_of_ne {i j : ι} (hij : i ≠ j) {x y : ℂ} (hx : x ∈ B j) (hy : y ∈ B j) :
    w i x = w i y :=
  h.eq_of_isPreconnected i _ (h.isConnected j).isPreconnected (h.disjoint j i hij.symm) x hx y hy

private theorem isOpen_component (i : ι) (x : ℂ) :
    IsOpen (connectedComponentIn (B i)ᶜ x) :=
  (h.isCompact i).isClosed.isOpen_compl.connectedComponentIn

/-- The closure of a component off a piece adds points of that piece only, and at least one. -/
private theorem closure_component {i : ι} {x : ℂ} (hx : x ∉ B i) :
    closure (connectedComponentIn (B i)ᶜ x) ⊆ connectedComponentIn (B i)ᶜ x ∪ B i ∧
      (closure (connectedComponentIn (B i)ᶜ x) ∩ B i).Nonempty := by
  have hsub : closure (connectedComponentIn (B i)ᶜ x) ⊆ connectedComponentIn (B i)ᶜ x ∪ B i := by
    intro y hy
    by_cases hyB : y ∈ B i
    · exact .inr hyB
    · refine .inl ?_
      have hpre : IsPreconnected (insert y (connectedComponentIn (B i)ᶜ x)) :=
        isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
          (insert_subset_iff.2 ⟨hy, subset_closure⟩)
      exact hpre.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hx))
        (insert_subset_iff.2 ⟨hyB, connectedComponentIn_subset _ _⟩) (mem_insert _ _)
  refine ⟨hsub, ?_⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hcl : closure (connectedComponentIn (B i)ᶜ x) ⊆ connectedComponentIn (B i)ᶜ x := fun y hy =>
    (hsub hy).resolve_right fun hyB => (hne ▸ (⟨hy, hyB⟩ : y ∈ _ ∩ B i) : y ∈ (∅ : Set ℂ))
  have huniv := IsClopen.eq_univ
    ⟨closure_subset_iff_isClosed.1 hcl, h.isOpen_component i x⟩
    ⟨x, mem_connectedComponentIn hx⟩
  obtain ⟨b, hb⟩ := (h.isConnected i).nonempty
  have hbK : b ∈ connectedComponentIn (B i)ᶜ x := by rw [huniv]; exact mem_univ b
  exact connectedComponentIn_subset _ _ hbK hb

/-- Seen from a point, one of two pieces does not separate it from the other piece. -/
private theorem eq_or_component {i j : ι} (hij : i ≠ j) {x b b' : ℂ} (hx : x ∉ B i)
    (hb : b ∈ B i) (hb' : b' ∈ B j) :
    w i b' = w i x ∨ w j b = w j x ∧
      connectedComponentIn (B i)ᶜ x ⊆ connectedComponentIn (B j)ᶜ x ∧
      closure (connectedComponentIn (B i)ᶜ x) ⊆ (B j)ᶜ := by
  set K := connectedComponentIn (B i)ᶜ x
  obtain ⟨hcl, y, hy, hyB⟩ := h.closure_component hx
  by_cases hK : Disjoint K (B j)
  · have havoid : closure K ⊆ (B j)ᶜ := fun z hz hzj => (hcl hz).elim
      (fun hzK => hK.le_bot ⟨hzK, hzj⟩) fun hzi => (h.disjoint i j hij).le_bot ⟨hzi, hzj⟩
    refine .inr ⟨?_, ?_, havoid⟩
    · refine h.eq_of_isPreconnected j (closure K ∪ B i)
        (isPreconnected_connectedComponentIn.closure.union y hy hyB
          (h.isConnected i).isPreconnected)
        (disjoint_union_left.2 ⟨disjoint_left.2 fun z hz => havoid hz, h.disjoint i j hij⟩)
        b (.inr hb) x (.inl (subset_closure (mem_connectedComponentIn hx)))
    · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hx) fun z hz => havoid (subset_closure hz)
  · obtain ⟨z, hzK, hzj⟩ := not_disjoint_iff.1 hK
    exact .inl (h.eq_of_isPreconnected i (K ∪ B j)
      (isPreconnected_connectedComponentIn.union z hzK hzj (h.isConnected j).isPreconnected)
      (disjoint_union_left.2 ⟨disjoint_left.2 fun z hz => connectedComponentIn_subset _ _ hz,
        h.disjoint j i hij.symm⟩)
      b' (.inr hb') x (.inl (mem_connectedComponentIn hx)))

/-- Of two pieces one at least lies outside the other. -/
theorem eq_zero_or_eq_zero {i j : ι} (hij : i ≠ j) {b b' : ℂ} (hb : b ∈ B i) (hb' : b' ∈ B j) :
    w i b' = 0 ∨ w j b = 0 := by
  have hout : ∀ k, ∀ᶠ x in cobounded ℂ, x ∉ B k := fun k => (h.isCompact k).isBounded
  obtain ⟨x, ⟨hxi, hxj⟩, hi, hj⟩ := (((hout i).and (hout j)).and
    ((h.eventually_eq_zero i).and (h.eventually_eq_zero j))).exists
  rcases h.eq_or_component hij hxi hb hb' with he | ⟨he, -⟩
  · exact .inl (he.trans hi)
  · exact .inr (he.trans hj)

/-- **The innermost piece about a point.**  Among finitely many pieces off the point, some of
which have a nonzero value there, there is one with a nonzero value at the point such that the
other values at the point are those at this piece. -/
theorem exists_innermost (s : Finset ι) {x : ℂ} (hx : ∀ j ∈ s, x ∉ B j) {b : ι → ℂ}
    (hb : ∀ j, b j ∈ B j) (hne : ∃ j ∈ s, w j x ≠ 0) :
    ∃ i ∈ s, w i x ≠ 0 ∧ ∀ j ∈ s, j ≠ i → w j (b i) = w j x := by
  classical
  obtain ⟨i, hi, hmin⟩ := (s.filter fun j => w j x ≠ 0).exists_minimalFor
    (fun j => connectedComponentIn (B j)ᶜ x)
    (hne.imp fun j hj => Finset.mem_filter.2 hj)
  obtain ⟨his, hiw⟩ := Finset.mem_filter.1 hi
  refine ⟨i, his, hiw, fun j hj hji => ?_⟩
  rcases h.eq_or_component hji.symm (hx i his) (hb i) (hb j) with he | ⟨he, -⟩
  swap
  · exact he
  have hz : w j (b i) = 0 :=
    (h.eq_zero_or_eq_zero hji.symm (hb i) (hb j)).resolve_left (he ▸ hiw)
  by_contra hne'
  have hjw : w j x ≠ 0 := hz ▸ Ne.symm hne'
  rcases h.eq_or_component hji (hx j hj) (hb j) (hb i) with he' | ⟨-, hsub, havoid⟩
  · exact hne' he'
  · have hback := hmin (Finset.mem_filter.2 ⟨hj, hjw⟩) hsub
    obtain ⟨y, hy, hyB⟩ := (h.closure_component (hx i his)).2
    exact havoid (closure_mono hback hy) hyB

end IsPieceFamily

/-- The value at a piece, with the value of the piece itself set to `a`. -/
def nestedValue [DecidableEq ι] (w : ∀ i, ℂ → V i) (b : ι → ℂ) (i : ι) (a : V i) : ∀ j, V j :=
  Function.update (fun j => w j (b i)) i a

namespace IsPieceFamily

variable [DecidableEq ι] {B : ι → Set ℂ} {w : ∀ i, ℂ → V i} (h : IsPieceFamily B w)
include h

/-- The values inside different pieces are different. -/
theorem nestedValue_inj {b : ι → ℂ} (hb : ∀ j, b j ∈ B j) {i j : ι} {a : V i} {a' : V j}
    (ha : a ≠ 0) (ha' : a' ≠ 0) (he : nestedValue w b i a = nestedValue w b j a') : i = j := by
  by_contra hij
  have h1 := congrFun he i
  have h2 := congrFun he j
  simp only [nestedValue, Function.update_self, Function.update_of_ne hij] at h1
  simp only [nestedValue, Function.update_self, Function.update_of_ne (Ne.symm hij)] at h2
  rcases h.eq_zero_or_eq_zero hij (hb i) (hb j) with h0 | h0
  · exact ha (h1.trans h0)
  · exact ha' (h2.symm.trans h0)

/-- The values at a point off the pieces are `0` or those inside a piece. -/
theorem exists_eq_nestedValue [Fintype ι] {x : ℂ} (hx : ∀ j, x ∉ B j) {b : ι → ℂ}
    (hb : ∀ j, b j ∈ B j) (hne : ∃ j, w j x ≠ 0) :
    ∃ i, w i x ≠ 0 ∧ (fun j => w j x) = nestedValue w b i (w i x) := by
  obtain ⟨i, -, hi, he⟩ := h.exists_innermost Finset.univ (fun j _ => hx j) hb
    (hne.imp fun j hj => ⟨Finset.mem_univ j, hj⟩)
  refine ⟨i, hi, funext fun j => ?_⟩
  by_cases hji : j = i
  · subst hji; exact (Function.update_self j _ _).symm
  · rw [nestedValue, Function.update_of_ne hji]
    exact (he j (Finset.mem_univ j) hji).symm

/-- Just outside a piece the values are `0` or those inside another piece. -/
theorem exists_outer_eq_nestedValue [Fintype ι] {b : ι → ℂ} (hb : ∀ j, b j ∈ B j) (i : ι)
    (hne : ∃ j ≠ i, w j (b i) ≠ 0) :
    ∃ k ≠ i, w k (b i) ≠ 0 ∧ nestedValue w b i 0 = nestedValue w b k (w k (b i)) := by
  obtain ⟨k, hk, hkw, he⟩ := h.exists_innermost (Finset.univ.erase i) (x := b i)
    (fun j hj hm => (h.disjoint j i (Finset.ne_of_mem_erase hj)).le_bot ⟨hm, hb i⟩) hb
    (hne.imp fun j hj => ⟨Finset.mem_erase.2 ⟨hj.1, Finset.mem_univ j⟩, hj.2⟩)
  have hki := Finset.ne_of_mem_erase hk
  refine ⟨k, hki, hkw, funext fun j => ?_⟩
  by_cases hji : j = i
  · subst hji
    rw [nestedValue, nestedValue, Function.update_self, Function.update_of_ne hki.symm,
      (h.eq_zero_or_eq_zero hki (hb k) (hb j)).resolve_left hkw]
  · rw [nestedValue, nestedValue, Function.update_of_ne hji]
    by_cases hjk : j = k
    · subst hjk; rw [Function.update_self]
    · rw [Function.update_of_ne hjk]
      exact (he j (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩) hjk).symm

end IsPieceFamily

end PlaneMap
