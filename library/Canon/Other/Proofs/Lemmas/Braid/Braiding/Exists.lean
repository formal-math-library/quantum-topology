import Canon.Other.Proofs.Lemmas.Braid.Braiding.Order
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Sigma

/-!
# Every link has a translate with a cutting

The parts of the clockwise arcs of a centred link in general position form a cutting, ranked by
the distance of their middles from the origin.
-/

noncomputable section

open Set Function

namespace Canon.Braiding

/-- A finite family of reals can be ranked injectively in increasing order. -/
theorem exists_rank {ι : Type*} [Fintype ι] (r : ι → ℝ) :
    ∃ rank : ι → ℕ, Injective rank ∧ ∀ j k, rank j < rank k → r j ≤ r k := by
  let e := Fintype.equivFin ι
  let σ := Tuple.sort (r ∘ e.symm)
  refine ⟨fun k => σ.symm (e k), fun j k h => ?_, fun j k h => ?_⟩
  · exact e.injective (σ.symm.injective (Fin.ext h))
  · have := Tuple.monotone_sort (r ∘ e.symm) (show σ.symm (e j) ≤ σ.symm (e k) from h.le)
    simpa [σ] using this

variable {L : Link} {t₀ : Fin L.numComponents → ℝ} {m M ν ρ η w : ℝ}
  (h : Fine L t₀ m M ν ρ η w)
include h

/-- A part starts where the shadow starts to turn clockwise or where another part ends. -/
theorem Fine.lo_cases (k : Part L t₀ w) :
    (L.turn k.1 k.lo = 0 ∧ ∀ t ∈ Ico (k.lo - w) k.lo, 0 < L.turn k.1 t) ∨
      (L.turn k.1 k.lo < 0 ∧ ∃ j : Part L t₀ w, j.1 = k.1 ∧ j.hi = k.lo) := by
  rcases h.lo_eq_or k with e | e
  · exact .inl ⟨(h.turn_lo_eq_zero_iff k).2 e, by
      rw [e]; exact (h.turn_beyond _ _ k.2.1.2).1⟩
  · refine .inr ⟨?_, ?_⟩
    · refine k.isArc.neg _ ⟨by linarith [h.w_pos], ?_⟩
      linarith [(h.length_mem k).1, h.hi_le_right k, h.w_pos]
    · have hp : 0 < (k.2.2 : ℕ) := Nat.pos_of_ne_zero fun e0 => by
        simp [Part.lo, cut, e0] at e
        linarith [h.w_pos]
      refine ⟨⟨k.1, k.2.1, ⟨(k.2.2 : ℕ) - 1, by omega⟩⟩, rfl, ?_⟩
      simp [Part.lo, Part.hi, Nat.sub_add_cancel hp]

/-- A part ends where the shadow stops turning clockwise or where another part starts. -/
theorem Fine.hi_cases (k : Part L t₀ w) :
    (L.turn k.1 k.hi = 0 ∧ ∀ t ∈ Ioc k.hi (k.hi + w), 0 < L.turn k.1 t) ∨
      (L.turn k.1 k.hi < 0 ∧ ∃ j : Part L t₀ w, j.1 = k.1 ∧ j.lo = k.hi) := by
  rcases h.hi_eq_or k with e | e
  · exact .inl ⟨(h.turn_hi_eq_zero_iff k).2 e, by
      rw [e]; exact (h.turn_beyond _ _ k.2.1.2).2.1⟩
  · refine .inr ⟨?_, ?_⟩
    · refine k.isArc.neg _ ⟨?_, by linarith [h.w_pos]⟩
      linarith [(h.length_mem k).1, h.left_le_lo k, h.w_pos]
    · have hp : (k.2.2 : ℕ) + 1 < numParts w k.2.1 :=
        (show (k.2.2 : ℕ) + 1 ≤ _ from k.2.2.2).lt_of_ne fun e0 => by
          rw [Part.hi, e0, cut_numParts h.w_pos (h.margin _ _ k.2.1.2).1] at e
          linarith [h.w_pos]
      exact ⟨⟨k.1, k.2.1, ⟨_, hp⟩⟩, rfl, rfl⟩

/-- The parts cover the parameters at which the shadow does not turn anticlockwise. -/
theorem Fine.cover (hc : L.IsCentred) (i : Fin L.numComponents) (t : ℝ) (ht : L.turn i t ≤ 0) :
    ∃ k : Part L t₀ w, k.1 = i ∧ ∃ n : ℤ, t - n ∈ Icc k.lo k.hi := by
  obtain ⟨x, hx, n, hn⟩ := exists_mem_arcs hc (h.turn_pos i) ht
  obtain ⟨p, hp⟩ := exists_mem_part h.w_pos (h.margin i x hx).1 hn
  exact ⟨⟨i, ⟨x, hx⟩, p⟩, rfl, n, hp⟩

/-- The parts of the clockwise arcs form a cutting. -/
def Fine.cutting (hc : L.IsCentred) (rank : Part L t₀ w → ℕ) (hinj : Injective rank)
    (hrank : ∀ j k, rank j < rank k → sqRadius L j.1 j.mid ≤ sqRadius L k.1 k.mid) :
    Cutting L (Part L t₀ w) :=
  Cutting.mk Sigma.fst Part.lo Part.hi (fun k => L.shadow k.1 k.mid) (fun k => k.side ν) rank w
    h.w_pos (fun k => (h.length_mem k).1)
    (fun k => by linarith [(h.length_mem k).2, h.short, h.w_pos]) hinj
    (fun k _ ht => (half_pos (pow_pos h.bounds.pos 2)).trans_le (h.dot_pos k ht))
    (fun k _ ht => h.free k ht) (fun k _ ht => h.ahead_lo k ht) (fun k _ ht => h.ahead_hi k ht)
    (fun k _ ht => h.cross_ne k ht) (fun k _ ht => h.turn_neg_part k ht) h.lo_cases h.hi_cases
    (h.cover hc) (fun _ _ hne he _ _ ht hs => h.overlap hne he ht hs)
    (fun j k hside hlt _ ht _ hs hfar _ hτ =>
      h.order (fun e => hlt.ne (congrArg rank e)) hside ht hs hfar hτ (hrank j k hlt))

omit h in
/-- A centred link in general position has cuttings into parts below any bound. -/
theorem exists_cutting_of_isCentred (hL : L.IsGeneric) (hc : L.IsCentred) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (C : Cutting L ι), C.w < δ := by
  obtain ⟨t₀, m, M, ν, ρ, η, w, hw, h⟩ := exists_fine hL hc hδ
  have : ∀ i, Finite (arcs L i (t₀ i)) := fun i => (finite_arcs hc i (t₀ i)).to_subtype
  let _ : Fintype (Part L t₀ w) := Fintype.ofFinite _
  obtain ⟨rank, hinj, hrank⟩ := exists_rank fun k : Part L t₀ w => sqRadius L k.1 k.mid
  exact ⟨Part L t₀ w, inferInstance, h.cutting hc rank hinj hrank, hw⟩

omit h in
/-- A translate of every link in general position has a cutting. -/
theorem exists_cutting (L : Link) (hL : L.IsGeneric) :
    ∃ L' : Link, L.IsIsotopic L' ∧ L'.IsGeneric ∧
      ∃ (ι : Type) (_ : Fintype ι), Nonempty (Cutting L' ι) := by
  obtain ⟨L', hiso, hL', hc⟩ := exists_isCentred hL
  obtain ⟨ι, hι, C, -⟩ := exists_cutting_of_isCentred hL' hc one_pos
  exact ⟨L', hiso, hL', ι, hι, ⟨C⟩⟩

end Canon.Braiding
