/-
The vertices shared by the regions at neighbouring sides of a plate.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.CornerValue
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.LeafGroup
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.EmbeddedRegions
import Canon.Lemmas.NormalSurfaces.Knottedness.PlateBlocks

/-!
# Vertices at the seams of plates

Along the chain of a group that may be collapsed consecutive regions share the vertices at both
ends of their common edge, so the regions that receive neighbouring sides of a plate do.  Hence
what is equal there is equal at all receivers of one plate.

## Main results

* `PlateData.IsPlateOf.vertexSetoid_join`: the two vertices at a seam of a plate.
* `PlateData.IsPlateOf.apply_eq_of_sameCycle`: values that agree at seams agree on a plate.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

/-- Along an outer chain a region and the next share two vertices. -/
theorem IsOuterChain.vertexSetoid_next {out : List (Fin C.size)} {closed : Bool}
    (h : C.IsOuterChain out closed) {k l : ℕ} (hk : k < out.length) (hl : l < out.length)
    (hkl : k + 1 = l ∨ closed = true ∧ k + 1 = out.length ∧ l = 0) :
    C.vertexSetoid (C.next out[l]) out[k] ∧
      C.vertexSetoid (C.next.symm out[k]) (C.next (C.next out[l])) := by
  obtain ⟨hc, hne⟩ := h.circleSetoid_next hk hl hkl
  have hka : C.kind (C.next.symm out[k]) ≠ .glued := by
    rw [← C.kind_next, ← next_apply, Equiv.apply_symm_apply, h.kind _ (List.getElem_mem _)]
    decide
  have hkb : C.kind (C.next out[l]) ≠ .glued := by
    rw [next_apply, C.kind_next, h.kind _ (List.getElem_mem _)]
    decide
  have hmate := (eq_or_eq_boundaryMate hka hkb hc).resolve_left hne.symm
  have hback : C.boundaryMate (C.next out[l]) = C.next.symm out[k] := by
    rw [hmate, boundaryMate_boundaryMate]
  have h₁ := vertexSetoid_next_boundaryMate hka
  have h₂ := vertexSetoid_next_boundaryMate hkb
  rw [← hmate] at h₁
  rw [hback, Equiv.apply_symm_apply] at h₂
  exact ⟨h₂, h₁⟩

/-- Along the chain of a group that may be collapsed a region and the next share two vertices. -/
theorem IsCollapsible.vertexSetoid_chain {V : Finset (Fin C.size)} {r : C.CapRecord}
    (h : C.IsCollapsible V r) {k l : ℕ} (hk : k < r.out.length) (hl : l < r.out.length)
    (hkl : k + 1 = l ∨ r.lakes = 0 ∧ k + 1 = r.out.length ∧ l = 0) :
    C.vertexSetoid (C.next r.out[l]) r.out[k] ∧
      C.vertexSetoid (C.next.symm r.out[k]) (C.next (C.next r.out[l])) := by
  obtain ⟨hQ, D, out, hD, hout, htest⟩ := h
  obtain ⟨hlen₀, hget⟩ := List.forall₂_iff_get.1 hout
  have hlen : r.out.length = out.length := hlen₀
  have hchain : ((C.unglue hQ).plated D).IsOuterChain out (decide (r.lakes = 0)) := by
    rcases htest with h | ⟨-, -, h, -⟩
    exacts [h.chain, h]
  obtain ⟨f, hf, -, -, hold⟩ := D.exists_isPartMap_nil hD
  let φ : Fin ((C.unglue hQ).plated D).size → Fin C.size := f
  have hget' : ∀ (j : ℕ) (hj : j < r.out.length), φ (out[j]'(hlen ▸ hj)) = r.out[j] := by
    intro j hj
    obtain ⟨ho, e⟩ : ∃ h : r.out[j] ∈ D.kept,
        out[j]'(hlen ▸ hj) = D.dartNumber (.old ⟨r.out[j], h⟩) := hget j hj (hlen ▸ hj)
    show f _ = _
    rw [e, hold]
  have hnext : ∀ u, C.next (φ u) = φ (((C.unglue hQ).plated D).next u) := fun u => hf.next u
  have hvert : ∀ u v, ((C.unglue hQ).plated D).vertexSetoid u v →
      C.vertexSetoid (φ u) (φ v) := fun u v huv => by
    refine Setoid.eqvGen_le (s := Setoid.comap φ C.vertexSetoid) (fun x y hxy => ?_) huv
    show C.vertexSetoid (φ x) (φ y)
    rcases hxy with rfl | ⟨hk, rfl⟩
    · exact Relation.EqvGen.rel _ _ (Or.inl (hf.rot x).symm)
    · obtain ⟨hW, hg⟩ := of_kind_unglue_eq (d := φ x) ((hf.kind x).trans hk)
      refine Relation.EqvGen.rel _ _ (Or.inr ⟨hg, ?_⟩)
      rw [← hnext]
      refine congrArg C.next ((hf.glue x).symm.trans ?_)
      exact (glue_unglue hQ _).trans (if_neg hW)
  have hkl' : k + 1 = l ∨ decide (r.lakes = 0) = true ∧ k + 1 = out.length ∧ l = 0 := by
    simpa [hlen] using hkl
  obtain ⟨h₁, h₂⟩ := hchain.vertexSetoid_next (hlen ▸ hk) (hlen ▸ hl) hkl'
  replace h₁ := hvert _ _ h₁
  replace h₂ := hvert _ _ h₂
  rw [← hnext, hget' l hl, hget' k hk] at h₁
  rw [← hnext, ← hnext, hget' l hl] at h₂
  refine ⟨h₁, ?_⟩
  rwa [show φ (((C.unglue hQ).plated D).next.symm out[k]) = C.next.symm r.out[k] from
    C.next.injective <| by
      rw [hnext, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hget' k hk]] at h₂

namespace PlateData.IsPlateOf

variable {D : C.PlateData}

/-- **The regions at neighbouring sides of a plate share the vertices at both ends.** -/
theorem vertexSetoid_join {V : Finset (Fin C.size)} {rs : List C.CapRecord}
    (hD : D.IsPlateOf (C.keptDarts rs) (C.receivedPlates rs)) (hrs : C.IsCollapseList V rs)
    {i : Fin D.sides} {d e : Fin C.size} (hd : D.side i = some d)
    (he : D.side (D.succ i) = some e) :
    C.vertexSetoid (C.next d) e ∧
      C.vertexSetoid (C.next (C.next d)) (C.next (C.next (C.next e))) := by
  classical
  have hkd := D.side_glued _ _ hd
  have hke := D.side_glued _ _ he
  have hrim := D.rim _ _ he
  obtain ⟨p, hp, m, hmn, hi, hsucc, -, -⟩ := hD.exists_block i
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
  simp only [List.length_map] at hmn hsucc
  rw [hd, List.getElem?_map] at hi
  rw [he, List.getElem?_map] at hsucc
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hi.symm
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hsucc.symm
  obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  obtain ⟨hm', rfl⟩ := List.getElem?_eq_some_iff.1 hb
  obtain ⟨h₁, h₂⟩ := (hrs.collapsible s hs).vertexSetoid_chain hm hm' <| by
    by_cases hlt : m + 1 < s.out.length + (s.lakes : ℕ)
    · exact .inl (Nat.mod_eq_of_lt hlt).symm
    · exact .inr ⟨Fin.ext (show (s.lakes : ℕ) = 0 by omega), by omega,
        by rw [show m + 1 = s.out.length + (s.lakes : ℕ) by omega, Nat.mod_self]⟩
  generalize s.out[m] = a at *
  generalize s.out[(m + 1) % (s.out.length + (s.lakes : ℕ))] = b at *
  rw [C.kind_glue] at hkd hke
  have hacross : ∀ x, C.kind x = .glued → C.vertexSetoid x (C.next (C.glue x)) := fun x hx =>
    Relation.EqvGen.rel _ _ (Or.inr ⟨hx, rfl⟩)
  have hkn : C.kind (C.next b) = .glued := by rw [next_apply, C.kind_next, hke]
  have hkp : C.kind (C.next.symm a) = .glued := by
    rw [← C.kind_next, ← next_apply, Equiv.apply_symm_apply, hkd]
  have hb₁ : C.next (C.glue (C.next b)) = C.glue b := C.next_glue_next _ hke
  refine ⟨Setoid.trans' _ (Setoid.symm' _ (hacross a hkd))
    (Setoid.trans' _ (Setoid.symm' _ h₁) (hb₁ ▸ hacross _ hkn)), ?_⟩
  have ha₁ : C.next (C.glue (C.next.symm a)) = C.next (C.next (C.glue a)) := by
    have := C.next_glue_next _ hkp
    rw [show C.rot (C.flip (C.next.symm a)) = C.next (C.next.symm a) from (C.next_apply _).symm,
      Equiv.apply_symm_apply] at this
    exact congrArg C.next this.symm
  have hb₂ :
      C.next (C.glue (C.next (C.next b))) = C.next (C.next (C.next (C.glue b))) := by
    refine C.next.injective ?_
    rw [show C.next (C.glue (C.next (C.next b))) = C.glue (C.next b) from
      C.next_glue_next _ hkn, hb₁, hrim]
  refine Setoid.trans' _ (ha₁ ▸ Setoid.symm' _ (hacross _ hkp))
    (Setoid.trans' _ h₂ (hb₂ ▸ hacross _ ?_))
  rw [next_apply, C.kind_next, hkn]

/-- **Values that agree at the seams of plates agree at all receivers of a plate.** -/
theorem apply_eq_of_sameCycle {kept : Finset (Fin C.size)}
    {plates : List (List (Fin C.size) × ℕ)} (hD : D.IsPlateOf kept plates) {β : Type*}
    (g : Fin D.sides → β)
    (hg : ∀ i d e, D.side i = some d → D.side (D.succ i) = some e → g i = g (D.succ i))
    {i k : Fin D.sides} (hik : D.succ.SameCycle i k) {d e : Fin C.size} (hd : D.side i = some d)
    (he : D.side k = some e) : g i = g k := by
  have hi : i.1 < (plateRows 0 plates).length := by simp [← hD.rows_eq]
  obtain ⟨p, -, off, m, hm, him, hrow⟩ := exists_block_plateRows plates 0 i.1 hi
  set n := p.1.length + p.2
  have hpos : ∀ l < n, ∃ j : Fin D.sides, j.1 = off + l ∧ D.side j = p.1[l]? ∧
      (D.succ j).1 = off + (l + 1) % n := by
    intro l hl
    have e := hrow l hl
    rw [← hD.rows_eq, List.getElem?_ofFn] at e
    split_ifs at e with hj
    simp only [Option.some.injEq, Prod.mk.injEq, Nat.zero_add] at e
    exact ⟨⟨off + l, hj⟩, rfl, e.1, e.2.1⟩
  have hfirst : ∀ l, l < p.1.length → ∀ j j₀ : Fin D.sides, j.1 = off + l → j₀.1 = off →
      g j = g j₀ := by
    intro l
    induction l with
    | zero => exact fun _ j j₀ hj hj₀ => congrArg g (Fin.ext (hj.trans hj₀.symm))
    | succ l ih =>
      intro hl j j₀ hj hj₀
      obtain ⟨j', hj', hs', hn'⟩ := hpos l (by omega)
      obtain ⟨j'', hj'', hs'', -⟩ := hpos (l + 1) (by omega)
      obtain rfl : j'' = j := Fin.ext (hj''.trans hj.symm)
      rw [Nat.mod_eq_of_lt (show l + 1 < n by omega)] at hn'
      obtain rfl : D.succ j' = j'' := Fin.ext (hn'.trans hj''.symm)
      rw [List.getElem?_eq_getElem (by omega)] at hs' hs''
      exact (hg j' _ _ hs' hs'').symm.trans (ih (by omega) j' j₀ hj' hj₀)
  have hblock : ∀ t : ℕ, ∃ l < n, ((D.succ ^ t) i).1 = off + l := by
    intro t
    induction t with
    | zero => exact ⟨m, hm, him⟩
    | succ t ih =>
      obtain ⟨l, hl, ht⟩ := ih
      obtain ⟨j, hj, -, hn⟩ := hpos l hl
      obtain rfl : j = (D.succ ^ t) i := Fin.ext (hj.trans ht.symm)
      exact ⟨_, Nat.mod_lt _ (by omega), by rw [pow_succ', Perm.mul_apply, hn]⟩
  have hlt : ∀ (j : Fin D.sides) (c : Fin C.size), D.side j = some c → ∀ l < n, j.1 = off + l →
      l < p.1.length := by
    intro j c hc l hl hj
    obtain ⟨j', hj', hs, -⟩ := hpos l hl
    obtain rfl : j' = j := Fin.ext (hj'.trans hj.symm)
    exact (List.getElem?_eq_some_iff.1 (hs.symm.trans hc)).1
  obtain ⟨t, rfl⟩ := hik.exists_nat_pow_eq
  obtain ⟨l, hl, ht⟩ := hblock t
  obtain ⟨j₀, hj₀, -, -⟩ := hpos 0 (by omega)
  exact (hfirst m (hlt i d hd m hm him) i j₀ him hj₀).trans
    (hfirst l (hlt _ e he l hl ht) _ j₀ ht hj₀).symm

end PlateData.IsPlateOf

end NormalSurfaces.Knottedness.PatternedComplex
