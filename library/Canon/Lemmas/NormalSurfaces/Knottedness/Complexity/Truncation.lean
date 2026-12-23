/-
Truncation against prisms and ranks.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.CellMap
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.PrismPieces
import Canon.Lemmas.NormalSurfaces.Knottedness.TruncateCells

/-!
# Truncation, prisms and ranks

Truncating a bridge adds three darts to a cell and takes one bridge dart, so the weight stays and
the complexity falls.  A truncated edge of a prism is a vertical, and the prism gets one more side,
a lake.

## Main results

* `PatternedComplex.isPrismCell_truncate`: prisms stay prisms.
* `PatternedComplex.weight_truncate`, `PatternedComplex.cellRank_truncate_le`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

open scoped Classical

variable {C : PatternedComplex}

/-- A bridge dart among given darts is one of them on a bridge. -/
theorem mem_bridgeDarts {K : Finset (Fin C.size)} {x : Fin C.size} :
    x ∈ bridgeDarts K ↔ x ∈ K ∧ C.IsBridge x := by
  simp [bridgeDarts]

variable {E : Fin C.size → Bool} (hE : C.IsTruncatable E)
include hE

/-- The cell of an old dart after truncation. -/
theorem mem_cellDarts_truncate_iff {d : Fin C.size} {u : C.TruncDart E} :
    truncEquiv E u ∈ cellDarts (C := truncate hE) (truncEquiv E (.old d)) ↔
      truncOrigin u ∈ cellDarts d := by
  refine (PatternedComplex.mem_cellDarts (C := truncate hE)).trans
    (Iff.trans ⟨fun h => cellSetoid_origins hE (u := .old d) h, fun h => ?_⟩
      (PatternedComplex.mem_cellDarts (C := C)).symm)
  exact Setoid.trans' _ (cellSetoid_old hE h) (Setoid.symm' _ (cellSetoid_truncOrigin hE u))

/-- The rotation at a truncated old dart. -/
private theorem rotation_truncated (x : Fin C.size) (hx : E x = true) :
    truncNext hE (truncFlip (.old x)) = .across ⟨x, hx⟩ := by
  simp only [truncFlip, dif_pos hx, truncNext]

/-- The rotation at an old dart when neither it nor the one before is truncated. -/
private theorem rotation_old (x : Fin C.size) (hx : E x ≠ true)
    (hx' : E (C.rot (C.rot x)) ≠ true) :
    truncNext hE (truncFlip (.old x)) = .old (C.rot x) := by
  rw [truncNext_truncFlip_old hE hx, dif_neg hx']

/-- The rotation at an old dart after a truncated one. -/
private theorem rotation_back (x : Fin C.size) (hx : E x ≠ true)
    (hx' : E (C.rot (C.rot x)) = true) :
    truncNext hE (truncFlip (.old x)) = .back ⟨_, hx'⟩ := by
  rw [truncNext_truncFlip_old hE hx, dif_pos hx']

/-- The rotation at a side of a truncated edge. -/
private theorem rotation_side (w : {d // E d = true}) :
    truncNext hE (truncFlip (.side w)) = .old (C.rot (C.flip w.1)) := by
  simp only [truncFlip, truncNext, next_apply]
  exact dif_neg (hE.rot_rot_false ((hE.flip w.1).trans w.2))

/-- Old darts are in one new region exactly when they are in one old region. -/
private theorem old_sameRegion_old (c x : Fin C.size) :
    (truncate hE).SameRegion (truncEquiv E (.old c)) (truncEquiv E (.old x)) ↔
      C.SameRegion c x := by
  simp only [sameRegion_truncate_iff hE, truncRegion, Sum.inl.injEq]
  exact ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩

/-- The back of a truncated edge is in the region of the dart before it. -/
private theorem old_sameRegion_back (c : Fin C.size) (w : {d // E d = true}) :
    (truncate hE).SameRegion (truncEquiv E (.old c)) (truncEquiv E (.back w)) ↔
      C.SameRegion c (C.rot (C.rot w.1)) := by
  simp only [sameRegion_truncate_iff hE, truncRegion, Sum.inl.injEq]
  exact ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩

/-- The two new lakes of a truncated edge hold no old dart. -/
private theorem not_sameRegion_new (c : Fin C.size) (w : {d // E d = true}) :
    ¬ (truncate hE).SameRegion (truncEquiv E (.old c)) (truncEquiv E (.side w)) ∧
      ¬ (truncate hE).SameRegion (truncEquiv E (.old c)) (truncEquiv E (.across w)) := by
  simp [sameRegion_truncate_iff hE, truncRegion]

/-- Crossing from one end of a prism leads to the other end after truncation too. -/
private theorem sameRegion_crossEnd_truncate {d c c' : Fin C.size} {V : Finset (Fin C.size)}
    (h : IsPrism d V) (hendE : ∀ e, C.rot e ∈ V → E e ≠ true)
    (hpredE : ∀ e, C.rot e ∈ V → E (C.rot (C.rot e)) ≠ true)
    (hnextE : ∀ v ∈ V, E (C.rot (C.flip v)) ≠ true)
    (hc : ∀ e, C.SameRegion c e → C.rot e ∈ V)
    (hA : ∀ e, C.SameRegion c e → C.SameRegion c' (crossEnd e)) :
    ∀ u, (truncate hE).SameRegion (truncEquiv E (.old c)) u →
      (truncate hE).SameRegion (truncEquiv E (.old c')) (crossEnd u) := by
  intro u hu
  obtain ⟨u, rfl⟩ := (truncEquiv E).surjective u
  simp only [crossEnd, truncate_rot, truncate_flip]
  rcases u with x | w | w | w
  · rw [old_sameRegion_old hE] at hu
    have hx := hc x hu
    rw [rotation_old hE x (hendE x hx) (hpredE x hx)]
    by_cases hv : E (C.rot x) = true
    · have hfv : E (C.flip (C.rot x)) = true := (hE.flip _).trans hv
      rw [show truncFlip (.old (C.rot x)) = .side ⟨_, hv⟩ from dif_pos hv, rotation_side hE,
        rotation_back hE _ (hE.rot_false hfv)
          (by rw [C.rot_rot_rot]; exact hfv), old_sameRegion_back hE]
      simp only [C.rot_rot_rot]
      exact hA x hu
    · have hfv : E (C.flip (C.rot x)) ≠ true := fun h' => hv ((hE.flip _).symm.trans h')
      rw [show truncFlip (.old (C.rot x)) = .old (C.flip (C.rot x)) from dif_neg hv,
        rotation_old hE _ hfv (hendE _ (h.rot_crossEnd_mem hx)),
        rotation_old hE _ (hnextE _ hx) (by rw [C.rot_rot_rot]; exact hfv), old_sameRegion_old hE]
      exact hA x hu
  · exact absurd hu (not_sameRegion_new hE c w).1
  · exact absurd hu (not_sameRegion_new hE c w).2
  · rw [old_sameRegion_back hE] at hu
    have hfw : E (C.flip w.1) = true := (hE.flip _).trans w.2
    simp only [truncFlip, truncNext]
    rw [dif_pos hfw]
    simp only
    rw [old_sameRegion_old hE]
    simpa only [crossEnd, C.rot_rot_rot] using hA _ hu

/-- **Prisms stay prisms.** -/
theorem isPrismCell_truncate (hC : C.IsSpherical) {d : Fin C.size} (hp : IsPrismCell d) :
    IsPrismCell (C := truncate hE) (truncEquiv E (.old d)) := by
  obtain ⟨V, h⟩ := hp
  obtain ⟨a, b, hac, hbc, hka, hkb, hab, hends, hA, hB⟩ := h.exists_ends hC
  -- end edges are not truncated
  have hlake : ∀ x, C.kind x = .lake → E x ≠ true := fun x hx hxE => by
    simp [hE.kind x hxE] at hx
  have hflipLake : ∀ x, C.kind (C.flip x) = .lake → E x ≠ true := fun x hx hxE =>
    hlake _ hx ((hE.flip x).trans hxE)
  have hendE : ∀ e, C.rot e ∈ V → E e ≠ true := fun e he => hlake e (h.kind_end_dart he)
  have hpredE : ∀ e, C.rot e ∈ V → E (C.rot (C.rot e)) ≠ true := fun e he =>
    hflipLake _ ((kind_flip_rot_rot e).trans (h.kind_end_dart he))
  have hnextE : ∀ v ∈ V, E (C.rot (C.flip v)) ≠ true := fun v hv =>
    hflipLake _ (by simpa only [next_apply] using h.kind_end v hv)
  have hcross := fun c c' =>
    sameRegion_crossEnd_truncate (c := c) (c' := c') hE h hendE hpredE hnextE
  have hVa : C.rot a ∈ V := (hends a).2 (Or.inl (Perm.SameCycle.refl _ _))
  have hVb : C.rot b ∈ V := (hends b).2 (Or.inr (Perm.SameCycle.refl _ _))
  -- being an end dart after truncation
  have hIs : ∀ x, C.rot x ∈ V →
      (truncate hE).SameRegion (truncEquiv E (.old a)) (truncEquiv E (.old x)) ∨
        (truncate hE).SameRegion (truncEquiv E (.old b)) (truncEquiv E (.old x)) := fun x hx => by
    simpa only [old_sameRegion_old hE] using (hends x).1 hx
  have hIsBack : ∀ w : {d // E d = true}, w.1 ∈ V →
      (truncate hE).SameRegion (truncEquiv E (.old a)) (truncEquiv E (.back w)) ∨
        (truncate hE).SameRegion (truncEquiv E (.old b)) (truncEquiv E (.back w)) := fun w hw => by
    simpa only [old_sameRegion_back hE] using (hends _).1 (by rw [C.rot_rot_rot]; exact hw)
  have hvert : ∀ x ∈ cellDarts d, E x = true → x ∈ V := fun x hx hxE => by
    rcases h.cases_of_mem hx with hv | hv | hv
    · exact absurd hxE (hendE x hv)
    · exact hv
    · exact absurd hxE (hflipLake x (h.kind_end_dart hv))
  refine isPrismCell_of_ends (hC.truncate hE)
    ((mem_cellDarts_truncate_iff hE (u := .old a)).2 hac)
    ((mem_cellDarts_truncate_iff hE (u := .old b)).2 hbc)
    ((truncate_kind hE (.old a)).trans hka) ((truncate_kind hE (.old b)).trans hkb)
    (fun hh => hab ((old_sameRegion_old hE a b).1 hh)) (fun x hx => ?_) (fun e he he' => ?_)
    (hcross a b (fun e he => (hends e).2 (Or.inl he)) hA)
    (hcross b a (fun e he => (hends e).2 (Or.inr he)) hB)
  · obtain ⟨u, rfl⟩ := (truncEquiv E).surjective x
    have hu := (mem_cellDarts_truncate_iff hE).1 hx
    rcases u with x | w | w | w
    · obtain ⟨e, hxe, he⟩ := h.exists_end_atTail (x := x) hu
      rcases hxe with rfl | rfl | rfl
      · exact ⟨_, Or.inl rfl, hIs _ he⟩
      · have hxE : E x ≠ true := by
          have := hpredE _ he
          rwa [C.rot_rot_rot] at this
        by_cases hv : E (C.rot (C.rot x)) = true
        · refine ⟨truncEquiv E (.back ⟨_, hv⟩), Or.inr (Or.inl ?_), hIsBack _ he⟩
          rw [truncate_rot, rotation_back hE x hxE hv]
        · refine ⟨truncEquiv E (.old (C.rot x)), Or.inr (Or.inl ?_), hIs _ he⟩
          rw [truncate_rot, rotation_old hE x hxE hv]
      · rw [C.rot_rot_rot] at he
        refine ⟨truncEquiv E (.old (C.rot (C.rot x))), Or.inr (Or.inr ?_),
          hIs _ (by rwa [C.rot_rot_rot])⟩
        rw [truncate_rot, truncate_rot]
        by_cases hv : E x = true
        · rw [rotation_truncated hE x hv]
          simp only [truncFlip, truncNext]
          rfl
        · rw [rotation_old hE x hv (hendE _ (by rwa [C.rot_rot_rot])),
            rotation_old hE (C.rot x) ?_ (by rwa [C.rot_rot_rot])]
          have := hpredE (C.rot (C.rot x)) (by rwa [C.rot_rot_rot])
          rwa [C.rot_rot_rot] at this
    · have hv := hvert _ hu w.2
      refine ⟨truncEquiv E (.back ⟨C.flip w.1, (hE.flip _).trans w.2⟩), Or.inr (Or.inr ?_),
        hIsBack _ (h.flip_mem _ hv)⟩
      have hfw : E (C.flip w.1) = true := (hE.flip _).trans w.2
      rw [truncate_rot, truncate_rot, rotation_side hE, rotation_back hE _ (hE.rot_false hfw)
        (by rw [C.rot_rot_rot]; exact hfw)]
      simp only [C.rot_rot_rot]
      rfl
    · have hv := hvert _ hu w.2
      refine ⟨truncEquiv E (.old (C.rot (C.rot w.1))), Or.inr (Or.inl ?_),
        hIs _ (by rwa [C.rot_rot_rot])⟩
      rw [truncate_rot]
      rfl
    · exact ⟨_, Or.inl rfl, hIsBack w (hvert _ hu w.2)⟩
  · obtain ⟨u, rfl⟩ := (truncEquiv E).surjective e
    rw [truncate_rot] at he'
    rcases u with x | w | w | w
    · simp only [old_sameRegion_old hE] at he
      have hx := (hends x).2 he
      rw [rotation_old hE x (hendE x hx) (hpredE x hx)] at he'
      simp only [old_sameRegion_old hE] at he'
      exact h.rot_notMem hx ((hends _).2 he')
    · exact he.elim (not_sameRegion_new hE a w).1 (not_sameRegion_new hE b w).1
    · exact he.elim (not_sameRegion_new hE a w).2 (not_sameRegion_new hE b w).2
    · exact he'.elim (not_sameRegion_new hE a _).1 (not_sameRegion_new hE b _).1

/-- The darts of the cell of an old dart: the old ones and three for each truncated one. -/
theorem card_cellDarts_truncate (d : Fin C.size) :
    (cellDarts (C := truncate hE) (truncEquiv E (.old d))).card =
      (cellDarts d).card + 3 * ({x ∈ cellDarts d | E x = true} : Finset (Fin C.size)).card := by
  have key : ∀ K : Finset (Fin (truncSize E)),
      (∀ u, truncEquiv E u ∈ K ↔ truncOrigin u ∈ cellDarts d) →
      K.card = (cellDarts d).card + 3 * ({x ∈ cellDarts d | E x = true} : Finset _).card := by
    intro K hK
    have h₁ : K.map ((truncEquiv E).symm.trans (truncSumEquiv E)).toEmbedding =
        (cellDarts d).disjSum (({e | e.1 ∈ cellDarts d} : Finset {x // E x = true}) ×ˢ
          (Finset.univ : Finset (Fin 3))) := by
      ext z
      obtain ⟨u, rfl⟩ := (truncSumEquiv E).surjective z
      rw [Finset.mem_map_equiv]
      simp only [symm_trans_apply, symm_apply_apply, symm_symm, hK]
      rcases u with x | w | w | w <;> simp [truncSumEquiv, truncOrigin]
    have h₂ : ({e | e.1 ∈ cellDarts d} : Finset {x // E x = true}).card =
        ({x ∈ cellDarts d | E x = true} : Finset (Fin C.size)).card := by
      rw [← Finset.card_map (Function.Embedding.subtype fun x => E x = true)]
      refine congrArg Finset.card (Finset.ext fun x => ?_)
      simp
    have h₃ := congrArg Finset.card h₁
    rw [Finset.card_map, Finset.card_disjSum, Finset.card_product, h₂, Finset.card_univ,
      Fintype.card_fin] at h₃
    omega
  exact key _ fun u => mem_cellDarts_truncate_iff hE

/-- The bridges after truncation are the old ones that are not truncated. -/
theorem card_bridgeDarts_truncate (d : Fin C.size) :
    (bridgeDarts (C := truncate hE) (cellDarts (truncEquiv E (.old d)))).card =
      ({x ∈ bridgeDarts (cellDarts d) | E x ≠ true} : Finset (Fin C.size)).card := by
  have key : ∀ K : Finset (Fin (truncSize E)),
      (∀ u, truncEquiv E u ∈ K ↔ truncOrigin u ∈ cellDarts d ∧
        truncKind u = .glued ∧ truncKind (truncFlip u) = .glued) →
      K.card = ({x ∈ bridgeDarts (cellDarts d) | E x ≠ true} : Finset (Fin C.size)).card := by
    intro K hK
    refine (Finset.card_bij (fun x _ => truncEquiv E (.old x)) (fun x hx => ?_)
      (fun x _ y _ e => by simpa using (truncEquiv E).injective e) fun e he => ?_).symm
    · simp only [Finset.mem_filter, mem_bridgeDarts] at hx
      exact (hK _).2 ⟨hx.1.1, hx.1.2.1,
        by simpa [truncFlip, hx.2, truncKind] using hx.1.2.2⟩
    · obtain ⟨u, rfl⟩ := (truncEquiv E).surjective e
      obtain ⟨hu, hk, hk'⟩ := (hK u).1 he
      rcases u with x | w | w | w
      · by_cases hx : E x = true
        · simp [truncFlip, truncKind, hx] at hk'
        · refine ⟨x, ?_, rfl⟩
          simp only [truncFlip, dif_neg hx, truncKind] at hk hk'
          exact Finset.mem_filter.2 ⟨mem_bridgeDarts.2 ⟨hu, hk, hk'⟩, hx⟩
      · simp [truncKind] at hk
      · simp [truncKind] at hk
      · exact absurd hk (hE.third w.1 w.2)
  refine key _ fun u => (mem_bridgeDarts (C := truncate hE)).trans
    (and_congr (mem_cellDarts_truncate_iff hE) (and_congr ?_ ?_))
  · exact iff_of_eq (congrArg (· = RegionKind.glued) (truncate_kind hE u))
  · exact iff_of_eq (congrArg (· = RegionKind.glued)
      ((congrArg (truncate hE).kind (truncate_flip hE u)).trans (truncate_kind hE _)))

/-- **The weight stays.** -/
theorem weight_truncate (d : Fin C.size) :
    weight (cellDarts (C := truncate hE) (truncEquiv E (.old d))) = weight (cellDarts d) := by
  have hsub : ({x ∈ cellDarts d | E x = true} : Finset (Fin C.size)) =
      {x ∈ bridgeDarts (cellDarts d) | E x = true} := by
    ext x
    simp only [Finset.mem_filter, mem_bridgeDarts, IsBridge]
    exact ⟨fun hx => ⟨⟨hx.1, hE.kind x hx.2, hE.kind _ ((hE.flip x).trans hx.2)⟩, hx.2⟩,
      fun hx => ⟨hx.1.1, hx.2⟩⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := bridgeDarts (cellDarts d))
    fun x => E x = true
  rw [← hsub] at hsum
  rw [weight, weight, card_cellDarts_truncate, card_bridgeDarts_truncate]
  simp only [ne_eq]
  omega

/-- **The rank does not rise.** -/
theorem cellRank_truncate_le {d : Fin C.size} (hw : weight (cellDarts d) ≤ 120)
    (hglue : ∀ x ∈ cellDarts d, C.kind x = .glued →
      (truncate hE).IsCore (truncEquiv E (.old (C.glue x))) → C.IsCore (C.glue x)) :
    (truncate hE).cellRank (truncEquiv E (.old d)) ≤ C.cellRank d := by
  by_cases hn : ∀ x ∈ cellDarts d, E x ≠ true
  · have hm : IsCellMap (C' := truncate hE) (fun x => truncEquiv E (.old x)) d := by
      refine ⟨fun x _ y _ e => by simpa using (truncEquiv E).injective e, fun x hx => ?_,
        fun x hx => ?_, fun x _ => Or.inl (truncate_kind hE _)⟩
      · rw [truncate_rot, truncNext_truncFlip_old hE (hn x hx),
          dif_neg (hn _ (rot_mem_cellDarts (rot_mem_cellDarts hx)))]
      · rw [truncate_flip]
        simp only [truncFlip, dif_neg (hn x hx)]
        rfl
    refine hm.cellRank_le hw fun x hx hk hc => hglue x hx (hm.kind_eq_glued hx hk) ?_
    rwa [truncate_glue] at hc
  · obtain ⟨x₀, hx₀, hxE⟩ : ∃ x ∈ cellDarts d, E x = true := by simpa using hn
    have hb : (bridgeDarts (C := truncate hE) (cellDarts (truncEquiv E (.old d)))).card <
        (bridgeDarts (cellDarts d)).card := by
      rw [card_bridgeDarts_truncate]
      exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨x₀, Finset.mem_filter.2
        ⟨hx₀, hE.kind x₀ hxE, hE.kind _ ((hE.flip x₀).trans hxE)⟩, by simp [hxE]⟩)
    have hlt : complexity (C := truncate hE) (cellDarts (truncEquiv E (.old d))) <
        complexity (cellDarts d) := by
      have hw' := weight_truncate hE d
      obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := card_le_weight (cellDarts d)
      obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ :=
        card_le_weight (cellDarts (C := truncate hE) (truncEquiv E (.old d)))
      simp only [complexity, censusCode, hw'] at hw b₁ b₂ ⊢
      omega
    exact cellRank_le ((weight_truncate hE d).trans_le hw) hlt.le fun e => absurd e hlt.ne

end NormalSurfaces.Knottedness.PatternedComplex
