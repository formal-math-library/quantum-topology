/-
The double points of projected polygons at the instant a vertex crosses an edge.
-/
import Canon.Lemmas.LowDimensionalTopology.Moves.PolygonDoubles
import Canon.Lemmas.Reidemeister.EventVertexPattern
import Canon.Lemmas.Reidemeister.VertexIncidence

/-!
# Double points at a vertex event

At an event in which a projected vertex lies on a projected edge that is not next to its two
edges, the polygons do not fold back, their double points are the crossings and this one contact,
and there is no triple point.

## Main results

* `LowDimensionalTopology.noFold_of_vertexEvent`, `LowDimensionalTopology.double_of_vertexEvent`,
  `LowDimensionalTopology.no_triple_of_vertexEvent`.
-/

open Set Diagram Reidemeister

noncomputable section

namespace LowDimensionalTopology

variable {κ : Type*} {m : ℕ} [Finite κ] [NeZero m] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)} {v : κ × ZMod m → E}
  {u h : κ × ZMod m} {s₀ : ℝ}

omit [Finite κ] [NeZero m] in
/-- At such an event no two consecutive projected edges fold back onto each other. -/
theorem noFold_of_vertexEvent (hev : IsVertexEvent π (cyclicNext κ m) v u h)
    (hin : cyclicNext κ m h ≠ u) (hout : h ≠ cyclicNext κ m (cyclicNext κ m u))
    (a : κ × ZMod m) : NoFold π (cyclicNext κ m) v a := by
  have hE : ¬ VertexExc (cyclicNext κ m) u h a (cyclicNext κ m a) := by
    rintro (⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩)
    · exact hev.inc.1 e
    · exact hin e
    · exact hout e.symm
    · exact hev.inc.2.1 e.symm
  rcases hev.pairStable (cyclicNext_injective κ m) hE with e | e | e | e | e
  · exact absurd e (not_crosses_next v a)
  · exact absurd (by rw [edgePoint_one, edgePoint_zero])
      (e 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩)
  · exact absurd e.1.symm (hev.next_ne a)
  · exact e.2
  · exact absurd e.1 (hev.emb.next_next_ne a)

/-- **The double points at such an event**: a crossing of a pair of edges not involved, or the
vertex on the edge. -/
theorem double_of_vertexEvent (hev : IsVertexEvent π (cyclicNext κ m) v u h)
    (hin : cyclicNext κ m h ≠ u) (hout : h ≠ cyclicNext κ m (cyclicNext κ m u))
    (hm : π (v (cyclicNext κ m u)) = π (edgePoint (cyclicNext κ m) v h s₀))
    {i j : κ} {x y : ℝ}
    (e : polyCurve (fun a => π (v a)) i x = polyCurve (fun a => π (v a)) j y)
    (hne : ¬ Reidemeister.SameParam (m : ℝ) i j x y) :
    (Crosses π (cyclicNext κ m) v (i, ((⌊x⌋ : ℤ) : ZMod m)) (j, ((⌊y⌋ : ℤ) : ZMod m)) ∧
      ¬ VertexExc (cyclicNext κ m) u h (i, ((⌊x⌋ : ℤ) : ZMod m)) (j, ((⌊y⌋ : ℤ) : ZMod m)) ∧
      Int.fract x = xParam π (cyclicNext κ m) v (i, ((⌊x⌋ : ℤ) : ZMod m))
        (j, ((⌊y⌋ : ℤ) : ZMod m))) ∨
    ((i, ((⌊x⌋ : ℤ) : ZMod m)) = cyclicNext κ m u ∧ Int.fract x = 0 ∧
      (j, ((⌊y⌋ : ℤ) : ZMod m)) = h ∧ Int.fract y = s₀) ∨
    ((j, ((⌊y⌋ : ℤ) : ZMod m)) = cyclicNext κ m u ∧ Int.fract y = 0 ∧
      (i, ((⌊x⌋ : ℤ) : ZMod m)) = h ∧ Int.fract x = s₀) := by
  have hnext := cyclicNext_injective κ m
  set a : κ × ZMod m := (i, ((⌊x⌋ : ℤ) : ZMod m))
  set b : κ × ZMod m := (j, ((⌊y⌋ : ℤ) : ZMod m))
  by_cases hE : VertexExc (cyclicNext κ m) u h a b
  · rw [polyCurve_map, polyCurve_map] at e
    change π (edgePoint _ v a _) = π (edgePoint _ v b _) at e
    have hu := xParam_of_end v hm (hev.lineSide_ne_zero_in hnext hin)
    have hw := xParam_of_start v hm (hev.lineSide_ne_zero_out hnext hout)
    have du : planeDet (pdir π (cyclicNext κ m) v u) (pdir π (cyclicNext κ m) v h) ≠ 0 := by
      rw [hu.1]; exact hev.lineSide_ne_zero_in hnext hin
    have dw : planeDet (pdir π (cyclicNext κ m) v (cyclicNext κ m u))
        (pdir π (cyclicNext κ m) v h) ≠ 0 := by
      rw [hw.1]; exact neg_ne_zero.2 (hev.lineSide_ne_zero_out hnext hout)
    rcases hE with ⟨ea, eb⟩ | ⟨ea, eb⟩ | ⟨ea, eb⟩ | ⟨ea, eb⟩
    · rw [ea, eb] at e
      have h1 := (xParam_of_map_edgePoint_eq du e).1
      rw [hu.2.1] at h1
      exact absurd h1 (Int.fract_lt_one x).ne
    · rw [ea, eb] at e
      have h1 := (xParam_of_map_edgePoint_eq du e.symm).1
      rw [hu.2.1] at h1
      exact absurd h1 (Int.fract_lt_one y).ne
    · rw [ea, eb] at e
      obtain ⟨h1, h2⟩ := xParam_of_map_edgePoint_eq dw e
      exact Or.inr (Or.inl ⟨ea, h1.trans hw.2.1, eb, h2.trans hw.2.2⟩)
    · rw [ea, eb] at e
      obtain ⟨h1, h2⟩ := xParam_of_map_edgePoint_eq dw e.symm
      exact Or.inr (Or.inr ⟨eb, h1.trans hw.2.1, ea, h2.trans hw.2.2⟩)
  · obtain ⟨hc, hx, -⟩ := crosses_of_double e hne (hev.pairStable hnext hE).pairRegular
    exact Or.inl ⟨hc, hE, hx⟩

/-- **No triple point at such an event.** -/
theorem no_triple_of_vertexEvent (hev : IsVertexEvent π (cyclicNext κ m) v u h)
    (hin : cyclicNext κ m h ≠ u) (hout : h ≠ cyclicNext κ m (cyclicNext κ m u))
    (hm : π (v (cyclicNext κ m u)) = π (edgePoint (cyclicNext κ m) v h s₀))
    {i j l : κ} {x y z : ℝ}
    (e₁ : polyCurve (fun a => π (v a)) i x = polyCurve (fun a => π (v a)) j y)
    (e₂ : polyCurve (fun a => π (v a)) j y = polyCurve (fun a => π (v a)) l z)
    (n₁ : ¬ Reidemeister.SameParam (m : ℝ) i j x y) (n₂ : ¬ Reidemeister.SameParam (m : ℝ) j l y z)
    (n₃ : ¬ Reidemeister.SameParam (m : ℝ) i l x z) : False := by
  -- a third point cannot go with the vertex on the edge
  have key : ∀ {i j l : κ} {x y z : ℝ},
      (i, ((⌊x⌋ : ℤ) : ZMod m)) = cyclicNext κ m u → Int.fract x = 0 →
      (j, ((⌊y⌋ : ℤ) : ZMod m)) = h → Int.fract y = s₀ →
      polyCurve (fun a => π (v a)) i x = polyCurve (fun a => π (v a)) l z →
      ¬ Reidemeister.SameParam (m : ℝ) i l x z →
      ¬ Reidemeister.SameParam (m : ℝ) j l y z → False := by
    intro i j l x y z ea fa eb fb e hne hne'
    rcases double_of_vertexEvent hev hin hout hm e hne with
      ⟨hc, -, hx⟩ | ⟨-, -, ec, fc⟩ | ⟨-, -, ec, -⟩
    · have := hc.2.1.1
      rw [← hx, fa] at this
      exact lt_irrefl _ this
    · exact hne' (sameParam_of_edge (eb.trans ec.symm) (fb.trans fc.symm))
    · exact hev.inc.1 (ea.symm.trans ec)
  have symm : ∀ {i j : κ} {x y : ℝ}, ¬ Reidemeister.SameParam (m : ℝ) i j x y →
      ¬ Reidemeister.SameParam (m : ℝ) j i y x := fun hne hs => hne hs.symm
  rcases double_of_vertexEvent hev hin hout hm e₁ n₁ with
    ⟨hab, eab, fab⟩ | ⟨ea, fa, eb, fb⟩ | ⟨eb, fb, ea, fa⟩
  rcases double_of_vertexEvent hev hin hout hm (e₁.trans e₂) n₃ with
    ⟨hac, eac, fac⟩ | ⟨ea, fa, ec, fc⟩ | ⟨ec, fc, ea, fa⟩
  rcases double_of_vertexEvent hev hin hout hm e₂ n₂ with
    ⟨hbc, ebc, -⟩ | ⟨eb, fb, ec, fc⟩ | ⟨ec, fc, eb, fb⟩
  · set a : κ × ZMod m := (i, ((⌊x⌋ : ℤ) : ZMod m))
    set b : κ × ZMod m := (j, ((⌊y⌋ : ℤ) : ZMod m))
    set c : κ × ZMod m := (l, ((⌊z⌋ : ℤ) : ZMod m))
    obtain ⟨hh, hcu⟩ := hev.of_xParam_eq (cyclicNext_injective κ m) hab hac
      (fun e => not_crosses_self v c (e ▸ hbc)) (fab.symm.trans fac)
    have hhu : h ≠ u := fun e => hev.inc.2.1 (congrArg (cyclicNext κ m) e).symm
    have off : ∀ {p q : κ × ZMod m}, ¬ VertexExc (cyclicNext κ m) u h p q →
        (p = h → q ≠ u ∧ q ≠ cyclicNext κ m u) ∧ (q = h → p ≠ u ∧ p ≠ cyclicNext κ m u) :=
      fun n => ⟨fun e => ⟨fun e' => n (Or.inr (Or.inl ⟨e, e'⟩)),
        fun e' => n (Or.inr (Or.inr (Or.inr ⟨e, e'⟩)))⟩,
        fun e => ⟨fun e' => n (Or.inl ⟨e', e⟩),
        fun e' => n (Or.inr (Or.inr (Or.inl ⟨e', e⟩)))⟩⟩
    rcases hh with e | e | e
    · rcases hcu with e' | e' | e' | e' | e' | e'
      exacts [hhu (e.symm.trans e'), hev.inc.1 (e'.symm.trans e), ((off eab).1 e).1 e',
        ((off eab).1 e).2 e', ((off eac).1 e).1 e', ((off eac).1 e).2 e']
    · rcases hcu with e' | e' | e' | e' | e' | e'
      exacts [((off eab).2 e).1 e', ((off eab).2 e).2 e', hhu (e.symm.trans e'),
        hev.inc.1 (e'.symm.trans e), ((off ebc).1 e).1 e', ((off ebc).1 e).2 e']
    · rcases hcu with e' | e' | e' | e' | e' | e'
      exacts [((off eac).2 e).1 e', ((off eac).2 e).2 e', ((off ebc).2 e).1 e',
        ((off ebc).2 e).2 e', hhu (e.symm.trans e'), hev.inc.1 (e'.symm.trans e)]
  · exact key eb fb ec fc e₁.symm (symm n₁) (symm n₃)
  · exact key ec fc eb fb (e₁.trans e₂).symm (symm n₃) (symm n₁)
  · exact key ea fa ec fc e₁ n₁ (symm n₂)
  · exact key ec fc ea fa e₂.symm (symm n₂) n₁
  · exact key ea fa eb fb (e₁.trans e₂) n₃ n₂
  · exact key eb fb ea fa e₂ n₂ n₃

end LowDimensionalTopology
