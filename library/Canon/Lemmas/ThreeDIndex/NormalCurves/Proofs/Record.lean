/-
The record of the arcs of closed curves in normal position.
-/
import Canon.Lemmas.ThreeDIndex.NormalCurves.Crossings
import Canon.Lemmas.ThreeDIndex.NormalCurves.Proofs.Direction

/-!
# The record of oriented normal curves

Oriented simple closed curves in normal position on the boundary of an oriented ideal triangulation
have exactly one record of their arcs in the sense of `TuraevViro.GluedTetrahedra.NormalMulticurve`.

## Main results

* `TuraevViro.GluedTetrahedra.NormalCurves.existsUnique_hasArcs`
-/

noncomputable section

open Set Equiv NormalSurface

namespace TuraevViro.GluedTetrahedra.NormalCurves

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {c : T.NormalCurves}
  {arcs arcs' : T.Tet → Fin 4 → Fin 4 → List Bool}

/-- The points of the curves on the side opposite to `π 1`. -/
def sidePoints (c : T.NormalCurves) (t : T.Tet) (π : Perm (Fin 4)) : Set (stdSimplex ℝ (Fin 4)) :=
  c.part t (π 0) ∩ edgeOf (π 2) (π 3)

/-- There are no arcs at the vertex opposite to a face. -/
theorem HasArcs.arcs_self (h : c.HasArcs arcs) (t : T.Tet) (a : Fin 4) : arcs t a a = [] := by
  obtain ⟨L, hL, -⟩ := h t a
  by_contra hne
  exact (hL.isCornerArc a 0 (List.length_pos_iff.2 hne)).1 rfl

/-- The images of four different vertices are different. -/
theorem nodup_of (π : Perm (Fin 4)) (a b d e : Fin 4) (h : [a, b, d, e].Nodup := by decide) :
    [π a, π b, π d, π e].Nodup :=
  h.map π.injective

open Classical in
/-- A crossing of a side leads out of the triangle when a curve arrives there. -/
theorem HasArcs.getElem?_sideCrossings (h : c.HasArcs arcs) (t : T.Tet) {π : Perm (Fin 4)}
    (hπ : Perm.sign π = 1) :
    (c.sidePoints t π).Finite ∧ (c.sidePoints t π).ncard = (sideCrossings arcs t π).length ∧
      ∀ x ∈ c.sidePoints t π, (sideCrossings arcs t π)[{y ∈ c.sidePoints t π |
        (y : Fin 4 → ℝ) (π 3) < (x : Fin 4 → ℝ) (π 3)}.ncard]? =
          some (decide (c.Meets 1 t (π 0) x)) := by
  obtain ⟨L, hL, hu, hd⟩ := h t (π 0)
  refine GluedTetrahedra.getElem?_sideCrossings t hπ hL (hu ▸ rfl) fun σ hσ h0 k hk x hx => ?_
  have hA := hL.isCornerArc _ k hk
  have hdk := hd σ hσ h0 k hk
  have h1 : [π 0, σ 2, σ 1, σ 3].Nodup := h0 ▸ nodup_of σ 0 2 1 3
  have h3 : [π 0, σ 2, σ 3, σ 1].Nodup := h0 ▸ nodup_of σ 0 2 3 1
  have hneg {i : Fin 4} (hi : σ i ≠ σ 0) (hxi : (x : Fin 4 → ℝ) (σ i) = 0) :=
    meets_neg_iff (hu.subset (mem_layoutUnion.2 ⟨_, k, hk, hx⟩)) (h0 ▸ hi) hxi
  have h10 := σ.injective.ne (show (1 : Fin 4) ≠ 0 by decide)
  have h30 := σ.injective.ne (show (3 : Fin 4) ≠ 0 by decide)
  cases hv : (arcs t (π 0) (σ 2))[k] <;> rw [hv] at hdk
  · exact ⟨fun hx1 => iff_of_false ((hneg h10 hx1).1 ((hdk.meets h1 hA hx).2 hx1)) (by simp),
      fun hx3 => iff_of_true ((hdk.meets h1 hA hx).1 hx3) rfl⟩
  · exact ⟨fun hx1 => iff_of_true ((hdk.meets h3 hA hx).1 hx1) rfl,
      fun hx3 => iff_of_false ((hneg h30 hx3).1 ((hdk.meets h3 hA hx).2 hx3)) (by simp)⟩

/-- An increasing bijection between the crossings of two families that keeps the directions shows
that the lists of crossings agree. -/
theorem HasArcs.sideCrossings_eq {c' : T.NormalCurves} (h : c.HasArcs arcs) (h' : c'.HasArcs arcs')
    {t : T.Tet} {π : Perm (Fin 4)} (hπ : Perm.sign π = 1)
    {ψ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)}
    (hψ : BijOn ψ (c.sidePoints t π) (c'.sidePoints t π))
    (hlt : ∀ x ∈ c.sidePoints t π, ∀ y ∈ c.sidePoints t π,
      (x : Fin 4 → ℝ) (π 3) < (y : Fin 4 → ℝ) (π 3) → (ψ x : Fin 4 → ℝ) (π 3) <
        (ψ y : Fin 4 → ℝ) (π 3))
    (hm : ∀ x ∈ c.sidePoints t π, c.Meets 1 t (π 0) x ↔ c'.Meets 1 t (π 0) (ψ x)) :
    sideCrossings arcs t π = sideCrossings arcs' t π := by
  obtain ⟨hfin, hn, hx⟩ := h.getElem?_sideCrossings t hπ
  obtain ⟨-, hn', hx'⟩ := h'.getElem?_sideCrossings t hπ
  rw [← hψ.image_eq, hψ.injOn.ncard_image] at hn'
  have hinj : InjOn (fun y : stdSimplex ℝ (Fin 4) => (y : Fin 4 → ℝ) (π 3)) (c.sidePoints t π) :=
    (injOn_edge (π.injective.ne (show (2 : Fin 4) ≠ 3 by decide))).mono inter_subset_right
  refine List.ext_getElem? fun k => ?_
  rcases lt_or_ge k (c.sidePoints t π).ncard with hk | hk
  · obtain ⟨x, hxs, rfl⟩ := exists_ncard_lt_eq hfin hinj hk
    have h1 := hx' _ (hψ.mapsTo hxs)
    rw [ncard_lt_eq_of_bijOn hψ hinj hlt hxs] at h1
    rw [hx x hxs, h1, Option.some.injEq, decide_eq_decide]
    exact hm x hxs
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- The arcs at the corners are determined by the crossings of the sides. -/
theorem HasArcs.eq_of_sideCrossings_eq {c' : T.NormalCurves} (h : c.HasArcs arcs)
    (h' : c'.HasArcs arcs') (key : ∀ t, ∀ π : Perm (Fin 4), Perm.sign π = 1 →
      sideCrossings arcs t π = sideCrossings arcs' t π) : arcs = arcs' := by
  have hlen (t : T.Tet) {π : Perm (Fin 4)} (hπ : Perm.sign π = 1) :
      (arcs t (π 0) (π 2)).length + (arcs t (π 0) (π 3)).length =
        (arcs' t (π 0) (π 2)).length + (arcs' t (π 0) (π 3)).length := by
    simpa [sideCrossings] using congrArg List.length (key t π hπ)
  funext t a b
  obtain rfl | hab := eq_or_ne a b
  · rw [h.arcs_self, h'.arcs_self]
  obtain ⟨π, hπ, rfl, rfl⟩ := exists_even_ordering a b hab
  have hρ : Perm.sign (swap 1 2 * swap 2 3 : Perm (Fin 4)) = 1 := by simp [Perm.sign_mul]
  have h2 : Perm.sign (π * (swap 1 2 * swap 2 3)) = 1 := by rw [Perm.sign_mul, hπ, hρ, one_mul]
  have h3 : Perm.sign (π * (swap 1 2 * swap 2 3) * (swap 1 2 * swap 2 3)) = 1 := by
    rw [Perm.sign_mul, h2, hρ, one_mul]
  have l1 := hlen t hπ
  have l2 : (arcs t (π 0) (π 3)).length + (arcs t (π 0) (π 1)).length =
    (arcs' t (π 0) (π 3)).length + (arcs' t (π 0) (π 1)).length := hlen t h2
  have l3 : (arcs t (π 0) (π 1)).length + (arcs t (π 0) (π 2)).length =
    (arcs' t (π 0) (π 1)).length + (arcs' t (π 0) (π 2)).length := hlen t h3
  exact List.append_inj_left (key t _ h3)
    (show (arcs t (π 0) (π 1)).length = (arcs' t (π 0) (π 1)).length by omega)

/-- **The record of the arcs is unique.** -/
theorem HasArcs.unique (h : c.HasArcs arcs) (h' : c.HasArcs arcs') : arcs = arcs' :=
  h.eq_of_sideCrossings_eq h' fun _ _ hπ =>
    h.sideCrossings_eq h' hπ (bijOn_id _) (fun _ _ _ _ h => h) fun _ _ => Iff.rfl

/-- **Every family of normal curves has a record of its arcs.** -/
theorem exists_hasArcs_of_curves (c : T.NormalCurves) : ∃ arcs, c.HasArcs arcs := by
  classical
  choose n L hL hu using c.exists_layout
  let dir (t : T.Tet) (a b : Fin 4) (k : ℕ) : Bool := decide (∃ π : Perm (Fin 4),
    Perm.sign π = 1 ∧ π 0 = a ∧ π 2 = b ∧ c.RunsAlong t a (L t a b k) (π 3) (π 1))
  refine ⟨fun t a b => List.ofFn fun k : Fin (n t a b) => dir t a b k,
    fun t a => ⟨L t a, ?_, ?_, ?_⟩⟩
  · simpa only [List.length_ofFn] using hL t a
  · simp only [List.length_ofFn]
    exact hu t a
  rintro π hπ rfl k hk
  have hk' : k < n t (π 0) (π 2) := by simpa using hk
  have hor := c.runsAlong_or (nodup_of π 0 2 3 1) ((hL t (π 0)).isCornerArc (π 2) k hk')
    fun x hx => (hu t (π 0)).subset (mem_layoutUnion.2 ⟨π 2, k, hk', hx⟩)
  simp only [List.getElem_ofFn, dir, decide_eq_true_eq]
  split_ifs with hr
  · obtain ⟨σ, hσ, h0, h2, hr⟩ := hr
    have hρ : Perm.sign (swap 1 2 * swap 2 3 : Perm (Fin 4)) = 1 := by simp [Perm.sign_mul]
    obtain rfl : σ = π := mul_right_cancel (eq_of_sign_eq_one (σ * (swap 1 2 * swap 2 3))
      (π * (swap 1 2 * swap 2 3)) (by rw [Perm.sign_mul, hσ, hρ, one_mul])
      (by rw [Perm.sign_mul, hπ, hρ, one_mul]) h0 h2)
    exact hr
  · exact hor.resolve_left fun h => hr ⟨π, hπ, rfl, rfl, h⟩

/-- The crossings of glued sides correspond, with opposite directions. -/
theorem HasArcs.glue (hT : T.IsOrientedIdeal) (h : c.HasArcs arcs) (t : T.Tet) {π : Perm (Fin 4)}
    (hπ : Perm.sign π = 1) :
    sideCrossings arcs (T.neighbourSide t (π 1)).1 (T.gluingPerm t (π 1) * π * swap 2 3) =
      (sideCrossings arcs t π).reverse.map not := by
  classical
  set g := T.gluingPerm t (π 1) with hg
  set t' := (T.neighbourSide t (π 1)).1
  set π' : Perm (Fin 4) := g * π * swap 2 3 with hπ'
  have h0 : π' 0 = g (π 0) := congrArg (fun x => g (π x)) (by decide)
  have h2 : π' 2 = g (π 3) := congrArg (fun x => g (π x)) (by decide)
  have h3 : π' 3 = g (π 2) := congrArg (fun x => g (π x)) (by decide)
  have hσ : Perm.sign π' = 1 := by
    rw [hπ', Perm.sign_mul, Perm.sign_mul, hπ, hg, hT.sign_gluingPerm, Perm.sign_swap (by decide)]
    rfl
  have h10 : π 1 ≠ π 0 := π.injective.ne (by decide)
  have h23 : π 2 ≠ π 3 := π.injective.ne (by decide)
  have hx1 {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ edgeOf (π 2) (π 3)) : (x : Fin 4 → ℝ) (π 1) = 0 :=
    hx _ (π.injective.ne (by decide)) (π.injective.ne (by decide))
  have himg : c.sidePoints t' π' = permPoint g '' c.sidePoints t π := by
    rw [sidePoints, h0, h2, h3, edgeOf_comm]
    ext x
    obtain ⟨x, rfl⟩ := (permPoint g).surjective x
    rw [(permPoint g).injective.mem_set_image, mem_inter_iff, permPoint_mem_edgeOf_iff]
    exact and_congr_left fun hx => c.permPoint_mem_part_iff h10.symm (hx1 hx)
  obtain ⟨hfin, hn, hx⟩ := h.getElem?_sideCrossings t hπ
  obtain ⟨hfin', hn', hx'⟩ := h.getElem?_sideCrossings t' hσ
  have hc : (c.sidePoints t' π').ncard = (c.sidePoints t π).ncard := by
    rw [himg, ncard_image_of_injective _ (permPoint g).injective]
  refine List.ext_getElem? fun k => ?_
  rcases lt_or_ge k (c.sidePoints t' π').ncard with hk | hk
  · obtain ⟨y, hy, rfl⟩ := exists_ncard_lt_eq hfin' ((injOn_edge (π'.injective.ne
      (show (2 : Fin 4) ≠ 3 by decide))).mono inter_subset_right) hk
    obtain ⟨x, hxs, rfl⟩ := himg.subset hy
    have hs := ncard_lt_permPoint g h23 hfin inter_subset_right hxs
    rw [← himg, ← h3] at hs
    rw [hx' _ hy, getElem?_reverse_map_not (hs.trans hn), hx x hxs, Option.map_some, h0,
      Option.some.injEq, ← decide_not, decide_eq_decide]
    exact meets_across_iff hxs.1 h10 (hx1 hxs.2)
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

/-- **Oriented normal curves on the boundary have exactly one record.** -/
theorem existsUnique_hasArcs (hT : T.IsOrientedIdeal) (c : T.NormalCurves) :
    ∃! γ : T.NormalMulticurve, c.HasArcs γ.arcs := by
  obtain ⟨arcs, h⟩ := exists_hasArcs_of_curves c
  refine ⟨⟨arcs, h.arcs_self, fun t a b ha => (ha (hT.1 t a)).elim, hT.2, fun f π hπ h1 => ?_⟩, h,
    fun γ hγ => NormalMulticurve.ext (hγ.unique h)⟩
  have := h.glue hT (T.side (f, false)).1 hπ
  rwa [h1, neighbourSide_side_false, gluingPerm_side_false] at this

end TuraevViro.GluedTetrahedra.NormalCurves

end
