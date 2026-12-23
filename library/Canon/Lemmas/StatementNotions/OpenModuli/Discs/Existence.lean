/-
Discs with given open boundaries.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Polygon
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Turn
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.TotalSpace

/-!
# The existence of discs

Half-discs taken out of a half-disc leave a disc. Its open boundaries can be turned, so there are
discs with any given open boundaries.

## Main results

* `StatementNotions.OpenModuli.HalfDiscs.simplyConnectedSpace_region`
* `StatementNotions.OpenModuli.exists_isPolygon`: discs with given open boundaries exist.
-/

open Set Filter Topology TopologicalSpace Manifold ChainFactorization Function
open scoped Manifold ContDiff unitInterval

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- A space that can be pushed into a simply connected subspace, while this moves inside itself, is
simply connected. -/
theorem simplyConnectedSpace_of_push {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    [SimplyConnectedSpace U] {i : U → V} (hi : IsEmbedding i) (H : C(I × V, V))
    (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, H (1, x) ∈ range i) (hH : ∀ t u, H (t, i u) ∈ range i) :
    SimplyConnectedSpace V := by
  let r : C(range i, U) := ⟨hi.toHomeomorph.symm, hi.toHomeomorph.symm.continuous⟩
  have hr : ∀ x, i (r x) = x := fun x => congrArg Subtype.val (hi.toHomeomorph.apply_symm_apply x)
  let f : C(V, U) := r.comp ⟨fun x => ⟨H (1, x), h1 x⟩, by fun_prop⟩
  let g : C(U, V) := ⟨i, hi.continuous⟩
  have hg : Continuous fun p : I × U => H (p.1, i p.2) := by
    have := hi.continuous
    fun_prop
  exact ContinuousMap.HomotopyEquiv.simplyConnectedSpace (Y := U) ⟨f, g,
    .symm ⟨⟨H, h0, fun x => (hr ⟨_, h1 x⟩).symm⟩⟩,
    .symm ⟨⟨⟨fun p => r ⟨H (p.1, i p.2), hH _ _⟩, by fun_prop⟩,
      fun u => hi.injective ((hr _).trans (h0 _)), fun _ => rfl⟩⟩⟩

namespace HalfDiscs

variable {k : ℕ} (D : HalfDiscs k)

/-- Points that move up in the half-plane move away from the points of the real line. -/
theorem norm_sub_le_of_up {x : Plane} (hx : 0 ≤ x 0) {s : ℝ} (hs : 0 ≤ s) (p : ℝ) :
    ‖x - realPoint p‖ ≤ ‖x + s • (!₂[1, 0] : Plane) - realPoint p‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp only [Fin.sum_univ_two, realPoint, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  simp
  nlinarith

/-- The half-plane without half-discs is simply connected. -/
theorem simplyConnectedSpace_region : SimplyConnectedSpace D.region := by
  have ho := D.outer_pos
  let s (t : I) (x : D.region) : ℝ := t * max 0 (4 * D.outer - ‖x.1.1‖)
  have hs : ∀ t x, 0 ≤ s t x := fun t x => mul_nonneg t.2.1 (le_max_left _ _)
  have hs' : ∀ t x, s t x ≤ max 0 (4 * D.outer - ‖x.1.1‖) := fun t x =>
    mul_le_of_le_one_left (le_max_left _ _) t.2.2
  have hr : realPoint 0 = 0 := by ext i; fin_cases i <;> simp [realPoint]
  have he : ‖(!₂[1, 0] : Plane)‖ = 1 := by simp [EuclideanSpace.norm_eq]
  have hn : ∀ t x, ‖x.1.1‖ ≤ ‖x.1.1 + s t x • (!₂[1, 0] : Plane)‖ := fun t x => by
    simpa [hr] using norm_sub_le_of_up x.1.2 (hs t x) 0
  let H (p : I × D.region) : D.region :=
    ⟨⟨p.2.1.1 + s p.1 p.2 • !₂[1, 0], by simpa using add_nonneg p.2.1.2 (hs p.1 p.2)⟩, by
      refine ⟨?_, fun i => (p.2.2.2 i).trans_le (norm_sub_le_of_up p.2.1.2 (hs _ _) _)⟩
      have h1 := norm_add_le p.2.1.1 (s p.1 p.2 • (!₂[1, 0] : Plane))
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (hs _ _)] at h1
      have h2 : ‖p.2.1.1‖ < 8 * D.outer := p.2.2.1
      refine (h1.trans (add_le_add_right (hs' _ _) _)).trans_lt ?_
      rcases max_cases 0 (4 * D.outer - ‖p.2.1.1‖) with h | h <;> rw [h.1] <;> linarith⟩
  have hH : Continuous H := Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _
  have hi := (isEmbeddingFamily_of_coe_eq_affineMap (f := D.outgoing) ho (fun _ => rfl)
    0).isOpenEmbedding ((ExtendedSimplex.chart 0).symm 0)
  refine simplyConnectedSpace_of_push hi.isEmbedding ⟨H, hH⟩ (fun x => ?_) (fun x => ?_)
    fun t u => ?_
  · exact Subtype.ext (Subtype.ext (by simp [H, s]))
  · refine D.exists_outgoing_eq (x := H (1, x)) ?_
    rcases lt_or_ge D.outer ‖x.1.1‖ with hx | hx
    · exact hx.trans_le (hn 1 x)
    · have h1 := PiLp.norm_apply_le (H (1, x)).1.1 0
      have h2 : (H (1, x)).1.1 0 = x.1.1 0 + max 0 (4 * D.outer - ‖x.1.1‖) := by simp [H, s]
      have h3 : 0 ≤ x.1.1 0 := x.1.2
      have h4 := le_max_right 0 (4 * D.outer - ‖x.1.1‖)
      rw [h2, Real.norm_of_nonneg (by linarith)] at h1
      linarith
  · exact D.exists_outgoing_eq (x := H (t, D.outgoing u)) ((by
      rw [norm_outgoing]
      exact lt_mul_of_one_lt_right ho u.2.1 : D.outer < ‖(D.outgoing u).1.1‖).trans_le (hn _ _))

end HalfDiscs

section Polygons

variable {L : Type u} {α β : OpenClosedBoundary L} {k n : ℕ}

/-- The marks of the sides of half-discs in a half-disc: from left to right. -/
def halfDiscMarks (k : ℕ) : Fin k ⊕ Fin 1 → Bool → Fin (k + 1)
  | .inl i, s => if s then i.succ else i.castSucc
  | .inr _, s => if s then Fin.last k else 0

/-- The half-discs that are taken out are disjoint from the end of the outer one. -/
theorem HalfDiscs.standard_ne (i : Fin k) (z w : halfAnnulus) :
    (standard k).incoming i z ≠ (standard k).outgoing w := fun h => by
  have h1 := (standard k).norm_incoming i z
  have h2 := norm_le_norm_add_norm_sub' ((standard k).incoming i z).1.1
    (realPoint ((standard k).point i))
  rw [h1, norm_realPoint, h, norm_outgoing] at h2
  have hz : radius z < 8 := z.2.2
  have hw : 1 < radius w := w.2.1
  have h3 : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast i.2
  have h4 : |(standard k).point i| = 16 * (i : ℝ) := abs_of_nonneg (by simp [standard])
  have h5 : (standard k).size i = 1 := rfl
  have h6 : (standard k).outer = 16 * k + 1 := rfl
  rw [h4, h5, h6] at h2
  nlinarith

/-- **Discs with given open boundaries exist**: `f` numbers them from left to right, the last one
being the outer one. -/
theorem exists_isPolygon (hα : α.numClosed = 0) (hβ : β.numClosed = 0)
    (f : Fin α.numOpen ⊕ Fin β.numOpen ≃ Fin k ⊕ Fin 1) (a : Fin (k + 1) → L)
    {v : Fin α.numOpen ⊕ Fin β.numOpen → Bool → Fin (k + 1)}
    (hv : ∀ e s, v e s = halfDiscMarks k (f e) (e.isLeft ^^ (f e).isLeft ^^ s))
    (hl : ∀ e s, SurfaceFamily.sideLabel α β e s = a (v e s)) :
    ∃ X : SurfaceFamily α β n, X.IsPolygon v := by
  let D := HalfDiscs.standard k
  let γ : OpenClosedBoundary L := ⟨0, k, fun i => a i.castSucc, fun i => a i.succ⟩
  let X : SurfaceFamily γ (.interval (a 0) (a (Fin.last k))) n :=
    D.family (α := γ) rfl a (fun _ => rfl) (fun _ => rfl) n
  let Y : SurfaceFamily α β n := X.turn f hα hβ (fun i _ _ z w => HalfDiscs.standard_ne i z w)
    fun e s => by
      have h : ∀ e t, a (halfDiscMarks k e t) =
          SurfaceFamily.sideLabel γ (.interval (a 0) (a (Fin.last k))) e t := by
        rintro (i | i) (_ | _) <;> rfl
      rw [hl, hv]
      exact h _ _
  have : SimplyConnectedSpace Y.carrier := D.simplyConnectedSpace_region
  refine ⟨Y, SurfaceFamily.isPolygon_of_isLocallyConstant
    (c := fun x : (𝓡∂ 2).boundary D.region => D.count (x.1.1.1 1))
    D.isLocallyConstant_count (fun b e z x hx => ?_) fun e e' h => ?_⟩
  · have hY : (Y.collarStrip b e).toFun z = X.turnedCollar f e b z := by
      rcases e with i | i <;> rfl
    rw [hv]
    refine SurfaceFamily.apply_turnedCollar (X := X)
      (c := fun x : (𝓡∂ 2).boundary D.region => D.count (x.1.1.1 1)) (v := halfDiscMarks k)
      (fun b e z x hx => ?_) (hx.trans hY)
    have hx0 := HalfDiscs.mem_boundary_iff.1 x.2
    rcases e with i | i
    · obtain hx : x.1 = D.incoming i z := hx
      rw [hx] at hx0 ⊢
      rw [D.count_incoming hx0]
      by_cases hz : z.1.1 1 < 0 <;> simp [halfDiscMarks, hz]
    · obtain hx : x.1 = D.outgoing z := hx
      rw [hx] at hx0 ⊢
      rw [D.count_outgoing hx0]
      by_cases hz : z.1.1 1 < 0 <;> simp [halfDiscMarks, hz]
  · have key : ∀ e, v e e.isLeft = halfDiscMarks k (f e) (f e).isLeft := fun e => by
      rw [hv]
      congr 1
      generalize e.isLeft = s, (f e).isLeft = t
      cases s <;> cases t <;> rfl
    rw [key, key] at h
    refine f.injective ?_
    generalize f e = i, f e' = j at h ⊢
    rcases i with i | i <;> rcases j with j | j
    · exact congrArg _ (Fin.succ_injective _ h)
    · exact absurd h (Fin.succ_ne_zero i)
    · exact absurd h.symm (Fin.succ_ne_zero j)
    · exact congrArg _ (Subsingleton.elim i j)

end Polygons

end StatementNotions.OpenModuli
