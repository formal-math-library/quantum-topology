import Canon.Lemmas.PlaneMap.GaussPlanar
import Canon.Lemmas.Reidemeister.ReadOffMoves
import Canon.Lemmas.Reidemeister.PolyCurve

/-!
# The signed Gauss codes of closed polygons are planar

Signed Gauss data read off the curves of a family of closed polygons in space form a signed Gauss
code.  This file proves that this code is planar, so that it has a diagram code:

* `Reidemeister.isPolygonal_polyCurve`: the curves of a family of closed polygons are piecewise
  linear, with the vertices as break points;
* `Reidemeister.GaussReadOff.planar_polyCurve`: the signed Gauss code of data read off a family
  of closed polygons, no passage being at a vertex, is planar;
* `Reidemeister.GaussReadOff.planar_of_regular`: the same for a family in regular position,
  where no passage can be at a vertex.

The proof is Euler's formula for the plane map formed by the shadows of the polygons
(`Reidemeister.GaussReadOff.planar_of_isPolygonal`).
-/

open Set

namespace Reidemeister

variable {κ : Type*} {m : ℕ}

/-- The curves of a family of closed polygons are piecewise linear, with the vertices as break
points. -/
theorem isPolygonal_polyCurve [NeZero m] (v : κ × ZMod m → EuclideanSpace ℝ (Fin 3)) :
    PlaneMap.IsPolygonal (fun _ => (m : ℝ)) (polyCurve v)
      (fun a : κ × ZMod m => (a.1, (a.2.val : ℝ))) where
  period_pos _ := Nat.cast_pos.2 (NeZero.pos m)
  periodic i := periodic_polyCurve v i
  brk_inj a b hab := by
    have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
    exact ((samePoint_val_add_iff a b h0 h0).1 (by simpa using hab)).1
  affine i s t hst hbrk θ hθ := by
    have hint : ∀ K : ℤ, ¬ (s < K ∧ (K : ℝ) < t) := by
      intro K hK
      refine hbrk (i, (K : ZMod m)) (K / (m : ℤ)) rfl ?_
      have h2 : (((K : ZMod m).val : ℕ) : ℤ) = K % m := ZMod.val_intCast _
      have h4 : K % (m : ℤ) + (m : ℤ) * (K / (m : ℤ)) = K := Int.emod_add_mul_ediv _ _
      have e : (((K : ZMod m).val : ℕ) : ℝ) + ((K / (m : ℤ) : ℤ) : ℝ) * (m : ℝ) = K := by
        rw [← h2] at h4
        have h5 := congrArg (fun z : ℤ => (z : ℝ)) h4
        push_cast at h5
        linarith
      show s < (((K : ZMod m).val : ℕ) : ℝ) + ((K / (m : ℤ) : ℤ) : ℝ) * (m : ℝ) ∧
        (((K : ZMod m).val : ℕ) : ℝ) + ((K / (m : ℤ) : ℤ) : ℝ) * (m : ℝ) < t
      rw [e]
      exact hK
    have h1 : (⌊s⌋ : ℝ) ≤ s := Int.floor_le s
    have h2 : t ≤ ⌊s⌋ + 1 := by
      by_contra hcon
      rw [not_le] at hcon
      exact hint (⌊s⌋ + 1) ⟨by push_cast; exact Int.lt_floor_add_one s, by push_cast; exact hcon⟩
    have h3 : 0 ≤ θ * (t - s) := mul_nonneg hθ.1 (sub_nonneg.2 hst.le)
    have h4 : θ * (t - s) ≤ t - s := mul_le_of_le_one_left (sub_nonneg.2 hst.le) hθ.2
    simp only [polyCurve]
    rw [polyPath_of_mem _ (k := ⌊s⌋) (le_add_of_le_of_nonneg h1 h3)
        ((le_sub_iff_add_le'.1 h4).trans h2),
      polyPath_of_mem _ h1 (hst.le.trans h2), polyPath_of_mem _ (k := ⌊s⌋) (h1.trans hst.le) h2]
    module

variable {v : κ × ZMod m → EuclideanSpace ℝ (Fin 3)} {n : ℕ} {pt : Fin n → Bool → κ × ℝ}
  {sgn : Fin n → Bool} {nxt : Fin n × Bool → Fin n × Bool} {loops : ℕ}

/-- **The signed Gauss code of a family of closed polygons is planar.**  If signed Gauss data with
numbered crossings are read off the curves of a family of closed polygons in space, no passage
being at a vertex, then the signed Gauss code of these data is planar. -/
theorem GaussReadOff.planar_polyCurve [Finite κ] [NeZero m]
    (h : GaussReadOff (fun _ => (m : ℝ)) (polyCurve v) pt sgn nxt loops)
    (hgrid : ∀ (c : Fin n) (b : Bool) (K : ℤ), (pt c b).2 ≠ K) :
    h.toGaussCode.Planar := by
  refine GaussReadOff.planar_of_isPolygonal (G := h.toGaussCode) h
    (isPolygonal_polyCurve v) ?_
  rintro c o a ⟨-, k, hk⟩
  have hk' : ((a.2.val : ℕ) : ℝ) = (pt c o).2 + k * (m : ℝ) := hk
  refine hgrid c o ((a.2.val : ℤ) - k * (m : ℤ)) ?_
  push_cast
  exact eq_sub_iff_add_eq.2 hk.symm

/-- In a family of closed polygons in regular position no passage is at a vertex. -/
theorem GaussReadOff.ne_intCast_of_regular [NeZero m]
    (h : GaussReadOff (fun _ => (m : ℝ)) (polyCurve v) pt sgn nxt loops)
    (hv : Regular (cyclicNext κ m) v) (c : Fin n) (b : Bool) (K : ℤ) : (pt c b).2 ≠ K := by
  intro hK
  have hper : ∀ i, Function.Periodic (polyCurve v i) ((fun _ : κ => (m : ℝ)) i) :=
    fun i => periodic_polyCurve v i
  have hx := samePoint_floor_fract (m := m) (pt c b)
  have hy := samePoint_floor_fract (m := m) (pt c (!b))
  have hfl : ⌊(pt c b).2⌋ = K := by
    rw [hK]
    exact Int.floor_intCast K
  have hfr : Int.fract (pt c b).2 = 0 := by
    rw [hK]
    exact Int.fract_intCast K
  rw [hfl, hfr] at hx
  have hsh : SameShadowAt (polyCurve v) (pt c b) (pt c (!b)) := by
    cases b
    · exact (h.shadow c).symm
    · exact h.shadow c
  have hsh' : SameShadowAt (polyCurve v) ((pt c b).1, (((K : ZMod m).val : ℕ) : ℝ) + 0)
      ((pt c (!b)).1, ((((⌊(pt c (!b)).2⌋ : ℤ) : ZMod m).val : ℕ) : ℝ) +
        Int.fract (pt c (!b)).2) := by
    unfold SameShadowAt at hsh ⊢
    rw [← hx.apply_eq hper, ← hy.apply_eq hper]
    exact hsh
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have ht : Int.fract (pt c (!b)).2 ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hE := (sameShadowAt_polyCurve_iff v ((pt c b).1, (K : ZMod m))
    ((pt c (!b)).1, ((⌊(pt c (!b)).2⌋ : ℤ) : ZMod m)) (Ico_subset_Icc_self h0)
    (Ico_subset_Icc_self ht)).1 hsh'
  rcases hv.pair _ _ 0 h0 _ ht hE with ⟨e1, e2⟩ | ⟨e1, -⟩
  · have e3 : ((pt c b).1, (((K : ZMod m).val : ℕ) : ℝ) + 0) =
        ((pt c (!b)).1, ((((⌊(pt c (!b)).2⌋ : ℤ) : ZMod m).val : ℕ) : ℝ) +
          Int.fract (pt c (!b)).2) := by
      have e4 := Prod.mk.inj e1
      rw [← e2, e4.1, e4.2]
    rw [e3] at hx
    have hb := (h.inj c b c (!b) (hx.trans hy.symm)).2
    simp at hb
  · exact lt_irrefl _ e1

/-- **The signed Gauss code of a family of closed polygons in regular position is planar.** -/
theorem GaussReadOff.planar_of_regular [Finite κ] [NeZero m]
    (h : GaussReadOff (fun _ => (m : ℝ)) (polyCurve v) pt sgn nxt loops)
    (hv : Regular (cyclicNext κ m) v) : h.toGaussCode.Planar :=
  h.planar_polyCurve fun c b K => h.ne_intCast_of_regular hv c b K

end Reidemeister
