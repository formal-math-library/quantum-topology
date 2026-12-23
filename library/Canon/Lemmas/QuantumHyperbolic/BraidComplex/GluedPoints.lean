/-
Points of the glued complex of a closed braid by tetrahedra and coordinates.
-/
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.EdgeClasses
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Columns

/-!
# Points of the glued complex

A point of the glued complex from coordinates in one tetrahedron.  Points with the same
coordinates by the numbers of the vertices on glued edges are equal, and the cone from the middle
of the edge of the poles commutes with gluing along the faces through both poles.

## Main definitions

* `QuantumHyperbolic.BraidComplex.pointAt`: the point with given coordinates in a tetrahedron.
* `QuantumHyperbolic.BraidComplex.coneVec`: the coordinates on a ray from the middle.

## Main results

* `QuantumHyperbolic.BraidComplex.pointAt_eq_of_label`: points on edges with one label.
* `QuantumHyperbolic.BraidComplex.pointAt_atPoles`: gluing along a face through the poles.
-/

noncomputable section

open Set TuraevViro

namespace QuantumHyperbolic.BraidComplex

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

open Classical in
/-- The point with coordinates `x` in a tetrahedron, the first vertex off the simplex. -/
def pointAt (t : Tet w) (x : Fin 4 → ℝ) : GluedSpace (side w) (perm w) (fun _ _ => False) :=
  Quot.mk _ ⟨t, if hx : x ∈ stdSimplex ℝ (Fin 4) then ⟨x, hx, fun _ h => h.elim⟩
    else ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0, fun _ h => h.elim⟩⟩

/-- The coordinates at `μ` on the ray from the middle of the edge of the poles to the point `y` of
the triangle that avoids the pole other than `z`. -/
def coneVec (μ : ℝ) (z : Bool) (y : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![(1 - μ) / 2 + bif z then μ * y 0 else 0, (1 - μ) / 2 + bif z then 0 else μ * y 0,
    μ * y 1, μ * y 2]

variable {w}

/-- The point of a tetrahedron at a point of the simplex. -/
theorem pointAt_of_mem (t : Tet w) {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    pointAt w t x = Quot.mk _ ⟨t, x, hx, fun _ h => h.elim⟩ := by
  rw [pointAt, dif_pos hx]

/-- Every point is the point of some coordinates. -/
theorem exists_pointAt (p : GluedSpace (side w) (perm w) (fun _ _ => False)) :
    ∃ t x, x ∈ stdSimplex ℝ (Fin 4) ∧ pointAt w t x = p := by
  obtain ⟨⟨t, x, hx, h⟩⟩ := p
  exact ⟨t, x, hx, pointAt_of_mem t hx⟩

/-- One gluing step. -/
theorem pointAt_step (f : Face w) {x y : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4))
    (h0 : x (side w (f, false)).2 = 0) (hy : y = x ∘ (perm w f).symm) :
    pointAt w (side w (f, false)).1 x = pointAt w (side w (f, true)).1 y := by
  have hy' : y ∈ stdSimplex ℝ (Fin 4) :=
    hy ▸ ⟨fun i => hx.1 _, (Equiv.sum_comp (perm w f).symm x).trans hx.2⟩
  rw [pointAt_of_mem _ hx, pointAt_of_mem _ hy']
  exact Quot.sound ⟨f, rfl, h0, rfl, hy⟩

/-- A ray stays in the simplex. -/
theorem coneVec_mem {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (z : Bool) {y : Fin 3 → ℝ}
    (hy : y ∈ stdSimplex ℝ (Fin 3)) : coneVec μ z y ∈ stdSimplex ℝ (Fin 4) := by
  obtain ⟨hy0, hs⟩ := hy
  rw [Fin.sum_univ_three] at hs
  refine ⟨fun i => ?_, ?_⟩
  · have := mul_nonneg h0 (hy0 0)
    fin_cases i <;> cases z <;> simp [coneVec] <;>
      nlinarith [mul_nonneg h0 (hy0 1), mul_nonneg h0 (hy0 2)]
  · rw [Fin.sum_univ_four]
    cases z <;> simp [coneVec] <;> linear_combination μ * hs

/-- Every point is on a ray. -/
theorem coneVec_coneBase {x : Fin 4 → ℝ} (h : coneRadius x ≠ 0) :
    coneVec (coneRadius x) (decide (x 1 ≤ x 0)) (coneBase x) = x := by
  have hm : (1 - coneRadius x) / 2 = min (x 0) (x 1) := by unfold coneRadius; ring
  funext i
  by_cases hle : x 1 ≤ x 0
  · rw [decide_eq_true hle]
    fin_cases i <;> simp [coneVec, coneBase, hm, min_eq_right hle,
      abs_of_nonneg (sub_nonneg.2 hle), mul_div_cancel₀ _ h]
  · have hle' := le_of_not_ge hle
    rw [decide_eq_false hle]
    fin_cases i <;> simp [coneVec, coneBase, hm, min_eq_left hle',
      abs_of_nonpos (sub_nonpos.2 hle'), mul_div_cancel₀ _ h]

/-- With no weight at the pole the side does not matter. -/
theorem coneVec_bool (μ : ℝ) (z z' : Bool) {y : Fin 3 → ℝ} (h : y 0 = 0) :
    coneVec μ z y = coneVec μ z' y := by
  cases z <;> cases z' <;> simp [coneVec, h]

/-- **Gluing along a face through both poles** commutes with the cone. -/
theorem pointAt_atPoles (h : End w) (i z : Bool) {μ a r : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hs : a + r = 1) :
    pointAt w (.inl (cornerOf w h (i == h.2.2)))
        (coneVec μ z ![a, bif isOver w h then 0 else r, bif isOver w h then r else 0]) =
      pointAt w (.inr (edgeAt w h, i))
        (coneVec μ z ![a, bif h.2.1 == reversed w (edgeAt w h) then 0 else r,
          bif h.2.1 == reversed w (edgeAt w h) then r else 0]) := by
  have hy : (![a, bif isOver w h then 0 else r, bif isOver w h then r else 0] : Fin 3 → ℝ) ∈
      stdSimplex ℝ (Fin 3) := by
    refine ⟨fun j => ?_, ?_⟩
    · fin_cases j <;> cases isOver w h <;> simp [ha, hr]
    · cases isOver w h <;> simp [Fin.sum_univ_three, hs]
  refine pointAt_step (.atPoles h i) (coneVec_mem h0 h1 z hy) ?_ ?_
  · cases ho : isOver w h <;> simp [side, toSide, ho, coneVec]
  · funext j
    cases ho : isOver w h <;> cases hm : (h.2.1 == reversed w (edgeAt w h)) <;> fin_cases j <;>
      simp [perm, side, toSide, ho, hm, coneVec, Equiv.swap_apply_def]

variable (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k)

/-- The coordinates on an edge by the numbers of its vertices. -/
def edgeCoord (c : Fin 4 → ℕ) (s : TetEdge) (lam : ℕ → ℝ) : Fin 4 → ℝ :=
  fun k => if k ∈ s.1 then lam (c k) else 0

include hgen in
/-- **Points on glued edges** with one weight for each vertex are equal. -/
theorem pointAt_eq_of_label {t t' : Tet w} {s s' : TetEdge}
    (h : edgeLabel w t s = edgeLabel w t' s') (lam : ℕ → ℝ) :
    pointAt w t (edgeCoord (code w t) s lam) = pointAt w t' (edgeCoord (code w t') s' lam) ∨
      edgeCoord (code w t) s lam ∉ stdSimplex ℝ (Fin 4) := by
  classical
  let F : Tet w × TetEdge → Option (GluedSpace (side w) (perm w) (fun _ _ => False)) := fun x =>
    if edgeCoord (code w x.1) x.2 lam ∈ stdSimplex ℝ (Fin 4)
      then some (pointAt w x.1 (edgeCoord (code w x.1) x.2 lam)) else none
  have key : ∀ (f : Face w) (s s' : TetEdge), (side w (f, false)).2 ∉ s.1 →
      s'.1 = s.1.image (perm w f) →
      F ((side w (f, false)).1, s) = F ((side w (f, true)).1, s') := by
    intro f s s' hs hs'
    have hy : edgeCoord (code w (side w (f, true)).1) s' lam =
        edgeCoord (code w (side w (f, false)).1) s lam ∘ (perm w f).symm := by
      funext k
      have hk : k ∈ s'.1 ↔ (perm w f).symm k ∈ s.1 := by
        rw [hs', Finset.mem_image]
        constructor
        · rintro ⟨b, hb, rfl⟩; simpa using hb
        · exact fun hb => ⟨_, hb, by simp⟩
      simp only [edgeCoord, Function.comp_apply]
      by_cases hm : (perm w f).symm k ∈ s.1
      · rw [if_pos (hk.2 hm), if_pos hm, ← code_perm w f (fun e => hs (e ▸ hm))]
        simp
      · rw [if_neg (mt hk.1 hm), if_neg hm]
    have hiff : edgeCoord (code w (side w (f, true)).1) s' lam ∈ stdSimplex ℝ (Fin 4) ↔
        edgeCoord (code w (side w (f, false)).1) s lam ∈ stdSimplex ℝ (Fin 4) := by
      rw [hy]
      refine ⟨fun H => ⟨fun i => ?_, ?_⟩, fun H => ⟨fun i => H.1 _,
        (Equiv.sum_comp _ _).trans H.2⟩⟩
      · simpa using H.1 (perm w f i)
      · exact (Equiv.sum_comp (perm w f).symm _).symm.trans H.2
    by_cases hx : edgeCoord (code w (side w (f, false)).1) s lam ∈ stdSimplex ℝ (Fin 4)
    · exact (if_pos hx).trans ((congrArg some (pointAt_step f hx (if_neg hs) hy)).trans
        (if_pos (hiff.2 hx)).symm)
    · exact (if_neg hx).trans (if_neg (mt hiff.1 hx)).symm
  have hF : F (t, s) = F (t', s') := by
    refine QuotInvariant.apply_eq_of_mk_eq (f := F) ?_
      ((edge_eq_iff w (Homeomorph.refl _) hgen).2 h)
    rintro ⟨t, s⟩ ⟨t', s'⟩ ⟨f, ht, hs, ht', hs'⟩
    dsimp only at ht ht'
    subst ht ht'
    exact key f s s' hs hs'
  by_cases hx : edgeCoord (code w t) s lam ∈ stdSimplex ℝ (Fin 4)
  · refine Or.inl (Option.some_injective _ ?_)
    have hx' : edgeCoord (code w t') s' lam ∈ stdSimplex ℝ (Fin 4) := by
      by_contra hne
      simp [F, hx, hne] at hF
    simpa [F, hx, hx'] using hF
  · exact Or.inr hx

include hgen in
/-- The vertices at one pole are one point. -/
theorem pointAt_pole (t t' : Tet w) {a : Fin 4} (ha : a = 0 ∨ a = 1) :
    pointAt w t (Pi.single a 1) = pointAt w t' (Pi.single a 1) := by
  classical
  obtain ⟨c₀⟩ : Nonempty (Fin w.length) := by
    rcases t with k | l
    exacts [⟨k.1⟩, ⟨l.1.1⟩]
  refine QuotInvariant.apply_eq_of_mk_eq
    (f := fun x : {x : (tri w (Homeomorph.refl _)).Tet × Fin 4 //
      ¬ (tri w (Homeomorph.refl _)).ideal x.1 x.2} =>
        pointAt w (x.1.1 : Tet w) (Pi.single x.1.2 (1 : ℝ))) ?_
    (a := ⟨(t, a), id⟩) (b := ⟨(t', a), id⟩)
    ((vertexAt_pole w (Homeomorph.refl _) hgen c₀ t ha).trans
      (vertexAt_pole w (Homeomorph.refl _) hgen c₀ t' ha).symm)
  have key : ∀ (f : Face w) (b : Fin 4), b ≠ (side w (f, false)).2 →
      pointAt w (side w (f, false)).1 (Pi.single b 1) =
        pointAt w (side w (f, true)).1 (Pi.single (perm w f b) 1) := by
    intro f b hb
    refine pointAt_step f (single_mem_stdSimplex ℝ b) (Pi.single_eq_of_ne hb.symm 1) ?_
    funext k
    simp [Pi.single_apply, Equiv.symm_apply_eq]
  rintro ⟨⟨t, b⟩, _⟩ ⟨⟨t', b'⟩, _⟩ ⟨f, ht, hb, hb'⟩
  dsimp only at ht hb hb'
  cases ht
  cases hb'
  exact key f b hb

end QuantumHyperbolic.BraidComplex

end
