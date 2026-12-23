/-
A rounded corner beside an edge, and the double points of curves near a vertex event.
-/
import Canon.Lemmas.LowDimensionalTopology.Moves.CornerSide
import Canon.Lemmas.LowDimensionalTopology.Moves.RoundedNear
import Canon.Lemmas.LowDimensionalTopology.Moves.VertexDoubles

/-!
# A rounded corner and an edge

Seen from the middle part of an edge `h` the rounded corner at a vertex has the side
`S + x a + r(x) (b - a)` of `LowDimensionalTopology.hasDerivAt_cornerSide`, where `S` is the side of the
vertex and `a`, `b` are the changes of the side along its two edges.  At a vertex event the double
points of near curves are transversal except, at most, near this vertex and this edge.

## Main results

* `LowDimensionalTopology.roundedCurve_edge`, `LowDimensionalTopology.deriv_roundedCurve_edge`: the edge.
* `LowDimensionalTopology.planeDet_roundedCurve_sub`, `LowDimensionalTopology.planeDet_deriv_roundedCurve`.
* `LowDimensionalTopology.exists_double_near_vertexEvent`.
-/

open Set Diagram Reidemeister Filter Topology

noncomputable section

namespace LowDimensionalTopology

variable {κ : Type*} {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)) (v : κ × ZMod m → E) {ε : ℝ} {i j : κ} {K L : ℤ}

/-- The middle part of an edge of a rounded polygon runs along the edge. -/
theorem roundedCurve_edge (hε : 0 < ε) {Y : ℝ} (hY : Y - L ∈ Icc ε (1 - ε)) :
    roundedCurve ε (fun b => π (v b)) j Y =
      π (v (j, (L : ZMod m))) + (Y - L) • pdir π (cyclicNext κ m) v (j, (L : ZMod m)) := by
  have hr : ε ≤ |Y - round Y| := by
    have hf : Int.fract Y = Y - L := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith [hY.1], by linarith [hY.2], L, by ring⟩
    rw [abs_sub_round_eq_min, hf]
    exact le_min hY.1 (by linarith [hY.2])
  have eY : Y = (L : ℝ) + (Y - L) := by ring
  rw [roundedCurve_eq_polyCurve hε _ _ hr, eY,
    polyCurve_intCast_add _ _ _ ⟨hε.le.trans hY.1, by linarith [hY.2]⟩, edgePoint_eq_add]
  simp [pdir, cyclicNext]

/-- **The side of a rounded corner** with respect to the line of an edge. -/
theorem planeDet_roundedCurve_sub (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) {X Y : ℝ}
    (hX : |X - K| < 3 / 4) (hY : Y - L ∈ Icc ε (1 - ε)) :
    planeDet (pdir π (cyclicNext κ m) v (j, (L : ZMod m)))
        (roundedCurve ε (fun b => π (v b)) i X - roundedCurve ε (fun b => π (v b)) j Y) =
      lineSide π (cyclicNext κ m) v (j, (L : ZMod m)) (i, (K : ZMod m)) +
        (X - K) * (lineSide π (cyclicNext κ m) v (j, (L : ZMod m)) (i, (K : ZMod m)) -
          lineSide π (cyclicNext κ m) v (j, (L : ZMod m)) (i, ((K - 1 : ℤ) : ZMod m))) +
        cornerRamp ε (X - K) *
          ((lineSide π (cyclicNext κ m) v (j, (L : ZMod m)) (i, ((K + 1 : ℤ) : ZMod m)) -
              lineSide π (cyclicNext κ m) v (j, (L : ZMod m)) (i, (K : ZMod m))) -
            (lineSide π (cyclicNext κ m) v (j, (L : ZMod m)) (i, (K : ZMod m)) -
              lineSide π (cyclicNext κ m) v (j, (L : ZMod m)) (i, ((K - 1 : ℤ) : ZMod m)))) := by
  rw [roundedCurve_eq_cornerArc hε hε4 hX, roundedCurve_edge π v hε hY]
  simp [cornerArc, lineSide, pdir, planeDet]
  ring

/-- **The middle part of an edge** of a rounded polygon is straight. -/
theorem deriv_roundedCurve_edge (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) {Y : ℝ}
    (hY : Y - L ∈ Ioo ε (1 - ε)) :
    deriv (roundedCurve ε (fun b => π (v b)) j) Y =
        pdir π (cyclicNext κ m) v (j, (L : ZMod m)) ∧
      deriv (deriv (roundedCurve ε (fun b => π (v b)) j)) Y = 0 := by
  have h : ∀ᶠ y in 𝓝 Y, deriv (roundedCurve ε (fun b => π (v b)) j) y =
      pdir π (cyclicNext κ m) v (j, (L : ZMod m)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show Y ∈ Ioo ((L : ℝ) + ε) (L + 1 - ε) from
      ⟨by linarith [hY.1], by linarith [hY.2]⟩)] with y hy
    have hfl : ⌊y⌋ = L := Int.floor_eq_iff.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hr : ε ≤ |y - round y| := by
      have hf : Int.fract y = y - L := by rw [Int.fract, hfl]
      rw [abs_sub_round_eq_min, hf]
      exact le_min (by linarith [hy.1]) (by linarith [hy.2])
    rw [(hasDerivAt_roundedCurve_of_le hε hε4 _ _ hr).deriv, hfl]
    simp [pdir, cyclicNext]
  exact ⟨h.self_of_nhds, (EventuallyEq.deriv_eq h).trans (deriv_const _ _)⟩

/-- **The velocity and the curvature of a rounded corner** against the line of an edge. -/
theorem planeDet_deriv_roundedCurve (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) {X : ℝ}
    (hX : |X - K| < 3 / 4) (h : κ × ZMod m) {a b : ℝ}
    (ha : a = lineSide π (cyclicNext κ m) v h (i, (K : ZMod m)) -
      lineSide π (cyclicNext κ m) v h (i, ((K - 1 : ℤ) : ZMod m)))
    (hb : b = lineSide π (cyclicNext κ m) v h (i, ((K + 1 : ℤ) : ZMod m)) -
      lineSide π (cyclicNext κ m) v h (i, (K : ZMod m))) :
    planeDet (deriv (roundedCurve ε (fun c => π (v c)) i) X) (pdir π (cyclicNext κ m) v h) =
        -(a + cornerSlope ε (X - K) * (b - a)) ∧
      planeDet (deriv (deriv (roundedCurve ε (fun c => π (v c)) i)) X)
          (pdir π (cyclicNext κ m) v h) =
        -(deriv (cornerSlope ε) (X - K) * (b - a)) := by
  set V := π (v (i, (K : ZMod m)))
  set e := V - π (v (i, ((K - 1 : ℤ) : ZMod m))) with he
  set f := π (v (i, ((K + 1 : ℤ) : ZMod m))) - V with hf
  have hd : ∀ᶠ x in 𝓝 X, deriv (roundedCurve ε (fun c => π (v c)) i) x =
      e + cornerSlope ε (x - K) • (f - e) := by
    have hopen : IsOpen {x : ℝ | |x - K| < 3 / 4} :=
      isOpen_lt ((continuous_id.sub continuous_const).abs) continuous_const
    filter_upwards [hopen.mem_nhds hX] with x hx
    have heq : roundedCurve ε (fun c => π (v c)) i =ᶠ[𝓝 x]
        fun y => V + (y - K) • e + cornerRamp ε (y - K) • (f - e) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      rw [roundedCurve_eq_cornerArc hε hε4 hy]
      rfl
    rw [heq.deriv_eq]
    exact (((((hasDerivAt_id x).sub_const (K : ℝ)).smul_const e).const_add V).add
      (((hasDerivAt_cornerRamp_slope hε (x - K)).comp_sub_const x (K : ℝ)).smul_const
        (f - e))).deriv.trans (by rw [one_smul])
  have hd2 : deriv (deriv (roundedCurve ε (fun c => π (v c)) i)) X =
      deriv (cornerSlope ε) (X - K) • (f - e) := by
    rw [EventuallyEq.deriv_eq hd]
    exact (((((contDiff_cornerSlope ε).differentiable (by simp) (X - K)).hasDerivAt).comp_sub_const
      X (K : ℝ)).smul_const (f - e) |>.const_add e).deriv
  rw [hd.self_of_nhds, hd2, ha, hb, he, hf]
  simp [lineSide, pdir, planeDet]
  constructor <;> ring

variable [Finite κ] [NeZero m] {u h : κ × ZMod m} {s₀ ρ : ℝ}

/-- **The double points of curves near a vertex event** are transversal, or lie near the vertex and
its place on the edge. -/
theorem exists_double_near_vertexEvent (hev : IsVertexEvent π (cyclicNext κ m) v u h)
    (hin : cyclicNext κ m h ≠ u) (hout : h ≠ cyclicNext κ m (cyclicNext κ m u))
    (hs : s₀ ∈ Ioo (0 : ℝ) 1)
    (hm : π (v (cyclicNext κ m u)) = π (edgePoint (cyclicNext κ m) v h s₀)) (hρ : 0 < ρ) :
    ∃ η > 0, ∀ c, IsNearPolygon η (fun a => π (v a)) c → ∀ i j x y, c i x = c j y →
      ¬ Reidemeister.SameParam (m : ℝ) i j x y →
      planeDet (deriv (c i) x) (deriv (c j) y) ≠ 0 ∨
      ∃ X Y : ℝ, |X - (((cyclicNext κ m u).2.val : ℤ) : ℝ)| < ρ ∧
        |Y - (((h.2.val : ℤ) : ℝ) + s₀)| < ρ ∧
        (Reidemeister.SameParam (m : ℝ) i u.1 x X ∧ Reidemeister.SameParam (m : ℝ) j h.1 y Y ∨
          Reidemeister.SameParam (m : ℝ) j u.1 y X ∧ Reidemeister.SameParam (m : ℝ) i h.1 x Y) := by
  have hnext := cyclicNext_injective κ m
  obtain ⟨η, hη, hcases⟩ := exists_double_cases π v (VertexExc (cyclicNext κ m) u h)
      (fun _ => False)
    (fun a b hab => (hev.pairStable hnext hab).pairRegular)
    (fun a _ => noFold_of_vertexEvent hev hin hout a) hρ
  refine ⟨η, hη, fun c hc i j x y e hne => ?_⟩
  rcases hcases c hc i j x y e hne with
    h' | ⟨x', y', hx, hy, e', hne', hexc⟩ | ⟨-, -, -, h', -⟩
  · exact Or.inl h'
  swap
  · exact h'.elim
  refine Or.inr ?_
  -- the vertex and its place on the edge, as parameters
  have vtx : ∀ {i : κ} {x : ℝ}, (i, ((⌊x⌋ : ℤ) : ZMod m)) = cyclicNext κ m u → Int.fract x = 0 →
      Reidemeister.SameParam (m : ℝ) i u.1 x (((cyclicNext κ m u).2.val : ℤ) : ℝ) :=
    fun hK hf => sameParam_of_edge
      (hK.trans (by rw [Int.floor_intCast, Int.cast_natCast, ZMod.natCast_zmod_val]; rfl))
      (hf.trans (Int.fract_intCast _).symm)
  have edg : ∀ {i : κ} {x : ℝ}, (i, ((⌊x⌋ : ℤ) : ZMod m)) = h → Int.fract x = s₀ →
      Reidemeister.SameParam (m : ℝ) i h.1 x (((h.2.val : ℤ) : ℝ) + s₀) := by
    intro i x hK hf
    have hs' : Int.fract s₀ = s₀ := Int.fract_eq_self.2 ⟨hs.1.le, hs.2⟩
    refine sameParam_of_edge (hK.trans ?_) (hf.trans ?_)
    · rw [Int.floor_intCast_add, Int.floor_eq_zero_iff.2 ⟨hs.1.le, hs.2⟩]
      simp
    · rw [Int.fract_intCast_add, hs']
  -- a near point keeps the class of its shift
  have shift : ∀ {i i' : κ} {x x' z : ℝ}, Reidemeister.SameParam (m : ℝ) i i' x' z → |x - x'| < ρ →
      |x + (z - x') - z| < ρ ∧ Reidemeister.SameParam (m : ℝ) i i' x (x + (z - x')) := by
    rintro i i' x x' z ⟨rfl, n, hn⟩ hx
    exact ⟨by rwa [show x + (z - x') - z = x - x' by ring], rfl, n, by linarith⟩
  rcases double_of_vertexEvent hev hin hout hm e' hne' with
    ⟨-, h', -⟩ | ⟨ha, fa, hb, fb⟩ | ⟨hb, fb, ha, fa⟩
  · exact absurd hexc h'
  · obtain ⟨h1, h2⟩ := shift (vtx ha fa) hx
    obtain ⟨h3, h4⟩ := shift (edg hb fb) hy
    exact ⟨_, _, h1, h3, Or.inl ⟨h2, h4⟩⟩
  · obtain ⟨h1, h2⟩ := shift (vtx hb fb) hy
    obtain ⟨h3, h4⟩ := shift (edg ha fa) hx
    exact ⟨_, _, h1, h3, Or.inr ⟨h2, h4⟩⟩

end LowDimensionalTopology
