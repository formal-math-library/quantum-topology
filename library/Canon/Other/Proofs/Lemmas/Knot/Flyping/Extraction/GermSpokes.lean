import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.GermStrips
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.GermSigns
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.SecondGerms

/-!
# The spokes of a germ along the link of a layout

The strips of scheduled spokes at a fine mesh are the white and the black surface of the cells of a
germ near the link. Both are strips along the link in the sense of `StripAlong`: their heights
follow the sines of the scheduled angles and change only next to level times, where the spokes
lean as the cosines say.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.eventually_germStrips`
* `Canon.UnorientedDiagram.Layout.leansTo_of_lean`
-/

noncomputable section

open Set Function Real Filter
open scoped Topology

namespace Canon.UnorientedDiagram.Layout

open Canon Canon.Flyping

private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {D : UnorientedDiagram} {P : D.Layout}

/-- Spokes that lean as `c` does lean to the side of every `σ` with the sign of `c`. -/
theorem leansTo_of_lean {p S : ℤ → Space} {k : ℤ} {K : Fin D.numCrossings × Bool} {a : ℕ}
    {c σ : ℝ} (ha : 0 < a) (ha' : a + 1 < P.routeLength (Frame.overSlot K))
    (hp : p k ∈ openSegment ℝ (P.spotPoint (P.routeSpot (Frame.overSlot K) a))
      (P.spotPoint (P.routeSpot (Frame.overSlot K) (a + 1))))
    (hlat : ∀ j ∈ Icc (k - 1) (k + 1),
      0 < c * latticeCoord 0 (P.routeStep (Frame.overSlot K) a + 1) (S j))
    (hσ : 0 < σ * c) : P.LeansTo σ p S k := by
  refine ⟨K, a, ha, ha', hp, fun j hj => ?_⟩
  have h := mul_pos hσ (hlat j hj)
  rw [show σ * c * (c * latticeCoord 0 (P.routeStep (Frame.overSlot K) a + 1) (S j)) =
    σ * latticeCoord 0 (P.routeStep (Frame.overSlot K) a + 1) (S j) * (c * c) by ring] at h
  exact (pos_iff_pos_of_mul_pos h).2 (mul_self_pos.2 (right_ne_zero_of_mul hσ.ne'))

namespace IsValid

/-- **The strips of a germ.** For scheduled times of the target, a change of parameter of each
component that sends no rational to a level time, and a fine mesh: whenever the strips of the
scheduled spokes are straight and are the two surfaces of cells near the link of the layout, both
are strips along the link; their heights follow the sines of the angles, change across an even
node just where a level time is next to it, and there the node is inside a level step and the
spokes lean as the cosine does. -/
theorem eventually_germStrips {hP : P.IsValid} (h : D.IsAlternating)
    (hsph : (Frame.ofDiagram h).IsSpherical) (hred : (Frame.ofDiagram h).IsReduced)
    {E : LinkDiagram} {e : Fin E.numCrossings ≃ Fin D.numCrossings}
    {r : Fin E.numCrossings → Bool}
    {hedge : ∀ x, slotEquiv e r (E.edge x) =
      D.edge (slotEquiv (D := E.toUnorientedDiagram) e r x)}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {comp : ι → Fin (hP.routeDrawing e r hedge).numPolygons}
    {start : ι → ℕ} {σ : ι → GermSchedule} {vt : ι → ℕ → ℕ}
    (hT : ∀ i, hP.IsTargetTimes e r hedge (comp i) (start i) (σ i) (vt i))
    {v : ι → ℝ → Space}
    (hv : ∀ i, Polygon.IsLevelDirection ((hP.routeDrawing e r hedge).size (comp i))
      ((hP.routeDrawing e r hedge).polygon (comp i)) (v i))
    {τ : ι → ℝ → ℝ} (hτ : ∀ i, Continuous (τ i)) (hτ' : ∀ i, StrictMono (τ i))
    (hτ₁ : ∀ i t, τ i (t + 1) = τ i t + 1)
    (hrat : ∀ i (q : ℚ), sin ((σ i).carried (τ i q)) ≠ 0 ∧ sin ((σ i).companion (τ i q)) ≠ 0)
    {ℓ : ι → ℝ → ℝ} (hℓ : ∀ i t, 0 < ℓ i t) (hℓ₁ : ∀ i, Periodic (ℓ i) 1)
    {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N →
      (∀ i, ∀ j : ℤ, ∃ k : ℤ,
        τ i (2 * k / N) = j / (hP.routeDrawing e r hedge).size (comp i)) →
      let s := fun i => (start i : ℝ) / (hP.routeDrawing e r hedge).size (comp i)
      let p := sampled N fun i t => Polygon.curve ((hP.routeDrawing e r hedge).size (comp i))
        ((hP.routeDrawing e r hedge).polygon (comp i))
        (Polygon.uniformTime ((hP.routeDrawing e r hedge).size (comp i))) (max · 0)
        (τ i t + s i)
      let Z := sharedNodes N fun i t => (σ i).twist (τ i t)
      let S := stripSpokes N lam (fun i t => levelNormal (v i (τ i t + s i)))
        (fun i t => v i (τ i t + s i)) (fun i t => (σ i).companion (τ i t))
        (fun i t => (σ i).twist (τ i t)) ℓ
      let α := fun (c : Bool) i => bif c then (σ i).carried else (σ i).companion
      let t := fun i (k : ℤ) => τ i (k / N)
      IsStraightComplex (stripTriangles Z) (stripVertices Z p S) →
      (∀ {C' : Type} [Fintype C'] {F' : Frame C'} (A : FrameCells (Frame.ofDiagram h) Space)
        (B : FrameCells F' Space), (hP.layoutCells h hsph hred).IsImage id A → F'.IsReduced →
        IsGermCells Z p S A B →
          hP.StripAlong h hsph hred Z p S true B.whiteTriangles ∧
            hP.StripAlong h hsph hred Z p S false B.mirror.whiteTriangles) ∧
      (∀ c i k, 0 < S c i k 2 * sin (α c i (t i k))) ∧
      (∀ c i k, S c i (k - 1) 2 * S c i (k + 1) 2 < 0 ↔
        ∃ x ∈ Ioo (t i (k - 1)) (t i (k + 1)), sin (α c i x) = 0) ∧
      ∀ c i k, Even k → ∀ x ∈ Ioo (t i (k - 1)) (t i (k + 1)), sin (α c i x) = 0 →
        ∃ (n : ℤ) (l : ℕ) (w : Fin E.numCrossings × Bool) (a : ℕ),
          l ≤ 2 * (σ i).halfEdges + 1 ∧
          (hP.routeDrawing e r hedge).place (comp i) (start i + vt i l) =
            (hP.routeDrawing e r hedge).atVisit w ∧
          x ∈ Ioo ((n : ℝ) + (vt i l : ℝ) / (hP.routeDrawing e r hedge).size (comp i))
            ((n : ℝ) + (vt i (l + 1) : ℝ) / (hP.routeDrawing e r hedge).size (comp i)) ∧
          0 < a ∧ a + 1 < P.routeLength (Frame.overSlot (linkEdge e r w)) ∧
          p i k ∈ openSegment ℝ (P.spotPoint (P.routeSpot (Frame.overSlot (linkEdge e r w)) a))
            (P.spotPoint (P.routeSpot (Frame.overSlot (linkEdge e r w)) (a + 1))) ∧
          ∀ j ∈ Icc (k - 1) (k + 1),
            0 < cos (α c i x) * (if startsOver e r w then 1 else -1) * latticeCoord 0
              (P.routeStep (Frame.overSlot (linkEdge e r w)) a + 1) (S c i j) := by
  have hsign := fun i => (hT i).eventually_signs h (hv i) (hτ i) (hτ' i) (hτ₁ i)
    fun c q => by cases c <;> first | exact (hrat i q).1 | exact (hrat i q).2
  filter_upwards [eventually_all.2 hsign] with N hN hN0 hNe hnode s p Z S α t hΓ
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hsig := fun i => hN i (hnode i)
  let L : ι → ℤ → ℝ := fun i j => lam / N * ℓ i (j / N)
  let W : Bool → ι → ℤ → Space := fun c i j =>
    angleField (levelNormal (v i (t i j + s i))) (v i (t i j + s i)) (α c i (t i j))
  have hS : ∀ c i j, S c i j = L i j • W c i j := fun c i j => by
    cases c
    · rfl
    · show _ • angleField _ _ ((σ i).companion _ - (σ i).twist _) = _
      rw [(σ i).companion_sub_twist]
      rfl
  have hL : ∀ i j, 0 < L i j := fun i j => mul_pos (div_pos hlam hN') (hℓ i _)
  have hS2 : ∀ c i j, S c i j 2 = L i j * W c i j 2 := fun c i j => by
    rw [hS, PiLp.smul_apply, smul_eq_mul]
  have hW2 : ∀ c i j, W c i j 2 = sin (α c i (t i j)) := fun c i j =>
    (coord_angleField ((hv i).level _) ((hv i).norm_eq _) _).2.2
  have hne : ∀ c i j, W c i j 2 ≠ 0 := fun c i j => (hsig i).2.2.1 c j
  have hprod : ∀ c i j j', S c i j 2 * S c i j' 2 =
      L i j * L i j' * (W c i j 2 * W c i j' 2) := fun c i j j' => by rw [hS2, hS2]; ring
  have hppos : ∀ c i j j', 0 < S c i j 2 * S c i j' 2 ↔ 0 < W c i j 2 * W c i j' 2 :=
    fun c i j j' => by rw [hprod]; exact mul_pos_iff_of_pos_left (mul_pos (hL i j) (hL i j'))
  refine ⟨fun {C'} _ {F'} A B hA hF' hg => ?_, fun c i k => ?_, fun c i k => ?_,
    fun c i k hk x hx hx0 => ?_⟩
  · have hturn : ∀ i x, ∃ a : ℤ, (σ i).companion (τ i (x + 1)) =
        (σ i).companion (τ i x) + 2 * π * a := fun i x =>
      ⟨_, by rw [hτ₁]; exact (σ i).companion_add_one _⟩
    have htwist : ∀ i x, ∃ a : ℤ, (σ i).twist (τ i (x + 1)) =
        (σ i).twist (τ i x) + 2 * π * a := fun i x =>
      ⟨((σ i).lastVisit + 1 : ℤ), by
        rw [hτ₁, GermSchedule.twist, shiftExtend_add_one]; push_cast; ring⟩
    have hper : ∀ i, Periodic (p i) (N : ℤ) ∧ ∀ b, Periodic (S b i) (N : ℤ) := fun i =>
      ⟨periodic_sampled (NeZero.ne N) (fun i x => by
          show Polygon.curve _ _ _ _ _ = Polygon.curve _ _ _ _ _
          rw [hτ₁, add_right_comm, Polygon.curve_periodic]) i,
        fun b => periodic_stripSpokes
          (fun i x => by show levelNormal _ = _; rw [hτ₁, add_right_comm, (hv i).periodic])
          (fun i x => by show v i _ = _; rw [hτ₁, add_right_comm, (hv i).periodic])
          hturn htwist hℓ₁ b i⟩
    have build : ∀ c, hP.StripAlong h hsph hred Z p S c
        (bif c then B.whiteTriangles else B.mirror.whiteTriangles) := fun c =>
      hg.stripAlong hA hF' hNe hper (fun x hx => stripSpokes_shared hx) hΓ c
        (fun i j => (hsig i).1 j)
        (fun i j => by rw [hS2]; exact mul_ne_zero (hL i j).ne' (hne c i j))
        (fun i j _ hj => (hppos c i _ _).2 ((hsig i).2.2.2.1 c j ((hppos c i _ _).1 hj)))
        fun i j y hy j' hj' => by
          obtain ⟨h1, h2⟩ := (hsig i).2.1 c j y hy j' hj'
          rw [hS2, hS, map_smul, smul_eq_mul, mul_left_comm]
          exact ⟨mul_pos (hL i j') h1, mul_pos (hL i j') h2⟩
    exact ⟨build true, build false⟩
  · rw [hS2, hW2, mul_assoc]
    exact mul_pos (hL i k) (mul_self_pos.2 (hW2 c i k ▸ hne c i k))
  · refine Iff.trans ?_ ((hsig i).2.2.2.2.1 c k)
    rw [hprod]
    exact smul_neg_iff_of_pos_left (mul_pos (hL i _) (hL i _))
  · obtain ⟨n, l, w, a, h1, h2, h3, h4, h5, h6, h7⟩ := (hsig i).2.2.2.2.2 c k hk x hx hx0
    refine ⟨n, l, w, a, h1, h2, h3, h4, h5, h6, fun j hj => ?_⟩
    have e1 : latticeCoord 0 (P.routeStep (Frame.overSlot (linkEdge e r w)) a + 1) (S c i j) =
        L i j * latticeCoord 0 (P.routeStep (Frame.overSlot (linkEdge e r w)) a + 1)
          (W c i j) := by
      simp [latticeCoord, hS]
      ring
    rw [e1, mul_left_comm]
    exact mul_pos (hL i j) (h7 j hj)

end IsValid

end Canon.UnorientedDiagram.Layout
