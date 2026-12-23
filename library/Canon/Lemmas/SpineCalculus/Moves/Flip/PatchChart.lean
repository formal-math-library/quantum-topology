/-
The chart of the two tetrahedra of a 2–3 flip by five weights.
-/
import Canon.Lemmas.SpineCalculus.Carried.CellwiseIsotopy
import Canon.Lemmas.SpineCalculus.Moves.ChartRigidity
import Canon.Lemmas.SpineCalculus.Moves.Flip.Frontier
import Canon.Lemmas.SpineCalculus.Moves.Weights.FlipWeights

/-!
# The chart of a 2–3 flip

At a site of a 2–3 flip the five weights form a ball, bounded by the points with a vanishing
weight at one of the three common names, and they chart the two tetrahedra: the weights at the
vertices tell the points apart, inside the ball there is no point of another tetrahedron and no
point of an edge. So a change of the weights that fixes the boundary is the end of an isotopy of
the space that moves only points inside the two tetrahedra.

## Main definitions

* `SpineCalculus.LinkedTriangulation.FlipSite.patchPoint`: the chart.

## Main results

* `SpineCalculus.Flip.exists_ball_flipPoint`: the weights form a ball.
* `SpineCalculus.LinkedTriangulation.FlipSite.exists_isotopy_patchPoint`: the isotopy.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra QuantumHyperbolic SpineCalculus.Flip
open scoped unitInterval

namespace SpineCalculus

/-- The side glued to a side is the side beyond it. -/
theorem otherSide_eq_neighbour {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    (s : T.Tet × Fin 4) : otherSide T s = T.neighbourSide s.1 s.2 := by
  obtain ⟨f, rfl | rfl⟩ := exists_eq_side T s
  exacts [(otherSide_first T f).trans (T.neighbourSide_side_false f).symm,
    (otherSide_second T f).trans (T.neighbourSide_side_true f).symm]

namespace Flip

/-- Four coordinates for the five weights of a point before a 2–3 flip: half the weight of `2`
goes to each pole. -/
def ballCoord (u : Fin 5 → ℝ) : Fin 4 → ℝ :=
  ![u 0 + u 2 / 2, u 1 + u 2 / 2, u 3, u 4]

/-- The five weights with given four coordinates. -/
def ballWeights (z : Fin 4 → ℝ) : Fin 5 → ℝ :=
  ![z 0 - min (z 0) (z 1), z 1 - min (z 0) (z 1), 2 * min (z 0) (z 1), z 2, z 3]

/-- At the poles a flip point has a vanishing weight. -/
theorem isFlipPoint_poles_iff {u : Fin 5 → ℝ} :
    IsFlipPoint poles u ↔ u ∈ stdSimplex ℝ (Fin 5) ∧ (u 0 = 0 ∨ u 1 = 0) := by
  simp [IsFlipPoint]

/-- The four coordinates of weights are coordinates of a point of a tetrahedron. -/
theorem ballCoord_mem {u : Fin 5 → ℝ} (hu : u ∈ stdSimplex ℝ (Fin 5)) :
    ballCoord u ∈ stdSimplex ℝ (Fin 4) := by
  obtain ⟨h, hs⟩ := hu
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  simp only [Fin.sum_univ_five] at hs
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [ballCoord] <;> linarith
  · simp [ballCoord, Fin.sum_univ_four]
    linarith

/-- The weights of four coordinates are those of a point before a flip. -/
theorem isFlipPoint_ballWeights {z : Fin 4 → ℝ} (hz : z ∈ stdSimplex ℝ (Fin 4)) :
    IsFlipPoint poles (ballWeights z) := by
  obtain ⟨h, hs⟩ := hz
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [Fin.sum_univ_four] at hs
  rw [isFlipPoint_poles_iff]
  have hm : 0 ≤ min (z 0) (z 1) := le_min h0 h1
  refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
  · fin_cases i <;> simp [ballWeights, h2, h3, hm]
  · simp [ballWeights, Fin.sum_univ_five]
    linarith
  · rcases le_total (z 0) (z 1) with hle | hle
    · exact Or.inl (by simp [ballWeights, min_eq_left hle])
    · exact Or.inr (by simp [ballWeights, min_eq_right hle])

/-- **The weights before a 2–3 flip form a ball**, with the weights that vanish at a common name
on the sphere. -/
theorem exists_ball_flipPoint :
    ∃ Θ : FlipPoint poles ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ u, ‖(Θ u : EuclideanSpace ℝ (Fin 3))‖ = 1 ↔ ∃ q ∉ poles, u.1 q = 0 := by
  obtain ⟨Θ, hΘ⟩ := exists_homeomorph_closedBall_boundary 3
  have hv : ∀ i, Continuous fun u : FlipPoint poles => u.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have hz : ∀ i, Continuous fun z : stdSimplex ℝ (Fin 4) => (z : Fin 4 → ℝ) i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  let e : FlipPoint poles ≃ₜ stdSimplex ℝ (Fin 4) :=
    { toFun := fun u => ⟨ballCoord u.1, ballCoord_mem u.2.1⟩
      invFun := fun z => ⟨ballWeights z.1, isFlipPoint_ballWeights z.2⟩
      left_inv := fun u => by
        have h0 : 0 ≤ u.1 0 := u.2.1.1 0
        have h1 : 0 ≤ u.1 1 := u.2.1.1 1
        have hm : min (ballCoord u.1 0) (ballCoord u.1 1) = u.1 2 / 2 := by
          rcases (isFlipPoint_poles_iff.1 u.2).2 with h | h <;>
            simp [ballCoord, h, h0, h1]
        refine Subtype.ext (funext fun i => ?_)
        change ballWeights (ballCoord u.1) i = u.1 i
        simp only [ballWeights, hm]
        fin_cases i <;> simp [ballCoord]
        ring
      right_inv := fun z => by
        refine Subtype.ext (funext fun i => ?_)
        change ballCoord (ballWeights z.1) i = z.1 i
        fin_cases i <;> simp [ballCoord, ballWeights]
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun i => by
        have h0 := hv 0
        have h1 := hv 1
        have h2 := hv 2
        fin_cases i
        exacts [h0.add (h2.div_const 2), h1.add (h2.div_const 2), hv 3, hv 4]) _
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun i => by
        have h0 := hz 0
        have h1 := hz 1
        fin_cases i
        exacts [h0.sub (h0.min h1), h1.sub (h0.min h1), continuous_const.mul (h0.min h1), hz 2,
          hz 3]) _ }
  refine ⟨e.trans Θ, fun u => (hΘ (e u)).trans ?_⟩
  show (∃ i, ballCoord u.1 i = 0) ↔ _
  have h := u.2.1.1
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i <;> simp [ballCoord] at hi
    · exact ⟨2, by decide, by linarith⟩
    · exact ⟨2, by decide, by linarith⟩
    · exact ⟨3, by decide, hi⟩
    · exact ⟨4, by decide, hi⟩
  · rintro ⟨q, hq, hq0⟩
    obtain rfl | rfl | rfl : q = 2 ∨ q = 3 ∨ q = 4 := by
      clear hq0
      revert q
      decide
    · rcases (isFlipPoint_poles_iff.1 u.2).2 with hp | hp
      exacts [⟨0, by simp [ballCoord, hp, hq0]⟩, ⟨1, by simp [ballCoord, hp, hq0]⟩]
    exacts [⟨2, by simp [ballCoord, hq0]⟩, ⟨3, by simp [ballCoord, hq0]⟩]

/-- The weights before a 2–3 flip form a compact space. -/
instance compactSpace_flipPoint_poles : CompactSpace (FlipPoint poles) :=
  exists_ball_flipPoint.choose.symm.compactSpace

/-- Each pole has another beside it. -/
theorem exists_other_pole : ∀ p : ↥poles, ∃ p' : ↥poles, p' ≠ p := by decide

/-- There are two poles only. -/
theorem eq_of_mem_poles : ∀ p p' : ↥poles, p' ≠ p → ∀ v ∈ poles, v ≠ (p : Fin 5) → v = p' := by
  decide

/-- Inside the ball only a pole has weight zero. -/
theorem eq_pole_of_apply_eq_zero {u : Fin 5 → ℝ} (hu : ∀ q ∉ poles, u q ≠ 0) {v : Fin 5}
    (h : u v = 0) : v ∈ poles :=
  by_contra fun hv => hu v hv h

end Flip

namespace LinkedTriangulation.FlipSite

variable {M : Type*} [TopologicalSpace M] {X : LinkedTriangulation M} (s : X.FlipSite poles)

/-- The point of the patch with given weights. -/
def patchPoint (z : FlipPoint poles) : M :=
  landing s.order (fun p => point X.tri X.quasiRegular.1 (s.tet p)) z

/-- Read in either tetrahedron that has the weights. -/
theorem patchPoint_eq (z : FlipPoint poles) (p : ↥poles) (h : z.1 p = 0) :
    s.patchPoint z = tetMap X.quasiRegular (s.tet p) (piece p (s.order p) z h) :=
  landing_eq (s.agree_point X.quasiRegular.1) z p h

/-- The chart at the weights of a point of one of the two tetrahedra. -/
theorem patchPoint_weight {z : FlipPoint poles} {p : ↥poles} {x : stdSimplex ℝ (Fin 4)}
    (h : z.1 = weight p (s.order p) x) : s.patchPoint z = tetMap X.quasiRegular (s.tet p) x :=
  landing_weight (s.agree_point X.quasiRegular.1) z p x h

/-- The weights at the vertices of a point of the patch. -/
theorem pointWeight_patchPoint (z : FlipPoint poles) :
    pointWeight X.quasiRegular (s.patchPoint z) = Function.extend s.nameVertex z.1 0 := by
  obtain ⟨p, hp, hp0⟩ := z.2.2
  rw [s.patchPoint_eq z ⟨p, hp⟩ hp0, s.pointWeight_tet, weight_piece]

/-- The chart is injective. -/
theorem patchPoint_injective : Function.Injective s.patchPoint := fun z z' h =>
  Subtype.ext <| funext fun v => by
    have := congrFun (congrArg (pointWeight X.quasiRegular) h) (s.nameVertex v)
    rwa [s.pointWeight_patchPoint, s.pointWeight_patchPoint, s.nameVertex_injective.extend_apply,
      s.nameVertex_injective.extend_apply] at this

/-- The chart is continuous. -/
theorem continuous_patchPoint : Continuous s.patchPoint :=
  continuous_landing (s.agree_point X.quasiRegular.1) fun p =>
    continuous_point X.tri X.quasiRegular.1 (s.tet p)

/-- A point inside the patch lies in no other tetrahedron. -/
theorem mem_range_of_tetMap_eq_patchPoint {z : FlipPoint poles} (hz : ∀ q ∉ poles, z.1 q ≠ 0)
    {u : X.tri.Tet} {x : stdSimplex ℝ (Fin 4)}
    (h : tetMap X.quasiRegular u x = s.patchPoint z) : u ∈ Set.range s.tet := by
  obtain ⟨p, hp, hp0⟩ := z.2.2
  rw [s.patchPoint_eq z ⟨p, hp⟩ hp0] at h
  set y := piece p (s.order ⟨p, hp⟩) z hp0
  obtain ⟨p', hne⟩ := exists_other_pole ⟨p, hp⟩
  have hne' : (p' : Fin 5) ≠ p := fun e => hne (Subtype.ext e)
  by_cases h0 : z.1 p' = 0
  · have hiff : ∀ b, (y : Fin 4 → ℝ) b = 0 ↔ b = place p (s.order ⟨p, hp⟩) p' := fun b => by
      show z.1 (name p _ b) = 0 ↔ _
      constructor
      · intro hb
        rw [← eq_of_mem_poles ⟨p, hp⟩ p' hne _ (eq_pole_of_apply_eq_zero hz hb) (name_ne _ _ _),
          place_name]
      · rintro rfl
        rw [name_place _ hne']
        exact h0
    rcases eq_or_of_tetrahedronMap_eq_of_side X.tri (s.tet ⟨p, hp⟩, place p (s.order ⟨p, hp⟩) p')
      (x := simplexPoint X.quasiRegular _ y) hiff (y := simplexPoint X.quasiRegular u x) h.symm with
      ⟨hu, -⟩ | ⟨hu, -⟩
    · exact ⟨⟨p, hp⟩, hu.symm⟩
    · refine ⟨p', hu.trans ?_ |>.symm⟩
      rw [otherSide_eq_neighbour]
      exact congrArg Prod.fst (s.glue ⟨p, hp⟩ p' hne.symm).1
  · refine ⟨⟨p, hp⟩, (eq_of_tetMap_eq_of_forall_ne_zero X.quasiRegular (fun b hb => ?_) h.symm).1⟩
    change z.1 (name p _ b) = 0 at hb
    rw [eq_of_mem_poles ⟨p, hp⟩ p' hne _ (eq_pole_of_apply_eq_zero hz hb) (name_ne _ _ _)] at hb
    exact h0 hb

/-- No point of an edge is inside the patch. -/
theorem notMem_edgeSet_patchPoint {z : FlipPoint poles} (hz : ∀ q ∉ poles, z.1 q ≠ 0)
    (e : X.tri.Edge) : s.patchPoint z ∉ X.tri.edgeSet e := by
  classical
  obtain ⟨p, hp, hp0⟩ := z.2.2
  rw [s.patchPoint_eq z ⟨p, hp⟩ hp0]
  refine notMem_edgeSet ?_ e
  calc (2 : ℕ) < ((polesᶜ : Finset (Fin 5)).image fun q => place p (s.order ⟨p, hp⟩) q).card := by
        rw [card_image_of_injOn fun q hq q' hq' h =>
          Patch.place_injOn (fun e : q = p => mem_compl.1 hq (e ▸ hp))
            (fun e : q' = p => mem_compl.1 hq' (e ▸ hp)) h]
        decide
    _ ≤ _ := card_le_card fun b hb => by
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hb
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        show z.1 (name p _ (place p _ q)) ≠ 0
        rw [name_place _ fun e : q = p => mem_compl.1 hq (e ▸ hp)]
        exact hz q (mem_compl.1 hq)

variable [T2Space M]

/-- A change of the weights of a 2–3 patch that fixes its boundary is the end of an isotopy that
moves only points inside the patch. -/
theorem exists_isotopy_patchPoint (k : FlipPoint poles ≃ₜ FlipPoint poles)
    (hk : ∀ z : FlipPoint poles, (∃ q ∉ poles, z.1 q = 0) → k z = z) :
    ∃ H : I → M ≃ₜ M, Continuous (fun p : I × M => H p.1 p.2) ∧ H 0 = Homeomorph.refl M ∧
      (∀ z, H 1 (s.patchPoint z) = s.patchPoint (k z)) ∧
      ∀ r m, (∀ z : FlipPoint poles, (∀ q ∉ poles, z.1 q ≠ 0) → s.patchPoint z ≠ m) →
        H r m = m := by
  obtain ⟨Θ, hΘ⟩ := exists_ball_flipPoint
  have hV : {z | ‖(Θ z : EuclideanSpace ℝ (Fin 3))‖ < 1} =
      {z : FlipPoint poles | ∀ q ∉ poles, z.1 q ≠ 0} := Set.ext fun z => by
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, lt_iff_le_and_ne,
      and_iff_right (mem_closedBall_zero_iff.1 (Θ z).2), ne_eq, hΘ]
    push Not
    rfl
  have hopen : IsOpen (s.patchPoint '' {z | ‖(Θ z : EuclideanSpace ℝ (Fin 3))‖ < 1}) := by
    have hC : IsClosed ((⋃ u ∈ {u | u ∉ Set.range s.tet}, Set.range (tetMap X.quasiRegular u)) ∪
        s.patchPoint '' {z : FlipPoint poles | ∃ q ∉ poles, z.1 q = 0}) := by
      refine ((Set.toFinite _).isClosed_biUnion fun u _ =>
        (isCompact_range (continuous_tetMap _ u)).isClosed).union ?_
      refine ((IsClosed.isCompact ?_).image s.continuous_patchPoint).isClosed
      rw [show {z : FlipPoint poles | ∃ q ∉ poles, z.1 q = 0} =
        ⋃ q ∈ {q : Fin 5 | q ∉ poles}, {z | z.1 q = 0} by ext; simp]
      exact (Set.toFinite _).isClosed_biUnion fun q _ =>
        isClosed_eq ((continuous_apply q).comp continuous_subtype_val) continuous_const
    rw [hV]
    convert hC.isOpen_compl using 1
    ext m
    constructor
    · rintro ⟨z, hz, rfl⟩ (h | ⟨z', ⟨q, hq, hq0⟩, h⟩)
      · obtain ⟨u, hu, x, hx⟩ := Set.mem_iUnion₂.1 h
        exact hu (s.mem_range_of_tetMap_eq_patchPoint hz hx)
      · exact hz q hq (s.patchPoint_injective h ▸ hq0)
    · intro hm
      simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hm
      obtain ⟨u, x, rfl⟩ := exists_tetMap_eq X.quasiRegular m
      by_cases hu : u ∈ Set.range s.tet
      · obtain ⟨p, rfl⟩ := hu
        refine ⟨⟨_, isFlipPoint_weight p.2 (s.order p) x⟩, fun q hq h0 => hm.2 ⟨_, ⟨q, hq, h0⟩, ?_⟩,
          s.patchPoint_weight rfl⟩
        exact s.patchPoint_weight rfl
      · exact absurd (Set.mem_biUnion (s := {u | u ∉ Set.range s.tet})
          (t := fun u => Set.range (tetMap X.quasiRegular u)) hu ⟨x, rfl⟩) hm.1
  obtain ⟨H, hc, h0, h1, hfix⟩ := exists_isotopy_of_chart Θ s.continuous_patchPoint
    (fun _ _ _ h => s.patchPoint_injective h) hopen k fun z hz => hk z ((hΘ z).1 hz)
  refine ⟨H, hc, h0, h1, fun r m hm => hfix r m ?_⟩
  rw [hV]
  rintro ⟨z, hz, rfl⟩
  exact hm z hz rfl

end LinkedTriangulation.FlipSite

end SpineCalculus

end
