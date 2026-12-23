/-
Oriented framed points of readings and drawings, and agreement outside a set.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.ImageFrame
import Canon.Lemmas.Skein.SLnCounit.Choice
import Canon.Lemmas.Skein.SLnCounit.WebReading
import Canon.Skein.SLn.Relations

/-!
# Oriented framed points of readings and drawings

The oriented framed points of a reading are recorded as those of a web are: points with the rays
of the velocities and the half planes of the framings.  A reading that presents a web has those
of the web, read in cube coordinates.  Two drawings with choices agree outside a set when they
have there the same oriented framed points and the same ends with the same end pieces.

## Main definitions

* `Skein.SLnCounit.SameFrame`: two pairs of a direction and a framing give one framed point.
* `Skein.SLnCounit.Reading.framedPoints`, `Skein.SLnCounit.cubeFrames`: the framed points.
* `Skein.SLnCounit.Drawing.AgreesOutside`: agreement of drawings with choices outside a set.
* `Skein.SLnCounit.IsInsideFraming`: a smooth framing of a web inside a set.

## Main results

* `Skein.SLnCounit.Reading.Presents.framedPoints_eq`: the framed points of a presenting reading.
-/

open scoped Manifold ContDiff Topology
open Set RibbonGraphB

noncomputable section

namespace Skein.SLnCounit

/-! ### Frames -/

/-- The direction `v'` and the framing `ν'` give the same oriented framed point as `v` and `ν`:
`v'` is a positive multiple of `v` and `ν'` one of `ν` up to a multiple of `v`. -/
def SameFrame (v ν v' ν' : ℝ × ℝ × ℝ) : Prop :=
  ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ v' = a • v ∧ ν' = b • ν + c • v

namespace SameFrame

variable {v ν v' ν' v'' ν'' w : ℝ × ℝ × ℝ}

/-- A frame gives its own framed point. -/
theorem refl (v ν : ℝ × ℝ × ℝ) : SameFrame v ν v ν :=
  ⟨1, 1, 0, one_pos, one_pos, by simp, by simp⟩

/-- The relation is symmetric. -/
theorem symm (h : SameFrame v ν v' ν') : SameFrame v' ν' v ν := by
  obtain ⟨a, b, c, ha, hb, rfl, rfl⟩ := h
  refine ⟨a⁻¹, b⁻¹, -(c / (a * b)), inv_pos.2 ha, inv_pos.2 hb, ?_, ?_⟩
  · rw [inv_smul_smul₀ ha.ne']
  · match_scalars <;> field_simp
    ring

/-- The relation is transitive. -/
theorem trans (h : SameFrame v ν v' ν') (h' : SameFrame v' ν' v'' ν'') :
    SameFrame v ν v'' ν'' := by
  obtain ⟨a, b, c, ha, hb, rfl, rfl⟩ := h
  obtain ⟨a', b', c', ha', hb', rfl, rfl⟩ := h'
  refine ⟨a' * a, b' * b, b' * c + c' * a, mul_pos ha' ha, mul_pos hb' hb, ?_, ?_⟩
  · rw [smul_smul]
  · module

/-- The side of the framing does not depend on the frame. -/
theorem dot3_normalPart_pos_iff (h : SameFrame v ν v' ν') :
    0 < dot3 w (normalPart v' ν') ↔ 0 < dot3 w (normalPart v ν) := by
  obtain ⟨a, b, c, ha, hb, rfl, rfl⟩ := h
  have e : dot3 w (normalPart (a • v) (b • ν + c • v)) =
      a ^ 2 * b * dot3 w (normalPart v ν) := by
    simp only [normalPart, dot3, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [e]
  exact mul_pos_iff_of_pos_left (by positivity)

end SameFrame

/-! ### Framed points -/

/-- The oriented framed points of a curve `c` with the velocities `v` and the framings `ν` at the
times in `K`. -/
def framedSet (K : Set ℝ) (c v ν : ℝ → ℝ × ℝ × ℝ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {z | ∃ t ∈ K, z.1 = c t ∧ SameFrame (v t) (ν t) z.2.1 z.2.2}

variable {n : ℕ} {N : Net n}

/-- The oriented framed points of a reading. -/
def Reading.framedPoints (γ : Reading N) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  (⋃ i, framedSet (Icc 0 1) (γ.loop i) (γ.loopVel i) (γ.loopFraming i)) ∪
    ⋃ j, framedSet (Icc 0 1) (γ.edge j) (γ.edgeVel j) (γ.edgeFraming j)

/-- The oriented framed points of an edge. -/
theorem Reading.edge_mem_framedPoints (γ : Reading N) (j : Fin N.edges) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {v ν : ℝ × ℝ × ℝ}
    (h : SameFrame (γ.edgeVel j t) (γ.edgeFraming j t) v ν) :
    (γ.edge j t, v, ν) ∈ γ.framedPoints :=
  Or.inr (mem_iUnion.2 ⟨j, t, ht, rfl, h⟩)

/-- The oriented framed points of a loop. -/
theorem Reading.loop_mem_framedPoints (γ : Reading N) (i : Fin N.loops) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {v ν : ℝ × ℝ × ℝ}
    (h : SameFrame (γ.loopVel i t) (γ.loopFraming i t) v ν) :
    (γ.loop i t, v, ν) ∈ γ.framedPoints :=
  Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl, h⟩)

/-- The differential of the cube coordinates on a pair of tangent vectors. -/
def cubeFrame (z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  (cubeCoord z.1, cubeDeriv z.1 z.2.1, cubeDeriv z.1 z.2.2)

/-- The oriented framed points of a web of the half-plane in cube coordinates. -/
def cubeFrames (W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  cubeFrame '' W.frames

/-- The framed points of a curve in cube coordinates are the images of its framed points. -/
theorem image_cubeFrame_framedPoints (F : ℝ → HalfPlaneTangent) (K : Set ℝ) :
    cubeFrame '' Skein.framedPoints F K =
      framedSet K (fun t => cubeCoord (F t).proj) (cubeVelocity F K)
        fun t => (cubeTangent (F t)).2 := by
  have e : ∀ (L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ × ℝ × ℝ) (b c : ℝ) (v w),
      L (b • v + c • w) = b • L v + c • L w := fun L b c v w => by
    rw [map_add, map_smul, map_smul]
  have e' : ∀ (L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ × ℝ × ℝ) (a : ℝ) (v),
      L (a • v) = a • L v := fun L a v => map_smul L a v
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨t, ht, a, b, c, ha, hb, rfl⟩, rfl⟩
    exact ⟨t, ht, rfl, a, b, c, ha, hb, e' _ _ _, e _ _ _ _ _⟩
  · rintro ⟨t, ht, hp, a, b, c, ha, hb, hv, hν⟩
    refine ⟨_, ⟨t, ht, a, b, c, ha, hb, rfl⟩, Prod.ext hp.symm (Prod.ext ?_ ?_)⟩
    · exact (e' _ _ _).trans hv.symm
    · exact (e _ _ _ _ _).trans hν.symm

/-- The framed points of a periodic curve are those on one period. -/
theorem framedSet_univ_of_periodic {c v ν : ℝ → ℝ × ℝ × ℝ} (hc : Function.Periodic c 1)
    (hv : Function.Periodic v 1) (hν : Function.Periodic ν 1) :
    framedSet univ c v ν = framedSet (Icc 0 1) c v ν := by
  refine Set.ext fun z => ⟨?_, fun ⟨t, _, h⟩ => ⟨t, mem_univ t, h⟩⟩
  rintro ⟨t, -, hp, h⟩
  have ef : ∀ {f : ℝ → ℝ × ℝ × ℝ}, Function.Periodic f 1 → f (Int.fract t) = f t := fun hf => by
    have := hf.int_mul ⌊t⌋ (Int.fract t)
    rw [mul_one, Int.fract_add_floor] at this
    exact this.symm
  exact ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, hp.trans (ef hc).symm,
    by rwa [ef hv, ef hν]⟩

namespace Reading.Presents

variable {γ : Reading N} {σ : Fin N.ends → Fin n}
  {W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}

/-- **A presenting reading has the framed points of the web.** -/
theorem framedPoints_eq (h : γ.Presents σ W) : γ.framedPoints = cubeFrames W := by
  obtain ⟨c, e, s, hp, hf, -, -, -, hr, -⟩ := h
  have hloop : ∀ i, cubeFrame '' Skein.framedPoints (c i) univ =
      framedSet (Icc 0 1) (γ.loop i) (γ.loopVel i) (γ.loopFraming i) := fun i => by
    obtain ⟨hc, hper, -⟩ := hp.1 i
    rw [image_cubeFrame_framedPoints, framedSet_univ_of_periodic
      (fun t => congrArg (fun X : HalfPlaneTangent => cubeCoord X.proj) (hper t))
      (cubeVelocity_add_one hc hper)
      (fun t => congrArg (fun X : HalfPlaneTangent => (cubeTangent X).2) (hper t)),
      funext (hr.loop_eq i), funext (hr.loopVel_eq i), funext (hr.loopFraming_eq i)]
  have hedge : ∀ j, cubeFrame '' Skein.framedPoints (e j) (Icc 0 1) =
      framedSet (Icc 0 1) (γ.edge j) (γ.edgeVel j) (γ.edgeFraming j) := fun j => by
    rw [image_cubeFrame_framedPoints]
    refine Set.ext fun z => exists_congr fun t => and_congr_right fun ht => ?_
    rw [hr.edge_eq j t ht, hr.edgeVel_eq j t ht, hr.edgeFraming_eq j t ht]
  rw [cubeFrames, hf, webFrames, image_union, image_iUnion, image_iUnion, Reading.framedPoints]
  simp only [hloop, hedge]

/-- The curves of a presenting reading are smooth. -/
theorem contDiffOn_edge (h : γ.Presents σ W) (j : Fin N.edges) :
    ContDiffOn ℝ ∞ (γ.edge j) (Icc 0 1) := by
  obtain ⟨c, e, s, hp, -, -, -, -, hr, -⟩ := h
  exact (contMDiffOn_iff_contDiffOn.1
    (contMDiff_cubeCoord.comp_contMDiffOn (hp.2.1 j).1.1)).congr fun t ht => hr.edge_eq j t ht

/-- The loops of a presenting reading are smooth. -/
theorem contDiff_loop (h : γ.Presents σ W) (i : Fin N.loops) : ContDiff ℝ ∞ (γ.loop i) := by
  obtain ⟨c, e, s, hp, -, -, -, -, hr, -⟩ := h
  rw [← contDiffOn_univ]
  exact (contMDiffOn_iff_contDiffOn.1
    (contMDiff_cubeCoord.comp_contMDiffOn (hp.1 i).1.1)).congr fun t _ => hr.loop_eq i t

/-- The vertices of the web are the points of the ends at vertices. -/
theorem mem_image_vertices_iff (h : γ.Presents σ W) {p : ℝ × ℝ × ℝ} :
    p ∈ cubeCoord '' W.vertices ↔ ∃ x v, N.attach x = .inr v ∧ γ.pos x = p := by
  obtain ⟨c, e, s, -, -, hv, -, hN, hr, -⟩ := h
  rw [hv]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨hi, x, rfl⟩, rfl⟩
    cases hx : N.attach x with
    | inl i => exact absurd (hN.mem_boundary x i hx) ((mem_interior_halfPlane_iff _).1 hi)
    | inr v => exact ⟨x, v, hx, hr.pos_eq x⟩
  · rintro ⟨x, v, hx, rfl⟩
    exact ⟨_, ⟨hN.mem_interior x v hx, x, rfl⟩, (hr.pos_eq x).symm⟩

/-- The end points of the web are the points of the free ends. -/
theorem mem_image_states_iff (h : γ.Presents σ W) {p : ℝ × ℝ × ℝ} :
    p ∈ cubeCoord '' (⋃ k, W.states k) ↔ ∃ i, γ.pos (N.freeEnd i) = p := by
  obtain ⟨c, e, s, -, -, -, hs, hN, hr, -⟩ := h
  rw [hs]
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨k, hb, x, rfl, -⟩ := mem_iUnion.1 hq
    cases hx : N.attach x with
    | inl i => exact ⟨i, by rw [(N.attach_eq_inl x i).1 hx, hr.pos_eq]⟩
    | inr v => exact absurd hb ((mem_interior_halfPlane_iff _).1 (hN.mem_interior x v hx))
  · rintro ⟨i, rfl⟩
    exact ⟨_, mem_iUnion.2 ⟨_, hN.mem_boundary _ i ((N.attach_eq_inl _ _).2 rfl),
      N.freeEnd i, rfl, rfl⟩, (hr.pos_eq _).symm⟩

end Reading.Presents

/-- The special points of a web in cube coordinates: its vertices and its end points. -/
def specialPoints (W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n) : Set (ℝ × ℝ × ℝ) :=
  cubeCoord '' (W.vertices ∪ ⋃ k, W.states k)

/-- The special points are the points of the ends of a presenting reading. -/
theorem Reading.Presents.specialPoints_eq {γ : Reading N} {σ : Fin N.ends → Fin n}
    {W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n} (h : γ.Presents σ W) :
    specialPoints W = range γ.pos := by
  refine Set.ext fun p => ?_
  rw [specialPoints, image_union, mem_union, h.mem_image_vertices_iff, h.mem_image_states_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨x, -, -, rfl⟩ | ⟨i, rfl⟩)
    exacts [⟨x, rfl⟩, ⟨_, rfl⟩]
  · rintro ⟨x, rfl⟩
    cases hx : N.attach x with
    | inl i => exact Or.inr ⟨i, by rw [(N.attach_eq_inl x i).1 hx]⟩
    | inr v => exact Or.inl ⟨x, v, hx, rfl⟩

/-! ### Agreement outside a set -/

/-- **The drawing `D` with the choice `C` agrees outside `B` with `D'` with `C'`**: its oriented
framed points outside `B` are points of `D'`, and each of its ends outside `B` is an end of `D'`
with the same end piece. -/
structure Drawing.AgreesOutside {N' : Net n} (B : Set (ℝ × ℝ × ℝ)) (D : Drawing N) (C : Choice N)
    (D' : Drawing N') (C' : Choice N') : Prop where
  /-- The framed points outside `B` are framed points of the other drawing. -/
  framedPoints_subset : ∀ z ∈ D.reading.framedPoints, z.1 ∉ B → z ∈ D'.reading.framedPoints
  /-- The ends outside `B` are ends of the other drawing with the same pieces. -/
  exists_end : ∀ x, D.reading.pos x ∉ B → ∃ y, y.2 = x.2 ∧
    D'.reading.pos y = D.reading.pos x ∧ D'.away y = D.away x ∧
    D'.reading.frame y = D.reading.frame x ∧
    (∀ i, N.attach x = .inl i → ∃ i', N'.attach y = .inl i') ∧
    ∀ v, N.attach x = .inr v → ∃ w, N'.attach y = .inr w ∧ C'.up w = C.up v ∧
      C'.angle y = C.angle x

/-- **The smooth field `G` frames the web inside `B`**: it gives the framed points of the web in
`B`, points along the first coordinate at the end points there, and is constant near the vertices
and end points there, none of which is on the frontier of `B`. -/
structure IsInsideFraming (B : Set (ℝ × ℝ × ℝ))
    (W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n) (G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  /-- The field is smooth. -/
  contDiff : ContDiff ℝ ∞ G
  /-- It gives the framed points inside. -/
  mem_frames : ∀ z ∈ cubeFrames W, z.1 ∈ B → SameFrame z.2.1 z.2.2 z.2.1 (G z.1)
  /-- At the end points it points along the first coordinate. -/
  end_framing : ∀ p ∈ cubeCoord '' (⋃ k, W.states k), p ∈ B → ∃ r : ℝ, 0 < r ∧ G p = (r, 0, 0)
  /-- Near the special points inside it is constant. -/
  eventually_const : ∀ p ∈ specialPoints W, p ∈ B → ∀ᶠ q in 𝓝 p, G q = G p
  /-- The special points are off the frontier. -/
  notMem_frontier : ∀ p ∈ specialPoints W, p ∉ frontier B

end Skein.SLnCounit

end
