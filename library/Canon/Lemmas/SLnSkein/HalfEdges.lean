/-
Webs of the thickened half-plane whose two edges end in a sink in front of the wall.
-/
import Canon.Lemmas.SLnSkein.SpaceEdges
import Canon.Lemmas.Skein.SLnWeb.LooseWebs

/-!
# Examples for the relations at a wall

In the thickened half-plane two edges over `x = t` that end in a sink at `x = 6` form a `2`-web:
they start on the wall, where they may cross, or at a source at `x = 1`.  Inside the standard
half-ball these webs are the pictures of two strands, a crossing and a vertex at the wall, and
they agree with one another outside it.
-/

open scoped Manifold ContDiff Topology
open Set Filter Real

noncomputable section

namespace Skein.WebPicture

/-- The velocity of the curve over `x = t` with the coordinates `g`, `k`. -/
def graphVelocity (g k : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  ((!₂[1, deriv g t] : EuclideanSpace ℝ (Fin 2)), deriv k t)

/-- The pair of vectors of the curve at a time, with the parameters `a`, `b`, `c`. -/
def graphPair (g k : ℝ → ℝ) (t a b c : ℝ) :
    TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ) :=
  ⟨(halfPoint t (g t), k t), a • graphVelocity g k t,
    b • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) + c • graphVelocity g k t⟩

variable {g k g' k' : ℝ → ℝ}

/-- The velocity of the graph curve on an interval or half-line of positive times. -/
theorem curveVelocity_halfGraph (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) {s : Set ℝ} {t : ℝ}
    (hu : UniqueDiffWithinAt ℝ s t) (ht : t ∈ s) (h0 : ∀ u ∈ s, 0 ≤ u) :
    @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (curveVelocity (halfCurve (fun t => t) g k) s t)
      (graphVelocity g k t) :=
  curveVelocity_halfCurve hu ht (hasDerivWithinAt_id t s)
    (hg.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt
    (hk.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt h0

/-- The framed points of the graph curve. -/
theorem mem_framedPoints_halfGraph (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) {s : Set ℝ}
    (hu : UniqueDiffOn ℝ s) (h0 : ∀ u ∈ s, 0 ≤ u)
    (x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) :
    x ∈ framedPoints (halfCurve (fun t => t) g k) s ↔
      ∃ t ∈ s, ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ x = graphPair g k t a b c := by
  constructor <;> rintro ⟨t, ht, a, b, c, ha, hb, rfl⟩ <;>
    refine ⟨t, ht, a, b, c, ha, hb, ?_⟩
  · exact tangentPair_ext rfl (congrArg (a • ·) (curveVelocity_halfGraph hg hk (hu t ht) ht h0))
      (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 2) × ℝ => b • x + c • y) rfl
        (curveVelocity_halfGraph hg hk (hu t ht) ht h0))
  · exact tangentPair_ext rfl
      (congrArg (a • ·) (curveVelocity_halfGraph hg hk (hu t ht) ht h0).symm)
      (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 2) × ℝ => b • x + c • y) rfl
        (curveVelocity_halfGraph hg hk (hu t ht) ht h0).symm)

/-- Where two pairs of functions agree nearby, the pairs of vectors are the same. -/
theorem graphPair_congr {t : ℝ} (hg : g =ᶠ[𝓝 t] g') (hk : k =ᶠ[𝓝 t] k') (a b c : ℝ) :
    graphPair g k t a b c = graphPair g' k' t a b c := by
  have hw : graphVelocity g k t = graphVelocity g' k' t := by
    simp only [graphVelocity, hg.deriv_eq, hk.deriv_eq]
  exact tangentPair_ext (by rw [hg.eq_of_nhds, hk.eq_of_nhds]) (by rw [hw])
    (by rw [hw])

/-- The piece of the graph curve over `[lo, 6]`, parametrised by `[0, 1]`. -/
def halfEdge (lo : ℝ) (g k : ℝ → ℝ) :
    ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ) :=
  fun s => halfCurve (fun t => t) g k (affineTime lo 6 s)

/-- The times of such a piece. -/
theorem affineTime_mem {lo : ℝ} (hlo : lo < 6) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    affineTime lo 6 s ∈ Icc lo 6 :=
  image_affineTime hlo ▸ mem_image_of_mem _ hs

/-- Data of two edges into the sink: where they start, smooth coordinates that vanish at the
sink, and disjoint in between. -/
structure IsLooseSinkPair (lo : ℝ) (g k : Fin 2 → ℝ → ℝ) : Prop where
  bounds : 0 ≤ lo ∧ lo < 6
  smooth : ∀ i, ContDiff ℝ ∞ (g i) ∧ ContDiff ℝ ∞ (k i)
  sink : ∀ i, g i 6 = 0 ∧ k i 6 = 0
  separated : ∀ t ∈ Ioo lo 6, g 0 t ≠ g 1 t ∨ k 0 t ≠ k 1 t
  start : lo = 0 ∧ k 0 0 ≠ k 1 0 ∨ 0 < lo ∧ ∀ i, g i lo = 0 ∧ k i lo = 0

/-- Data of two edges into the sink that arrive from different directions, and also start in
different directions when they start in one point. -/
structure IsSinkPair (lo : ℝ) (g k : Fin 2 → ℝ → ℝ) : Prop extends IsLooseSinkPair lo g k where
  arrive : deriv (g 0) 6 ≠ deriv (g 1) 6
  leave : 0 < lo → deriv (g 0) lo ≠ deriv (g 1) lo

/-- The velocity of an edge. -/
theorem curveVelocity_halfEdge {lo : ℝ} (hlo : 0 ≤ lo ∧ lo < 6) (hg : ContDiff ℝ ∞ g)
    (hk : ContDiff ℝ ∞ k) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (curveVelocity (halfEdge lo g k) (Icc 0 1) s)
      ((6 - lo) • graphVelocity g k (affineTime lo 6 s)) :=
  (curveVelocity_comp_affine (F := halfCurve (fun t => t) g k) (s := Icc lo 6) hlo.2 hs
    subset_rfl
    ((contMDiffOn_halfCurve contDiffOn_id hg.contDiffOn hk.contDiffOn
      (fun u hu => hlo.1.trans hu.1) _ (affineTime_mem hlo.2 hs)).mdifferentiableWithinAt
      (by simp))).trans
    (congrArg ((6 - lo) • ·) (curveVelocity_halfGraph hg hk
      (uniqueDiffOn_Icc hlo.2 _ (affineTime_mem hlo.2 hs)) (affineTime_mem hlo.2 hs)
      fun _ hu => hlo.1.trans hu.1))

/-- An edge is a regular framed curve in the interior between its ends. -/
theorem isFramedCurve_halfEdge {lo : ℝ} (hlo : 0 ≤ lo ∧ lo < 6) (hg : ContDiff ℝ ∞ g)
    (hk : ContDiff ℝ ∞ k) :
    IsFramedCurve (halfEdge lo g k) (Icc 0 1) ∧ ∀ s ∈ Ioo (0 : ℝ) 1,
      (halfEdge lo g k s).proj.1 ∈ (𝓡∂ 2).interior (EuclideanHalfSpace 2) := by
  have ha : ContDiff ℝ ∞ (affineTime lo 6) := by unfold affineTime; fun_prop
  have h0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ affineTime lo 6 s := fun s hs =>
    hlo.1.trans (affineTime_mem hlo.2 hs).1
  refine ⟨⟨?_, ?_, fun s hs => ?_⟩, fun s hs => ?_⟩
  · exact contMDiffOn_halfCurve (x := affineTime lo 6) (y := g ∘ affineTime lo 6)
      (h := k ∘ affineTime lo 6) ha.contDiffOn (hg.comp ha).contDiffOn (hk.comp ha).contDiffOn h0
  · exact continuousOn_halfCurve (x := affineTime lo 6) (y := g ∘ affineTime lo 6)
      (h := k ∘ affineTime lo 6) ha.continuous.continuousOn (hg.comp ha).continuous.continuousOn
      (hk.comp ha).continuous.continuousOn
  · refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have hab' : a • ((6 - lo) • graphVelocity g k (affineTime lo 6 s)) +
        b • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) = 0 :=
      (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 2) × ℝ => a • x + b • y)
        (curveVelocity_halfEdge hlo hg hk hs).symm rfl).trans hab
    have h₁ := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1 0) hab'
    have h₂ := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.2) hab'
    simp [graphVelocity] at h₁ h₂
    rcases h₁ with rfl | h₁
    · exact ⟨rfl, by simpa using h₂⟩
    · exact absurd h₁ (by linarith [hlo.2])
  · show halfPoint (affineTime lo 6 s) _ ∈ _
    have hpos : 0 < affineTime lo 6 s := by
      simp only [affineTime]
      nlinarith [hs.1, hlo.1, hlo.2]
    rw [mem_interior_halfPlane, coe_halfPoint hpos.le]
    simpa using hpos

/-- The coordinates of a point of an edge. -/
theorem halfEdge_coords {lo : ℝ} (hlo : 0 ≤ lo ∧ lo < 6) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (halfEdge lo g k s).proj.1.1 = !₂[affineTime lo 6 s, g (affineTime lo 6 s)] ∧
      (halfEdge lo g k s).proj.2 = k (affineTime lo 6 s) :=
  ⟨coe_halfPoint (hlo.1.trans (affineTime_mem hlo.2 hs).1) _, rfl⟩

/-- Two edges meet only at equal times and equal coordinates. -/
theorem eq_of_halfEdge_proj {lo : ℝ} (hlo : 0 ≤ lo ∧ lo < 6) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (e : (halfEdge lo g k s).proj = (halfEdge lo g' k' s').proj) :
    s = s' ∧ g (affineTime lo 6 s) = g' (affineTime lo 6 s) ∧
      k (affineTime lo 6 s) = k' (affineTime lo 6 s) := by
  obtain ⟨a1, a2⟩ := halfEdge_coords (g := g) (k := k) hlo hs
  obtain ⟨b1, b2⟩ := halfEdge_coords (g := g') (k := k') hlo hs'
  rw [e] at a1 a2
  rw [b1] at a1
  rw [b2] at a2
  have e0 : affineTime lo 6 s' = affineTime lo 6 s :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) a1
  obtain rfl : s' = s := by
    simp only [affineTime, add_right_inj] at e0
    exact mul_right_cancel₀ (by linarith [hlo.2]) e0
  exact ⟨rfl, (congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) a1).symm, a2.symm⟩

/-- The point of an end of an edge. -/
theorem endFrame_halfEdge {lo : ℝ} {g k : Fin 2 → ℝ → ℝ} (i : Fin 2) (b : Bool) :
    (endFrame (fun i => halfEdge lo (g i) (k i)) (i, b)).proj =
      (halfPoint (bif b then 6 else lo) (g i (bif b then 6 else lo)),
        k i (bif b then 6 else lo)) := by
  cases b <;> simp [endFrame, endTime, halfEdge, halfCurve, affineTime]

/-- An end is over the interior exactly when it is not a tail on the wall. -/
theorem endFrame_halfEdge_mem_interior {lo : ℝ} {g k : Fin 2 → ℝ → ℝ} (hlo : 0 ≤ lo) (i : Fin 2)
    (b : Bool) :
    (endFrame (fun i => halfEdge lo (g i) (k i)) (i, b)).proj.1 ∈
        (𝓡∂ 2).interior (EuclideanHalfSpace 2) ↔ b = true ∨ 0 < lo := by
  rw [endFrame_halfEdge, mem_interior_halfPlane]
  cases b <;> simp [coe_halfPoint, hlo]

/-- Edges meet with equal ends. -/
theorem end_eq_of_halfEdge_proj {lo : ℝ} {g k : Fin 2 → ℝ → ℝ} (hlo : 0 ≤ lo ∧ lo < 6)
    {x y : Fin 2 × Bool} (e : (endFrame (fun i => halfEdge lo (g i) (k i)) x).proj =
      (endFrame (fun i => halfEdge lo (g i) (k i)) y).proj) : x.2 = y.2 := by
  have hT : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  obtain ⟨i, b⟩ := x
  obtain ⟨j, b'⟩ := y
  have := (eq_of_halfEdge_proj hlo (hT b) (hT b') e).1
  cases b <;> cases b' <;> simp [endTime] at this ⊢

/-- Two edges into the sink form a loose `2`-web. -/
theorem isLooseWebParam_halfEdges {lo : ℝ} {g k : Fin 2 → ℝ → ℝ} (h : IsLooseSinkPair lo g k) :
    IsLooseWebParam 2
      (Fin.elim0 : Fin 0 → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))
      fun i => halfEdge lo (g i) (k i) := by
  refine ⟨fun i => i.elim0, fun j => isFramedCurve_halfEdge h.bounds (h.smooth j).1 (h.smooth j).2,
    fun i => i.elim0, fun i => i.elim0, fun i j s hs s' hs' e => ?_,
    fun x _ => ⟨1, one_pos, rfl⟩, fun x y hx hy _ e => ?_, fun x hx => ⟨?_, fun y hy => ?_⟩⟩
  · obtain ⟨rfl, e1, e2⟩ := eq_of_halfEdge_proj h.bounds hs hs' e
    rcases eq_or_ne i j with rfl | hij
    · exact Or.inl ⟨rfl, rfl⟩
    have hi : s = 0 ∨ s = 1 := by
      by_contra hne
      rw [not_or] at hne
      have h0 : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hne.1)
      have h1 : s < 1 := lt_of_le_of_ne hs.2 hne.2
      have ht : affineTime lo 6 s ∈ Ioo lo 6 := by
        simp only [affineTime, mem_Ioo]
        constructor <;> nlinarith [h.bounds.2]
      match i, j, hij with
      | 0, 0, h => exact h rfl
      | 1, 1, h => exact h rfl
      | 0, 1, _ => exact (h.separated _ ht).elim (fun h => h e1) fun h => h e2
      | 1, 0, _ => exact (h.separated _ ht).elim (fun h => h e1.symm) fun h => h e2.symm
    refine Or.inr ⟨hi, hi, ?_⟩
    rcases hi with rfl | rfl
    · refine (endFrame_halfEdge_mem_interior h.bounds.1 i false).2 (Or.inr ?_)
      rcases h.start with ⟨rfl, hk⟩ | ⟨hpos, -⟩
      · match i, j, hij with
        | 0, 0, h => exact absurd rfl h
        | 1, 1, h => exact absurd rfl h
        | 0, 1, _ => exact absurd (by simpa [affineTime] using e2) hk
        | 1, 0, _ => exact absurd (by simpa [affineTime] using e2.symm) hk
      · exact hpos
    · exact (endFrame_halfEdge_mem_interior h.bounds.1 i true).2 (Or.inl rfl)
  · obtain ⟨i, b⟩ := x
    obtain ⟨j, b'⟩ := y
    rw [← ModelWithCorners.compl_interior, mem_compl_iff,
      endFrame_halfEdge_mem_interior h.bounds.1] at hx hy
    simp only [not_or, Bool.not_eq_true, not_lt] at hx hy
    obtain ⟨rfl, hlo⟩ := hx
    obtain ⟨rfl, -⟩ := hy
    rw [endFrame_halfEdge, endFrame_halfEdge] at e
    rcases h.start with ⟨rfl, hk⟩ | ⟨hpos, -⟩
    · match i, j with
      | 0, 0 => rfl
      | 1, 1 => rfl
      | 0, 1 => exact absurd e hk
      | 1, 0 => exact absurd e.symm hk
    · exact absurd hpos (not_lt.2 hlo)
  · obtain ⟨i, b⟩ := x
    rw [endFrame_halfEdge_mem_interior h.bounds.1] at hx
    have hset : {y | (endFrame (fun i => halfEdge lo (g i) (k i)) y).proj =
        (endFrame (fun i => halfEdge lo (g i) (k i)) (i, b)).proj} = (fun j => (j, b)) '' univ := by
      ext ⟨j, b'⟩
      constructor
      · intro e
        exact ⟨j, trivial, Prod.ext rfl (end_eq_of_halfEdge_proj h.bounds e).symm⟩
      · rintro ⟨m, -, e⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        show (endFrame _ (m, b)).proj = (endFrame _ (i, b)).proj
        rw [endFrame_halfEdge, endFrame_halfEdge]
        cases b
        · rcases h.start with ⟨rfl, -⟩ | ⟨-, hz⟩
          · simp at hx
          · simp [hz m, hz i]
        · simp [h.sink m, h.sink i]
    rw [hset, ncard_image_of_injective _ fun a c e => (Prod.mk.inj e).1, ncard_univ]
    simp
  · exact ⟨end_eq_of_halfEdge_proj h.bounds hy, tangentBundle_ext hy rfl⟩

/-- Two edges into the sink that arrive from different directions form a `2`-web. -/
theorem isWebParam_halfEdges {lo : ℝ} {g k : Fin 2 → ℝ → ℝ} (h : IsSinkPair lo g k) :
    IsWebParam 2
      (Fin.elim0 : Fin 0 → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))
      fun i => halfEdge lo (g i) (k i) := by
  refine isWebParam_iff_isLooseWebParam.2 ⟨isLooseWebParam_halfEdges h.toIsLooseSinkPair, ?_⟩
  rintro ⟨i, b⟩ hx ⟨j, b'⟩ hy hne a r - e
  rw [endFrame_halfEdge_mem_interior h.bounds.1] at hx
  obtain rfl : b' = b := end_eq_of_halfEdge_proj h.bounds hy
  have hT : endTime b' ∈ Icc (0 : ℝ) 1 := by cases b' <;> simp [endTime]
  have hij : i ≠ j := fun e => hne (by rw [e])
  have e' : (6 - lo) • graphVelocity (g j) (k j) (affineTime lo 6 (endTime b')) =
      a • ((6 - lo) • graphVelocity (g i) (k i) (affineTime lo 6 (endTime b'))) +
        r • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) :=
    (curveVelocity_halfEdge h.bounds (h.smooth j).1 (h.smooth j).2 hT).symm.trans (e.trans
      (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 2) × ℝ => a • x + r • y)
        (curveVelocity_halfEdge h.bounds (h.smooth i).1 (h.smooth i).2 hT) rfl))
  have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1 0) e'
  have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1 1) e'
  simp [graphVelocity] at e0 e1
  have hne6 : (6 - lo) ≠ 0 := by linarith [h.bounds.2]
  have ha : a = 1 := mul_right_cancel₀ hne6 (by linarith)
  subst ha
  rw [one_mul] at e1
  have e2 := mul_left_cancel₀ hne6 e1
  have hb : deriv (g 0) (affineTime lo 6 (endTime b')) ≠
      deriv (g 1) (affineTime lo 6 (endTime b')) := by
    cases b'
    · simpa [affineTime, endTime] using h.leave (by simpa using hx)
    · simpa [affineTime, endTime] using h.arrive
  match i, j, hij with
  | 0, 0, h => exact h rfl
  | 1, 1, h => exact h rfl
  | 0, 1, _ => exact hb e2.symm
  | 1, 0, _ => exact hb e2

/-- The web of two edges into the sink, with the states `s` at their tails. -/
def halfWeb {lo : ℝ} {g k : Fin 2 → ℝ → ℝ} (h : IsSinkPair lo g k) (s : Fin 2 → Fin 2) :
    FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) 2 where
  frames := webFrames (Fin.elim0 : Fin 0 → _) fun i => halfEdge lo (g i) (k i)
  vertices := webVertices fun i => halfEdge lo (g i) (k i)
  states := webStates (fun i => halfEdge lo (g i) (k i)) fun i _ => s i
  exists_param := ⟨_, _, _, _, _, isWebParam_halfEdges h, rfl, rfl, rfl⟩

/-- The framed points of two edges over `[lo, 6]`. -/
def sinkFrames (lo : ℝ) (g k : Fin 2 → ℝ → ℝ) :
    Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) :=
  {x | ∃ i, ∃ t ∈ Icc lo 6, ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ x = graphPair (g i) (k i) t a b c}

/-- The framed points of such a web. -/
theorem frames_halfWeb {lo : ℝ} {g k : Fin 2 → ℝ → ℝ} (h : IsSinkPair lo g k) (s : Fin 2 → Fin 2) :
    (halfWeb h s).frames = sinkFrames lo g k := by
  show (⋃ i : Fin 0, _) ∪ (⋃ i : Fin 2, framedPoints (halfEdge lo (g i) (k i)) (Icc 0 1)) = _
  rw [iUnion_of_empty, empty_union]
  ext x
  have key : ∀ i, framedPoints (halfEdge lo (g i) (k i)) (Icc 0 1) =
      framedPoints (halfCurve (fun t => t) (g i) (k i)) (Icc lo 6) := fun i =>
    framedPoints_comp_affine h.bounds.2 subset_rfl fun t ht =>
      (contMDiffOn_halfCurve contDiffOn_id (h.smooth i).1.contDiffOn (h.smooth i).2.contDiffOn
        (fun u hu => h.bounds.1.trans hu.1) t ht).mdifferentiableWithinAt (by simp)
  simp only [mem_iUnion, key, sinkFrames, mem_ofPred_eq,
    fun i => mem_framedPoints_halfGraph (h.smooth i).1 (h.smooth i).2 (uniqueDiffOn_Icc h.bounds.2)
      (fun u hu => h.bounds.1.trans hu.1)]

/-! ### The three pictures -/

/-- A strand from the line `y = a` to `y = b` that closes up at `6`. -/
def sunkStrand (a b t : ℝ) : ℝ :=
  (a + (b - a) * smoothTransition (t - 1)) * fan (6 - t)

/-- The second coordinates of two strands from `∓ 1/2` to `± b`. -/
def wallPairY (b : ℝ) : Fin 2 → ℝ → ℝ :=
  ![sunkStrand (-1 / 2) b, sunkStrand (1 / 2) (-b)]

/-- The heights `∓ 1/2` at the wall. -/
def wallPairZ : Fin 2 → ℝ → ℝ :=
  ![fun t => -1 / 2 * smoothTransition (5 / 2 - t), fun t => 1 / 2 * smoothTransition (5 / 2 - t)]

/-- The second coordinates of two edges out of a source at `1`. -/
def sourceY : Fin 2 → ℝ → ℝ :=
  ![fun t => -1 / 2 * fan (t - 1) * fan (6 - t), fun t => 1 / 2 * fan (t - 1) * fan (6 - t)]

/-- A sunk strand is smooth. -/
theorem contDiff_sunkStrand (a b : ℝ) : ContDiff ℝ ∞ (sunkStrand a b) :=
  (contDiff_const.add (contDiff_const.mul (smoothTransition.contDiff.comp
    (contDiff_id.sub contDiff_const)))).mul (contDiff_fan'.comp (contDiff_const.sub contDiff_id))

/-- The derivative of a product with `fan (6 - t)` at `6`. -/
theorem deriv_mul_fan_six {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    deriv (fun t => F t * fan (6 - t)) 6 = -F 6 := by
  have h2 : HasDerivAt (fun t => fan (6 - t)) (-1) 6 :=
    HasDerivAt.comp_const_sub 6 6 (by simpa using hasDerivAt_fan_zero')
  rw [((hF.differentiable (by simp) 6).hasDerivAt.fun_mul h2).deriv]
  simp [fan_zero']

/-- Two strands at the wall, parallel (`b = -1/2`) or crossing (`b = 1/2`). -/
theorem isSinkPair_wall {b : ℝ} (hb : b = -1 / 2 ∨ b = 1 / 2) :
    IsSinkPair 0 (wallPairY b) wallPairZ := by
  refine ⟨⟨⟨le_rfl, by norm_num⟩, fun i => ?_, fun i => ?_, fun t ht => ?_, Or.inl ⟨rfl, ?_⟩⟩, ?_,
    fun h => absurd h (lt_irrefl 0)⟩
  · have hz : ∀ c : ℝ, ContDiff ℝ ∞ fun t : ℝ => c * smoothTransition (5 / 2 - t) := fun c =>
      contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
    fin_cases i <;> exact ⟨contDiff_sunkStrand _ _, hz _⟩
  · fin_cases i <;> simp [wallPairY, wallPairZ, sunkStrand, fan_zero',
      smoothTransition.zero_of_nonpos (x := (5 / 2 - 6 : ℝ)) (by norm_num)]
  · by_cases h : t < 5 / 2
    · refine Or.inr fun e => ?_
      have := smoothTransition.pos_of_pos (x := 5 / 2 - t) (by linarith)
      simp only [wallPairZ, Matrix.cons_val_zero, Matrix.cons_val_one] at e
      linarith
    · refine Or.inl fun e => ?_
      have h1 : smoothTransition (t - 1) = 1 := smoothTransition.one_of_one_le (by linarith)
      simp only [wallPairY, sunkStrand, Matrix.cons_val_zero, Matrix.cons_val_one, h1] at e
      have := mul_right_cancel₀ (fan_pos' (by linarith [ht.2] : 0 < 6 - t)).ne' e
      rcases hb with rfl | rfl <;> linarith
  · simp [wallPairZ, smoothTransition.one_of_one_le (x := (5 / 2 : ℝ)) (by norm_num)]
    norm_num
  · have hc : ∀ a c : ℝ, deriv (sunkStrand a c) 6 = -c := fun a c => by
      rw [show sunkStrand a c = fun t => (a + (c - a) * smoothTransition (t - 1)) * fan (6 - t)
        from rfl, deriv_mul_fan_six (F := fun t => a + (c - a) * smoothTransition (t - 1))
          (contDiff_const.add (contDiff_const.mul
            (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))))]
      norm_num [smoothTransition.one_of_one_le]
    simp only [wallPairY, Matrix.cons_val_zero, Matrix.cons_val_one, hc]
    rcases hb with rfl | rfl <;> norm_num

/-- Two edges out of a source at `1`. -/
theorem isSinkPair_source : IsSinkPair 1 sourceY fun _ _ => 0 := by
  have hF : ∀ c : ℝ, ContDiff ℝ ∞ fun t : ℝ => c * fan (t - 1) := fun c =>
    contDiff_const.mul (contDiff_fan'.comp (contDiff_id.sub contDiff_const))
  refine ⟨⟨⟨zero_le_one, by norm_num⟩, fun i => ⟨?_, contDiff_const⟩, fun i => ⟨?_, rfl⟩,
    fun t ht => ?_, Or.inr ⟨one_pos, fun i => ⟨?_, rfl⟩⟩⟩, ?_, fun _ => ?_⟩
  · fin_cases i <;> exact (hF _).mul (contDiff_fan'.comp (contDiff_const.sub contDiff_id))
  · fin_cases i <;> simp [sourceY, fan_zero']
  · refine Or.inl fun e => ?_
    have h1 := fan_pos' (by linarith [ht.1] : 0 < t - 1)
    have h2 := fan_pos' (by linarith [ht.2] : 0 < 6 - t)
    simp only [sourceY, Matrix.cons_val_zero, Matrix.cons_val_one] at e
    nlinarith [mul_pos h1 h2]
  · fin_cases i <;> simp [sourceY, fan_zero']
  · simp only [sourceY, Matrix.cons_val_zero, Matrix.cons_val_one, deriv_mul_fan_six (hF _)]
    norm_num [fan_eq_one]
  · have hd : ∀ c : ℝ, deriv (fun t => c * fan (t - 1) * fan (6 - t)) 1 = c := fun c => by
      have h1 : HasDerivAt (fun t => fan (t - 1)) 1 1 :=
        HasDerivAt.comp_sub_const 1 1 (by simpa using hasDerivAt_fan_zero')
      have h2 : DifferentiableAt ℝ (fun t : ℝ => fan (6 - t)) 1 :=
        ((contDiff_fan'.comp (contDiff_const.sub contDiff_id)).differentiable (by simp)) 1
      rw [((h1.const_mul c).fun_mul h2.hasDerivAt).deriv]
      norm_num [fan_zero', fan_eq_one]
    simp only [sourceY, Matrix.cons_val_zero, Matrix.cons_val_one, hd]
    norm_num

/-- Beyond `t = 5/2` a wall pair runs on the lines `± b` and a source pair on `∓ 1/2`. -/
theorem sinkPair_far {t : ℝ} (ht : 5 / 2 ≤ t) (b : ℝ) :
    wallPairY b 0 t = b * fan (6 - t) ∧ wallPairY b 1 t = -b * fan (6 - t) ∧
      sourceY 0 t = -1 / 2 * fan (6 - t) ∧ sourceY 1 t = 1 / 2 * fan (6 - t) ∧
      ∀ i, wallPairZ i t = 0 := by
  have h1 : smoothTransition (t - 1) = 1 := smoothTransition.one_of_one_le (by linarith)
  have h2 : fan (t - 1) = 1 := fan_eq_one (by linarith)
  have h3 : smoothTransition (5 / 2 - t) = 0 := smoothTransition.zero_of_nonpos (by linarith)
  refine ⟨?_, ?_, ?_, ?_, fun i => ?_⟩
  · simp [wallPairY, sunkStrand, h1]
  · simp [wallPairY, sunkStrand, h1]
  · simp [sourceY, h2]
  · simp [sourceY, h2]
  · fin_cases i <;> simp [wallPairZ, h3]

/-- Inside the standard half-ball a pair of edges is its picture, given by functions that agree
with its coordinates before `5`. -/
theorem sinkFrames_inter {lo : ℝ} {g k G K : Fin 2 → ℝ → ℝ} (hlo : 0 ≤ lo)
    (hG : ∀ i, ContDiff ℝ ∞ (G i) ∧ ContDiff ℝ ∞ (K i))
    (heq : ∀ i, ∀ t < 5, g i t = G i t ∧ k i t = K i t) :
    sinkFrames lo g k ∩ pairsOver standardHalfBall =
      (⋃ i, framedPoints (halfCurve (fun t => t) (G i) (K i)) (Ici lo)) ∩
        pairsOver standardHalfBall := by
  have key : ∀ i {t : ℝ}, t ≤ 3 → ∀ a b c, graphPair (g i) (k i) t a b c =
      graphPair (G i) (K i) t a b c := fun i t ht a b c => by
    have hn : ∀ᶠ u in 𝓝 t, u < 5 := eventually_lt_nhds (by linarith)
    exact graphPair_congr (hn.mono fun u hu => (heq i u hu).1)
      (hn.mono fun u hu => (heq i u hu).2) a b c
  have hball : ∀ {F F' : ℝ → ℝ} {t a b c : ℝ}, 0 ≤ t →
      graphPair F F' t a b c ∈ pairsOver standardHalfBall → t ≤ 3 := by
    intro F F' t a b c ht h
    have h0 := h.1 0
    rw [graphPair, coe_halfPoint ht] at h0
    simpa [abs_of_nonneg ht] using h0
  ext x
  simp only [mem_inter_iff, mem_iUnion,
    fun i => mem_framedPoints_halfGraph (hG i).1 (hG i).2 (uniqueDiffOn_Ici lo)
      (fun u (hu : u ∈ Ici lo) => hlo.trans hu)]
  constructor
  · rintro ⟨⟨i, t, ht, a, b, c, ha, hb, rfl⟩, hB⟩
    exact ⟨⟨i, t, ht.1, a, b, c, ha, hb, key i (hball (hlo.trans ht.1) hB) a b c⟩, hB⟩
  · rintro ⟨⟨i, t, ht, a, b, c, ha, hb, rfl⟩, hB⟩
    have h3 := hball (hlo.trans ht) hB
    exact ⟨⟨i, t, ⟨ht, by linarith⟩, a, b, c, ha, hb, (key i h3 a b c).symm⟩, hB⟩

/-- Outside the standard half-ball a pair of edges consists of the two lines `∓ 1/2`. -/
theorem sinkFrames_sdiff_subset {lo lo' : ℝ} {g k g' k' : Fin 2 → ℝ → ℝ} (hlo : 0 ≤ lo)
    (hlo' : lo' ≤ 5 / 2)
    (hsmall : ∀ i, ∀ t ∈ Icc lo (5 / 2), |g i t| ≤ 3 ∧ |k i t| ≤ 3) (σ : Fin 2 → Fin 2)
    (hfar : ∀ i, ∀ t, 5 / 2 ≤ t → g i t = g' (σ i) t ∧ k i t = k' (σ i) t) :
    sinkFrames lo g k \ pairsOver standardHalfBall ⊆
      sinkFrames lo' g' k' \ pairsOver standardHalfBall := by
  rintro x ⟨⟨i, t, ht, a, b, c, ha, hb, rfl⟩, hB⟩
  have ht' : 5 / 2 < t := by
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨h1, h2⟩ := hsmall i t ⟨ht.1, hle⟩
    refine hB ⟨fun l => ?_, abs_le.1 h2⟩
    show |(halfPoint t (g i t)).1 l| ≤ 3
    rw [coe_halfPoint (hlo.trans ht.1)]
    fin_cases l
    · simpa [abs_of_nonneg (hlo.trans ht.1)] using hle.trans (by norm_num : (5 / 2 : ℝ) ≤ 3)
    · simpa using h1
  have hn : ∀ᶠ u in 𝓝 t, 5 / 2 ≤ u := (eventually_gt_nhds ht').mono fun u hu => hu.le
  have he := graphPair_congr (hn.mono fun u hu => (hfar i u hu).1)
    (hn.mono fun u hu => (hfar i u hu).2) a b c
  rw [he] at hB ⊢
  exact ⟨⟨σ i, t, ⟨hlo'.trans ht'.le, ht.2⟩, a, b, c, ha, hb, rfl⟩, hB⟩

/-- The coordinates of the pairs stay small up to `5/2`. -/
theorem sinkPair_small {b : ℝ} (hb : b = -1 / 2 ∨ b = 1 / 2) (i : Fin 2) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (5 / 2)) :
    |wallPairY b i t| ≤ 3 ∧ |wallPairZ i t| ≤ 3 ∧ (1 ≤ t → |sourceY i t| ≤ 3) := by
  have h1 := smoothTransition.nonneg (t - 1)
  have h2 := smoothTransition.le_one (t - 1)
  have h3 := smoothTransition.nonneg (5 / 2 - t)
  have h4 := smoothTransition.le_one (5 / 2 - t)
  have hf : fan (6 - t) = 1 := fan_eq_one (by linarith [ht.2])
  refine ⟨?_, ?_, fun h => ?_⟩
  · rcases hb with rfl | rfl <;> fin_cases i <;>
      simp [wallPairY, sunkStrand, hf, abs_le] <;> constructor <;> nlinarith
  · rw [abs_le]
    fin_cases i <;> simp [wallPairZ] <;> constructor <;> linarith
  · have h5 : 0 ≤ fan (t - 1) ∧ fan (t - 1) ≤ 1 := by
      rcases eq_or_lt_of_le h with rfl | h
      · simp [fan_zero']
      · refine ⟨(fan_pos' (by linarith)).le, ?_⟩
        simp only [fan]
        by_cases h6 : t - 1 ≤ 1
        · nlinarith [mul_nonneg (sub_nonneg.2 h6) (smoothTransition.nonneg (1 - (t - 1)))]
        · rw [smoothTransition.zero_of_nonpos (by linarith)]
          linarith
    rw [abs_le]
    fin_cases i <;> simp [sourceY, hf] <;> constructor <;> linarith

/-- A web of parallel strands from the wall into the sink. -/
def sunkParallel (s : Fin 2 → Fin 2) : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) 2 :=
  halfWeb (isSinkPair_wall (b := -1 / 2) (Or.inl rfl)) s

/-- A web of crossing strands from the wall into the sink, the higher end passing over. -/
def sunkCrossing (s : Fin 2 → Fin 2) : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) 2 :=
  halfWeb (isSinkPair_wall (b := 1 / 2) (Or.inr rfl)) s

/-- A web of two edges from a source at `1` into the sink. -/
def sunkVertex : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) 2 :=
  halfWeb isSinkPair_source 0

/-- The three webs inside the standard half-ball. -/
theorem sunk_frames_inter (s : Fin 2 → Fin 2) :
    (sunkParallel s).frames ∩ pairsOver standardHalfBall =
        twoAtWall true true ∩ pairsOver standardHalfBall ∧
      (sunkParallel s).frames ∩ pairsOver standardHalfBall =
        wallStrands 2 true ∩ pairsOver standardHalfBall ∧
      (sunkCrossing s).frames ∩ pairsOver standardHalfBall =
        crossingAtWall true ∩ pairsOver standardHalfBall ∧
      sunkVertex.frames ∩ pairsOver standardHalfBall =
        vertexNearWall 2 true ∩ pairsOver standardHalfBall := by
  have hs : ∀ a b h : ℝ, wallStrand a b h = framedPoints (halfCurve (fun t => t)
      (fun t => a + (b - a) * smoothTransition (t - 1))
      (fun t => h * smoothTransition (5 / 2 - t))) (Ici 0) := fun _ _ _ => rfl
  have hsm : ∀ a b h : ℝ, ContDiff ℝ ∞ (fun t => a + (b - a) * smoothTransition (t - 1)) ∧
      ContDiff ℝ ∞ fun t => h * smoothTransition (5 / 2 - t) := fun a b h =>
    ⟨contDiff_const.add (contDiff_const.mul (smoothTransition.contDiff.comp
      (contDiff_id.sub contDiff_const))),
    contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))⟩
  have key : ∀ {b : ℝ} (hb : IsSinkPair 0 (wallPairY b) wallPairZ),
      (halfWeb hb s).frames ∩ pairsOver standardHalfBall =
        (wallStrand (-1 / 2) b (-1 / 2) ∪ wallStrand (1 / 2) (-b) (1 / 2)) ∩
          pairsOver standardHalfBall := fun {b} hb => by
    rw [frames_halfWeb, sinkFrames_inter (lo := 0)
      (G := ![fun t => -1 / 2 + (b - -1 / 2) * smoothTransition (t - 1),
        fun t => 1 / 2 + (-b - 1 / 2) * smoothTransition (t - 1)]) (K := wallPairZ) le_rfl
      (fun i => by fin_cases i <;> exact hsm _ _ _) fun i t ht => ⟨?_, rfl⟩]
    · congr 1
      ext x
      simp [Fin.exists_fin_two, hs, wallPairZ]
    · have hf : fan (6 - t) = 1 := fan_eq_one (by linarith)
      fin_cases i <;> simp [wallPairY, sunkStrand, hf]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sunkParallel, key]
    norm_num [twoAtWall, oriented]
  · rw [sunkParallel, key]
    congr 1
    ext x
    simp [wallStrands, oriented, Fin.exists_fin_two, strandPos]
    norm_num
  · rw [sunkCrossing, key]
    rw [union_comm]
    norm_num [crossingAtWall, oriented]
  · rw [sunkVertex, frames_halfWeb, sinkFrames_inter
      (G := ![fun t => -1 / 2 * fan (t - 1), fun t => 1 / 2 * fan (t - 1)]) (K := fun _ _ => 0)
      zero_le_one
      (fun i => ⟨by
        fin_cases i <;>
          exact contDiff_const.mul (contDiff_fan'.comp (contDiff_id.sub contDiff_const)),
        contDiff_const⟩) fun i t ht => ⟨?_, rfl⟩]
    · congr 1
      ext x
      simp [vertexNearWall, oriented, Fin.exists_fin_two, strandPos]
      norm_num
    · have hf : fan (6 - t) = 1 := fan_eq_one (by linarith)
      fin_cases i <;> simp [sourceY, hf]

/-- The three webs agree outside the standard half-ball. -/
theorem sunk_frames_sdiff (s s' : Fin 2 → Fin 2) :
    (sunkCrossing s).frames \ pairsOver standardHalfBall =
        (sunkParallel s').frames \ pairsOver standardHalfBall ∧
      sunkVertex.frames \ pairsOver standardHalfBall =
        (sunkParallel s').frames \ pairsOver standardHalfBall := by
  have hp : ∀ {b : ℝ}, (b = -1 / 2 ∨ b = 1 / 2) → ∀ i, ∀ t ∈ Icc (0 : ℝ) (5 / 2),
      |wallPairY b i t| ≤ 3 ∧ |wallPairZ i t| ≤ 3 :=
    fun hb i t ht => ⟨(sinkPair_small hb i ht).1, (sinkPair_small hb i ht).2.1⟩
  have hsw : ∀ {b : ℝ}, (b = -1 / 2 ∨ b = 1 / 2) → ∀ t, 5 / 2 ≤ t →
      (∀ i : Fin 2, wallPairY b i t = wallPairY (-b) (1 - i) t ∧
        wallPairZ i t = wallPairZ (1 - i) t) := fun {b} _ t ht i => by
    obtain ⟨a0, a1, -, -, az⟩ := sinkPair_far ht b
    obtain ⟨b0, b1, -, -, -⟩ := sinkPair_far ht (-b)
    refine ⟨?_, by rw [az, az]⟩
    fin_cases i <;> simp [a0, a1, b0, b1]
  have hv : ∀ t, 5 / 2 ≤ t → ∀ i : Fin 2,
      sourceY i t = wallPairY (-1 / 2) i t ∧ (0 : ℝ) = wallPairZ i t := fun t ht i => by
    obtain ⟨a0, a1, c0, c1, az⟩ := sinkPair_far ht (-1 / 2)
    refine ⟨?_, (az i).symm⟩
    fin_cases i <;> simp [a0, a1, c0, c1] <;> ring
  refine ⟨?_, ?_⟩
  · rw [sunkCrossing, sunkParallel, frames_halfWeb, frames_halfWeb]
    refine subset_antisymm (sinkFrames_sdiff_subset le_rfl (by norm_num) (hp (Or.inr rfl))
      (fun i => 1 - i) fun i t ht => ?_) (sinkFrames_sdiff_subset le_rfl (by norm_num)
      (hp (Or.inl rfl)) (fun i => 1 - i) fun i t ht => ?_)
    · have h := hsw (b := 1 / 2) (Or.inr rfl) t ht i
      rwa [show -(1 / 2 : ℝ) = -1 / 2 by norm_num] at h
    · have h := hsw (b := -1 / 2) (Or.inl rfl) t ht i
      rwa [show -(-1 / 2 : ℝ) = 1 / 2 by norm_num] at h
  · rw [sunkVertex, sunkParallel, frames_halfWeb, frames_halfWeb]
    refine subset_antisymm (sinkFrames_sdiff_subset zero_le_one (by norm_num) (fun i t ht =>
      ⟨(sinkPair_small (b := -1 / 2) (Or.inl rfl) i ⟨zero_le_one.trans ht.1, ht.2⟩).2.2 ht.1,
        by norm_num⟩) id fun i t ht => hv t ht i)
      (sinkFrames_sdiff_subset le_rfl (by norm_num) (hp (Or.inl rfl)) id
        fun i t ht => ⟨(hv t ht i).1.symm, (hv t ht i).2.symm⟩)

/-- The vertices and the end points of the three webs. -/
theorem sunk_vertices_states (s : Fin 2 → Fin 2) :
    (sunkParallel s).vertices = {(halfPoint 6 0, 0)} ∧
      (sunkCrossing s).vertices = {(halfPoint 6 0, 0)} ∧
      sunkVertex.vertices = {(halfPoint 1 0, 0), (halfPoint 6 0, 0)} ∧
      (sunkParallel s).states = wallStates s ∧ (sunkCrossing s).states = wallStates s ∧
      sunkVertex.states = fun _ => ∅ := by
  have hz : smoothTransition (5 / 2) = 1 := smoothTransition.one_of_one_le (by norm_num)
  have h1 : smoothTransition (-1 : ℝ) = 0 := smoothTransition.zero_of_nonpos (by norm_num)
  have hb6 : (halfPoint 6 0) ∈ (𝓡∂ 2).interior (EuclideanHalfSpace 2) := by
    rw [mem_interior_halfPlane, coe_halfPoint (by norm_num)]; simp
  have main : ∀ {b : ℝ} (hb : IsSinkPair 0 (wallPairY b) wallPairZ),
      (halfWeb hb s).vertices = {(halfPoint 6 0, 0)} ∧ (halfWeb hb s).states = wallStates s := by
    intro b hb
    have ht : ∀ i : Fin 2, (endFrame (fun i => halfEdge 0 (wallPairY b i) (wallPairZ i))
        (i, false)).proj = wallPoint (strandPos 2 i) := fun i => by
      rw [endFrame_halfEdge]
      fin_cases i <;>
        simp [wallPairY, wallPairZ, sunkStrand, wallPoint, strandPos, hz, h1, fan_eq_one] <;>
        norm_num
    have hh : ∀ i : Fin 2, (endFrame (fun i => halfEdge 0 (wallPairY b i) (wallPairZ i))
        (i, true)).proj = (halfPoint 6 0, 0) := fun i => by
      rw [endFrame_halfEdge]
      simp [hb.sink i]
    have hwall : ∀ i : Fin 2, (wallPoint (strandPos 2 i)).1 ∈
        (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := fun i => by
      rw [mem_boundary_halfPlane, wallPoint, coe_halfPoint le_rfl]; simp
    constructor
    · ext p
      constructor
      · rintro ⟨hp, ⟨i, e⟩, rfl⟩
        cases e
        · rw [ht, ← compl_compl ((𝓡∂ 2).interior (EuclideanHalfSpace 2)),
            ModelWithCorners.compl_interior] at hp
          exact absurd (hwall i) hp
        · exact hh i
      · rintro rfl
        exact ⟨hb6, (0, true), hh 0⟩
    · funext k
      ext p
      constructor
      · rintro ⟨hp, ⟨i, e⟩, rfl, hk⟩
        cases e
        · exact ⟨i, hk, ht i⟩
        · rw [hh, ← ModelWithCorners.compl_interior] at hp
          exact absurd hb6 hp
      · rintro ⟨i, hk, rfl⟩
        exact ⟨hwall i, (i, false), ht i, hk⟩
  obtain ⟨v1, s1⟩ := main (isSinkPair_wall (b := -1 / 2) (Or.inl rfl))
  obtain ⟨v2, s2⟩ := main (isSinkPair_wall (b := 1 / 2) (Or.inr rfl))
  have he : ∀ (i : Fin 2) (e : Bool), (endFrame (fun i => halfEdge 1 (sourceY i) fun _ => 0)
      (i, e)).proj = (halfPoint (bif e then 6 else 1) 0, 0) := fun i e => by
    rw [endFrame_halfEdge (g := sourceY) (k := fun _ _ => 0)]
    fin_cases i <;> cases e <;> simp [sourceY, fan_zero']
  have hint : ∀ e : Bool, halfPoint (bif e then 6 else 1) 0 ∈
      (𝓡∂ 2).interior (EuclideanHalfSpace 2) := fun e => by
    cases e <;> rw [mem_interior_halfPlane, coe_halfPoint (by norm_num)] <;> simp
  refine ⟨v1, v2, ?_, s1, s2, ?_⟩
  · ext p
    constructor
    · rintro ⟨-, ⟨i, e⟩, rfl⟩
      rw [he]
      cases e <;> simp
    · rintro (rfl | rfl)
      · exact ⟨hint false, (0, false), he 0 false⟩
      · exact ⟨hint true, (0, true), he 0 true⟩
  · funext k
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro p ⟨hp, ⟨i, e⟩, rfl, -⟩
    rw [he, ← ModelWithCorners.compl_interior] at hp
    exact hp (hint e)

end Skein.WebPicture

end
