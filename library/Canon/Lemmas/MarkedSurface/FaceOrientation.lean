/-
The triangles of a triangulated oriented surface are all oriented alike.
-/
import Canon.Lemmas.FareySet.PositiveFaces
import Canon.Lemmas.Surface.IdealRealization.CornerPush
import Canon.Lemmas.Surface.IdealVertex

/-!
# The triangles of a surface are oriented alike

The sides of the triangles of an ideal triangulation are glued with their directions opposed.  So
two triangles along a side are both positively oriented or both not: a small triangle laid over the
middle of the side is compared with both.  On a connected surface all triangles are positively
oriented for the given orientation or all for the opposite one.

## Main results

* `MarkedSurface.isPositiveFaceMap_or_neg`: a triangle is positively oriented for one of the two
  orientations.
* `MarkedSurface.isPositiveFaceMap_of_glued`, `MarkedSurface.isPositiveFaceMap_of_side_eq`: two
  triangles along a side.
* `MarkedSurface.not_isPositiveFaceMap_of_swap`: a triangle and its mirror image.
* `MarkedSurface.forall_isPositiveFaceMap_or_neg`: all triangles of a connected surface.
-/

open Set Filter Surface Topology
open scoped Manifold

noncomputable section

namespace MarkedSurface

/-! ### Small triangles -/

/-- The barycentric coordinates of a small triangle: those of the big triangle, numbered anew from
the vertex `k`, stretched by `s` and moved to the middle of the side `k`. -/
def smallCoords (k : Fin 3) (s : ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ := fun i =>
  s * z (i - k) + ![1 / 2 - s / 4, 1 / 2 - s / 4, -(s / 2)] (i - k)

/-- The small triangle in the complex plane. -/
def smallPlane (k : Fin 3) (s : ℝ) (w : ℂ) : ℂ :=
  ⟨smallCoords k s ![1 - w.re - w.im, w.re, w.im] 1,
    smallCoords k s ![1 - w.re - w.im, w.re, w.im] 2⟩

/-- The small triangle is parametrised by an affine map with positive determinant. -/
theorem exists_hasFDerivAt_smallPlane (k : Fin 3) {s : ℝ} (hs : s ≠ 0) :
    ∃ L : ℂ →L[ℝ] ℂ, 0 < L.det ∧ ∀ w, HasFDerivAt (smallPlane k s) L w := by
  have key : ∀ a b d : ℂ, (∀ w, smallPlane k s w = w.re • a + w.im • b + d) →
      0 < a.re * b.im - b.re * a.im →
      ∃ L : ℂ →L[ℝ] ℂ, 0 < L.det ∧ ∀ w, HasFDerivAt (smallPlane k s) L w := by
    intro a b d h hd
    refine ⟨Complex.reCLM.smulRight a + Complex.imCLM.smulRight b, ?_, fun w => ?_⟩
    · rw [Complex.det_continuousLinearMap]
      simpa using hd
    · rw [show smallPlane k s = fun w => (Complex.reCLM.smulRight a + Complex.imCLM.smulRight b :
        ℂ →L[ℝ] ℂ) w + d from funext fun w => by rw [h]; rfl]
      exact (ContinuousLinearMap.hasFDerivAt _).add_const d
  have hs2 := mul_self_pos.2 hs
  fin_cases k
  · refine key ⟨s, 0⟩ ⟨0, s⟩ ⟨1 / 2 - s / 4, -(s / 2)⟩ (fun w => ?_) (by simpa using hs2)
    refine Complex.ext ?_ ?_ <;> simp [smallPlane, smallCoords] <;> ring
  · refine key ⟨-s, s⟩ ⟨-s, 0⟩ ⟨s + (1 / 2 - s / 4), 1 / 2 - s / 4⟩ (fun w => ?_)
      (by simpa using hs2)
    refine Complex.ext ?_ ?_ <;> simp [smallPlane, smallCoords] <;> ring
  · refine key ⟨0, -s⟩ ⟨s, -s⟩ ⟨-(s / 2), s + (1 / 2 - s / 4)⟩ (fun w => ?_) (by simpa using hs2)
    refine Complex.ext ?_ ?_ <;> simp [smallPlane, smallCoords] <;> ring

/-- The coordinates of the small triangle, from the vertex `k` on. -/
theorem smallCoords_self (k : Fin 3) (s : ℝ) (z : Fin 3 → ℝ) :
    smallCoords k s z k = s * z 0 + (1 / 2 - s / 4) := by
  simp [smallCoords]

theorem smallCoords_add_one (k : Fin 3) (s : ℝ) (z : Fin 3 → ℝ) :
    smallCoords k s z (k + 1) = s * z 1 + (1 / 2 - s / 4) := by
  simp [smallCoords]

theorem smallCoords_add_two (k : Fin 3) (s : ℝ) (z : Fin 3 → ℝ) :
    smallCoords k s z (k + 2) = s * (z 2 - 1 / 2) := by
  simp [smallCoords]
  ring

/-- The point of the ideal triangle with the coordinates of the small triangle. -/
def smallPoint (k : Fin 3) (s : ℝ) (z : idealTriangle) : idealTriangle :=
  open Classical in if h : smallCoords k s z ∈ idealTriangle then ⟨_, h⟩ else
    IdealRealization.centre

variable {k l : Fin 3} {s : ℝ} {z : idealTriangle}

/-- One half of the small triangle lies in the ideal triangle, with the part of the line through the
side `k` on the side. -/
theorem smallCoords_mem (k : Fin 3) (hs : s = 1 / 4 ∨ s = -(1 / 4))
    (hz : 0 ≤ s * ((z : Fin 3 → ℝ) 2 - 1 / 2)) :
    smallCoords k s z ∈ idealTriangle ∧
      0 < smallCoords k s z k ∧ 0 < smallCoords k s z (k + 1) := by
  obtain ⟨h0, hsum, -⟩ := mem_idealTriangle_iff.1 z.2
  have h0' := h0 0
  have h1' := h0 1
  have h2' := h0 2
  rw [IdealRealization.mem_idealTriangle_iff_cyclic k, smallCoords_self, smallCoords_add_one,
    smallCoords_add_two]
  rcases hs with rfl | rfl <;>
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The coordinates of the point. -/
theorem coe_smallPoint (k : Fin 3) (hs : s = 1 / 4 ∨ s = -(1 / 4))
    (hz : 0 ≤ s * ((z : Fin 3 → ℝ) 2 - 1 / 2)) :
    (smallPoint k s z : Fin 3 → ℝ) = smallCoords k s z := by
  rw [smallPoint, dif_pos (smallCoords_mem k hs hz).1]

/-- The half of the small triangle is mapped continuously. -/
theorem continuousOn_smallPoint (k : Fin 3) (hs : s = 1 / 4 ∨ s = -(1 / 4)) :
    ContinuousOn (smallPoint k s) {z | 0 ≤ s * ((z : Fin 3 → ℝ) 2 - 1 / 2)} := by
  rw [IsInducing.subtypeVal.continuousOn_iff]
  refine ContinuousOn.congr (f := fun z : idealTriangle => smallCoords k s z) ?_
    fun z hz => coe_smallPoint k hs hz
  refine (continuous_pi fun i => ?_).continuousOn
  have h : Continuous fun z : idealTriangle => (z : Fin 3 → ℝ) (i - k) :=
    (continuous_apply (i - k)).comp continuous_subtype_val
  exact (continuous_const.mul h).add continuous_const

/-- Different points of the half of the small triangle are mapped to different points. -/
theorem injOn_smallPoint (k : Fin 3) (hs : s = 1 / 4 ∨ s = -(1 / 4)) :
    InjOn (smallPoint k s) {z | 0 ≤ s * ((z : Fin 3 → ℝ) 2 - 1 / 2)} := by
  intro z hz w hw h
  have h' := congrArg (Subtype.val : idealTriangle → Fin 3 → ℝ) h
  rw [coe_smallPoint k hs hz, coe_smallPoint k hs hw] at h'
  have h0 := congrFun h' k
  have h1 := congrFun h' (k + 1)
  have h2 := congrFun h' (k + 2)
  rw [smallCoords_self, smallCoords_self] at h0
  rw [smallCoords_add_one, smallCoords_add_one] at h1
  rw [smallCoords_add_two, smallCoords_add_two] at h2
  refine Subtype.ext (funext fun i => ?_)
  rcases hs with rfl | rfl <;> fin_cases i <;> simp <;> linarith

/-- In the complex plane the small triangle is `MarkedSurface.smallPlane`. -/
theorem smallPlane_mem (k : Fin 3) (hs : s = 1 / 4 ∨ s = -(1 / 4)) {w : ℂ}
    (hw : w ∈ openComplexTriangle) (hz : 0 < s * (w.im - 1 / 2)) :
    smallPlane k s w ∈ openComplexTriangle ∧
      complexTriangle (smallPlane k s w) = smallPoint k s (complexTriangle w) := by
  have hcw := coe_complexTriangle hw.1 hw.2.1.le hw.2.2
  have hz' : 0 < s * ((complexTriangle w : Fin 3 → ℝ) 2 - 1 / 2) := by
    rw [hcw]
    exact hz
  obtain ⟨hm, h0, h1⟩ := smallCoords_mem k hs hz'.le
  have h2 : 0 < smallCoords k s (complexTriangle w) (k + 2) := by rwa [smallCoords_add_two]
  have hpos : ∀ i, 0 < smallCoords k s ![1 - w.re - w.im, w.re, w.im] i := by
    rw [← hcw]
    intro i
    have hi : ∀ k i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by decide
    rcases hi k i with rfl | rfl | rfl
    exacts [h0, h1, h2]
  have hsum := idealTriangle_sum_three hm
  rw [hcw] at hsum
  have hmem : smallPlane k s w ∈ openComplexTriangle :=
    ⟨hpos 1, hpos 2, by
      have := hpos 0
      simp only [smallPlane]
      linarith⟩
  refine ⟨hmem, Subtype.ext ?_⟩
  rw [coe_complexTriangle hmem.1 hmem.2.1.le hmem.2.2, coe_smallPoint k hs hz'.le, hcw]
  funext i
  fin_cases i
  · simp only [smallPlane]
    simp
    linarith
  · rfl
  · rfl

/-- One half of the small triangle lies near the side. -/
theorem nearSide_smallPoint (k : Fin 3) (hs : s = 1 / 4 ∨ s = -(1 / 4))
    (hz : 0 ≤ s * ((z : Fin 3 → ℝ) 2 - 1 / 2)) : NearSide (smallPoint k s z) k := by
  obtain ⟨h0, hsum, -⟩ := mem_idealTriangle_iff.1 z.2
  have h0' := h0 0
  have h1' := h0 1
  have h2' := h0 2
  rw [NearSide, coe_smallPoint k hs hz, smallCoords_self, smallCoords_add_one,
    smallCoords_add_two]
  rcases hs with rfl | rfl <;> constructor <;> linarith

/-! ### Positive triangles -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- A triangle that has one half of its small triangle in common with a positively oriented one is
positively oriented. -/
theorem isPositiveFaceMap_of_small {φ χ : idealTriangle → S} (hφ : IsPositiveFaceMap o φ)
    (hc : Continuous φ) (hi : InjOn (fun v => φ (complexTriangle v)) openComplexTriangle)
    (hc' : Continuous χ) (hi' : InjOn (fun v => χ (complexTriangle v)) openComplexTriangle)
    (k : Fin 3) (hs : s = 1 / 4 ∨ s = -(1 / 4))
    (h : ∀ z : idealTriangle, 0 < s * ((z : Fin 3 → ℝ) 2 - 1 / 2) → χ z = φ (smallPoint k s z)) :
    IsPositiveFaceMap o χ := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨L, hL, hd⟩ := exists_hasFDerivAt_smallPlane k hs0
  have hcont : Continuous (smallPlane k s) :=
    continuous_iff_continuousAt.2 fun w => (hd w).continuousAt
  have hcw : ∀ w ∈ openComplexTriangle, (complexTriangle w : Fin 3 → ℝ) 2 = w.im := fun w hw => by
    rw [coe_complexTriangle hw.1 hw.2.1.le hw.2.2]
    rfl
  obtain ⟨w', hw'⟩ : ∃ w', w' ∈ openComplexTriangle ∩ {w : ℂ | 0 < s * (w.im - 1 / 2)} := by
    rcases hs with rfl | rfl
    · refine ⟨⟨1 / 8, 3 / 4⟩, ⟨?_, ?_, ?_⟩, ?_⟩ <;> norm_num
    · refine ⟨⟨1 / 4, 1 / 4⟩, ⟨?_, ?_, ?_⟩, ?_⟩ <;> norm_num
  refine (isPositiveFaceMap_iff_localSign_change hφ hc hi hc' hi'
    (W := openComplexTriangle ∩ {w : ℂ | 0 < s * (w.im - 1 / 2)}) (κ := smallPlane k s)
    (isOpen_openComplexTriangle.inter (isOpen_lt continuous_const (by fun_prop))) inter_subset_left
    hcont.continuousOn (fun v hv w hw he => ?_) (fun w hw => (smallPlane_mem k hs hw.1 hw.2).1)
    (fun w hw => ?_) hw').2
    (Complex.localSign_eq_one_of_hasFDerivAt (hd w') (.of_forall fun w => hcont.continuousAt) hL)
  · have he' := congrArg complexTriangle he
    rw [(smallPlane_mem k hs hv.1 hv.2).2, (smallPlane_mem k hs hw.1 hw.2).2] at he'
    have := congrArg (Subtype.val : idealTriangle → Fin 3 → ℝ)
      (injOn_smallPoint k hs (x₁ := complexTriangle v) (x₂ := complexTriangle w)
        (by rw [mem_ofPred_eq, hcw v hv.1]; exact hv.2.le)
        (by rw [mem_ofPred_eq, hcw w hw.1]; exact hw.2.le) he')
    rw [coe_complexTriangle hv.1.1 hv.1.2.1.le hv.1.2.2,
      coe_complexTriangle hw.1.1 hw.1.2.1.le hw.1.2.2] at this
    exact Complex.ext (congrFun this 1) (congrFun this 2)
  · rw [(smallPlane_mem k hs hw.1 hw.2).2, h]
    rw [hcw w hw.1]
    exact hw.2

/-- The opposite orientation changes the sign of a triangle. -/
theorem faceSign_neg (o : Manifold.Orientation (𝓡∂ 2) S) (φ : idealTriangle → S) (w : ℂ) :
    faceSign (-o) φ w = -faceSign o φ w := by
  have hcard : Fintype.card (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := Fintype.card_fin _
  rw [faceSign, faceSign, ← neg_mul]
  congr 1
  set x := φ (complexTriangle w)
  by_cases h : o.toFun x = planeOrientation
  · rw [Manifold.Orientation.sign_of_eq h, Manifold.Orientation.sign_of_ne fun h' => ?_]
    exact Module.Ray.ne_neg_self _ (h'.symm.trans (congrArg Neg.neg h))
  · rw [Manifold.Orientation.sign_of_ne h, neg_neg, Manifold.Orientation.sign_of_eq]
    exact (congrArg Neg.neg ((_root_.Orientation.eq_or_eq_neg _ planeOrientation
      hcard).resolve_left h)).trans (neg_neg planeOrientation)

/-- The sign of a triangle is `1` or `-1`. -/
theorem faceSign_eq_one_or (φ : idealTriangle → S) (w : ℂ) :
    faceSign o φ w = 1 ∨ faceSign o φ w = -1 := by
  have hs : o.sign planeOrientation (φ (complexTriangle w)) = 1 ∨
      o.sign planeOrientation (φ (complexTriangle w)) = -1 :=
    (Classical.em _).imp Manifold.Orientation.sign_of_eq Manifold.Orientation.sign_of_ne
  rcases hs with h | h <;>
    rcases Complex.localSign_eq_one_or (faceReading φ (φ (complexTriangle w))) w with h' | h' <;>
    rw [faceSign, h, h'] <;> norm_num

/-- A triangle is positively oriented for the given orientation or for the opposite one. -/
theorem isPositiveFaceMap_or_neg (o : Manifold.Orientation (𝓡∂ 2) S) {φ : idealTriangle → S}
    (hc : Continuous φ) (hi : InjOn (fun v => φ (complexTriangle v)) openComplexTriangle) :
    IsPositiveFaceMap o φ ∨ IsPositiveFaceMap (-o) φ := by
  have hw : (⟨1 / 4, 1 / 4⟩ : ℂ) ∈ openComplexTriangle := by refine ⟨?_, ?_, ?_⟩ <;> norm_num
  rw [isPositiveFaceMap_iff_faceSign hc hi, isPositiveFaceMap_iff_faceSign hc hi]
  refine (faceSign_eq_one_or φ ⟨1 / 4, 1 / 4⟩).imp
    (fun h w hw' => (faceSign_eq o hc hi hw' hw).trans h) fun h w hw' => ?_
  rw [faceSign_neg, faceSign_eq o hc hi hw' hw, h, neg_neg]

/-- No triangle is positively oriented for both orientations. -/
theorem not_isPositiveFaceMap_neg {φ : idealTriangle → S} (hc : Continuous φ)
    (hi : InjOn (fun v => φ (complexTriangle v)) openComplexTriangle)
    (h : IsPositiveFaceMap o φ) : ¬ IsPositiveFaceMap (-o) φ := fun h' => by
  have hw : (⟨1 / 4, 1 / 4⟩ : ℂ) ∈ openComplexTriangle := by refine ⟨?_, ?_, ?_⟩ <;> norm_num
  have h1 := (isPositiveFaceMap_iff_faceSign hc hi).1 h _ hw
  have h2 := (isPositiveFaceMap_iff_faceSign hc hi).1 h' _ hw
  rw [faceSign_neg, h1] at h2
  norm_num at h2

/-- **Two triangles glued along a side**, with opposite directions, are both positively oriented or
both not.  The two triangles may be the same one. -/
theorem isPositiveFaceMap_of_glued {φ ψ : idealTriangle → S} (hφ : IsPositiveFaceMap o φ)
    (hc : Continuous φ) (hi : InjOn (fun v => φ (complexTriangle v)) openComplexTriangle)
    (hc' : Continuous ψ) (hi' : InjOn (fun v => ψ (complexTriangle v)) openComplexTriangle)
    {k l : Fin 3} (hk : InjOn φ {x | NearSide x k}) (hl : InjOn ψ {x | NearSide x l})
    (hkl : ∀ x y : idealTriangle, NearSide x k → NearSide y l → φ x = ψ y →
      (y : Fin 3 → ℝ) (l + 2) = 0)
    (hglue : ∀ x y : idealTriangle, (x : Fin 3 → ℝ) (k + 2) = 0 → (y : Fin 3 → ℝ) (l + 2) = 0 →
      (y : Fin 3 → ℝ) l = (x : Fin 3 → ℝ) (k + 1) → φ x = ψ y) :
    IsPositiveFaceMap o ψ := by
  have hs : (1 / 4 : ℝ) = 1 / 4 ∨ (1 / 4 : ℝ) = -(1 / 4) := Or.inl rfl
  have hs' : -(1 / 4 : ℝ) = 1 / 4 ∨ -(1 / 4 : ℝ) = -(1 / 4) := Or.inr rfl
  have hz : ∀ {z : idealTriangle}, 1 / 2 ≤ (z : Fin 3 → ℝ) 2 →
      0 ≤ 1 / 4 * ((z : Fin 3 → ℝ) 2 - 1 / 2) := fun h => by linarith
  have hz' : ∀ {z : idealTriangle}, (z : Fin 3 → ℝ) 2 ≤ 1 / 2 →
      0 ≤ -(1 / 4) * ((z : Fin 3 → ℝ) 2 - 1 / 2) := fun h => by linarith
  have hcoord : Continuous fun z : idealTriangle => (z : Fin 3 → ℝ) 2 :=
    (continuous_apply 2).comp continuous_subtype_val
  classical
  let χ : idealTriangle → S := fun z =>
    if 1 / 2 ≤ (z : Fin 3 → ℝ) 2 then φ (smallPoint k (1 / 4) z)
    else ψ (smallPoint l (-(1 / 4)) z)
  have hχ : Continuous χ := by
    have h1 : closure {z : idealTriangle | 1 / 2 ≤ (z : Fin 3 → ℝ) 2} ⊆
        {z | 1 / 2 ≤ (z : Fin 3 → ℝ) 2} := (isClosed_le continuous_const hcoord).closure_eq.subset
    have h2 : closure {z : idealTriangle | ¬ 1 / 2 ≤ (z : Fin 3 → ℝ) 2} ⊆
        {z | (z : Fin 3 → ℝ) 2 ≤ 1 / 2} :=
      closure_minimal (fun z hz => (not_le.1 hz).le) (isClosed_le hcoord continuous_const)
    refine continuous_if (fun z hz0 => ?_) ?_ ?_
    · have a1 := h1 (frontier_subset_closure hz0)
      have a2 := h2 (frontier_subset_closure (by rw [← frontier_compl] at hz0; exact hz0))
      have a : (z : Fin 3 → ℝ) 2 = 1 / 2 := le_antisymm a2 a1
      have hsum := idealTriangle_sum_three z.2
      refine hglue _ _ ?_ ?_ ?_
      · rw [coe_smallPoint k hs (hz a1), smallCoords_add_two, a, sub_self, mul_zero]
      · rw [coe_smallPoint l hs' (hz' a2), smallCoords_add_two, a, sub_self, mul_zero]
      · rw [coe_smallPoint k hs (hz a1), coe_smallPoint l hs' (hz' a2), smallCoords_self,
          smallCoords_add_one]
        linarith
    · exact hc.comp_continuousOn ((continuousOn_smallPoint k hs).mono fun z hz0 => hz (h1 hz0))
    · exact hc'.comp_continuousOn ((continuousOn_smallPoint l hs').mono fun z hz0 => hz' (h2 hz0))
  have hmix : ∀ z w : idealTriangle, 1 / 2 ≤ (z : Fin 3 → ℝ) 2 → ¬ 1 / 2 ≤ (w : Fin 3 → ℝ) 2 →
      φ (smallPoint k (1 / 4) z) ≠ ψ (smallPoint l (-(1 / 4)) w) := by
    intro z w h1 h2 h
    have h2' := hz' (not_le.1 h2).le
    have h0 := hkl _ _ (nearSide_smallPoint k hs (hz h1)) (nearSide_smallPoint l hs' h2') h
    rw [coe_smallPoint l hs' h2', smallCoords_add_two] at h0
    linarith
  have hinj : Function.Injective χ := by
    intro z w h
    by_cases h1 : 1 / 2 ≤ (z : Fin 3 → ℝ) 2 <;> by_cases h2 : 1 / 2 ≤ (w : Fin 3 → ℝ) 2
    · simp only [χ, if_pos h1, if_pos h2] at h
      exact injOn_smallPoint k hs (hz h1) (hz h2) (hk (nearSide_smallPoint k hs (hz h1))
        (nearSide_smallPoint k hs (hz h2)) h)
    · simp only [χ, if_pos h1, if_neg h2] at h
      exact absurd h (hmix z w h1 h2)
    · simp only [χ, if_neg h1, if_pos h2] at h
      exact absurd h.symm (hmix w z h2 h1)
    · simp only [χ, if_neg h1, if_neg h2] at h
      have h1' := hz' (not_le.1 h1).le
      have h2' := hz' (not_le.1 h2).le
      exact injOn_smallPoint l hs' h1' h2' (hl (nearSide_smallPoint l hs' h1')
        (nearSide_smallPoint l hs' h2') h)
  have hχi : InjOn (fun v => χ (complexTriangle v)) openComplexTriangle := by
    intro v hv w hw h
    have := congrArg (Subtype.val : idealTriangle → Fin 3 → ℝ) (hinj h)
    rw [coe_complexTriangle hv.1 hv.2.1.le hv.2.2,
      coe_complexTriangle hw.1 hw.2.1.le hw.2.2] at this
    exact Complex.ext (congrFun this 1) (congrFun this 2)
  have h1 := isPositiveFaceMap_of_small hφ hc hi hχ hχi k hs fun z h => if_pos (by linarith)
  refine (isPositiveFaceMap_or_neg o hc' hi').resolve_right fun hψ => ?_
  exact not_isPositiveFaceMap_neg hχ hχi h1
    (isPositiveFaceMap_of_small hψ hc' hi' hχ hχi l hs' fun z h => if_neg (by linarith))

/-- A triangle and its mirror image are not both positively oriented. -/
theorem not_isPositiveFaceMap_of_swap {φ ψ : idealTriangle → S} (hφ : IsPositiveFaceMap o φ)
    (hc : Continuous φ) (hi : InjOn (fun v => φ (complexTriangle v)) openComplexTriangle)
    (hc' : Continuous ψ) (hi' : InjOn (fun v => ψ (complexTriangle v)) openComplexTriangle)
    (h : ∀ x y : idealTriangle, (y : Fin 3 → ℝ) 0 = (x : Fin 3 → ℝ) 1 →
      (y : Fin 3 → ℝ) 1 = (x : Fin 3 → ℝ) 0 → ψ y = φ x) : ¬ IsPositiveFaceMap o ψ := by
  set L : ℂ →L[ℝ] ℂ := Complex.reCLM.smulRight (-1 : ℂ) + Complex.imCLM.smulRight ⟨-1, 1⟩
  have hκ : ∀ w : ℂ, L w + 1 = ⟨1 - w.re - w.im, w.im⟩ := fun w => by
    refine Complex.ext ?_ ?_ <;> simp [L]
    ring
  have hd : ∀ w, HasFDerivAt (fun w : ℂ => L w + 1) L w := fun w => L.hasFDerivAt.add_const 1
  have hT : MapsTo (fun w : ℂ => L w + 1) openComplexTriangle openComplexTriangle := by
    intro w hw
    beta_reduce
    rw [hκ]
    refine ⟨?_, hw.2.1, ?_⟩
    · have := hw.2.2
      simp only
      linarith
    · have := hw.1
      simp only
      linarith
  have hw' : (⟨1 / 4, 1 / 4⟩ : ℂ) ∈ openComplexTriangle := by refine ⟨?_, ?_, ?_⟩ <;> norm_num
  rw [isPositiveFaceMap_iff_localSign_change hφ hc hi hc' hi' (κ := fun w => L w + 1)
    isOpen_openComplexTriangle subset_rfl (fun w _ => (hd w).continuousAt.continuousWithinAt)
    (fun v _ w _ e => ?_) hT (fun w hw => ?_) hw',
    Complex.localSign_eq_neg_one_of_hasFDerivAt (hd _) ?_]
  · norm_num
  · rw [Complex.det_continuousLinearMap]
    simp [L]
  · beta_reduce at e
    rw [hκ, hκ, Complex.mk.injEq] at e
    exact Complex.ext (by linarith [e.1, e.2]) e.2
  · have h1 : (⟨1 - w.re - w.im, w.im⟩ : ℂ) ∈ openComplexTriangle := hκ w ▸ hT hw
    rw [hκ]
    refine (h _ _ ?_ ?_).symm <;>
      rw [coe_complexTriangle hw.1 hw.2.1.le hw.2.2, coe_complexTriangle h1.1 h1.2.1.le h1.2.2]
    · simp
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      ring

/-! ### The triangles of a surface -/

variable {P : Set S} {F E : Type*} (T : Surface.IdealTriangulation {x : S // x ∉ P} F E)

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S] in
/-- A point of a triangle off two of its sides is a point of another triangle off two of its sides
only as a point of the two remaining sides. -/
theorem faceMap_eq_faceMap {f g : F} {k l : Fin 3} {x y : idealTriangle}
    (hx : 0 < (x : Fin 3 → ℝ) k ∧ 0 < (x : Fin 3 → ℝ) (k + 1))
    (hy : 0 < (y : Fin 3 → ℝ) l ∧ 0 < (y : Fin 3 → ℝ) (l + 1)) (h : T.faceMap f x = T.faceMap g y) :
    (f = g ∧ x = y) ∨
      (f, k) ≠ (g, l) ∧ (x : Fin 3 → ℝ) (k + 2) = 0 ∧ (y : Fin 3 → ℝ) (l + 2) = 0 := by
  have key : ∀ (k a : Fin 3) (x : idealTriangle), 0 < (x : Fin 3 → ℝ) k →
      0 < (x : Fin 3 → ℝ) (k + 1) → (x : Fin 3 → ℝ) (a + 2) = 0 → a = k := by
    intro k a x h0 h1 h2
    have ha : ∀ k a : Fin 3, a = k ∨ a + 2 = k ∨ a + 2 = k + 1 := by decide
    rcases ha k a with h | h | h
    · exact h
    · rw [h] at h2
      exact absurd h2 h0.ne'
    · rw [h] at h2
      exact absurd h2 h1.ne'
  refine (T.faceMap_eq_faceMap_iff.1 h).imp_right fun ⟨a, b, hne, _, ha, hb, _, _⟩ => ?_
  obtain rfl := key k a x hx.1 hx.2 ha
  obtain rfl := key l b y hy.1 hy.2 hb
  exact ⟨hne, ha, hb⟩

variable {T} in
/-- **Two triangles along a side** are both positively oriented or both not. -/
theorem isPositiveFaceMap_of_side_eq {f g : F} (hfg : f ≠ g) {k l : Fin 3}
    (hside : T.side f k = T.side g l) (hf : IsPositiveFaceMap o fun x => (T.faceMap f x).1) :
    IsPositiveFaceMap o fun x => (T.faceMap g x).1 := by
  have hc : ∀ f, Continuous fun x => (T.faceMap f x).1 := fun f =>
    continuous_subtype_val.comp (T.continuous_faceMap f)
  have hpos : ∀ {k : Fin 3} {x : idealTriangle}, NearSide x k →
      0 < (x : Fin 3 → ℝ) k ∧ 0 < (x : Fin 3 → ℝ) (k + 1) := fun {k x} h =>
    ⟨(idealTriangle_nonneg x.2 _).trans_lt h.1, (idealTriangle_nonneg x.2 _).trans_lt h.2⟩
  have hinj : ∀ f k, InjOn (fun x => (T.faceMap f x).1) {x | NearSide x k} :=
    fun f k x hx y hy h => by
      rcases faceMap_eq_faceMap T (hpos hx) (hpos hy) (Subtype.ext h) with h | h
      exacts [h.2, absurd rfl h.1]
  refine isPositiveFaceMap_of_glued hf (hc f) (T.injOn_val_faceMap f) (hc g)
    (T.injOn_val_faceMap g) (hinj f k) (hinj g l) (fun x y hx hy h => ?_)
    fun x y h1 h2 h3 => ?_
  · rcases faceMap_eq_faceMap T (hpos hx) (hpos hy) (Subtype.ext h) with h | h
    exacts [absurd h.1 hfg, h.2.2]
  · refine congrArg Subtype.val (T.faceMap_eq_faceMap_iff.2 (Or.inr
      ⟨k, l, fun h => hfg (congrArg Prod.fst h), hside, h1, h2, h3, ?_⟩))
    linarith [idealTriangle_sum x.2 k, idealTriangle_sum y.2 l]

/-- **The triangles of a connected surface** are all positively oriented for the given orientation
or all for the opposite one. -/
theorem forall_isPositiveFaceMap_or_neg [ConnectedSpace {x : S // x ∉ P}]
    (o : Manifold.Orientation (𝓡∂ 2) S) :
    (∀ f, IsPositiveFaceMap o fun x => (T.faceMap f x).1) ∨
      ∀ f, IsPositiveFaceMap (-o) fun x => (T.faceMap f x).1 := by
  have key : ∀ (o : Manifold.Orientation (𝓡∂ 2) S) (f g : F),
      IsPositiveFaceMap o (fun x => (T.faceMap f x).1) →
        IsPositiveFaceMap o fun x => (T.faceMap g x).1 := by
    intro o f g hf
    have hfg : Relation.ReflTransGen (FaceLinked T.side) f g := by
      obtain ⟨s, hs⟩ := T.faceSet_nonempty f
      obtain ⟨t, ht⟩ := T.faceSet_nonempty g
      exact T.reflTransGen_faceLinked_of_inter_connectedComponent hs
        ⟨t, ht, by simp [PreconnectedSpace.connectedComponent_eq_univ]⟩
    induction hfg with
    | refl => exact hf
    | @tail b c _ hbc ih =>
      obtain ⟨k, l, h⟩ := hbc
      by_cases hne : b = c
      · exact hne ▸ ih
      · exact isPositiveFaceMap_of_side_eq hne h ih
  obtain ⟨f, -, -⟩ := T.exists_faceMap_eq (Classical.arbitrary _)
  exact (isPositiveFaceMap_or_neg o (continuous_subtype_val.comp (T.continuous_faceMap f))
    (T.injOn_val_faceMap f)).imp (fun h g => key _ f g h) fun h g => key _ f g h

end MarkedSurface
