/-
The lifted faces of a second smooth ideal triangulation are counterclockwise.
-/
import Canon.Lemmas.QuantumTrace.Orientation.Transition
import Canon.Lemmas.Topology.TriangleDiscSign
import Canon.Lemmas.Manifold.PlanarChart
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Surface.IdealRealization.FaceEmbedding
import Canon.FareySet.IdealTriangulation

/-!
# The cyclic order of the vertices of a lifted face of a smooth triangulation

Let a space `X` over a smooth oriented surface `S` (a cover of `S`) be drawn in the open unit
disc by a continuous injective map `d`, and let `lam` be a smooth ideal triangulation of `S`
such that the lifts of its faces to `X` run into points of the unit circle that follow each
other counterclockwise at the vertices `0`, `1`, `2`.  Then the same holds for the lifts of the
faces of every ideal triangulation of `S` that is smooth for the same orientation, as soon as a
lifted face runs into three different points of the circle.

A lifted face, read through the disc drawing, is an ideal triangle drawn in the disc; it
preserves orientation exactly when its vertices are in counterclockwise order
(`Complex.localSign_eq_one_iff_sbtw_of_triangle`).  Where a lifted face of the second
triangulation meets a lifted face of the first, the two readings differ by the change of
parameters between two faces that are smooth for the same orientation, which has positive
Jacobian (`Surface.IdealTriangulation.IsSmooth.exists_hasFDerivAt_det_pos`).

## Main results

* `Surface.IdealTriangulation.localSign_lift_eq_one_iff_sbtw`: the local sign of a lifted face
  read in the disc.
* `Surface.IdealTriangulation.exists_localSign_change_iff_sbtw`: the cyclic order at a lifted
  face of a second triangulation is the local sign of the change of parameters.
* `Surface.IdealTriangulation.IsSmooth.sbtw_of_lift`: the lifted faces of a second smooth
  triangulation are counterclockwise.
-/

open scoped Manifold Topology ContDiff
open Filter Set

namespace Complex

/-- The inverse of an injective continuous map of an open set of the plane is continuous on the
image of that set. -/
theorem continuousOn_invFunOn_image_of_isOpen {U : Set ℂ} (hU : IsOpen U) {a : ℂ → ℂ}
    (hc : ContinuousOn a U) (hi : InjOn a U) :
    ContinuousOn (Function.invFunOn a U) (a '' U) := by
  have hinv : ∀ v ∈ U, Function.invFunOn a U (a v) = v := fun v hv => hi.leftInvOn_invFunOn hv
  rintro _ ⟨u, hu, rfl⟩
  refine tendsto_nhdsWithin_of_tendsto_nhds ?_
  rw [hinv u hu]
  intro N hN
  obtain ⟨B, hBN, hBo, huB⟩ := mem_nhds_iff.1 (inter_mem hN (hU.mem_nhds hu))
  have hBopen : IsOpen (a '' B) :=
    isOpen_image_of_continuousOn_of_injOn hBo (hc.mono (hBN.trans inter_subset_right))
      (hi.mono (hBN.trans inter_subset_right))
  refine mem_map.2 (mem_of_superset (hBopen.mem_nhds ⟨u, huB, rfl⟩) ?_)
  rintro _ ⟨b, hb, rfl⟩
  show Function.invFunOn a U (a b) ∈ N
  rw [hinv b (hBN hb).2]
  exact (hBN hb).1

end Complex

namespace Surface

/-- The affine parametrisation of the triangle in the complex coordinate of the plane: the
number `w` goes to the point with barycentric coordinates `(1 - re w - im w, re w, im w)`. -/
theorem planeToTriangle_planeToComplex_symm (w : ℂ) :
    planeToTriangle (Manifold.planeToComplex.symm w) = ![1 - w.re - w.im, w.re, w.im] := by
  have h0 : (Manifold.planeToComplex.symm w) 0 = w.re := by
    simp [Manifold.planeToComplex, Complex.orthonormalBasisOneI_repr_apply]
  have h1 : (Manifold.planeToComplex.symm w) 1 = w.im := by
    simp [Manifold.planeToComplex, Complex.orthonormalBasisOneI_repr_apply]
  rw [planeToTriangle, h0, h1]

/-- The points of the triangle with corners `0`, `1`, `i`, its open side on the real axis
included, are sent into the ideal triangle. -/
theorem planeToTriangle_planeToComplex_symm_mem {w : ℂ} (h0 : 0 < w.re) (h1 : 0 ≤ w.im)
    (h2 : w.re + w.im < 1) : planeToTriangle (Manifold.planeToComplex.symm w) ∈ idealTriangle := by
  rw [planeToTriangle_planeToComplex_symm, mem_idealTriangle_iff]
  refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
  · fin_cases i
    · show 0 ≤ 1 - w.re - w.im
      linarith
    · exact h0.le
    · exact h1
  · show 1 - w.re - w.im + w.re + w.im = 1
    ring
  · fin_cases i
    · have : 1 - w.re - w.im = 1 := hi
      linarith
    · have : w.re = 1 := hi
      linarith
    · have : w.im = 1 := hi
      linarith

open Classical in
/-- The point of the ideal triangle with the complex plane coordinate `w`: its barycentric
coordinates are `(1 - re w - im w, re w, im w)`; the centre of the triangle when this is not a
point of the ideal triangle. -/
noncomputable def complexTriangle (w : ℂ) : idealTriangle :=
  if h : planeToTriangle (Manifold.planeToComplex.symm w) ∈ idealTriangle then ⟨_, h⟩
  else IdealRealization.centre

/-- Where the barycentric coordinates `(1 - re w - im w, re w, im w)` give a point of the ideal
triangle, that point is the point with the complex plane coordinate `w`. -/
theorem complexTriangle_of_mem {w : ℂ}
    (h : planeToTriangle (Manifold.planeToComplex.symm w) ∈ idealTriangle) :
    complexTriangle w = ⟨planeToTriangle (Manifold.planeToComplex.symm w), h⟩ :=
  dif_pos h

/-- The barycentric coordinates of the point with complex coordinate `w`. -/
theorem coe_complexTriangle {w : ℂ} (h0 : 0 < w.re) (h1 : 0 ≤ w.im) (h2 : w.re + w.im < 1) :
    (complexTriangle w : Fin 3 → ℝ) = ![1 - w.re - w.im, w.re, w.im] := by
  rw [complexTriangle_of_mem (planeToTriangle_planeToComplex_symm_mem h0 h1 h2)]
  exact planeToTriangle_planeToComplex_symm w

/-- The parametrisation of the ideal triangle by the complex coordinate is continuous on the
triangle with corners `0`, `1`, `i`, its open side on the real axis included. -/
theorem continuousOn_complexTriangle :
    ContinuousOn complexTriangle {w : ℂ | 0 < w.re ∧ 0 ≤ w.im ∧ w.re + w.im < 1} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have e : ({w : ℂ | 0 < w.re ∧ 0 ≤ w.im ∧ w.re + w.im < 1}.domRestrict complexTriangle) =
      fun w => ⟨planeToTriangle (Manifold.planeToComplex.symm (w : ℂ)),
        planeToTriangle_planeToComplex_symm_mem w.2.1 w.2.2.1 w.2.2.2⟩ :=
    funext fun w => complexTriangle_of_mem _
  rw [e]
  exact Continuous.subtype_mk (continuous_planeToTriangle.comp
    (Manifold.planeToComplex.symm.continuous.comp continuous_subtype_val)) _

/-- Near the corners `0`, `1`, `i` of the plane triangle the parametrisation runs into the
vertices `0`, `1`, `2` of the ideal triangle. -/
theorem tendsto_complexTriangle_vertexFilter {j : Fin 3} {v : ℂ}
    (hv : ![1 - v.re - v.im, v.re, v.im] j = 1) :
    Tendsto complexTriangle (𝓝[{w : ℂ | 0 < w.re ∧ 0 ≤ w.im ∧ w.re + w.im < 1}] v)
      (FareySet.IdealTriangulation.vertexFilter j) := by
  rw [FareySet.IdealTriangulation.vertexFilter, tendsto_comap_iff]
  have hc : Continuous fun w : ℂ => ![1 - w.re - w.im, w.re, w.im] j := by
    fin_cases j
    · show Continuous fun w : ℂ => 1 - w.re - w.im
      fun_prop
    · exact Complex.continuous_re
    · exact Complex.continuous_im
  have h1 : Tendsto (fun w : ℂ => ![1 - w.re - w.im, w.re, w.im] j)
      (𝓝[{w : ℂ | 0 < w.re ∧ 0 ≤ w.im ∧ w.re + w.im < 1}] v) (𝓝 1) := by
    have h := hc.tendsto v
    rw [hv] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [Function.comp_apply, coe_complexTriangle hw.1 hw.2.1 hw.2.2]

namespace IdealTriangulation

variable {S X F E : Type*} [TopologicalSpace S]

/-- **The local sign of a lifted face read in the disc.**  Let `d` draw a space `X` over the
surface `S` injectively in the open unit disc, and let `L` be a lift to `X` of the face `f` of
an ideal triangulation of `S` which `d` reads continuously and which runs, at the vertices `0`,
`1`, `2`, into three different points of the unit circle of angles `θ 0`, `θ 1`, `θ 2`.  Then
the lifted face, read in the plane coordinate of the triangle, has local sign `1` exactly when
`θ 0`, `θ 1`, `θ 2` follow each other counterclockwise. -/
theorem localSign_lift_eq_one_iff_sbtw (T : IdealTriangulation S F E) (f : F) {p : X → S}
    {d : X → ℂ} (hinj : Function.Injective d) (hd1 : ∀ x, ‖d x‖ < 1) {L : idealTriangle → X}
    (hL : Continuous fun z => d (L z)) (hpL : ∀ z, p (L z) = T.faceMap f z)
    {θ : Fin 3 → Real.Angle} (h01 : θ 0 ≠ θ 1) (h12 : θ 1 ≠ θ 2) (h02 : θ 0 ≠ θ 2)
    (hLθ : ∀ j, Tendsto (fun z => d (L z)) (FareySet.IdealTriangulation.vertexFilter j)
      (𝓝 ((θ j).toCircle : ℂ)))
    {w : ℂ} (hw0 : 0 < w.re) (hw1 : 0 < w.im) (hw2 : w.re + w.im < 1) :
    Complex.localSign (fun w => d (L (complexTriangle w))) w = 1 ↔
      sbtw (θ 0) (θ 1) (θ 2) := by
  refine Complex.localSign_eq_one_iff_sbtw_of_triangle ?_ ?_ (fun w _ _ _ => hd1 _) h01 h12 h02
    ?_ ?_ ?_ hw0 hw1 hw2
  · exact hL.comp_continuousOn continuousOn_complexTriangle
  · intro w hw w' hw' h
    have h2 : T.faceMap f (complexTriangle w) = T.faceMap f (complexTriangle w') := by
      rw [← hpL, ← hpL, hinj h]
    have hcw := coe_complexTriangle hw.1 hw.2.1 hw.2.2
    have hcw' := coe_complexTriangle hw'.1 hw'.2.1 hw'.2.2
    rcases T.faceMap_eq_faceMap_iff.1 h2 with h3 | ⟨k, l, hkl, -, hk, hl, -, -⟩
    · have h4 : (complexTriangle w : Fin 3 → ℝ) = complexTriangle w' := congrArg _ h3.2
      rw [hcw, hcw'] at h4
      have hre : w.re = w'.re := congrFun h4 1
      have him : w.im = w'.im := congrFun h4 2
      exact Complex.ext hre him
    · -- a point of the triangle has only its third coordinate zero
      exfalso
      have hk0 : k = 0 := by
        rw [hcw] at hk
        fin_cases k
        · rfl
        · have : 1 - w.re - w.im = 0 := hk
          linarith [hw.2.2]
        · have : w.re = 0 := hk
          linarith [hw.1]
      have hl0 : l = 0 := by
        rw [hcw'] at hl
        fin_cases l
        · rfl
        · have : 1 - w'.re - w'.im = 0 := hl
          linarith [hw'.2.2]
        · have : w'.re = 0 := hl
          linarith [hw'.1]
      exact hkl (by rw [hk0, hl0])
  · exact (hLθ 0).comp (tendsto_complexTriangle_vertexFilter (by simp))
  · exact (hLθ 1).comp (tendsto_complexTriangle_vertexFilter (by simp))
  · exact (hLθ 2).comp (tendsto_complexTriangle_vertexFilter (by simp))

/-- The lifted open face, read in the disc, is continuous and injective. -/
theorem continuousOn_injOn_lift (T : IdealTriangulation S F E) (f : F) {p : X → S}
    {d : X → ℂ} (hinj : Function.Injective d) {L : idealTriangle → X}
    (hL : Continuous fun z => d (L z)) (hpL : ∀ z, p (L z) = T.faceMap f z) :
    ContinuousOn (fun w => d (L (complexTriangle w)))
        {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1} ∧
      InjOn (fun w => d (L (complexTriangle w)))
        {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1} := by
  have hsub : {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1} ⊆
      {w : ℂ | 0 < w.re ∧ 0 ≤ w.im ∧ w.re + w.im < 1} := fun w hw => ⟨hw.1, hw.2.1.le, hw.2.2⟩
  refine ⟨hL.comp_continuousOn (continuousOn_complexTriangle.mono hsub), ?_⟩
  intro w hw w' hw' h
  have h2 : T.faceMap f (complexTriangle w) = T.faceMap f (complexTriangle w') := by
    rw [← hpL, ← hpL, hinj h]
  have hcw := coe_complexTriangle hw.1 hw.2.1.le hw.2.2
  have hcw' := coe_complexTriangle hw'.1 hw'.2.1.le hw'.2.2
  have hpos : ∀ i, 0 < (complexTriangle w : Fin 3 → ℝ) i := by
    intro i
    rw [hcw]
    fin_cases i
    · show 0 < 1 - w.re - w.im
      linarith [hw.2.2]
    · exact hw.1
    · exact hw.2.1
  have h4 : (complexTriangle w : Fin 3 → ℝ) = complexTriangle w' :=
    congrArg _ (T.eq_of_faceMap_eq_of_pos hpos h2).2
  rw [hcw, hcw'] at h4
  exact Complex.ext (congrFun h4 1) (congrFun h4 2)

/-- **A lifted face against the lifted faces of a first triangulation.**  Let `d` draw a space
`X` over the surface `S` injectively in the open unit disc, so that through every point over a
face of `lam` there is a lift of that face drawn counterclockwise.  A lift of a face of `lam'`
which runs into three different points of the circle then meets such a lift: on an open set of
parameters it is the face of `lam` after a continuous injective change of parameters `κ`, whose
local sign is `1` exactly when the three points follow each other counterclockwise. -/
theorem exists_localSign_change_iff_sbtw {F' E' : Type*}
    (lam : IdealTriangulation S F E) (lam' : IdealTriangulation S F' E') {p : X → S} {d : X → ℂ}
    (hinj : Function.Injective d) (hd1 : ∀ x, ‖d x‖ < 1)
    (hlift : ∀ (f : F) (x : idealTriangle) (y : X), p y = lam.faceMap f x →
      ∃ (L : idealTriangle → X) (θ : Fin 3 → Real.Angle), Continuous (fun z => d (L z)) ∧
        (∀ z, p (L z) = lam.faceMap f z) ∧ L x = y ∧ sbtw (θ 0) (θ 1) (θ 2) ∧
        ∀ j, Tendsto (fun z => d (L z)) (FareySet.IdealTriangulation.vertexFilter j)
          (𝓝 ((θ j).toCircle : ℂ)))
    {f' : F'} {L' : idealTriangle → X} (hL' : Continuous fun z => d (L' z))
    (hpL' : ∀ z, p (L' z) = lam'.faceMap f' z) {θ' : Fin 3 → Real.Angle}
    (h01 : θ' 0 ≠ θ' 1) (h12 : θ' 1 ≠ θ' 2) (h02 : θ' 0 ≠ θ' 2)
    (hL'θ : ∀ j, Tendsto (fun z => d (L' z)) (FareySet.IdealTriangulation.vertexFilter j)
      (𝓝 ((θ' j).toCircle : ℂ))) :
    ∃ (f : F) (κ : ℂ → ℂ) (W : Set ℂ) (w' : ℂ),
      IsOpen W ∧ W ⊆ {w | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1} ∧ w' ∈ W ∧ ContinuousOn κ W ∧
      InjOn κ W ∧ MapsTo κ W {w | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1} ∧
      (∀ w ∈ W, lam.faceMap f (complexTriangle (κ w)) = lam'.faceMap f' (complexTriangle w)) ∧
      (Complex.localSign κ w' = 1 ↔ sbtw (θ' 0) (θ' 1) (θ' 2)) := by
  set Do : Set ℂ := {w | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1} with hDo
  have hDoo : IsOpen Do :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))
  set a' : ℂ → ℂ := fun w => d (L' (complexTriangle w)) with ha'
  have ha'c : ContinuousOn a' Do := (lam'.continuousOn_injOn_lift f' hinj hL' hpL').1
  have ha'i : InjOn a' Do := (lam'.continuousOn_injOn_lift f' hinj hL' hpL').2
  -- a point of the lifted face, and a lift of a face of `lam` through it
  have hw0 : (⟨1 / 4, 1 / 4⟩ : ℂ) ∈ Do := ⟨by norm_num, by norm_num, by norm_num⟩
  obtain ⟨f, x, hx⟩ := lam.exists_faceMap_eq (p (L' (complexTriangle ⟨1 / 4, 1 / 4⟩)))
  obtain ⟨L, θ, hL, hpL, hLx, hθ, hLθ⟩ := hlift f x _ hx.symm
  set a : ℂ → ℂ := fun w => d (L (complexTriangle w)) with ha
  have hac : ContinuousOn a Do := (lam.continuousOn_injOn_lift f hinj hL hpL).1
  have hai : InjOn a Do := (lam.continuousOn_injOn_lift f hinj hL hpL).2
  have hV : IsOpen (a '' Do) := Complex.isOpen_image_of_continuousOn_of_injOn hDoo hac hai
  have hV' : IsOpen (a' '' Do) := Complex.isOpen_image_of_continuousOn_of_injOn hDoo ha'c ha'i
  -- an interior point of the face of `lam` that lies in the lifted face of `lam'`
  have hmem : d (L x) ∈ a' '' Do := ⟨_, hw0, by rw [hLx]⟩
  have hnhds : {z : idealTriangle | d (L z) ∈ a' '' Do} ∈ 𝓝 x :=
    hL.continuousAt.preimage_mem_nhds (hV'.mem_nhds hmem)
  obtain ⟨x₁, hx₁pos, w₁', hw₁', hw₁'eq⟩ := dense_setOf_forall_pos.inter_nhds_nonempty hnhds
  have hx₁sum := idealTriangle_sum_three x₁.2
  have hw₁ : (⟨(x₁ : Fin 3 → ℝ) 1, (x₁ : Fin 3 → ℝ) 2⟩ : ℂ) ∈ Do :=
    ⟨hx₁pos 1, hx₁pos 2, by
      show (x₁ : Fin 3 → ℝ) 1 + (x₁ : Fin 3 → ℝ) 2 < 1
      linarith [hx₁pos 0]⟩
  have hcx₁ : complexTriangle ⟨(x₁ : Fin 3 → ℝ) 1, (x₁ : Fin 3 → ℝ) 2⟩ = x₁ := by
    refine Subtype.ext ?_
    rw [coe_complexTriangle hw₁.1 hw₁.2.1.le hw₁.2.2]
    funext i
    fin_cases i
    · show 1 - (x₁ : Fin 3 → ℝ) 1 - (x₁ : Fin 3 → ℝ) 2 = (x₁ : Fin 3 → ℝ) 0
      linarith
    · rfl
    · rfl
  set w₁ : ℂ := ⟨(x₁ : Fin 3 → ℝ) 1, (x₁ : Fin 3 → ℝ) 2⟩ with hw₁def
  have haw₁ : a w₁ = a' w₁' := by
    show d (L (complexTriangle w₁)) = a' w₁'
    rw [hcx₁]
    exact hw₁'eq.symm
  -- the change of parameters from the lifted face of `lam'` to the lifted face of `lam`
  set κ : ℂ → ℂ := fun w => Function.invFunOn a Do (a' w) with hκ
  set W : Set ℂ := Do ∩ a' ⁻¹' (a '' Do) with hW
  have hWo : IsOpen W := ha'c.isOpen_inter_preimage hDoo hV
  have hw₁'W : w₁' ∈ W := ⟨hw₁', w₁, hw₁, haw₁⟩
  have hκmem : ∀ w ∈ W, κ w ∈ Do := fun w hw => Function.invFunOn_mem hw.2
  have hκeq : ∀ w ∈ W, a (κ w) = a' w := fun w hw => Function.invFunOn_eq hw.2
  have hκc : ContinuousOn κ W :=
    (Complex.continuousOn_invFunOn_image_of_isOpen hDoo hac hai).comp
      (ha'c.mono inter_subset_left) fun w hw => hw.2
  have hκi : InjOn κ W := fun w hw w' hw' h =>
    ha'i hw.1 hw'.1 (by rw [← hκeq w hw, ← hκeq w' hw', h])
  have hκw : κ w₁' = w₁ := hai (hκmem _ hw₁'W) hw₁ ((hκeq _ hw₁'W).trans haw₁.symm)
  have hsign : Complex.localSign a' w₁' = Complex.localSign a w₁ * Complex.localSign κ w₁' := by
    have e : a' =ᶠ[𝓝 w₁'] a ∘ κ := by
      filter_upwards [hWo.mem_nhds hw₁'W] with w hw
      exact (hκeq w hw).symm
    rw [Complex.localSign_congr e, Complex.localSign_comp hWo hκc hκi hDoo hac hai hw₁'W
      (by rw [hκw]; exact hw₁), hκw]
  have h1 : Complex.localSign a w₁ = 1 :=
    (lam.localSign_lift_eq_one_iff_sbtw f hinj hd1 hL hpL
      (fun h => sbtw_irrefl_left (h ▸ hθ)) (fun h => sbtw_irrefl_right (h ▸ hθ))
      (fun h => sbtw_irrefl_left_right (h ▸ hθ)) hLθ hw₁.1 hw₁.2.1 hw₁.2.2).2 hθ
  refine ⟨f, κ, W, w₁', hWo, inter_subset_left, hw₁'W, hκc, hκi, hκmem, fun w hw => ?_, ?_⟩
  · rw [← hpL, ← hpL', hinj (hκeq w hw)]
  · rw [← lam'.localSign_lift_eq_one_iff_sbtw f' hinj hd1 hL' hpL' h01 h12 h02 hL'θ hw₁'.1
      hw₁'.2.1 hw₁'.2.2]
    show _ ↔ Complex.localSign a' w₁' = 1
    rw [hsign, h1, one_mul]

/-- **The lifted faces of a second smooth triangulation are counterclockwise.**  Let `lam` and
`lam'` be ideal triangulations of a surface `S` that are smooth for the same orientation, and
let `d` draw a space `X` over `S` injectively in the open unit disc.  Suppose that through
every point of `X` over a face of `lam` there is a lift of that face which `d` reads
continuously and which runs into points of the unit circle that follow each other
counterclockwise at the vertices `0`, `1`, `2`.  Then every lift of a face of `lam'` which `d`
reads continuously and which runs into three different points of the unit circle at the three
vertices runs into them in counterclockwise order. -/
theorem IsSmooth.sbtw_of_lift {F' E' : Type*} [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
    {lam : IdealTriangulation S F E} {lam' : IdealTriangulation S F' E'}
    (hlam : lam.IsSmooth (𝓡∂ 2) o) (hlam' : lam'.IsSmooth (𝓡∂ 2) o) {p : X → S} {d : X → ℂ}
    (hinj : Function.Injective d) (hd1 : ∀ x, ‖d x‖ < 1)
    (hlift : ∀ (f : F) (x : idealTriangle) (y : X), p y = lam.faceMap f x →
      ∃ (L : idealTriangle → X) (θ : Fin 3 → Real.Angle), Continuous (fun z => d (L z)) ∧
        (∀ z, p (L z) = lam.faceMap f z) ∧ L x = y ∧ sbtw (θ 0) (θ 1) (θ 2) ∧
        ∀ j, Tendsto (fun z => d (L z)) (FareySet.IdealTriangulation.vertexFilter j)
          (𝓝 ((θ j).toCircle : ℂ)))
    {f' : F'} {L' : idealTriangle → X} (hL' : Continuous fun z => d (L' z))
    (hpL' : ∀ z, p (L' z) = lam'.faceMap f' z) {θ' : Fin 3 → Real.Angle}
    (h01 : θ' 0 ≠ θ' 1) (h12 : θ' 1 ≠ θ' 2) (h02 : θ' 0 ≠ θ' 2)
    (hL'θ : ∀ j, Tendsto (fun z => d (L' z)) (FareySet.IdealTriangulation.vertexFilter j)
      (𝓝 ((θ' j).toCircle : ℂ))) :
    sbtw (θ' 0) (θ' 1) (θ' 2) := by
  obtain ⟨f, κ, W, w₁', hWo, hWD, hw₁'W, hκc, -, hκmem, hκeq, hiff⟩ :=
    lam.exists_localSign_change_iff_sbtw lam' hinj hd1 hlift hL' hpL' h01 h12 h02 hL'θ
  refine hiff.1 ?_
  have hw₁' := hWD hw₁'W
  have hκw := hκmem hw₁'W
  -- the change of parameters in the coordinates of the plane
  set κ₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q => Manifold.planeToComplex.symm (κ (Manifold.planeToComplex q)) with hκ₀
  have hq'w : Manifold.planeToComplex (Manifold.planeToComplex.symm w₁') = w₁' :=
    LinearIsometryEquiv.apply_symm_apply _ _
  have hpos : ∀ w ∈ {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1}, ∀ i, 0 < planeToTriangle (Manifold.planeToComplex.symm w) i := by
    intro w hw i
    rw [planeToTriangle_planeToComplex_symm]
    fin_cases i
    · show 0 < 1 - w.re - w.im
      linarith [hw.2.2]
    · exact hw.1
    · exact hw.2.1
  have hκ₀pos : ∀ i, 0 < planeToTriangle (κ₀ (Manifold.planeToComplex.symm w₁')) i := by
    show ∀ i, 0 < planeToTriangle (Manifold.planeToComplex.symm
      (κ (Manifold.planeToComplex (Manifold.planeToComplex.symm w₁')))) i
    rw [hq'w]
    exact hpos _ hκw
  have hκ₀c : ContinuousAt κ₀ (Manifold.planeToComplex.symm w₁') := by
    have h1 : ContinuousAt κ (Manifold.planeToComplex (Manifold.planeToComplex.symm w₁')) := by
      rw [hq'w]
      exact hκc.continuousAt (hWo.mem_nhds hw₁'W)
    exact Manifold.planeToComplex.symm.continuous.continuousAt.comp
      (h1.comp Manifold.planeToComplex.continuous.continuousAt)
  have hκ₀eq : ∀ᶠ q in 𝓝 (Manifold.planeToComplex.symm w₁'),
      ∃ (hq : planeToTriangle q ∈ idealTriangle)
        (hq' : planeToTriangle (κ₀ q) ∈ idealTriangle),
        lam.faceMap f ⟨planeToTriangle (κ₀ q), hq'⟩ =
          lam'.faceMap f' ⟨planeToTriangle q, hq⟩ := by
    have hmemW : Manifold.planeToComplex ⁻¹' W ∈ 𝓝 (Manifold.planeToComplex.symm w₁') :=
      (hWo.preimage Manifold.planeToComplex.continuous).mem_nhds
        (by rw [mem_preimage, hq'w]; exact hw₁'W)
    filter_upwards [hmemW] with q hq
    have hqW : Manifold.planeToComplex q ∈ W := hq
    have hq1 : planeToTriangle q ∈ idealTriangle := by
      have h := planeToTriangle_mem_of_pos (hpos _ (hWD hqW))
      rwa [LinearIsometryEquiv.symm_apply_apply] at h
    have hq2 : planeToTriangle (κ₀ q) ∈ idealTriangle :=
      planeToTriangle_mem_of_pos (hpos _ (hκmem hqW))
    refine ⟨hq1, hq2, ?_⟩
    have h4 : complexTriangle (κ (Manifold.planeToComplex q)) = ⟨planeToTriangle (κ₀ q), hq2⟩ :=
      complexTriangle_of_mem hq2
    have h5 : complexTriangle (Manifold.planeToComplex q) = ⟨planeToTriangle q, hq1⟩ := by
      have hm : planeToTriangle (Manifold.planeToComplex.symm (Manifold.planeToComplex q)) ∈
          idealTriangle := by
        rw [LinearIsometryEquiv.symm_apply_apply]
        exact hq1
      rw [complexTriangle_of_mem hm]
      exact Subtype.ext (congrArg planeToTriangle (LinearIsometryEquiv.symm_apply_apply _ q))
    rw [← h4, ← h5, hκeq _ hqW]
  obtain ⟨A, hA, hAdet⟩ := hlam.exists_hasFDerivAt_det_pos hlam' f f' (hpos w₁' hw₁') hκ₀pos
    hκ₀c hκ₀eq
  -- back to the complex coordinate
  have hκd : HasFDerivAt κ ((Manifold.planeToComplex : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp
      (A.comp (Manifold.planeToComplex.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)))) w₁' := by
    have h1 : HasFDerivAt (fun w : ℂ => Manifold.planeToComplex.symm w)
        (Manifold.planeToComplex.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) w₁' :=
      (Manifold.planeToComplex.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt
    have h3 : HasFDerivAt (fun w : ℂ => κ₀ (Manifold.planeToComplex.symm w))
        (A.comp (Manifold.planeToComplex.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))) w₁' :=
      hA.comp w₁' h1
    have h4 : HasFDerivAt
        (fun w : ℂ => Manifold.planeToComplex (κ₀ (Manifold.planeToComplex.symm w)))
        ((Manifold.planeToComplex : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp
          (A.comp (Manifold.planeToComplex.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)))) w₁' :=
      (Manifold.planeToComplex : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).hasFDerivAt.comp w₁' h3
    have e : (fun w : ℂ => Manifold.planeToComplex (κ₀ (Manifold.planeToComplex.symm w))) =
        κ := by
      funext w
      show Manifold.planeToComplex (Manifold.planeToComplex.symm
        (κ (Manifold.planeToComplex (Manifold.planeToComplex.symm w)))) = κ w
      rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    rwa [e] at h4
  have hdet : ((Manifold.planeToComplex : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp
      (A.comp (Manifold.planeToComplex.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)))).det =
      A.det :=
    LinearMap.det_conj (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      Manifold.planeToComplex.toLinearEquiv
  refine Complex.localSign_eq_one_of_hasFDerivAt hκd ?_ (by rw [hdet]; exact hAdet)
  filter_upwards [hWo.mem_nhds hw₁'W] with w hw
  exact hκc.continuousAt (hWo.mem_nhds hw)

end IdealTriangulation

end Surface
