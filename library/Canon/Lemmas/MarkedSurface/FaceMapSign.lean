/-
The orientation of a continuous face map is one sign.
-/
import Canon.MarkedSurface.TaggedArc.Realisation
import Canon.Lemmas.Manifold.Orientation.Sign
import Canon.Lemmas.Manifold.PlanarChart
import Canon.Lemmas.QuantumTrace.Orientation.LiftOrder
import Canon.Lemmas.Topology.LocalSignComp
import Canon.Lemmas.Knot.ChartNormalChange

/-!
# The sign of a face map

A continuous map of the ideal triangle to an oriented surface, injective on the open triangle,
has at each point of the open triangle a sign: the local sign of its reading in the planar chart
at the image, times the sign of the orientation there.  This sign is constant on the open
triangle, and the map is positively oriented exactly when the sign is `1`.  When two such maps
differ by a change of parameters their signs differ by the local sign of the change.

## Main definitions and results

* `MarkedSurface.faceSign o φ w`: the sign at the point with complex coordinate `w`.
* `MarkedSurface.faceSign_eq`: the sign is constant on the open triangle.
* `MarkedSurface.isPositiveFaceMap_iff_faceSign`: positive maps are those of sign `1`.
* `MarkedSurface.isPositiveFaceMap_iff_localSign_change`: the effect of a change of parameters.
-/

open Set Filter Surface Topology
open scoped Manifold

noncomputable section

namespace Surface

/-- The open plane triangle with corners `0`, `1`, `i`. -/
def openComplexTriangle : Set ℂ := {w | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1}

/-- The open plane triangle is open. -/
theorem isOpen_openComplexTriangle : IsOpen openComplexTriangle :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))

/-- The open plane triangle is connected. -/
theorem isPreconnected_openComplexTriangle : IsPreconnected openComplexTriangle :=
  ((convex_halfSpace_re_gt 0).inter ((convex_halfSpace_im_gt 0).inter
    (convex_halfSpace_lt (Complex.reLm + Complex.imLm).isLinear 1))).isPreconnected

/-- The parametrisation of the triangle is continuous on the open plane triangle. -/
theorem continuousOn_complexTriangle_open : ContinuousOn complexTriangle openComplexTriangle :=
  continuousOn_complexTriangle.mono fun _ h => ⟨h.1, h.2.1.le, h.2.2⟩

/-- The plane coordinates of a point of the open plane triangle. -/
theorem planeToTriangle_pos_of_mem {w : ℂ} (hw : w ∈ openComplexTriangle) (i : Fin 3) :
    0 < planeToTriangle (Manifold.planeToComplex.symm w) i := by
  rw [planeToTriangle_planeToComplex_symm]
  fin_cases i
  · show 0 < 1 - w.re - w.im
    linarith [hw.2.2]
  · exact hw.1
  · exact hw.2.1

/-- The point with complex coordinate `planeToComplex p` is the point `p` of the triangle. -/
theorem complexTriangle_planeToComplex {p : EuclideanSpace ℝ (Fin 2)}
    (hp : planeToTriangle p ∈ idealTriangle) :
    complexTriangle (Manifold.planeToComplex p) = ⟨planeToTriangle p, hp⟩ := by
  rw [complexTriangle_of_mem (by rwa [LinearIsometryEquiv.symm_apply_apply])]
  exact Subtype.ext (congrArg planeToTriangle (LinearIsometryEquiv.symm_apply_apply _ p))

/-- The complex coordinate of a point of the open triangle is in the open plane triangle. -/
theorem planeToComplex_mem_openComplexTriangle {p : EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ i, 0 < planeToTriangle p i) :
    Manifold.planeToComplex p ∈ openComplexTriangle := by
  have h := planeToTriangle_planeToComplex_symm (Manifold.planeToComplex p)
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  rw [h] at hp
  have h0 : 0 < 1 - (Manifold.planeToComplex p).re - (Manifold.planeToComplex p).im := hp 0
  exact ⟨hp 1, hp 2, by linarith⟩

end Surface

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {φ φ' : idealTriangle → S}

/-- The standard orientation of the plane. -/
abbrev planeOrientation :
    _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
  (Manifold.Orientation.euclidean 2).toFun 0

/-- The reading of a face map in the planar chart at the point `x`. -/
def faceReading (φ : idealTriangle → S) (x : S) (v : ℂ) : ℂ :=
  Manifold.planarChart (𝓡∂ 2) x (φ (complexTriangle v))

/-- The sign of a face map at the point with complex coordinate `w`. -/
def faceSign (o : Manifold.Orientation (𝓡∂ 2) S) (φ : idealTriangle → S) (w : ℂ) : ℝ :=
  o.sign planeOrientation (φ (complexTriangle w)) *
    Complex.localSign (faceReading φ (φ (complexTriangle w))) w

omit [IsManifold (𝓡∂ 2) 1 S] in
/-- The images of points of the open triangle under a continuous map injective there are in the
planar charts at themselves: they are interior points of the surface. -/
theorem mem_planarChart_source_self (hc : Continuous φ)
    (hi : InjOn (fun v => φ (complexTriangle v)) openComplexTriangle) {w : ℂ}
    (hw : w ∈ openComplexTriangle) :
    φ (complexTriangle w) ∈ (Manifold.planarChart (𝓡∂ 2) (φ (complexTriangle w))).source := by
  set x := φ (complexTriangle w)
  have hco : ContinuousOn (fun v => φ (complexTriangle v)) openComplexTriangle :=
    hc.comp_continuousOn continuousOn_complexTriangle_open
  set U := openComplexTriangle ∩ (fun v => φ (complexTriangle v)) ⁻¹'
    (extChartAt (𝓡∂ 2) x).source with hU
  have hUo : IsOpen U :=
    hco.isOpen_inter_preimage isOpen_openComplexTriangle (isOpen_extChartAt_source x)
  have hwU : w ∈ U := ⟨hw, mem_extChartAt_source x⟩
  have hFc : ContinuousOn (faceReading φ x) U :=
    Manifold.planeToComplex.continuous.comp_continuousOn
      ((continuousOn_extChartAt x).comp (hco.mono inter_subset_left) fun v hv => hv.2)
  have hFi : InjOn (faceReading φ x) U := fun v hv v' hv' h =>
    hi hv.1 hv'.1 ((extChartAt (𝓡∂ 2) x).injOn hv.2 hv'.2
      (Manifold.planeToComplex.injective h))
  have hopen : IsOpen (Manifold.planeToComplex.symm '' (faceReading φ x '' U)) := by
    rw [LinearIsometryEquiv.image_eq_preimage_symm, LinearIsometryEquiv.symm_symm]
    exact (Complex.isOpen_image_of_continuousOn_of_injOn hUo hFc hFi).preimage
      Manifold.planeToComplex.continuous
  refine ⟨mem_extChartAt_source x, interior_maximal ?_ hopen
    ⟨_, ⟨w, hwU, rfl⟩, LinearIsometryEquiv.symm_apply_apply _ _⟩⟩
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  rw [faceReading, Manifold.planarChart_apply, LinearIsometryEquiv.symm_apply_apply]
  exact (extChartAt (𝓡∂ 2) x).map_source hv.2

omit [IsManifold (𝓡∂ 2) 1 S] in
/-- Near a point, the reading of a face map in one planar chart is defined, continuous and
injective. -/
theorem exists_isOpen_faceReading (hc : Continuous φ)
    (hi : InjOn (fun v => φ (complexTriangle v)) openComplexTriangle) {x : S} {w : ℂ}
    (hw : w ∈ openComplexTriangle)
    (hx : φ (complexTriangle w) ∈ (Manifold.planarChart (𝓡∂ 2) x).source) :
    ∃ U, IsOpen U ∧ w ∈ U ∧ U ⊆ openComplexTriangle ∧
      (∀ v ∈ U, φ (complexTriangle v) ∈ (Manifold.planarChart (𝓡∂ 2) x).source) ∧
      ContinuousOn (faceReading φ x) U ∧ InjOn (faceReading φ x) U := by
  have hco : ContinuousOn (fun v => φ (complexTriangle v)) openComplexTriangle :=
    hc.comp_continuousOn continuousOn_complexTriangle_open
  refine ⟨openComplexTriangle ∩ (fun v => φ (complexTriangle v)) ⁻¹'
      (Manifold.planarChart (𝓡∂ 2) x).source,
    hco.isOpen_inter_preimage isOpen_openComplexTriangle
      (Manifold.planarChart (𝓡∂ 2) x).open_source,
    ⟨hw, hx⟩, inter_subset_left, fun v hv => hv.2,
    (Manifold.planarChart (𝓡∂ 2) x).continuousOn.comp (hco.mono inter_subset_left)
      fun v hv => hv.2,
    fun v hv v' hv' h => hi hv.1 hv'.1
      ((Manifold.planarChart (𝓡∂ 2) x).injOn hv.2 hv'.2 h)⟩

/-- **The sign of a face map is locally constant.** -/
theorem eventually_faceSign_eq (o : Manifold.Orientation (𝓡∂ 2) S) (hc : Continuous φ)
    (hi : InjOn (fun v => φ (complexTriangle v)) openComplexTriangle) {w₀ : ℂ}
    (hw₀ : w₀ ∈ openComplexTriangle) : ∀ᶠ w in 𝓝 w₀, faceSign o φ w = faceSign o φ w₀ := by
  set x₀ := φ (complexTriangle w₀) with hx₀
  obtain ⟨U, hU, hw₀U, hUT, hUs, hUc, hUi⟩ :=
    exists_isOpen_faceReading hc hi hw₀ (mem_planarChart_source_self hc hi hw₀)
  have hlim : Tendsto (fun v => φ (complexTriangle v)) (𝓝 w₀) (𝓝 x₀) :=
    ((hc.comp_continuousOn continuousOn_complexTriangle_open).continuousAt
      (isOpen_openComplexTriangle.mem_nhds hw₀))
  filter_upwards [hU.mem_nhds hw₀U, Complex.eventually_localSign_eq hU hUc hUi hw₀U,
    hlim.eventually (o.eventually_sign_mul_det_pos planeOrientation x₀)] with w hwU hloc hsign
  set x := φ (complexTriangle w)
  have hxx : x ∈ (Manifold.planarChart (𝓡∂ 2) x).source :=
    mem_planarChart_source_self hc hi (hUT hwU)
  obtain ⟨V, hV, hwV, -, hVs, hVc, hVi⟩ := exists_isOpen_faceReading hc hi (hUT hwU) hxx
  -- the change of planar charts
  set Ψ := Manifold.planarChart (𝓡∂ 2) x
  set Ψ₀ := Manifold.planarChart (𝓡∂ 2) x₀
  have hτ : Complex.localSign (faceReading φ x₀) w =
      Complex.localSign (Ψ₀ ∘ Ψ.symm) (Ψ x) * Complex.localSign (faceReading φ x) w := by
    have e : faceReading φ x₀ =ᶠ[𝓝 w] (Ψ₀ ∘ Ψ.symm) ∘ faceReading φ x := by
      filter_upwards [hV.mem_nhds hwV] with v hv
      show Ψ₀ _ = Ψ₀ (Ψ.symm (Ψ _))
      rw [Ψ.left_inv (hVs v hv)]
    rw [Complex.localSign_congr e]
    exact Complex.localSign_comp hV hVc hVi (Ψ.symm.trans Ψ₀).open_source
      (Ψ.symm.trans Ψ₀).continuousOn (Ψ.symm.trans Ψ₀).injOn hwV
      ⟨Ψ.map_source hxx, by
        show Ψ.symm (Ψ x) ∈ Ψ₀.source
        rw [Ψ.left_inv hxx]
        exact hUs w hwU⟩
  have hJ := Manifold.localSign_planarChart_mul_det_pos hxx (hUs w hwU)
  have hs : ∀ y : S, o.sign planeOrientation y = 1 ∨ o.sign planeOrientation y = -1 := fun y =>
    (Classical.em _).imp Manifold.Orientation.sign_of_eq Manifold.Orientation.sign_of_ne
  show o.sign planeOrientation x * Complex.localSign (faceReading φ x) w =
    o.sign planeOrientation x₀ * Complex.localSign (faceReading φ x₀) w₀
  rw [← hloc, hτ]
  rcases hs x with a | a <;> rcases hs x₀ with b | b <;>
    rcases Complex.localSign_eq_one_or (Ψ₀ ∘ Ψ.symm) (Ψ x) with c | c <;>
    simp only [a, b, c, Ψ, Ψ₀] at hsign hJ ⊢ <;> linarith

/-- **The sign of a face map is constant on the open triangle.** -/
theorem faceSign_eq (o : Manifold.Orientation (𝓡∂ 2) S) (hc : Continuous φ)
    (hi : InjOn (fun v => φ (complexTriangle v)) openComplexTriangle) {w w' : ℂ}
    (hw : w ∈ openComplexTriangle) (hw' : w' ∈ openComplexTriangle) :
    faceSign o φ w = faceSign o φ w' :=
  isPreconnected_openComplexTriangle.induction₂ (fun a b => faceSign o φ a = faceSign o φ b)
    (fun _ ha => mem_nhdsWithin_of_mem_nhds
      ((eventually_faceSign_eq o hc hi ha).mono fun _ h => h.symm))
    (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h => h.symm) hw hw'

/-- A linear change of the chart read in the complex plane: it preserves orientation exactly
when it preserves the standard orientation of the plane. -/
theorem localSign_planeToComplex_conj
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) (z : ℂ) :
    0 < LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) *
      Complex.localSign
        (fun v => Manifold.planeToComplex (A (Manifold.planeToComplex.symm v))) z := by
  set L : ℂ →L[ℝ] ℂ := (Manifold.planeToComplex : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp
    ((A.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] _).comp
      (Manifold.planeToComplex.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)))
  have hdet : L.det = LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) :=
    LinearMap.det_conj _ Manifold.planeToComplex.toLinearEquiv
  have hL : (fun v => Manifold.planeToComplex (A (Manifold.planeToComplex.symm v))) = ⇑L := rfl
  rw [hL, ← hdet]
  rcases lt_or_gt_of_ne (a := L.det) (b := 0)
    (by rw [hdet]; exact A.isUnit_det'.ne_zero) with h | h
  · rw [Complex.localSign_eq_neg_one_of_hasFDerivAt L.hasFDerivAt h]
    linarith
  · rw [Complex.localSign_eq_one_of_hasFDerivAt L.hasFDerivAt
      (Eventually.of_forall fun y => L.continuous.continuousAt) h]
    linarith

/-- **Positive face maps are those of sign one.** -/
theorem isPositiveFaceMap_iff_faceSign (hc : Continuous φ)
    (hi : InjOn (fun v => φ (complexTriangle v)) openComplexTriangle) :
    IsPositiveFaceMap o φ ↔ ∀ w ∈ openComplexTriangle, faceSign o φ w = 1 := by
  have hcard : Fintype.card (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := Fintype.card_fin _
  have key : ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle)
      (_ : ∀ i, 0 < planeToTriangle p i)
      (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      _root_.Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) A
          planeOrientation = o.toFun (φ ⟨_, hp⟩) →
      (∀ᶠ q in 𝓝 p, ∀ hq : planeToTriangle q ∈ idealTriangle,
          g q = A.symm (extChartAt (𝓡∂ 2) (φ ⟨_, hp⟩) (φ ⟨_, hq⟩))) →
      (IsOrientationPreservingAt g p ↔ faceSign o φ (Manifold.planeToComplex p) = 1) := by
    intro p hp hpos A g hA hg
    set w := Manifold.planeToComplex p with hwdef
    have hw : w ∈ openComplexTriangle := planeToComplex_mem_openComplexTriangle hpos
    have hxp : φ (complexTriangle w) = φ ⟨_, hp⟩ := by
      rw [hwdef, complexTriangle_planeToComplex hp]
    obtain ⟨U, hU, hwU, hUT, -, hUc, hUi⟩ :=
      exists_isOpen_faceReading hc hi hw (mem_planarChart_source_self hc hi hw)
    set Φ : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ := Manifold.planeToComplex.toContinuousLinearEquiv
    set Λ : ℂ → ℂ := fun v => Manifold.planeToComplex (A.symm (Manifold.planeToComplex.symm v))
    have hΛi : Function.Injective Λ := fun a b e =>
      Manifold.planeToComplex.symm.injective (A.symm.injective (Manifold.planeToComplex.injective e))
    have hΛc : Continuous Λ := Manifold.planeToComplex.continuous.comp
      (A.symm.toContinuousLinearEquiv.continuous.comp Manifold.planeToComplex.symm.continuous)
    have e : Φ ∘ g ∘ Φ.symm =ᶠ[𝓝 w] Λ ∘ faceReading φ (φ (complexTriangle w)) := by
      have hlim : Tendsto Φ.symm (𝓝 w) (𝓝 p) := by
        have := Φ.symm.continuous.tendsto w
        rwa [show Φ.symm w = p from Manifold.planeToComplex.symm_apply_apply p] at this
      filter_upwards [hlim.eventually hg, hU.mem_nhds hwU] with v hv hvU
      have hq : planeToTriangle (Φ.symm v) ∈ idealTriangle :=
        planeToTriangle_mem_of_pos (planeToTriangle_pos_of_mem (hUT hvU))
      show Manifold.planeToComplex (g (Φ.symm v)) = Manifold.planeToComplex (A.symm
        (Manifold.planeToComplex.symm (Manifold.planarChart (𝓡∂ 2) _ (φ (complexTriangle v)))))
      rw [hv hq, Manifold.planarChart_apply, LinearIsometryEquiv.symm_apply_apply, hxp,
        complexTriangle_of_mem hq]
      rfl
    rw [← isOrientationPreservingAt_conj_iff Φ,
      show (Φ p : ℂ) = w from rfl,
      show IsOrientationPreservingAt (Φ ∘ g ∘ Φ.symm) w ↔
        Complex.localSign (Φ ∘ g ∘ Φ.symm) w = 1 by
          unfold Complex.localSign; split_ifs with h <;> norm_num [h],
      Complex.localSign_congr e,
      Complex.localSign_comp hU hUc hUi isOpen_univ hΛc.continuousOn hΛi.injOn hwU (mem_univ _)]
    have hΛ := localSign_planeToComplex_conj A.symm
      (faceReading φ (φ (complexTriangle w)) w)
    have hinv : LinearMap.det (A.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) *
        LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) = 1 := LinearEquiv.det_symm_mul_det A
    rw [faceSign, hxp]
    rw [hxp] at hΛ
    rcases (Classical.em (o.toFun (φ ⟨_, hp⟩) = planeOrientation)) with h | h
    · rw [Manifold.Orientation.sign_of_eq h, one_mul]
      have hd : 0 < LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) :=
        (_root_.Orientation.map_eq_iff_det_pos _ A hcard).1 (hA.trans h)
      rcases Complex.localSign_eq_one_or Λ (faceReading φ (φ ⟨_, hp⟩) w) with h' | h'
      · rw [h', one_mul]
      · rw [h'] at hΛ
        nlinarith
    · rw [Manifold.Orientation.sign_of_ne h]
      have hd : LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) < 0 :=
        (_root_.Orientation.map_eq_neg_iff_det_neg _ A hcard).1
          (hA.trans ((_root_.Orientation.eq_or_eq_neg _ _ hcard).resolve_left h))
      rcases Complex.localSign_eq_one_or Λ (faceReading φ (φ ⟨_, hp⟩) w) with h' | h'
      · rw [h'] at hΛ
        nlinarith
      · rw [h']
  constructor
  · intro h w hw
    have hp := planeToTriangle_mem_of_pos (planeToTriangle_pos_of_mem hw)
    obtain ⟨A, g, hA, hg, hop⟩ := h _ hp (planeToTriangle_pos_of_mem hw)
    have := (key _ hp (planeToTriangle_pos_of_mem hw) A g hA hg).1 hop
    rwa [LinearIsometryEquiv.apply_symm_apply] at this
  · intro h p hp hpos
    obtain ⟨A, hA⟩ : ∃ A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
        _root_.Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) A
          planeOrientation = o.toFun (φ ⟨_, hp⟩) := by
      let ω : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
          (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := o.toFun (φ ⟨_, hp⟩)
      change ∃ A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2), _ = ω
      rcases _root_.Orientation.eq_or_eq_neg ω planeOrientation hcard with e | e
      · refine ⟨LinearEquiv.refl ℝ _, ?_⟩
        rw [e, _root_.Orientation.map_refl]
        rfl
      · let R := ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).equiv
          ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) (Equiv.swap 0 1)
        refine ⟨R, ?_⟩
        rw [e]
        refine (_root_.Orientation.map_eq_neg_iff_det_neg _ R hcard).2 ?_
        rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
          Matrix.det_fin_two]
        have hR : ∀ i, R ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i) =
            (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (Equiv.swap 0 1 i) := fun i =>
          Module.Basis.equiv_apply _ i _ _
        simp only [LinearMap.toMatrix_apply, LinearEquiv.coe_coe, hR]
        simp
    refine ⟨A, fun q => A.symm (extChartAt (𝓡∂ 2) (φ ⟨_, hp⟩)
      (φ (complexTriangle (Manifold.planeToComplex q)))), hA, Eventually.of_forall fun q hq => by
        simp only [complexTriangle_planeToComplex hq], ?_⟩
    exact (key p hp hpos A _ hA (Eventually.of_forall fun q hq => by
      simp only [complexTriangle_planeToComplex hq])).2 (h _ (planeToComplex_mem_openComplexTriangle hpos))

/-- **A change of parameters.**  If `φ` is positively oriented and near `w'` the map `φ'` is `φ`
after the change of parameters `κ`, then `φ'` is positively oriented exactly when `κ` preserves
orientation at `w'`. -/
theorem isPositiveFaceMap_iff_localSign_change (hφ : IsPositiveFaceMap o φ) (hc : Continuous φ)
    (hi : InjOn (fun v => φ (complexTriangle v)) openComplexTriangle) (hc' : Continuous φ')
    (hi' : InjOn (fun v => φ' (complexTriangle v)) openComplexTriangle) {κ : ℂ → ℂ} {W : Set ℂ}
    (hW : IsOpen W) (hWT : W ⊆ openComplexTriangle) (hκc : ContinuousOn κ W) (hκi : InjOn κ W)
    (hκT : MapsTo κ W openComplexTriangle)
    (heq : ∀ w ∈ W, φ (complexTriangle (κ w)) = φ' (complexTriangle w)) {w' : ℂ} (hw' : w' ∈ W) :
    IsPositiveFaceMap o φ' ↔ Complex.localSign κ w' = 1 := by
  have hsame : φ (complexTriangle (κ w')) = φ' (complexTriangle w') := heq w' hw'
  obtain ⟨U, hU, hwU, -, -, hUc, hUi⟩ := exists_isOpen_faceReading hc hi (hκT hw')
    (mem_planarChart_source_self hc hi (hκT hw'))
  have e : faceReading φ' (φ' (complexTriangle w')) =ᶠ[𝓝 w']
      faceReading φ (φ (complexTriangle (κ w'))) ∘ κ := by
    filter_upwards [hW.mem_nhds hw'] with v hv
    simp only [faceReading, Function.comp_apply, hsame, heq v hv]
  have h1 := (isPositiveFaceMap_iff_faceSign hc hi).1 hφ _ (hκT hw')
  have h2 : faceSign o φ' w' = Complex.localSign κ w' := by
    rw [faceSign, Complex.localSign_congr e,
      Complex.localSign_comp hW hκc hκi hU hUc hUi hw' hwU, ← hsame, ← mul_assoc]
    rw [faceSign] at h1
    rw [h1, one_mul]
  rw [isPositiveFaceMap_iff_faceSign hc' hi', ← h2]
  exact ⟨fun h => h w' (hWT hw'),
    fun h w hw => (faceSign_eq o hc' hi' hw (hWT hw')).trans h⟩

end MarkedSurface
