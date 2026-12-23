/-
Thickenings of band germs over a surface, and regular band germs with given cores.
-/
import Canon.Lemmas.Analysis.SimpleZeros
import Canon.Lemmas.Skein.Fibred.HalfTwist
import Canon.Lemmas.Skein.Fibred.PositionStep
import Canon.Lemmas.Skein.BandPerturbation
import Canon.Lemmas.Skein.CoverTube

/-!
# Regular band germs with given cores

Let `p : M → F` be a fibred map from an oriented three-manifold to a surface and `b` a family
of bands whose cores have regular shadows.  This file turns the bands about their cores, without
moving the cores, until their vertical points are simple zeros of the twist function
(`Skein.Fibred.IsRegularGerm`).

A band `β` is first *thickened*: there is a map `Φ` of three variables `(s, t, r)`, smooth near
the axis `t = r = 0` and of period `1` in `s`, with `Φ (s, t, 0) = β (s, t)` and whose three
partial derivatives along the core have positive determinant in every fibre chart
(`Skein.Fibred.exists_thickening`).  It is built by pushing the band, in finitely many fibre
charts covering the core, along `r` times its normal in the chart cut off by a bump function;
since the fibre charts carry the standard orientation of space to the orientation of `M`, the
determinants in a common chart add up with positive factors.  The slices
`(s, t) ↦ Φ (s, t, θ t)` are band germs with the same core, and in a fibre chart the twist
function of the slice of slope `θ` is `a + θ b`, where the coefficients `a`, `b` have no common
zero.  Hence its zeros are simple for almost every `θ`
(`MeasureTheory.volume_setOf_exists_double_zero`), and this does not depend on the fibre chart.

## Main definitions

* `Skein.Fibred.tripleDet`: the determinant of the three partial derivatives of a map of three
  real variables into Euclidean three-space.
* `Skein.Fibred.IsThickening`, `Skein.Fibred.thicken`: thickenings of a band, and a thickening
  pushed in a fibre chart.
* `Skein.Fibred.windowNormal`: the normal of a band in a fibre chart, cut off over the chart.
* `Skein.Fibred.twistCoeff`: the coefficients of the twist function of the slices of a
  thickening.

## Main results

* `Skein.Fibred.IsFibreChart.det_fderiv_transition_pos`: transitions between fibre charts have
  positive Jacobian determinant.
* `Skein.Fibred.exists_thickening`: a band germ has a thickening with positive determinant.
* `Skein.Fibred.IsFibreChart.twistDet_eq_twistCoeff`: the twist function of a slice.
* `Skein.Fibred.IsFibreChart.deriv_twistDet_ne_zero_of_isFibreChart`: simple zeros of the twist
  function do not depend on the fibre chart.
* `Skein.Fibred.exists_isGermFamily_isRegularGerm`: a band germ is joined to a regular band germ
  with the same cores by a smooth family of band germs.
* `Skein.Fibred.exists_reaches_of_isBandFamily`: a framed link whose cores have regular shadows
  reaches a regular band germ with the same cores.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram Reidemeister

/-! ### The determinant of the three partial derivatives -/

/-- The determinant of the three partial derivatives at `x` of a map of three real variables into
Euclidean three-space. -/
def tripleDet (X : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (x : ℝ × ℝ × ℝ) : ℝ :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
    ![fderiv ℝ X x (1, 0, 0), fderiv ℝ X x (0, 1, 0), fderiv ℝ X x (0, 0, 1)]

/-- The determinant of the partial derivatives depends only on the germ of the map. -/
theorem tripleDet_congr {X Y : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {x : ℝ × ℝ × ℝ}
    (h : X =ᶠ[𝓝 x] Y) : tripleDet X x = tripleDet Y x := by
  rw [tripleDet, tripleDet, h.fderiv_eq]

/-- The determinant of the images of the standard basis vectors under a linear map of Euclidean
three-space is the determinant of the map. -/
theorem basisFun_det_apply_single_eq (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      (fun j => L (EuclideanSpace.single j (1 : ℝ))) = LinearMap.det L := by
  have h1 : (fun j => L (EuclideanSpace.single j (1 : ℝ))) =
      ⇑L ∘ ⇑(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
    funext j
    simp
  rw [h1, Module.Basis.det_comp, Module.Basis.det_self, mul_one]

/-- **Chain rule for the determinant of the partial derivatives.**  Composing with a map of
Euclidean three-space multiplies it by the Jacobian determinant of that map. -/
theorem tripleDet_comp {X : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : ℝ × ℝ × ℝ}
    (hX : DifferentiableAt ℝ X x) (hτ : DifferentiableAt ℝ τ (X x)) :
    tripleDet (fun y => τ (X y)) x =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        (fun j => fderiv ℝ τ (X x) (EuclideanSpace.single j (1 : ℝ))) * tripleDet X x := by
  have h1 : fderiv ℝ (fun y => τ (X y)) x = (fderiv ℝ τ (X x)).comp (fderiv ℝ X x) :=
    fderiv_comp x hτ hX
  have h2 : ![fderiv ℝ (fun y => τ (X y)) x (1, 0, 0), fderiv ℝ (fun y => τ (X y)) x (0, 1, 0),
      fderiv ℝ (fun y => τ (X y)) x (0, 0, 1)] =
      ⇑(fderiv ℝ τ (X x) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘
        ![fderiv ℝ X x (1, 0, 0), fderiv ℝ X x (0, 1, 0), fderiv ℝ X x (0, 0, 1)] := by
    funext j
    fin_cases j <;> simp [h1]
  rw [tripleDet, h2, Module.Basis.det_comp, tripleDet]
  congr 1
  exact (basisFun_det_apply_single_eq _).symm

/-- Adding to a map the third variable times a vector depending on the first variable adds to
the determinant of the partial derivatives at a point of the first axis the determinant of the
first two partial derivatives and the vector. -/
theorem tripleDet_add_smul {X : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {m : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ} (hX : DifferentiableAt ℝ X (s, 0, 0))
    (hm : DifferentiableAt ℝ m s) :
    tripleDet (fun y => X y + y.2.2 • m y.1) (s, 0, 0) = tripleDet X (s, 0, 0) +
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        ![fderiv ℝ X (s, 0, 0) (1, 0, 0), fderiv ℝ X (s, 0, 0) (0, 1, 0), m s] := by
  have h1 : HasFDerivAt (fun y : ℝ × ℝ × ℝ => y.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      ((s, 0, 0) : ℝ × ℝ × ℝ) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have h2 : HasFDerivAt (fun y : ℝ × ℝ × ℝ => m y.1)
      ((fderiv ℝ m s).comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) ((s, 0, 0) : ℝ × ℝ × ℝ) :=
    HasFDerivAt.comp (g := m) ((s, 0, 0) : ℝ × ℝ × ℝ) hm.hasFDerivAt hasFDerivAt_fst
  have h3 := hX.hasFDerivAt.add (h1.smul h2)
  have h4 : fderiv ℝ (fun y : ℝ × ℝ × ℝ => X y + y.2.2 • m y.1) (s, 0, 0) = _ := h3.fderiv
  rw [tripleDet, tripleDet, h4, basisFun_det_eq_inner_cross, basisFun_det_eq_inner_cross,
    basisFun_det_eq_inner_cross]
  simp [inner_add_right]

/-- If the determinant of the partial derivatives does not vanish, the derivative is
injective. -/
theorem injective_fderiv_of_tripleDet_ne_zero {X : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {x : ℝ × ℝ × ℝ} (h : tripleDet X x ≠ 0) : Injective (fderiv ℝ X x) := by
  have hli : LinearIndependent ℝ
      ![fderiv ℝ X x (1, 0, 0), fderiv ℝ X x (0, 1, 0), fderiv ℝ X x (0, 0, 1)] :=
    ((Module.Basis.is_basis_iff_det (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).2
      (isUnit_iff_ne_zero.2 h)).1
  rw [injective_iff_map_eq_zero]
  rintro ⟨v₁, v₂, v₃⟩ hv
  have hdec : ((v₁, v₂, v₃) : ℝ × ℝ × ℝ) =
      v₁ • ((1, 0, 0) : ℝ × ℝ × ℝ) + v₂ • ((0, 1, 0) : ℝ × ℝ × ℝ) +
        v₃ • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    simp
  rw [hdec, map_add, map_add, map_smul, map_smul, map_smul] at hv
  have h0 := Fintype.linearIndependent_iff.1 hli ![v₁, v₂, v₃] (by
    simpa [Fin.sum_univ_three] using hv)
  have e1 := h0 0
  have e2 := h0 1
  have e3 := h0 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at e1 e2 e3
  rw [e1, e2, e3]
  rfl

/-- Three vectors of space with nonzero determinant, the first of which is not vertical: the
horizontal part of the second or of the third is not parallel to that of the first. -/
theorem planeDet_ne_zero_or_of_det_ne_zero {A B C : EuclideanSpace ℝ (Fin 3)}
    (hdet : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![A, B, C] ≠ 0)
    (hA : shadowL A ≠ 0) :
    planeDet (shadowL A) (shadowL B) ≠ 0 ∨ planeDet (shadowL A) (shadowL C) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hP, hQ⟩ := hcon
  simp only [planeDet, shadowL_apply_zero, shadowL_apply_one] at hP hQ
  apply hdet
  rw [basisFun_det_eq_inner_cross, Knot.inner_eq_three]
  simp only [Knot.cross]
  have hR : B 0 * C 1 - B 1 * C 0 = 0 := by
    have hA' : A 0 ≠ 0 ∨ A 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hA
      ext i
      fin_cases i
      · simpa using hc.1
      · simpa using hc.2
    rcases hA' with h0 | h1
    · have : A 0 * (B 0 * C 1 - B 1 * C 0) = 0 := by linear_combination B 0 * hQ - C 0 * hP
      exact (mul_eq_zero.1 this).resolve_left h0
    · have : A 1 * (B 0 * C 1 - B 1 * C 0) = 0 := by linear_combination B 1 * hQ - C 1 * hP
      exact (mul_eq_zero.1 this).resolve_left h1
  simp
  linear_combination C 2 * hP - B 2 * hQ + A 2 * hR

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ ψ' : EuclideanSpace ℝ (Fin 3) → M}

/-! ### Fibre charts: transitions and differentials -/

/-- The transition between two fibre charts of the same map for the same orientation has
positive Jacobian determinant. -/
theorem IsFibreChart.det_fderiv_transition_pos (h : IsFibreChart o p e ψ)
    (h' : IsFibreChart o p e' ψ') {q : EuclideanSpace ℝ (Fin 3)} (hq : ψ q ∈ range ψ') :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ (fun q => fibreInv ψ' (ψ q)) q (EuclideanSpace.single j (1 : ℝ)) := by
  set τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q => fibreInv ψ' (ψ q)
    with hτdef
  have hτ : ContDiffAt ℝ ∞ τ q := h.contDiffAt_transition h' hq
  have hpres : (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.euclidean 3) τ q := by
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := ψ') (o'' := o)
      (h'.preserves (τ q)) ?_ (h'.contMDiff.mdifferentiable (by simp) (τ q))
      (hτ.differentiableAt (by simp)).mdifferentiableAt
    refine (h.preserves q).congr_of_eventuallyEq ?_
    filter_upwards [h.eventually_apply_transition h' hq] with q' hq'
    exact hq'.symm
  rwa [Manifold.Orientation.euclidean_preservesAt_iff_det_pos] at hpres

/-- A smooth map of the plane of parameters into the image of a fibre chart has injective
differential at a point exactly if the map read in the chart has. -/
theorem IsFibreChart.injective_mfderiv_iff (h : IsFibreChart o p e ψ) {g : ℝ × ℝ → M}
    {x : ℝ × ℝ} (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g x) (hx : g x ∈ range ψ) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I g x) ↔
      Injective (fderiv ℝ (fun y => fibreInv ψ (g y)) x) := by
  set Y : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun y => fibreInv ψ (g y) with hY
  have hYsm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ Y x :=
    (h.contMDiffAt_fibreInv hx).comp x hg
  have hYd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Y x :=
    hYsm.mdifferentiableAt (by simp)
  have hψ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (Y x) :=
    h.contMDiff.mdifferentiable (by simp) (Y x)
  have hev : g =ᶠ[𝓝 x] ψ ∘ Y := by
    filter_upwards [hg.continuousAt.preimage_mem_nhds (h.isOpen_range.mem_nhds hx)] with y hy
    exact (h.apply_fibreInv hy).symm
  have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) I g x =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (Y x)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Y x) := by
    rw [hev.mfderiv_eq]
    exact mfderiv_comp x hψ hYd
  have hinjψ := injective_mfderiv_of_preservesAt (h.preserves (Y x))
  have hval : ∀ v : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) I g x v =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (Y x) (fderiv ℝ Y x v) := by
    intro v
    rw [hcomp, mfderiv_eq_fderiv]
    rfl
  constructor
  · intro hi v w hvw
    apply hi
    rw [hval, hval, hvw]
  · intro hi v w hvw
    have h1 := hval v
    have h2 := hval w
    exact hi (hinjψ (h1.symm.trans (hvw.trans h2)))

/-! ### Thickenings of a band -/

/-- The map `Φ` of three variables is a thickening of the band `β` on the set `Ω`: the set `Ω`
is open, contains the first axis and is invariant under the unit translation of the first
variable; `Φ` is smooth at the points of `Ω`, has period `1` in the first variable, and on the
points of `Ω` in the plane of the first two variables it is the band. -/
def IsThickening (I : ModelWithCorners ℝ E H) (β : ℝ × ℝ → M) (Φ : ℝ × ℝ × ℝ → M)
    (Ω : Set (ℝ × ℝ × ℝ)) : Prop :=
  IsOpen Ω ∧ (∀ s : ℝ, ((s, 0, 0) : ℝ × ℝ × ℝ) ∈ Ω) ∧
  (∀ s t r : ℝ, ((s + 1, t, r) : ℝ × ℝ × ℝ) ∈ Ω ↔ ((s, t, r) : ℝ × ℝ × ℝ) ∈ Ω) ∧
  (∀ x ∈ Ω, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ x) ∧
  (∀ s t r : ℝ, Φ (s + 1, t, r) = Φ (s, t, r)) ∧
  ∀ s t : ℝ, ((s, t, 0) : ℝ × ℝ × ℝ) ∈ Ω → Φ (s, t, 0) = β (s, t)

open Classical in
/-- The map `Φ` of three variables pushed in the fibre chart `ψ`: the point of parameters
`(s, t, r)` is moved, in the chart, by `r` times the vector `m s`. -/
def thicken (ψ : EuclideanSpace ℝ (Fin 3) → M) (m : ℝ → EuclideanSpace ℝ (Fin 3))
    (Φ : ℝ × ℝ × ℝ → M) (x : ℝ × ℝ × ℝ) : M :=
  if m x.1 = 0 then Φ x else ψ (fibreInv ψ (Φ x) + x.2.2 • m x.1)

/-- Where the map takes its values in the image of the chart, the pushed map is given by the
formula in the chart. -/
theorem IsFibreChart.thicken_eq (h : IsFibreChart o p e ψ) {m : ℝ → EuclideanSpace ℝ (Fin 3)}
    {Φ : ℝ × ℝ × ℝ → M} {x : ℝ × ℝ × ℝ} (hx : Φ x ∈ range ψ) :
    thicken ψ m Φ x = ψ (fibreInv ψ (Φ x) + x.2.2 • m x.1) := by
  unfold thicken
  split_ifs with h0
  · rw [h0, smul_zero, add_zero, h.apply_fibreInv hx]
  · rfl

omit [TopologicalSpace M] in
/-- Away from the support of the vector the pushed map is the map. -/
theorem thicken_eventuallyEq (ψ : EuclideanSpace ℝ (Fin 3) → M)
    {m : ℝ → EuclideanSpace ℝ (Fin 3)} (Φ : ℝ × ℝ × ℝ → M) {x : ℝ × ℝ × ℝ}
    (hx : x.1 ∉ tsupport m) : thicken ψ m Φ =ᶠ[𝓝 x] Φ := by
  have h1 : {y : ℝ × ℝ × ℝ | y.1 ∉ tsupport m} ∈ 𝓝 x :=
    ((isClosed_tsupport m).isOpen_compl.preimage continuous_fst).mem_nhds hx
  filter_upwards [h1] with y hy
  have h2 : m y.1 = 0 := image_eq_zero_of_notMem_tsupport hy
  simp [thicken, h2]

/-- The topological support of a function of period `1` is invariant under the unit
translation. -/
theorem add_one_mem_tsupport_iff {V : Type*} [Zero V] {m : ℝ → V} (hm : ∀ s, m (s + 1) = m s)
    (s : ℝ) : s + 1 ∈ tsupport m ↔ s ∈ tsupport m := by
  have h1 : m ∘ (Homeomorph.addRight (1 : ℝ)) = m := funext fun s => hm s
  have h2 := tsupport_comp_eq_preimage m (Homeomorph.addRight (1 : ℝ))
  rw [h1] at h2
  conv_rhs => rw [h2]
  rfl

/-- **Pushing a thickening in a fibre chart.**  A thickening of a band, pushed in a fibre chart
by a smooth vector of period `1` whose support lies over the chart, is a thickening on a smaller
set. -/
theorem IsThickening.thicken {β : ℝ × ℝ → M} {Φ : ℝ × ℝ × ℝ → M} {Ω : Set (ℝ × ℝ × ℝ)}
    (hΦ : IsThickening I β Φ Ω) (h : IsFibreChart o p e ψ)
    {m : ℝ → EuclideanSpace ℝ (Fin 3)} (hm : ContDiff ℝ ∞ m) (hmper : ∀ s, m (s + 1) = m s)
    (hmW : ∀ s ∈ tsupport m, β (s, 0) ∈ range ψ) :
    IsThickening I β (Fibred.thicken ψ m Φ)
      (Ω ∩ {x : ℝ × ℝ × ℝ | x.1 ∈ tsupport m → Φ x ∈ range ψ}) := by
  obtain ⟨hΩ, hcore, hΩper, hsm, hper, hzero⟩ := hΦ
  have hcontOn : ContinuousOn Φ Ω := fun x hx => (hsm x hx).continuousAt.continuousWithinAt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : Ω ∩ {x : ℝ × ℝ × ℝ | x.1 ∈ tsupport m → Φ x ∈ range ψ} =
        (Ω ∩ {x : ℝ × ℝ × ℝ | x.1 ∉ tsupport m}) ∪ (Ω ∩ Φ ⁻¹' range ψ) := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_union, mem_preimage]
      tauto
    rw [h1]
    exact (hΩ.inter ((isClosed_tsupport m).isOpen_compl.preimage continuous_fst)).union
      (hcontOn.isOpen_inter_preimage hΩ h.isOpen_range)
  · intro s
    refine ⟨hcore s, fun hs => ?_⟩
    show Φ (s, 0, 0) ∈ range ψ
    rw [hzero s 0 (hcore s)]
    exact hmW s hs
  · intro s t r
    simp only [mem_inter_iff, mem_ofPred_eq]
    rw [hΩper, hper, add_one_mem_tsupport_iff hmper]
  · rintro x ⟨hxΩ, hx⟩
    by_cases hxs : x.1 ∈ tsupport m
    · have hxr : Φ x ∈ range ψ := hx hxs
      have hev : ∀ᶠ y in 𝓝 x, Φ y ∈ range ψ :=
        (hsm x hxΩ).continuousAt.preimage_mem_nhds (h.isOpen_range.mem_nhds hxr)
      have hform : Fibred.thicken ψ m Φ =ᶠ[𝓝 x]
          fun y => ψ (fibreInv ψ (Φ y) + y.2.2 • m y.1) := by
        filter_upwards [hev] with y hy
        exact h.thicken_eq hy
      refine ContMDiffAt.congr_of_eventuallyEq ?_ hform
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
          (fun y => fibreInv ψ (Φ y)) x := (h.contMDiffAt_fibreInv hxr).comp x (hsm x hxΩ)
      have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
          (fun y : ℝ × ℝ × ℝ => y.2.2 • m y.1) x :=
        ((contDiff_snd.snd).smul (hm.comp contDiff_fst)).contMDiff.contMDiffAt
      exact h.contMDiff.contMDiffAt.comp x (h1.add h2)
    · exact (hsm x hxΩ).congr_of_eventuallyEq (thicken_eventuallyEq ψ Φ hxs)
  · intro s t r
    simp only [Fibred.thicken]
    rw [hmper, hper]
  · rintro s t ⟨hΩ', hx⟩
    by_cases hms : m s = 0
    · simp [Fibred.thicken, hms, hzero s t hΩ']
    · have hs : s ∈ tsupport m := subset_tsupport m hms
      rw [h.thicken_eq (hx hs), zero_smul, add_zero, h.apply_fibreInv (hx hs)]
      exact hzero s t hΩ'

omit [TopologicalSpace M] in
/-- Away from the support of the vector, pushing a map in a fibre chart does not change the
determinant of its partial derivatives read in a fibre chart. -/
theorem tripleDet_thicken_of_notMem (ψ ψ' : EuclideanSpace ℝ (Fin 3) → M)
    {m : ℝ → EuclideanSpace ℝ (Fin 3)} (Φ : ℝ × ℝ × ℝ → M) {s : ℝ} (hs : s ∉ tsupport m) :
    tripleDet (fun x => fibreInv ψ' (thicken ψ m Φ x)) (s, 0, 0) =
      tripleDet (fun x => fibreInv ψ' (Φ x)) (s, 0, 0) := by
  refine tripleDet_congr ?_
  have hx : ((s, 0, 0) : ℝ × ℝ × ℝ).1 ∉ tsupport m := hs
  filter_upwards [thicken_eventuallyEq ψ Φ hx] with y hy
  rw [hy]

/-- **The determinant of a pushed thickening.**  Pushing a thickening of a band in a fibre chart
`ψ` by the vector `m` adds to the determinant of its partial derivatives at a point of the core,
read in a fibre chart `ψ'`, a positive multiple of the determinant of the two partial derivatives
of the band read in `ψ` and of the vector. -/
theorem IsThickening.tripleDet_thicken {β : ℝ × ℝ → M} {Φ : ℝ × ℝ × ℝ → M}
    {Ω : Set (ℝ × ℝ × ℝ)} (hΦ : IsThickening I β Φ Ω) (h : IsFibreChart o p e ψ)
    (h' : IsFibreChart o p e' ψ') {m : ℝ → EuclideanSpace ℝ (Fin 3)} (hm : ContDiff ℝ ∞ m)
    {s : ℝ} (hs : β (s, 0) ∈ range ψ) (hs' : β (s, 0) ∈ range ψ') :
    ∃ κ : ℝ, 0 < κ ∧ tripleDet (fun x => fibreInv ψ' (Fibred.thicken ψ m Φ x)) (s, 0, 0) =
      tripleDet (fun x => fibreInv ψ' (Φ x)) (s, 0, 0) + κ *
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
          ![fderiv ℝ (fun y => fibreInv ψ (β y)) (s, 0) (1, 0),
            fderiv ℝ (fun y => fibreInv ψ (β y)) (s, 0) (0, 1), m s] := by
  obtain ⟨hΩ, hcore, hΩper, hsm, hper, hzero⟩ := hΦ
  set x : ℝ × ℝ × ℝ := (s, 0, 0) with hxdef
  have hxΩ : x ∈ Ω := hcore s
  have hΦx : Φ x = β (s, 0) := hzero s 0 hxΩ
  have hxr : Φ x ∈ range ψ := by rw [hΦx]; exact hs
  have hev : ∀ᶠ y in 𝓝 x, Φ y ∈ range ψ :=
    (hsm x hxΩ).continuousAt.preimage_mem_nhds (h.isOpen_range.mem_nhds hxr)
  set X : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun y => fibreInv ψ (Φ y) with hX
  have hXsm : ContDiffAt ℝ ∞ X x :=
    contMDiffAt_iff_contDiffAt.1 ((h.contMDiffAt_fibreInv hxr).comp x (hsm x hxΩ))
  have hXd : DifferentiableAt ℝ X x := hXsm.differentiableAt (by simp)
  set X₁ : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun y => X y + y.2.2 • m y.1 with hX₁
  have hmd : DifferentiableAt ℝ m s := (hm.differentiable (by simp)).differentiableAt
  have hX₁d : DifferentiableAt ℝ X₁ x := by
    have h1 : DifferentiableAt ℝ (fun y : ℝ × ℝ × ℝ => y.2.2) x := differentiableAt_snd.snd
    have h2 : DifferentiableAt ℝ (fun y : ℝ × ℝ × ℝ => m y.1) x :=
      DifferentiableAt.comp (g := m) x hmd differentiableAt_fst
    exact hXd.add (h1.smul h2)
  set τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q => fibreInv ψ' (ψ q)
    with hτ
  have hX₁x : X₁ x = X x := by simp [hX₁, hxdef]
  have hq : ψ (X x) ∈ range ψ' := by
    rw [hX, h.apply_fibreInv hxr, hΦx]
    exact hs'
  have hτd : DifferentiableAt ℝ τ (X x) :=
    (h.contDiffAt_transition h' hq).differentiableAt (by simp)
  have e1 : (fun y => fibreInv ψ' (Fibred.thicken ψ m Φ y)) =ᶠ[𝓝 x] fun y => τ (X₁ y) := by
    filter_upwards [hev] with y hy
    rw [h.thicken_eq hy]
  have e2 : (fun y => fibreInv ψ' (Φ y)) =ᶠ[𝓝 x] fun y => τ (X y) := by
    filter_upwards [hev] with y hy
    simp only [hτ, hX]
    rw [h.apply_fibreInv hy]
  -- the partial derivatives of the thickening along the band
  set j : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ)) with hj
  have hjx : j (s, 0) = x := by simp [hj, hxdef]
  have hband : (fun y => fibreInv ψ (β y)) =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] X ∘ j := by
    have hmem : j ⁻¹' Ω ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
      j.continuous.continuousAt.preimage_mem_nhds (hΩ.mem_nhds (by rw [hjx]; exact hxΩ))
    filter_upwards [hmem] with y hy
    have hy' : ((y.1, y.2, 0) : ℝ × ℝ × ℝ) ∈ Ω := hy
    simp only [Function.comp_apply, hX]
    have : j y = (y.1, y.2, 0) := by simp [hj]
    rw [this, hzero y.1 y.2 hy']
  have hfd : fderiv ℝ (fun y => fibreInv ψ (β y)) (s, 0) = (fderiv ℝ X x).comp j := by
    rw [hband.fderiv_eq, fderiv_comp _ (by rw [hjx]; exact hXd) j.differentiableAt, hjx,
      j.fderiv]
  have hA : fderiv ℝ (fun y => fibreInv ψ (β y)) (s, 0) (1, 0) = fderiv ℝ X x (1, 0, 0) := by
    rw [hfd]
    simp [hj]
  have hB : fderiv ℝ (fun y => fibreInv ψ (β y)) (s, 0) (0, 1) = fderiv ℝ X x (0, 1, 0) := by
    rw [hfd]
    simp [hj]
  refine ⟨_, h.det_fderiv_transition_pos h' hq, ?_⟩
  rw [tripleDet_congr e1, tripleDet_congr e2, tripleDet_comp hX₁d (by rw [hX₁x]; exact hτd),
    tripleDet_comp hXd hτd, hX₁x, hA, hB]
  have hadd := tripleDet_add_smul (X := X) (m := m) (s := s) hXd hmd
  rw [show tripleDet X₁ x = _ from hadd]
  ring

/-! ### The normal of a band over a window of a fibre chart -/

/-- The images of the two coordinate vectors under an injective linear map of the plane into
space have a nonzero cross product. -/
theorem cross_ne_zero_of_injective {L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hL : Injective L) : Knot.cross (L (1, 0)) (L (0, 1)) ≠ 0 := by
  intro h0
  have h1 := Knot.cross_cross_self (L (1, 0)) (L (0, 1))
  have hz : Knot.cross (L (1, 0)) (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
    ext i
    fin_cases i <;> simp [Knot.cross]
  rw [h0, hz] at h1
  have h2 : L (⟪L (1, 0), L (0, 1)⟫_ℝ, -⟪L (1, 0), L (1, 0)⟫_ℝ) = L 0 := by
    have hdec : ((⟪L (1, 0), L (0, 1)⟫_ℝ, -⟪L (1, 0), L (1, 0)⟫_ℝ) : ℝ × ℝ) =
        ⟪L (1, 0), L (0, 1)⟫_ℝ • ((1, 0) : ℝ × ℝ) +
          (-⟪L (1, 0), L (1, 0)⟫_ℝ) • ((0, 1) : ℝ × ℝ) := by
      simp
    rw [hdec, map_add, map_smul, map_smul, map_zero, neg_smul, ← sub_eq_add_neg]
    exact h1.symm
  have h3 := congrArg Prod.snd (hL h2)
  have h4 : ⟪L (1, 0), L (1, 0)⟫_ℝ = 0 := by simpa using h3
  have h5 : L (1, 0) = L 0 := by
    rw [map_zero]
    exact inner_self_eq_zero.1 h4
  have h6 := congrArg Prod.fst (hL h5)
  simp at h6

section Window

variable (p e ψ) (x₀ : EuclideanSpace ℝ (Fin 2)) (β : ℝ × ℝ → M)

/-- The normal of the band `β` read in the fibre chart `ψ`, the cross product of its two partial
derivatives along the core, cut off by a bump function of the shadow of the core in the base
chart about `x₀`. -/
def windowNormal (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  cutAlong p e (bumpIn x₀) (fun s => β (s, 0)) s •
    Knot.cross (fderiv ℝ (fun y => fibreInv ψ (β y)) (s, 0) (1, 0))
      (fderiv ℝ (fun y => fibreInv ψ (β y)) (s, 0) (0, 1))

variable {p e ψ x₀ β}

omit [TopologicalSpace M] in
/-- The cut-off normal of a band of period `1` has period `1`. -/
theorem windowNormal_add_one (hper : ∀ s t, β (s + 1, t) = β (s, t)) (s : ℝ) :
    windowNormal p e ψ x₀ β (s + 1) = windowNormal p e ψ x₀ β s := by
  have h1 : (fun y : ℝ × ℝ => fibreInv ψ (β (y + (1, 0)))) = fun y => fibreInv ψ (β y) := by
    funext y
    have : y + ((1, 0) : ℝ × ℝ) = (y.1 + 1, y.2) := by ext <;> simp
    rw [this, hper]
  have h2 : fderiv ℝ (fun y => fibreInv ψ (β y)) (s + 1, 0) =
      fderiv ℝ (fun y => fibreInv ψ (β y)) (s, 0) := by
    have h3 := fderiv_comp_add_right (𝕜 := ℝ) (f := fun y => fibreInv ψ (β y))
      (x := ((s, 0) : ℝ × ℝ))
      ((1, 0) : ℝ × ℝ)
    rw [h1] at h3
    rw [h3]
    congr 1
    ext <;> simp
  unfold windowNormal
  rw [h2, cutAlong_congr (σ := fun s => β (s, 0)) (hper s 0)]

/-- The cut-off normal of a band is smooth. -/
theorem IsFibreChart.contDiff_windowNormal [T2Space F] (h : IsFibreChart o p e ψ)
    (hp : IsFibred o p) (hβ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ β)
    (hint : ∀ s, I.IsInteriorPoint (β (s, 0))) : ContDiff ℝ ∞ (windowNormal p e ψ x₀ β) := by
  have hι : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun s : ℝ => ((s, 0) : ℝ × ℝ) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  refine h.contDiff_cutAlong_smul hp (σ := fun s => β (s, 0)) (hβ.comp hι) hint
    (f := bumpIn x₀) (bumpIn x₀).contDiff (x₀ := x₀) (r := 7 / 4)
    (fun _ hx => (bumpIn x₀).zero_of_le_dist hx.le) (fun s hs => ?_)
  have hx : β (s, 0) ∈ range ψ := h.mem_range _ (hint s) hs
  have hY : ContDiffAt ℝ ∞ (fun y => fibreInv ψ (β y)) ((s, 0) : ℝ × ℝ) :=
    h.contDiffAt_fibreInv_comp hβ hx
  have hfd : ContDiffAt ℝ ∞ (fun s' : ℝ => fderiv ℝ (fun y => fibreInv ψ (β y)) (s', 0)) s :=
    ContDiffAt.comp (g := fderiv ℝ (fun y => fibreInv ψ (β y))) s
      (hY.fderiv_right (m := ∞) (by simp))
      ((contDiff_id.prodMk contDiff_const).contDiffAt)
  have hA : ∀ v : ℝ × ℝ, ContDiffAt ℝ ∞
      (fun s' : ℝ => fderiv ℝ (fun y => fibreInv ψ (β y)) (s', 0) v) s :=
    fun v => hfd.clm_apply contDiffAt_const
  have hc : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      Knot.cross z.1 z.2 := Knot.contDiff_cross contDiff_fst contDiff_snd
  exact ContDiffAt.comp (g := fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
    Knot.cross z.1 z.2) s hc.contDiffAt ((hA (1, 0)).prodMk (hA (0, 1)))

/-- The support of the cut-off normal of a band lies over the fibre chart. -/
theorem IsFibreChart.mem_range_of_mem_tsupport_windowNormal [T2Space F]
    (h : IsFibreChart o p e ψ) (hp : IsFibred o p) (hβ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ β)
    (hint : ∀ s, I.IsInteriorPoint (β (s, 0))) {s : ℝ}
    (hs : s ∈ tsupport (windowNormal p e ψ x₀ β)) : β (s, 0) ∈ range ψ := by
  have hι : Continuous fun s : ℝ => ((s, 0) : ℝ × ℝ) := by fun_prop
  have hcont : Continuous fun s => p (β (s, 0)) :=
    hp.continuous_comp (hβ.continuous.comp hι) hint
  have hclosed : IsClosed {s : ℝ | p (β (s, 0)) ∈ chartDisc e x₀ (7 / 4)} :=
    (h.isClosed_chartDisc x₀ (7 / 4)).preimage hcont
  have hsub : tsupport (windowNormal p e ψ x₀ β) ⊆
      {s : ℝ | p (β (s, 0)) ∈ chartDisc e x₀ (7 / 4)} := by
    refine closure_minimal (fun s hs => ?_) hclosed
    have h1 : cutAlong p e (bumpIn x₀) (fun s => β (s, 0)) s ≠ 0 := by
      intro h0
      apply hs
      simp [windowNormal, h0]
    obtain ⟨h2, h3⟩ := mem_source_of_cutAlong_ne_zero h1
    refine h.mem_chartDisc_iff.2 ⟨h2, ?_⟩
    by_contra hcon
    exact h3 ((bumpIn x₀).zero_of_le_dist (not_le.1 hcon).le)
  exact h.mem_range _ (hint s) (h.mem_chartDisc_iff.1 (hsub hs)).1

/-- The determinant of the two partial derivatives of a band along its core, read in a fibre
chart, and of its cut-off normal is nonnegative, and positive where the cut-off does not
vanish. -/
theorem IsFibreChart.det_windowNormal (h : IsFibreChart o p e ψ)
    (hβ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ β) {s : ℝ}
    (hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I β (s, 0))) (hs : β (s, 0) ∈ range ψ) :
    0 ≤ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        ![fderiv ℝ (fun y => fibreInv ψ (β y)) (s, 0) (1, 0),
          fderiv ℝ (fun y => fibreInv ψ (β y)) (s, 0) (0, 1), windowNormal p e ψ x₀ β s] ∧
      (cutAlong p e (bumpIn x₀) (fun s => β (s, 0)) s ≠ 0 →
        0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
          ![fderiv ℝ (fun y => fibreInv ψ (β y)) (s, 0) (1, 0),
            fderiv ℝ (fun y => fibreInv ψ (β y)) (s, 0) (0, 1), windowNormal p e ψ x₀ β s]) := by
  have hne := cross_ne_zero_of_injective
    ((h.injective_mfderiv_iff hβ.contMDiffAt hs).1 hinj)
  have hpos := real_inner_self_pos.2 hne
  have hρ : 0 ≤ cutAlong p e (bumpIn x₀) (fun s => β (s, 0)) s := by
    unfold cutAlong
    split_ifs
    · exact (bumpIn x₀).nonneg
    · exact le_rfl
  rw [basisFun_det_eq_inner_cross, windowNormal, inner_smul_right]
  exact ⟨mul_nonneg hρ hpos.le, fun h0 => mul_pos (lt_of_le_of_ne hρ (Ne.symm h0)) hpos⟩

end Window

/-! ### Existence of a thickening with positive determinant -/

omit [IsManifold I ∞ M] in
/-- The band itself, constant in the third variable, is a thickening. -/
theorem isThickening_band {β : ℝ × ℝ → M} (hβ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ β)
    (hper : ∀ s t, β (s + 1, t) = β (s, t)) :
    IsThickening I β (fun x : ℝ × ℝ × ℝ => β (x.1, x.2.1)) univ :=
  ⟨isOpen_univ, fun _ => mem_univ _, fun _ _ _ => Iff.rfl,
    fun _ _ => (hβ.comp (contDiff_fst.prodMk contDiff_snd.fst).contMDiff).contMDiffAt,
    fun s t _ => hper s t, fun _ _ _ => rfl⟩

/-- The determinant of the partial derivatives of a band, constant in the third variable, read in
a fibre chart, vanishes. -/
theorem IsFibreChart.tripleDet_band (h : IsFibreChart o p e ψ) {β : ℝ × ℝ → M}
    (hβ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ β) {s : ℝ} (hs : β (s, 0) ∈ range ψ) :
    tripleDet (fun x : ℝ × ℝ × ℝ => fibreInv ψ (β (x.1, x.2.1))) (s, 0, 0) = 0 := by
  set π : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) with hπ
  have hπx : π (s, 0, 0) = (s, 0) := by simp [hπ]
  have hY : DifferentiableAt ℝ (fun y => fibreInv ψ (β y)) (π (s, 0, 0)) := by
    rw [hπx]
    exact (h.contDiffAt_fibreInv_comp hβ hs).differentiableAt (by simp)
  have h1 : fderiv ℝ (fun x : ℝ × ℝ × ℝ => fibreInv ψ (β (x.1, x.2.1))) (s, 0, 0) =
      (fderiv ℝ (fun y => fibreInv ψ (β y)) (π (s, 0, 0))).comp π := by
    have h2 := fderiv_comp ((s, 0, 0) : ℝ × ℝ × ℝ) hY π.differentiableAt
    rw [π.fderiv] at h2
    exact h2
  have h3 : fderiv ℝ (fun x : ℝ × ℝ × ℝ => fibreInv ψ (β (x.1, x.2.1))) (s, 0, 0) (0, 0, 1) =
      0 := by
    have hz : π ((0 : ℝ), (0 : ℝ), (1 : ℝ)) = 0 := by
      simp [hπ]
    rw [h1, ContinuousLinearMap.comp_apply, hz, map_zero]
  rw [tripleDet, h3, basisFun_det_eq_inner_cross, inner_zero_right]

/-- **Thickenings with nonnegative determinant.**  Given a fibre chart and a centre for every
real number, a band germ has, for every finite set of real numbers, a thickening whose partial
derivatives along the core have nonnegative determinant in every fibre chart, and positive
determinant at the parameters where the cut-off of one of the charts of the finite set does not
vanish. -/
theorem exists_isThickening_of_finset [T2Space F] (hp : IsFibred o p) {β : ℝ × ℝ → M}
    (hβ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ β) (hper : ∀ s t, β (s + 1, t) = β (s, t))
    (hinj : ∀ s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I β (s, 0)))
    (hint : ∀ s, I.IsInteriorPoint (β (s, 0)))
    {e : ℝ → OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : ℝ → EuclideanSpace ℝ (Fin 3) → M} (hch : ∀ a, IsFibreChart o p (e a) (ψ a))
    (x₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : Finset ℝ) :
    ∃ (Φ : ℝ × ℝ × ℝ → M) (Ω : Set (ℝ × ℝ × ℝ)), IsThickening I β Φ Ω ∧
      (∀ s e' ψ', IsFibreChart o p e' ψ' → β (s, 0) ∈ range ψ' →
        0 ≤ tripleDet (fun x => fibreInv ψ' (Φ x)) (s, 0, 0)) ∧
      ∀ a ∈ t, ∀ s, cutAlong p (e a) (bumpIn (x₀ a)) (fun s => β (s, 0)) s ≠ 0 →
        ∀ e' ψ', IsFibreChart o p e' ψ' → β (s, 0) ∈ range ψ' →
          0 < tripleDet (fun x => fibreInv ψ' (Φ x)) (s, 0, 0) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨_, _, isThickening_band hβ hper, fun s e' ψ' h' hs' => ?_, fun a ha => ?_⟩
    · rw [h'.tripleDet_band hβ hs']
    · simp at ha
  | insert a t ha ih =>
    obtain ⟨Φ, Ω, hΦ, hnn, hpos⟩ := ih
    set m := windowNormal p (e a) (ψ a) (x₀ a) β with hm
    have hmsm : ContDiff ℝ ∞ m := (hch a).contDiff_windowNormal hp hβ hint
    have hmW : ∀ s ∈ tsupport m, β (s, 0) ∈ range (ψ a) := fun s hs =>
      (hch a).mem_range_of_mem_tsupport_windowNormal hp hβ hint hs
    have key : ∀ s e' ψ', IsFibreChart o p e' ψ' → β (s, 0) ∈ range ψ' →
        tripleDet (fun x => fibreInv ψ' (Φ x)) (s, 0, 0) ≤
            tripleDet (fun x => fibreInv ψ' (thicken (ψ a) m Φ x)) (s, 0, 0) ∧
          (cutAlong p (e a) (bumpIn (x₀ a)) (fun s => β (s, 0)) s ≠ 0 →
            tripleDet (fun x => fibreInv ψ' (Φ x)) (s, 0, 0) <
              tripleDet (fun x => fibreInv ψ' (thicken (ψ a) m Φ x)) (s, 0, 0)) := by
      intro s e' ψ' h' hs'
      by_cases hs : β (s, 0) ∈ range (ψ a)
      · obtain ⟨κ, hκ, heq⟩ := hΦ.tripleDet_thicken (hch a) h' hmsm hs hs'
        obtain ⟨hd0, hd1⟩ := (hch a).det_windowNormal (x₀ := x₀ a) hβ (hinj s) hs
        rw [heq]
        exact ⟨le_add_of_nonneg_right (mul_nonneg hκ.le hd0),
          fun h0 => lt_add_of_pos_right _ (mul_pos hκ (hd1 h0))⟩
      · have hs2 : s ∉ tsupport m := fun h0 => hs (hmW s h0)
        rw [tripleDet_thicken_of_notMem (ψ a) ψ' Φ hs2]
        refine ⟨le_rfl, fun h0 => ?_⟩
        exact absurd ((hch a).mem_range _ (hint s) (mem_source_of_cutAlong_ne_zero h0).1) hs
    refine ⟨_, _, hΦ.thicken (hch a) hmsm (windowNormal_add_one hper) hmW,
      fun s e' ψ' h' hs' => (hnn s e' ψ' h' hs').trans (key s e' ψ' h' hs').1,
      fun a' ha' s hρ e' ψ' h' hs' => ?_⟩
    rcases Finset.mem_insert.1 ha' with rfl | ha''
    · exact lt_of_le_of_lt (hnn s e' ψ' h' hs') ((key s e' ψ' h' hs').2 hρ)
    · exact lt_of_lt_of_le (hpos a' ha'' s hρ e' ψ' h' hs') (key s e' ψ' h' hs').1

/-- **A thickening of a band germ.**  A band germ over a fibred map has a thickening: a map
`Φ` of three variables, smooth on a tube `|t|, |r| < δ` and of period `1` in the first variable,
which in the plane of the first two variables is the band and whose three partial derivatives
along the core have positive determinant in every fibre chart. -/
theorem exists_thickening [T2Space F] (hp : IsFibred o p) {β : ℝ × ℝ → M}
    (hβ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ β) (hper : ∀ s t, β (s + 1, t) = β (s, t))
    (hinj : ∀ s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I β (s, 0)))
    (hint : ∀ s, I.IsInteriorPoint (β (s, 0))) :
    ∃ (Φ : ℝ × ℝ × ℝ → M) (δ : ℝ), 0 < δ ∧
      (∀ x : ℝ × ℝ × ℝ, |x.2.1| < δ → |x.2.2| < δ → ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ x) ∧
      (∀ s t r, Φ (s + 1, t, r) = Φ (s, t, r)) ∧
      (∀ s t, |t| < δ → Φ (s, t, 0) = β (s, t)) ∧
      ∀ s e ψ, IsFibreChart o p e ψ → β (s, 0) ∈ range ψ →
        0 < tripleDet (fun x => fibreInv ψ (Φ x)) (s, 0, 0) := by
  choose e ψ hch hsrc using fun a : ℝ => hp (β (a, 0)) (hint a)
  set x₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun a => e a (p (β (a, 0))) with hx₀
  set ρ : ℝ → ℝ → ℝ := fun a s => cutAlong p (e a) (bumpIn (x₀ a)) (fun s => β (s, 0)) s with hρ
  have hι : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun s : ℝ => ((s, 0) : ℝ × ℝ) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have hρcont : ∀ a, Continuous (ρ a) := by
    intro a
    have h1 := (hch a).contDiff_cutAlong_smul hp (σ := fun s => β (s, 0)) (hβ.comp hι) hint
      (f := bumpIn (x₀ a)) (bumpIn (x₀ a)).contDiff (x₀ := x₀ a) (r := 7 / 4)
      (fun _ hx => (bumpIn (x₀ a)).zero_of_le_dist hx.le) (B := fun _ => (1 : ℝ))
      (fun _ _ => contDiffAt_const)
    have h2 : ρ a = fun s => cutAlong p (e a) (bumpIn (x₀ a)) (fun s => β (s, 0)) s • (1 : ℝ) := by
      funext s
      simp [hρ]
    rw [h2]
    exact h1.continuous
  have hρa : ∀ a, ρ a a = 1 := by
    intro a
    simp only [hρ]
    rw [cutAlong_of_mem (hsrc a)]
    exact (bumpIn (x₀ a)).one_of_mem_closedBall (by
      rw [hx₀]
      exact Metric.mem_closedBall_self (by norm_num [bumpIn]))
  have hρper : ∀ a s, ρ a (s + 1) = ρ a s := fun a s =>
    cutAlong_congr (σ := fun s => β (s, 0)) (hper s 0)
  obtain ⟨t, -, ht⟩ := isCompact_Icc.elim_nhds_subcover (fun a => {s | ρ a s ≠ 0})
    (fun a (_ : a ∈ Icc (0 : ℝ) 1) =>
      (isOpen_ne_fun (hρcont a) continuous_const).mem_nhds (by simp [hρa a]))
  obtain ⟨Φ, Ω, hΦ, hnn, hpos⟩ := exists_isThickening_of_finset hp hβ hper hinj hint hch x₀ t
  obtain ⟨hΩ, hcore, hΩper, hsm, hperΦ, hzero⟩ := hΦ
  have hK : IsCompact ((fun s : ℝ => ((s, 0, 0) : ℝ × ℝ × ℝ)) '' Icc 0 1) :=
    isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_thickening_subset_open hΩ (by
    rintro _ ⟨s, -, rfl⟩
    exact hcore s)
  have hfract : ∀ s : ℝ, Int.fract s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have hmemΩ : ∀ x : ℝ × ℝ × ℝ, |x.2.1| < δ → |x.2.2| < δ → x ∈ Ω := by
    rintro ⟨s, t, r⟩ ht hr
    have h1 : ((Int.fract s, t, r) : ℝ × ℝ × ℝ) ∈ Ω := by
      apply hδΩ
      rw [Metric.mem_thickening_iff]
      refine ⟨(Int.fract s, 0, 0), ⟨Int.fract s, hfract s, rfl⟩, ?_⟩
      rw [Prod.dist_eq, Prod.dist_eq]
      simp only [dist_self, Real.dist_eq, sub_zero]
      exact max_lt hδ (max_lt ht hr)
    have hP : Function.Periodic (fun s : ℝ => ((s, t, r) : ℝ × ℝ × ℝ) ∈ Ω) 1 := fun s =>
      propext (hΩper s t r)
    have h2 := hP.int_mul ⌊s⌋ (Int.fract s)
    simp only [mul_one, Int.fract_add_floor] at h2
    exact h2.mpr h1
  refine ⟨Φ, δ, hδ, fun x h1 h2 => hsm x (hmemΩ x h1 h2), hperΦ,
    fun s t ht => hzero s t (hmemΩ (s, t, 0) ht (by simpa using hδ)),
    fun s e' ψ' h' hs' => ?_⟩
  obtain ⟨a, hat, has⟩ := mem_iUnion₂.1 (ht (hfract s))
  have has' : ρ a (Int.fract s) ≠ 0 := has
  have hP : Function.Periodic (ρ a) 1 := hρper a
  have h2 := hP.int_mul ⌊s⌋ (Int.fract s)
  simp only [mul_one, Int.fract_add_floor] at h2
  have has'' : ρ a s ≠ 0 := by
    rw [h2]
    exact has'
  exact hpos a hat s has'' e' ψ' h' hs'

/-! ### The twist function of a sheared thickening -/

/-- The linear embedding `(s, t) ↦ (s, t, θ t)` of the plane of parameters of a band into the
space of parameters of a thickening. -/
def shearL (θ : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (θ • ContinuousLinearMap.snd ℝ ℝ ℝ))

/-- The values of the shear embedding. -/
theorem shearL_apply (θ : ℝ) (q : ℝ × ℝ) : shearL θ q = (q.1, q.2, θ * q.2) := by
  simp [shearL]

/-- The shear embedding is injective. -/
theorem injective_shearL (θ : ℝ) : Injective (shearL θ) := fun q q' h => by
  rw [shearL_apply, shearL_apply] at h
  exact Prod.ext (congrArg (fun x : ℝ × ℝ × ℝ => x.1) h)
    (congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) h)

/-- The map `(s, t) ↦ (s, t, ϑ s * t)` of the plane of parameters of a band into the space of
parameters of a thickening has at a point `(s, 0)` of the first axis the derivative
`(s, t) ↦ (s, t, ϑ s * t)` with the slope frozen. -/
theorem hasFDerivAt_slope {ϑ : ℝ → ℝ} {s : ℝ} (hϑ : DifferentiableAt ℝ ϑ s) :
    HasFDerivAt (fun q : ℝ × ℝ => ((q.1, q.2, ϑ q.1 * q.2) : ℝ × ℝ × ℝ)) (shearL (ϑ s))
      ((s, 0) : ℝ × ℝ) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => ϑ q.1) ((fderiv ℝ ϑ s).comp
      (ContinuousLinearMap.fst ℝ ℝ ℝ)) ((s, 0) : ℝ × ℝ) :=
    hϑ.hasFDerivAt.comp ((s, 0) : ℝ × ℝ) hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => ((q.1, q.2, ϑ q.1 * q.2) : ℝ × ℝ × ℝ)) _
      ((s, 0) : ℝ × ℝ) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (h1.mul hasFDerivAt_snd))
  refine h2.congr_fderiv ?_
  ext <;> simp [shearL]

/-- The derivative, read in a fibre chart, of a germ of band which near a point of the core is a
sheared slice `(s, t) ↦ Φ (s, t, ϑ s * t)` of a map of three variables, with a slope `ϑ` which
may depend on the parameter of the core. -/
theorem IsFibreChart.fderiv_fibreInv_comp_shear (h : IsFibreChart o p e ψ) {Φ : ℝ × ℝ × ℝ → M}
    {s : ℝ} (hΦ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ (s, 0, 0)) (hs : Φ (s, 0, 0) ∈ range ψ)
    {ϑ : ℝ → ℝ} (hϑ : DifferentiableAt ℝ ϑ s) {g : ℝ × ℝ → M}
    (hg : g =ᶠ[𝓝 (s, 0)] fun q => Φ (q.1, q.2, ϑ q.1 * q.2)) :
    fderiv ℝ (fun y => fibreInv ψ (g y)) (s, 0) =
      (fderiv ℝ (fun x => fibreInv ψ (Φ x)) (s, 0, 0)).comp (shearL (ϑ s)) := by
  have h0 : ((s, 0, ϑ s * 0) : ℝ × ℝ × ℝ) = (s, 0, 0) := by simp
  have hX : HasFDerivAt (fun x => fibreInv ψ (Φ x))
      (fderiv ℝ (fun x => fibreInv ψ (Φ x)) (s, 0, 0)) (s, 0, ϑ s * 0) := by
    rw [h0]
    exact ((contMDiffAt_iff_contDiffAt.1
      ((h.contMDiffAt_fibreInv hs).comp _ hΦ)).differentiableAt (by simp)).hasFDerivAt
  have hev : (fun y => fibreInv ψ (g y)) =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)]
      (fun x => fibreInv ψ (Φ x)) ∘ fun q : ℝ × ℝ => ((q.1, q.2, ϑ q.1 * q.2) : ℝ × ℝ × ℝ) := by
    filter_upwards [hg] with q hq
    simp only [Function.comp_apply]
    rw [hq]
  rw [hev.fderiv_eq]
  exact (hX.comp ((s, 0) : ℝ × ℝ) (hasFDerivAt_slope hϑ)).fderiv

/-- The determinant of the horizontal parts of the first partial derivative of a map of three
variables, read in a fibre chart, and of its derivative in the direction `w`, along the first
axis. -/
def twistCoeff (ψ : EuclideanSpace ℝ (Fin 3) → M) (Φ : ℝ × ℝ × ℝ → M) (w : ℝ × ℝ × ℝ)
    (s : ℝ) : ℝ :=
  planeDet (shadowL (fderiv ℝ (fun x => fibreInv ψ (Φ x)) (s, 0, 0) (1, 0, 0)))
    (shadowL (fderiv ℝ (fun x => fibreInv ψ (Φ x)) (s, 0, 0) w))

/-- The coefficients of the twist function are differentiable. -/
theorem IsFibreChart.differentiableAt_twistCoeff (h : IsFibreChart o p e ψ)
    {Φ : ℝ × ℝ × ℝ → M} {s : ℝ} (hΦ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ (s, 0, 0))
    (hs : Φ (s, 0, 0) ∈ range ψ) (w : ℝ × ℝ × ℝ) :
    DifferentiableAt ℝ (twistCoeff ψ Φ w) s := by
  have hγ : DifferentiableAt ℝ (fun s : ℝ => ((s, 0, 0) : ℝ × ℝ × ℝ)) s :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  exact differentiableAt_planeDet_shadowL_fderiv
    (γ := fun s : ℝ => ((s, 0, 0) : ℝ × ℝ × ℝ))
    (contMDiffAt_iff_contDiffAt.1 ((h.contMDiffAt_fibreInv hs).comp _ hΦ)) hγ _ _

/-- **The twist function of a sheared thickening.**  If near a point of its `i`-th core the band
germ `g` is the slice `(s, t) ↦ Φ (s, t, ϑ s * t)` of a map of three variables, its twist
function there is `a + ϑ b` for the two coefficients `a`, `b` of `Φ`. -/
theorem IsFibreChart.twistDet_eq_twistCoeff (h : IsFibreChart o p e ψ) {n : ℕ}
    {g : Fin n → ℝ × ℝ → M} (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i)) (i : Fin n)
    {Φ : ℝ × ℝ × ℝ → M} {s : ℝ} (hΦ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ (s, 0, 0))
    (hs : Φ (s, 0, 0) ∈ range ψ) {ϑ : ℝ → ℝ} (hϑ : DifferentiableAt ℝ ϑ s)
    (hgi : g i =ᶠ[𝓝 (s, 0)] fun q => Φ (q.1, q.2, ϑ q.1 * q.2)) :
    twistDet p e g i s = twistCoeff ψ Φ (0, 1, 0) s + ϑ s * twistCoeff ψ Φ (0, 0, 1) s := by
  have hgs : g i (s, 0) ∈ range ψ := by
    have h1 : g i (s, 0) = Φ (s, 0, ϑ s * 0) := hgi.self_of_nhds
    rw [h1, mul_zero]
    exact hs
  rw [h.twistDet_eq hg i hgs, h.fderiv_fibreInv_comp_shear hΦ hs hϑ hgi]
  have h1 : shearL (ϑ s) (1, 0) = (1, 0, 0) := by simp [shearL]
  have h2 : shearL (ϑ s) (0, 1) =
      ((0, 1, 0) : ℝ × ℝ × ℝ) + ϑ s • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    simp [shearL]
  simp only [ContinuousLinearMap.comp_apply, h1, h2, map_add, map_smul, twistCoeff, planeDet,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

omit [TopologicalSpace M] in
/-- The two coefficients of the twist function of a thickening with nonzero determinant do not
vanish together where the shadow of the core has nonzero velocity. -/
theorem twistCoeff_ne_zero_or {ψ : EuclideanSpace ℝ (Fin 3) → M} {Φ : ℝ × ℝ × ℝ → M} {s : ℝ}
    (hdet : tripleDet (fun x => fibreInv ψ (Φ x)) (s, 0, 0) ≠ 0)
    (hA : shadowL (fderiv ℝ (fun x => fibreInv ψ (Φ x)) (s, 0, 0) (1, 0, 0)) ≠ 0) :
    twistCoeff ψ Φ (0, 1, 0) s ≠ 0 ∨ twistCoeff ψ Φ (0, 0, 1) s ≠ 0 :=
  planeDet_ne_zero_or_of_det_ne_zero hdet hA

/-- The horizontal part of the first partial derivative of a thickening of a band along the
core, read in a fibre chart, is the velocity of the shadow of the core. -/
theorem IsFibreChart.shadowL_fderiv_thickening (h : IsFibreChart o p e ψ) {β : ℝ × ℝ → M}
    (hβ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ β) {Φ : ℝ × ℝ × ℝ → M} {δ : ℝ} (hδ : 0 < δ)
    (hΦzero : ∀ s t, |t| < δ → Φ (s, t, 0) = β (s, t)) {s : ℝ}
    (hΦ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ (s, 0, 0)) (hs : β (s, 0) ∈ range ψ) :
    shadowL (fderiv ℝ (fun x => fibreInv ψ (Φ x)) (s, 0, 0) (1, 0, 0)) =
      deriv (fun t => e (p (β (t, 0)))) s := by
  have hΦs : Φ (s, 0, 0) ∈ range ψ := by
    rw [hΦzero s 0 (by simpa using hδ)]
    exact hs
  have hev : β =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] fun q => Φ (q.1, q.2, 0 * q.2) := by
    have hmem : {q : ℝ × ℝ | |q.2| < δ} ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
        (by simpa using hδ)
    filter_upwards [hmem] with q hq
    rw [zero_mul, hΦzero q.1 q.2 hq]
  have hγ : HasDerivAt (fun s' : ℝ => (s', (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
  rw [(h.deriv_comp_curve hβ hγ hs).1, h.fderiv_fibreInv_comp_shear hΦ hΦs
    (ϑ := fun _ => 0) (differentiableAt_const _) hev]
  simp [shearL]

/-- A germ of band which near a point of the core is a sheared slice of a map of three variables
with nonzero determinant of the partial derivatives has injective differential there. -/
theorem IsFibreChart.injective_mfderiv_of_shear (h : IsFibreChart o p e ψ)
    {Φ : ℝ × ℝ × ℝ → M} {s : ℝ} (hΦ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ (s, 0, 0))
    (hs : Φ (s, 0, 0) ∈ range ψ)
    (hdet : tripleDet (fun x => fibreInv ψ (Φ x)) (s, 0, 0) ≠ 0) {ϑ : ℝ → ℝ}
    (hϑ : DifferentiableAt ℝ ϑ s) {g : ℝ × ℝ → M}
    (hgsm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g (s, 0))
    (hg : g =ᶠ[𝓝 (s, 0)] fun q => Φ (q.1, q.2, ϑ q.1 * q.2)) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0)) := by
  have hgs : g (s, 0) ∈ range ψ := by
    have h1 : g (s, 0) = Φ (s, 0, ϑ s * 0) := hg.self_of_nhds
    rw [h1, mul_zero]
    exact hs
  refine (h.injective_mfderiv_iff hgsm hgs).2 ?_
  rw [h.fderiv_fibreInv_comp_shear hΦ hs hϑ hg, ContinuousLinearMap.coe_comp]
  exact (injective_fderiv_of_tripleDet_ne_zero hdet).comp (injective_shearL (ϑ s))

/-- If the zeros of the twist function of a band germ are simple at a parameter in one fibre
chart, they are simple there in every fibre chart. -/
theorem IsFibreChart.deriv_twistDet_ne_zero_of_isFibreChart (h : IsFibreChart o p e ψ)
    (h' : IsFibreChart o p e' ψ') {n : ℕ} {g : Fin n → ℝ × ℝ → M}
    (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i)) (i : Fin n) {s₀ : ℝ}
    (hs : g i (s₀, 0) ∈ range ψ) (hs' : g i (s₀, 0) ∈ range ψ')
    (hsimple : twistDet p e g i s₀ = 0 → deriv (twistDet p e g i) s₀ ≠ 0)
    (h0 : twistDet p e' g i s₀ = 0) : deriv (twistDet p e' g i) s₀ ≠ 0 := by
  obtain ⟨a, lam, ha, hpos, hev, -⟩ := h.exists_twist_transition h' hg i hs hs'
  have ha0 : a s₀ ≠ 0 := left_ne_zero_of_mul hpos.ne'
  have hev' : twistDet p e' g i =ᶠ[𝓝 s₀] fun s => a s * twistDet p e g i s := hev
  have hz : twistDet p e g i s₀ = 0 := by
    have h1 : twistDet p e' g i s₀ = a s₀ * twistDet p e g i s₀ := hev'.self_of_nhds
    rw [h0] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left ha0
  have hT := h.differentiableAt_twistDet hg i hs
  have hmul : HasDerivAt (fun s => a s * twistDet p e g i s)
      (deriv a s₀ * twistDet p e g i s₀ + a s₀ * deriv (twistDet p e g i) s₀) s₀ :=
    ha.hasDerivAt.mul hT.hasDerivAt
  rw [hev'.deriv_eq, hmul.deriv, hz, mul_zero, zero_add]
  exact mul_ne_zero ha0 (hsimple hz)

/-! ### Regular band germs with given cores -/

/-- **A band germ is joined to a regular band germ with the same cores.**  Let `p : M → F` be a
fibred map and `b` a band germ whose cores have regular shadows.  Then there is a smooth family
of band germs which starts at `b`, keeps the cores, and ends at a regular band germ: one whose
vertical points are simple zeros of the twist function. -/
theorem exists_isGermFamily_isRegularGerm [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsFibred o p) {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b)
    (hreg : IsRegularOver o p (fun i s => b i (s, 0)) univ) :
    ∃ G : ℝ → Fin n → ℝ × ℝ → M, IsGermFamily I G ∧ G 0 = b ∧ IsRegularGerm o p (G 1) ∧
      ∀ u i s, G u i (s, 0) = b i (s, 0) := by
  obtain ⟨hsm, hper, hinj, hsep, hint⟩ := hb
  choose Φ δ hδ hΦsm hΦper hΦzero hΦdet using fun i =>
    exists_thickening hp (hsm i) (hper i) (hinj i) (hint i)
  choose τ hτsm hτlt hτid using fun i => Skein.exists_contDiff_retract_ball (P := ℝ) (hδ i)
  have hτlt' : ∀ i t, |τ i t| < δ i := fun i t => by
    have := hτlt i t
    rwa [Real.norm_eq_abs] at this
  have hτid' : ∀ i t, |t| ≤ δ i / 3 → τ i t = t := fun i t ht =>
    hτid i t (by rwa [Real.norm_eq_abs])
  have hτ0 : ∀ i, τ i 0 = 0 := fun i => hτid' i 0 (by
    rw [abs_zero]
    exact (div_pos (hδ i) (by norm_num)).le)
  have h0δ : ∀ i, |(0 : ℝ)| < δ i := fun i => by simpa using hδ i
  -- the thickenings along the cores
  have hΦc : ∀ i s, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (Φ i) (s, 0, 0) := fun i s =>
    hΦsm i (s, 0, 0) (h0δ i) (h0δ i)
  have hΦcore : ∀ i s, Φ i (s, 0, 0) = b i (s, 0) := fun i s => hΦzero i s 0 (h0δ i)
  have hnear : ∀ i s, {q : ℝ × ℝ | |q.2| ≤ δ i / 3} ∈ 𝓝 ((s, 0) : ℝ × ℝ) := by
    intro i s
    have h1 : {q : ℝ × ℝ | |q.2| < δ i / 3} ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
        (by simpa using div_pos (hδ i) (by norm_num : (0 : ℝ) < 3))
    exact mem_of_superset h1 fun q (hq : |q.2| < δ i / 3) => (le_of_lt hq : |q.2| ≤ δ i / 3)
  -- fibre charts along the cores
  choose e ψ hch hsrc using fun (i : Fin n) (a : ℝ) => hp (b i (a, 0)) (hint i a)
  have hι : Continuous fun s : ℝ => ((s, 0) : ℝ × ℝ) := by fun_prop
  set U : Fin n → ℝ → Set ℝ := fun i a => {s | b i (s, 0) ∈ range (ψ i a)} with hU
  have hUopen : ∀ i a, IsOpen (U i a) := fun i a =>
    (hch i a).isOpen_range.preimage ((hsm i).continuous.comp hι)
  have hUmem : ∀ i a, a ∈ U i a := fun i a => (hch i a).mem_range _ (hint i a) (hsrc i a)
  choose S hScount hScover using fun i =>
    TopologicalSpace.countable_cover_nhds fun a => (hUopen i a).mem_nhds (hUmem i a)
  have hΦU : ∀ i a s, s ∈ U i a → Φ i (s, 0, 0) ∈ range (ψ i a) := fun i a s hs => by
    rw [hΦcore]
    exact hs
  -- the slopes for which some zero of the twist function is not simple
  set Bad : Fin n → ℝ → Set ℝ := fun i a => {θ | ∃ s ∈ U i a,
    twistCoeff (ψ i a) (Φ i) (0, 1, 0) s + θ * twistCoeff (ψ i a) (Φ i) (0, 0, 1) s = 0 ∧
    deriv (twistCoeff (ψ i a) (Φ i) (0, 1, 0)) s +
      θ * deriv (twistCoeff (ψ i a) (Φ i) (0, 0, 1)) s = 0} with hBad
  have hBad0 : ∀ i a, MeasureTheory.volume (Bad i a) = 0 := by
    intro i a
    refine MeasureTheory.volume_setOf_exists_double_zero
      (fun s hs => (hch i a).differentiableAt_twistCoeff (hΦc i s) (hΦU i a s hs) _)
      (fun s hs => (hch i a).differentiableAt_twistCoeff (hΦc i s) (hΦU i a s hs) _)
      (fun s hs => twistCoeff_ne_zero_or (hΦdet i s _ _ (hch i a) hs).ne' ?_)
    rw [(hch i a).shadowL_fderiv_thickening (hsm i) (hδ i) (hΦzero i) (hΦc i s) hs]
    exact hreg.1 (e i a) (ψ i a) (hch i a) i s (mem_univ _)
      (((hch i a).mem_range_iff (hint i s)).1 hs)
  have hB : MeasureTheory.volume (⋃ i, ⋃ a ∈ S i, Bad i a) = 0 :=
    MeasureTheory.measure_iUnion_null fun i =>
      (MeasureTheory.measure_biUnion_null_iff (hScount i)).2 fun a _ => hBad0 i a
  obtain ⟨θ₀, hθ₀, hθ₀B⟩ : ∃ θ₀ ∈ Icc (0 : ℝ) 1, θ₀ ∉ ⋃ i, ⋃ a ∈ S i, Bad i a := by
    by_contra hcon
    push Not at hcon
    have h1 : MeasureTheory.volume (Icc (0 : ℝ) 1) ≤ 0 := by
      rw [← hB]
      exact MeasureTheory.measure_mono fun x hx => hcon x hx
    simp at h1
  -- the family of band germs
  set μ : ℝ → ℝ := fun u => Real.smoothTransition (3 * u) with hμ
  set lam : ℝ → ℝ := fun u => Real.smoothTransition (3 * u - 2) with hlam
  have hμsm : ContDiff ℝ ∞ μ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hlamsm : ContDiff ℝ ∞ lam :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hμ1 : ∀ u, 1 / 3 ≤ u → μ u = 1 := fun u hu =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hlam0 : ∀ u, u ≤ 2 / 3 → lam u = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hlam01 : ∀ u, 0 ≤ θ₀ * lam u ∧ θ₀ * lam u ≤ 1 := fun u =>
    ⟨mul_nonneg hθ₀.1 (Real.smoothTransition.nonneg _),
      mul_le_one₀ hθ₀.2 (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩
  have hΦτ : ∀ i s t, Φ i (s, τ i t, 0) = b i (s, τ i t) := fun i s t =>
    hΦzero i s (τ i t) (hτlt' i t)
  set G : ℝ → Fin n → ℝ × ℝ → M := fun u i q =>
    if u < 1 / 2 then b i (q.1, (1 - μ u) * q.2 + μ u * τ i q.2)
    else Φ i (q.1, τ i q.2, θ₀ * lam u * τ i q.2) with hG
  have hG1 : ∀ u i q, u < 2 / 3 → G u i q = b i (q.1, (1 - μ u) * q.2 + μ u * τ i q.2) := by
    intro u i q hu
    by_cases hu2 : u < 1 / 2
    · simp only [hG, if_pos hu2]
    · simp only [hG, if_neg hu2]
      rw [hlam0 u hu.le, hμ1 u (by linarith), mul_zero, zero_mul, hΦτ]
      simp
  have hG2 : ∀ u i q, 1 / 3 < u → G u i q = Φ i (q.1, τ i q.2, θ₀ * lam u * τ i q.2) := by
    intro u i q hu
    by_cases hu2 : u < 1 / 2
    · simp only [hG, if_pos hu2]
      rw [hlam0 u (by linarith), hμ1 u hu.le, mul_zero, zero_mul, hΦτ]
      simp
    · simp only [hG, if_neg hu2]
  have hGcore : ∀ u i s, G u i (s, 0) = b i (s, 0) := by
    intro u i s
    by_cases hu2 : u < 1 / 2
    · simp only [hG, if_pos hu2]
      rw [hτ0]
      simp
    · simp only [hG, if_neg hu2]
      rw [hτ0, mul_zero, hΦcore]
  have hGsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun x : ℝ × ℝ × ℝ => G x.1 i x.2 := by
    intro i x
    by_cases hu : x.1 < 2 / 3
    · have hev : (fun x : ℝ × ℝ × ℝ => G x.1 i x.2) =ᶠ[𝓝 x] fun x : ℝ × ℝ × ℝ =>
          b i (x.2.1, (1 - μ x.1) * x.2.2 + μ x.1 * τ i x.2.2) := by
        filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hu] with y hy
        exact hG1 y.1 i y.2 hy
      refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
      have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ =>
          ((x.2.1, (1 - μ x.1) * x.2.2 + μ x.1 * τ i x.2.2) : ℝ × ℝ) :=
        contDiff_snd.fst.prodMk
          (((contDiff_const.sub (hμsm.comp contDiff_fst)).mul contDiff_snd.snd).add
            ((hμsm.comp contDiff_fst).mul ((hτsm i).comp contDiff_snd.snd)))
      exact ((hsm i).comp h1.contMDiff).contMDiffAt
    · have hu' : 1 / 3 < x.1 := by linarith [not_lt.1 hu]
      have hev : (fun x : ℝ × ℝ × ℝ => G x.1 i x.2) =ᶠ[𝓝 x] fun x : ℝ × ℝ × ℝ =>
          Φ i (x.2.1, τ i x.2.2, θ₀ * lam x.1 * τ i x.2.2) := by
        filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hu'] with y hy
        exact hG2 y.1 i y.2 hy
      refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
      have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ =>
          ((x.2.1, τ i x.2.2, θ₀ * lam x.1 * τ i x.2.2) : ℝ × ℝ × ℝ) :=
        contDiff_snd.fst.prodMk (((hτsm i).comp contDiff_snd.snd).prodMk
          ((contDiff_const.mul (hlamsm.comp contDiff_fst)).mul ((hτsm i).comp contDiff_snd.snd)))
      have h2 : |θ₀ * lam x.1 * τ i x.2.2| < δ i := by
        rw [abs_mul, abs_of_nonneg (hlam01 x.1).1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (hlam01 x.1).2) (hτlt' i _)
      exact ContMDiffAt.comp (g := Φ i) x (hΦsm i _ (hτlt' i _) h2) h1.contMDiff.contMDiffAt
  have hGslice : ∀ u i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (G u i) := fun u i =>
    (hGsm i).comp (contDiff_const.prodMk contDiff_id).contMDiff
  -- near the cores the members of the family are sheared slices of the thickenings
  have hGshear : ∀ u i s, 1 / 3 < u →
      G u i =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] fun q => Φ i (q.1, q.2, θ₀ * lam u * q.2) := by
    intro u i s hu
    filter_upwards [hnear i s] with q hq
    rw [hG2 u i q hu, hτid' i q.2 hq]
  have hGband : ∀ u, IsBandGerm I (G u) := by
    intro u
    refine ⟨hGslice u, fun i s t => ?_, fun i s => ?_, fun i j s s' h => ?_, fun i s => ?_⟩
    · simp only [hG]
      rw [hper, hΦper]
    · by_cases hu : u < 1 / 2
      · have hev : G u i =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] b i := by
          filter_upwards [hnear i s] with q hq
          rw [hG1 u i q (by linarith), hτid' i q.2 hq]
          congr 1
          ext
          · rfl
          · simp
            ring
        rw [hev.mfderiv_eq]
        exact hinj i s
      · have hu' : 1 / 3 < u := by linarith [not_lt.1 hu]
        exact (hch i s).injective_mfderiv_of_shear (hΦc i s) (hΦU i s s (hUmem i s))
          (hΦdet i s _ _ (hch i s) (hUmem i s)).ne' (ϑ := fun _ => θ₀ * lam u)
          (differentiableAt_const _) (hGslice u i).contMDiffAt (hGshear u i s hu')
    · rw [hGcore, hGcore] at h
      exact hsep i j s s' h
    · rw [hGcore]
      exact hint i s
  have hlam1 : lam 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  refine ⟨G, ⟨hGsm, fun u _ => hGband u⟩, ?_, ⟨hGband 1, ?_, ?_⟩, hGcore⟩
  · funext i q
    have h0 : μ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    rw [hG1 0 i q (by norm_num), h0]
    simp
  · have hfun : (fun i s => G 1 i (s, 0)) = fun i s => b i (s, 0) :=
      funext fun i => funext fun s => hGcore 1 i s
    rw [hfun]
    exact hreg
  · intro e' ψ' h' i s hsrc' h0
    have hs' : G 1 i (s, 0) ∈ range ψ' := h'.mem_range _ (by rw [hGcore]; exact hint i s) hsrc'
    obtain ⟨a, haS, hsU⟩ : ∃ a ∈ S i, s ∈ U i a := by
      have h1 : s ∈ ⋃ a ∈ S i, U i a := by
        rw [hScover i]
        exact mem_univ s
      simpa only [mem_iUnion, exists_prop] using h1
    have hs : G 1 i (s, 0) ∈ range (ψ i a) := by
      rw [hGcore]
      exact hsU
    have hform : ∀ s' ∈ U i a, twistDet p (e i a) (G 1) i s' =
        twistCoeff (ψ i a) (Φ i) (0, 1, 0) s' + θ₀ * twistCoeff (ψ i a) (Φ i) (0, 0, 1) s' := by
      intro s' hs'U
      have h1 := (hch i a).twistDet_eq_twistCoeff (hGslice 1) i (hΦc i s') (hΦU i a s' hs'U)
        (ϑ := fun _ => θ₀ * lam 1) (differentiableAt_const _) (hGshear 1 i s' (by norm_num))
      rw [hlam1, mul_one] at h1
      exact h1
    refine (hch i a).deriv_twistDet_ne_zero_of_isFibreChart h' (hGslice 1) i hs hs'
      (fun hz hd => hθ₀B ?_) h0
    have hev : twistDet p (e i a) (G 1) i =ᶠ[𝓝 s] fun s' =>
        twistCoeff (ψ i a) (Φ i) (0, 1, 0) s' + θ₀ * twistCoeff (ψ i a) (Φ i) (0, 0, 1) s' := by
      filter_upwards [(hUopen i a).mem_nhds hsU] with s' hs'U
      exact hform s' hs'U
    have hdA := (hch i a).differentiableAt_twistCoeff (hΦc i s) (hΦU i a s hsU) (0, 1, 0)
    have hdB := (hch i a).differentiableAt_twistCoeff (hΦc i s) (hΦU i a s hsU) (0, 0, 1)
    have hderiv : deriv (twistDet p (e i a) (G 1) i) s =
        deriv (twistCoeff (ψ i a) (Φ i) (0, 1, 0)) s +
          θ₀ * deriv (twistCoeff (ψ i a) (Φ i) (0, 0, 1)) s := by
      rw [hev.deriv_eq]
      exact (hdA.hasDerivAt.add (hdB.hasDerivAt.const_mul θ₀)).deriv
    refine mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨a, haS, s, hsU, ?_, ?_⟩⟩
    · rw [← hform s hsU]
      exact hz
    · rw [← hderiv]
      exact hd

/-- **A framed link over a surface reaches a regular band germ with the same cores.**  Let
`p : M → F` be smoothly fibred and `L` the framed link swept out by a family of bands `b` whose
cores have regular shadows.  Then `L` reaches a regular band germ with the cores of `b`. -/
theorem exists_reaches_of_isBandFamily [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : Manifold.Orientation I M} {p : M → F}
    (hp : IsSmoothlyFibred o p) {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hreg : IsRegularOver o p (fun i s => b i (s, 0)) Set.univ) {L : FramedLink I M}
    (hL : (L : Set M) = bandSet b) :
    ∃ g : Fin n → ℝ × ℝ → M, Reaches I L g ∧ IsRegularGerm o p g ∧
      ∀ i s, g i (s, 0) = b i (s, 0) := by
  obtain ⟨G, hG, hG0, hG1, hcore⟩ := exists_isGermFamily_isRegularGerm hp.1 hb.isBandGerm hreg
  exact ⟨G 1, ⟨G, hG, hG0 ▸ hb, hG0 ▸ hL, rfl⟩, hG1, hcore 1⟩

end Skein.Fibred
