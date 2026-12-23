/-
The change of parameter along a boundary edge shared by two smooth ideal triangulations.
-/
import Canon.Lemmas.QuantumTrace.Orientation.Transition
import Canon.Lemmas.QuantumTrace.Reindex.SideExtension
import Canon.Lemmas.Surface.IdealTriangulation.SmoothInverse
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The change of parameter along a common boundary edge

Let two ideal triangulations of a surface be smooth for the same orientation, and let a boundary
edge of the first be, as a set, an edge of the second.  Each triangulation parametrises the edge
by the open interval from `0` to `1`, through the side of its face that carries it.  The two
parametrisations differ by an increasing diffeomorphism of the interval.

The face of the first triangulation is a neighbourhood of the points of its boundary side, so
near such a point the second face is read in the first one by a continuous map `κ` of the plane
triangle.  In a chart of the surface the two faces are differentiable up to the side, with
derivatives whose determinants have the same sign, and `κ` is differentiable at the side point
by the easy half of the inverse function theorem.  Its derivative carries the direction of the
second side to a multiple `λ` of the direction of the first one, and does not decrease the height
above the side; as its determinant is positive, `λ > 0`.  Smoothness comes from the inverse
function theorem in one variable, applied to a coordinate of the first side read in the chart.

## Main statements

* `Surface.IdealTriangulation.exists_tendsto_of_isBoundaryEdge`: the face is a neighbourhood of
  the points of a boundary side.
* `Surface.IdealTriangulation.IsSmooth.exists_hasFDerivWithinAt_extChartAt`: a smooth face in a
  chart, at any point of the plane triangle.
* `Surface.IdealTriangulation.IsSmooth.exists_sideTransition`: the change of parameter along a
  common boundary edge is an increasing diffeomorphism of the interval.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module

noncomputable section

/-- **A continuous solution of `H ∘ u = H'` is smooth.**  Let `H` and `H'` be real functions of
class `C^n` at `u t` and at `t`, let the derivative of `H` at `u t` be non-zero, and let `u` be
continuous at `t` with `H (u τ) = H' τ` for `τ` near `t`.  Then `u` is of class `C^n` at `t`. -/
theorem contDiffAt_of_comp_eventuallyEq_real {H H' u : ℝ → ℝ} {t c : ℝ} {n : WithTop ℕ∞}
    (hn : n ≠ 0) (hH : ContDiffAt ℝ n H (u t)) (hc : HasDerivAt H c (u t)) (hc0 : c ≠ 0)
    (hH' : ContDiffAt ℝ n H' t) (hu : ContinuousAt u t) (h : ∀ᶠ τ in 𝓝 t, H (u τ) = H' τ) :
    ContDiffAt ℝ n u t := by
  have hf' := hc.hasFDerivAt_equiv hc0
  have hρ := hH.to_localInverse hf' hn
  have hleft : ∀ᶠ x in 𝓝 (u t), hH.localInverse hf' hn (H x) = x :=
    (hH.hasStrictFDerivAt' hf' hn).eventually_left_inverse
  have h1 : ∀ᶠ τ in 𝓝 t, hH.localInverse hf' hn (H (u τ)) = u τ := hu.eventually hleft
  have h2 : u =ᶠ[𝓝 t] hH.localInverse hf' hn ∘ H' := by
    filter_upwards [h1, h] with τ hτ hτ'
    rw [Function.comp_apply, ← hτ', hτ]
  have h3 : H (u t) = H' t := h.self_of_nhds
  rw [h3] at hρ
  exact (hρ.comp t hH').congr_of_eventuallyEq h2

namespace Surface

/-! ### The barycentric coordinates as affine functions of the plane -/

/-- The linear part of the barycentric coordinate `j`, as a function of the point of the
plane. -/
def planeLin (j : Fin 3) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  ![-(EuclideanSpace.proj 0) - EuclideanSpace.proj 1, EuclideanSpace.proj 0,
    EuclideanSpace.proj 1] j

/-- The barycentric coordinates are affine functions of the point of the plane. -/
theorem planeToTriangle_sub (q q₀ : EuclideanSpace ℝ (Fin 2)) (j : Fin 3) :
    planeToTriangle q j - planeToTriangle q₀ j = planeLin j (q - q₀) := by
  fin_cases j
  · change 1 - q 0 - q 1 - (1 - q₀ 0 - q₀ 1) =
      (-(EuclideanSpace.proj 0) - EuclideanSpace.proj 1 :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (q - q₀)
    simp
    ring
  · change q 0 - q₀ 0 = (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (q - q₀)
    simp
  · change q 1 - q₀ 1 = (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (q - q₀)
    simp

/-- The derivative of a barycentric coordinate of the plane. -/
theorem hasFDerivAt_planeToTriangle (j : Fin 3) (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => planeToTriangle q j) (planeLin j) q := by
  have e : (fun q : EuclideanSpace ℝ (Fin 2) => planeToTriangle q j) =
      fun q => planeToTriangle 0 j + planeLin j q := by
    funext q
    have h := planeToTriangle_sub q 0 j
    rw [sub_zero] at h
    linarith
  rw [e]
  exact (planeLin j).hasFDerivAt.const_add _

/-- Two barycentric coordinates that follow each other in the cyclic order are positively
oriented coordinates of the plane: the exterior product of their linear parts is the area
form. -/
theorem planeLin_wedge (j : Fin 3) (a b : EuclideanSpace ℝ (Fin 2)) :
    planeLin (j + 1) a * planeLin (j + 2) b - planeLin (j + 1) b * planeLin (j + 2) a =
      a 0 * b 1 - a 1 * b 0 := by
  fin_cases j <;> simp [planeLin] <;> ring

/-- An endomorphism of the plane multiplies the area form by its determinant. -/
theorem det_mul_wedge (M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (a b : EuclideanSpace ℝ (Fin 2)) :
    M a 0 * M b 1 - M a 1 * M b 0 = M.det * (a 0 * b 1 - a 1 * b 0) := by
  have key : ∀ v : EuclideanSpace ℝ (Fin 2),
      M v = v 0 • M (EuclideanSpace.single 0 1) + v 1 • M (EuclideanSpace.single 1 1) := by
    intro v
    have hv : v =
        v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
  rw [SideExtension.det_eq, key a, key b]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The point of the plane over the point of the side `k` of the triangle at the parameter
`τ`. -/
def sideLine (k : Fin 3) (τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  triangleToPlane (sideAt k τ)

/-- The barycentric coordinates of the points of the line of a side. -/
theorem planeToTriangle_sideLine (k : Fin 3) (τ : ℝ) :
    planeToTriangle (sideLine k τ) = sideAt k τ := by
  funext i
  fin_cases k <;> fin_cases i <;> simp [sideLine, planeToTriangle, triangleToPlane, sideAt]

/-- The line of a side is an affine line of the plane. -/
theorem sideLine_eq (k : Fin 3) (τ : ℝ) :
    sideLine k τ = sideLine k 0 + τ • (sideLine k 1 - sideLine k 0) := by
  ext i
  fin_cases k <;> fin_cases i <;> simp [sideLine, triangleToPlane, sideAt] <;> ring

/-- The derivative of the line of a side. -/
theorem hasDerivAt_sideLine (k : Fin 3) (τ : ℝ) :
    HasDerivAt (sideLine k) (sideLine k 1 - sideLine k 0) τ := by
  have h := ((hasDerivAt_id' τ).smul_const (sideLine k 1 - sideLine k 0)).const_add
    (sideLine k 0)
  rw [one_smul] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall (sideLine_eq k))

/-- The line of a side is smooth. -/
theorem contDiff_sideLine (k : Fin 3) : ContDiff ℝ ∞ (sideLine k) := by
  have e : sideLine k = fun τ => sideLine k 0 + τ • (sideLine k 1 - sideLine k 0) :=
    funext (sideLine_eq k)
  rw [e]
  fun_prop

/-- The linear parts of the barycentric coordinates at the direction of the line of a side. -/
theorem planeLin_sideLine (k j : Fin 3) :
    planeLin j (sideLine k 1 - sideLine k 0) = sideAt k 1 j - sideAt k 0 j := by
  rw [← planeToTriangle_sub, planeToTriangle_sideLine, planeToTriangle_sideLine]

/-- The points of the line of a side at the parameters between `0` and `1` lie in the plane
triangle. -/
theorem sideLine_mem (k : Fin 3) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    sideLine k τ ∈ planeToTriangle ⁻¹' idealTriangle := by
  change planeToTriangle (sideLine k τ) ∈ idealTriangle
  rw [planeToTriangle_sideLine]
  exact sideAt_mem k hτ.1 hτ.2

end Surface

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E F' E' : Type*}
  {T : IdealTriangulation S F E} {T' : IdealTriangulation S F' E'}

/-! ### The face at a boundary side is a neighbourhood of the side -/

/-- A point of the face `f` that lies off the sides `k + 1` and `k + 2`, the side `k` lying on a
boundary edge, is the image of no other point of the faces. -/
theorem eq_of_faceMap_eq_of_pos_of_isBoundaryEdge {f : F} {k : Fin 3}
    (hb : T.IsBoundaryEdge (T.side f k)) {x : idealTriangle}
    (hx : 0 < (x : Fin 3 → ℝ) k ∧ 0 < (x : Fin 3 → ℝ) (k + 1)) {g : F} {y : idealTriangle}
    (h : T.faceMap g y = T.faceMap f x) : g = f ∧ y = x := by
  rcases T.faceMap_eq_faceMap_iff.1 h with h | ⟨l, l', hne, hside, -, hl', -, -⟩
  · exact h
  · exfalso
    have hl : l' = k := by
      by_contra hne'
      have h2 : l' + 2 = k ∨ l' + 2 = k + 1 := by
        fin_cases l' <;> fin_cases k <;> simp_all
      rcases h2 with e | e
      · rw [e] at hl'
        exact hx.1.ne' hl'
      · rw [e] at hl'
        exact hx.2.ne' hl'
    subst hl
    obtain ⟨p₀, -, huniq⟩ := hb
    exact hne ((huniq (g, l) hside).trans (huniq (f, l') rfl).symm)

/-- At a side that lies on a boundary edge, the image of an open set of points of the face off
the two other sides is open in the surface. -/
theorem isOpen_image_faceMap_of_isBoundaryEdge {f : F} {k : Fin 3}
    (hb : T.IsBoundaryEdge (T.side f k)) {U : Set idealTriangle} (hU : IsOpen U)
    (hUk : ∀ x ∈ U, 0 < (x : Fin 3 → ℝ) k ∧ 0 < (x : Fin 3 → ℝ) (k + 1)) :
    IsOpen (T.faceMap f '' U) := by
  rw [T.isOpen_iff_faceMap]
  intro g
  by_cases hg : g = f
  · subst hg
    convert hU using 1
    ext y
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨-, rfl⟩ := eq_of_faceMap_eq_of_pos_of_isBoundaryEdge hb (hUk x hx) h.symm
      exact hx
    · exact fun hy => ⟨y, hy, rfl⟩
  · convert isOpen_empty using 1
    ext y
    refine ⟨?_, fun h => h.elim⟩
    rintro ⟨x, hx, h⟩
    exact hg (eq_of_faceMap_eq_of_pos_of_isBoundaryEdge hb (hUk x hx) h.symm).1

/-- **The face is a neighbourhood of a boundary side.**  Let the side `k` of the face `f` lie on
a boundary edge and let `x₀` be a point of that side.  Every family of points of the surface
that tends to the image of `x₀` is, eventually, the image of a family of points of the triangle
that tends to `x₀`. -/
theorem exists_tendsto_of_isBoundaryEdge {f : F} {k : Fin 3}
    (hb : T.IsBoundaryEdge (T.side f k)) {x₀ : idealTriangle}
    (hx₀ : (x₀ : Fin 3 → ℝ) (k + 2) = 0) {α : Type*} {l : Filter α} {c : α → S}
    (hc : Tendsto c l (𝓝 (T.faceMap f x₀))) :
    ∃ ξ : α → idealTriangle, Tendsto ξ l (𝓝 x₀) ∧ ∀ᶠ a in l, T.faceMap f (ξ a) = c a := by
  classical
  set W : Set idealTriangle :=
    {x | 0 < (x : Fin 3 → ℝ) k ∧ 0 < (x : Fin 3 → ℝ) (k + 1)} with hW
  have hWo : IsOpen W :=
    (isOpen_lt continuous_const ((continuous_apply k).comp continuous_subtype_val)).inter
      (isOpen_lt continuous_const ((continuous_apply (k + 1)).comp continuous_subtype_val))
  have hx₀W : x₀ ∈ W := idealTriangle_pos_of_side x₀.2 hx₀
  let ξ : α → idealTriangle := fun a =>
    if h : ∃ x ∈ W, T.faceMap f x = c a then h.choose else x₀
  have hξ : ∀ a x, x ∈ W → T.faceMap f x = c a → ξ a = x := by
    intro a x hx hxa
    have h : ∃ x ∈ W, T.faceMap f x = c a := ⟨x, hx, hxa⟩
    simp only [ξ, dif_pos h]
    obtain ⟨-, hya⟩ := h.choose_spec
    exact (eq_of_faceMap_eq_of_pos_of_isBoundaryEdge hb hx (hya.trans hxa.symm)).2
  refine ⟨ξ, ?_, ?_⟩
  · rw [tendsto_nhds]
    intro O hO hxO
    have hopen := isOpen_image_faceMap_of_isBoundaryEdge hb (hO.inter hWo) fun x hx => hx.2
    have hmem : T.faceMap f x₀ ∈ T.faceMap f '' (O ∩ W) := ⟨x₀, ⟨hxO, hx₀W⟩, rfl⟩
    filter_upwards [hc (hopen.mem_nhds hmem)] with a ha
    obtain ⟨x, ⟨hxO', hxW⟩, hxa⟩ := ha
    rw [mem_preimage, hξ a x hxW hxa]
    exact hxO'
  · have hopen := isOpen_image_faceMap_of_isBoundaryEdge hb hWo fun x hx => hx
    filter_upwards [hc (hopen.mem_nhds ⟨x₀, hx₀W, rfl⟩)] with a ha
    obtain ⟨x, hxW, hxa⟩ := ha
    rw [hξ a x hxW hxa, hxa]

/-- A point of a boundary edge which is also an edge of a second triangulation has a parameter
on the side of the first triangulation that carries the edge. -/
theorem exists_isSidePoint_of_edgeSet_eq {f : F} {k : Fin 3} {f' : F'} {k' : Fin 3}
    (hb : T.IsBoundaryEdge (T.side f k))
    (hedge : T'.edgeSet (T'.side f' k') = T.edgeSet (T.side f k)) {t : ℝ} {s : S}
    (h : T'.IsSidePoint f' k' t s) : ∃ t₁, T.IsSidePoint f k t₁ s := by
  have hs : s ∈ T.edgeSet (T.side f k) := by
    rw [← hedge]
    exact mem_edgeSet_iff_isSidePoint.2 ⟨f', k', t, rfl, h⟩
  obtain ⟨f₁, k₁, t₁, he, h₁⟩ := mem_edgeSet_iff_isSidePoint.1 hs
  obtain ⟨p₀, -, huniq⟩ := hb
  have h2 : (f₁, k₁) = (f, k) := (huniq (f₁, k₁) he).trans (huniq (f, k) rfl).symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
  exact ⟨t₁, h₁⟩

/-! ### A face in a chart, up to the sides -/

section Chart

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- A face of a smooth ideal triangulation, read in the chart at the image `s` of a point of the
plane triangle, side points included: the plane map is smooth within the plane triangle at that
point, and its derivative within the plane triangle carries the standard basis of the plane to a
basis that defines the orientation at `s`. -/
theorem IsSmooth.exists_hasFDerivWithinAt_extChartAt {o : Manifold.Orientation (𝓡∂ 2) S}
    (hT : T.IsSmooth (𝓡∂ 2) o) (f : F) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : planeToTriangle p ∈ idealTriangle) {s : S}
    (hs : T.faceMap f ⟨planeToTriangle p, hp⟩ = s) :
    ∃ (g : EuclideanSpace ℝ (Fin 2) → S)
      (D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
      (h : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2),
      (∀ (q : EuclideanSpace ℝ (Fin 2)) (hq : planeToTriangle q ∈ idealTriangle),
        g q = T.faceMap f ⟨planeToTriangle q, hq⟩) ∧
      ContinuousWithinAt g (planeToTriangle ⁻¹' idealTriangle) p ∧
      ContDiffWithinAt ℝ ∞ (extChartAt (𝓡∂ 2) s ∘ g) (planeToTriangle ⁻¹' idealTriangle) p ∧
      HasFDerivWithinAt (extChartAt (𝓡∂ 2) s ∘ g) D (planeToTriangle ⁻¹' idealTriangle) p ∧
      (∀ i, b i = D (EuclideanSpace.single i 1)) ∧
      (b.reindex (finCongr h.symm)).orientation = o.toFun s := by
  subst hs
  obtain ⟨h, hf⟩ := hT
  obtain ⟨g, hg1, hg2, hg3⟩ := hf f
  have hgw : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ g
      (planeToTriangle ⁻¹' idealTriangle) p := hg2 p hp
  obtain ⟨b, hb, hbo⟩ := hg3 p hp
  have hgp : g p = T.faceMap f ⟨planeToTriangle p, hp⟩ := hg1 p hp
  rw [← hgp]
  refine ⟨g, mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g
    (planeToTriangle ⁻¹' idealTriangle) p, b, h, hg1, hgw.continuousWithinAt, ?_, ?_, hb, hbo⟩
  · have h1 := (contMDiffWithinAt_iff.1 hgw).2
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      Function.comp_id, modelWithCornersSelf_coe, range_id, id_eq, preimage_id,
      inter_univ] at h1
    exact h1
  · have h2 := (hgw.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, modelWithCornersSelf_coe, range_id, id_eq,
      preimage_id, inter_univ] at h2
    exact h2

/-! ### The change of parameter along a common boundary edge -/

/-- **The change of parameter along a boundary edge is smooth and increasing, locally.**  Let
`T` and `T'` be ideal triangulations of a surface that are smooth for the same orientation, let
the side `k` of the face `f` of `T` lie on a boundary edge, and let `u` be a function such that
every point at the parameter `t` of the side `k'` of the face `f'` of `T'` is the point at the
parameter `u t` of the side `k` of `f`.  Then at every `t` between `0` and `1` the function `u`
is smooth and has a positive derivative. -/
theorem IsSmooth.exists_hasDerivAt_pos_of_isSidePoint {o : Manifold.Orientation (𝓡∂ 2) S}
    (hT : T.IsSmooth (𝓡∂ 2) o) (hT' : T'.IsSmooth (𝓡∂ 2) o) {f : F} {k : Fin 3} {f' : F'}
    {k' : Fin 3} (hb : T.IsBoundaryEdge (T.side f k)) {u : ℝ → ℝ}
    (hu : ∀ t s, T'.IsSidePoint f' k' t s → T.IsSidePoint f k (u t) s) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ c, 0 < c ∧ HasDerivAt u c t ∧ ContDiffAt ℝ ∞ u t := by
  obtain ⟨ht0, ht1⟩ := ht
  have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds ht0 ht1
  -- the point of the common edge, seen from the two triangulations
  obtain ⟨x, hx2, hx1, hxs⟩ := hu t _ (T'.isSidePoint_faceMap_sideAt f' k' ht0 ht1)
  have hxpos := idealTriangle_pos_of_side x.2 hx2
  have hut : u t ∈ Ioo (0 : ℝ) 1 := by
    rw [← hx1]
    exact ⟨hxpos.2, idealTriangle_lt_one x.2 _⟩
  have hIoo' : Ioo (0 : ℝ) 1 ∈ 𝓝 (u t) := Ioo_mem_nhds hut.1 hut.2
  set A : Set (EuclideanSpace ℝ (Fin 2)) := planeToTriangle ⁻¹' idealTriangle with hA
  set p' : EuclideanSpace ℝ (Fin 2) := sideLine k' t with hp'
  set p : EuclideanSpace ℝ (Fin 2) := sideLine k (u t) with hp
  have hp'A : planeToTriangle p' ∈ idealTriangle := sideLine_mem k' ⟨ht0, ht1⟩
  have hpA : planeToTriangle p ∈ idealTriangle := sideLine_mem k hut
  have hpx : planeToTriangle p = (x : Fin 3 → ℝ) := by
    rw [hp, planeToTriangle_sideLine, ← hx1, ← eq_sideAt x.2 hx2]
  set s : S := T.faceMap f x with hs
  have hps : T.faceMap f ⟨planeToTriangle p, hpA⟩ = s := by
    rw [hs]
    exact congrArg (T.faceMap f) (Subtype.ext hpx)
  have hp's : T'.faceMap f' ⟨planeToTriangle p', hp'A⟩ = s := by
    rw [hxs]
    exact congrArg (T'.faceMap f') (Subtype.ext (planeToTriangle_sideLine k' t))
  obtain ⟨g, D, b, h, hg, -, hgw, hgD, hb1, hbo⟩ :=
    hT.exists_hasFDerivWithinAt_extChartAt f hpA hps
  obtain ⟨g', D', b', h', hg', hgc', hgw', hgD', hb1', hbo'⟩ :=
    hT'.exists_hasFDerivWithinAt_extChartAt f' hp'A hp's
  -- the two bases define the same orientation
  have ho : b.orientation = b'.orientation := by
    have h1 : (b.reindex (finCongr h.symm)).orientation =
        (b'.reindex (finCongr h.symm)).orientation := hbo.trans hbo'.symm
    rw [Basis.orientation_reindex, Basis.orientation_reindex] at h1
    exact (Orientation.reindex ℝ _ (finCongr h.symm)).injective h1
  have hpos := Basis.det_mul_det_pos_of_orientation_eq
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis b b' (D := (D : _ →ₗ[ℝ] _))
    (D' := (D' : _ →ₗ[ℝ] _)) (fun i => by simpa using hb1 i) (fun i => by simpa using hb1' i) ho
  have hDne : D.det ≠ 0 := fun h0 => by
    rw [ContinuousLinearMap.det] at h0
    rw [h0, zero_mul] at hpos
    exact lt_irrefl _ hpos
  set De : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    D.toContinuousLinearEquivOfDetNeZero hDne with hDe
  have hDeD : ∀ v, De.symm (D v) = v := fun v => by
    rw [← D.toContinuousLinearEquivOfDetNeZero_apply hDne]
    exact De.symm_apply_apply v
  set M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (De.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp D' with hM
  have hMdet : 0 < M.det := by
    have hcomp : D.comp M = D' := by
      ext v : 1
      rw [hM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ← D.toContinuousLinearEquivOfDetNeZero_apply hDne, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
    have h3 : (D.comp M).det = D.det * M.det := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.det,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    have h2 : 0 < D.det * D.det * M.det := by
      rw [mul_assoc, ← h3, hcomp]
      exact hpos
    have h4 : 0 < D.det * D.det := mul_self_pos.2 hDne
    exact (pos_iff_pos_of_mul_pos h2).1 h4
  -- the second face read in the first one, near the point
  have hgp' : g' p' = T.faceMap f x := by
    rw [hg' p' hp'A, hp's]
  have hc : Tendsto g' (𝓝[A] p') (𝓝 (T.faceMap f x)) := by
    rw [← hgp']
    exact hgc'
  obtain ⟨ξ, hξt, hξe⟩ := exists_tendsto_of_isBoundaryEdge hb hx2 hc
  have hξp' : ξ p' = x := by
    have h1 : T.faceMap f (ξ p') = g' p' := hξe.self_of_nhdsWithin hp'A
    exact (eq_of_faceMap_eq_of_pos_of_isBoundaryEdge hb hxpos (h1.trans hgp')).2
  set κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q => triangleToPlane (ξ q : Fin 3 → ℝ) with hκ
  have hκtri : ∀ q, planeToTriangle (κ q) = (ξ q : Fin 3 → ℝ) := fun q =>
    planeToTriangle_triangleToPlane (ξ q).2
  have hκA : ∀ q, κ q ∈ A := fun q => by
    change planeToTriangle (κ q) ∈ idealTriangle
    rw [hκtri]
    exact (ξ q).2
  have hκp' : κ p' = p := by
    have h1 : planeToTriangle (κ p') = planeToTriangle p := by rw [hκtri, hξp', hpx]
    have h2 := congrArg triangleToPlane h1
    rwa [triangleToPlane_planeToTriangle, triangleToPlane_planeToTriangle] at h2
  have hκt : Tendsto κ (𝓝[A] p') (𝓝[A] (κ p')) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hκA⟩
    have h1 : Tendsto (fun q => (ξ q : Fin 3 → ℝ)) (𝓝[A] p') (𝓝 (x : Fin 3 → ℝ)) :=
      (continuous_subtype_val.tendsto x).comp hξt
    have h2 := (continuous_triangleToPlane.tendsto (x : Fin 3 → ℝ)).comp h1
    have h3 : κ p' = triangleToPlane (x : Fin 3 → ℝ) := by rw [hκ]; simp only [hξp']
    rw [h3]
    exact h2
  have hcomp : (extChartAt (𝓡∂ 2) s ∘ g) ∘ κ =ᶠ[𝓝[A] p'] extChartAt (𝓡∂ 2) s ∘ g' := by
    filter_upwards [hξe] with q hq
    simp only [Function.comp_apply]
    rw [hg (κ q) (hκA q), ← hq]
    exact congrArg _ (congrArg (T.faceMap f) (Subtype.ext (hκtri q)))
  have hκD : HasFDerivWithinAt κ M A p' := by
    refine HasFDerivWithinAt.of_comp_of_leftInverse (f := extChartAt (𝓡∂ 2) s ∘ g) (f' := D)
      hκt ?_ hgD' hcomp hDeD hp'A
    rw [hκp']
    exact hgD
  -- along the side
  have hl : Tendsto (sideLine k') (𝓝 t) (𝓝[A] p') := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hasDerivAt_sideLine k' t).continuousAt.tendsto, ?_⟩
    filter_upwards [hIoo] with τ hτ using sideLine_mem k' hτ
  have hside : ∀ᶠ τ in 𝓝 t, planeToTriangle (κ (sideLine k' τ)) (k + 2) = 0 ∧
      planeToTriangle (κ (sideLine k' τ)) (k + 1) = u τ := by
    filter_upwards [hl.eventually hξe, hIoo] with τ hτ hτI
    have h1 : g' (sideLine k' τ) = T'.faceMap f' ⟨sideAt k' τ, sideAt_mem k' hτI.1 hτI.2⟩ := by
      rw [hg' _ (sideLine_mem k' hτI)]
      exact congrArg (T'.faceMap f') (Subtype.ext (planeToTriangle_sideLine k' τ))
    obtain ⟨y, hy2, hy1, hys⟩ := hu τ _ (T'.isSidePoint_faceMap_sideAt f' k' hτI.1 hτI.2)
    have hyξ : ξ (sideLine k' τ) = y :=
      (eq_of_faceMap_eq_of_pos_of_isBoundaryEdge hb (idealTriangle_pos_of_side y.2 hy2)
        (hτ.trans (h1.trans hys.symm))).2
    rw [hκtri, hyξ]
    exact ⟨hy2, hy1⟩
  set v' : EuclideanSpace ℝ (Fin 2) := sideLine k' 1 - sideLine k' 0 with hv'
  have hκl : HasDerivWithinAt (κ ∘ sideLine k') (M v') (Ioo (0 : ℝ) 1) t :=
    hκD.comp_hasDerivWithinAt t (hasDerivAt_sideLine k' t).hasDerivWithinAt
      fun τ hτ => sideLine_mem k' hτ
  have hcoord : ∀ j : Fin 3, HasDerivAt (fun τ => planeToTriangle (κ (sideLine k' τ)) j)
      (planeLin j (M v')) t := fun j => by
    have h1 : HasDerivWithinAt
        ((fun q : EuclideanSpace ℝ (Fin 2) => planeToTriangle q j) ∘ (κ ∘ sideLine k'))
        (planeLin j (M v')) (Ioo (0 : ℝ) 1) t :=
      (hasFDerivAt_planeToTriangle j _).comp_hasDerivWithinAt t hκl
    exact h1.hasDerivAt hIoo
  have hzero : planeLin (k + 2) (M v') = 0 := by
    have h1 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (planeLin (k + 2) (M v')) t :=
      (hcoord (k + 2)).congr_of_eventuallyEq (hside.mono fun τ hτ => hτ.1.symm)
    exact h1.unique (hasDerivAt_const t (0 : ℝ))
  have hud : HasDerivAt u (planeLin (k + 1) (M v')) t :=
    (hcoord (k + 1)).congr_of_eventuallyEq (hside.mono fun τ hτ => hτ.2.symm)
  -- the sign of the derivative
  set c₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 3, 1 / 3] with hc₀
  have hc₀j : ∀ j, planeToTriangle c₀ j = 1 / 3 := by
    intro j
    fin_cases j <;> norm_num [planeToTriangle, hc₀]
  have hc₀A : c₀ ∈ A := planeToTriangle_mem_of_pos fun j => by rw [hc₀j]; norm_num
  have hy' : c₀ - p' ∈ posTangentConeAt A p' :=
    sub_mem_posTangentConeAt_of_segment_subset (convex_planeTriangle.segment_subset hp'A hc₀A)
  have hmin : IsLocalMinOn (fun q => planeToTriangle (κ q) (k + 2)) A p' := by
    refine Eventually.of_forall fun q => ?_
    change planeToTriangle (κ p') (k + 2) ≤ planeToTriangle (κ q) (k + 2)
    rw [hκp', hpx, hx2]
    exact idealTriangle_nonneg (hκA q) (k + 2)
  have hder : HasFDerivWithinAt (fun q => planeToTriangle (κ q) (k + 2))
      ((planeLin (k + 2)).comp M) A p' :=
    (hasFDerivAt_planeToTriangle (k + 2) (κ p')).comp_hasFDerivWithinAt p' hκD
  have hα : 0 ≤ ((planeLin (k + 2)).comp M) (c₀ - p') :=
    hmin.hasFDerivWithinAt_nonneg hder hy'
  rw [ContinuousLinearMap.comp_apply] at hα
  have hw := det_mul_wedge M v' (c₀ - p')
  have hw1 := planeLin_wedge k (M v') (M (c₀ - p'))
  have hw2 := planeLin_wedge k' v' (c₀ - p')
  have e1 : planeLin (k' + 1) v' = 1 := by
    rw [hv', planeLin_sideLine, sideAt_add_one, sideAt_add_one]
    ring
  have e2 : planeLin (k' + 2) v' = 0 := by
    rw [hv', planeLin_sideLine, sideAt_add_two, sideAt_add_two]
    ring
  have e3 : planeLin (k' + 2) (c₀ - p') = 1 / 3 := by
    rw [← planeToTriangle_sub, hc₀j, hp', planeToTriangle_sideLine, sideAt_add_two]
    ring
  have hprod : planeLin (k + 1) (M v') * planeLin (k + 2) (M (c₀ - p')) = M.det * (1 / 3) := by
    rw [hzero, mul_zero, sub_zero] at hw1
    rw [e1, e2, e3, mul_zero, sub_zero, one_mul] at hw2
    rw [hw1, hw, ← hw2]
  have hupos : 0 < planeLin (k + 1) (M v') := by
    have h1 : 0 < planeLin (k + 1) (M v') * planeLin (k + 2) (M (c₀ - p')) := by
      rw [hprod]
      positivity
    rcases hα.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at h1
      exact absurd h1 (lt_irrefl _)
    · exact (pos_iff_pos_of_mul_pos h1).2 h0
  refine ⟨_, hupos, hud, ?_⟩
  -- smoothness, by the inverse function theorem in one variable
  set v : EuclideanSpace ℝ (Fin 2) := sideLine k 1 - sideLine k 0 with hv
  have hDv : D v ≠ 0 := by
    intro h0
    have h1 : v = 0 := by rw [← hDeD v, h0, map_zero]
    have h2 : planeLin (k + 1) v = 1 := by
      rw [hv, planeLin_sideLine, sideAt_add_one, sideAt_add_one]
      ring
    rw [h1, map_zero] at h2
    exact zero_ne_one h2
  obtain ⟨i, hi⟩ : ∃ i, D v i ≠ 0 := by
    by_contra hcon
    refine hDv ?_
    ext i
    by_contra hi'
    exact hcon ⟨i, by simpa using hi'⟩
  have hH : ContDiffAt ℝ ∞ (fun τ => (extChartAt (𝓡∂ 2) s ∘ g) (sideLine k τ) i) (u t) := by
    have h1 : ContDiffWithinAt ℝ ∞ ((extChartAt (𝓡∂ 2) s ∘ g) ∘ sideLine k) (Ioo (0 : ℝ) 1)
        (u t) :=
      hgw.comp (u t) (contDiff_sideLine k).contDiffAt.contDiffWithinAt fun τ hτ =>
        sideLine_mem k hτ
    exact ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contDiffAt).comp
      (u t) (h1.contDiffAt hIoo')
  have hHd : HasDerivAt (fun τ => (extChartAt (𝓡∂ 2) s ∘ g) (sideLine k τ) i) (D v i) (u t) := by
    have h1 : HasDerivAt ((extChartAt (𝓡∂ 2) s ∘ g) ∘ sideLine k) (D v) (u t) :=
      (hgD.comp_hasDerivWithinAt (u t) (hasDerivAt_sideLine k (u t)).hasDerivWithinAt
        fun τ hτ => sideLine_mem k hτ).hasDerivAt hIoo'
    exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      (u t) h1
  have hH' : ContDiffAt ℝ ∞ (fun τ => (extChartAt (𝓡∂ 2) s ∘ g') (sideLine k' τ) i) t := by
    have h1 : ContDiffWithinAt ℝ ∞ ((extChartAt (𝓡∂ 2) s ∘ g') ∘ sideLine k') (Ioo (0 : ℝ) 1)
        t :=
      hgw'.comp t (contDiff_sideLine k').contDiffAt.contDiffWithinAt fun τ hτ =>
        sideLine_mem k' hτ
    exact ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contDiffAt).comp
      t (h1.contDiffAt hIoo)
  have hrel : ∀ᶠ τ in 𝓝 t, (extChartAt (𝓡∂ 2) s ∘ g) (sideLine k (u τ)) i =
      (extChartAt (𝓡∂ 2) s ∘ g') (sideLine k' τ) i := by
    filter_upwards [hIoo] with τ hτI
    obtain ⟨y, hy2, hy1, hys⟩ := hu τ _ (T'.isSidePoint_faceMap_sideAt f' k' hτI.1 hτI.2)
    have hyI : u τ ∈ Ioo (0 : ℝ) 1 := by
      rw [← hy1]
      exact ⟨(idealTriangle_pos_of_side y.2 hy2).2, idealTriangle_lt_one y.2 _⟩
    have h1 : g (sideLine k (u τ)) = T.faceMap f y := by
      rw [hg _ (sideLine_mem k hyI)]
      refine congrArg (T.faceMap f) (Subtype.ext ?_)
      change planeToTriangle (sideLine k (u τ)) = (y : Fin 3 → ℝ)
      rw [planeToTriangle_sideLine, ← hy1, ← eq_sideAt y.2 hy2]
    have h2 : g' (sideLine k' τ) = T'.faceMap f' ⟨sideAt k' τ, sideAt_mem k' hτI.1 hτI.2⟩ := by
      rw [hg' _ (sideLine_mem k' hτI)]
      exact congrArg (T'.faceMap f') (Subtype.ext (planeToTriangle_sideLine k' τ))
    simp only [Function.comp_apply]
    rw [h1, h2, hys]
  exact contDiffAt_of_comp_eventuallyEq_real (by simp) hH hHd hi hH' hud.continuousAt hrel

/-- **The change of parameter along a common boundary edge.**  Let `T` and `T'` be ideal
triangulations of a surface that are smooth for the same orientation, and let a boundary edge of
`T`, the side `k` of the face `f`, be as a set a boundary edge of `T'`, the side `k'` of the
face `f'`.  Then the two parametrisations of the edge differ by an increasing diffeomorphism `u`
of the open interval from `0` to `1`: the point of the side of `T'` at the parameter `t` is the
point of the side of `T` at the parameter `u t`, and `u` is smooth with positive derivative and
maps the interval onto itself. -/
theorem IsSmooth.exists_sideTransition {o : Manifold.Orientation (𝓡∂ 2) S}
    (hT : T.IsSmooth (𝓡∂ 2) o) (hT' : T'.IsSmooth (𝓡∂ 2) o) {f : F} {k : Fin 3} {f' : F'}
    {k' : Fin 3} (hb : T.IsBoundaryEdge (T.side f k)) (hb' : T'.IsBoundaryEdge (T'.side f' k'))
    (hedge : T'.edgeSet (T'.side f' k') = T.edgeSet (T.side f k)) :
    ∃ u : ℝ → ℝ, ContDiffOn ℝ ∞ u (Ioo 0 1) ∧ (∀ t ∈ Ioo (0 : ℝ) 1, 0 < deriv u t) ∧
      MapsTo u (Ioo 0 1) (Ioo 0 1) ∧ SurjOn u (Ioo 0 1) (Ioo 0 1) ∧
      ∀ t s, T'.IsSidePoint f' k' t s → T.IsSidePoint f k (u t) s := by
  have hex : ∀ t : ℝ, ∃ t₁ : ℝ, ∀ s, T'.IsSidePoint f' k' t s → T.IsSidePoint f k t₁ s := by
    intro t
    by_cases h : ∃ s, T'.IsSidePoint f' k' t s
    · obtain ⟨s, hs⟩ := h
      obtain ⟨t₁, h₁⟩ := exists_isSidePoint_of_edgeSet_eq hb hedge hs
      exact ⟨t₁, fun s' hs' => hs.eq hs' ▸ h₁⟩
    · exact ⟨0, fun s hs => absurd ⟨s, hs⟩ h⟩
  choose u hu using hex
  have hloc := fun t ht => hT.exists_hasDerivAt_pos_of_isSidePoint hT' hb hu (t := t) ht
  refine ⟨u, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t₁ ht₁ => ?_, hu⟩
  · obtain ⟨c, -, -, hc⟩ := hloc t ht
    exact hc.contDiffWithinAt
  · obtain ⟨c, hc0, hc, -⟩ := hloc t ht
    rw [hc.deriv]
    exact hc0
  · exact (hu t _ (T'.isSidePoint_faceMap_sideAt f' k' ht.1 ht.2)).pos_lt_one
  · have h₁ := T.isSidePoint_faceMap_sideAt f k ht₁.1 ht₁.2
    obtain ⟨t, h⟩ := exists_isSidePoint_of_edgeSet_eq hb' hedge.symm h₁
    exact ⟨t, h.pos_lt_one, (hu t _ h).param_eq h₁⟩

end Chart

end Surface.IdealTriangulation
