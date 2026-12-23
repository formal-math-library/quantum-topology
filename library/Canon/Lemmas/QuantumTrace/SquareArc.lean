/-
Vertical arcs of a glued space of ideal triangles: inside a face and across an inner edge.
-/
import Canon.Lemmas.QuantumTrace.TriangleArc
import Canon.Lemmas.Surface.IdealRealization.MapSmooth
import Canon.Lemmas.Skein.StripGluing
import Canon.Lemmas.Skein.VerticalTangle
import Canon.Skein.TangleGluing

/-!
# Vertical arcs inside a face and across an inner edge

Lemmas about the simplest stated tangles over a glued space of ideal triangles, the vertical
arcs, and about the stated tangles of the pieces that glue to them.  They serve the tests of the
quantum trace on a surface made of more than one triangle.

## Main definitions

* `Surface.IdealRealization.faceCurve`: a curve of the glued space that runs in one face, given
  in barycentric coordinates; `Surface.IdealRealization.IsFaceArc` says that it is a regular arc
  from the boundary to the boundary which avoids the sides glued to other sides.
* `Surface.IdealRealization.crossCurve`: the curve that goes around a vertex of one face, crosses
  an inner edge at its midpoint and goes around a vertex of the face on the other side;
  `Surface.IdealRealization.IsCrossing` is the condition on the two corners.

## Main results

* `Surface.IdealRealization.IsFaceArc.isTangleParam`,
  `Surface.IdealRealization.IsCrossing.isTangleParam`: the vertical bands over these curves
  parametrise tangles.
* `Skein.isGluing_faceArc_iff`: the stated tangles of the pieces of a gluing of two surfaces
  that glue to the vertical arc over a face arc are that arc in its own face, with the same
  states, and nothing else.
* `Skein.isGluing_crossArc_iff`: the pairs of stated tangles that glue to the vertical arc
  across the edge of a gluing are the two corner arcs with a common state at the edge.
-/

open Topology Set Module
open scoped Manifold ContDiff

noncomputable section

namespace Surface

section Immersion

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S]

/-- A regular curve of the plane composed with a map which is smooth on a set `P` of the plane,
with injective differential at the points of `P`, is regular at every time of a set `D` of times
that it maps into `P`: smooth within `D`, with nonzero velocity within `D`. -/
theorem mfderivWithin_comp_curve_ne_zero_at {g : EuclideanSpace ℝ (Fin 2) → S}
    {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hsm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ g P)
    (hinj : ∀ p ∈ P, Function.Injective
      (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g P p))
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} (hc : ContDiff ℝ ∞ c) {D : Set ℝ}
    (hmem : ∀ t ∈ D, c t ∈ P) {t : ℝ} (ht : t ∈ D) (hD : UniqueDiffWithinAt ℝ D t)
    (hc' : deriv c t ≠ 0) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) I ∞ (g ∘ c) D t ∧ mfderivWithin 𝓘(ℝ, ℝ) I (g ∘ c) D t ≠ 0 := by
  have hmaps : D ⊆ c ⁻¹' P := hmem
  have hcm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ c := hc.contMDiff
  refine ⟨(hsm (c t) (hmem t ht)).comp t hcm.contMDiffAt.contMDiffWithinAt hmaps, fun h0 => ?_⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) D t := uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hD
  have hcd : DifferentiableAt ℝ c t := hc.differentiable (by simp) t
  rw [mfderivWithin_comp t ((hsm _ (hmem t ht)).mdifferentiableWithinAt (by simp))
    hcd.mdifferentiableAt.mdifferentiableWithinAt hmaps hu] at h0
  have h1 : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g P
      (c t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) c D t (1 : ℝ)) = 0 :=
    DFunLike.congr_fun h0 (1 : ℝ)
  have h2 := hinj _ (hmem t ht) (h1.trans (map_zero _).symm)
  rw [mfderivWithin_eq_fderivWithin, hcd.fderivWithin hD] at h2
  exact hc' h2

end Immersion

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-- **A curve read in a chart.**  Let `γ` be a curve of the glued space which is continuous at
the time `t₀` within a set `D` of times, and which, read in a chart of the atlas around `γ t₀`,
agrees near `t₀` within `D` with a smooth curve `ℓ` of the plane with nonzero velocity at `t₀`.
Then `γ` is smooth at `t₀` within `D`, with nonzero velocity. -/
theorem mfderivWithin_ne_zero_of_chart [hs : Fact (SideLeTwo side)]
    {γ : ℝ → IdealRealization side} {D : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ D)
    (hD : UniqueDiffWithinAt ℝ D t₀) (hcont : ContinuousWithinAt γ D t₀)
    {c : OpenPartialHomeomorph (IdealRealization side) (EuclideanHalfSpace 2)}
    (hc : c ∈ atlasSet hs.out) (hz : γ t₀ ∈ c.source) {ℓ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hℓ : ContDiff ℝ ∞ ℓ) (hℓ' : deriv ℓ t₀ ≠ 0) (hev : ∀ᶠ t in 𝓝[D] t₀, (c (γ t)).1 = ℓ t) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ D t₀ ∧
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ D t₀ ≠ 0 := by
  obtain ⟨φ, hφ, hev'⟩ := exists_isPosAffine_chart hs.out hc (chartAt_mem_atlasSet (γ t₀)) hz
    (mem_chart_source _ _)
  have h1 : ∀ᶠ t in 𝓝[D] t₀,
      (chartAt (EuclideanHalfSpace 2) (γ t₀) (γ t)).1 = φ (ℓ t) := by
    filter_upwards [hcont.eventually hev', hev] with t a b
    rw [a, b]
  obtain ⟨L, hL, hd⟩ := hφ.hasFDerivAt
  have hcd : ContDiff ℝ ∞ fun t => φ (ℓ t) := (hφ.contDiff ∞).comp hℓ
  refine ⟨?_, ?_⟩
  · rw [contMDiffWithinAt_iff_target]
    refine ⟨hcont, ?_⟩
    rw [contMDiffWithinAt_iff_contDiffWithinAt]
    exact hcd.contDiffWithinAt.congr_of_eventuallyEq h1 (h1.self_of_nhdsWithin ht₀)
  · have hℓd : HasDerivAt ℓ (deriv ℓ t₀) t₀ := (hℓ.differentiable (by simp) t₀).hasDerivAt
    have hcomp : HasFDerivAt (fun t => φ (ℓ t)) (L.comp (ContinuousLinearMap.toSpanSingleton ℝ
        (deriv ℓ t₀))) t₀ := (hd (ℓ t₀)).comp t₀ hℓd.hasFDerivAt
    have hmf : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ D t₀
        (L.comp (ContinuousLinearMap.toSpanSingleton ℝ (deriv ℓ t₀))) := by
      refine ⟨hcont, ?_⟩
      simp only [writtenInExtChartAt, mfld_simps]
      exact hcomp.hasFDerivWithinAt.congr_of_eventuallyEq h1 (h1.self_of_nhdsWithin ht₀)
    rw [hmf.mfderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hD)]
    intro h0
    have h2 : L (deriv ℓ t₀) = 0 := by
      have h1' : L (ContinuousLinearMap.toSpanSingleton ℝ (deriv ℓ t₀) (1 : ℝ)) = 0 :=
        DFunLike.congr_fun h0 (1 : ℝ)
      rwa [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h1'
    let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearMap.equivOfDetNeZero
        (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) hL.ne'
    have h3 : A (deriv ℓ t₀) = 0 := h2
    exact hℓ' (A.map_eq_zero_iff.1 h3)


/-! ### Curves inside a face -/

/-- The curve of the glued space that runs in the face `f` along the curve `x` of the plane of
barycentric coordinates. -/
def faceCurve (side : F → Fin 3 → E) (f : F) (x : ℝ → Fin 3 → ℝ) (τ : ℝ) :
    IdealRealization side :=
  mkOfPlane side f (x τ)

/-- At a time when the curve `x` is in the ideal triangle, the curve of the face `f` is at the
corresponding point of that face. -/
theorem faceCurve_of_mem (f : F) {x : ℝ → Fin 3 → ℝ} {τ : ℝ} (h : x τ ∈ idealTriangle) :
    faceCurve side f x τ = mk side f ⟨x τ, h⟩ :=
  mkOfPlane_of_mem f h

/-- A point of a face that lies on no side glued to another side is identified with no other
point of the triangles. -/
theorem mk_eq_mk_iff_of_isBoundarySide (hs : SideLeTwo side) {f g : F} {x y : idealTriangle}
    (hx : ∀ j, (x : Fin 3 → ℝ) (j + 2) = 0 → IsBoundarySide side f j) :
    mk side g y = mk side f x ↔ g = f ∧ y = x := by
  constructor
  · intro h
    rcases (mk_eq_mk_iff hs).1 h with h' | ⟨k, l, hne, hkl, -, hxl, -, -⟩
    · exact h'
    · exact absurd (hx l hxl (g, k) hkl) hne
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A curve of a face, given in barycentric coordinates, is regular at every time of a set `D`
of times at which it stays in the ideal triangle: it is smooth within `D`, with nonzero velocity
within `D` where one of its coordinates has a nonzero derivative. -/
theorem mfderivWithin_faceCurve_ne_zero [Fact (SideLeTwo side)] (f : F) {x : ℝ → Fin 3 → ℝ}
    (hx : ∀ i, ContDiff ℝ ∞ fun τ => x τ i) (hsum : ∀ τ, x τ 0 + x τ 1 + x τ 2 = 1)
    {D : Set ℝ} (hmem : ∀ τ ∈ D, x τ ∈ idealTriangle) {t : ℝ} (ht : t ∈ D)
    (hD : UniqueDiffWithinAt ℝ D t) (hx' : ∃ i, deriv (fun s => x s i) t ≠ 0) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (faceCurve side f x) D t ∧
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (faceCurve side f x) D t ≠ 0 := by
  let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ => !₂[x τ 1, x τ 2]
  have hpc : ∀ τ, planeToTriangle (c τ) = x τ := by
    intro τ
    funext i
    have := hsum τ
    fin_cases i
    · change 1 - x τ 1 - x τ 2 = x τ 0
      linarith
    · rfl
    · rfl
  have hc : ContDiff ℝ ∞ c := by
    rw [contDiff_piLp]
    intro i
    fin_cases i
    · exact hx 1
    · exact hx 2
  have hcmem : ∀ τ ∈ D, c τ ∈ planeToTriangle ⁻¹' idealTriangle := by
    intro τ hτ
    change planeToTriangle (c τ) ∈ idealTriangle
    rw [hpc]
    exact hmem τ hτ
  have hc' : deriv c t ≠ 0 := by
    refine deriv_ne_zero_of_apply (hc.differentiable (by simp) t) ?_
    by_contra hcon
    push Not at hcon
    have h1 : deriv (fun s => x s 1) t = 0 := hcon 0
    have h2 : deriv (fun s => x s 2) t = 0 := hcon 1
    have hd : ∀ i, DifferentiableAt ℝ (fun s => x s i) t := fun i =>
      (hx i).differentiable (by simp) t
    have h0 : deriv (fun s => x s 0) t = 0 := by
      have he : (fun s => x s 0) = fun s => 1 - x s 1 - x s 2 := by
        funext s
        have := hsum s
        linarith
      have hh : HasDerivAt (fun s => 1 - x s 1 - x s 2)
          (0 - deriv (fun s => x s 1) t - deriv (fun s => x s 2) t) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hd 1).hasDerivAt).sub (hd 2).hasDerivAt
      rw [he, hh.deriv, h1, h2]
      simp
    obtain ⟨i, hi⟩ := hx'
    fin_cases i
    · exact hi h0
    · exact hi h1
    · exact hi h2
  have he : faceCurve side f x = planeFace side f ∘ c := by
    funext τ
    change mkOfPlane side f (x τ) = mkOfPlane side f (planeToTriangle (c τ))
    rw [hpc]
  rw [he]
  exact mfderivWithin_comp_curve_ne_zero_at (contMDiffOn_planeFace (side := side) f)
    (fun p hp => by
      obtain ⟨b, hb, -⟩ := exists_basis_mfderivWithin_planeFace (side := side) f hp
      exact injective_of_single_eq_basis
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2)
          (planeFace side f) (planeToTriangle ⁻¹' idealTriangle) p :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] _).toLinearMap b hb)
    hc hcmem ht hD hc'

/-- The curve `x` of the plane of barycentric coordinates is a *regular arc of the face `f`* of
the glued space: it is smooth with a nonzero velocity and injective on `[0, 1]`, it stays in the
ideal triangle, and it meets the sides of the triangle exactly at the times `0` and `1`, on
sides of `f` that are glued to no other side. -/
structure IsFaceArc (side : F → Fin 3 → E) (f : F) (x : ℝ → Fin 3 → ℝ) : Prop where
  contDiff : ∀ i, ContDiff ℝ ∞ fun τ => x τ i
  sum_eq : ∀ τ, x τ 0 + x τ 1 + x τ 2 = 1
  mem : ∀ τ ∈ Icc (0 : ℝ) 1, x τ ∈ idealTriangle
  deriv_ne : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ i, deriv (fun s => x s i) τ ≠ 0
  injOn : InjOn x (Icc 0 1)
  eq_zero_iff : ∀ τ ∈ Icc (0 : ℝ) 1, (∃ j, x τ j = 0) ↔ τ = 0 ∨ τ = 1
  boundary₀ : ∀ j, x 0 (j + 2) = 0 → IsBoundarySide side f j
  boundary₁ : ∀ j, x 1 (j + 2) = 0 → IsBoundarySide side f j

namespace IsFaceArc

variable {f : F} {x : ℝ → Fin 3 → ℝ}

/-- A point of a regular arc of a face lies on no side glued to another side. -/
theorem isBoundarySide (hx : IsFaceArc side f x) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {j : Fin 3}
    (hj : x τ (j + 2) = 0) : IsBoundarySide side f j := by
  rcases (hx.eq_zero_iff τ hτ).1 ⟨_, hj⟩ with rfl | rfl
  · exact hx.boundary₀ j hj
  · exact hx.boundary₁ j hj

/-- A point of the triangles is identified with a point of a regular arc of the face `f` only if
it is that point of the face `f`. -/
theorem mk_eq_faceCurve_iff (hs : SideLeTwo side) (hx : IsFaceArc side f x) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) {g : F} {y : idealTriangle} :
    IdealRealization.mk side g y = faceCurve side f x τ ↔ g = f ∧ (y : Fin 3 → ℝ) = x τ := by
  rw [faceCurve_of_mem f (hx.mem τ hτ),
    mk_eq_mk_iff_of_isBoundarySide hs (x := ⟨x τ, hx.mem τ hτ⟩) fun j hj =>
      hx.isBoundarySide hτ hj]
  exact and_congr_right fun _ => Subtype.ext_iff

/-- The curve of the glued space along a regular arc of a face is injective on `[0, 1]`. -/
theorem injOn_faceCurve (hs : SideLeTwo side) (hx : IsFaceArc side f x) :
    InjOn (faceCurve side f x) (Icc 0 1) := by
  intro τ hτ τ' hτ' he
  rw [faceCurve_of_mem f (hx.mem τ hτ)] at he
  exact hx.injOn hτ hτ' ((hx.mk_eq_faceCurve_iff hs hτ').1 he).2

/-- The curve of the glued space along a regular arc of a face meets the boundary exactly at
its two end points. -/
theorem faceCurve_mem_boundary_iff [Fact (SideLeTwo side)] (hx : IsFaceArc side f x) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    faceCurve side f x τ ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔ τ = 0 ∨ τ = 1 := by
  rw [faceCurve_of_mem f (hx.mem τ hτ), mk_mem_boundary_iff]
  constructor
  · rintro ⟨j, hj, -⟩
    exact (hx.eq_zero_iff τ hτ).1 ⟨_, hj⟩
  · intro h
    obtain ⟨i, hi⟩ := (hx.eq_zero_iff τ hτ).2 h
    have e : i + 1 + 2 = i := by fin_cases i <;> rfl
    exact ⟨i + 1, by rw [e]; exact hi, hx.isBoundarySide hτ (by rw [e]; exact hi)⟩

/-- **Vertical bands over a regular arc of a face.**  For two heights `h₀`, `h₁` and a
half-width `r > 0` with `2 r < |h₀ - h₁|`, the vertical band over a regular arc of a face of the
glued space, with the heights `h₀ + (h₁ - h₀) τ`, parametrises a boundary tangle of the thickened
glued space. -/
theorem isTangleParam [Fact (SideLeTwo side)] (hx : IsFaceArc side f x) {h₀ h₁ r : ℝ}
    (hr : 0 < r) (hh : 2 * r < |h₀ - h₁|) :
    Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
      (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => Skein.verticalBand (faceCurve side f x)
        (fun τ => h₀ + (h₁ - h₀) * τ) r) := by
  have hs : SideLeTwo side := Fact.out
  have hreg := fun τ (hτ : τ ∈ Icc (0 : ℝ) 1) =>
    mfderivWithin_faceCurve_ne_zero (side := side) f hx.contDiff hx.sum_eq hx.mem hτ
      (uniqueDiffOn_Icc_zero_one τ hτ) (hx.deriv_ne τ hτ)
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  refine Skein.isTangleParam_verticalArc (X := (𝓡∂ 2).boundary (IdealRealization side))
    (fun i : Fin 0 => i.elim0) (fun τ hτ => (hreg τ hτ).1) (fun τ hτ => (hreg τ hτ).2)
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn hr (hx.injOn_faceCurve hs)
    (fun τ hτ => hx.faceCurve_mem_boundary_iff hτ)
    ((hx.faceCurve_mem_boundary_iff h0mem).2 (Or.inl rfl))
    ((hx.faceCurve_mem_boundary_iff h1mem).2 (Or.inr rfl)) fun _ => ?_
  have : h₀ + (h₁ - h₀) * 0 - (h₀ + (h₁ - h₀) * 1) = h₀ - h₁ := by ring
  rw [this]
  exact hh

end IsFaceArc

/-- The segment around the corner between the sides `k + 1` and `k` is a regular arc of a face
whose sides `k + 1` and `k` are glued to no other side. -/
theorem isFaceArc_cornerPath {f : F} {k : Fin 3} (h₁ : IsBoundarySide side f (k + 1))
    (h₂ : IsBoundarySide side f k) : IsFaceArc side f (Skein.cornerPath k) where
  contDiff := Skein.contDiff_cornerPath k
  sum_eq := Skein.cornerPath_sum k
  mem := fun _ hτ => Skein.cornerPath_mem k hτ
  deriv_ne := fun τ _ => Skein.deriv_cornerPath_ne_zero k τ
  injOn := (Skein.injective_cornerPath k).injOn
  eq_zero_iff := fun τ _ => Skein.cornerPath_eq_zero_iff k τ
  boundary₀ := fun j hj => by
    rcases Skein.fin_three_cyclic k (j + 2) with e | e | e
    · obtain rfl : j = k + 1 := (by decide : ∀ j k : Fin 3, j + 2 = k → j = k + 1) j k e
      exact h₁
    · rw [e, Skein.cornerPath_add_one] at hj
      norm_num at hj
    · rw [e, Skein.cornerPath_add_two] at hj
      norm_num at hj
  boundary₁ := fun j hj => by
    rcases Skein.fin_three_cyclic k (j + 2) with e | e | e
    · rw [e, Skein.cornerPath_self] at hj
      norm_num at hj
    · rw [e, Skein.cornerPath_add_one] at hj
      norm_num at hj
    · obtain rfl : j = k := add_right_cancel e
      exact h₂

/-- The curve of the face `f` around its corner between the sides `k + 1` and `k` starts at the
middle of the side `k + 1`. -/
theorem faceCurve_cornerPath_zero (f : F) (k : Fin 3) :
    faceCurve side f (Skein.cornerPath k) 0 =
      mk side f ⟨sideAt (k + 1) (1 / 2), sideAt_mem _ (by norm_num) (by norm_num)⟩ := by
  rw [faceCurve_of_mem f (Skein.cornerPath_mem k (left_mem_Icc.2 zero_le_one))]
  exact congrArg (mk side f) (Subtype.ext (Skein.sideAt_eq_cornerPath_zero k).symm)

/-- The curve of the face `f` around its corner between the sides `k + 1` and `k` ends at the
middle of the side `k`. -/
theorem faceCurve_cornerPath_one (f : F) (k : Fin 3) :
    faceCurve side f (Skein.cornerPath k) 1 =
      mk side f ⟨sideAt k (1 / 2), sideAt_mem _ (by norm_num) (by norm_num)⟩ := by
  rw [faceCurve_of_mem f (Skein.cornerPath_mem k (right_mem_Icc.2 zero_le_one))]
  exact congrArg (mk side f) (Subtype.ext (Skein.sideAt_eq_cornerPath_one k).symm)

/-! ### Curves inside a face and maps of glued spaces -/

section Map

variable {F₁ E₁ : Type*} {side₁ : F₁ → Fin 3 → E₁} {φ : F₁ → F} {ψ : E₁ → E}

/-- A side whose image under a map of glued spaces is glued to no other side is glued to no
other side. -/
theorem IsBoundarySide.of_map (hφ : Function.Injective φ)
    (hc : ∀ f k, side (φ f) k = ψ (side₁ f k)) {f₁ : F₁} {k : Fin 3}
    (h : IsBoundarySide side (φ f₁) k) : IsBoundarySide side₁ f₁ k := by
  intro p hp
  have h' := h (φ p.1, p.2) (by rw [hc, hc, hp])
  exact Prod.ext (hφ (Prod.mk.inj h').1) (Prod.mk.inj h').2

/-- A regular arc of the image of a face under a map of glued spaces is a regular arc of that
face. -/
theorem IsFaceArc.of_map (hφ : Function.Injective φ) (hc : ∀ f k, side (φ f) k = ψ (side₁ f k))
    {f₁ : F₁} {x : ℝ → Fin 3 → ℝ} (hx : IsFaceArc side (φ f₁) x) : IsFaceArc side₁ f₁ x :=
  { hx with
    boundary₀ := fun j hj => (hx.boundary₀ j hj).of_map hφ hc
    boundary₁ := fun j hj => (hx.boundary₁ j hj).of_map hφ hc }

/-- A map of glued spaces sends a point to a point of a regular arc of the image of a face
exactly when it is the corresponding point of the same arc of that face. -/
theorem IsFaceArc.map_eq_faceCurve_iff (hs₁ : SideLeTwo side₁) (hs : SideLeTwo side)
    (hφ : Function.Injective φ) (hc : ∀ f k, side (φ f) k = ψ (side₁ f k)) {f₁ : F₁}
    {x : ℝ → Fin 3 → ℝ} (hx : IsFaceArc side (φ f₁) x) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (z : IdealRealization side₁) :
    map φ hφ ψ hc z = faceCurve side (φ f₁) x τ ↔ z = faceCurve side₁ f₁ x τ := by
  obtain ⟨g, y, rfl⟩ := exists_rep z
  rw [map_mk, hx.mk_eq_faceCurve_iff hs hτ, (hx.of_map hφ hc).mk_eq_faceCurve_iff hs₁ hτ,
    hφ.eq_iff]

/-- A map of glued spaces whose faces do not contain the face `f` sends no point to a point of
a regular arc of `f`. -/
theorem IsFaceArc.map_ne_faceCurve (hs : SideLeTwo side) (hφ : Function.Injective φ)
    (hc : ∀ f k, side (φ f) k = ψ (side₁ f k)) {f : F} {x : ℝ → Fin 3 → ℝ}
    (hx : IsFaceArc side f x) (hf : ∀ a, φ a ≠ f) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (z : IdealRealization side₁) : map φ hφ ψ hc z ≠ faceCurve side f x τ := by
  obtain ⟨g, y, rfl⟩ := exists_rep z
  rw [map_mk]
  exact fun h => hf g ((hx.mk_eq_faceCurve_iff hs hτ).1 h).1

end Map

/-! ### A curve across an inner edge -/

/-- The sides `k` of the face `f` and `l` of the face `g` are the two sides of an inner edge of
the glued space which a curve can cross from one boundary side to another: the two faces are
different, the two sides carry the same label, and the side `k + 1` of `f` and the side `l + 1`
of `g` are glued to no other side. -/
structure IsCrossing (side : F → Fin 3 → E) (f : F) (k : Fin 3) (g : F) (l : Fin 3) : Prop where
  ne : f ≠ g
  side_eq : side g l = side f k
  boundary_left : IsBoundarySide side f (k + 1)
  boundary_right : IsBoundarySide side g (l + 1)

/-- The curve of the glued space that crosses the inner edge carried by the side `k` of the
face `f` and the side `l` of the face `g`: it runs in `f` from the middle of the side `k + 1`,
at the time `0`, to the middle of the side `k`, at the time `1 / 2`, and then in `g` from the
middle of the side `l` to the middle of the side `l + 1`, at the time `1`.  In the chart around
the edge it is a segment of a straight line. -/
def crossCurve (side : F → Fin 3 → E) (f : F) (k : Fin 3) (g : F) (l : Fin 3) (t : ℝ) :
    IdealRealization side :=
  if t ≤ 1 / 2 then faceCurve side f (fun τ => Skein.cornerPath k (2 * τ)) t
  else faceCurve side g (fun τ => Skein.cornerPath l (2 - 2 * τ)) t

section Cross

variable {f g : F} {k l : Fin 3}

/-- A crossing may be read from the other side of its edge. -/
theorem IsCrossing.symm (h : IsCrossing side f k g l) : IsCrossing side g l f k :=
  ⟨h.ne.symm, h.side_eq.symm, h.boundary_right, h.boundary_left⟩

/-- The two sides of a crossing are different sides of the triangles. -/
theorem IsCrossing.pair_ne (h : IsCrossing side f k g l) : (g, l) ≠ (f, k) :=
  fun e => h.ne (Prod.mk.inj e).1.symm

/-- The side of a crossing is glued to another side. -/
theorem IsCrossing.not_isBoundarySide (h : IsCrossing side f k g l) :
    ¬ IsBoundarySide side f k :=
  fun hb => h.pair_ne (hb (g, l) h.side_eq)

/-- The first half of the crossing curve, as a point of the face `f`. -/
theorem crossCurve_of_le {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 1 / 2) :
    crossCurve side f k g l t =
      mk side f ⟨Skein.cornerPath k (2 * t), Skein.cornerPath_mem k ⟨by linarith, by linarith⟩⟩ := by
  unfold crossCurve
  rw [if_pos h]
  exact faceCurve_of_mem f _

/-- The second half of the crossing curve, as a point of the face `g`. -/
theorem crossCurve_of_lt {t : ℝ} (h : 1 / 2 < t) (h1 : t ≤ 1) :
    crossCurve side f k g l t =
      mk side g ⟨Skein.cornerPath l (2 - 2 * t),
        Skein.cornerPath_mem l ⟨by linarith, by linarith⟩⟩ := by
  unfold crossCurve
  rw [if_neg (not_le.2 h)]
  exact faceCurve_of_mem g _

/-- The crossing curve starts at the middle of the side `k + 1` of the face `f`. -/
theorem crossCurve_zero :
    crossCurve side f k g l 0 =
      mk side f ⟨sideAt (k + 1) (1 / 2), sideAt_mem _ (by norm_num) (by norm_num)⟩ := by
  rw [crossCurve_of_le le_rfl (by norm_num)]
  refine congrArg (mk side f) (Subtype.ext ?_)
  change Skein.cornerPath k (2 * 0) = sideAt (k + 1) (1 / 2)
  rw [Skein.sideAt_eq_cornerPath_zero, mul_zero]

/-- The crossing curve ends at the middle of the side `l + 1` of the face `g`. -/
theorem crossCurve_one :
    crossCurve side f k g l 1 =
      mk side g ⟨sideAt (l + 1) (1 / 2), sideAt_mem _ (by norm_num) (by norm_num)⟩ := by
  rw [crossCurve_of_lt (by norm_num) le_rfl]
  refine congrArg (mk side g) (Subtype.ext ?_)
  change Skein.cornerPath l (2 - 2 * 1) = sideAt (l + 1) (1 / 2)
  rw [Skein.sideAt_eq_cornerPath_zero]
  norm_num

/-- The point where the crossing curve crosses the edge, as a point of the face `g`. -/
theorem crossCurve_half (h : IsCrossing side f k g l) :
    crossCurve side f k g l (1 / 2) =
      mk side g ⟨Skein.cornerPath l 1, Skein.cornerPath_mem l ⟨zero_le_one, le_rfl⟩⟩ := by
  rw [crossCurve_of_le (by norm_num) le_rfl]
  refine mk_eq_mk_of_glued ⟨k, l, fun e => h.pair_ne e.symm, h.side_eq.symm, ?_, ?_, ?_, ?_⟩
  · norm_num [Skein.cornerPath_add_two]
  · norm_num [Skein.cornerPath_add_two]
  · norm_num [Skein.cornerPath_self, Skein.cornerPath_add_one]
  · norm_num [Skein.cornerPath_self, Skein.cornerPath_add_one]

/-- A point of the segment around the corner between the sides `k + 1` and `k` lies on no other
side. -/
theorem eq_or_eq_of_cornerPath_eq_zero {k j : Fin 3} {σ : ℝ}
    (h : Skein.cornerPath k σ (j + 2) = 0) : (j = k ∧ σ = 1) ∨ (j = k + 1 ∧ σ = 0) := by
  rcases Skein.fin_three_cyclic k (j + 2) with e | e | e
  · right
    rw [e, Skein.cornerPath_self] at h
    exact ⟨(by decide : ∀ j k : Fin 3, j + 2 = k → j = k + 1) j k e, by linarith⟩
  · rw [e, Skein.cornerPath_add_one] at h
    norm_num at h
  · left
    rw [e, Skein.cornerPath_add_two] at h
    exact ⟨add_right_cancel e, by linarith⟩

/-- A point of the triangles that is identified with a point of the segment of the face `f`
around the corner between the sides `k + 1` and `k` of a crossing is that point, or it is a
point of another face and the point of the segment lies on the side `k`. -/
theorem IsCrossing.eq_of_mk_eq (hs : SideLeTwo side) (h : IsCrossing side f k g l) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) {f' : F} {y : idealTriangle}
    (e : IdealRealization.mk side f' y =
      IdealRealization.mk side f ⟨Skein.cornerPath k σ, Skein.cornerPath_mem k hσ⟩) :
    (f' = f ∧ (y : Fin 3 → ℝ) = Skein.cornerPath k σ) ∨ (f' ≠ f ∧ σ = 1) := by
  rcases (mk_eq_mk_iff hs).1 e with ⟨rfl, rfl⟩ | ⟨k', l', hne, hkl, -, hx, -, -⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · rcases eq_or_eq_of_cornerPath_eq_zero hx with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
    · refine Or.inr ⟨fun e' => ?_, rfl⟩
      subst e'
      have h1 := eq_partner hs hne hkl
      have h2 := eq_partner hs h.pair_ne h.side_eq
      exact h.ne (Prod.mk.inj (h1.trans h2.symm)).1
    · exact absurd (h.boundary_left (f', k') hkl) hne

/-- The crossing curve is injective on `[0, 1]`. -/
theorem IsCrossing.injOn_crossCurve (hs : SideLeTwo side) (h : IsCrossing side f k g l) :
    InjOn (crossCurve side f k g l) (Icc 0 1) := by
  have key : ∀ {f g : F} {k l : Fin 3}, IsCrossing side f k g l → ∀ {σ σ' : ℝ}
      (hσ : σ ∈ Icc (0 : ℝ) 1) (hσ' : σ' ∈ Icc (0 : ℝ) 1),
      IdealRealization.mk side f ⟨Skein.cornerPath k σ, Skein.cornerPath_mem k hσ⟩ =
        IdealRealization.mk side f ⟨Skein.cornerPath k σ', Skein.cornerPath_mem k hσ'⟩ →
      σ = σ' := by
    intro f g k l h σ σ' hσ hσ' e
    rcases h.eq_of_mk_eq hs hσ' e with ⟨-, e'⟩ | ⟨e', -⟩
    · exact Skein.injective_cornerPath k e'
    · exact absurd rfl e'
  have cross : ∀ {t t' : ℝ}, 0 ≤ t → t ≤ 1 / 2 → 1 / 2 < t' → t' ≤ 1 →
      crossCurve side f k g l t ≠ crossCurve side f k g l t' := by
    intro t t' h0 ht ht' h1 e
    rw [crossCurve_of_le h0 ht, crossCurve_of_lt ht' h1] at e
    rcases h.symm.eq_of_mk_eq hs ⟨by linarith, by linarith⟩ e with ⟨e', -⟩ | ⟨-, e'⟩
    · exact h.ne e'
    · linarith
  intro t ht t' ht' e
  rcases le_or_gt t (1 / 2) with h1 | h1 <;> rcases le_or_gt t' (1 / 2) with h2 | h2
  · rw [crossCurve_of_le ht.1 h1, crossCurve_of_le ht'.1 h2] at e
    have := key h ⟨by linarith [ht.1], by linarith⟩ ⟨by linarith [ht'.1], by linarith⟩ e
    linarith
  · exact absurd e (cross ht.1 h1 h2 ht'.2)
  · exact absurd e.symm (cross ht'.1 h2 h1 ht.2)
  · rw [crossCurve_of_lt h1 ht.2, crossCurve_of_lt h2 ht'.2] at e
    have := key h.symm ⟨by linarith [ht.2], by linarith⟩ ⟨by linarith [ht'.2], by linarith⟩ e
    linarith

/-- The crossing curve meets the boundary of the glued space exactly at its two end points. -/
theorem IsCrossing.crossCurve_mem_boundary_iff [Fact (SideLeTwo side)]
    (h : IsCrossing side f k g l) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    crossCurve side f k g l t ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔ t = 0 ∨ t = 1 := by
  have e1 : ∀ k : Fin 3, k + 1 + 2 = k := by decide
  rcases le_or_gt t (1 / 2) with h1 | h1
  · rw [crossCurve_of_le ht.1 h1, mk_mem_boundary_iff]
    constructor
    · rintro ⟨j, hj, hb⟩
      rcases eq_or_eq_of_cornerPath_eq_zero hj with ⟨rfl, -⟩ | ⟨-, e⟩
      · exact absurd hb h.not_isBoundarySide
      · exact Or.inl (by linarith)
    · rintro (rfl | rfl)
      · refine ⟨k + 1, ?_, h.boundary_left⟩
        simp only [e1, Skein.cornerPath_self]
        norm_num
      · norm_num at h1
  · rw [crossCurve_of_lt h1 ht.2, mk_mem_boundary_iff]
    constructor
    · rintro ⟨j, hj, hb⟩
      rcases eq_or_eq_of_cornerPath_eq_zero hj with ⟨rfl, -⟩ | ⟨-, e⟩
      · exact absurd hb h.symm.not_isBoundarySide
      · exact Or.inr (by linarith)
    · rintro (rfl | rfl)
      · norm_num at h1
      · refine ⟨l + 1, ?_, h.boundary_right⟩
        simp only [e1, Skein.cornerPath_self]
        norm_num

/-- A point of the second half of the segment around a corner is nearer to the side where the
segment ends than to the two other sides. -/
theorem nearSide_cornerPath {k : Fin 3} {σ : ℝ} (h : 1 / 2 < σ) :
    NearSide (Skein.cornerPath k σ) k := by
  constructor
  · rw [Skein.cornerPath_add_two, Skein.cornerPath_self]
    linarith
  · rw [Skein.cornerPath_add_two, Skein.cornerPath_add_one]
    linarith

/-- Around the time of the crossing, the crossing curve lies in the domain of the chart around
the edge. -/
theorem IsCrossing.crossCurve_mem_edgeNhd (h : IsCrossing side f k g l) {t : ℝ}
    (ht : t ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    crossCurve side f k g l t ∈ edgeNhd side (side f k) := by
  rcases le_or_gt t (1 / 2) with h1 | h1
  · rw [crossCurve_of_le (by linarith [ht.1]) h1]
    exact ⟨f, _, k, rfl, nearSide_cornerPath (by linarith [ht.1]), rfl⟩
  · rw [crossCurve_of_lt h1 (by linarith [ht.2])]
    exact ⟨g, _, l, rfl, nearSide_cornerPath (by linarith [ht.2]), h.side_eq⟩

/-- **The crossing curve is straight in the chart around the edge.**  Around the time of the
crossing, the chart around the side `k` of the face `f` sends the crossing curve to the line
`t ↦ (3 / 2 - t, -1 / 2)`. -/
theorem IsCrossing.edgeChart_crossCurve (hs : SideLeTwo side) (h : IsCrossing side f k g l)
    {t : ℝ} (ht : t ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    (edgeChart hs f k (crossCurve side f k g l t)).1 = !₂[3 / 2 - t, -1 / 2] := by
  rw [edgeChart_coe hs f k (h.crossCurve_mem_edgeNhd ht)]
  rcases le_or_gt t (1 / 2) with h1 | h1
  · rw [crossCurve_of_le (by linarith [ht.1]) h1, edgeChartMap_mk,
      edgeChartFun_self (nearSide_cornerPath (by linarith [ht.1])),
      edgeShift_of_ne h.pair_ne h.side_eq]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, sideCoord_zero, Skein.cornerPath_add_two]
      simp
      ring
    · simp only [Fin.mk_one, PiLp.add_apply, sideCoord_one, Skein.cornerPath_add_one]
      simp
      ring
  · rw [crossCurve_of_lt h1 (by linarith [ht.2]), edgeChartMap_mk,
      edgeChartFun_of_ne (nearSide_cornerPath (by linarith [ht.2])) h.side_eq h.pair_ne]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, edgeFlip_zero, sideCoord_zero,
        Skein.cornerPath_add_two]
      simp
      ring
    · simp only [Fin.mk_one, PiLp.add_apply, edgeFlip_one, sideCoord_one,
        Skein.cornerPath_add_one]
      simp
      ring

/-- The line of the plane that the crossing curve follows in the chart around the edge is
smooth. -/
theorem contDiff_crossLine :
    ContDiff ℝ ∞ fun t : ℝ => (!₂[3 / 2 - t, -1 / 2] : EuclideanSpace ℝ (Fin 2)) := by
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · simp
    fun_prop
  · simp
    fun_prop

/-- The crossing curve is continuous at the time of the crossing. -/
theorem IsCrossing.continuousAt_crossCurve (hs : SideLeTwo side) (h : IsCrossing side f k g l) :
    ContinuousAt (crossCurve side f k g l) (1 / 2) := by
  have hmem : Ioo (1 / 4 : ℝ) (3 / 4) ∈ 𝓝 (1 / 2 : ℝ) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4) := ⟨by norm_num, by norm_num⟩
  have hev : (fun t : ℝ => (edgeChart hs f k).symm ((𝓡∂ 2).symm !₂[3 / 2 - t, -1 / 2]))
      =ᶠ[𝓝 (1 / 2)] crossCurve side f k g l := by
    filter_upwards [hmem] with t ht
    have hz : crossCurve side f k g l t ∈ (edgeChart hs f k).source :=
      h.crossCurve_mem_edgeNhd ht
    rw [← h.edgeChart_crossCurve hs ht, modelSymm_coe, (edgeChart hs f k).left_inv hz]
  refine ContinuousAt.congr ?_ hev
  have hy : (𝓡∂ 2).symm !₂[3 / 2 - (1 / 2 : ℝ), -1 / 2] ∈ (edgeChart hs f k).target := by
    rw [← h.edgeChart_crossCurve hs hhalf, modelSymm_coe]
    exact (edgeChart hs f k).map_source (h.crossCurve_mem_edgeNhd hhalf)
  have h1 : ContinuousAt (fun t : ℝ =>
      (𝓡∂ 2).symm (!₂[3 / 2 - t, -1 / 2] : EuclideanSpace ℝ (Fin 2))) (1 / 2) :=
    ((𝓡∂ 2).continuous_symm.comp contDiff_crossLine.continuous).continuousAt
  exact ContinuousAt.comp (g := (edgeChart hs f k).symm)
    ((edgeChart hs f k).continuousAt_symm hy) h1

/-- **The crossing curve is a regular curve.**  At every time of `[0, 1]` the crossing curve is
smooth with a nonzero velocity: away from the crossing it is a segment of a face, and at the
crossing it is a segment of a straight line in the chart around the edge. -/
theorem IsCrossing.mfderivWithin_crossCurve_ne_zero [hs : Fact (SideLeTwo side)]
    (h : IsCrossing side f k g l) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (crossCurve side f k g l) (Icc 0 1) t ∧
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (crossCurve side f k g l) (Icc 0 1) t ≠ 0 := by
  rcases lt_trichotomy t (1 / 2) with h1 | rfl | h1
  · have hn : Iio (1 / 2 : ℝ) ∈ 𝓝 t := Iio_mem_nhds h1
    have hd : deriv (fun s : ℝ => Skein.cornerPath k (2 * s) k) t ≠ 0 := by
      simp only [Skein.cornerPath_self]
      have he : (fun s : ℝ => 2 * s / 2) = fun s => s := by
        funext s
        ring
      have hh : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id' t
      rw [he, hh.deriv]
      norm_num
    have hA := mfderivWithin_faceCurve_ne_zero (side := side) f
      (x := fun τ => Skein.cornerPath k (2 * τ)) (D := Icc 0 1 ∩ Iio (1 / 2))
      (fun i => (Skein.contDiff_cornerPath k i).comp (contDiff_const.mul contDiff_id))
      (fun τ => Skein.cornerPath_sum k (2 * τ))
      (fun τ hτ => Skein.cornerPath_mem k ⟨by linarith [hτ.1.1], by linarith [hτ.2.out]⟩)
      ⟨ht, h1⟩ ((uniqueDiffOn_Icc_zero_one t ht).inter hn) ⟨k, hd⟩
    have heq : ∀ τ ∈ Icc (0 : ℝ) 1 ∩ Iio (1 / 2), crossCurve side f k g l τ =
        faceCurve side f (fun τ => Skein.cornerPath k (2 * τ)) τ :=
      fun τ hτ => if_pos (le_of_lt hτ.2)
    refine ⟨(contMDiffWithinAt_inter hn).1 (hA.1.congr heq (heq t ⟨ht, h1⟩)), ?_⟩
    rw [← mfderivWithin_inter hn, mfderivWithin_congr heq (heq t ⟨ht, h1⟩)]
    exact hA.2
  · have hmem : Ioo (1 / 4 : ℝ) (3 / 4) ∈ 𝓝 (1 / 2 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    have hhalf : (1 / 2 : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4) := ⟨by norm_num, by norm_num⟩
    refine mfderivWithin_ne_zero_of_chart ht (uniqueDiffOn_Icc_zero_one _ ht)
      (h.continuousAt_crossCurve hs.out).continuousWithinAt
      (c := edgeChart hs.out f k) (Or.inr ⟨f, k, rfl⟩) (h.crossCurve_mem_edgeNhd hhalf)
      contDiff_crossLine ?_ ?_
    · refine deriv_ne_zero_of_apply (contDiff_crossLine.differentiable (by simp) _) ⟨0, ?_⟩
      have hh : HasDerivAt (fun s : ℝ => 3 / 2 - s) (-1) (1 / 2 : ℝ) :=
        (hasDerivAt_id _).const_sub (3 / 2)
      have he : (fun s : ℝ => (!₂[3 / 2 - s, -1 / 2] : EuclideanSpace ℝ (Fin 2)) 0) =
          fun s : ℝ => 3 / 2 - s := by
        funext s
        simp
      rw [he, hh.deriv]
      norm_num
    · exact eventually_nhdsWithin_of_eventually_nhds
        (by filter_upwards [hmem] with t ht using h.edgeChart_crossCurve hs.out ht)
  · have hn : Ioi (1 / 2 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds h1
    have hd : deriv (fun s : ℝ => Skein.cornerPath l (2 - 2 * s) l) t ≠ 0 := by
      simp only [Skein.cornerPath_self]
      have he : (fun s : ℝ => (2 - 2 * s) / 2) = fun s => 1 - s := by
        funext s
        ring
      have hh : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id' t).const_sub 1
      rw [he, hh.deriv]
      norm_num
    have hA := mfderivWithin_faceCurve_ne_zero (side := side) g
      (x := fun τ => Skein.cornerPath l (2 - 2 * τ)) (D := Icc 0 1 ∩ Ioi (1 / 2))
      (fun i => (Skein.contDiff_cornerPath l i).comp
        (contDiff_const.sub (contDiff_const.mul contDiff_id)))
      (fun τ => Skein.cornerPath_sum l (2 - 2 * τ))
      (fun τ hτ => Skein.cornerPath_mem l ⟨by linarith [hτ.1.2], by linarith [hτ.2.out]⟩)
      ⟨ht, h1⟩ ((uniqueDiffOn_Icc_zero_one t ht).inter hn) ⟨l, hd⟩
    have heq : ∀ τ ∈ Icc (0 : ℝ) 1 ∩ Ioi (1 / 2), crossCurve side f k g l τ =
        faceCurve side g (fun τ => Skein.cornerPath l (2 - 2 * τ)) τ :=
      fun τ hτ => if_neg (not_le.2 hτ.2)
    refine ⟨(contMDiffWithinAt_inter hn).1 (hA.1.congr heq (heq t ⟨ht, h1⟩)), ?_⟩
    rw [← mfderivWithin_inter hn, mfderivWithin_congr heq (heq t ⟨ht, h1⟩)]
    exact hA.2

/-- **Vertical bands over the crossing curve.**  For two heights `h₀`, `h₁` and a half-width
`r > 0` with `2 r < |h₀ - h₁|`, the vertical band over the curve that crosses an inner edge of
the glued space, with the heights `h₀ + (h₁ - h₀) t`, parametrises a boundary tangle of the
thickened glued space. -/
theorem IsCrossing.isTangleParam [Fact (SideLeTwo side)] (h : IsCrossing side f k g l)
    {h₀ h₁ r : ℝ} (hr : 0 < r) (hh : 2 * r < |h₀ - h₁|) :
    Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
      (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => Skein.verticalBand (crossCurve side f k g l)
        (fun t => h₀ + (h₁ - h₀) * t) r) := by
  have hs : SideLeTwo side := Fact.out
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  refine Skein.isTangleParam_verticalArc (X := (𝓡∂ 2).boundary (IdealRealization side))
    (fun i : Fin 0 => i.elim0) (fun t ht => (h.mfderivWithin_crossCurve_ne_zero ht).1)
    (fun t ht => (h.mfderivWithin_crossCurve_ne_zero ht).2)
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn hr (h.injOn_crossCurve hs)
    (fun t ht => h.crossCurve_mem_boundary_iff ht)
    ((h.crossCurve_mem_boundary_iff h0mem).2 (Or.inl rfl))
    ((h.crossCurve_mem_boundary_iff h1mem).2 (Or.inr rfl)) fun _ => ?_
  have : h₀ + (h₁ - h₀) * 0 - (h₀ + (h₁ - h₀) * 1) = h₀ - h₁ := by ring
  rw [this]
  exact hh

end Cross

end IdealRealization

end Surface

namespace Skein

/-! ### Tangles with one vertical band and their preimages -/

section Bands

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {X : Set S} {L : Type*} {γ : ℝ → S} {η : ℝ → ℝ} {r : ℝ}

/-- The points of the tangle of one vertical band. -/
theorem arcTangle_verticalBand_bands (hr : 0 < r)
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ η r))
    (ε₁ ε₂ : L) :
    (arcTangle h ε₁ ε₂).1.1 = {p | ∃ t ∈ Icc (0 : ℝ) 1, p.1 = γ t ∧ |p.2 - η t| ≤ r} := by
  rw [arcTangle_bands, image_verticalBand_bandRect _ _ hr]

/-- The ends with a given label of the tangle of one vertical band. -/
theorem mem_arcTangle_verticalBand_ends (hr : 0 < r)
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ η r))
    (ε₁ ε₂ l : L) (p : S × ℝ) :
    p ∈ (arcTangle h ε₁ ε₂).1.2 l ↔
      (ε₁ = l ∧ p.1 = γ 0 ∧ |p.2 - η 0| ≤ r) ∨ (ε₂ = l ∧ p.1 = γ 1 ∧ |p.2 - η 1| ≤ r) :=
  mem_bandEnds_verticalBand γ η hr ε₁ ε₂ l p

/-- The tangle of one vertical band over a curve which is injective on `[0, 1]` is a vertical
arc from the point over the start of the curve to the point over its end. -/
theorem isVerticalArc_arcTangle_verticalBand (hr : 0 < r)
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ η r))
    (hinj : InjOn γ (Icc 0 1)) (ε₁ ε₂ : L) :
    (arcTangle h ε₁ ε₂).IsVerticalArc (γ 0, η 0) (γ 1, η 1) ε₁ ε₂ := by
  refine ⟨verticalBand γ η r, h, rfl, fun t _ s _ => rfl, fun t _ s _ s' _ hss' => ?_, hinj, ?_, ?_⟩
  · have := mul_lt_mul_of_pos_left hss' hr
    simpa using this
  · simp
  · simp

/-- With finitely many labels, a stated tangle with the points of a tangle of one rectangle is
that tangle with some labels at its two ends. -/
theorem exists_eq_arcTangle_of_bands_eq [Finite L] {a : ℝ × ℝ → S × ℝ}
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a)) {ε₁ ε₂ : L}
    {T : StatedTangle I X L} (hT : T.1.1 = (arcTangle h ε₁ ε₂).1.1) :
    ∃ δ₁ δ₂ : L, T = arcTangle h δ₁ δ₂ := by
  obtain ⟨σ, hσ⟩ := T.exists_labels_of_bandSystemSet_eq h hT
  refine ⟨σ 0 false, σ 0 true, Subtype.ext (Prod.ext hT ?_)⟩
  rw [hσ]
  have e : σ = fun _ b => bif b then σ 0 true else σ 0 false := by
    funext j b
    obtain rfl : j = 0 := Subsingleton.elim _ _
    cases b <;> rfl
  rw [e]
  rfl

end Bands

section Preimage

variable {S S₁ : Type*} {γ : ℝ → S} {η : ℝ → ℝ} {r : ℝ}

/-- The part of a vertical band that lies over the image of a map `j`: if the curve `γ₁` is
sent by `j` to the part of the curve `γ` with parameters `α τ`, the heights corresponding, and
`j` sends no other point to the curve `γ`, then the band over `γ₁` is the preimage of the band
over `γ`. -/
theorem verticalBand_preimage {j : S₁ → S} {γ₁ : ℝ → S₁} {α : ℝ → ℝ} {η₁ : ℝ → ℝ}
    (hα : ∀ τ ∈ Icc (0 : ℝ) 1, α τ ∈ Icc (0 : ℝ) 1)
    (h₁ : ∀ τ ∈ Icc (0 : ℝ) 1, j (γ₁ τ) = γ (α τ)) (hη : ∀ τ ∈ Icc (0 : ℝ) 1, η₁ τ = η (α τ))
    (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, j z = γ t → ∃ τ ∈ Icc (0 : ℝ) 1, α τ = t ∧ γ₁ τ = z) :
    {p : S₁ × ℝ | ∃ τ ∈ Icc (0 : ℝ) 1, p.1 = γ₁ τ ∧ |p.2 - η₁ τ| ≤ r} =
      Prod.map j id ⁻¹' {p | ∃ t ∈ Icc (0 : ℝ) 1, p.1 = γ t ∧ |p.2 - η t| ≤ r} := by
  ext ⟨z, x⟩
  constructor
  · rintro ⟨τ, hτ, e, hle⟩
    simp only at e hle
    subst e
    exact ⟨α τ, hα τ hτ, h₁ τ hτ, by rw [← hη τ hτ]; exact hle⟩
  · rintro ⟨t, ht, e, hle⟩
    obtain ⟨τ, hτ, rfl, rfl⟩ := h₂ t ht z e
    exact ⟨τ, hτ, rfl, by rw [hη τ hτ]; exact hle⟩

/-- A vertical band has no point over the image of a map that sends no point to its curve. -/
theorem verticalBand_preimage_eq_empty {j : S₁ → S}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, j z ≠ γ t) :
    Prod.map j id ⁻¹' {p | ∃ t ∈ Icc (0 : ℝ) 1, p.1 = γ t ∧ |p.2 - η t| ≤ r} = ∅ := by
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro ⟨z, x⟩ ⟨t, ht, e, -⟩
  exact h t ht z e

end Preimage

/-! ### An arc inside a face of a glued surface -/

section FaceArc

open Surface Surface.IdealRealization

universe v

variable {F₁ F₂ F : Type v} {E₁ E₂ E : Type*} {side₁ : F₁ → Fin 3 → E₁}
  {side₂ : F₂ → Fin 3 → E₂} {side : F → Fin 3 → E} [Fact (SideLeTwo side₁)]
  [Fact (SideLeTwo side₂)] [Fact (SideLeTwo side)] {L : Type*} [Finite L] {φ₁ : F₁ → F}
  {ψ₁ : E₁ → E} {φ₂ : F₂ → F} {ψ₂ : E₂ → E} {f₁ : F₁} {x : ℝ → Fin 3 → ℝ} {η : ℝ → ℝ} {r : ℝ}

/-- **The pieces of an arc inside a face.**  Let two glued spaces of triangles be glued along a
boundary component of each by the maps induced by two maps of faces `φ₁` and `φ₂`, and let `K`
be the vertical arc over a regular arc of the face `φ₁ f₁` of the glued space, a face that does
not come from the second piece.  Then a pair of stated tangles of the pieces glues to `K`
exactly when the first is the same vertical arc of the face `f₁`, with the same states, and the
second is the empty tangle. -/
theorem isGluing_faceArc_iff (hφ₁ : Function.Injective φ₁)
    (hc₁ : ∀ f k, side (φ₁ f) k = ψ₁ (side₁ f k)) (hφ₂ : Function.Injective φ₂)
    (hc₂ : ∀ f k, side (φ₂ f) k = ψ₂ (side₂ f k))
    (hglue : IsBoundaryGluing (𝓡∂ 2) (map φ₁ hφ₁ ψ₁ hc₁) (map φ₂ hφ₂ ψ₂ hc₂))
    (hf : ∀ a, φ₂ a ≠ φ₁ f₁) (hx : IsFaceArc side (φ₁ f₁) x) (hr : 0 < r)
    (hK : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand (faceCurve side (φ₁ f₁) x) η r))
    (hK₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₁))
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand (faceCurve side₁ f₁ x) η r))
    (ε₁ ε₂ : L) (L₁ : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₁)) L)
    (L₂ : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₂)) L) :
    StatedTangle.IsGluing (map φ₁ hφ₁ ψ₁ hc₁) (map φ₂ hφ₂ ψ₂ hc₂) (arcTangle hK ε₁ ε₂) L₁ L₂ ↔
      L₁ = arcTangle hK₁ ε₁ ε₂ ∧ L₂ = StatedTangle.empty (𝓡∂ 2) _ L := by
  have hs₁ : SideLeTwo side₁ := Fact.out
  have hs : SideLeTwo side := Fact.out
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hj₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, map φ₁ hφ₁ ψ₁ hc₁ z = faceCurve side (φ₁ f₁) x t ↔
      z = faceCurve side₁ f₁ x t := fun t ht z => hx.map_eq_faceCurve_iff hs₁ hs hφ₁ hc₁ ht z
  have hj₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, map φ₂ hφ₂ ψ₂ hc₂ z ≠ faceCurve side (φ₁ f₁) x t :=
    fun t ht z => hx.map_ne_faceCurve hs hφ₂ hc₂ hf ht z
  have hB₁ : ∀ δ₁ δ₂ : L, (arcTangle hK₁ δ₁ δ₂).1.1 =
      Prod.map (map φ₁ hφ₁ ψ₁ hc₁) id ⁻¹' (arcTangle hK ε₁ ε₂).1.1 := by
    intro δ₁ δ₂
    rw [arcTangle_verticalBand_bands hr, arcTangle_verticalBand_bands hr]
    exact verticalBand_preimage (α := id) (fun τ hτ => hτ) (fun τ hτ => (hj₁ τ hτ _).2 rfl)
      (fun _ _ => rfl) (fun t ht z e => ⟨t, ht, rfl, ((hj₁ t ht z).1 e).symm⟩)
  have hB₂ : Prod.map (map φ₂ hφ₂ ψ₂ hc₂) id ⁻¹' (arcTangle hK ε₁ ε₂).1.1 = ∅ := by
    rw [arcTangle_verticalBand_bands hr]
    exact verticalBand_preimage_eq_empty hj₂
  have hinj := hx.injOn_faceCurve hs
  have hne : faceCurve side (φ₁ f₁) x 0 ≠ faceCurve side (φ₁ f₁) x 1 := fun e =>
    zero_ne_one (hinj h0mem h1mem e)
  constructor
  · intro hG
    obtain ⟨δ₁, δ₂, rfl⟩ := exists_eq_arcTangle_of_bands_eq hK₁ (ε₁ := ε₁) (ε₂ := ε₂)
      (hG.2.1.trans (hB₁ ε₁ ε₂).symm)
    have e₂ : L₂ = StatedTangle.empty (𝓡∂ 2) _ L :=
      StatedTangle.eq_empty_of_fst_eq_empty (hG.2.2.1.trans hB₂)
    have e₀ : ε₁ = δ₁ := by
      have hp : ((faceCurve side₁ f₁ x 0, η 0) : IdealRealization side₁ × ℝ) ∈
          (arcTangle hK₁ δ₁ δ₂).1.2 δ₁ :=
        (mem_arcTangle_verticalBand_ends hr hK₁ δ₁ δ₂ δ₁ _).2
          (Or.inl ⟨rfl, rfl, by simp [hr.le]⟩)
      have hb : map φ₁ hφ₁ ψ₁ hc₁ (faceCurve side₁ f₁ x 0) ∈
          (𝓡∂ 2).boundary (IdealRealization side) := by
        rw [(hj₁ 0 h0mem _).2 rfl]
        exact (hx.faceCurve_mem_boundary_iff h0mem).2 (Or.inl rfl)
      have h := (hG.2.2.2.1 δ₁ (faceCurve side₁ f₁ x 0, η 0) hb).1 hp
      rw [mem_arcTangle_verticalBand_ends hr] at h
      rcases h with ⟨e, -⟩ | ⟨-, e, -⟩
      · exact e
      · exact absurd (((hj₁ 0 h0mem _).2 rfl).symm.trans e) hne
    have e₁ : ε₂ = δ₂ := by
      have hp : ((faceCurve side₁ f₁ x 1, η 1) : IdealRealization side₁ × ℝ) ∈
          (arcTangle hK₁ δ₁ δ₂).1.2 δ₂ :=
        (mem_arcTangle_verticalBand_ends hr hK₁ δ₁ δ₂ δ₂ _).2
          (Or.inr ⟨rfl, rfl, by simp [hr.le]⟩)
      have hb : map φ₁ hφ₁ ψ₁ hc₁ (faceCurve side₁ f₁ x 1) ∈
          (𝓡∂ 2).boundary (IdealRealization side) := by
        rw [(hj₁ 1 h1mem _).2 rfl]
        exact (hx.faceCurve_mem_boundary_iff h1mem).2 (Or.inr rfl)
      have h := (hG.2.2.2.1 δ₂ (faceCurve side₁ f₁ x 1, η 1) hb).1 hp
      rw [mem_arcTangle_verticalBand_ends hr] at h
      rcases h with ⟨-, e, -⟩ | ⟨e, -⟩
      · exact absurd (e.symm.trans ((hj₁ 1 h1mem _).2 rfl)) hne
      · exact e
    subst e₀ e₁
    exact ⟨rfl, e₂⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨hglue, hB₁ ε₁ ε₂, hB₂.symm, fun l p _ => ?_, fun l p _ => ?_, fun l p₁ p₂ e _ => ?_⟩
    · rw [mem_arcTangle_verticalBand_ends hr, mem_arcTangle_verticalBand_ends hr]
      simp only [hj₁ 0 h0mem, hj₁ 1 h1mem]
    · refine iff_of_false (fun h => h) fun h => ?_
      rw [mem_arcTangle_verticalBand_ends hr] at h
      rcases h with ⟨-, e, -⟩ | ⟨-, e, -⟩
      · exact hj₂ 0 h0mem _ e
      · exact hj₂ 1 h1mem _ e
    · refine iff_of_false (fun h => ?_) fun h => h
      rw [mem_arcTangle_verticalBand_ends hr] at h
      rcases h with ⟨-, e', -⟩ | ⟨-, e', -⟩
      · exact hj₂ 0 h0mem _ (e.symm.trans ((hj₁ 0 h0mem _).2 e'))
      · exact hj₂ 1 h1mem _ (e.symm.trans ((hj₁ 1 h1mem _).2 e'))

end FaceArc

/-! ### An arc across the glued edge -/

section CrossArc

open Surface Surface.IdealRealization

universe v

variable {F₁ F₂ F : Type v} {E₁ E₂ E : Type*} {side₁ : F₁ → Fin 3 → E₁}
  {side₂ : F₂ → Fin 3 → E₂} {side : F → Fin 3 → E} [Fact (SideLeTwo side₁)]
  [Fact (SideLeTwo side₂)] [Fact (SideLeTwo side)] {L : Type*} [Finite L] {φ₁ : F₁ → F}
  {ψ₁ : E₁ → E} {φ₂ : F₂ → F} {ψ₂ : E₂ → E} {f₁ : F₁} {f₂ : F₂} {k l : Fin 3} {h₀ h₁ r : ℝ}

/-- **The pieces of an arc across the glued edge: the states of the pieces.**  Let two glued
spaces of triangles be glued along a boundary component of each by the maps induced by two maps
of faces `φ₁` and `φ₂` with disjoint images, the side `k` of the face `f₁` of the first being
glued to the side `l` of the face `f₂` of the second.  Let `K` be the vertical arc over the
curve that crosses the glued edge, from the side `k + 1` of `f₁`, at the height `h₀` with state
`ε₁`, to the side `l + 1` of `f₂`, at the height `h₁` with state `ε₂`.  Then a pair of stated
tangles of the pieces glues to `K` exactly when, for some state `μ`, the first is the vertical
arc around the corner of `f₁` from the side `k + 1`, at the height `h₀` with state `ε₁`, to the
side `k`, at the middle height with state `μ`, and the second is the vertical arc around the
corner of `f₂` from the side `l + 1`, at the height `h₁` with state `ε₂`, to the side `l`, at
the middle height with the same state `μ`. -/
theorem isGluing_crossArc_iff (hφ₁ : Function.Injective φ₁)
    (hc₁ : ∀ f k, side (φ₁ f) k = ψ₁ (side₁ f k)) (hφ₂ : Function.Injective φ₂)
    (hc₂ : ∀ f k, side (φ₂ f) k = ψ₂ (side₂ f k))
    (hglue : IsBoundaryGluing (𝓡∂ 2) (map φ₁ hφ₁ ψ₁ hc₁) (map φ₂ hφ₂ ψ₂ hc₂))
    (hdisj : ∀ a b, φ₁ a ≠ φ₂ b) (hcr : IsCrossing side (φ₁ f₁) k (φ₂ f₂) l)
    (hb₁ : IsBoundarySide side₁ f₁ k) (hb₂ : IsBoundarySide side₂ f₂ l) (hr : 0 < r)
    (hK : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
      (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (crossCurve side (φ₁ f₁) k (φ₂ f₂) l)
        (fun t => h₀ + (h₁ - h₀) * t) r))
    (hK₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₁))
      (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (faceCurve side₁ f₁ (cornerPath k))
        (fun τ => h₀ + ((h₀ + h₁) / 2 - h₀) * τ) r))
    (hK₂ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₂))
      (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (faceCurve side₂ f₂ (cornerPath l))
        (fun τ => h₁ + ((h₀ + h₁) / 2 - h₁) * τ) r))
    (ε₁ ε₂ : L) (L₁ : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₁)) L)
    (L₂ : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₂)) L) :
    StatedTangle.IsGluing (map φ₁ hφ₁ ψ₁ hc₁) (map φ₂ hφ₂ ψ₂ hc₂) (arcTangle hK ε₁ ε₂) L₁ L₂ ↔
      ∃ μ : L, L₁ = arcTangle hK₁ ε₁ μ ∧ L₂ = arcTangle hK₂ ε₂ μ := by
  have hs₁ : SideLeTwo side₁ := Fact.out
  have hs₂ : SideLeTwo side₂ := Fact.out
  have hs : SideLeTwo side := Fact.out
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hinj₁ : Function.Injective (map φ₁ hφ₁ ψ₁ hc₁) := hglue.1.injective
  have hinj₂ : Function.Injective (map φ₂ hφ₂ ψ₂ hc₂) := hglue.2.1.injective
  have hx₁ : IsFaceArc side₁ f₁ (cornerPath k) :=
    isFaceArc_cornerPath (hcr.boundary_left.of_map hφ₁ hc₁) hb₁
  have hx₂ : IsFaceArc side₂ f₂ (cornerPath l) :=
    isFaceArc_cornerPath (hcr.boundary_right.of_map hφ₂ hc₂) hb₂
  -- the two corner arcs go to the two halves of the crossing curve
  have H1 : ∀ τ ∈ Icc (0 : ℝ) 1, map φ₁ hφ₁ ψ₁ hc₁ (faceCurve side₁ f₁ (cornerPath k) τ) =
      crossCurve side (φ₁ f₁) k (φ₂ f₂) l (τ / 2) := by
    intro τ hτ
    rw [faceCurve_of_mem f₁ (cornerPath_mem k hτ), map_mk,
      crossCurve_of_le (by linarith [hτ.1]) (by linarith [hτ.2])]
    congr 1
    exact Subtype.ext (congrArg (cornerPath k) (by ring))
  have H2 : ∀ σ ∈ Icc (0 : ℝ) 1, map φ₂ hφ₂ ψ₂ hc₂ (faceCurve side₂ f₂ (cornerPath l) σ) =
      crossCurve side (φ₁ f₁) k (φ₂ f₂) l (1 - σ / 2) := by
    intro σ hσ
    rw [faceCurve_of_mem f₂ (cornerPath_mem l hσ), map_mk]
    rcases hσ.2.lt_or_eq with h | rfl
    · rw [crossCurve_of_lt (by linarith) (by linarith [hσ.1])]
      congr 1
      exact Subtype.ext (congrArg (cornerPath l) (by ring))
    · have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [e, crossCurve_half hcr]
  -- no other point goes to the crossing curve
  have H3 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z,
      map φ₁ hφ₁ ψ₁ hc₁ z = crossCurve side (φ₁ f₁) k (φ₂ f₂) l t →
      ∃ τ ∈ Icc (0 : ℝ) 1, τ / 2 = t ∧ faceCurve side₁ f₁ (cornerPath k) τ = z := by
    intro t ht z e
    rcases le_or_gt t (1 / 2) with h | h
    · have hτ : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
      refine ⟨2 * t, hτ, by ring, hinj₁ ?_⟩
      rw [H1 _ hτ, e]
      congr 1
      ring
    · exfalso
      obtain ⟨g', y, rfl⟩ := exists_rep z
      rw [map_mk, crossCurve_of_lt h ht.2] at e
      rcases hcr.symm.eq_of_mk_eq hs ⟨by linarith [ht.2], by linarith⟩ e with ⟨e', -⟩ | ⟨-, e'⟩
      · exact hdisj _ _ e'
      · linarith
  have H4 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z,
      map φ₂ hφ₂ ψ₂ hc₂ z = crossCurve side (φ₁ f₁) k (φ₂ f₂) l t →
      ∃ σ ∈ Icc (0 : ℝ) 1, 1 - σ / 2 = t ∧ faceCurve side₂ f₂ (cornerPath l) σ = z := by
    intro t ht z e
    rcases lt_or_ge t (1 / 2) with h | h
    · exfalso
      obtain ⟨g', y, rfl⟩ := exists_rep z
      rw [map_mk, crossCurve_of_le ht.1 h.le] at e
      rcases hcr.eq_of_mk_eq hs ⟨by linarith [ht.1], by linarith⟩ e with ⟨e', -⟩ | ⟨-, e'⟩
      · exact hdisj _ _ e'.symm
      · linarith
    · have hσ : 2 - 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith⟩
      refine ⟨2 - 2 * t, hσ, by ring, hinj₂ ?_⟩
      rw [H2 _ hσ, e]
      congr 1
      ring
  -- the points of the pieces over the ends of the crossing curve and over the crossing
  have R1 : ∀ z, map φ₁ hφ₁ ψ₁ hc₁ z = crossCurve side (φ₁ f₁) k (φ₂ f₂) l 0 ↔
      z = faceCurve side₁ f₁ (cornerPath k) 0 := by
    intro z
    constructor
    · intro e
      obtain ⟨τ, -, e₁, rfl⟩ := H3 0 h0mem z e
      obtain rfl : τ = 0 := by linarith
      rfl
    · rintro rfl
      rw [H1 0 h0mem, zero_div]
  have R2 : ∀ z, map φ₁ hφ₁ ψ₁ hc₁ z ≠ crossCurve side (φ₁ f₁) k (φ₂ f₂) l 1 := by
    intro z e
    obtain ⟨τ, hτ, e₁, -⟩ := H3 1 h1mem z e
    linarith [hτ.2]
  have R3 : ∀ z, map φ₂ hφ₂ ψ₂ hc₂ z = crossCurve side (φ₁ f₁) k (φ₂ f₂) l 1 ↔
      z = faceCurve side₂ f₂ (cornerPath l) 0 := by
    intro z
    constructor
    · intro e
      obtain ⟨σ, -, e₁, rfl⟩ := H4 1 h1mem z e
      obtain rfl : σ = 0 := by linarith
      rfl
    · rintro rfl
      rw [H2 0 h0mem, zero_div, sub_zero]
  have R4 : ∀ z, map φ₂ hφ₂ ψ₂ hc₂ z ≠ crossCurve side (φ₁ f₁) k (φ₂ f₂) l 0 := by
    intro z e
    obtain ⟨σ, hσ, e₁, -⟩ := H4 0 h0mem z e
    linarith [hσ.2]
  have R5 : map φ₁ hφ₁ ψ₁ hc₁ (faceCurve side₁ f₁ (cornerPath k) 1) =
      map φ₂ hφ₂ ψ₂ hc₂ (faceCurve side₂ f₂ (cornerPath l) 1) := by
    rw [H1 1 h1mem, H2 1 h1mem]
    congr 1
    norm_num
  have R6 : map φ₁ hφ₁ ψ₁ hc₁ (faceCurve side₁ f₁ (cornerPath k) 1) ∉
      (𝓡∂ 2).boundary (IdealRealization side) := by
    rw [H1 1 h1mem, hcr.crossCurve_mem_boundary_iff ⟨by norm_num, by norm_num⟩]
    norm_num
  have hb0 : crossCurve side (φ₁ f₁) k (φ₂ f₂) l 0 ∈ (𝓡∂ 2).boundary (IdealRealization side) :=
    (hcr.crossCurve_mem_boundary_iff h0mem).2 (Or.inl rfl)
  have hb1 : crossCurve side (φ₁ f₁) k (φ₂ f₂) l 1 ∈ (𝓡∂ 2).boundary (IdealRealization side) :=
    (hcr.crossCurve_mem_boundary_iff h1mem).2 (Or.inr rfl)
  have hne : crossCurve side (φ₁ f₁) k (φ₂ f₂) l 0 ≠ crossCurve side (φ₁ f₁) k (φ₂ f₂) l 1 :=
    fun e => zero_ne_one (hcr.injOn_crossCurve hs h0mem h1mem e)
  have hne₁ : faceCurve side₁ f₁ (cornerPath k) 0 ≠ faceCurve side₁ f₁ (cornerPath k) 1 :=
    fun e => zero_ne_one (hx₁.injOn_faceCurve hs₁ h0mem h1mem e)
  have hne₂ : faceCurve side₂ f₂ (cornerPath l) 0 ≠ faceCurve side₂ f₂ (cornerPath l) 1 :=
    fun e => zero_ne_one (hx₂.injOn_faceCurve hs₂ h0mem h1mem e)
  -- the bands of the pieces
  have hB₁ : ∀ δ μ : L, (arcTangle hK₁ δ μ).1.1 =
      Prod.map (map φ₁ hφ₁ ψ₁ hc₁) id ⁻¹' (arcTangle hK ε₁ ε₂).1.1 := by
    intro δ μ
    rw [arcTangle_verticalBand_bands hr, arcTangle_verticalBand_bands hr]
    exact verticalBand_preimage (α := fun τ => τ / 2)
      (fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩) H1 (fun τ _ => by ring) H3
  have hB₂ : ∀ δ μ : L, (arcTangle hK₂ δ μ).1.1 =
      Prod.map (map φ₂ hφ₂ ψ₂ hc₂) id ⁻¹' (arcTangle hK ε₁ ε₂).1.1 := by
    intro δ μ
    rw [arcTangle_verticalBand_bands hr, arcTangle_verticalBand_bands hr]
    exact verticalBand_preimage (α := fun σ => 1 - σ / 2)
      (fun σ hσ => ⟨by linarith [hσ.2], by linarith [hσ.1]⟩) H2 (fun σ _ => by ring) H4
  -- the heights of the ends
  have eη₁ : h₀ + ((h₀ + h₁) / 2 - h₀) * 0 = h₀ + (h₁ - h₀) * 0 := by ring
  have eη₂ : h₁ + ((h₀ + h₁) / 2 - h₁) * 0 = h₀ + (h₁ - h₀) * 1 := by ring
  have eηm : h₀ + ((h₀ + h₁) / 2 - h₀) * 1 = h₁ + ((h₀ + h₁) / 2 - h₁) * 1 := by ring
  constructor
  · intro hG
    obtain ⟨δ₁, μ₁, rfl⟩ := exists_eq_arcTangle_of_bands_eq hK₁ (ε₁ := ε₁) (ε₂ := ε₁)
      (hG.2.1.trans (hB₁ ε₁ ε₁).symm)
    obtain ⟨δ₂, μ₂, rfl⟩ := exists_eq_arcTangle_of_bands_eq hK₂ (ε₁ := ε₂) (ε₂ := ε₂)
      (hG.2.2.1.trans (hB₂ ε₂ ε₂).symm)
    have e₁ : ε₁ = δ₁ := by
      have hp : ((faceCurve side₁ f₁ (cornerPath k) 0, h₀ + ((h₀ + h₁) / 2 - h₀) * 0) :
          IdealRealization side₁ × ℝ) ∈ (arcTangle hK₁ δ₁ μ₁).1.2 δ₁ :=
        (mem_arcTangle_verticalBand_ends hr hK₁ δ₁ μ₁ δ₁ _).2
          (Or.inl ⟨rfl, rfl, by simp [hr.le]⟩)
      have hb : map φ₁ hφ₁ ψ₁ hc₁ (faceCurve side₁ f₁ (cornerPath k) 0) ∈
          (𝓡∂ 2).boundary (IdealRealization side) := by
        rw [(R1 _).2 rfl]
        exact hb0
      have h := (hG.2.2.2.1 δ₁ (faceCurve side₁ f₁ (cornerPath k) 0, _) hb).1 hp
      rw [mem_arcTangle_verticalBand_ends hr] at h
      rcases h with ⟨e, -⟩ | ⟨-, e, -⟩
      · exact e
      · exact absurd e (R2 _)
    have e₂ : ε₂ = δ₂ := by
      have hp : ((faceCurve side₂ f₂ (cornerPath l) 0, h₁ + ((h₀ + h₁) / 2 - h₁) * 0) :
          IdealRealization side₂ × ℝ) ∈ (arcTangle hK₂ δ₂ μ₂).1.2 δ₂ :=
        (mem_arcTangle_verticalBand_ends hr hK₂ δ₂ μ₂ δ₂ _).2
          (Or.inl ⟨rfl, rfl, by simp [hr.le]⟩)
      have hb : map φ₂ hφ₂ ψ₂ hc₂ (faceCurve side₂ f₂ (cornerPath l) 0) ∈
          (𝓡∂ 2).boundary (IdealRealization side) := by
        rw [(R3 _).2 rfl]
        exact hb1
      have h := (hG.2.2.2.2.1 δ₂ (faceCurve side₂ f₂ (cornerPath l) 0, _) hb).1 hp
      rw [mem_arcTangle_verticalBand_ends hr] at h
      rcases h with ⟨-, e, -⟩ | ⟨e, -⟩
      · exact absurd e (R4 _)
      · exact e
    have eμ : μ₂ = μ₁ := by
      have hp : ((faceCurve side₁ f₁ (cornerPath k) 1, h₀ + ((h₀ + h₁) / 2 - h₀) * 1) :
          IdealRealization side₁ × ℝ) ∈ (arcTangle hK₁ δ₁ μ₁).1.2 μ₁ :=
        (mem_arcTangle_verticalBand_ends hr hK₁ δ₁ μ₁ μ₁ _).2
          (Or.inr ⟨rfl, rfl, by simp [hr.le]⟩)
      have h := (hG.2.2.2.2.2 μ₁ (faceCurve side₁ f₁ (cornerPath k) 1, _)
        (faceCurve side₂ f₂ (cornerPath l) 1, h₀ + ((h₀ + h₁) / 2 - h₀) * 1) R5 rfl).1 hp
      rw [mem_arcTangle_verticalBand_ends hr] at h
      rcases h with ⟨-, e, -⟩ | ⟨e, -⟩
      · exact absurd e.symm hne₂
      · exact e
    subst e₁ e₂ eμ
    exact ⟨μ₂, rfl, rfl⟩
  · rintro ⟨μ, rfl, rfl⟩
    refine ⟨hglue, hB₁ ε₁ μ, hB₂ ε₂ μ, fun l' p hp => ?_, fun l' p hp => ?_,
      fun l' p₁ p₂ e e' => ?_⟩
    · rw [mem_arcTangle_verticalBand_ends hr, mem_arcTangle_verticalBand_ends hr]
      constructor
      · rintro (⟨a, b, c⟩ | ⟨-, b, -⟩)
        · exact Or.inl ⟨a, (R1 _).2 b, by rw [← eη₁]; exact c⟩
        · rw [b] at hp
          exact absurd hp R6
      · rintro (⟨a, b, c⟩ | ⟨-, b, -⟩)
        · exact Or.inl ⟨a, (R1 _).1 b, by rw [eη₁]; exact c⟩
        · exact absurd b (R2 _)
    · rw [mem_arcTangle_verticalBand_ends hr, mem_arcTangle_verticalBand_ends hr]
      constructor
      · rintro (⟨a, b, c⟩ | ⟨-, b, -⟩)
        · exact Or.inr ⟨a, (R3 _).2 b, by rw [← eη₂]; exact c⟩
        · rw [b, ← R5] at hp
          exact absurd hp R6
      · rintro (⟨-, b, -⟩ | ⟨a, b, c⟩)
        · exact absurd b (R4 _)
        · exact Or.inl ⟨a, (R3 _).1 b, by rw [eη₂]; exact c⟩
    · rw [mem_arcTangle_verticalBand_ends hr, mem_arcTangle_verticalBand_ends hr]
      constructor
      · rintro (⟨-, b, -⟩ | ⟨a, b, c⟩)
        · rw [b, (R1 _).2 rfl] at e
          exact absurd e.symm (R4 _)
        · refine Or.inr ⟨a, hinj₂ ?_, by rw [← e', ← eηm]; exact c⟩
          rw [← e, b, R5]
      · rintro (⟨-, b, -⟩ | ⟨a, b, c⟩)
        · rw [b, (R3 _).2 rfl] at e
          exact absurd e (R2 _)
        · refine Or.inr ⟨a, hinj₁ ?_, by rw [e', eηm]; exact c⟩
          rw [e, b, R5]

end CrossArc

end Skein
