/-
One system of coordinates allows only one orientation of a topological manifold.
-/
import Canon.Geometry.Manifold.SignedAtlas.Operations
import Canon.Lemmas.Topology.LocalDegreeNormed

/-!
# Rigidity of signs

* `MaximalAtlas.sign_eq_of_coordinates_eq`: near an interior point, two oriented charts with the
  same coordinates have the same sign.
* `MaximalAtlas.not_opposite`: so they do not differ by the sign alone.
-/

open Set Filter Topology SignedModel

noncomputable section

namespace MaximalAtlas

variable {n : ℕ} {C : Set (Fin n → ℝ)} {X : Type*} [TopologicalSpace X]
  (a : MaximalAtlas (degreeGroupoid C) X)

/-- Near an interior point one system of coordinates allows only one sign. -/
theorem sign_eq_of_coordinates_eq
    {e f : OpenPartialHomeomorph X (SignedModel C)} (he : e ∈ a.charts) (hf : f ∈ a.charts) {x : X}
    (hxe : x ∈ e.source) (hxf : x ∈ f.source) (hint : ((e x).2 : Fin n → ℝ) ∈ interior C)
    (hh : ∀ᶠ y in 𝓝 x, (f y).2 = (e y).2) : (f x).1 = (e x).1 := by
  have hp : e x ∈ (e.symm.trans f).source :=
    ⟨e.map_source hxe, by change e.symm (e x) ∈ f.source; rwa [e.left_inv hxe]⟩
  obtain ⟨g, hg, A, hA, hdeg⟩ := ((a.compatible e he f hf).1 (e x) hp).2 hint
  rw [one_mul, show (e.symm.trans f) (e x) = f x from congrArg f (e.left_inv hxe)] at hA
  have hh' : ∀ᶠ q in 𝓝 (e x), (f (e.symm q)).2 = (e (e.symm q)).2 :=
    (e.symm.continuousAt (e.map_source hxe)).tendsto.eventually (by rwa [e.left_inv hxe])
  have hq : ∀ᶠ q : SignedModel C in 𝓝 (e x), g q.2 = (q.2 : Fin n → ℝ) := by
    filter_upwards [hh', hg, e.open_target.mem_nhds (e.map_source hxe)] with q h1 h2 h3
    rw [e.right_inv h3] at h1
    exact h2.2.symm.trans (congrArg Subtype.val h1)
  have hc : ∀ᶠ c : C in 𝓝 (e x).2, g c = (c : Fin n → ℝ) :=
    ((Continuous.prodMk_right (e x).1).tendsto (e x).2).eventually hq
  have hid : g =ᶠ[𝓝 ((e x).2 : Fin n → ℝ)] id := by
    filter_upwards [eventually_nhdsWithin_iff.1
      ((eventually_nhds_subtype_iff _ (e x).2 fun z => g z = z).1 hc),
      isOpen_interior.mem_nhds hint] with z hz hzi
    exact hz (interior_subset hzi)
  by_contra hne
  have hs : sign ((e x).1 * (f x).1) = -1 := by
    rcases Int.units_eq_one_or (e x).1 with h1 | h1 <;>
      rcases Int.units_eq_one_or (f x).1 with h2 | h2 <;> simp [h1, h2, sign] at hne ⊢
  rw [hs] at hA
  have hA' : (A.symm : (Fin n → ℝ) →L[ℝ] Fin n → ℝ).det < 0 := by
    have h1 : (A.symm : (Fin n → ℝ) →L[ℝ] Fin n → ℝ).det *
        (A : (Fin n → ℝ) →L[ℝ] Fin n → ℝ).det = 1 := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp]
      convert LinearMap.det_id (A := ℝ) (M := Fin n → ℝ) using 2
      exact LinearMap.ext fun v => A.symm_apply_apply v
    nlinarith [sq_nonneg ((A.symm : (Fin n → ℝ) →L[ℝ] Fin n → ℝ).det)]
  exact not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg
    ((A.symm : (Fin n → ℝ) →L[ℝ] Fin n → ℝ).hasFDerivAt.congr_of_eventuallyEq
      (hid.mono fun z hz => congrArg A.symm hz)) hA' hdeg

/-- No two charts with the same coordinates and opposite signs lie in one orientation. -/
theorem not_opposite {e f : OpenPartialHomeomorph X (SignedModel C)} (he : e ∈ a.charts)
    (hf : f ∈ a.charts) {x : X} (hxe : x ∈ e.source) (hxf : x ∈ f.source)
    (hint : ((e x).2 : Fin n → ℝ) ∈ interior C)
    (h : ∀ᶠ y in 𝓝 x, f y = mulSign (-1) (e y)) : False := by
  have h1 := a.sign_eq_of_coordinates_eq he hf hxe hxf hint
    (h.mono fun y hy => by rw [hy]; rfl)
  rw [h.self_of_nhds] at h1
  exact units_ne_neg_self (e x).1 (h1.symm.trans (neg_one_mul _))

end MaximalAtlas

end
