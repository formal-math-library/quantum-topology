/-
The ends of rigid currents near flat tubes.
-/
import Canon.Lemmas.EmbeddedContact.Flat.TamedFrame
import Canon.Lemmas.EmbeddedContact.Nearby.GraphCurveEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.EndGraphs
import Canon.Lemmas.SeibergWitten.VortexSurface.PolynomialEnd
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionOfCurve

/-!
# The ends of rigid currents

A rigid current consists of an embedded holomorphic curve and of cylinders over closed orbits. Near
the closed orbits its ends are the zeros of polynomials.

## Main results

* `SeibergWitten.VortexEnd.exists_isPolynomialEnd_graphCurve`: these polynomials.
-/

open Complex EmbeddedContact FarFloer.Taubes Filter Function Manifold MonopoleFloer Set Topology
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ}
  {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {L : ℝ} {ι : Type*} [Finite ι]
  {T : ι → LinearTube e} (hα : IsReebFrame o he α' v) (hL : IsFlatBelow v L T)
  (hT : ∀ i, (T i).IsAdapted he u v b)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {d : OrientationData α J}
  {E : TangentBundle (𝓡 3) Y → Y} {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} {η : ℝ} {l : List ℝ}
  {p m : Set Y →₀ ℕ} (C : RigidCurrent d α' (leftMul he v) E T B η l p m)

omit [T2Space Y] [CompactSpace Y] [Finite ι] in
/-- The curve of a rigid current does not meet its cylinders. -/
theorem ne_of_mem_graphCurve {x : ℝ × Y} (hx : x ∈ C.graphCurve.image) (i : ι) (t : ℝ)
    (hi : C.rest (T i).orbit ≠ 0) : x.2 ≠ T i (t, 0) := fun h =>
  Set.disjoint_left.1 (C.disjoint _ (Finsupp.mem_support_iff.2 hi)) hx
    ⟨mem_univ _, (t, 0), rfl, h.symm⟩

include hα hL hT hn hn1

/-- **The ends of a rigid current** are the zeros of polynomials. -/
theorem exists_isPolynomialEnd_graphCurve
    (hp : ∀ O ∈ p.support ∪ m.support, ∃ i, (T i).orbit = O) {ς : ℤˣ} {M : ι → ℕ}
    (hM : ∀ i, M i = (if ς = 1 then p else m) (T i).orbit) :
    ∃ c : (i : ι) → Fin (M i) → ℝ × ℝ → ℂ,
      IsPolynomialEnd he u v T (fun i => C.rest (T i).orbit) C.graphCurve.image (ς : ℤ) c ∧
        ∀ i, ∀ᶠ s : ℝ in atTop, ∀ t, {z | ‖z‖ < (T i).radius / 2 ∧
          ((ς : ℤ) * s, T i (t, z)) ∈ C.graphCurve.image}.ncard + C.rest (T i).orbit = M i := by
  classical
  set k : ι → ℕ := fun i => C.rest (T i).orbit
  set Z := C.graphCurve.image
  obtain ⟨p', m', hE, hpp, hmm⟩ := C.exists_hasEnds_graphCurve hα.isContactForm
    (LargeField.isTamedStructure_leftMul hα)
  let q : ℤˣ → Set Y →₀ ℕ := fun ς => if ς = 1 then p' else m'
  have hq1 : q 1 = p' := if_pos rfl
  have hq2 : q (-1) = m' := if_neg (by decide)
  have hqs (ς : ℤˣ) (O : Set Y) (hO : O ∈ (q ς).support) : ∃ i, (T i).orbit = O := by
    refine hp O ?_
    rcases Int.units_eq_one_or ς with rfl | rfl
    · rw [hq1, Finsupp.mem_support_iff] at hO
      exact Finset.mem_union_left _ (Finsupp.mem_support_iff.2 (by simp [hpp, hO]))
    · rw [hq2, Finsupp.mem_support_iff] at hO
      exact Finset.mem_union_right _ (Finsupp.mem_support_iff.2 (by simp [hmm, hO]))
  have hsec := exists_isSectionAt_image hα hn hn1 C.isTamedCurve C.injective_curveDeriv C.injOn hT
    hL.disjoint fun x hx => ne_of_mem_graphCurve C hx
  have hT' (i : ι) (x : ℝ × ℂ) (hx : ‖x.2‖ < (T i).radius) :
      v (T i x) = ![1, 0, 0] ∧ direction he u (T i x) = ![-1, 0, 0] :=
    ⟨(hT i).field_eq x hx, (hT i).direction_eq x hx⟩
  have hE' : C.graphCurve.HasEnds α' (q 1) (q (-1)) := by rwa [hq1, hq2]
  have hM' (i : ι) : M i = k i + q ς (T i).orbit := by
    rw [hM]
    rcases Int.units_eq_one_or ς with rfl | rfl
    · simp [hpp, hq1, k, add_comm]
    · rw [if_neg (by decide), hmm, hq2, Finsupp.add_apply, add_comm]
  obtain ⟨n, i, r, ζ, hr0, hr, hζ, hζr, hζi, hζZ, hcard⟩ :=
    exists_ends_eq_graph hα hL C.isTamedCurve hE' hqs ς
  have h1 : (((ς : ℤ) : ℝ)) ^ 2 = 1 := by
    rcases Int.units_eq_one_or ς with rfl | rfl <;> simp
  obtain ⟨c, hc, -⟩ := exists_isPolynomialEnd h1 hL.disjoint hT' (.of_forall fun s y _ => hsec _)
    (fun x hx => ne_of_mem_graphCurve C hx) hr0 hζ hζr hζi hζZ
  obtain rfl : M = fun i' => k i' + ∑ j with i j = i', r j :=
    funext fun i' => (hM' i').trans (by rw [hr])
  exact ⟨c, hc, fun i' => (hcard i').mono fun s hs t => by rw [hs t, hM', add_comm]⟩

end SeibergWitten.VortexEnd
