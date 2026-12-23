/-
The sections of rigid currents.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CurrentEnds
import Canon.Lemmas.SeibergWitten.VortexEnd.CurrentSection
import Canon.Lemmas.SeibergWitten.VortexEnd.SheetsExist
import Canon.Lemmas.SeibergWitten.VortexEnd.SlowChange
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatChart
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatRotation
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitNormalForm
import Canon.Lemmas.SeibergWitten.VortexSurface.PolynomialEnd
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionOfCurve

/-!
# Sections with zeros along rigid currents

A rigid current consists of an embedded holomorphic curve and of cylinders over closed orbits. It is
the set of zeros of a section of the spinor line bundle that tends at the ends to sections with
zeros along closed orbits. The sheets of the ends are holomorphic functions.

## Main results

* `SeibergWitten.VortexEnd.exists_isCurrentSection`: the section of a rigid current.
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

include hα hL hT hn hn1

/-- **The section of a rigid current**, with its limits and sheets at the ends. -/
theorem exists_isCurrentSection (hp : ∀ O ∈ p.support ∪ m.support, ∃ i, (T i).orbit = O)
    (hp1 : ∀ i, (T i).shear ≠ 0 → p (T i).orbit ≤ 1 ∧ m (T i).orbit ≤ 1) {x₀ : Y → ℍ[ℝ]}
    (hx₀ : IsOrbitSection he u v T (fun i => m (T i).orbit) x₀) :
    ∃ (ν : ι → ℝ) (a : (i : ι) → Fin (m (T i).orbit) → ℂ → ℂ)
      (a' : (i : ι) → Fin (p (T i).orbit) → ℂ → ℂ) (x x' : Y → ℍ[ℝ]) (σ : ℝ → Y → ℍ[ℝ]),
      IsCurrentSection he u v T (fun i => C.rest (T i).orbit) (fun i => m (T i).orbit)
        (fun i => p (T i).orbit) ν C.graphCurve.image a a' x x' σ := by
  classical
  set k : ι → ℕ := fun i => C.rest (T i).orbit
  set Z := C.graphCurve.image
  have hk (x : ℝ × Y) (hx : x ∈ Z) := ne_of_mem_graphCurve C hx
  have hsec := exists_isSectionAt_image hα hn hn1 C.isTamedCurve C.injective_curveDeriv C.injOn hT
    hL.disjoint hk
  have hT' (i : ι) (x : ℝ × ℂ) (hx : ‖x.2‖ < (T i).radius) :
      v (T i x) = ![1, 0, 0] ∧ direction he u (T i x) = ![-1, 0, 0] :=
    ⟨(hT i).field_eq x hx, (hT i).direction_eq x hx⟩
  obtain ⟨c, hc, hcm⟩ := exists_isPolynomialEnd_graphCurve hα hL hT hn hn1 C hp (ς := -1)
    (M := fun i => m (T i).orbit) fun i => by rw [if_neg (by decide)]
  obtain ⟨c', hc', hcm'⟩ := exists_isPolynomialEnd_graphCurve hα hL hT hn hn1 C hp (ς := 1)
    (M := fun i => p (T i).orbit) fun i => by rw [if_pos rfl]
  obtain ⟨x, r, hx, hxr⟩ := hx₀.exists_hasPolynomialEnd hT hL.disjoint
  obtain ⟨σ, x', r', hσ, hx', -, hσx, hσx'⟩ := exists_isSectionAt_of_isPolynomialEnd hn hn1
    hα.contMDiff hα.dotProduct_self hL.disjoint hT' hsec (by simpa using hc) (by simpa using hc') hx
    hxr
  -- the rotations
  have hν (i : ι) (hi : (T i).shear = 0) := hL.exists_rotation_eq hi
  choose! ν hνi hν using hν
  have hsh (i : ι) (hi : 1 < m (T i).orbit ∨ 1 < p (T i).orbit) : (T i).shear = 0 := by
    by_contra h
    have := hp1 i h
    omega
  -- the sheets
  have hsheets (ς : ℤˣ) (M : ι → ℕ) (hM : ∀ i, 1 < M i → (T i).shear = 0)
      (c : (i : ι) → Fin (M i) → ℝ × ℝ → ℂ) (hc : IsPolynomialEnd he u v T k Z (ς : ℤ) c)
      (hcm : ∀ i, ∀ᶠ s : ℝ in atTop, ∀ t, {z | ‖z‖ < (T i).radius / 2 ∧
        ((ς : ℤ) * s, T i (t, z)) ∈ Z}.ncard + k i = M i) :
      ∃ (S : ℝ) (a : (i : ι) → Fin (M i) → ℂ → ℂ),
        ∀ i, 1 < M i → ∀ S' ≥ S, HasSheets (T i) (ν i) (ς : ℤ) S' (c i) (a i) := by
    have h1 (i : ι) : ∃ (S : ℝ) (a : Fin (M i) → ℂ → ℂ),
        1 < M i → HasSheets (T i) (ν i) (ς : ℤ) S (c i) a := by
      by_cases hi : 1 < M i
      · have hr := (T i).radius_pos
        obtain ⟨K', Φ', hΦ', -, hθ', hΦT⟩ :=
          exists_isFibredChart_tube hα hL i ς (half_pos hr) (half_lt_self hr)
        obtain ⟨S', a, h2⟩ := hc.exists_hasSheets (hT i) (hν i (hM i hi)) hk (hcm i)
          (C.hasTurningSheets i ς) (half_pos hr) (half_lt_self hr) hΦ' hΦT (hθ' _ (hν i (hM i hi)))
        exact ⟨S', a, fun _ => h2⟩
      · exact ⟨0, 0, fun h => absurd h hi⟩
    choose S a h1 using h1
    obtain ⟨S', hS'⟩ := (Set.finite_range S).bddAbove
    exact ⟨S', a, fun i hi R hR =>
      have hR := (hS' (mem_range_self i)).trans hR
      ⟨(h1 i hi).isSheets.mono hR, fun s t z hs => (h1 i hi).eval_eq s t z (hR.trans_lt hs)⟩⟩
  obtain ⟨S, a, ha⟩ := hsheets (-1) _ (fun i hi => hsh i (.inl hi)) c hc hcm
  obtain ⟨S', a', ha'⟩ := hsheets 1 _ (fun i hi => hsh i (.inr hi)) c' hc' hcm'
  exact ⟨ν, a, a', x, x', σ, fun i hi => ⟨hνi i (hsh i hi), hν i (hsh i hi)⟩,
    fun x hx i t hi => hk x hx i t hi, hσ, ⟨hx, hx'⟩, c, c', r, r', max S S', by simpa using hc,
    by simpa using hc', hσx, hσx', fun i hi => by simpa using ha i hi _ (le_max_left _ _),
    fun i hi => by simpa using ha' i hi _ (le_max_right _ _)⟩

end SeibergWitten.VortexEnd
