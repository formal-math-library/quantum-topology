/-
The linear equations of the curve of a current, on the way from one structure to another.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.ChainPath
import Canon.Lemmas.FloerApplications.Taubes.Systems.SlowEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.LimitPath

/-!
# The way from `J` to `X`

The linearised equation of the curve of a current is joined with the one for the new structure by
regular equations. Their limits at the punctures run through a polygon. We let the limits change far
out on the ends, and keep them fixed afterwards.

## Main results

* `EmbeddedContact.IsRegularChain.exists_isSlowChange`: a chain of regular equations as a slow
  change.
* `SeibergWitten.VortexSurface.exists_isSlowChange_limitPath`: the curve of a current.
-/

universe u

open Complex EmbeddedContact EmbeddedContact.Ends EmbeddedContact.Flat FarFloer.Taubes Filter
open Function Manifold Manifold3 MeasureTheory Set SeibergWitten.VortexLine
open FurtherProofs.MonopoleKnot (DataPath)
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {v : Parametrisation M} [CompactSpace v.Domain] [T2Space v.Domain]
  [IsManifold 𝓘(ℂ) ω v.Domain] {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {Y : v.Domain → ℂ}
  {hY : IsSurfaceField v σ l Y}

/-- **A chain of regular equations** as a slow change. -/
theorem IsRegularChain.exists_isSlowChange {θ : v.Domain → ℂ} (hθ : Continuous θ)
    (hθ' : tsupport θ ⊆ v.interior) {S : v.Domain → ℝ → ℝ → ℂ →L[ℝ] ℂ} {η : ℝ} (hη : 0 < η)
    (hS : ∀ p ∈ v.punctures, ∀ s ∈ Icc (0 : ℝ) 1,
      Ends.IsSymmetricLoop (S p s) ∧ HasCylinderBound (S p s) (4 * η))
    {B B' : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} {s : List ℝ} (h : IsRegularChain hY θ S η B s B')
    (hB : HasEndLoops σ l (fun p => S p 0) B) (hB' : HasEndLoops σ l (fun p => S p 1) B')
    (hBb : IsBoundedTerm v B) (hBr : IsRegularTerm hY θ B)
    (hBn : ∀ z ∈ v.interior, ∀ P, ‖B z (0, P)‖ ≤ 1 / 4 * ‖P‖) :
    ∃ c > 0, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∀ x ≤ 0, φ x = 0) →
      (∀ᶠ x in atTop, φ x = s.length + 1) → (∀ x, 0 ≤ deriv φ x ∧ deriv φ x ≤ c) →
      ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ D, IsSlowChange σ l
        (fun p x t => polygonPath ((0 :: s.reverse ++ [1]).map fun r => S p r t) x) (s.length + 1)
        φ R B B' D ∧ ∀ x ∈ Icc (0 : ℝ) 1, IsRegularTerm hY θ (D x) := by
  obtain rfl | hs := eq_or_ne s []
  · have h1 (p) (hp : p ∈ v.punctures) : S p 1 = S p 0 := by
      refine funext fun t => sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm
        (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)))
      refine (norm_sub_le_of_eventually (hS p hp 1 (right_mem_Icc.2 zero_le_one)).1.periodic
        (hS p hp 0 (left_mem_Icc.2 zero_le_one)).1.periodic (half_pos hε).le
        (hB' p hp _ (half_pos hε)) ?_ t).trans_eq (by ring)
      filter_upwards [hB p hp _ (half_pos hε), eventually_mem_interior p] with z hz hz'
      rwa [h z hz']
    have h2 (p) (hp : p ∈ v.punctures) (x t : ℝ) :
        polygonPath ((0 :: ([] : List ℝ).reverse ++ [1]).map fun r => S p r t) x = S p 0 t := by
      refine (polygonPath_cons_cons (S p 0 t) (S p 1 t) [] x).trans ?_
      rw [h1 p hp]
      simp [polygonPath, ← add_smul]
    refine ⟨1, one_pos, fun φ hφ hφ0 hφN hφc => ⟨0, fun R hR => ⟨fun _ => B, ⟨fun ε hε => ?_,
      fun _ _ => hBb, fun _ z P _ hz => hBn z hz P, fun _ _ => ?_, fun z hz => (h z hz).symm,
        fun _ _ _ => rfl, fun p z q hp _ _ _ => ?_⟩, fun x hx => hBr⟩⟩⟩
    · exact ⟨1, one_pos, fun _ _ _ _ _ z _ => by simpa using hε.le⟩
    · intro p hp ε hε
      filter_upwards [hB p hp ε hε] with z hz q
      rw [h2 p hp]
      exact hz q
    · rw [h2 p hp, h2 p hp]
      ring
  · obtain ⟨c, hc, h1⟩ := h.exists_path hY hθ hθ' hη hS hs hB hB'
    refine ⟨c, hc, fun φ hφ hφ0 hφN hφc => ?_⟩
    obtain ⟨R₀, h2⟩ := h1 φ hφ hφ0 hφN hφc
    refine ⟨R₀, fun R hR => ?_⟩
    obtain ⟨D, h3, h4, h5, h6⟩ := h2 R hR
    refine ⟨D, ⟨h3, fun x hx => (h4 x hx).1, fun x z P hx hz => (h4 x hx).2.2.1 z hz P,
      fun x hx p hp ε hε => ?_, fun z hz => (h5 z hz).1, fun z hz => (h5 z hz).2,
      fun p z q hp hz hzp hR => h6 p hp z hz hzp hR q⟩, fun x hx => (h4 x hx).2.1⟩
    filter_upwards [(h4 x hx).2.2.2 p hp ε hε] with z hz q
    have h7 := polygonPath_natCast (l := (0 :: s.reverse ++ [1]).map fun r =>
      S p r (endCoordinate v p (σ p) z).im) (j := s.length + 1) (by simp)
    rw [Nat.cast_succ] at h7
    rw [h7]
    simpa using hz q

end EmbeddedContact

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {L L₁ : ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {ι : Type*}
  {T : ι → LinearTube (P.frame 0)} {d : FarFloer.Taubes.OrientationData α J}

/-- **The way from `J` to `X`** for the curve of a current. -/
theorem exists_isSlowChange_limitPath (hP : IsFlatPath P o α α' v L₁ T) (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) {R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T}
    (hJ : IsRegularStructure α J) (hX : IsInvariantStructure (leftMul (P.isLocalFrameOn 0) v))
    (k : Fin R.card) :
    let C := R.current k
    ∃ c > 0, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∀ x ≤ 0, φ x = 0) →
      (∀ᶠ x in atTop, φ x = R.steps.length + 1) → (∀ x, 0 ≤ deriv φ x ∧ deriv φ x ≤ c) →
      ∃ r₀ : ℝ, ∀ r ≥ r₀, ∃ D, IsSlowChange C.side C.turn (limitPath R k) (R.steps.length + 1) φ r
        (fun z => -(C.potential z).comp (.fst ℝ ℂ (ℂ × ℂ)))
        (fun z => fderiv ℝ (graphTerm α J (leftMul (P.isLocalFrameOn 0) v) R.addition C.curve
          C.frame C.field z) (fieldJet C.field C.function z)) D ∧
        ∀ x ∈ Icc (0 : ℝ) 1, IsRegularTerm C.isFramedCurve.isSurfaceField C.weight (D x) := by
  intro C
  have hT := C.isFramedCurve.isSurfacePotential
  let S (q : C.curve.Domain) (s : ℝ) : ℝ → ℂ →L[ℝ] ℂ :=
    framedLoop (C.cover q * (T (C.orbit q)).period) (C.phase q) (C.twist q)
      fun t => R.flow (C.orbit q) (s, t)
  have hS (p) (hp : p ∈ C.curve.punctures) (s : ℝ) : IsSymmetricLoop (S p s) := by
    obtain ⟨h1, h2, h3⟩ := C.twist_spec p hp
    exact (isNondegeneratePotential_framedLoop (T _).period_pos (R.isNondegenerateLoop _ s)
      (C.isEnd p hp).1 _ h1 h2 h3).1
  refine C.isRigidGraph.isRegularChain.exists_isSlowChange C.continuous_weight C.tsupport_subset
    R.width_pos (fun p hp s hs => ⟨hS p hp s, C.hasCylinderBound p s hp hs⟩) (fun p hp ε hε => ?_)
    (fun p hp ε hε => ?_) hT.isBoundedTerm C.isRegularTerm fun z _ P => ?_
  · have h1 := hT.hasEndLoops p hp ε hε
    rwa [C.limit_eq p hp] at h1
  · obtain ⟨a, ha⟩ := exists_hasTubeEnd hP hα hn hJ R hX k hp
    exact ha.eventually_norm_add_le hP hα hn hJ.1 hε
  · simp

end SeibergWitten.VortexSurface
