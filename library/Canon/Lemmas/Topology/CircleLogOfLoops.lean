/-
Logarithms of circle-valued maps that wind around no loop.
-/
import Canon.Lemmas.Topology.CoveringLift
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Logarithms of circle-valued maps that wind around no loop

A continuous map of a locally path-connected space to the circle has a continuous real logarithm
as soon as its lift along every loop is a loop.  The space need not be connected.

## Main results

* `Circle.exists_log_of_forall_loop`
-/

open Topology Set unitInterval CoveringLift

namespace Circle

variable {X : Type*} [TopologicalSpace X]

/-- Along every path, the logarithm of a circle-valued map can be continued from any value above
the source. -/
theorem exists_lifts_exp (θ : C(X, Circle)) {x y : X} (γ : Path x y) {e : ℝ}
    (he : Circle.exp e = θ x) : ∃ e', Lifts Circle.exp θ γ e e' := by
  obtain ⟨Γ, h0, hΓ⟩ := CoveringLift.exists_lift (s := univ)
    Circle.isCoveringMap_exp.isCoveringMapOn θ.continuous (fun _ => mem_univ _) γ e he
  exact ⟨Γ 1, Γ, h0, rfl, hΓ⟩

/-- **A circle-valued map that winds around no loop has a continuous logarithm.**  The space is
locally path connected, and need not be connected. -/
theorem exists_log_of_forall_loop [LocallyPathConnectedSpace X] (θ : C(X, Circle))
    (h : ∀ (x : X) (γ : Path x x) (e e' : ℝ), Lifts Circle.exp θ γ e e' → e' = e) :
    ∃ G : C(X, ℝ), ∀ x, Circle.exp (G x) = θ x := by
  classical
  let b : X → X := fun x => (Quotient.mk (pathSetoid X) x).out
  have hb : ∀ x, Joined (b x) x := fun x => Quotient.mk_out (s := pathSetoid X) x
  have hexp : ∀ x, Circle.exp (Complex.arg (θ (b x) : ℂ)) = θ (b x) := fun x => Circle.exp_arg _
  choose G hG using fun x => exists_lifts_exp θ (hb x).somePath (hexp x)
  have hG1 : ∀ x, Circle.exp (G x) = θ x := fun x => by
    obtain ⟨Γ, -, h1, hΓ⟩ := hG x
    rw [← h1, hΓ, Path.target]
  refine ⟨⟨G, continuous_iff_continuousAt.2 fun x => ?_⟩, hG1⟩
  obtain ⟨φ, hφ, hφexp⟩ := isLocalHomeomorph_circleExp (G x)
  have hφ' : ∀ r, Circle.exp r = φ r := fun r => congrFun hφexp r
  have hU : IsOpen (θ ⁻¹' φ.target) := φ.open_target.preimage θ.continuous
  have hxU : x ∈ θ ⁻¹' φ.target := by
    rw [mem_preimage, ← hG1, hφ']
    exact φ.map_source hφ
  have hnhds := pathComponentIn_mem_nhds (hU.mem_nhds hxU)
  refine ContinuousAt.congr (f := fun z => φ.symm (θ z))
    ((φ.continuousAt_symm (show θ x ∈ φ.target from hxU)).comp θ.continuous.continuousAt) ?_
  filter_upwards [hnhds] with z hz
  obtain ⟨δ, hδ⟩ := hz
  have hx0 : φ.symm (θ x) = G x := by rw [← hG1 x, hφ', φ.left_inv hφ]
  have hδlift : Lifts Circle.exp θ δ (G x) (φ.symm (θ z)) := by
    refine ⟨⟨fun t => φ.symm (θ (δ t)), ?_⟩, ?_, ?_, fun t => ?_⟩
    · exact φ.continuousOn_symm.comp_continuous (by fun_prop) hδ
    · change φ.symm (θ (δ 0)) = G x
      rw [δ.source, hx0]
    · change φ.symm (θ (δ 1)) = _
      rw [δ.target]
    · change Circle.exp (φ.symm (θ (δ t))) = _
      rw [hφ', φ.right_inv (hδ t)]
  have hbz : b z = b x := congrArg Quotient.out
    (Quotient.sound (s := pathSetoid X) (Joined.symm ⟨δ⟩))
  -- continue back to the base point and compare
  obtain ⟨e', he'⟩ := exists_lifts_exp θ (hb z).somePath.symm (x := z) (e := φ.symm (θ z)) (by
    rw [hφ', φ.right_inv (show θ z ∈ φ.target by simpa using hδ 1)])
  have hstart : e' = Complex.arg (θ (b z) : ℂ) := by
    have hloop := ((hG x).trans hδlift).trans he'
    rw [hbz]
    exact h _ (((hb x).somePath.trans δ).trans ((hb z).somePath.symm.cast rfl hbz.symm)) _ _
      (by obtain ⟨Γ, h0, h1, hΓ⟩ := hloop; exact ⟨Γ, h0, h1, hΓ⟩)
  have h2 : Lifts Circle.exp θ (hb z).somePath (Complex.arg (θ (b z) : ℂ)) (φ.symm (θ z)) := by
    rw [← hstart]
    obtain ⟨Γ, h0, h1, hΓ⟩ := he'.symm
    exact ⟨Γ, h0, h1, fun t => by rw [hΓ, Path.symm_symm]⟩
  exact Lifts.eq_of_homotopic (s := univ) Circle.isCoveringMap_exp.isCoveringMapOn
    θ.continuous (fun _ => mem_univ _) (Path.Homotopic.refl _) h2 (hG z)

end Circle
