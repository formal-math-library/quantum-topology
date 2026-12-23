/-
Closed forms on an open set that contracts onto the image of a map.
-/
import Canon.Lemmas.Manifold.Propagator.FormsOn
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.DifferentialForm.OpensSheaf

/-!
# The homotopy formula on an open set

If a homotopy `H` moves an open set `O` inside itself and is the identity at time `1`, a closed
form on `O` differs from its pull-back by the map at time `0` by the differential of a form on
`O`.

## Main results

* `Manifold.exists_extDeriv_eq_sub_pullback`: the homotopy formula.
* `Manifold.exists_extDeriv_eq_of_const`: closed forms of positive degree on a set contracting
  to a point are exact there.
-/

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {q : ℕ} {O : Set M} {G : M × ℝ → M}

/-- **The homotopy formula on an open set**: a form that is smooth and closed on an open set `O`,
which `G` moves inside itself ending with the identity, differs on `O` from its pull-back by the
map at time `0` by an exact form. -/
theorem exists_extDeriv_eq_sub_pullback (hO : IsOpen O)
    (hG : ∀ x ∈ O, ∀ t : ℝ, G (x, t) ∈ O ∧ ContMDiffAt (I.prod 𝓘(ℝ)) I ∞ G (x, t))
    (h1 : ∀ x ∈ O, G (x, 1) = x) {ν : (x : M) → TangentSpace I x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hν : IsSmoothFormOn I O ν) (hd : ∀ x ∈ O, extDeriv I ν x = 0) :
    ∃ ζ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ, IsSmoothFormOn I O ζ ∧
      ∀ x ∈ O, extDeriv I ζ x = ν x - pullback I I (fun y => G (y, 0)) ν x := by
  classical
  let O' : Opens M := ⟨O, hO⟩
  let F : O' × ℝ → M := fun p => G (p.1.1, p.2)
  have hj : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ fun p : O' × ℝ => (p.1.1, p.2) :=
    (contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd
  have hF : ContMDiff (I.prod 𝓘(ℝ)) I ∞ F := fun p =>
    ContMDiffAt.comp (g := G) p (hG _ p.1.2 p.2).2 (hj p)
  have hFO : MapsTo F univ O := fun p _ => (hG _ p.1.2 p.2).1
  set σ := pullback (I.prod 𝓘(ℝ)) I F ν
  have hσ : IsSmoothForm (I.prod 𝓘(ℝ)) σ :=
    (hν.pullback isOpen_univ (fun p _ => hF p) hFO).isSmoothForm
  have hσd : extDeriv (I.prod 𝓘(ℝ)) σ = 0 := funext fun p => by
    rw [hν.extDeriv_pullback isOpen_univ (fun p _ => hF p) hFO (mem_univ p)]
    ext v
    rw [pullback_apply, hd _ (hFO (mem_univ p))]
    rfl
  obtain ⟨ζ, hζ, hζd⟩ := exists_extDeriv_eq_pullback_slice_sub hσ hσd 0 1
  -- extend by zero
  set Z : (y : M) → TangentSpace I y [⋀^Fin q]→L[ℝ] ℝ := fun y =>
    if h : y ∈ O then (show E [⋀^Fin q]→L[ℝ] ℝ from ζ ⟨y, h⟩) else 0
  have hZ : pullback I I (Subtype.val : O' → M) Z = ζ := funext fun y => by
    rw [pullback_subtypeVal_apply]
    exact dif_pos y.2
  have heq : ∀ x : O', formInChartB I x ζ =ᶠ[𝓝[range I] (extChartAt I (x : M) (x : M))]
      formInChartB I (x : M) Z := fun x => by
    have h := formInChartB_pullback_subtypeVal_eventuallyEq (I := I) O' Z x
    rwa [hZ] at h
  refine ⟨Z, fun x hx => ?_, fun x hx => ?_⟩
  · exact (hζ.contDiffWithinAt ⟨x, hx⟩).congr_of_eventuallyEq (heq ⟨x, hx⟩).symm
      ((heq ⟨x, hx⟩).symm.self_of_nhdsWithin (mem_range_self _))
  · have hdZ : extDeriv I Z x = (show E [⋀^Fin (q + 1)]→L[ℝ] ℝ from extDeriv I ζ ⟨x, hx⟩) :=
      ((heq ⟨x, hx⟩).extDerivWithin_eq_of_mem (mem_range_self _)).symm
    have hslice : ∀ t : ℝ,
        pullback I (I.prod 𝓘(ℝ)) (fun y : O' => (y, t)) σ ⟨x, hx⟩ =
          (show E [⋀^Fin (q + 1)]→L[ℝ] ℝ from pullback I I (fun y => G (y, t)) ν x) := by
      intro t
      rw [← pullback_comp (hF.mdifferentiable (by simp))
        ((contMDiff_slice t).mdifferentiable (by simp))]
      have hGt : MDifferentiableAt I I (fun y => G (y, t)) x :=
        ((hG x hx t).2.comp x (contMDiff_slice t x)).mdifferentiableAt (by simp)
      have hc : mfderiv I I (F ∘ fun y : O' => (y, t)) ⟨x, hx⟩ =
          mfderiv I I (fun y => G (y, t)) x := by
        have h := mfderiv_comp (I := I) (I' := I) (I'' := I) (⟨x, hx⟩ : O')
          (f := Subtype.val) (g := fun y => G (y, t)) hGt
          ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        rw [mfderiv_opens_subtype_val] at h
        exact h.trans (ContinuousLinearMap.comp_id _)
      ext v
      rw [pullback_apply, hc]
      rfl
    have hid : pullback I I (fun y => G (y, 1)) ν x = ν x := by
      have hh : (fun y => G (y, 1)) =ᶠ[𝓝 x] id := eventually_of_mem (hO.mem_nhds hx) h1
      ext v
      rw [pullback_apply, hh.mfderiv_eq, mfderiv_id]
      show ν (G (x, 1)) v = ν x v
      rw [h1 x hx]
    rw [hdZ, congrFun hζd ⟨x, hx⟩]
    exact (congrArg₂ (fun a b : E [⋀^Fin (q + 1)]→L[ℝ] ℝ => a - b) (hslice 1) (hslice 0)).trans
      (congrArg (fun a : E [⋀^Fin (q + 1)]→L[ℝ] ℝ => a - _) hid)

/-- A closed form of positive degree on an open set that contracts inside itself to a point is
exact there. -/
theorem exists_extDeriv_eq_of_const (hO : IsOpen O)
    (hG : ∀ x ∈ O, ∀ t : ℝ, G (x, t) ∈ O ∧ ContMDiffAt (I.prod 𝓘(ℝ)) I ∞ G (x, t))
    (h1 : ∀ x ∈ O, G (x, 1) = x) {a : M} (h0 : ∀ x ∈ O, G (x, 0) = a)
    {ν : (x : M) → TangentSpace I x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hν : IsSmoothFormOn I O ν) (hd : ∀ x ∈ O, extDeriv I ν x = 0) :
    ∃ ζ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ, IsSmoothFormOn I O ζ ∧
      ∀ x ∈ O, extDeriv I ζ x = ν x := by
  obtain ⟨ζ, hζ, hζd⟩ := exists_extDeriv_eq_sub_pullback hO hG h1 hν hd
  refine ⟨ζ, hζ, fun x hx => ?_⟩
  have hh : (fun y => G (y, 0)) =ᶠ[𝓝 x] fun _ => a := eventually_of_mem (hO.mem_nhds hx) h0
  have hz : pullback I I (fun y => G (y, 0)) ν x = 0 := by
    ext v
    rw [pullback_apply, hh.mfderiv_eq, mfderiv_const]
    exact (ν _).toContinuousMultilinearMap.map_coord_zero (0 : Fin (q + 1)) rfl
  rw [hζd x hx, hz, sub_zero]

end Manifold
