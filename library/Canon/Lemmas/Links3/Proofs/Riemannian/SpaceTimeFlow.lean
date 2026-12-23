import Canon.Lemmas.Links3.Proofs.Riemannian.SymbolLaplacian
import Canon.Lemmas.Riemannian.Surgery.Harnack.FlowAlgebra

/-!
# The space-time connection of a Ricci flow in coordinates

The proofs about the Harnack inequality compute with a connection on space-time.  For a Ricci flow
in coordinates this is a connection on an open set of `ℝⁿ⁺¹`, in the coordinates given by the
logarithm of the time and by the position.

## Main results

* `Published3.Links.SymbolLaplacian.exists_isRealised_flow`
-/

open TensorCalc Riemannian Riemannian.Coord Function Topology

namespace Published3.Links.SymbolLaplacian

variable {n : ℕ}

/-- The position of a point of space-time. -/
noncomputable def position : Space (n + 1) →L[ℝ] Space n :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => EuclideanSpace.proj (𝕜 := ℝ) i.succ)

/-- The position is constant in the direction of time. -/
theorem position_vec_zero : position (vec (0 : Fin (n + 1))) = 0 := by
  ext i
  simp [position, Fin.succ_ne_zero]

/-- The position in the directions of space. -/
theorem position_vec_succ (j : Fin n) : position (vec j.succ) = vec j := by
  ext i
  simp [position]

/-- The time and the position of a point with the coordinates given by the logarithm of the time
and by the position. -/
noncomputable def timePosition (z : Space (n + 1)) : ℝ × Space n :=
  (Real.exp (z 0), position z)

/-- The derivative of the time and the position. -/
theorem hasFDerivAt_timePosition (z : Space (n + 1)) :
    HasFDerivAt timePosition
      ((Real.exp (z 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).prod position) z :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).hasFDerivAt.exp).prodMk position.hasFDerivAt

variable (α : FlowData n)

/-- The points of space-time at interior times of a flow. -/
def flowDomain : Set (Space (n + 1)) :=
  timePosition ⁻¹' (interior α.I ×ˢ α.U)

/-- A point of the flow at an interior time. -/
noncomputable def flowPoint (z : flowDomain α) : α.dom :=
  ⟨timePosition (z : Space (n + 1)), interior_subset z.2.1, z.2.2⟩

/-- The derivations of functions of time and position are the partial derivatives. -/
theorem evalAt_dirDeriv_eq (f : smoothAlgebra α.dom) (F : Space (n + 1) → ℝ)
    (hF : ∀ z : flowDomain α, evalAt (flowPoint α z) f = F z) (z : flowDomain α)
    (v : Space (n + 1)) :
    fderiv ℝ F z v = evalAt (flowPoint α z)
      (dirDeriv α.uniqueDiffOn (Real.exp ((z : Space (n + 1)) 0) * v 0, position v) f) := by
  have hO : IsOpen (interior α.I ×ˢ α.U) := isOpen_interior.prod α.family.isOpen
  have hn : α.dom ∈ 𝓝 (timePosition (z : Space (n + 1))) :=
    Filter.mem_of_superset (hO.mem_nhds z.2) (Set.prod_mono interior_subset subset_rfl)
  have hc : Continuous (timePosition (n := n)) := by
    unfold timePosition
    fun_prop
  have he : F =ᶠ[𝓝 (z : Space (n + 1))] extendZero f.1 ∘ timePosition := by
    filter_upwards [(hO.preimage hc).mem_nhds z.2] with w hw
    exact (hF ⟨w, hw⟩).symm.trans (extendZero_coe f.1 (flowPoint α ⟨w, hw⟩)).symm
  have hd : DifferentiableAt ℝ (extendZero f.1) (timePosition (z : Space (n + 1))) :=
    ((contDiffOn_extendZero f).contDiffAt hn).differentiableAt (by simp)
  rw [he.fderiv_eq, (hd.hasFDerivAt.comp _ (hasFDerivAt_timePosition _)).fderiv,
    ← fderivWithin_of_mem_nhds hn]
  rfl

/-- **Ricci flows.**  The derivations, the symbols and the degenerate inverse metric that the proofs
attach to a Ricci flow are realised on space-time, for the logarithm of the time and the position as
coordinates. -/
theorem exists_isRealised_flow : ∃ Γ' H', IsRealised
    (α.leviCivita.spaceTimeD α.timeDeriv α.time) (α.leviCivita.spaceTimeΓ α.time)
    α.leviCivita.spaceG (finSuccEquiv n).symm (flowDomain α) (fun z => evalAt (flowPoint α z))
    Γ' H' := by
  refine exists_isRealised fun f F hF i z => ?_
  rw [evalAt_dirDeriv_eq α f F hF]
  rcases i with _ | i
  · rw [finSuccEquiv_symm_none, position_vec_zero]
    have h : ((Real.exp ((z : Space (n + 1)) 0) * vec (0 : Fin (n + 1)) 0, 0) : ℝ × Space n) =
        Real.exp ((z : Space (n + 1)) 0) • (1, 0) := by simp
    rw [h, evalAt_dirDeriv, map_smul]
    exact map_mul (evalAt (flowPoint α z)) α.time (α.timeDeriv f)
  · rw [finSuccEquiv_symm_some, position_vec_succ]
    have h : vec i.succ 0 = 0 := by simp [Fin.succ_ne_zero]
    rw [h, mul_zero]
    rfl

end Published3.Links.SymbolLaplacian
