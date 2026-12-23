import Canon.Lemmas.Bordism.Higher.GaussStructure
import Canon.Lemmas.Tangle.Higher.Framing
import Canon.Tangle.Higher.TangSimplex

/-!
# The tangent spaces of the fibres of a family of tangles

The tangent space of a fibre of a family of tangles at a point is the vertical tangent plane of
the family there, so that the planes of the framing at time `0` are the normal planes to the
vertical tangent planes.
-/

open ContinuousLinearMap
open scoped Topology

namespace HigherTangle

open HigherBord

variable {r e n l : ℕ} {k : Fin (e + n) → ℕ}

/-- A point of a family lies, as a vector, in the fibre over its parameter. -/
theorem euclid_mem_fibre {d : ℕ} {M : Set (Total r d l)} {x : Total r d l} (hx : x ∈ M) :
    euclid r d (x.1, x.2.1) ∈ fibre M x.2.2 :=
  hx

/-- The tangent space of a fibre of a family of tangles is the vertical tangent plane. -/
theorem TangSimplex.tangentSpace_fibre_eq (σ : TangSimplex r e n k l) {x : Total r (e + n) l}
    (hx : x ∈ σ.M) :
    tangentSpace (fibre σ.M x.2.2) (euclid r (e + n) (x.1, x.2.1)) = verticalPlane σ.M x := by
  have hsub : IsSubmanifold n (fibre σ.M x.2.2) := fun v hv => by
    obtain ⟨F, hF⟩ := (σ.framing x.2.2).isSubmanifold v hv
    exact ⟨r + e, F, by simp; omega, isLocalEquationAt_self_iff.1 hF⟩
  refine Submodule.eq_of_le_of_finrank_eq (fun w hw => ?_) ?_
  · obtain ⟨c, F, -, hF⟩ := hsub _ (euclid_mem_fibre hx)
    rw [tangentSpace_eq_ker hF (euclid_mem_fibre hx)] at hw
    obtain ⟨γ, hγ, h0, hM⟩ := hF.exists_curve (euclid_mem_fibre hx) (by simpa using hw)
    rw [mem_verticalPlane_iff]
    have hd := (euclid r (e + n)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hγ
    refine mem_tangentSpace_of_hasDerivAt (hd.fst.prodMk (hd.snd.prodMk
      (hasDerivAt_const (0 : ℝ) x.2.2.1))) ?_ ?_
    · change (((euclid r (e + n)).symm (γ 0)).1, ((euclid r (e + n)).symm (γ 0)).2, _) = _
      rw [h0, ContinuousLinearEquiv.symm_apply_apply]
      rfl
    · filter_upwards [hM] with t ht
      exact ⟨(((euclid r (e + n)).symm (γ t)).1, ((euclid r (e + n)).symm (γ t)).2, x.2.2), ht,
        rfl⟩
  · rw [finrank_tangentSpace hsub (euclid_mem_fibre hx), σ.finrank_verticalPlane hx]

/-- The plane of the framing at time `0` is orthogonal to the vertical tangent vectors. -/
theorem TangSimplex.framing_zero_apply (σ : TangSimplex r e n k l) {x : Total r (e + n) l}
    (hx : x ∈ σ.M) {u : (Fin r → ℝ) × (Fin (e + n) → ℝ)} (hu : u ∈ verticalSpace σ.M x) :
    ((σ.framing x.2.2).toFun ⟨_, euclid_mem_fibre hx⟩ 0).1 (euclid r (e + n) u) = 0 := by
  set P := (σ.framing x.2.2).toFun ⟨_, euclid_mem_fibre hx⟩ 0
  have hP : P.1.range = (verticalPlane σ.M x)ᗮ := by
    rw [← σ.tangentSpace_fibre_eq hx, ← StableFraming.gaussPlane_self]
    exact (σ.framing x.2.2).map_zero _
  refine ext_inner_left ℝ fun w => ?_
  rw [inner_zero_right, ← P.2.1.isSelfAdjoint.adjoint_eq, adjoint_inner_right]
  have hw : P.1 w ∈ (verticalPlane σ.M x)ᗮ := hP ▸ LinearMap.mem_range_self _ w
  exact (Submodule.mem_orthogonal' _ _).1 hw _ ⟨u, hu, rfl⟩

/-- A vector killed by the plane at time `1` of a framing vanishes once its last coordinates,
those outside the base plane, do. -/
theorem TangSimplex.eq_zero_of_framing_one (σ : TangSimplex r e n k l) (s : ExtSimplex l)
    (v : fibre σ.M s) {w : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))}
    (h : ((σ.framing s).toFun v 1).1 w = 0)
    (hw : ∀ j : Fin n, w (Sum.inr (Fin.natAdd e j)) = 0) : w = 0 := by
  have hmem : w ∈ ((σ.framing s).toFun v 1).toSubmodule := by
    rw [(σ.framing s).map_one v]
    exact hw
  obtain ⟨z, rfl⟩ := hmem
  rw [← h]
  exact (DFunLike.congr_fun ((σ.framing s).toFun v 1).2.1.isIdempotentElem z).symm

end HigherTangle
