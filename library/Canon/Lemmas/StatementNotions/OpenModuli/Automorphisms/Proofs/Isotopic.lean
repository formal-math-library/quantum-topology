/-
Automorphisms isotopic to the identity relative to the ends of a surface.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.Continuation
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.Proofs.SurfaceAutomorphisms
import Canon.Lemmas.StatementNotions.OpenModuli.EndomorphismFields
import Canon.Lemmas.StatementNotions.OpenModuli.IsotopyTransport

/-!
# Automorphisms isotopic to the identity

An automorphism of an almost complex structure on a surface with boundary which is isotopic to the
identity relative to an open set is the identity, if every component that does not meet the set is
compact and neither a disc nor an annulus.

## Main results

* `StatementNotions.OpenModuli.eq_one_of_mem_isotopyGroup`.
-/

open Set Function Topology Manifold TopologicalSpace Metric Filter Bundle
open StableMappingClass.EarleEells
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **Automorphisms isotopic to the identity** are the identity. -/
theorem eq_one_of_mem_isotopyGroup (o : Manifold.Orientation (𝓡∂ 2) S)
    (hb : ∀ x : S, (connectedComponent x ∩ (𝓡∂ 2).boundary S).Nonempty) {K : Set S}
    (hK : IsOpen K) (hx : ∀ x : S, (connectedComponent x ∩ K).Nonempty ∨
      IsCompact (connectedComponent x) ∧ IsEmpty (connectedComponent x ≃ₜ closedBall (0 : ℂ) 1) ∧
        IsEmpty (connectedComponent x ≃ₜ Circle × I))
    {J : ∀ x : S, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    (hJ2 : ∀ x v, J x (J x v) = -v)
    (hJ : ContMDiff (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2))) ∞ fun x => TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2)) (E := fun x : S => TangentSpace (𝓡∂ 2) x →L[ℝ]
          TangentSpace (𝓡∂ 2) x) x (J x))
    {φ : Equiv.Perm S} (hφ : φ ∈ isotopyGroup (𝓡∂ 2) K)
    (hφJ : ∀ x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x (J x v) = J (φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x v)) :
    φ = 1 := by
  ext x
  obtain ⟨F, hF0, hF1, hFK⟩ := hφ
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  let C : Opens S := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  -- the isotopy preserves the component
  have hFC : ∀ G : Move (𝓡∂ 2) ℝ S, (∀ x, G.toFun (0, x) = x) → ∀ (t : ℝ) (y : C),
      G.toFun (t, y) ∈ C := fun G hG t y => by
    have h1 := toFun_mem_connectedComponent G hG t y
    rwa [← connectedComponent_eq y.2] at h1
  have hF0' : ∀ x, F.symm.toFun (0, x) = x := fun x => invFun_eq_of_toFun_eq F (hF0 x)
  have hCl : ∀ (G : Move (𝓡∂ 2) ℝ S) (hG : ∀ x, G.toFun (0, x) = x),
      IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ fun y : C => (⟨G.toFun (1, y), hFC G hG 1 y⟩ : C) :=
    fun G hG y => isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (isLocalDiffeomorph_subtype_val C _) (IsLocalDiffeomorphAt.comp _ _
        (isLocalDiffeomorph_subtype_val C y) ((member G 1).isLocalDiffeomorph y))
  let f : C ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ C :=
    { toFun := fun y => ⟨F.toFun (1, y), hFC F hF0 1 y⟩
      invFun := fun y => ⟨F.symm.toFun (1, y), hFC F.symm hF0' 1 y⟩
      left_inv := fun y => Subtype.ext (F.left_inv 1 y)
      right_inv := fun y => Subtype.ext (F.right_inv 1 y)
      contMDiff_toFun := (hCl F hF0).contMDiff
      contMDiff_invFun := (hCl F.symm hF0').contMDiff }
  have hfφ : ∀ y : C, (f y : S) = φ y := fun y => hF1 y
  have hC : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ ((↑) : C → S) := isLocalDiffeomorph_subtype_val C
  obtain ⟨J', hJ2', hJ', hJJ⟩ := exists_pullback_structure hC hJ2 hJ
  rw [show (φ : S → S) = fun x => F.toFun (1, x) from funext fun x => (hF1 x).symm] at hφJ
  have hfJ : ∀ y v, mfderiv (𝓡∂ 2) (𝓡∂ 2) f y (J' y v) =
      J' (f y) (mfderiv (𝓡∂ 2) (𝓡∂ 2) f y v) := fun y v => by
    have h1 : ∀ v, mfderiv (𝓡∂ 2) (𝓡∂ 2) ((↑) : C → S) (f y) (mfderiv (𝓡∂ 2) (𝓡∂ 2) f y v) =
        mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x => F.toFun (1, x)) (y : S)
          (mfderiv (𝓡∂ 2) (𝓡∂ 2) ((↑) : C → S) y v) := fun v => by
      have h2 := mfderiv_comp y (hC.mdifferentiable (by simp) (f y)) (f.mdifferentiable (by simp) y)
      have h3 := mfderiv_comp y ((member F 1).mdifferentiable (by simp) (y : S))
        (hC.mdifferentiable (by simp) y)
      exact DFunLike.congr_fun (h2.symm.trans h3) v
    refine ((hC (f y)).mfderivToContinuousLinearEquiv (by simp)).injective ?_
    show mfderiv (𝓡∂ 2) (𝓡∂ 2) ((↑) : C → S) (f y) _ = mfderiv (𝓡∂ 2) (𝓡∂ 2) ((↑) : C → S) (f y) _
    rw [h1, hJJ, hφJ, hJJ, h1]
    rfl
  suffices h : ∀ y, f y = y from (hfφ ⟨x, mem_connectedComponent⟩).symm.trans
    (congrArg Subtype.val (h _))
  rcases hx x with ⟨y, hyC, hyK⟩ | ⟨hc, hdisc, hann⟩
  · refine eq_of_eventually_eq hJ2' hJ' (f.mdifferentiable (by simp)) hfJ (x₀ := ⟨y, hyC⟩) ?_
    filter_upwards [(hK.preimage continuous_subtype_val).mem_nhds hyK] with z hz using
      Subtype.ext (hFK 1 z hz)
  · have : CompactSpace C := isCompact_iff_compactSpace.1 hc
    obtain ⟨b, hbC, hb⟩ := hb x
    refine eq_of_homotopic_id (o.restrictOpens C) ⟨⟨b, hbC⟩, ?_⟩ hdisc hann hJ2' hJ' f hfJ ?_
    · exact ((hC ⟨b, hbC⟩).isBoundaryPoint_iff (by simp)).2 hb
    · exact ⟨⟨⟨fun q => ⟨F.toFun (q.1, q.2), hFC F hF0 _ _⟩, (F.contMDiff_toFun.continuous.comp
        (by fun_prop)).subtype_mk _⟩, fun y => Subtype.ext (hF0 y), fun _ => rfl⟩⟩

end StatementNotions.OpenModuli
