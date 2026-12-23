/-
The circles of a regular level of a function on a closed surface have shells.
-/
import Canon.Lemmas.Bordism.CircleParam
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation
import Canon.Lemmas.Manifold.RegularLevelTube.Tube
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Data

/-!
# Shells about the circles of a regular level

A regular level of a smooth function on a closed oriented surface consists of finitely many
circles, and these have disjoint shells: the input of
`FarTopology.ConformalBlocks.CurveGlueing.exists_glueing_of_shell`.

## Main results

* `FarTopology.ConformalBlocks.CurveGlueing.exists_shells_of_regular_level`: the shells.
-/

open Set Function Filter Metric Manifold Topology
open BordismB (ClosedOrientedManifold)
open BordismB.MarkedSurface (polar)
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks.CurveGlueing

/-- The plane. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- The direction of a point of the plane, on the circle. -/
theorem circleExp_arg_polar_exp (r θ : ℝ) :
    Circle.exp (Complex.arg ⟨polar (Real.exp r) θ 0, polar (Real.exp r) θ 1⟩) = Circle.exp θ := by
  have h : (⟨polar (Real.exp r) θ 0, polar (Real.exp r) θ 1⟩ : ℂ) =
      (Real.exp r : ℂ) * (Circle.exp θ : ℂ) := by
    apply Complex.ext <;> simp [polar, Circle.coe_exp, Complex.exp_ofReal_re]
  rw [h, Complex.arg_real_mul _ (Real.exp_pos r), Circle.exp_arg]

/-- **The circles of a regular level have disjoint shells.** -/
theorem exists_shells_of_regular_level (A : ClosedOrientedManifold 2) {f : A.carrier → ℝ}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) (c : ℝ)
    (hc : ∀ x, f x = c → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ (n : ℕ) (φ : Fin n → E₂ → A.carrier) (R : ℝ), 1 < R ∧
      (∀ k, IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ (φ k) {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R}) ∧
      InjOn (fun z : Fin n × E₂ => φ z.1 z.2) (univ ×ˢ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R}) ∧
      ∀ x, f x = c ↔ ∃ k, x ∈ φ k '' sphere 0 1 := by
  let F : Fin 1 → A.carrier → ℝ := fun _ x => f x - c
  have hF : IsRegularZeroSet (𝓡 2) 1 F :=
    { contMDiff := fun _ => hf.sub contMDiff_const
      isInteriorPoint := fun _ _ => BoundarylessManifold.isInteriorPoint
      finrank_eq := by simp
      surjective := fun x hx w => by
        have hx' : f x = c := sub_eq_zero.1 (hx 0)
        have hd : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => f y - c) x = mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f x :=
          (((hf x).mdifferentiableAt (by simp)).hasMFDerivAt.sub
            (hasMFDerivAt_const c x)).mfderiv.trans (sub_zero _)
        obtain ⟨v, hv⟩ : ∃ v, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f x v ≠ (0 : ℝ) := by
          by_contra! h
          exact hc x hx' (ContinuousLinearMap.ext h)
        set r : ℝ := mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f x v with hr
        refine ⟨(w 0 / r) • v, fun l => ?_⟩
        rw [Subsingleton.elim l 0]
        show mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => f y - c) x _ = w 0
        refine (DFunLike.congr_fun hd _).trans ?_
        exact ((mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f x).map_smul _ v).trans (div_mul_cancel₀ (w 0) hv) }
  have hK : IsCompact {x | ∀ l, |F l x| ≤ 1} := (isClosed_iInter fun l => isClosed_le
    (hF.contMDiff l).continuous.abs continuous_const).isCompact.of_isClosed_subset
    (by
      simp only [ofPred_forall]
      exact isClosed_iInter fun l => isClosed_le (hF.contMDiff l).continuous.abs continuous_const)
    fun x hx => mem_iInter.2 hx
  let _ := hF.chartedSpace
  have := hF.isManifold
  obtain ⟨δ, T, hδ, -, -, hT0, hTd, hTi, -, -⟩ :=
    hF.exists_tube one_pos hK fun x _ => BoundarylessManifold.isInteriorPoint
  have hZ : IsClosed (zeroSet F) := hF.isClosed
  have : CompactSpace (zeroSet F) := isCompact_iff_compactSpace.1 hZ.isCompact
  have : LocallyConnectedSpace (zeroSet F) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) (zeroSet F)
  have : IsManifold (𝓡 2) 1 A.carrier := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨o, -⟩ := Orientation.exists_preservesAt_cube_prod A.orientation
    (Orientation.ofModel 𝓘(ℝ, Fin 1 → ℝ) (Module.finBasis ℝ (Fin 1 → ℝ)).orientation) hδ hTd
  let Z : ClosedOrientedManifold 1 := { carrier := zeroSet F, orientation := o }
  have : Finite (ConnectedComponents Z.carrier) :=
    finite_of_compact_of_discrete (X := ConnectedComponents (zeroSet F))
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (ConnectedComponents Z.carrier)
  choose ψ hψ using fun k : Fin n => ClosedOrientedManifold.exists_isParam Z (e.symm k)
  let φ : Fin n → E₂ → A.carrier := fun k x =>
    T (fun _ => Real.log ‖x‖, ψ k (Circle.exp (Complex.arg ⟨x 0, x 1⟩)))
  have hφ : ∀ k r θ, φ k (polar (Real.exp r) θ) = T (fun _ => r, ψ k (Circle.exp θ)) :=
    fun k r θ => by
      simp only [φ, circleExp_arg_polar_exp, norm_polar (Real.exp_pos r).le, Real.log_exp]
  have hexp : ∀ {x : E₂}, x ∈ {x : E₂ | (Real.exp δ)⁻¹ < ‖x‖ ∧ ‖x‖ < Real.exp δ} →
      ∃ r θ, |r| < δ ∧ x = polar (Real.exp r) θ := fun {x} hx => by
    obtain ⟨h1, h2⟩ := hx
    have hpos : 0 < ‖x‖ := (inv_pos.2 (Real.exp_pos δ)).trans h1
    obtain ⟨θ, hθ⟩ := exists_polar_eq x
    refine ⟨Real.log ‖x‖, θ, abs_lt.2 ⟨?_, (Real.log_lt_iff_lt_exp hpos).2 h2⟩, ?_⟩
    · rw [← Real.exp_neg] at h1
      exact (Real.lt_log_iff_exp_lt hpos).2 h1
    · rwa [Real.exp_log hpos]
  refine ⟨n, φ, Real.exp δ, Real.one_lt_exp_iff.2 hδ, fun k x => ?_, ?_, fun x => ⟨fun hx => ?_,
    ?_⟩⟩
  · obtain ⟨r, θ, hr, hx⟩ := hexp x.2
    have hcomp : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞
        (φ k ∘ fun q : ℝ × ℝ => polar (Real.exp q.1) q.2) (r, θ) := by
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ?_
        (Eventually.of_forall fun q => (hφ k q.1 q.2).symm)
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact IsLocalDiffeomorphAt.comp (𝓡 2) A.carrier
        (((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.toDiffeomorph.isLocalDiffeomorph
          r).prodMap (IsLocalDiffeomorphAt.comp (𝓡 1) (zeroSet F)
            (isLocalDiffeomorph_circleExp θ) ((hψ k).isLocalDiffeomorph _)))
        (hTd _ fun _ => hr)
    rw [hx]
    exact Manifold.isLocalDiffeomorphAt_of_comp_right
      (j := fun q : ℝ × ℝ => polar (Real.exp q.1) q.2) (w := ((r, θ) : ℝ × ℝ))
      (isLocalDiffeomorph_polar_exp (r, θ)) hcomp
  · rintro ⟨k, x⟩ ⟨-, hx⟩ ⟨l, y⟩ ⟨-, hy⟩ h
    obtain ⟨r, θ, hr, rfl⟩ := hexp hx
    obtain ⟨s, η, hs, rfl⟩ := hexp hy
    simp only [hφ] at h
    have h1 := Prod.mk.inj (hTi (fun _ => hr) (fun _ => hs) h)
    obtain rfl : k = l := e.symm.injective
      (((hψ k).eq_mk _).trans ((congrArg _ h1.2).trans ((hψ l).eq_mk _).symm))
    obtain rfl : r = s := congrFun h1.1 0
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hψ k).injective h1.2)
    exact Prod.ext rfl (polar_eq_of_planeRay_eq
      ((BordismB.MarkedSurface.planeRay_eq_iff θ η).2 ⟨-m, by push_cast; linarith⟩) _)
  · let z : Z.carrier := ⟨x, fun _ => sub_eq_zero.2 hx⟩
    obtain ⟨u, hu⟩ : z ∈ range (ψ (e (ConnectedComponents.mk z))) := by
      rw [(hψ _).range_eq]
      exact (e.symm_apply_apply _).symm
    refine ⟨e (ConnectedComponents.mk z), polar (Real.exp 0) (Complex.arg (u : ℂ)),
      mem_sphere_zero_iff_norm.2 (by rw [norm_polar (Real.exp_pos 0).le, Real.exp_zero]),
      (hφ _ 0 _).trans ?_⟩
    rw [Circle.exp_arg, hu]
    exact hT0 z
  · rintro ⟨k, y, hy, rfl⟩
    obtain ⟨θ, hθ⟩ := exists_polar_eq y
    rw [mem_sphere_zero_iff_norm.1 hy, ← Real.exp_zero] at hθ
    rw [hθ, hφ, show T ((fun _ => (0 : ℝ)), ψ k (Circle.exp θ)) = (ψ k (Circle.exp θ)).1 from
      hT0 _]
    exact sub_eq_zero.1 ((ψ k (Circle.exp θ)).2 0)

end FarTopology.ConformalBlocks.CurveGlueing

end
