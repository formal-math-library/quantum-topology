/-
The classification of compact connected oriented one-manifolds with boundary.
-/
import Canon.Lemmas.Manifold.OneManifold.Interval
import Canon.Lemmas.Manifold.OneManifold.Oriented
import Canon.Lemmas.Manifold.Orientation.Interval
import Canon.Lemmas.Manifold.CornerInverse
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Manifold.Orientation.ModelChange
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Compact connected oriented one-manifolds are intervals and circles

A compact connected oriented manifold charted over the half line is diffeomorphic to `[0, 1]`,
if it has a boundary point, and to the circle otherwise, by a diffeomorphism which preserves
orientation.

In the first case a positive vector field has a global time with values in a segment `[0, L]`;
divided by `L` it is the diffeomorphism.  The second case is the classification of closed
one-manifolds, read through the change of model space.

## Main results

* `Manifold.exists_diffeomorph_icc_preserves`: the case with a boundary point.
* `Manifold.exists_diffeomorph_overHalfSpace_circle_preserves`: the case without.
-/

open Set Function Module
open scoped Manifold ContDiff Topology Fact.Manifold

noncomputable section

namespace Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
  [IsManifold (𝓡∂ 1) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- A map to the unit interval whose value, read in the line, has a derivative `c > 0` on a
positive vector preserves orientation at the point. -/
theorem preservesAt_icc_of_pos {o : Orientation (𝓡∂ 1) M} {f : M → Icc (0 : ℝ) 1} {y : M}
    (hf : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) f y)
    (b : Basis (Fin 1) ℝ (TangentSpace (𝓡∂ 1) y))
    (hb : o.toFun y =
      (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)).orientation)
    {c : ℝ} (hc : 0 < c)
    (hd : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun z => (f z : ℝ)) y (b 0) = c) :
    o.PreservesAt (Orientation.icc 0 1) f y := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  set β : Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis with hβ
  have hβ0 : β 0 = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by simp [hβ]
  have hline : Orientation.line = (β.reindex (finCongr hn.symm)).orientation := rfl
  have key : ∀ (A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (u : EuclideanSpace ℝ (Fin 1)) (σ : ℝ), σ * σ = 1 →
      (σ • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) (A u) = c →
      A u = c • σ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    intro A u σ hσ h
    have h0 : σ * A u 0 = c := h
    ext i
    rw [Subsingleton.elim i 0]
    simp only [PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]
    linear_combination (A u 0) * (-hσ) + σ * h0
  have hcomp : ∀ D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ,
      HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (f y) D →
      D (mfderiv (𝓡∂ 1) (𝓡∂ 1) f y (b 0)) = c := fun D hD =>
    (congrArg (fun T : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ => T (b 0))
      (hD.comp y hf.hasMFDerivAt).mfderiv).symm.trans hd
  by_cases hlt : (f y : ℝ) < 1
  · refine Orientation.preservesAt_of_basis_det_pos hn hn b β hb
      ((Orientation.icc_toFun_of_lt hlt).trans hline) ?_
    have h := key _ (b 0) 1 (one_mul 1) (by
      rw [one_smul]
      exact hcomp _ (hasMFDerivAt_subtypeVal_Icc_of_lt 0 1 hlt))
    exact lt_of_lt_of_eq hc (basis_det_fin_one (V := EuclideanSpace ℝ (Fin 1)) β c
      (fun i => mfderiv (𝓡∂ 1) (𝓡∂ 1) f y (b i))
      (h.trans (congrArg (c • ·) ((one_smul ℝ _).trans hβ0.symm)))).symm
  · have hle : (1 : ℝ) ≤ (f y : ℝ) := not_lt.1 hlt
    set β' := β.map (LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
      with hβ'
    have hline' : -Orientation.line = (β'.reindex (finCongr hn.symm)).orientation := by
      rw [← Orientation.map_neg_line, hline, ← Basis.orientation_map]
      rfl
    refine Orientation.preservesAt_of_basis_det_pos hn hn b β' hb
      ((Orientation.icc_toFun_of_le hle).trans hline') ?_
    have h := key _ (b 0) (-1) (by norm_num) (by
      rw [neg_one_smul]
      exact hcomp _ (hasMFDerivAt_subtypeVal_Icc_of_le 0 1 hle))
    exact lt_of_lt_of_eq hc (basis_det_fin_one (V := EuclideanSpace ℝ (Fin 1)) β' c
      (fun i => mfderiv (𝓡∂ 1) (𝓡∂ 1) f y (b i))
      (h.trans (congrArg (c • ·) (show (-1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = β' 0
        by rw [hβ', Basis.map_apply, hβ0]; simp)))).symm

/-- A compact connected oriented one-manifold with a boundary point is the unit interval, by an
orientation-preserving diffeomorphism. -/
theorem exists_diffeomorph_icc_preserves (o : Orientation (𝓡∂ 1) M) {p : M}
    (hp : (𝓡∂ 1).IsBoundaryPoint p) :
    ∃ e : Icc (0 : ℝ) 1 ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ M, (Orientation.icc 0 1).Preserves o e := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  obtain ⟨v, hv, hpos⟩ := o.exists_contMDiff_positive_vectorField hE
  have hv0 : ∀ y, v y ≠ 0 := fun y => by
    obtain ⟨b, hb, -⟩ := hpos y
    rw [← hb]
    exact b.ne_zero 0
  obtain ⟨L, φ, hL, hsm, hinj, hrange, hd⟩ := exists_time_of_isBoundaryPoint hv hv0 hp
  have hmem : ∀ y, φ y / L ∈ Icc (0 : ℝ) 1 := fun y => by
    have h : φ y ∈ Icc 0 L := hrange ▸ mem_range_self y
    exact ⟨div_nonneg h.1 hL.le, (div_le_one hL).2 h.2⟩
  set f : M → Icc (0 : ℝ) 1 := fun y => projIcc 0 1 zero_le_one (φ y / L) with hf
  have hval : (fun y => (f y : ℝ)) = fun y => φ y / L :=
    funext fun y => by rw [hf]; simp [projIcc_of_mem _ (hmem y)]
  have hfsm : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ f :=
    contMDiffOn_projIcc.comp_contMDiff
      ((contDiff_id.div_const L).contMDiff.comp hsm) hmem
  have hdf : ∀ y, mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun z => (f z : ℝ)) y (v y) = L⁻¹ := fun y => by
    rw [hval]
    have key : ∀ (A : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (w : EuclideanSpace ℝ (Fin 1)),
        A w = 1 → (L⁻¹ • A) w = L⁻¹ := fun A w h => by simp [h]
    have h1 : (fun z => φ z / L) = L⁻¹ • φ := by
      funext z
      simp [div_eq_inv_mul]
    rw [h1, ((hsm.mdifferentiableAt (by simp)).hasMFDerivAt.const_smul L⁻¹).mfderiv]
    exact key _ (v y) (hd y)
  have hpres : o.Preserves (Orientation.icc 0 1) f := fun y => by
    obtain ⟨b, hb, hbo⟩ := hpos y
    exact preservesAt_icc_of_pos (hfsm.mdifferentiableAt (by simp)) b hbo (inv_pos.2 hL)
      (by rw [hb]; exact hdf y)
  have hbij : Bijective f := by
    refine ⟨fun a b hab => hinj ?_, fun t => ?_⟩
    · have h1 : φ a / L = φ b / L := by
        have := congrArg (fun s : Icc (0 : ℝ) 1 => (s : ℝ)) hab
        rwa [congrFun hval a, congrFun hval b] at this
      exact (div_left_inj' hL.ne').1 h1
    · have h : (t : ℝ) * L ∈ range φ := by
        rw [hrange]
        exact ⟨mul_nonneg t.2.1 hL.le, mul_le_of_le_one_left hL.le t.2.2⟩
      obtain ⟨y, hy⟩ := h
      refine ⟨y, Subtype.ext ?_⟩
      rw [congrFun hval y, hy, mul_div_cancel_right₀ _ hL.ne']
  have hder : ∀ y, Bijective (mfderiv (𝓡∂ 1) (𝓡∂ 1) f y) := fun y => by
    have key : ∀ (A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
        (w : EuclideanSpace ℝ (Fin 1)), A w ≠ 0 → Bijective A := by
      intro A w hw
      refine bijective_of_injective_of_finrank_eq rfl ((injective_iff_map_eq_zero _).2 ?_)
      intro u hu
      obtain ⟨s, rfl⟩ := exists_smul_eq_of_finrank_eq_one hE
        (show w ≠ 0 from fun h => hw (by rw [h, map_zero])) u
      rw [map_smul, smul_eq_zero] at hu
      rw [hu.resolve_right hw, zero_smul]
    refine key _ (v y) fun h0 => ?_
    have hcomp := (((contMDiff_subtypeVal_Icc (n := 1)) (f y)).mdifferentiableAt one_ne_zero
      |>.hasMFDerivAt.comp y (hfsm.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    have h1 := hdf y
    rw [show (fun z => (f z : ℝ)) = Subtype.val ∘ f from rfl, hcomp] at h1
    have key2 : ∀ (D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
        (A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
        (w : EuclideanSpace ℝ (Fin 1)), A w = 0 → (D.comp A) w = L⁻¹ → False :=
      fun D A w hA hD => by
        rw [ContinuousLinearMap.comp_apply, hA, map_zero] at hD
        exact (inv_pos.2 hL).ne hD
    exact key2 _ _ (v y) h0 h1
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_eq_of_isClosedMap hfsm hbij hfsm.continuous.isClosedMap hder
  refine ⟨Φ.symm, ?_⟩
  refine Orientation.Preserves.of_inverse (f := Φ) (by rw [hΦ]; exact hpres) Φ.apply_symm_apply
    (Φ.contMDiff.mdifferentiable (by simp)) (Φ.symm.contMDiff.mdifferentiable (by simp))

/-- A compact connected oriented one-manifold without boundary points is the circle, by an
orientation-preserving diffeomorphism. -/
theorem exists_diffeomorph_overHalfSpace_circle_preserves (o : Orientation (𝓡∂ 1) M)
    (h : ∀ p : M, ¬ (𝓡∂ 1).IsBoundaryPoint p) :
    ∃ e : OverHalfSpace 1 Circle ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ M,
      (OverHalfSpace.orientation 1 Surface.circleOrientation).Preserves o e := by
  have : BoundarylessManifold (𝓡∂ 1) M := ⟨fun x =>
    ((𝓡∂ 1).isInteriorPoint_or_isBoundaryPoint x).resolve_right (h x)⟩
  let D := OverEuclidean.diffeomorph 1 M ∞
  have : ConnectedSpace (OverEuclidean 1 M) := D.toHomeomorph.surjective.connectedSpace D.continuous
  have : CompactSpace (OverEuclidean 1 M) := D.toHomeomorph.compactSpace
  have : T2Space (OverEuclidean 1 M) := D.toHomeomorph.t2Space
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_circle_preserves
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) (OverEuclidean.orientation 1 o)
  refine ⟨((OverHalfSpace.diffeomorph 1 Circle ∞).symm.trans φ).trans D.symm, ?_⟩
  intro x
  have h1 : (OverHalfSpace.orientation 1 Surface.circleOrientation).Preserves
      Surface.circleOrientation (OverHalfSpace.diffeomorph 1 Circle ∞).symm :=
    ModelChange.preserves_equiv_symm _ _ _
  have h2 : (OverEuclidean.orientation 1 o).Preserves o D.symm :=
    ModelChange.preserves_equiv_symm _ _ _
  have d1 := (OverHalfSpace.diffeomorph 1 Circle ∞).symm.mdifferentiable (by simp) x
  have d2 := φ.mdifferentiable (by simp) ((OverHalfSpace.diffeomorph 1 Circle ∞).symm x)
  have d3 := D.symm.mdifferentiable (by simp)
    (φ ((OverHalfSpace.diffeomorph 1 Circle ∞).symm x))
  exact Orientation.PreservesAt.comp (g := D.symm)
    (f := φ ∘ (OverHalfSpace.diffeomorph 1 Circle ∞).symm) (h2 _)
    (Orientation.PreservesAt.comp (g := φ) (f := (OverHalfSpace.diffeomorph 1 Circle ∞).symm)
      (hφ _) (h1 x) d2 d1) d3 (MDifferentiableAt.comp x (g := φ) d2 d1)

end Manifold
