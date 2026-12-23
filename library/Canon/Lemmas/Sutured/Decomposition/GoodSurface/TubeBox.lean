/-
Boxes in the product neighbourhood of a decomposing surface.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Curves
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.LaneBox

/-!
# Boxes on the product neighbourhood

About a boundary point of the surface a chart of the surface, times the line, gives a box which is
the product neighbourhood in the coordinates depth, position and height.

## Main results

* `Sutured.GoodSurface.exists_tubeBox`: the boxes.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Sutured.GoodSurface

/-- The height split off from depth and position. -/
def heightSplit : EuclideanHalfSpace 3 ≃ₘ⟮𝓡∂ 3, (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯
    EuclideanHalfSpace 2 × ℝ where
  toFun x := ((𝓡∂ 2).symm !₂[x.1 0, x.1 1], x.1 2)
  invFun a := (𝓡∂ 3).symm !₂[a.1.1 0, a.1.1 1, a.2]
  left_inv x := by
    have h : ((𝓡∂ 2).symm !₂[x.1 0, x.1 1]).1 = !₂[x.1 0, x.1 1] :=
      Manifold.HalfSpace.val_symm (by simpa using x.2)
    refine Subtype.ext ?_
    simp only [h]
    rw [Manifold.HalfSpace.val_symm (by simpa using x.2)]
    ext i
    fin_cases i <;> simp
  right_inv a := by
    have h : ((𝓡∂ 3).symm !₂[a.1.1 0, a.1.1 1, a.2]).1 = !₂[a.1.1 0, a.1.1 1, a.2] :=
      Manifold.HalfSpace.val_symm (by simpa using a.1.2)
    refine Prod.ext (Subtype.ext ?_) (by simp [h])
    rw [Manifold.HalfSpace.val_symm (by simpa [h] using a.1.2), h]
    ext i
    fin_cases i <;> simp
  contMDiff_toFun := by
    have h : ∀ j, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ fun x : EuclideanHalfSpace 3 => x.1 j := fun j =>
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contMDiff.comp (𝓡∂ 3).contMDiff
    have hl : ContDiff ℝ ∞ fun q : ℝ × ℝ => (!₂[q.1, q.2] : EuclideanSpace ℝ (Fin 2)) :=
      contDiff_piLp' 2 fun i => by
        fin_cases i
        exacts [contDiff_fst, contDiff_snd]
    exact (Manifold.HalfSpace.contMDiff_symm_comp (hl.comp_contMDiff ((h 0).prodMk_space (h 1)))
      fun x => by simpa using x.2).prodMk (h 2)
  contMDiff_invFun := by
    have h : ∀ j, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun x : EuclideanHalfSpace 2 => x.1 j := fun j =>
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contMDiff.comp (𝓡∂ 2).contMDiff
    have hl : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
        (!₂[q.1, q.2.1, q.2.2] : EuclideanSpace ℝ (Fin 3)) :=
      contDiff_piLp' 2 fun i => by
        fin_cases i
        exacts [contDiff_fst, contDiff_fst.comp contDiff_snd, contDiff_snd.comp contDiff_snd]
    exact Manifold.HalfSpace.contMDiff_symm_comp
      (hl.comp_contMDiff (((h 0).comp contMDiff_fst).prodMk_space
        (((h 1).comp contMDiff_fst).prodMk_space contMDiff_snd)))
      fun a => by simpa using a.1.2

/-- A squashing of the half-plane onto a small half-disc about a boundary point. -/
theorem exists_halfPlane_squash {c ε : ℝ} (hε : 0 < ε) :
    ∃ s : EuclideanHalfSpace 2 → EuclideanHalfSpace 2,
      IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ s ∧ Injective s ∧
      ∀ z, (s z).1 = !₂[ε * Real.arctan (z.1 0), c + ε * Real.arctan (z.1 1)] := by
  set p : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y =>
    !₂[ε * Real.arctan (y 0), c + ε * Real.arctan (y 1)] with hp'
  have hc : ∀ i, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => y i :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hp : ContDiff ℝ ∞ p := by
    refine (PiLp.contDiff_toLp).comp (contDiff_pi.2 fun i => ?_)
    fin_cases i
    exacts [contDiff_const.mul (Real.contDiff_arctan.comp (hc 0)),
      contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan.comp (hc 1)))]
  have h0 : ∀ z : EuclideanHalfSpace 2, 0 ≤ p z.1 0 := fun z => by
    simpa [hp'] using mul_nonneg hε.le (Real.arctan_nonneg.2 z.2)
  set s : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := (𝓡∂ 2).symm ∘ p ∘ Subtype.val
  have hval : ∀ z, (s z).1 = p z.1 := fun z => Manifold.HalfSpace.val_symm (h0 z)
  have hs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ s :=
    Manifold.HalfSpace.contMDiff_symm_comp (hp.contMDiff.comp (𝓡∂ 2).contMDiff) h0
  have hbd : ∀ z, z ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) →
      s z ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := fun z hz => by
    rw [Manifold.HalfSpace.mem_boundary_iff] at hz ⊢
    simp [hval, hp', hz]
  refine ⟨s, fun z => ?_, fun z w h => ?_, hval⟩
  · have hx : DifferentiableAt ℝ p z.1 := (hp.differentiable (by simp)) z.1
    have h := Manifold.HalfSpace.hasMFDerivWithinAt_symm_comp (s := univ)
      ((hx.hasFDerivAt.hasMFDerivAt).comp z ((𝓡∂ 2).hasMFDerivAt (x := z))).hasMFDerivWithinAt
      (h0 z) fun y _ => h0 y
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hs ?_
      (Eventually.of_forall hbd)
    rw [show mfderiv (𝓡∂ 2) (𝓡∂ 2) s z = _ from
      (h.hasMFDerivAt Filter.univ_mem : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) s z _).mfderiv]
    have hinj : Injective (fderiv ℝ p z.1) := by
      refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
      have key : ∀ (i : Fin 2) (f : ℝ → ℝ) (d : ℝ), HasDerivAt f d (z.1 i) →
          (∀ y, p y i = f (y i)) → d ≠ 0 → w i = 0 := by
        intro i f d hf hpf hne
        let π : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
        have h1 : HasFDerivAt (fun y => π (p y)) (π.comp (fderiv ℝ p z.1)) z.1 :=
          π.hasFDerivAt.comp z.1 hx.hasFDerivAt
        have h2 : HasFDerivAt (fun y => π (p y)) (d • π) z.1 :=
          (hf.comp_hasFDerivAt z.1 π.hasFDerivAt).congr_of_eventuallyEq
            (Eventually.of_forall fun y => hpf y)
        have h3 := DFunLike.congr_fun (h1.unique h2) w
        simp only [ContinuousLinearMap.comp_apply, hw, map_zero, smul_apply, smul_eq_mul] at h3
        exact (mul_eq_zero.1 h3.symm).resolve_left hne
      ext i
      fin_cases i
      · exact key 0 _ _ ((Real.hasDerivAt_arctan _).const_mul ε) (fun y => rfl) (by positivity)
      · exact key 1 _ _ (((Real.hasDerivAt_arctan _).const_mul ε).const_add c) (fun y => rfl)
          (by positivity)
    exact ⟨hinj, (fderiv ℝ p z.1).toLinearMap.injective_iff_surjective.1 hinj⟩
  · have h' : p z.1 = p w.1 := by rw [← hval, ← hval, h]
    have e := fun i => congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y i) h'
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    · exact Real.arctan_injective (mul_left_cancel₀ hε.ne' (by simpa [hp'] using e 0))
    · exact Real.arctan_injective (mul_left_cancel₀ hε.ne' (by simpa [hp'] using e 1))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **Boxes on the neighbourhood:** depth and position in the surface, height along the fibres. -/
theorem exists_tubeBox (S : DecomposingSurface γ) (x : (𝓡∂ 2).boundary S.Surface) :
    ∃ (B : EuclideanHalfSpace 3 → M) (Q : ℝ × ℝ → S.Surface), IsBox B ∧ Q (0, 0) = x.1 ∧
      ∀ y, B y = S.tube (Q (y.1 0, y.1 1), y.1 2) := by
  set e := chartAt (EuclideanHalfSpace 2) x.1 with he
  have hx := mem_chart_source (EuclideanHalfSpace 2) x.1
  let Φ : PartialDiffeomorph (𝓡∂ 2) (𝓡∂ 2) (EuclideanHalfSpace 2) S.Surface ∞ :=
    { toPartialEquiv := e.symm.toPartialEquiv
      open_source := e.open_target
      open_target := e.open_source
      contMDiffOn_toFun := contMDiffOn_chart_symm
      contMDiffOn_invFun := contMDiffOn_chart }
  have hc0 : (e x.1).1 0 = 0 := by
    have h : (𝓡∂ 2).IsBoundaryPoint (e x.1) :=
      (IsLocalDiffeomorphAt.isBoundaryPoint_iff (n := ∞) (by simp)
        (⟨Φ, e.map_source hx, fun _ _ => rfl⟩ : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ e.symm
          (e x.1))).2 (by rw [e.left_inv hx]; exact x.2)
    exact Manifold.HalfSpace.mem_boundary_iff.1 h
  obtain ⟨V, hV, hVt⟩ := isOpen_induced_iff.1 e.open_target
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV (e x.1).1
    (show e x.1 ∈ Subtype.val ⁻¹' V from hVt ▸ e.map_source hx)
  obtain ⟨s, hs, hsi, hsv⟩ := exists_halfPlane_squash (c := (e x.1).1 1) (ε := r / 5) (by linarith)
  have htarget : ∀ z, s z ∈ e.target := fun z => hVt ▸ hball (by
    rw [Metric.mem_ball, hsv, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    have hA : ∀ t, |Real.arctan t| ≤ 2 := fun t => by
      rw [abs_le]
      constructor <;> linarith [Real.arctan_lt_pi_div_two t, Real.neg_pi_div_two_lt_arctan t,
        Real.pi_le_four]
    have hb : ∀ t, (r / 5 * Real.arctan t) ^ 2 ≤ (2 * r / 5) ^ 2 := fun t => by
      rw [sq_le_sq, abs_mul, abs_of_pos (by linarith : 0 < r / 5),
        abs_of_pos (by linarith : 0 < 2 * r / 5)]
      nlinarith [hA t]
    simp [hc0]
    refine (Real.sqrt_lt' hr).2 ?_
    simp only [mul_pow, sq_abs, div_pow] at hb ⊢
    nlinarith [hb (z.1 0), hb (z.1 1)])
  have hloc : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (e.symm ∘ s) := fun z =>
    IsLocalDiffeomorphAt.comp _ _ (hs z) ⟨Φ, htarget z, fun _ _ => rfl⟩
  set q : EuclideanHalfSpace 2 × ℝ → S.Surface × ℝ := Prod.map (e.symm ∘ s) id
  have hq : IsLocalDiffeomorph ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ q :=
    IsLocalDiffeomorph.prodMap hloc (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
  set g : EuclideanHalfSpace 3 → S.Surface × ℝ := q ∘ heightSplit
  have hg : IsLocalDiffeomorph (𝓡∂ 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ g := fun y =>
    IsLocalDiffeomorphAt.comp _ _ (heightSplit.isLocalDiffeomorph y) (hq _)
  have hgi : Injective g :=
    (Injective.prodMap (fun z w h => hsi (e.symm.injOn (htarget z) (htarget w) h))
      injective_id).comp heightSplit.injective
  refine ⟨S.tube ∘ g, fun a => e.symm (s ((𝓡∂ 2).symm !₂[a.1, a.2])),
    ⟨S.isDecomposingTube.2.1.comp (.of_continuous_injective_isOpenMap hg.contMDiff.continuous hgi
      hg.isOpenMap), S.isDecomposingTube.1.comp hg.contMDiff, fun y => ?_, fun y hy => ?_⟩, ?_,
    fun y => rfl⟩
  · rw [mfderiv_comp y (S.isDecomposingTube.1.mdifferentiableAt (by simp))
      (hg.contMDiff.mdifferentiableAt (by simp))]
    exact (S.isDecomposingTube.2.2.1 _).comp
      ((hg y).mfderivToContinuousLinearEquiv (by simp)).bijective
  · refine (S.isDecomposingTube.2.2.2.1 _).2 ?_
    refine (IsLocalDiffeomorphAt.isBoundaryPoint_iff (n := ∞) (by simp) (hloc _)).1
      (Manifold.HalfSpace.mem_boundary_iff.2 ?_)
    rw [Manifold.HalfSpace.val_symm (by simpa using y.2)]
    simpa using hy
  · have h : s ((𝓡∂ 2).symm !₂[(0 : ℝ), 0]) = e x.1 := by
      refine Subtype.ext ((hsv _).trans ?_)
      rw [Manifold.HalfSpace.val_symm (by simp)]
      ext i
      fin_cases i <;> simp [hc0]
    show e.symm (s _) = x.1
    rw [h, e.left_inv hx]

end Sutured.GoodSurface
