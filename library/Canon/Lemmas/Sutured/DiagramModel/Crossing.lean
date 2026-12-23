/-
Transverse circles on the middle level of the model.
-/
import Canon.Lemmas.Sutured.DiagramModel.Level
import Canon.Manifold.Intersection

/-!
# Crossings on the middle level

## Main results

* `Sutured.DiagramModel.IsSignedTubes.exists_crossing`
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.DiagramModel

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {a : ι → Circle × ℝ → S} {ε : ι → ℝ} {j : S × ℝ → N} {k : ι → ℂ × ℝ → N} {s : N → ℝ}

/-- Near a point of a circle on the middle level the circle lies in the zeros of a function, and the
vectors that neither this function nor the level sees are tangent to the circle. -/
private theorem IsSignedTubes.exists_circleFunction (h : IsSignedTubes a ε)
    (P : IsModelSpace a ε j k) (hsj : ∀ x ∉ slits a ε, s (j x) = x.2) {i : ι} {z : Circle} {y : S}
    (hz : a i (z, 0) = y) :
    ∃ g : N → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g (j (y, 0)) ∧
      (∀ᶠ m in 𝓝 (j (y, 0)), ∀ w, j (a i (w, 0), 0) = m → g m = 0) ∧
      ∀ v : EuclideanSpace ℝ (Fin 3),
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s (j (y, 0)) v) = 0 →
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (j (y, 0)) v) = 0 →
          ∃ c : EuclideanSpace ℝ (Fin 1), v = mfderiv lineModel (𝓡 3) j (y, 0)
            ((mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w => a i (w, 0)) z c, 0) : ℂ × ℝ) := by
  subst hz
  have h0 : ∀ w, Prod.map (a i) id ((w, (0 : ℝ)), (0 : ℝ)) ∉ slits a ε :=
    fun w ⟨i', w', _, hw⟩ => by
    rw [Prod.map_snd, id, mul_zero] at hw
    exact not_lt.2 hw one_pos
  have hF : IsLocalDiffeomorphAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (j ∘ Prod.map (a i) id) ((z, (0 : ℝ)), (0 : ℝ)) :=
    IsLocalDiffeomorphAt.comp (𝓡 3) N ((h.isLocalDiffeomorph i _).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _)) (P.isLocalDiffeomorphAt _ (h0 z))
  obtain ⟨G, hG⟩ : ∃ G : N → (Circle × ℝ) × ℝ, G = hF.localInverse := ⟨_, rfl⟩
  have hGd : MDifferentiableAt (𝓡 3) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) G (j (a i (z, 0), 0)) :=
    hG ▸ hF.localInverse_mdifferentiableAt (by simp)
  have hG0 : G (j (a i (z, 0), 0)) = ((z, 0), 0) :=
    hG ▸ hF.localInverse_left_inv hF.localInverse_mem_target
  have hGj : ∀ᶠ m in 𝓝 (j (a i (z, 0), 0)), Prod.map (a i) id (G m) ∉ slits a ε ∧
      j (Prod.map (a i) id (G m)) = m := by
    refine ((((h.continuous i).prodMap continuous_id).continuousAt.comp
      hGd.continuousAt).eventually_mem (P.isClosed.isOpen_compl.mem_nhds ?_)).and ?_
    · rw [comp_apply, hG0]
      exact h0 z
    · exact hG ▸ hF.localInverse_eventuallyEq_right
  have hs : s =ᶠ[𝓝 (j (a i (z, 0), 0))] fun m => (G m).2 := hGj.mono fun m hm => by
    conv_lhs => rw [← hm.2, hsj _ hm.1]
    rfl
  refine ⟨fun m => (G m).1.2, hGd.fst.snd, hGj.mono fun m hm w hw => ?_, fun v hv hv' => ?_⟩
  · exact congrArg Prod.snd (h.injective i (congrArg Prod.fst (P.injOn hm.1 (h0 w)
      (hm.2.trans hw.symm))))
  obtain ⟨q, hq⟩ : ∃ q : (EuclideanSpace ℝ (Fin 1) × ℝ) × ℝ,
      q = mfderiv (𝓡 3) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) G (j (a i (z, 0), 0)) v := ⟨_, rfl⟩
  have h2 : q.2 = 0 := by
    rw [hs.mfderiv_eq] at hv
    exact (congrArg Prod.snd hq).trans ((DFunLike.congr_fun
      ((hasMFDerivAt_snd _).comp _ hGd.hasMFDerivAt).mfderiv v).symm.trans hv)
  have h1 : q.1.2 = 0 := (congrArg (fun q => q.1.2) hq).trans ((DFunLike.congr_fun
    ((hasMFDerivAt_snd _).comp _ ((hasMFDerivAt_fst _).comp _ hGd.hasMFDerivAt)).mfderiv
      v).symm.trans hv')
  obtain ⟨L, hL⟩ : ∃ L : (EuclideanSpace ℝ (Fin 1) × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3),
      L = mfderiv (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (j ∘ Prod.map (a i) id)
        ((z, (0 : ℝ)), (0 : ℝ)) := ⟨_, rfl⟩
  have h3 : L q = v := by
    rw [hL, hq, hG]
    exact (hF.mfderivToContinuousLinearEquiv (by simp)).apply_symm_apply v
  have hL' : HasMFDerivAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (j ∘ Prod.map (a i) id)
      ((z, (0 : ℝ)), (0 : ℝ)) L := hL ▸ (hF.mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 := hL'.comp z (((hasMFDerivAt_id z).prodMk (hasMFDerivAt_const (0 : ℝ) z)).prodMk
    (hasMFDerivAt_const (0 : ℝ) z))
  have hα : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun w => a i (w, 0)) z :=
    ((h.isLocalDiffeomorph i _).mdifferentiableAt (by simp)).comp z
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have h5 := ((P.isLocalDiffeomorphAt _ (h0 z)).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
    (hα.hasMFDerivAt.prodMk (hasMFDerivAt_const (0 : ℝ) z))
  have h6 : q = ((q.1.1, 0), 0) := Prod.ext (Prod.ext rfl h1) h2
  exact ⟨q.1.1, h3.symm.trans ((congrArg L h6).trans
    (DFunLike.congr_fun (hasMFDerivAt_unique h4 h5) q.1.1))⟩

/-- **Crossings.**  Where two transverse circles on the middle level cross, they lie in the zeros of
two functions whose differentials together with that of the level vanish on no vector other than
zero. -/
theorem IsSignedTubes.exists_crossing (h : IsSignedTubes a ε) (P : IsModelSpace a ε j k)
    (hsj : ∀ x ∉ slits a ε, s (j x) = x.2) {i i' : ι}
    (ht : Manifold.Transverse (𝓡 1) (𝓡 1) 𝓘(ℝ, ℂ) (fun z => a i (z, 0)) fun z => a i' (z, 0))
    {y : S} (hy : ∃ z, a i (z, 0) = y) (hy' : ∃ z, a i' (z, 0) = y) :
    ∃ g g' : N → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g (j (y, 0)) ∧
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g' (j (y, 0)) ∧
      (∀ᶠ m in 𝓝 (j (y, 0)), ∀ z, j (a i (z, 0), 0) = m → g m = 0) ∧
      (∀ᶠ m in 𝓝 (j (y, 0)), ∀ z, j (a i' (z, 0), 0) = m → g' m = 0) ∧
      ∀ v : TangentSpace (𝓡 3) (j (y, 0)), mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s (j (y, 0)) v = 0 →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (j (y, 0)) v = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g' (j (y, 0)) v = 0 →
          v = 0 := by
  obtain ⟨⟨z, hz⟩, z', hz'⟩ := And.intro hy hy'
  obtain ⟨g, hg, hg0, hgv⟩ := h.exists_circleFunction P hsj hz
  obtain ⟨g', hg', hg0', hgv'⟩ := h.exists_circleFunction P hsj hz'
  refine ⟨g, g', hg, hg', hg0, hg0', fun v hv hv1 hv2 => ?_⟩
  obtain ⟨c, hc⟩ := hgv v hv hv1
  obtain ⟨c', hc'⟩ := hgv' v hv hv2
  have h0 : ((y, 0) : S × ℝ) ∉ slits a ε := fun ⟨i', w, _, hw⟩ => by
    rw [mul_zero] at hw
    exact not_lt.2 hw one_pos
  have h1 := ((P.isLocalDiffeomorphAt _ h0).mfderivToContinuousLinearEquiv (by simp)).injective
    (hc.symm.trans hc')
  have h2 := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    simp [Complex.finrank_real_complex])).2 (ht z z' (hz.trans hz'.symm))
  obtain ⟨A, hA⟩ : ∃ A : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ,
      A = mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w => a i (w, 0)) z := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ,
      A = mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w => a i' (w, 0)) z' := ⟨_, rfl⟩
  have h3 : A c = A' c' := by
    rw [hA, hA']
    exact congrArg Prod.fst h1
  have h4 : ∀ u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      sumDeriv (𝓡 1) (𝓡 1) 𝓘(ℝ, ℂ) (fun z => a i (z, 0)) (fun z => a i' (z, 0)) z z' u =
        A u.1 + A' u.2 := fun u => by rw [hA, hA']; rfl
  obtain rfl : c = 0 := congrArg Prod.fst (@h2 (c, -c') 0 (by
    rw [h4, h4, map_neg, h3, add_neg_cancel]
    simp))
  have h5 : ((mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w => a i (w, 0)) z 0, 0) : ℂ × ℝ) = 0 :=
    Prod.ext (map_zero (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w => a i (w, 0)) z)) rfl
  exact hc.trans ((congrArg (mfderiv lineModel (𝓡 3) j (y, 0)) h5).trans
    (map_zero (mfderiv lineModel (𝓡 3) j (y, 0))))

end Sutured.DiagramModel

end
