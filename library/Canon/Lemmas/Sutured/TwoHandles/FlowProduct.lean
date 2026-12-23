/-
The product of a surface and an interval, laid along a flow, is a local diffeomorphism.
-/
import Canon.Lemmas.LinearAlgebra.Orientation.Prod.Basic
import Canon.Lemmas.Manifold.IccInterior
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.Interval
import Canon.Lemmas.Sutured.DiagramOfField.HeightFlow
import Canon.Manifold.Orientation.Prod
import Canon.Sutured.Basic

/-!
# A surface and its normal direction

A map of the product of an oriented surface and the unit interval preserves the orientation where
the velocity in the interval and the images of a positive basis of the surface are a positive basis.
This is so for the product of a surface, transverse to a flow, and the times of the flow.

## Main results

* `Sutured.preservesAt_icc_of_isPositiveFrame`: the criterion.
* `Sutured.IsHeightFlow.isLocalDiffeomorphAt_product`: the product along a flow.
-/

open Function Module Set
open scoped ContDiff Manifold Topology unitInterval

noncomputable section

namespace Sutured

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- **The product orientation by frames.** -/
theorem preservesAt_icc_of_isPositiveFrame {oS : Manifold.Orientation (𝓡∂ 2) S}
    {o : Manifold.Orientation (𝓡∂ 3) M} {f : S × I → M} {x : S} {t : I} (ht : (t : ℝ) < 1)
    {b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) x)}
    (hb : b.orientation = oS.toFun x) {v : Fin 3 → EuclideanSpace ℝ (Fin 3)} {k : ℝ} (hk : 0 < k)
    (hv : IsPositiveFrame o (f (x, t)) v)
    (h0 : (mfderiv ((𝓡∂ 2).prod (𝓡∂ 1)) (𝓡∂ 3) f (x, t) : _ → EuclideanSpace ℝ (Fin 3))
      (0, EuclideanSpace.single 0 1) = k • v 0)
    (h1 : (mfderiv ((𝓡∂ 2).prod (𝓡∂ 1)) (𝓡∂ 3) f (x, t) : _ → EuclideanSpace ℝ (Fin 3))
      (b (Fin.cast finrank_euclideanSpace_fin.symm 0), 0) = v 1)
    (h2 : (mfderiv ((𝓡∂ 2).prod (𝓡∂ 1)) (𝓡∂ 3) f (x, t) : _ → EuclideanSpace ℝ (Fin 3))
      (b (Fin.cast finrank_euclideanSpace_fin.symm 1), 0) = v 2) :
    (oS.prod (Manifold.Orientation.icc 0 1)).PreservesAt o f (x, t) := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = 3 := by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  have hn' : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨c, hc, hco⟩ := hv
  let b₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) := b
  let c₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) := c
  let b₁ : Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
  let B : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
    ((b₀.reindex (finCongr finrank_euclideanSpace_fin)).prod b₁).reindex finSumFinEquiv
  let C : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := c₀.reindex (finCongr hn')
  have hB : (B.reindex (finCongr hn.symm)) = (b₀.prod (b₁.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm))).reindex
        (Orientation.finSumFinrankEquiv ℝ _ _) := by
    refine Basis.eq_of_apply_eq fun i => ?_
    obtain ⟨j, rfl⟩ := (Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 1))).surjective i
    have hi : finSumFinEquiv.symm ((finCongr hn.symm).symm (Orientation.finSumFinrankEquiv ℝ
        (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)) j)) =
        Sum.map (Fin.cast finrank_euclideanSpace_fin) (Fin.cast finrank_euclideanSpace_fin) j := by
      rw [Equiv.symm_apply_eq]
      rcases j with j | j <;> exact Fin.ext (by simp [Orientation.finSumFinrankEquiv]; rfl)
    simp only [B, Basis.reindex_apply, hi, Equiv.symm_apply_apply]
    rcases j with j | j <;> simp [b₁]
  refine Manifold.Orientation.preservesAt_of_basis_det_pos hn hn' B C ?_ ?_ ?_
  · refine (congrArg₂ (Orientation.prod (R := ℝ) (E := EuclideanSpace ℝ (Fin 2))
      (F := EuclideanSpace ℝ (Fin 1))) hb.symm
        (Manifold.Orientation.icc_toFun_of_lt ht)).trans ?_
    exact (_root_.Orientation.prod_basis_orientation b₀ _).trans
      (congrArg Basis.orientation hB.symm)
  · refine hco.symm.trans (congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => ?_))
    change c₀ i = ((c₀.reindex (finCongr hn')).reindex (finCongr hn'.symm)) i
    rw [Basis.reindex_apply, Basis.reindex_apply]
    rfl
  · have hC : ∀ i, C i = v i := fun i => by
      rw [Basis.reindex_apply]
      exact hc _
    have hB0 : B 0 = (b (Fin.cast finrank_euclideanSpace_fin.symm 0), 0) := by
      rw [Basis.reindex_apply, show (finSumFinEquiv (m := 2) (n := 1)).symm 0 = Sum.inl 0 from rfl]
      simp
      rfl
    have hB1 : B 1 = (b (Fin.cast finrank_euclideanSpace_fin.symm 1), 0) := by
      rw [Basis.reindex_apply, show (finSumFinEquiv (m := 2) (n := 1)).symm 1 = Sum.inl 1 from rfl]
      simp
      rfl
    have hB2 : B 2 = (0, EuclideanSpace.single 0 1) := by
      rw [Basis.reindex_apply, show (finSumFinEquiv (m := 2) (n := 1)).symm 2 = Sum.inr 0 from rfl]
      simp [b₁]
    have hw : (fun i => (mfderiv ((𝓡∂ 2).prod (𝓡∂ 1)) (𝓡∂ 3) f (x, t) :
        _ → EuclideanSpace ℝ (Fin 3)) (B i)) = ![C 1, C 2, k • C 0] := by
      funext i
      fin_cases i
      · exact ((congrArg _ hB0).trans h1).trans (hC 1).symm
      · exact ((congrArg _ hB1).trans h2).trans (hC 2).symm
      · exact ((congrArg _ hB2).trans h0).trans (congrArg (k • ·) (hC 0).symm)
    refine lt_of_lt_of_eq hk (Eq.trans ?_ (congrArg C.det hw).symm)
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp [Basis.toMatrix_apply]

variable [CompactSpace M] [T2Space M] {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ}
  {Θ : ℝ → M → M}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The product along a flow is smooth in the interior. -/
theorem IsHeightFlow.contMDiffAt_product (hΘ : IsHeightFlow v g Θ) {e : S → M} {x : S}
    (he : ContMDiffAt (𝓡∂ 2) (𝓡∂ 3) ∞ e x) (hi : e x ∈ (𝓡∂ 3).interior M) (c : ℝ) (t : I) :
    ContMDiffAt ((𝓡∂ 2).prod (𝓡∂ 1)) (𝓡∂ 3) ∞
      (fun p : S × I => Θ (2 * ((p.2 : ℝ) - c)) (e p.1)) (x, t) := by
  have h1 : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ fun t : I => 2 * ((t : ℝ) - c) :=
    (show ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => 2 * (t - c) from
      ContDiff.contMDiff (by fun_prop)).comp contMDiff_subtypeVal_Icc
  exact (hΘ.contMDiffAt_flow hi).comp (x, t)
    ((h1 t).comp (x, t) contMDiffAt_snd |>.prodMk (he.comp (x, t) contMDiffAt_fst))

/-- **The product along a flow.**  It is a local diffeomorphism which preserves the orientation. -/
theorem IsHeightFlow.isLocalDiffeomorphAt_product (hΘ : IsHeightFlow v g Θ)
    {oS : Manifold.Orientation (𝓡∂ 2) S} {o : Manifold.Orientation (𝓡∂ 3) M} {e : S → M}
    (he : ∀ y ∈ (𝓡∂ 2).interior S, ContMDiffAt (𝓡∂ 2) (𝓡∂ 3) ∞ e y)
    (hi : ∀ y ∈ (𝓡∂ 2).interior S, e y ∈ (𝓡∂ 3).interior M) {x : S}
    (hx : x ∈ (𝓡∂ 2).interior S) {t : I} (ht : t ∈ Ioo (0 : I) 1)
    {b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) x)}
    (hb : b.orientation = oS.toFun x) (hv : IsPositiveFrame o (e x) ![v (e x),
      mfderiv (𝓡∂ 2) (𝓡∂ 3) e x (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
      mfderiv (𝓡∂ 2) (𝓡∂ 3) e x (b (Fin.cast finrank_euclideanSpace_fin.symm 1))]) :
    IsLocalDiffeomorphAt ((𝓡∂ 2).prod (𝓡∂ 1)) (𝓡∂ 3) ∞
        (fun p : S × I => Θ (2 * ((p.2 : ℝ) - t)) (e p.1)) (x, t) ∧
      (oS.prod (Manifold.Orientation.icc 0 1)).PreservesAt o
        (fun p : S × I => Θ (2 * ((p.2 : ℝ) - t)) (e p.1)) (x, t) := by
  have hsm := fun y hy => hΘ.contMDiffAt_product (he y hy) (hi y hy) (t : ℝ)
  have h0 : 2 * ((t : ℝ) - t) = 0 := by rw [sub_self, mul_zero]
  have hΘ0 : ∀ y, Θ (2 * ((t : ℝ) - t)) (e y) = e y := fun y => by rw [h0, hΘ.map_zero]
  have ht1 : (t : ℝ) < 1 := ht.2
  have hframe : ∀ {q : M} (w : Fin 3 → EuclideanSpace ℝ (Fin 3)), q = e x →
      IsPositiveFrame o (e x) w → IsPositiveFrame o q w := fun _ hq hw => hq ▸ hw
  have hfield : ∀ {q : M}, q = e x → (v q : EuclideanSpace ℝ (Fin 3)) = v (e x) :=
    fun hq => hq ▸ rfl
  -- the differential along the interval
  have h1 : HasMFDerivAt (𝓡∂ 1) (𝓡∂ 3) (fun s : I => Θ (2 * ((s : ℝ) - t)) (e x)) t
      (((1 : ℝ →L[ℝ] ℝ).smulRight ((2 : ℝ) • (v (e x) : EuclideanSpace ℝ (Fin 3)))).comp
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) := by
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => Θ (2 * (s - t)) (e x)) (t : ℝ)
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((2 : ℝ) • (v (e x) : EuclideanSpace ℝ (Fin 3)))) := by
      have h3 := ((hΘ.isMIntegralCurve (e x)).comp_mul 2).comp_add (-(t : ℝ)) t
      rw [show (fun s : ℝ => Θ (2 * (s - t)) (e x)) =
        ((fun s => Θ s (e x)) ∘ (· * 2)) ∘ (· + -(t : ℝ)) from funext fun s => by
          simp [mul_comm, sub_eq_add_neg]]
      refine h3.congr_mfderiv (congrArg ((1 : ℝ →L[ℝ] ℝ).smulRight ·) ?_)
      exact congrArg ((2 : ℝ) • ·) (hfield (q := Θ (((t : ℝ) + -(t : ℝ)) * 2) (e x))
        (by simp [hΘ.map_zero]))
    exact h2.comp t (Manifold.hasMFDerivAt_subtypeVal_Icc_of_lt 0 1 ht1)
  have hd := fun u => mfderiv_prod_eq_add_apply (v := u)
    ((hsm x hx t).mdifferentiableAt (by simp))
  have hA : ∀ u : EuclideanSpace ℝ (Fin 2), (mfderiv (𝓡∂ 2) (𝓡∂ 3)
      (fun z => Θ (2 * ((t : ℝ) - t)) (e z)) x : _ → EuclideanSpace ℝ (Fin 3)) u =
        mfderiv (𝓡∂ 2) (𝓡∂ 3) e x u := fun u =>
    congrArg (fun f => (mfderiv (𝓡∂ 2) (𝓡∂ 3) f x : _ → EuclideanSpace ℝ (Fin 3)) u) (funext hΘ0)
  have hB : (mfderiv (𝓡∂ 1) (𝓡∂ 3) (fun s : I => Θ (2 * ((s : ℝ) - t)) (e x)) t :
      _ → EuclideanSpace ℝ (Fin 3)) (EuclideanSpace.single 0 1) = (2 : ℝ) • v (e x) := by
    rw [h1.mfderiv]
    show (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
      (EuclideanSpace.single 0 1) • (2 : ℝ) • (v (e x) : EuclideanSpace ℝ (Fin 3)) = _
    simp
  have hP : (oS.prod (Manifold.Orientation.icc 0 1)).PreservesAt o
        (fun p : S × I => Θ (2 * ((p.2 : ℝ) - t)) (e p.1)) (x, t) :=
    preservesAt_icc_of_isPositiveFrame ht1 hb two_pos (hframe _ (hΘ0 x) hv)
      ((hd _).trans <| (congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 3) => a + b)
        (_root_.map_zero _) hB).trans (zero_add _))
      ((hd _).trans <| (congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 3) => a + b) (hA _)
        (_root_.map_zero _)).trans (add_zero _))
      ((hd _).trans <| (congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 3) => a + b) (hA _)
        (_root_.map_zero _)).trans (add_zero _))
  obtain ⟨A, hA, -⟩ := id hP
  have hxt : ((𝓡∂ 2).prod (𝓡∂ 1)).IsInteriorPoint (x, t) := by
    show _ ∈ ((𝓡∂ 2).prod (𝓡∂ 1)).interior (S × I)
    rw [ModelWithCorners.interior_prod, Manifold.interior_Icc_eq_setOf]
    exact ⟨hx, ht⟩
  have hnear : ∀ᶠ p : S × I in 𝓝 (x, t), p.1 ∈ (𝓡∂ 2).interior S :=
    continuous_fst.continuousAt.eventually ((Brouwer.isOpen_manifoldInterior (𝓡∂ 2)).mem_nhds hx)
  refine ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hxt
    (hnear.mono fun p hp => hsm p.1 hp p.2) ?_, hP⟩
  convert A.bijective using 1
  exact funext fun w => (hA w).symm

/-- A time map is a local diffeomorphism in the interior. -/
theorem IsHeightFlow.isLocalDiffeomorphAt_time (hΘ : IsHeightFlow v g Θ) (s : ℝ) {q : M}
    (hq : q ∈ (𝓡∂ 3).interior M) : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ (Θ s) q :=
  ⟨{toFun := Θ s
    invFun := Θ (-s)
    source := (𝓡∂ 3).interior M
    target := (𝓡∂ 3).interior M
    map_source' := fun q hq => (hΘ.mem_interior_iff s q).2 hq
    map_target' := fun q hq => (hΘ.mem_interior_iff (-s) q).2 hq
    left_inv' := fun q _ => hΘ.flow_neg_flow s q
    right_inv' := fun q _ => hΘ.flow_flow_neg s q
    open_source := Brouwer.isOpen_manifoldInterior (𝓡∂ 3)
    open_target := Brouwer.isOpen_manifoldInterior (𝓡∂ 3)
    contMDiffOn_toFun := fun _ hq => (hΘ.contMDiffAt_time s hq).contMDiffWithinAt
    contMDiffOn_invFun := fun _ hq => (hΘ.contMDiffAt_time (-s) hq).contMDiffWithinAt}, hq,
    fun _ _ => rfl⟩

end Sutured
