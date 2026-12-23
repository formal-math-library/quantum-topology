/-
The one-form of a field of the plug on the Heegaard surface.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Total
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageSaddle
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortLines

/-!
# The one-form on the Heegaard surface

The one-form of a field of the plug gives a one-form on the Heegaard surface without the basepoint.
Its differential is an area form, because the lines of the field run through the surface in the
positive direction.

## Main definition

* `SeibergWitten.HeegaardPlug.PlugField.pageForm`: the one-form on the surface.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.extDeriv_pageForm_pos`: its differential is positive.
-/

open Complex HeegaardFloer Manifold Metric Module FurtherProofs.TautFoliation Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- Where the structure is a product, the two-form of the field is not negative on complex lines. -/
theorem ExactField.IsProductAt.extDeriv_nonneg {F : ExactField o} {h : S → ℝ} {f : S × ℝ → M}
    {q : S × ℝ} (hF : F.IsProductAt h f q) (e : ℂ) :
    0 ≤ extDeriv (𝓡 3) F.form (f q)
      ![mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) f q (e, (0 : ℝ)),
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) f q (I * e, (0 : ℝ))] := by
  set B : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) f q
  set r : ℝ := -(show ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) h q.1 e)
  set v := F.field (f q)
  set x := F.coord (f q) (B (e, 0)) with hx
  have h1 : B (I * e, 0) = F.vector (r • v + v ⨯₃ x) (f q) :=
    (congrArg Prod.snd ((F.leftMul_eq (f q) (r, B (e, 0))).symm.trans (hF.leftMul_apply e))).symm
  change 0 ≤ extDeriv (𝓡 3) F.form (f q) ![B (e, 0), B (I * e, 0)]
  rw [h1, ← show F.vector x (f q) = B (e, 0) from F.vector_coord _ _]
  refine (F.extDeriv_apply (f q) x (r • v + v ⨯₃ x)).ge.trans' ?_
  rw [triple_product_permutation, triple_product_permutation, add_dotProduct, smul_dotProduct,
    dot_self_cross, smul_zero, zero_add]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

namespace PlugField

variable (F : PlugField o ι a b c thin T L)

/-- The pull-back of the one-form to the surface, along the middle points of the lines. -/
def pageForm : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ :=
  pullback 𝓘(ℝ, ℂ) (𝓡 3) (fun p => F.page (p, 3 / 2)) F.form

variable {F}

theorem mem_page_source_middle {p : S} (hp : p ≠ c.symm 0) : (p, 3 / 2) ∈ F.page.source :=
  mem_page_source_of_mem_Ioo hp ⟨by norm_num, by norm_num⟩

/-- The map of the surface to the middle points of the lines is smooth. -/
theorem eventually_contMDiffAt_page [T1Space S] {p : S} (hp : p ≠ c.symm 0) :
    ∀ᶠ p in 𝓝 p, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun p => F.page (p, 3 / 2)) p := by
  filter_upwards [isOpen_ne.mem_nhds hp] with p hp
  have h1 := F.isSmoothChart_page.eventually_contMDiffAt (mem_page_source_middle hp)
  exact h1.self_of_nhds.comp p (contMDiffAt_id.prodMk contMDiffAt_const)

/-- The one-form on the surface is smooth off the basepoint. -/
theorem contDiffWithinAt_pageForm [T1Space S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {p : S}
    (hp : p ≠ c.symm 0) : ContDiffWithinAt ℝ ∞ (formInChartB 𝓘(ℝ, ℂ) p F.pageForm)
      (range 𝓘(ℝ, ℂ)) (extChartAt 𝓘(ℝ, ℂ) p p) :=
  contDiffWithinAt_formInChart_pullback (eventually_contMDiffAt_page hp)
    (F.isSmoothForm.contDiffWithinAt _)

/-- The derivative of the map of the surface to the middle points of the lines. -/
theorem mfderiv_page_middle {p : S} (hp : p ≠ c.symm 0) (u : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun p => F.page (p, 3 / 2)) p u =
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (p, 3 / 2) (u, (0 : ℝ)) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (fun p : S => (p, (3 / 2 : ℝ))) p
      (.inl ℝ ℂ ℝ) := (hasMFDerivAt_id p).prodMk (hasMFDerivAt_const _ _)
  have h2 := ((F.isSmoothChart_page.eventually_contMDiffAt
    (mem_page_source_middle hp)).self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt.comp p h1
  exact congrArg (fun A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A u) h2.mfderiv

/-- The differential of the one-form on the surface. -/
theorem extDeriv_pageForm [T1Space S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {p : S} (hp : p ≠ c.symm 0) :
    extDeriv 𝓘(ℝ, ℂ) F.pageForm p =
      pullback 𝓘(ℝ, ℂ) (𝓡 3) (fun p => F.page (p, 3 / 2)) (extDeriv (𝓡 3) F.form) p :=
  extDeriv_pullback_apply (eventually_contMDiffAt_page hp)
    ((F.isSmoothForm.contDiffWithinAt _).differentiableWithinAt (by simp))

/-- The differential of the one-form on the surface has no zero. -/
theorem extDeriv_pageForm_ne_zero [T1Space S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {p : S}
    (hp : p ≠ c.symm 0) : extDeriv 𝓘(ℝ, ℂ) F.pageForm p ![(1 : ℂ), I] ≠ 0 := by
  intro h
  have hq := mem_page_source_middle (F := F) hp
  set q : S × ℝ := (p, 3 / 2)
  set A : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page q
  set Ω : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ := extDeriv (𝓡 3) F.form (F.page q)
  have h1 : Ω ![A (1, 0), A (I, 0)] = 0 := by
    rw [extDeriv_pageForm hp, pullback_apply] at h
    refine Eq.trans (congrArg Ω (funext fun i => ?_)) h
    fin_cases i
    exacts [(mfderiv_page_middle hp 1).symm, (mfderiv_page_middle hp I).symm]
  have hA : Function.Bijective A :=
    ((F.isSmoothChart_page.isLocalDiffeomorphAt hq).mfderivToContinuousLinearEquiv
      (by simp)).bijective
  obtain ⟨k, hk, hv⟩ := F.vector_page q hq
  have hv' : F.vector (F.field (F.page q)) (F.page q) = k • A (0, 1) := hv
  have h0 : F.field (F.page q) ≠ 0 := fun h0 => by
    rw [h0, show F.vector 0 (F.page q) = 0 by simp [ExactField.vector]] at hv'
    have h2 := hA.1 ((smul_eq_zero.1 hv'.symm).resolve_left hk.ne' |>.trans (map_zero A).symm)
    exact one_ne_zero (congrArg Prod.snd h2)
  have h2 : ∀ w, Ω ![A (1, 0), w] = 0 := fun w => by
    obtain ⟨⟨z, t⟩, rfl⟩ := hA.2 w
    have h3 : A (z, t) = z.re • A (1, 0) + (z.im • A (I, 0) + t • A (0, 1)) := by
      rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
      refine congrArg A (Prod.ext ?_ (by simp))
      simp
    have h4 : Ω ![A (1, 0), A (0, 1)] = 0 := by
      have h4 := Ω.toAlternatingMap.map_swap ![A (0, 1), A (1, 0)] Fin.zero_ne_one
      have h5 : ![A (0, 1), A (1, 0)] ∘ Equiv.swap 0 1 = ![A (1, 0), A (0, 1)] := by
        ext i
        fin_cases i <;> rfl
      rw [h5] at h4
      exact h4.trans (neg_eq_zero.2 (F.extDeriv_page hq _))
    have h5 : Ω ![A (1, 0), A (1, 0)] = 0 :=
      Ω.map_eq_zero_of_eq (i := 0) (j := 1) _ rfl Fin.zero_ne_one
    set Λ : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ := Ω.curryLeft (A (1, 0))
    change Λ ![A (z, t)] = 0
    rw [h3, Λ.vecCons_add, Λ.vecCons_add, Λ.vecCons_smul, Λ.vecCons_smul, Λ.vecCons_smul,
      show Λ ![A (1, 0)] = 0 from h5, show Λ ![A (I, 0)] = 0 from h1,
      show Λ ![A (0, 1)] = 0 from h4]
    simp
  obtain ⟨l, hl⟩ := F.exists_eq_smul h0 h2
  have h3 : A (1, 0) = A (0, l * k) := by
    have h4 : A (1, 0) = l • k • A (0, 1) := hl.trans (congrArg (l • ·) hv')
    rw [h4, smul_smul, ← map_smul]
    exact congrArg A (Prod.ext (by simp) (by simp))
  exact one_ne_zero (congrArg Prod.fst (hA.1 h3))

/-- Near the basepoint the lines through the surface are those outside the plug. -/
theorem page_eventuallyEq_back {p : S} (hp : p ∈ c.source) (h0 : c p ≠ 0) (h1 : ‖c p‖ < 1) {t : ℝ}
    (ht : t ∈ Ioo (3 / 4) (9 / 4)) :
    (fun p => F.page (p, t)) =ᶠ[𝓝 p] fun p => F.back ((c p)⁻¹, t) := by
  have h2 : ContinuousAt c p := c.continuousAt hp
  filter_upwards [h2.eventually_ne h0, h2.norm.eventually_lt_const h1, c.open_source.mem_nhds hp]
    with p h0 h1 hp
  rw [← F.page_eq_back (c p) h0 h1 t ht, c.left_inv hp]

/-- **The differential of the one-form on the surface is positive.** -/
theorem extDeriv_pageForm_pos [RiemannSurface S] [ConnectedSpace S]
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hct : closedBall 0 2 ⊆ c.target) (hT : 6 < T)
    {p : S} (hp : p ≠ c.symm 0) : 0 < extDeriv 𝓘(ℝ, ℂ) F.pageForm p ![(1 : ℂ), I] := by
  set κ := extDeriv 𝓘(ℝ, ℂ) F.pageForm
  set V : Set S := {c.symm 0}ᶜ
  have hV : IsOpen V := isOpen_compl_singleton
  have hVc : IsPreconnected V := by
    have h1 := isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) (M := S) (by simp) isOpen_univ
      isPreconnected_univ (fun x _ => BoundarylessManifold.isInteriorPoint)
      (finite_singleton (c.symm 0))
    rwa [← compl_eq_univ_sdiff] at h1
  have h1 (σ : ℝ) : IsOpen {p ∈ V | 0 < σ * κ p ![(1 : ℂ), I]} := by
    refine isOpen_iff_mem_nhds.2 fun x ⟨hx, hx0⟩ => ?_
    have h2 := (contDiffWithinAt_formInChart_extDeriv (I := 𝓘(ℝ, ℂ)) hV
      (fun y hy => contDiffWithinAt_pageForm (F := F) hy) hx).continuousWithinAt
    simp only [mfld_simps, continuousWithinAt_univ] at h2
    have h3 : ContinuousAt (fun y => σ * formInChartB 𝓘(ℝ, ℂ) x κ (chartAt ℂ x y) ![1, I]) x :=
      ((ContinuousAlternatingMap.apply ℝ ℂ ℝ ![1, I]).continuous.continuousAt.comp
        (h2.comp ((chartAt ℂ x).continuousAt (mem_chart_source ℂ x)))).const_mul σ
    have h4 {y : S} (hy : y ∈ (chartAt ℂ x).source) :
        0 < σ * formInChartB 𝓘(ℝ, ℂ) x κ (chartAt ℂ x y) ![1, I] ↔ 0 < σ * κ y ![(1 : ℂ), I] := by
      rw [formInChartB_apply_pair x hy, mul_left_comm]
      exact mul_pos_iff_of_pos_left (det_tangentCoordChange_pos hy)
    filter_upwards [continuousAt_const.eventually_lt h3 ((h4 (mem_chart_source ℂ x)).2 hx0),
      hV.mem_nhds hx, (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy hyV hys
      using ⟨hyV, (h4 hys).1 hy⟩
  have h2 : ({p ∈ V | 0 < 1 * κ p ![(1 : ℂ), I]}).Nonempty := by
    set w : ℂ := 1 / 2
    have hw : w ∈ c.target := hct (by simp [w]; norm_num)
    have hw0 : w ≠ 0 := by norm_num [w]
    set x := c.symm w
    have hx : x ∈ V := fun h => hw0 (c.symm.injOn hw (hct (by simp)) h)
    refine ⟨x, hx, ?_⟩
    rw [one_mul]
    refine lt_of_le_of_ne ?_ (extDeriv_pageForm_ne_zero hx).symm
    have hcx : c x = w := c.right_inv hw
    have hq : (w⁻¹, (3 / 2 : ℝ)) ∈ F.back.source :=
      F.mem_back_source hw0 (by norm_num [w]) ⟨by norm_num, by linarith⟩
    have hxs : x ∈ c.source := c.map_target hw
    have hcd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c x :=
      ((contMDiffOn_of_mem_maximalAtlas hc).mdifferentiableOn (by simp)).mdifferentiableAt
        (c.open_source.mem_nhds hxs)
    set D : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) c x
    set l : ℂ := -(c x ^ 2)⁻¹ * D 1
    have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun p => (c p)⁻¹) x (l • (1 : ℂ →L[ℝ] ℂ)) := by
      have h4 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c x (D.restrictScalars ℝ) :=
        ⟨hcd.hasMFDerivAt.1, hcd.hasMFDerivAt.2.restrictScalars ℝ⟩
      have h5 := ((hasDerivAt_inv (hcx ▸ hw0 : c x ≠ 0)).hasFDerivAt.restrictScalars ℝ).hasMFDerivAt
      refine (h5.comp x h4).congr_mfderiv (ContinuousLinearMap.ext fun (u : ℂ) => ?_)
      have h6 : D u = u * D 1 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      change D u * -(c x ^ 2)⁻¹ = l * u
      rw [h6]
      ring
    set B : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.back ((c x)⁻¹, 3 / 2)
    have h4 (u : ℂ) : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun p => F.page (p, 3 / 2)) x u = B (l * u, 0) := by
      have h4 := ((F.isSmoothChart_back.eventually_contMDiffAt
        (hcx ▸ hq)).self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt.comp x
        (h3.prodMk (hasMFDerivAt_const (3 / 2 : ℝ) x))
      have h5 := h4.congr_of_eventuallyEq (page_eventuallyEq_back (F := F) hxs (hcx ▸ hw0)
        (by rw [hcx]; norm_num [w]) (t := 3 / 2) ⟨by norm_num, by norm_num⟩)
      exact congrArg (fun A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A u) h5.mfderiv
    have h5 : F.page (x, 3 / 2) = F.back ((c x)⁻¹, 3 / 2) :=
      (page_eventuallyEq_back hxs (hcx ▸ hw0) (by rw [hcx]; norm_num [w])
        ⟨by norm_num, by norm_num⟩).self_of_nhds
    refine (F.isProductAt_back _ (hcx ▸ hq : ((c x)⁻¹, (3 / 2 : ℝ)) ∈ _)).extDeriv_nonneg l
      |>.trans_eq ?_
    refine Eq.trans ?_ (congrArg (fun A : ℂ [⋀^Fin 2]→L[ℝ] ℝ => A ![1, I])
      (extDeriv_pageForm (F := F) hx)).symm
    refine Eq.trans ?_ (congrArg (fun y => (show EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ from
      extDeriv (𝓡 3) F.form y) ![B (l, 0), B (I * l, 0)]) h5.symm |>.trans ?_)
    · rfl
    refine congrArg (extDeriv (𝓡 3) F.form (F.page (x, 3 / 2))) (funext fun i => ?_)
    fin_cases i
    · exact ((h4 1).trans (congrArg (fun u => B (u, 0)) (mul_one l))).symm
    · exact ((h4 I).trans (congrArg (fun u => B (u, 0)) (mul_comm l I))).symm
  have h3 := IsPreconnected.subset_left_of_subset_union (h1 1) (h1 (-1)) ?_ ?_ ?_ hVc
  · simpa using (h3 hp).2
  · refine disjoint_left.2 fun x hx hx' => ?_
    linarith [hx.2, hx'.2]
  · intro x hx
    obtain h3 | h3 := (extDeriv_pageForm_ne_zero (F := F) hx).lt_or_gt
    · exact .inr ⟨hx, by linarith⟩
    · exact .inl ⟨hx, by linarith⟩
  · exact h2.mono fun x hx => ⟨hx.1, hx⟩

end PlugField

end SeibergWitten.HeegaardPlug
