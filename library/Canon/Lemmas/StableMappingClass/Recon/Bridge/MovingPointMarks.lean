/-
The class of a moving point and many marks, and forgetting the marks.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarTestPoints
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Hausdorff
import Canon.Lemmas.StableMappingClass.Recon.Bridge.ForgetBase
import Canon.Lemmas.StableMappingClass.Recon.Pinching.MovingPoint

/-!
# A moving point and many marks

In the spaces of Deligne–Mumford data forgetting marks of the curve of a metric and marks leaves
the curve of the marks that stay.  So forgetting all marks but the moving point gives the curve of
the point alone, also where the point meets a mark, as both depend continuously on the point.
Forgetting the point gives the curve of the marks.

## Main results

* `StableMappingClass.Recon.forget_pointClass`: forgetting the point.
* `StableMappingClass.Recon.forgetMany_mk_structCurve`: forgetting the last marks.
* `StableMappingClass.Recon.forgetMiddle_pointClass`: forgetting all marks but the point.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold
open ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {X : Type} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X] {k n : ℕ} {o : Manifold.Orientation (𝓡 2) X}
  {g : MetricField X} (hg : IsMetric g) (hgen : Surface.genus X = k)

omit [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X] [CompactSpace X]
  [T2Space X] [ConnectedSpace X] in
/-- Leaving out some of the marks before the last keeps them distinct. -/
theorem injective_snoc_comp {a b : ℕ} {m : Fin a → X} {x : X}
    (hm : Injective (Fin.snoc m x : Fin (a + 1) → X)) {f : Fin b → Fin a} (hf : Injective f) :
    Injective (Fin.snoc (m ∘ f) x : Fin (b + 1) → X) :=
  Fin.snoc_injective_of_injective (((Fin.snoc_injective_iff (α := X)).1 hm).1.comp hf)
    fun ⟨i, hi⟩ => ((Fin.snoc_injective_iff (α := X)).1 hm).2 ⟨f i, hi⟩

/-- Equal marks give equal classes. -/
theorem mk_structCurve_congr {m m' : Fin n → X} (hm : Injective m) (hm' : Injective m')
    (hst : 3 ≤ 2 * k + n) (h : ∀ i, m i = m' i) :
    StableNodalCurve.Moduli.mk (structCurve o hg hgen m hm hst) =
      StableNodalCurve.Moduli.mk (structCurve o hg hgen m' hm' hst) := by
  obtain rfl : m = m' := funext h
  rfl

/-- Relabelling the marks of a curve of a metric. -/
theorem relabelMap_mk_structCurve {m : Fin n → X} (hm : Injective m) (hst : 3 ≤ 2 * k + n)
    (σ : Equiv.Perm (Fin n)) :
    relabelMap k σ (StableNodalCurve.Moduli.mk (structCurve o hg hgen m hm hst)) =
      StableNodalCurve.Moduli.mk
        (structCurve o hg hgen (m ∘ σ.symm) (hm.comp σ.symm.injective) hst) := by
  obtain ⟨D, hD, hP⟩ := exists_presented_relabelMap (isPresented_structCurve o hg hgen hm hst) σ
  rw [hD]
  exact hP.mk_eq (isPresented_structCurve o hg hgen (hm.comp σ.symm.injective) hst) rfl
    fun _ => rfl

variable {M : ModuliIntersectionData.{1}} (e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n)
  (hr : ∀ (g n : ℕ) (σ : Equiv.Perm (Fin n)) (x : M.space g n),
    e g n (M.relabel σ x) = relabelMap g σ (e g n x))
  (hf : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (x : M.space g (n + 1)),
    e g n (M.forget h x) = forgetClass h (e g (n + 1) x))

include hf in
/-- **Forgetting the moving point** gives the curve of the marks, also at a mark. -/
theorem forget_pointClass {m : Fin (n + 1) → X} (hm : Injective m) (hst : 3 ≤ 2 * k + (n + 1))
    (pt : StableNodalCurve.Moduli 0 3) (x : X) (h : 2 < 2 * k + (n + 1)) :
    M.forget h ((e k (n + 2)).symm (pointClass o hg hgen hm hst pt x)) =
      (e k (n + 1)).symm (StableNodalCurve.Moduli.mk (structCurve o hg hgen m hm hst)) := by
  refine (e k (n + 1)).injective ?_
  rw [hf, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, forgetClass_pointClass]

include hf in
/-- Forgetting the last mark. -/
theorem forget_mk_structCurve {m : Fin (n + 1) → X} (hm : Injective m)
    (hst : 3 ≤ 2 * k + (n + 1)) (h : 2 < 2 * k + n) :
    M.forget h ((e k (n + 1)).symm (StableNodalCurve.Moduli.mk
        (structCurve o hg hgen m hm hst))) =
      (e k n).symm (StableNodalCurve.Moduli.mk (structCurve o hg hgen (m ∘ Fin.castSucc)
        (hm.comp (Fin.castSucc_injective n)) (by omega))) := by
  refine (e k n).injective ?_
  rw [hf, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply,
    forgetClass_mk_structCurve hg hgen hm hst h]

include hf in
/-- **Forgetting the last marks** keeps the first ones. -/
theorem forgetMany_mk_structCurve (h : 2 < 2 * k + n) :
    ∀ (j : ℕ) {m : Fin (n + j) → X} (hm : Injective m) (hst : 3 ≤ 2 * k + (n + j)),
      M.forgetMany h j ((e k (n + j)).symm (StableNodalCurve.Moduli.mk
          (structCurve o hg hgen m hm hst))) =
        (e k n).symm (StableNodalCurve.Moduli.mk (structCurve o hg hgen (m ∘ Fin.castAdd j)
          (hm.comp (Fin.castAdd_injective n j)) (by omega)))
  | 0, m, hm, hst => rfl
  | j + 1, m, hm, hst =>
    (congrArg (M.forgetMany h j)
      (forget_mk_structCurve hg hgen e hf (n := n + j) hm hst (by omega))).trans
      ((forgetMany_mk_structCurve h j (hm.comp (Fin.castSucc_injective _)) (by omega)).trans
        (congrArg _ (mk_structCurve_congr hg hgen _ _ _ fun _ => rfl)))

include hr hf in
/-- Forgetting the mark before the last. -/
theorem forgetPenultimate_mk_structCurve {m : Fin (n + 1) → X} {x : X}
    (hm : Injective (Fin.snoc m x : Fin (n + 2) → X)) (hst : 3 ≤ 2 * k + (n + 2))
    (h : 2 < 2 * k + (n + 1)) :
    forgetPenultimate M h ((e k (n + 2)).symm (StableNodalCurve.Moduli.mk
        (structCurve o hg hgen (Fin.snoc m x) hm hst))) =
      (e k (n + 1)).symm (StableNodalCurve.Moduli.mk (structCurve o hg hgen
        (Fin.snoc (m ∘ Fin.castSucc) x)
        (injective_snoc_comp hm (Fin.castSucc_injective n))
        (by omega))) := by
  set σ : Equiv.Perm (Fin (n + 2)) := Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))
  have key : M.relabel (g := k) σ ((e k (n + 2)).symm (StableNodalCurve.Moduli.mk
      (structCurve o hg hgen (Fin.snoc m x) hm hst))) =
      (e k (n + 2)).symm (StableNodalCurve.Moduli.mk (structCurve o hg hgen
        ((Fin.snoc m x : Fin (n + 2) → X) ∘ σ.symm) (hm.comp σ.symm.injective) hst)) := by
    refine (e k (n + 2)).injective ?_
    rw [hr, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply,
      relabelMap_mk_structCurve hg hgen hm hst σ]
  show M.forget h (M.relabel (g := k) σ _) = _
  rw [key, forget_mk_structCurve hg hgen e hf _ hst h]
  refine congrArg _ (mk_structCurve_congr hg hgen _ _ _ fun i => ?_)
  show (Fin.snoc m x : Fin (n + 2) → X) (σ.symm i.castSucc) = _
  rw [Equiv.symm_swap]
  induction i using Fin.lastCases with
  | last => rw [Equiv.swap_apply_left, Fin.snoc_last, Fin.snoc_last]
  | cast i =>
    rw [Equiv.swap_apply_of_ne_of_ne ((Fin.castSucc_injective _).ne (Fin.castSucc_lt_last i).ne)
      (Fin.castSucc_lt_last _).ne, Fin.snoc_castSucc, Fin.snoc_castSucc, comp_apply]

include hr hf in
/-- Forgetting all marks before the last but the first `n`. -/
theorem forgetMiddle_mk_structCurve (h : 2 < 2 * k + n) :
    ∀ (j : ℕ) {m : Fin (n + j) → X} {x : X} (hm : Injective (Fin.snoc m x : Fin (n + j + 1) → X))
      (hst : 3 ≤ 2 * k + (n + j + 1)),
      forgetMiddle M h j ((e k (n + j + 1)).symm (StableNodalCurve.Moduli.mk
          (structCurve o hg hgen (Fin.snoc m x) hm hst))) =
        (e k (n + 1)).symm (StableNodalCurve.Moduli.mk (structCurve o hg hgen
          (Fin.snoc (m ∘ Fin.castAdd j) x)
          (injective_snoc_comp hm (Fin.castAdd_injective n j))
          (by omega)))
  | 0, m, x, hm, hst => rfl
  | j + 1, m, x, hm, hst =>
    (congrArg (forgetMiddle M h j)
      (forgetPenultimate_mk_structCurve hg hgen e hr hf (n := n + j) hm hst (by omega))).trans
      ((forgetMiddle_mk_structCurve h j (injective_snoc_comp hm (Fin.castSucc_injective _))
        (by omega)).trans (congrArg _ (mk_structCurve_congr hg hgen _ _ _ fun _ => rfl)))

include hr hf in
/-- **Forgetting all marks but the moving point gives the curve of the point alone**, also where
the point meets a mark. -/
theorem forgetMiddle_pointClass (h : 2 < 2 * k + 0) {j : ℕ} {m : Fin (0 + j + 1) → X}
    (hm : Injective m) (hst : 3 ≤ 2 * k + (0 + j + 1)) (pt : StableNodalCurve.Moduli 0 3)
    (x : X) :
    forgetMiddle M h (j + 1) ((e k (0 + (j + 1) + 1)).symm (pointClass o hg hgen hm hst pt x)) =
      (e k 1).symm (StableNodalCurve.Moduli.mk (structCurve o hg hgen (fun _ : Fin (0 + 1) => x)
        (fun a b _ => Fin.ext (by omega)) (by omega))) := by
  have hc : ∀ x₀, ContinuousOn (fun w : X × Plane => metricInChart g x₀ w.2)
      (univ ×ˢ (extChartAt (𝓡 2) x₀).target) := fun x₀ =>
    ContinuousOn.comp (g := fun w : ℝ × Plane => metricInChart g x₀ w.2)
      (f := fun w : X × Plane => ((0 : ℝ), w.2)) (hg.contDiffOn x₀).continuousOn
      (continuous_const.prodMk continuous_snd).continuousOn fun w hw => ⟨trivial, hw.2⟩
  have := t2Space k (0 + 1)
  have := (e k (0 + 1)).symm.t2Space
  have hd : Dense (range m)ᶜ := by
    have hd := (dense_compl_of_finite (X := IsothermalSurface o hg)
      ((finite_range m).image (toIsothermal o hg))).preimage (toIsothermal o hg).isOpenMap
    rwa [preimage_compl, preimage_image_eq _ (toIsothermal o hg).injective] at hd
  have h1 : Continuous fun y : X => forgetMiddle M h (j + 1)
      ((e k (0 + (j + 1) + 1)).symm (pointClass o hg hgen hm hst pt y)) :=
    (forgetMiddle M h (j + 1)).continuous.comp ((e k (0 + (j + 1) + 1)).symm.continuous.comp
      (continuous_pointClass o (g := fun _ : X => g) hc (fun _ => hg) hgen (m := fun _ : X => m)
        continuous_const (fun _ => hm) hst pt continuous_id))
  have hone : ∀ y : X, Injective fun _ : Fin (0 + 1) => y := fun _ a b _ => Fin.ext (by omega)
  have hst1 : 3 ≤ 2 * k + (0 + 1) := by omega
  have h2 : Continuous fun y : X => (e k (0 + 1)).symm (StableNodalCurve.Moduli.mk
      (structCurve o hg hgen (fun _ : Fin (0 + 1) => y) (hone y) hst1)) :=
    (e k (0 + 1)).symm.continuous.comp (continuous_mk_structCurve o (g := fun _ : X => g) hc
      (fun _ => hg) hgen (m := fun (y : X) (_ : Fin (0 + 1)) => y)
      (continuous_pi fun _ => continuous_id) hone hst1)
  refine congrFun (Continuous.ext_on hd h1 h2 fun y hy => ?_) x
  show forgetMiddle M h (j + 1)
    ((e k (0 + (j + 1) + 1)).symm (pointClass o hg hgen hm hst pt y)) = _
  rw [pointClass_of_notMem hy]
  refine (forgetMiddle_mk_structCurve hg hgen e hr hf h (j + 1)
    (Fin.snoc_injective_of_injective hm hy) (by omega)).trans ?_
  refine congrArg _ (mk_structCurve_congr hg hgen _ _ _ fun i => ?_)
  rw [Fin.fin_one_eq_zero i]
  exact Fin.snoc_last (α := fun _ => X) y _

end StableMappingClass.Recon
