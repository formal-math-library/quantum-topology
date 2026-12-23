/-
A kappa solution that is not of positive curvature is a cylinder or RP³ minus a point.
-/
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.CylinderQuotient
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.LocalPotential
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Precompactness
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.RoundFactor
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SplitCone
import Canon.Lemmas.Riemannian.Surgery.StrongMaximum.Sectional

/-!
# Kappa solutions that are not of positive curvature

A plane of zero curvature at the time zero gives the Ricci tensor a null vector there.  On the
universal cover such a solution has a parallel potential, so it is a shrinking round
surface times a line; conformally that is a flat cone, developed from punctured space.  So the
time zero slice is an orientable quotient of the round cylinder, and not a compact one, which
would be collapsed.

* `Riemannian.KappaSolutions.IsKappaSolution.exists_cylinderMap_of_scal`: a split slice of
  constant scalar curvature with compact levels is developed from the cylinder.
* `Riemannian.KappaSolutions.IsKappaSolution.exists_cylinderMap_of_ricciTensor_null`: the
  classification.
* `Riemannian.KappaSolutions.hasCylinderRigidity`: solutions not of positive curvature.
-/

open Bundle Set Filter Function
open scoped Manifold ContDiff Topology RealInnerProductSpace
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.KappaSolutions

open Coord (Space)

/-- **The cylinder over a split slice.** A complete metric of non-negative curvature and constant
scalar curvature `Q` on a three-manifold with a potential of compact zero level is developed from
the round cylinder. -/
theorem exists_cylinderMap_of_scal {N : Type*} [TopologicalSpace N] [T2Space N] [ConnectedSpace N]
    [ChartedSpace (Space 3) N] [IsManifold (𝓡 3) ∞ N]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : N => TangentSpace (𝓡 3) x)}
    (hg : IsComplete g) (hK : HasNonnegSectionalCurvature g) {φ : N → ℝ}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ) (hu : HasUnitGradient g φ)
    (hh : ∀ e ∈ atlas (Space 3) N, ∀ y ∈ e.target, ∀ u v,
      fderiv ℝ (fderiv ℝ (φ ∘ e.symm)) y u v =
        fderiv ℝ (φ ∘ e.symm) y (christoffel (chartMetric g.inner e) y u v))
    {Q : ℝ} (hQ : 0 < Q) (hR : ∀ x, Global.scal g x = Q) (hc : IsCompact {x | φ x = 0}) :
    ∃ D : Space 3 → N, Surgery.IsCylinderMap g Q D ∧ D '' {0}ᶜ = univ := by
  obtain ⟨m, hmt, hd⟩ := exists_metricSpace g
  let _ : MetricSpace N := m.replaceTopology hmt.symm
  have : ProperSpace N := properSpace_of_isComplete g hg hd
  obtain ⟨P, hP0, -, hsq, -⟩ :=
    hu.exists_splitting hφ hd (hK.isNonnegCurved hg hd)
  set k : ℝ := √(Q / 2)
  have hk : 0 < k := Real.sqrt_pos.2 (by linarith)
  have hk2 : 2 * k ^ 2 = Q := by
    rw [Real.sq_sqrt (by linarith)]
    ring
  obtain ⟨g', hg', hC⟩ := exists_isFlatCone hφ (fun e he y hy => ⟨hh e he y hy, hu e he y hy⟩) hk
    fun x => (hR x).trans hk2.symm
  have hproper : ∀ s ∈ Ioi (0 : ℝ), ∀ t ∈ Ioi (0 : ℝ),
      IsCompact ((fun x => Real.exp (2 * (k * φ x)) / 2) ⁻¹' Icc s t) := by
    intro s hs t ht
    obtain ⟨o⟩ : Nonempty N := inferInstance
    obtain ⟨C, hC'⟩ := hc.isBounded.subset_closedBall (P o)
    set α := Real.log (2 * s) / (2 * k)
    set β := Real.log (2 * t) / (2 * k)
    set L := max (|α|) (|β|) + |φ o|
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_Icc.preimage (by have := hφ.continuous; fun_prop)) ?_
    refine (Metric.isBounded_closedBall (x := o) (r := L + |C|)).subset fun x hx => ?_
    obtain ⟨h1, h2⟩ := hx
    have h1' : α ≤ φ x := by
      simp only [α]
      rw [div_le_iff₀ (by positivity), Real.log_le_iff_le_exp (by linarith [hs.out]),
        show φ x * (2 * k) = 2 * (k * φ x) by ring]
      linarith
    have h2' : φ x ≤ β := by
      simp only [β]
      rw [le_div_iff₀ (by positivity), Real.le_log_iff_exp_le (by linarith [ht.out]),
        show φ x * (2 * k) = 2 * (k * φ x) by ring]
      linarith
    have h3 : |φ x - φ o| ≤ L := (abs_sub _ _).trans (add_le_add (abs_le.2
      ⟨by linarith [neg_abs_le α, le_max_left (|α|) (|β|)],
        by linarith [le_abs_self β, le_max_right (|α|) (|β|)]⟩) le_rfl)
    have h4 : dist (P x) (P o) ≤ |C| := (hC' (hP0 x)).trans (le_abs_self C)
    rw [Metric.mem_closedBall]
    refine le_of_pow_le_pow_left₀ two_ne_zero
      (add_nonneg ((abs_nonneg _).trans h3) (abs_nonneg C)) ?_
    rw [hsq x o]
    nlinarith [abs_mul_abs_self (φ x - φ o), abs_nonneg (φ x - φ o), abs_nonneg C,
      dist_nonneg (x := P x) (y := P o), (abs_nonneg (φ x - φ o)).trans h3]
  obtain ⟨D, hD, hsurj⟩ := hC.exists_developing le_rfl isOpen_Ioi ordConnected_Ioi Subset.rfl
    (fun x => by simp only [mem_Ioi]; positivity) hproper
  have hS : FlatCone.shell 3 (Ioi 0) = {0}ᶜ := by
    ext x
    simp [FlatCone.shell, sq_pos_iff]
  rw [hS] at hsurj hD
  refine ⟨D, ⟨hQ, fun x hx => (hD x hx).self_of_nhds.1, fun x hx => ?_⟩, hsurj⟩
  obtain ⟨-, hf, hiso⟩ := (hD x hx).self_of_nhds
  have he : Real.exp (2 * (k * φ (D x))) = ‖x‖ ^ 2 := by linarith
  ext u v
  show Q * g.inner (D x) (mfderiv (𝓡 3) (𝓡 3) D x u) (mfderiv (𝓡 3) (𝓡 3) D x v) = _
  have h := hiso u v
  rw [hg', he] at h
  rw [Surgery.cylinder_apply, ← h, ← hk2]
  field_simp [norm_ne_zero_iff.2 hx]

variable {H : Type} [TopologicalSpace H] [T2Space H] [ConnectedSpace H]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H] [IsManifold (𝓡 3) ∞ H] [MeasurableSpace H]
  [BorelSpace H] {κ : ℝ}
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : H => TangentSpace (𝓡 3) x)}

/-- **Kappa solutions with a null vector.** An orientable three-dimensional kappa solution whose
Ricci tensor has a null vector at the time zero is there a round cylinder or its antipodal
quotient. -/
theorem IsKappaSolution.exists_cylinderMap_of_ricciTensor_null (h : IsKappaSolution κ g)
    (ho : Manifold.IsOrientableB (𝓡 3) H) {z : H} {w : TangentSpace (𝓡 3) z} (hw : w ≠ 0)
    (hwnull : ricciTensor (g 0) z w w = 0) :
    ∃ (Q : ℝ) (ρ : EuclideanSpace ℝ (Fin 3) → H), Surgery.IsCylinderMap (g 0) Q ρ ∧
      ρ '' {0}ᶜ = univ ∧
      (InjOn ρ {0}ᶜ ∨ ∃ c > (0 : ℝ), ∀ x ≠ 0, ∀ y ≠ 0,
        ρ x = ρ y ↔ y = x ∨ y = -((c / ‖x‖ ^ 2) • x)) := by
  obtain ⟨N, _, _, _, _, _, _, _, gN, p, φ, hs, hpull, hN, hp⟩ :=
    h.exists_cover_potential hw hwnull
  obtain ⟨R, hR, hRd⟩ := hN.exists_round_scal hp
  obtain ⟨D, hD, hsurj⟩ := exists_cylinderMap_of_scal (hN.isComplete 0 le_rfl)
    (hN.nonneg 0 le_rfl) hp.smooth (hp.unit 0 le_rfl) (hp.hess 0 le_rfl) (hR 0 le_rfl).1
    (hR 0 le_rfl).2 (hN.isCompact_level hp 0)
  have hpd := (hpull 0).isLocalDiffeomorph
  have hρ : Surgery.IsCylinderMap (g 0) (R 0) (p ∘ D) :=
    { scale_pos := hD.scale_pos
      contMDiffAt := fun x hx => hpd.contMDiff.contMDiffAt.comp x (hD.contMDiffAt x hx)
      pullback_eq := fun x hx => by
        ext u v
        show R 0 * (g 0).inner (p (D x)) (mfderiv (𝓡 3) (𝓡 3) (p ∘ D) x u)
          (mfderiv (𝓡 3) (𝓡 3) (p ∘ D) x v) = _
        rw [mfderiv_comp x ((hpd (D x)).mdifferentiableAt (by simp))
          ((hD.contMDiffAt x hx).mdifferentiableAt (by simp))]
        rw [Surgery.cylinder_apply, ← hD.inner_eq hx u v, (hpull 0).inner_eq]
        rfl }
  have hρs : (p ∘ D) '' {0}ᶜ = univ := by
    rw [image_comp, hsurj, image_univ, hs.range_eq]
  refine ⟨R 0, p ∘ D, hρ, hρs, ?_⟩
  rcases hρ.injOn_or_antipodal_or_periodic ho with hi | ha | ⟨c, hc, hsub⟩
  · exact .inl hi
  · exact .inr ha
  exfalso
  have hA : IsCompact {x : Space 3 | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ c} :=
    Metric.isCompact_of_isClosed_isBounded ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
      (Metric.isBounded_closedBall.subset fun x hx => mem_closedBall_zero_iff.2 hx.2)
  have hne : ∀ x ∈ {x : Space 3 | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ c}, x ≠ 0 := fun x hx h0 => by
    rw [h0, mem_ofPred_eq, norm_zero] at hx
    linarith [hx.1]
  have : CompactSpace H := ⟨by
    rw [← univ_subset_iff.1 (hρs ▸ hsub)]
    exact hA.image_of_continuousOn fun x hx =>
      (hρ.contMDiffAt x (hne x hx)).continuousAt.continuousWithinAt⟩
  refine h.false_of_scal_eq (R := R) (fun t ht => ⟨(hR t ht).1, fun x => ?_⟩) hRd
  obtain ⟨y, rfl⟩ := hs x
  rw [← (hpull t).scal_eq y, (hR t ht).2]

/-- **Cylinder rigidity.** An orientable three-dimensional kappa solution that is not of positive
curvature is at the time zero a round cylinder or its antipodal quotient. -/
theorem hasCylinderRigidity (κ : ℝ) : HasCylinderRigidity κ := by
  intro H _ _ _ _ _ _ _ g h ho hpos
  simp only [HasPositiveSectionalCurvature, not_forall, not_lt] at hpos
  obtain ⟨x, u, v, huv, hzero⟩ := hpos
  obtain ⟨w, hw, hnull⟩ := h.flow.exists_ricciTensor_null_of_sectional (fun t ht => h.nonneg t ht)
    self_mem_Iic (show (-1 : ℝ) ∈ Iic 0 by simp) (by norm_num) huv hzero self_mem_Iic le_rfl x
  exact h.exists_cylinderMap_of_ricciTensor_null ho hw hnull

end Riemannian.KappaSolutions
