/-
Monopoles have representatives on the slice, whose limits are monopoles on the slice.
-/
import Canon.Lemmas.Manifold.SpincFour.CurvatureForm
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.PerturbationBound
import Canon.Lemmas.SeibergWitten.Four.Compactness.Perturbation
import Canon.Lemmas.SeibergWitten.Four.Compactness.Slice
import Canon.Lemmas.SeibergWitten.Four.Compactness.Subsequence
import Canon.Lemmas.SeibergWitten.Four.Gauge.Invariance
import Canon.Lemmas.SeibergWitten.Four.Gauge.Transform
import Canon.Lemmas.SeibergWitten.Four.GaugeRelation

/-!
# Representatives of monopoles on the slice

Around a connection `A` every configuration is gauge equivalent to one `(A + a, φ)` with
`d*a = 0` and bounded harmonic part of `a`.  Monopoles of this kind for perturbations converging
in the smooth topology have a subsequence converging in every order to a monopole of this kind
for the limit.

## Main results

* `Manifold.SpincStructureFour.DeterminantConnection.exists_slice_representative`: the gauge.
* `Manifold.SpincStructureFour.DeterminantConnection.exists_subseq_tendsto_slicePoint_of_isMonopole`:
  the subsequence and its limit.
* `Manifold.SpincStructureFour.DeterminantConnection.exists_subseq_gauge_tendsto_slicePoint`:
  compactness up to gauge.
-/

open Module Set Filter MeasureTheory UniformSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace SpectralFlow.SolvableOperator

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {T : End ℝ V}
  (hT : SolvableOperator T) {α : Type*} {l : Filter α} [l.NeBot] {p : α → V} {q : V}

/-- Semilinear equations are closed under convergence in the orders of the scale. -/
theorem apply_add_eq_zero_of_tendsto_embed {m : ℕ} {B : V →ₗ[ℝ] V →ₗ[ℝ] V}
    (hB : hT.IsScaleBounded₂ m m m B) {σ : α → V} {σ₀ : V}
    (hp : ∀ k, Tendsto (fun n => hT.embed k (p n)) l (𝓝 (hT.embed k q)))
    (hσ : Tendsto (fun n => hT.embed m (σ n)) l (𝓝 (hT.embed m σ₀)))
    (hzero : ∀ n, T (p n) + B (p n) (p n) + σ n = 0) : T q + B q q + σ₀ = 0 := by
  have h1 := ((scaleMap (hT.isScaleBounded_self m)).continuous.tendsto _).comp (hp (m + 1))
  have h2 := ((scaleMap₂ hB).continuous₂.tendsto _).comp ((hp m).prodMk_nhds (hp m))
  simp only [Function.comp_def, Function.uncurry_apply_pair, scaleMap_embed,
    scaleMap₂_embed] at h1 h2
  refine hT.embed_injective m (Eq.trans ?_ (map_zero _).symm)
  refine tendsto_nhds_unique (l := l) (f := fun n => hT.embed m (T (p n) + B (p n) (p n) + σ n))
    ?_ ?_
  · simpa only [map_add] using (h1.add h2).add hσ
  · simp only [hzero, map_zero]
    exact tendsto_const_nhds

/-- The fixed points of a bounded map are closed under convergence in the scale. -/
theorem apply_eq_of_tendsto_embed {m : ℕ} {P : V →ₗ[ℝ] V} (hP : hT.IsScaleBounded m m P)
    (hp : Tendsto (fun n => hT.embed m (p n)) l (𝓝 (hT.embed m q))) (hfix : ∀ n, P (p n) = p n) :
    P q = q := by
  have h := ((scaleMap hP).continuous.tendsto _).comp hp
  simp only [Function.comp_def, scaleMap_embed, hfix] at h
  exact hT.embed_injective m (tendsto_nhds_unique h hp)

omit [l.NeBot] in
/-- Inner products are continuous for convergence in order zero. -/
theorem tendsto_inner_of_embed (hp : Tendsto (fun n => hT.embed 0 (p n)) l (𝓝 (hT.embed 0 q)))
    (v : V) : Tendsto (fun n => ⟪v, p n⟫) l (𝓝 ⟪v, q⟫) := by
  have h := ((continuous_const (y := hT.embed 0 v)).inner (𝕜 := ℝ) continuous_id).tendsto
    (hT.embed 0 q) |>.comp hp
  simpa only [Function.comp_def, id_eq, embed_zero, Completion.inner_coe] using h

end SpectralFlow.SolvableOperator

namespace Manifold.SpincStructureFour.DeterminantConnection

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  [CompactSpace M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} (A : DeterminantConnection S)

/-- **Coulomb gauge around a connection.**  Every configuration is gauge equivalent to `(A + a, φ)`
with `d*a = 0` and the harmonic part of `a` bounded by one constant. -/
theorem exists_slice_representative :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ c : Configuration S,
      ∃ (a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) (ha : IsSmoothForm (𝓡 4) a)
        (φ : S.plusSections), Configuration.GaugeEquivalent c ⟨A.addForm a ha, φ⟩ ∧
        codifferentialOne g o a = 0 ∧
        ∀ h ∈ harmonicForms g o 1,
          |formInner g o a h| ≤ R * Real.sqrt (formInner g o h h) := by
  obtain ⟨R, hR⟩ := exists_angularForm_coulomb_bounded g o
    (r := 4 * Real.pi) (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  refine ⟨max R 0, le_max_right _ _, fun c => ?_⟩
  obtain ⟨a, ha, hA⟩ := A.exists_eq_addForm c.connection
  obtain ⟨F, hF, hF1, hco, hb⟩ := hR a ha
  have ha' : IsSmoothForm (𝓡 4) (a + (4 * Real.pi) • angularForm (𝓡 4) F) :=
    ha.add ((CircleLattice.smooth_closed_angularForm hF hF1).1.const_smul _)
  refine ⟨_, ha', (c.gaugeTransform F hF hF1).spinor,
    (c.gaugeEquivalent_gaugeTransform F hF hF1).trans
      (Configuration.Agree.gaugeEquivalent ⟨rfl, fun i x hx => ?_⟩), ?_,
    fun h hh => (hb h hh).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))⟩
  · rw [Configuration.gaugeTransform_form_apply, hA i x hx, addForm_form, addForm_form,
      Pi.add_apply, Pi.smul_apply, add_assoc]
  · funext x
    show codiff g o 0 _ x ![] = 0
    rw [hco]
    rfl

omit [T2Space M] in
/-- Monopoles for convergent perturbations have bounded spinors. -/
theorem exists_forall_norm_sq_le_of_tendsto {c : ℕ → Configuration S}
    {η : ℕ → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    {η₀ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ n, IsSmoothForm (𝓡 4) (η n)) (hη₀ : IsSmoothForm (𝓡 4) η₀)
    (hlim : Tendsto η atTop (@nhds _ (smoothFormTopology (𝓡 4) M ℝ 2) η₀))
    (hmon : ∀ n, (c n).IsMonopole (η n)) :
    ∃ B, ∀ n x, ∑ i, ‖(c n).spinor.1 x i‖ ^ 2 ≤ B := by
  obtain ⟨B, -, hB⟩ := exists_forall_isMonopole_norm_sq_le S
  obtain ⟨K, -, hK⟩ := exists_forall_abs_apply_le_of_tendsto S hη hη₀ hlim
  exact ⟨B + 16 * K, fun n x => hB _ _ (hmon n) K (hK n) x⟩

/-- The constants of converging perturbations converge in every order. -/
theorem tendsto_embed_curvature_sub
    {η : ℕ → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    {η₀ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ n, IsSmoothForm (𝓡 4) (η n)) (hsd : ∀ n, IsSelfDual g o (η n))
    (hη₀ : IsSmoothForm (𝓡 4) η₀) (hsd₀ : IsSelfDual g o η₀)
    (hlim : Tendsto η atTop (@nhds _ (smoothFormTopology (𝓡 4) M ℝ 2) η₀)) (m : ℕ) :
    Tendsto (fun n => A.solvable_sliceOperator.embed m (S.sliceValue 0
        (A.isSmoothForm_curvature.selfDualPart.sub (hη n))
          (A.isSelfDual_selfDualPart_curvature_sub (hsd n))))
      atTop (𝓝 (A.solvable_sliceOperator.embed m (S.sliceValue 0
        (A.isSmoothForm_curvature.selfDualPart.sub hη₀)
          (A.isSelfDual_selfDualPart_curvature_sub hsd₀)))) := by
  have e : ∀ {β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
      (hβ : IsSmoothForm (𝓡 4) β) (hβsd : IsSelfDual g o β),
      S.sliceValue 0 (A.isSmoothForm_curvature.selfDualPart.sub hβ)
          (A.isSelfDual_selfDualPart_curvature_sub hβsd) =
        S.sliceValue 0 (A.isSmoothForm_curvature.selfDualPart (g := g) (o := o))
          (isSelfDual_selfDualPart _) - S.sliceValue 0 hβ hβsd := fun {β} hβ hβsd =>
    Subtype.ext <| funext fun x => by
      show (((0, 0), (0, ((selfDualPart g o A.curvature - β) x.base, 0))) : S.SliceFibre x) =
        ((0, 0), (0, (selfDualPart g o A.curvature x.base, 0))) - ((0, 0), (0, (β x.base, 0)))
      simp
  have e' := fun {β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
      (hβ : IsSmoothForm (𝓡 4) β) (hβsd : IsSelfDual g o β) =>
    (congrArg (A.solvable_sliceOperator.embed m) (e hβ hβsd)).trans (map_sub _ _ _)
  rw [e' hη₀ hsd₀]
  exact (tendsto_const_nhds.sub (A.tendsto_embed_sliceValue hη hsd hη₀ hsd₀ hlim m)).congr
    fun n => (e' (hη n) (hsd n)).symm

/-- The constants of converging perturbations are bounded in every order. -/
theorem exists_norm_curvature_sub_le
    {η : ℕ → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    {η₀ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ n, IsSmoothForm (𝓡 4) (η n)) (hsd : ∀ n, IsSelfDual g o (η n))
    (hη₀ : IsSmoothForm (𝓡 4) η₀) (hsd₀ : IsSelfDual g o η₀)
    (hlim : Tendsto η atTop (@nhds _ (smoothFormTopology (𝓡 4) M ℝ 2) η₀)) (m : ℕ) :
    ∃ C, ∀ n, ‖(A.solvable_sliceOperator.shiftEquiv ^ m) (S.sliceValue 0
      (A.isSmoothForm_curvature.selfDualPart.sub (hη n))
      (A.isSelfDual_selfDualPart_curvature_sub (hsd n)))‖ ≤ C := by
  obtain ⟨C, hC⟩ := (A.tendsto_embed_curvature_sub hη hsd hη₀ hsd₀ hlim m).norm.bddAbove_range
  exact ⟨C, fun n =>
    (A.solvable_sliceOperator.norm_embed m _).ge.trans (hC (Set.mem_range_self n))⟩

/-- Monopoles with `d*a = 0` solve the equation on the slice. -/
theorem sliceEquation_of_isMonopole {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡 4) a) {φ : S.plusSections} (hco : codifferentialOne g o a = 0)
    {η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 4) η)
    (hsd : IsSelfDual g o η) (hmon : (⟨A.addForm a ha, φ⟩ : Configuration S).IsMonopole η) :
    A.sliceOperator (S.slicePoint φ ha) + A.sliceQuad (S.slicePoint φ ha) (S.slicePoint φ ha) +
      S.sliceValue 0 (A.isSmoothForm_curvature.selfDualPart.sub hη)
        (A.isSelfDual_selfDualPart_curvature_sub hsd) = 0 :=
  have h := (A.isMonopole_addForm_iff ha φ hsd).1 hmon
  (A.sliceEquation_eq_zero_iff (A.isSmoothForm_curvature.selfDualPart.sub hη)
    (A.isSelfDual_selfDualPart_curvature_sub hsd) φ ha).2 ⟨h.1, h.2, hco⟩

/-- A limit in every order of monopoles with `d*a = 0` and bounded harmonic part is one. -/
theorem isMonopole_of_tendsto_embed_slicePoint
    {a : ℕ → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    (ha : ∀ n, IsSmoothForm (𝓡 4) (a n)) {φ : ℕ → S.plusSections} {R : ℝ}
    (haR : ∀ n, ∀ h ∈ harmonicForms g o 1,
      |formInner g o (a n) h| ≤ R * Real.sqrt (formInner g o h h))
    {ξ : ℕ → S.sliceCharts.sections} {η₀ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη₀ : IsSmoothForm (𝓡 4) η₀) (hsd₀ : IsSelfDual g o η₀)
    (hξ : Tendsto (fun n => A.solvable_sliceOperator.embed 4 (ξ n)) atTop
      (𝓝 (A.solvable_sliceOperator.embed 4 (S.sliceValue 0
        (A.isSmoothForm_curvature.selfDualPart.sub hη₀)
          (A.isSelfDual_selfDualPart_curvature_sub hsd₀)))))
    (hzero : ∀ n, A.sliceOperator (S.slicePoint (φ n) (ha n)) +
      A.sliceQuad (S.slicePoint (φ n) (ha n)) (S.slicePoint (φ n) (ha n)) + ξ n = 0)
    {q : S.sliceCharts.sections}
    (hq : ∀ m, Tendsto (fun n => A.solvable_sliceOperator.embed m (S.slicePoint (φ n) (ha n)))
      atTop (𝓝 (A.solvable_sliceOperator.embed m q))) :
    q = S.slicePoint (S.sliceSpinor q) (S.isSmoothForm_sliceForm q) ∧
      (⟨A.addForm (S.sliceForm q) (S.isSmoothForm_sliceForm q), S.sliceSpinor q⟩ :
        Configuration S).IsMonopole η₀ ∧
      codifferentialOne g o (S.sliceForm q) = 0 ∧
      ∀ h ∈ harmonicForms g o 1,
        |formInner g o (S.sliceForm q) h| ≤ R * Real.sqrt (formInner g o h h) := by
  have hgrade : S.domainCharts.fstGrading S.codomainCharts q = q :=
    A.solvable_sliceOperator.apply_eq_of_tendsto_embed (A.isScaleBounded_fstGrading 0) (hq 0)
      fun n => fstGrading_slicePoint _ _
  have hqeq := eq_slicePoint_of_fstGrading hgrade
  have hlimzero := A.solvable_sliceOperator.apply_add_eq_zero_of_tendsto_embed
    (A.isScaleBounded₂_sliceQuad 4 le_rfl) hq hξ hzero
  rw [hqeq] at hlimzero
  obtain ⟨h1, h2, h3⟩ :=
    (A.sliceEquation_eq_zero_iff (A.isSmoothForm_curvature.selfDualPart.sub hη₀)
      (A.isSelfDual_selfDualPart_curvature_sub hsd₀) _ _).1 hlimzero
  refine ⟨hqeq, (A.isMonopole_addForm_iff _ _ hsd₀).2 ⟨h1, h2⟩, h3, fun h hh => ?_⟩
  have hc : Tendsto (fun n => formInner g o (a n) h) atTop
      (𝓝 (formInner g o (S.sliceForm q) h)) := by
    have hi := A.solvable_sliceOperator.tendsto_inner_of_embed (hq 0) (S.slicePoint 0 hh.1)
    simp only [inner_slicePoint_zero_left, sliceForm_slicePoint] at hi
    simpa only [formInner_comm (ha _) hh.1, formInner_comm (S.isSmoothForm_sliceForm q) hh.1]
      using hi
  exact le_of_tendsto' hc.abs fun n => haR n h hh

/-- **Compactness on the slice.**  Monopoles `(A + aₙ, φₙ)` with `d*aₙ = 0` and bounded harmonic
part, for perturbations converging in the smooth topology, have a subsequence converging in
every order to a monopole of the same kind for the limit. -/
theorem exists_subseq_tendsto_slicePoint_of_isMonopole
    {a : ℕ → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    (ha : ∀ n, IsSmoothForm (𝓡 4) (a n)) {φ : ℕ → S.plusSections} {R : ℝ} (hR : 0 ≤ R)
    (hco : ∀ n, codifferentialOne g o (a n) = 0)
    (haR : ∀ n, ∀ h ∈ harmonicForms g o 1,
      |formInner g o (a n) h| ≤ R * Real.sqrt (formInner g o h h))
    {η : ℕ → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    {η₀ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ n, IsSmoothForm (𝓡 4) (η n)) (hsd : ∀ n, IsSelfDual g o (η n))
    (hη₀ : IsSmoothForm (𝓡 4) η₀) (hsd₀ : IsSelfDual g o η₀)
    (hlim : Tendsto η atTop (@nhds _ (smoothFormTopology (𝓡 4) M ℝ 2) η₀))
    (hmon : ∀ n, (⟨A.addForm (a n) (ha n), φ n⟩ : Configuration S).IsMonopole (η n)) :
    ∃ (ψ : ℕ → ℕ) (a₀ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ)
      (ha₀ : IsSmoothForm (𝓡 4) a₀) (φ₀ : S.plusSections),
      StrictMono ψ ∧ (⟨A.addForm a₀ ha₀, φ₀⟩ : Configuration S).IsMonopole η₀ ∧
      codifferentialOne g o a₀ = 0 ∧
      (∀ h ∈ harmonicForms g o 1,
        |formInner g o a₀ h| ≤ R * Real.sqrt (formInner g o h h)) ∧
      ∀ m, Tendsto
        (fun n => A.solvable_sliceOperator.embed m (S.slicePoint (φ (ψ n)) (ha (ψ n)))) atTop
        (𝓝 (A.solvable_sliceOperator.embed m (S.slicePoint φ₀ ha₀))) := by
  have hξ := A.tendsto_embed_curvature_sub hη hsd hη₀ hsd₀ hlim
  have hzero := fun n => A.sliceEquation_of_isMonopole (ha n) (hco n) (hη n) (hsd n) (hmon n)
  refine (exists_forall_norm_sq_le_of_tendsto hη hη₀ hlim hmon).elim fun B hφ => ?_
  refine (A.exists_subseq_tendsto_embed_slicePoint ha hR hφ haR
    (fun n => A.isSmoothForm_curvature.selfDualPart.sub (hη n))
    (fun n => A.isSelfDual_selfDualPart_curvature_sub (hsd n))
    (A.exists_norm_curvature_sub_le hη hsd hη₀ hsd₀ hlim) hzero).elim fun ψ h =>
      h.elim fun q h => ?_
  have hq := A.isMonopole_of_tendsto_embed_slicePoint (fun n => ha (ψ n))
    (φ := fun n => φ (ψ n)) (fun n => haR (ψ n)) hη₀ hsd₀ ((hξ 4).comp h.1.tendsto_atTop)
    (fun n => hzero (ψ n)) h.2
  exact ⟨ψ, S.sliceForm q, S.isSmoothForm_sliceForm q, S.sliceSpinor q, h.1, hq.2.1, hq.2.2.1,
    hq.2.2.2, fun m => (congrArg (A.solvable_sliceOperator.embed m) hq.1) ▸ h.2 m⟩

/-- **Compactness up to gauge.**  Monopoles for perturbations converging in the smooth topology
have, after gauge transformations to the slice, a subsequence converging in every order to a
monopole for the limit. -/
theorem exists_subseq_gauge_tendsto_slicePoint {c : ℕ → Configuration S}
    {η : ℕ → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    {η₀ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ n, IsSmoothForm (𝓡 4) (η n)) (hsd : ∀ n, IsSelfDual g o (η n))
    (hη₀ : IsSmoothForm (𝓡 4) η₀) (hsd₀ : IsSelfDual g o η₀)
    (hlim : Tendsto η atTop (@nhds _ (smoothFormTopology (𝓡 4) M ℝ 2) η₀))
    (hmon : ∀ n, (c n).IsMonopole (η n)) :
    ∃ (ψ : ℕ → ℕ) (a : ℕ → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ)
      (ha : ∀ n, IsSmoothForm (𝓡 4) (a n)) (φ : ℕ → S.plusSections)
      (a₀ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) (ha₀ : IsSmoothForm (𝓡 4) a₀)
      (φ₀ : S.plusSections), StrictMono ψ ∧
      (∀ n, Configuration.GaugeEquivalent (c (ψ n)) ⟨A.addForm (a n) (ha n), φ n⟩ ∧
        codifferentialOne g o (a n) = 0) ∧
      (⟨A.addForm a₀ ha₀, φ₀⟩ : Configuration S).IsMonopole η₀ ∧
      codifferentialOne g o a₀ = 0 ∧
      ∀ m, Tendsto (fun n => A.solvable_sliceOperator.embed m (S.slicePoint (φ n) (ha n))) atTop
        (𝓝 (A.solvable_sliceOperator.embed m (S.slicePoint φ₀ ha₀))) := by
  refine A.exists_slice_representative.elim fun R hR => ?_
  choose a ha φ hg hco hb using fun n => hR.2 (c n)
  refine (A.exists_subseq_tendsto_slicePoint_of_isMonopole ha hR.1 hco hb hη hsd hη₀ hsd₀ hlim
    fun n => (hg n).isMonopole (hmon n)).elim fun ψ h => ?_
  obtain ⟨a₀, ha₀, φ₀, hψ, hm, hc, -, ht⟩ := h
  exact ⟨ψ, fun n => a (ψ n), fun n => ha (ψ n), fun n => φ (ψ n), a₀, ha₀, φ₀, hψ,
    fun n => ⟨hg (ψ n), hco (ψ n)⟩, hm, hc, ht⟩

end Manifold.SpincStructureFour.DeterminantConnection
