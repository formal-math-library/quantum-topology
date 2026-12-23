/-
Near a path of the data, paths of other data are joined to paths of one choice of data.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbySpheres.UniformNeighbourhood
import Canon.Lemmas.FloerAnalysis.CONT.JoiningFamily
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.Proofs.NearJoinings
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.MarkedMulti
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.SmoothPaths

/-!
# Changes of the data near a path

Paths near a path of the data `A` may belong to data with other marked points.  They are deformed to
the complex structure near the tuples with a marked point of `A`, where the given path is the
complex structure.  The deformation stays close to the given path and leads to paths of one and the
same choice of data.

## Main results

* `RefinedNotions.SignedNaturality.tendsto_pullbackPath_scaledPath`: the deformed paths stay close.
* `RefinedNotions.SignedNaturality.exists_nhds_joining_data`: the joinings.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport
open FloerAnalysis FloerAnalysis.Scaling FloerAnalysis.SymFamily FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality
open FloerAnalysis.Continuation (IsPathJoining)

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- A number in the unit interval, multiplied by another one and taken from one. -/
theorem one_sub_mul_mem {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    1 - a * b ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (mul_le_one₀ ha.2 hb.1 hb.2), sub_le_self _ (mul_nonneg ha.1 hb.1)⟩

section Joining

variable {D : PointedDiagram} {A : NearlySymmetricData D}
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {χ : SymmetricProductSpace D.Surface D.d → ℝ}

/-- The coefficients at a time depend on the values at that time. -/
theorem coefficients_congr {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {J K : EndomorphismPath 𝓘(ℝ, E) X} {q : ℝ × E}
    (h : J q.1 = K q.1) (x₀ : X) : coefficients J x₀ q = coefficients K x₀ q :=
  congrArg (fun F => coefficients (fun _ => F) x₀ q) h

/-- A path scaled by one is the path itself. -/
theorem scaledPath_eq_self (hJ : A.IsPath J) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {ρ : ℝ → SymmetricProductSpace D.Surface D.d → ℝ} (hρ : ∀ x, ρ s x = 1) :
    scaledPath ρ J s = J s :=
  funext fun x => (congrArg (scaleToI · (modelMap (J s x))) (hρ x)).trans
    (scaleToI_one (ContinuousLinearMap.ext (hJ.1.1 s hs x))
      (A.isUnit_scaling hJ hs x (left_mem_Icc.2 zero_le_one)).1)

/-- The scaled paths are smooth in the factor. -/
theorem contDiffOn_coefficients_scaledPath (hJ : A.IsPath J)
    (hχ : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχ01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ01 : ∀ t, ρ t ∈ Icc (0 : ℝ) 1)
    (x₀ : SymmetricProductSpace D.Surface D.d) :
    ContDiffOn ℝ ∞ (fun b : ℝ × (ℝ × (Fin D.d → ℂ)) =>
        coefficients (scaledPath (fun _ x => 1 - ρ b.1 * χ x) J) x₀ b.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)) := by
  set φ := extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀
  have hχ' : ContDiffOn ℝ ∞ (fun b : ℝ × (ℝ × (Fin D.d → ℂ)) => 1 - ρ b.1 * χ (φ.symm b.2.2))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ φ.target)) := by
    have h : ContDiffOn ℝ ∞ (χ ∘ φ.symm) φ.target :=
      (hχ.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn
    exact contDiffOn_const.sub ((hρ.comp contDiff_fst).contDiffOn.mul
      (h.comp (f := fun b : ℝ × (ℝ × (Fin D.d → ℂ)) => b.2.2) contDiff_snd.snd.contDiffOn
        fun b hb => hb.2.2))
  have key : ∀ b ∈ univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ φ.target),
      IsUnit (coefficients J x₀ b.2 + mulI (Fin D.d → ℂ)) ∧
        IsUnit (1 + (1 - ρ b.1 * χ (φ.symm b.2.2)) • deviation (coefficients J x₀ b.2)) ∧
        coefficients (scaledPath (fun _ x => 1 - ρ b.1 * χ x) J) x₀ b.2 =
          scaleToI (1 - ρ b.1 * χ (φ.symm b.2.2)) (coefficients J x₀ b.2) := by
    rintro ⟨r, s, y⟩ ⟨-, hs, hy⟩
    have hu := A.isUnit_scaling hJ hs (φ.symm y) (one_sub_mul_mem (hρ01 r) (hχ01 (φ.symm y)))
    exact Scaling.coefficients_scaledPath (ρ := fun _ x => 1 - ρ r * χ x) (J := J) x₀ hy hu.1 hu.2
  intro b hb
  obtain ⟨h1, h2, h3⟩ := key b hb
  exact (ContDiffAt.comp_contDiffWithinAt
    (g := fun w : ℝ × ((Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)) => scaleToI w.1 w.2)
    (f := fun b : ℝ × (ℝ × (Fin D.d → ℂ)) =>
      (1 - ρ b.1 * χ (φ.symm b.2.2), coefficients J x₀ b.2)) b (contDiffAt_scaleToI h1 h2)
    ((hχ' b hb).prodMk (((contDiffOn_coefficients hJ.1.2 x₀).comp contDiff_snd.contDiffOn
      (fun b hb => hb.2)) b hb))).congr (fun b hb => (key b hb).2.2) h3

/-- The scaled paths are paths of the data. -/
theorem isPath_scaledPath_sub (hJ : A.IsPath J) (hχ : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, ℝ) ∞ χ)
    (hχ01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    A.IsPath (scaledPath (fun _ x => 1 - b * χ x) J) :=
  isNearlySymmetricPathFor_scaledPath A.diagonal_subset A.metric_mul_I hJ
    (contMDiff_const.sub (contMDiff_const.mul (hχ.comp contMDiff_snd))).contMDiffOn
    fun _ _ x => one_sub_mul_mem hb (hχ01 x)

/-- A path of the data is joined, by paths of the data, to the path scaled towards the complex
structure by `1 - χ`. -/
theorem exists_isPathJoining_scaledPath (hJ : A.IsPath J)
    (hχ : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχ01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1) :
    ∃ K, IsPathJoining K J (K 1) 1 ∧ K 1 = scaledPath (fun _ x => 1 - 1 * χ x) J ∧
      ∀ r, A.IsPath (K r) ∧
        (K r = J ∨ ∃ b ∈ Icc (0 : ℝ) 1, K r = scaledPath (fun _ x => 1 - b * χ x) J) := by
  let ρ : ℝ → ℝ := fun t => Real.smoothTransition ((t + 1) / 2)
  have hρ : ∀ t, ρ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hρ1 : ∀ t, 1 ≤ t → ρ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  classical
  let K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) := fun r =>
    if r ≤ -1 then J else scaledPath (fun _ x => 1 - ρ r * χ x) J
  have hbot : ∀ r ≤ -1, K r = J := fun r hr => if_pos hr
  have htop : ∀ r, ¬ r ≤ -1 → K r = scaledPath (fun _ x => 1 - ρ r * χ x) J := fun r hr => if_neg hr
  have hK : ∀ r, A.IsPath (K r) := fun r => by
    by_cases hr : r ≤ -1
    · exact hbot r hr ▸ hJ
    · exact htop r hr ▸ isPath_scaledPath_sub hJ hχ hχ01 (hρ r)
  have h1 : K 1 = scaledPath (fun _ x => 1 - 1 * χ x) J := by
    rw [htop 1 (by norm_num), hρ1 1 le_rfl]
  refine ⟨K, ⟨fun r => (hK r).1, hbot, fun r hr => ?_, fun x₀ => ?_⟩, h1, fun r => ⟨hK r, ?_⟩⟩
  · rw [h1, htop r (by linarith), hρ1 r hr]
  · have hs : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, K r s = scaledPath (fun _ x => 1 - ρ r * χ x) J s := by
      intro r s hs
      by_cases hr : r ≤ -1
      · have h0 : ρ r = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        rw [hbot r hr, scaledPath_eq_self hJ hs fun x => by rw [h0, zero_mul, sub_zero]]
      · rw [htop r hr]
    have h' : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff.comp (by fun_prop)
    exact (contDiffOn_coefficients_scaledPath hJ hχ hχ01 h' hρ x₀).congr fun b hb =>
      coefficients_congr (hs b.1 b.2.1 hb.2.1) x₀
  · by_cases hr : r ≤ -1
    · exact .inl (hbot r hr)
    · exact .inr ⟨ρ r, hρ r, htop r hr⟩

end Joining

section Limit

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}

/-- A scaled path, pulled back to another surface. -/
theorem endAt_pullbackPath_scaledPath
    (Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
    {ρ : ℝ → SymmetricProductSpace S' d → ℝ} {s : ℝ} {x : SymmetricProductSpace S d}
    (hJ : endAt J s (Φ x) * endAt J s (Φ x) = -1)
    (hu : IsUnit (modelMap (J s (Φ x)) + mulI (Fin d → ℂ)))
    (hρ : IsUnit (1 + ρ s (Φ x) • deviation (modelMap (J s (Φ x)))))
    (K : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    endAt (pullbackPath Φ (scaledPath ρ J)) s x = blendStructure 1 K K
      (endAt (pullbackPath Φ J) s x + (1 - ρ s (Φ x)) •
        (endAt (pullbackPath Φ (complexStructurePath (SymmetricProductSpace S' d))) s x -
          endAt (pullbackPath Φ J) s x))
      (endAt (pullbackPath Φ J) s x) (endAt (pullbackPath Φ J) s x) := by
  set u := derivUnit Φ x
  have key : endAt (scaledPath ρ J) s (Φ x) = ↑u * blendStructure (1 - ρ s (Φ x)) K K
      (endAt (pullbackPath Φ (complexStructurePath (SymmetricProductSpace S' d))) s x)
      (endAt (pullbackPath Φ J) s x) (endAt (pullbackPath Φ J) s x) * ↑u⁻¹ := by
    refine (scaleToI_eq_blendStructure (E := Fin d → ℂ) (J := modelMap (J s (Φ x))) hJ hu hρ
      (↑u * K * ↑u⁻¹)).trans (Eq.trans ?_ (blendStructure_conj u))
    rw [← endAt_eq_conj Φ J, ← endAt_eq_conj Φ (complexStructurePath _)]
    rfl
  have h := (endAt_eq_conj Φ (scaledPath ρ J) s x).symm.trans key
  rw [Units.mul_left_inj, Units.mul_right_inj] at h
  rw [h, blendStructure, blendStructure]
  congr 1
  simp [blendDiff]

/-- Where the weight is one the scaled path is the complex structure. -/
theorem scaledPath_apply_of_eq_one
    (Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d) {χ : SymmetricProductSpace S d → ℝ}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)} {s : ℝ}
    {x : SymmetricProductSpace S d} (h : χ x = 1) (v : Fin d → ℂ) :
    scaledPath (fun _ x => 1 - 1 * χ (Φ.symm x)) J s (Φ x) v = Complex.I • v := by
  have h0 : 1 - 1 * χ (Φ.symm (Φ x)) = 0 := by
    rw [Diffeomorph.symm_apply_apply, h, one_mul, sub_self]
  exact DFunLike.congr_fun ((congrArg (scaleToI · (modelMap (J s (Φ x)))) h0).trans
    (scaleToI_zero _)) v

/-- The pullback of a path at a tuple depends on the path at its image. -/
theorem pullbackPath_apply_congr
    (Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d)
    {J J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)} {s : ℝ}
    {x : SymmetricProductSpace S d} (h : J s (Φ x) = J' s (Φ x)) :
    pullbackPath Φ J s x = pullbackPath Φ J' s x := by
  have e := (endAt_eq_conj Φ J s x).symm.trans (h.trans (endAt_eq_conj Φ J' s x))
  rwa [Units.mul_left_inj, Units.mul_right_inj] at e

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {l : Filter ι} {A A' : ι → EndomorphismPath 𝓘(ℝ, E) X}
  {A₀ B I : EndomorphismPath 𝓘(ℝ, E) X}

/-- The limit of paths depends on their values at the times between zero and one. -/
theorem tendsto_path_congr (h : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, A i s = A' i s)
    (hA : Tendsto A l (𝓝 A₀)) : Tendsto A' l (𝓝 A₀) :=
  PathSpace.tendsto_nhds_iff.2 fun x₀ j K hK hKs =>
    (PathSpace.tendsto_nhds_iff.1 hA x₀ j K hK hKs).congr <| .of_forall fun i _ hq =>
      iteratedFDerivWithin_congr (fun q hq => coefficients_congr (h i q.1 hq.1) x₀) (hKs hq) j

variable [IsManifold 𝓘(ℝ, E) ∞ X] (x₀ : X)

section Coefficients

variable {q : ℝ × E} (hq : q ∈ PathSpace.chartDomain E x₀)
include hq

/-- The coefficients at a point depend on the value at that point. -/
theorem coefficients_eq_of_apply_eq (h : A₀ q.1 ((extChartAt 𝓘(ℝ, E) x₀).symm q.2) =
    B q.1 ((extChartAt 𝓘(ℝ, E) x₀).symm q.2)) : coefficients A₀ x₀ q = coefficients B x₀ q := by
  obtain ⟨u, hu⟩ := exists_units_coefficients_eq (X := X) x₀ (y := q.2) hq.2
  exact (hu A₀ q.1).trans ((congrArg (fun F => (u : E →L[ℝ] E) * F * ↑u⁻¹) h).trans (hu B q.1).symm)

/-- The coefficients of a path on the line through two paths. -/
theorem coefficients_add_smul (c : X → ℝ) :
    coefficients (fun s x => (endAt B s x + c x • (endAt I s x - endAt B s x) : E →L[ℝ] E)) x₀ q =
      coefficients B x₀ q + c ((extChartAt 𝓘(ℝ, E) x₀).symm q.2) •
        (coefficients I x₀ q - coefficients B x₀ q) := by
  obtain ⟨u, hu⟩ := exists_units_coefficients_eq (X := X) x₀ (y := q.2) hq.2
  have hB := hu B q.1
  have hI := hu I q.1
  refine (hu _ q.1).trans ?_
  rw [← Prod.mk.eta (p := q), hB, hI, ← sub_mul, ← mul_sub, ← smul_mul_assoc, ← mul_smul_comm,
    ← add_mul, ← mul_add]

end Coefficients

/-- Paths on the line through paths that tend to `A₀` and paths that tend to a path which is `A₀`
where the factor is not zero tend to `A₀`. -/
theorem isSmoothLimit_add_smul {B' I' : ι → EndomorphismPath 𝓘(ℝ, E) X}
    (hB : IsSmoothLimit l (PathSpace.chartDomain E x₀) (fun i => coefficients (B' i) x₀)
      (coefficients A₀ x₀))
    (hI : IsSmoothLimit l (PathSpace.chartDomain E x₀) (fun i => coefficients (I' i) x₀)
      (coefficients I x₀)) {χ : X → ℝ} (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ)
    (hχI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, χ x ≠ 0 → A₀ s x = I s x) {b : ι → ℝ}
    (hb : ∀ i, b i ∈ Icc (0 : ℝ) 1) :
    IsSmoothLimit l (PathSpace.chartDomain E x₀) (fun i => coefficients (fun s x =>
        (endAt (B' i) s x + (b i * χ x) • (endAt (I' i) s x - endAt (B' i) s x) : E →L[ℝ] E)) x₀)
      (coefficients A₀ x₀) := by
  have hs := uniqueDiffOn_chartDomain (E := E) x₀
  have hχ' : ContDiffOn ℝ ∞ (fun q : ℝ × E => χ ((extChartAt 𝓘(ℝ, E) x₀).symm q.2))
      (PathSpace.chartDomain E x₀) :=
    (hχ.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn.comp
      contDiff_snd.contDiffOn fun q hq => hq.2
  have h1 := ((IsSmoothLimit.const (l := l) hs hχ').prodMk hs (hI.prodMk hs hB)).comp_left hs
    isOpen_univ (g := fun p : ℝ × ((E →L[ℝ] E) × (E →L[ℝ] E)) => p.1 • (p.2.1 - p.2.2))
    (contDiff_fst.smul (contDiff_snd.fst.sub contDiff_snd.snd)).contDiffOn
    (fun _ => mapsTo_univ _ _) (mapsTo_univ _ _)
  have h2 := (h1.congr (g₀ := 0) (fun _ _ _ => rfl) fun q hq => Eq.symm ?_).smul_of_bounded hs
    (c := b) (C := 1) fun i => abs_le.2 ⟨by linarith [(hb i).1], (hb i).2⟩
  · refine ((hB.prodMk hs h2).comp_left hs isOpen_univ
      (g := fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => p.1 + p.2)
      (contDiff_fst.add contDiff_snd).contDiffOn (fun _ => mapsTo_univ _ _)
      (mapsTo_univ _ _)).congr (fun i q hq => ?_) fun q _ => (add_zero _).symm
    exact (coefficients_add_smul x₀ hq fun x => b i * χ x).trans
      (congrArg (coefficients (B' i) x₀ q + ·) (mul_smul _ _ _))
  · show χ ((extChartAt 𝓘(ℝ, E) x₀).symm q.2) • (coefficients I x₀ q - coefficients A₀ x₀ q) = 0
    by_cases hx : χ ((extChartAt 𝓘(ℝ, E) x₀).symm q.2) = 0
    · rw [hx, zero_smul]
    · rw [coefficients_eq_of_apply_eq x₀ hq (hχI q.1 hq.1 _ hx), sub_self, smul_zero]

end Limit

section Family

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d : ℕ}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : P → Type*}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)] {h : ∀ a, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (T a) d}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set P} {a₀ : P} {W : Set (SymmetricProductSpace S d)} {χ : SymmetricProductSpace S d → ℝ}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- **Scaled paths stay near the limit.**  If paths of nearby surfaces tend, pulled back, to a path
of the base that is the complex structure where `χ` is not zero, so do the paths scaled towards the
complex structure by `1 - b χ`, whatever the factors `b` are. -/
theorem tendsto_pullbackPath_scaledPath (hF : IsTrivialisedFamily h Φ g g' U a₀ W)
    (h₀ : referencePath Φ a₀ = complexStructurePath (SymmetricProductSpace S d))
    (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J₀) (hχ : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ χ)
    (hχJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, χ x ≠ 0 →
      J₀ s x = complexStructurePath (SymmetricProductSpace S d) s x) {ι : Type*} {l : Filter ι}
    {τ : ι → P} (hτ : Tendsto τ l (𝓝 a₀))
    {J : ∀ i, EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace (T (τ i)) d)}
    (hJ : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (J i))
    (hlim : Tendsto (fun i => pullbackPath (Φ (τ i)) (J i)) l (𝓝 J₀)) {b : ι → ℝ}
    (hb : ∀ i, b i ∈ Icc (0 : ℝ) 1)
    (hu : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsUnit (modelMap (J i s x) + mulI (Fin d → ℂ)) ∧
      IsUnit (1 + (1 - b i * χ ((Φ (τ i)).symm x)) • deviation (modelMap (J i s x)))) :
    Tendsto (fun i => pullbackPath (Φ (τ i))
      (scaledPath (fun _ x => 1 - b i * χ ((Φ (τ i)).symm x)) (J i))) l (𝓝 J₀) := by
  have : CompactSpace (SymmetricProductSpace S d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let B : ι → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) := fun i =>
    pullbackPath (Φ (τ i)) (J i)
  let I : ι → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) := fun i =>
    referencePath Φ (τ i)
  let C : ι → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) := fun i s x =>
    (endAt (B i) s x + (b i * χ x) • (endAt (I i) s x - endAt (B i) s x) :
      (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
  have hcJ₀ := contDiffOn_coefficients hJ₀.2
  have hB : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (B i) := fun i =>
    isAlmostComplexPath_of_intertwines (intertwines_pullbackPath (Φ (τ i)) (J i)).symm (hJ i)
  have hcB := fun i => contDiffOn_coefficients (hB i).2
  have hsq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, endAt J₀ s x * endAt J₀ s x = -1 := fun s hs x =>
    ContinuousLinearMap.ext (hJ₀.1 s hs x)
  have hC : ∀ x₀, IsSmoothLimit l (PathSpace.chartDomain (Fin d → ℂ) x₀)
      (fun i => coefficients (C i) x₀) (coefficients J₀ x₀) := by
    intro x₀
    exact isSmoothLimit_add_smul x₀ (isSmoothLimit_path hcB hcJ₀ hlim x₀)
      (isSmoothLimit_path (A := I)
        (fun i => contDiffOn_coefficients (isAlmostComplexPath_referencePath Φ (τ i)).2)
        (contDiffOn_coefficients ComplexStructurePath.isAlmostComplexPath_smul_I.2)
        (h₀ ▸ tendsto_referencePath hF hτ) x₀) hχ hχJ hb
  have key := tendsto_blendPath (b := fun _ => (1 : ℝ)) (fun _ => ⟨zero_le_one, le_rfl⟩) hcJ₀ hcJ₀
    (fun i x₀ => (hC x₀).contDiffOn i) hcB hcB (tendsto_path_of_isSmoothLimit hC) hlim hlim
    (fun s hs x => isUnit_add_self (hsq s hs x)) hsq hsq
  refine tendsto_path_congr (fun i s hs => funext fun x => Eq.symm ?_) key
  have hus := hu i s hs (Φ (τ i) x)
  have e := endAt_pullbackPath_scaledPath (Φ (τ i))
    (ρ := fun _ x => 1 - b i * χ ((Φ (τ i)).symm x)) (ContinuousLinearMap.ext ((hJ i).1 s hs _))
    hus.1 hus.2 (endAt J₀ s x)
  rw [(Φ (τ i)).symm_apply_apply, sub_sub_cancel] at e
  exact e

end Family

section Marked

variable {D : PointedDiagram}

/-- There are data with the metric of given data whose open set contains a given open set about the
diagonal and nothing else but tuples near those with a marked point. -/
theorem exists_smaller_data (A : AnalyticData D) {V : Set (SymmetricProductSpace D.Surface D.d)}
    (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin D.d → D.Surface | ¬ Injective p} ⊆ V)
    (hVA : V ⊆ A.nearDiagonal) : ∃ (A₀ : AnalyticData D)
      (Y : Set (SymmetricProductSpace D.Surface D.d)), A₀.metric = A.metric ∧ IsClosed Y ∧
        Y ⊆ A.nearDiagonal ∧ V ⊆ A₀.nearDiagonal ∧ A₀.nearDiagonal ⊆ A.nearDiagonal ∧
        A₀.nearDiagonal ⊆ V ∪ Y := by
  obtain ⟨hfin, hoff, hAo, -, hAm, hAT, hg⟩ := A.isData
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hcl : IsClosed (SymmetricProductSpace.mk ''
      {p : Fin D.d → D.Surface | ∃ k, p k ∈ A.marked}) := by
    refine (IsClosed.isCompact ?_).image SymmetricProductSpace.mk.continuous |>.isClosed
    rw [ofPred_exists]
    exact isClosed_iUnion_of_finite fun k => hfin.isClosed.preimage (continuous_apply k)
  obtain ⟨u, hu, hmu, huA⟩ := normal_exists_closure_subset hcl hAo hAm
  have hsub : V ∪ u ⊆ A.nearDiagonal := union_subset hVA (subset_closure.trans huA)
  exact ⟨{ marked := A.marked
           nearDiagonal := V ∪ u
           metric := A.metric
           isData := ⟨hfin, hoff, hV.union hu, hdiag.trans subset_union_left,
             hmu.trans subset_union_right, hAT.mono_left hsub, hg⟩
           meetsEveryRegion := A.meetsEveryRegion
           disjoint_closure := A.disjoint_closure.mono_left (closure_mono hsub)
           w_mem := A.w_mem }, closure u, rfl, isClosed_closure, huA, subset_union_left, hsub,
    union_subset_union_right V subset_closure⟩

variable {c : ℝ → MarkedSurface D.Surface} {A : AnalyticData D}
  {V : Set (SymmetricProductSpace D.Surface D.d)} {τ : ℝ → ℝ}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (c 0).Carrier D.d)}
  {W : Set (SymmetricProductSpace (c 0).Carrier D.d)}
  {Φ : ∀ a, SymmetricProductSpace (c 0).Carrier D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace (c (τ a)).Carrier D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : (c (τ a)).Carrier => TangentSpace 𝓘(ℝ, ℂ) x}

/-- **Paths near a path of the data** that are the complex structure near the diagonal are paths of
the data. -/
theorem eventually_isPath_of_tendsto (hW : W ⊆ symmetricHomeomorph (c 0).map '' A.nearDiagonal)
    (hF : IsTrivialisedFamily (T := fun a => (c (τ a)).Carrier)
      (fun a => (c 0).map.symm.trans (c (τ a)).map) Φ (markedData (c 0) A).metric g' univ 0 W)
    (hJ₀ : (markedData (c 0) A).IsPath J₀) {ι : Type*} {l : Filter ι} {σ : ι → ℝ}
    (hσ : Tendsto σ l (𝓝 0)) {J : ∀ i,
      EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (c (τ (σ i))).Carrier D.d)}
    (hJ : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (J i))
    (hlim : Tendsto (fun i => pullbackPath (Φ (σ i)) (J i)) l (𝓝 J₀))
    (hI : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ (markedData (c (τ (σ i))) A).nearDiagonal,
      ∀ v : Fin D.d → ℂ, J i s x v = Complex.I • v) :
    ∀ᶠ i in l, (markedData (c (τ (σ i))) A).IsPath (J i) := by
  have : CompactSpace (c 0).Carrier := (markedDiagram D (c 0)).isOfType.compactSpace
  have hV : ∀ a, Φ a '' (markedData (c 0) A).nearDiagonal =
      (markedData (c (τ a)) A).nearDiagonal := fun a => by
    rw [← nearDiagonal_markedData] at hW
    refine (hF.isInducedOff hW (mem_univ a)).image_eq.trans ?_
    rw [nearDiagonal_markedData, nearDiagonal_markedData]
    exact image_image_marking A.nearDiagonal (c 0) (c (τ a))
  rw [← nearDiagonal_markedData] at hW
  have key := eventually_isNearlySymmetricPathFor_carried hF hW
    (markedData (c 0) A).toNearlySymmetricData.isOpen_nearDiagonal
    (markedData (c 0) A).toNearlySymmetricData.diagonal_subset hJ₀ hσ hlim
    (.of_forall fun i => isAlmostComplexPath_of_intertwines
      (intertwines_pullbackPath (Φ (σ i)) (J i)).symm (hJ i))
    (.of_forall fun i s hs x hx => pullbackPath_apply_congr (Φ (σ i)) <|
      ContinuousLinearMap.ext (hI i s hs _ (hV (σ i) ▸ mem_image_of_mem _ hx)))
  refine key.mono fun i hi => ?_
  have h := hi (markedData (c (τ (σ i))) A).metric (metric_markedData_trans A (c 0) _)
  rw [pullbackPath_symm_pullbackPath, hV] at h
  exact h

/-- A path that is the complex structure on `V`, scaled by a weight that is one on the part of the
open set of the data off `V`, is the complex structure on this open set. -/
theorem scaledPath_apply_of_mem {Y : Set (SymmetricProductSpace D.Surface D.d)}
    (hVA : V ⊆ A.nearDiagonal) (hAY : A.nearDiagonal ⊆ V ∪ Y)
    (hW : W ⊆ symmetricHomeomorph (c 0).map '' V)
    (hF : IsTrivialisedFamily (T := fun a => (c (τ a)).Carrier)
      (fun a => (c 0).map.symm.trans (c (τ a)).map) Φ (markedData (c 0) A).metric g' univ 0 W)
    {χ : SymmetricProductSpace (c 0).Carrier D.d → ℝ}
    (hχ : ∀ x ∈ symmetricHomeomorph (c 0).map '' Y, χ x = 1) {a s : ℝ}
    {q : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (c (τ a)).Carrier D.d)}
    (hq : ∀ x ∈ symmetricHomeomorph (c (τ a)).map '' V, ∀ v : Fin D.d → ℂ,
      q s x v = Complex.I • v) {x : SymmetricProductSpace (c (τ a)).Carrier D.d}
    (hx : x ∈ (markedData (c (τ a)) A).nearDiagonal) (v : Fin D.d → ℂ) :
    scaledPath (fun _ x => 1 - 1 * χ ((Φ a).symm x)) q s x v = Complex.I • v := by
  have himage : ∀ {B : Set (SymmetricProductSpace D.Surface D.d)}, V ⊆ B →
      Φ a '' (symmetricHomeomorph (c 0).map '' B) = symmetricHomeomorph (c (τ a)).map '' B :=
    fun {B} hB => (hF.isInducedOff (hW.trans (image_mono hB)) (mem_univ a)).image_eq.trans
      (image_image_marking B (c 0) (c (τ a)))
  rw [nearDiagonal_markedData, ← himage hVA] at hx
  obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hx
  rcases hAY hy with hy | hy
  · exact scaledPath_apply_of_eq (hq _ (himage subset_rfl ▸
      mem_image_of_mem _ (mem_image_of_mem _ hy))) v
  · exact scaledPath_apply_of_eq_one (Φ a) (hχ _ (mem_image_of_mem _ hy)) v

/-- **Scaled paths near a path of the data.**  The weight `χ` is one on the part `Y` of the open set
of the data `A₀` off `V`, and not zero only where the given path is the complex structure.  Near
this path the paths that are the complex structure on `V` stay near it when they are scaled towards
the complex structure by `1 - b χ`, and for `b = 1` they become paths of the data `A₀`. -/
theorem exists_nhds_scaledPath {A₀ : AnalyticData D} {Y : Set (SymmetricProductSpace D.Surface D.d)}
    (hVA₀ : V ⊆ A₀.nearDiagonal) (hA₀Y : A₀.nearDiagonal ⊆ V ∪ Y)
    (hJ₀ : (markedData (c 0) A₀).IsPath J₀) (hτ : ∀ᶠ a in 𝓝 0, τ a = a)
    (hW : W ⊆ symmetricHomeomorph (c 0).map '' V)
    (hF : IsTrivialisedFamily (T := fun a => (c (τ a)).Carrier)
      (fun a => (c 0).map.symm.trans (c (τ a)).map) Φ (markedData (c 0) A₀).metric g' univ 0 W)
    {χ : SymmetricProductSpace (c 0).Carrier D.d → ℝ}
    (hχs : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hχ1 : ∀ x ∈ symmetricHomeomorph (c 0).map '' Y, χ x = 1)
    (hχJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, χ x ≠ 0 →
      J₀ s x = complexStructurePath (SymmetricProductSpace (c 0).Carrier D.d) s x)
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (c 0).Carrier D.d))}
    (hO : O ∈ 𝓝 J₀) : ∃ O' ∈ 𝓝 J₀, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (A' : AnalyticData D)
      (q : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (c (τ t)).Carrier D.d)),
      (markedData (c (τ t)) A').IsPath q →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ symmetricHomeomorph (c (τ t)).map '' V, ∀ v : Fin D.d → ℂ,
        q s x v = Complex.I • v) →
      pullbackPath (Φ t) q ∈ O' → ∀ b ∈ Icc (0 : ℝ) 1,
        pullbackPath (Φ t) (scaledPath (fun _ x => 1 - b * χ ((Φ t).symm x)) q) ∈ O ∧
          (markedData (c (τ t)) A₀).IsPath
            (scaledPath (fun _ x => 1 - 1 * χ ((Φ t).symm x)) q) := by
  have : CompactSpace (c 0).Carrier := (markedDiagram D (c 0)).isOfType.compactSpace
  have h₀ : referencePath Φ 0 = complexStructurePath (SymmetricProductSpace (c 0).Carrier D.d) :=
    pullbackPath_of_eq_zero (J := fun t => complexStructurePath _) hτ.self_of_nhds (Φ 0)
      hF.apply_base
  let ι := {z : Σ a : ℝ,
      EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (c (τ a)).Carrier D.d) × ℝ //
    (∃ A', (markedData (c (τ z.1)) A').IsPath z.2.1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ symmetricHomeomorph (c (τ z.1)).map '' V, ∀ v : Fin D.d → ℂ,
        z.2.1 s x v = Complex.I • v) ∧ z.2.2 ∈ Icc (0 : ℝ) 1}
  let F : ι → ℝ × EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (c 0).Carrier D.d) :=
    fun z => (z.1.1, pullbackPath (Φ z.1.1) z.1.2.1)
  have hlim : Tendsto F (comap F (𝓝 0 ×ˢ 𝓝 J₀)) _ := tendsto_comap
  have key : ∀ b : ι → ℝ, (∀ z, b z ∈ Icc (0 : ℝ) 1) → Tendsto (fun z : ι => pullbackPath (Φ z.1.1)
      (scaledPath (fun _ x => 1 - b z * χ ((Φ z.1.1).symm x)) z.1.2.1))
        (comap F (𝓝 0 ×ˢ 𝓝 J₀)) (𝓝 J₀) := fun b hb =>
    tendsto_pullbackPath_scaledPath (T := fun a => (c (τ a)).Carrier) hF h₀ hJ₀.1 hχs hχJ
      (τ := fun z : ι => z.1.1) (tendsto_fst.comp hlim) (J := fun z => z.1.2.1)
      (fun z => z.2.1.choose_spec.1) (tendsto_snd.comp hlim) hb fun z s hs x =>
        (markedData (c (τ z.1.1)) z.2.1.choose).isUnit_scaling z.2.1.choose_spec hs x
          (one_sub_mul_mem (hb z) (hχ _))
  have hnear : ∀ᶠ z : ι in comap F (𝓝 0 ×ˢ 𝓝 J₀), (markedData (c (τ z.1.1)) A₀).IsPath
      (scaledPath (fun _ x => 1 - 1 * χ ((Φ z.1.1).symm x)) z.1.2.1) := by
    exact eventually_isPath_of_tendsto (hW.trans (image_mono hVA₀)) hF hJ₀
      (σ := fun z : ι => z.1.1) (tendsto_fst.comp hlim)
      (J := fun z => scaledPath (fun _ x => 1 - 1 * χ ((Φ z.1.1).symm x)) z.1.2.1) (fun z =>
        (isPath_scaledPath_sub z.2.1.choose_spec (hχs.comp (Φ z.1.1).symm.contMDiff)
          (fun x => hχ _) ⟨zero_le_one, le_rfl⟩).1)
      (key (fun _ => 1) fun _ => ⟨zero_le_one, le_rfl⟩) fun z s hs x hx v =>
        scaledPath_apply_of_mem hVA₀ hA₀Y hW hF hχ1 (z.2.2.1 s hs) hx v
  obtain ⟨B, hB, hBN⟩ :=
    mem_comap.1 (((key (fun z => z.1.2.2) fun z => z.2.2.2).eventually hO).and hnear)
  obtain ⟨Z, hZ, M, hM, hZM⟩ := mem_prod_iff.1 hB
  refine ⟨M, hM, ?_⟩
  filter_upwards [hZ] with t ht A' q hq hqV hqO b hb
  exact @hBN ⟨⟨t, q, b⟩, ⟨A', hq⟩, hqV, hb⟩ (hZM ⟨ht, hqO⟩)

/-- **Joinings of paths of other data.**  Near a path of the data `A` the paths of all other data
that are the complex structure on `V` are joined, by paths of these data near it, to paths of one
and the same choice of data. -/
theorem exists_nhds_joining_data (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin D.d → D.Surface | ¬ Injective p} ⊆ V)
    (hVA : V ⊆ A.nearDiagonal) (hJ₀ : (markedData (c 0) A).IsPath J₀) (hτ : ∀ᶠ a in 𝓝 0, τ a = a)
    (hW : W ⊆ symmetricHomeomorph (c 0).map '' V)
    (hF : IsTrivialisedFamily (T := fun a => (c (τ a)).Carrier)
      (fun a => (c 0).map.symm.trans (c (τ a)).map) Φ (markedData (c 0) A).metric g' univ 0 W) :
    ∃ A₀ : AnalyticData D, V ⊆ A₀.nearDiagonal ∧
      (∀ (Z : MarkedSurface D.Surface)
        (q : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Z.Carrier D.d)),
        (markedData Z A).IsPath q → (markedData Z A₀).IsPath q) ∧
      ∀ O ∈ 𝓝 J₀, ∃ O' ∈ 𝓝 J₀, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (A' : AnalyticData D)
        (q : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (c (τ t)).Carrier D.d)),
        (markedData (c (τ t)) A').IsPath q →
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ symmetricHomeomorph (c (τ t)).map '' V, ∀ v : Fin D.d → ℂ,
          q s x v = Complex.I • v) →
        pullbackPath (Φ t) q ∈ O' → ∃ K, IsPathJoining K q (K 1) 1 ∧
          (∀ r, (markedData (c (τ t)) A').IsPath (K r) ∧ pullbackPath (Φ t) (K r) ∈ O ∧
            ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ symmetricHomeomorph (c (τ t)).map '' V, ∀ v : Fin D.d → ℂ,
              K r s x v = Complex.I • v) ∧
          (markedData (c (τ t)) A₀).IsPath (K 1) := by
  obtain ⟨A₀, Y, hg, hY, hYA, hVA₀, hA₀, hA₀Y⟩ := exists_smaller_data A hV hdiag hVA
  have : CompactSpace (c 0).Carrier := (markedDiagram D (c 0)).isOfType.compactSpace
  have : CompactSpace (SymmetricProductSpace (c 0).Carrier D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hmetric : ∀ Z, (markedData Z A₀).metric = (markedData Z A).metric := fun Z =>
    eq_metric_markedData fun x v w => (metric_markedData Z A₀ x v w).trans (by rw [hg])
  have hpath : ∀ (Z : MarkedSurface D.Surface)
      (q : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Z.Carrier D.d)),
      (markedData Z A).IsPath q → (markedData Z A₀).IsPath q := fun Z q hq => by
    refine (markedData Z A₀).isPath_of_subset (V := (markedData Z A).nearDiagonal) ?_ ?_
    · rw [nearDiagonal_markedData, nearDiagonal_markedData]
      exact image_mono hA₀
    · rw [hmetric]
      exact hq
  refine ⟨A₀, hVA₀, hpath, fun O hO => ?_⟩
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤)
    𝓘(ℝ, Fin D.d → ℂ) (M := SymmetricProductSpace (c 0).Carrier D.d)
    ((symmetricHomeomorph (c 0).map).isOpenMap _
      A.toNearlySymmetricData.isOpen_nearDiagonal).isClosed_compl
    ((symmetricHomeomorph (c 0).map).isClosedMap _ hY)
    (disjoint_compl_left_iff_subset.2 (image_mono hYA))
  have hχJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, χ x ≠ 0 →
      J₀ s x = complexStructurePath (SymmetricProductSpace (c 0).Carrier D.d) s x := by
    intro s hs x hx
    refine ContinuousLinearMap.ext (hJ₀.2.1 s hs x ?_)
    rw [nearDiagonal_markedData]
    by_contra hn
    exact hx (hχ0 hn)
  obtain ⟨M, hM, H⟩ := exists_nhds_scaledPath hVA₀ hA₀Y (hpath (c 0) J₀ hJ₀) hτ hW
    (hmetric (c 0) ▸ hF) χ.contMDiff hχ hχ1 hχJ hO
  refine ⟨O ∩ M, inter_mem hO hM, ?_⟩
  filter_upwards [H] with t ht A' q hq hqV hqO
  have H := ht A' q hq hqV hqO.2
  obtain ⟨K, hK, hK1, hKr⟩ := exists_isPathJoining_scaledPath (D := markedDiagram D (c (τ t)))
    (A := (markedData (c (τ t)) A').toNearlySymmetricData) hq (χ := χ ∘ (Φ t).symm)
    (χ.contMDiff.comp (Φ t).symm.contMDiff) fun x => hχ _
  refine ⟨K, hK, fun r => ⟨(hKr r).1, ?_⟩, ?_⟩
  · obtain h | ⟨b, hb, h⟩ := (hKr r).2
    · rw [h]
      exact ⟨hqO.1, hqV⟩
    · rw [h]
      exact ⟨(H b hb).1, fun s hs x hx v => scaledPath_apply_of_eq (hqV s hs x hx) v⟩
  · rw [hK1]
    exact (H 1 ⟨zero_le_one, le_rfl⟩).2

end Marked

end RefinedNotions.SignedNaturality

end
