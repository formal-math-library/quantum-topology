/-
The singular set of a metric of cone angle π is determined by the metric.
-/
import Canon.Manifold.ConeAnglePiMetric
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# A metric of cone angle `π` is singular along its singular set

The pull-back of a metric that is continuous at a point `p` to a branched double cover degenerates
over `p`, while the pull-back of an orbifold metric does not.  So an orbifold metric of cone angle
`π` along `S` agrees near a point of `S` with no metric that is continuous there, nor with the
cylinder of one.

## Main results

* `Manifold.IsConeAnglePiMetric.mem_closure_of_eventuallyEq`: where two such metrics agree, the
  singular set of the first lies in the closure of that of the second.
* `Manifold.IsConeAnglePiMetric.mem_closure_of_cylinder`: where such a metric on `ℝ × M` is the
  cylinder of one on `M`, its singular set lies over the closure of that of the slice.
* `Manifold.IsConeAnglePiMetric.subset`: a metric has one closed singular set.
* `Manifold.IsConeAnglePiMetric.mem_of_cylinder`: the form of the second result for a closed slice.
-/

open Bundle Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The squared length of the velocity of a smooth map in a fixed direction, for a continuous
field of forms, is continuous. -/
theorem continuousAt_form_mfderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → M} {x : F} {g : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, F) I ∞ f x)
    (hg : ContinuousAt (fun y => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (g y)) (f x))
    (u : F) :
    ContinuousAt (fun q => g (f q) (mfderiv 𝓘(ℝ, F) I f q u) (mfderiv 𝓘(ℝ, F) I f q u)) x := by
  have hu : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F).tangent 0
      (fun q => (⟨q, u⟩ : TangentBundle 𝓘(ℝ, F) F)) x := by
    have h1 : Continuous (fun q : F => (⟨q, u⟩ : TangentBundle 𝓘(ℝ, F) F)) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    exact (contMDiff_zero_iff.2 h1) x
  have hϕ := hf.mfderiv_const (m := 0) (by simp)
  have hv : ContinuousAt (fun q => TotalSpace.mk' E (E := TangentSpace I) (f q)
      (mfderiv 𝓘(ℝ, F) I f q u)) x :=
    (ContMDiffAt.clm_apply_of_inCoordinates (F₁ := F) (E₁ := TangentSpace 𝓘(ℝ, F)) (F₂ := E)
      (E₂ := TangentSpace I) (b₁ := id) (b₂ := f) (ϕ := fun q => mfderiv 𝓘(ℝ, F) I f q)
      (v := fun _ => u) hϕ hu (hf.of_le (by simp))).continuousAt
  have h := ContinuousAt.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) (b := f)
    (ψ := fun q => g (f q)) (hg.comp (hf.continuousAt)) hv hv
  exact ((FiberBundle.continuousAt_totalSpace (F := ℝ) _).1 h).2

/-- At a point of the singular set there is a smooth map from the double cover along which a
direction has zero velocity at the point and squared length with positive limit. -/
theorem IsConeAnglePiMetric.exists_not_continuousAt {k : ℕ} {S : Set M}
    {g : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (h : IsConeAnglePiMetric k I S g) {p : M} (hp : p ∈ I.interior M ∩ S) :
    ∃ (f : EuclideanSpace ℝ (Fin k) × ℂ → M) (u : EuclideanSpace ℝ (Fin k) × ℂ),
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℂ) I ∞ f 0 ∧ f 0 = p ∧
        ¬ ContinuousAt (fun q => g (f q) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℂ) I f q u)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℂ) I f q u)) 0 := by
  obtain ⟨V, ψ, Q, hV, h0, hψ0, -, -, -, hψ, -, -, hQ, hQp, hpull⟩ := h.exists_chart p hp
  have hs : ContDiff ℝ ∞ (branchedSquare k) := contDiff_fst.prodMk (contDiff_snd.pow 2)
  have hs0 : branchedSquare k 0 = 0 := by simp [branchedSquare]
  set u : EuclideanSpace ℝ (Fin k) × ℂ := (0, 1)
  have hψa : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℂ) I ∞ ψ (branchedSquare k 0) := by
    rw [hs0]
    exact hψ.contMDiffAt (hV.mem_nhds h0)
  refine ⟨ψ ∘ branchedSquare k, u, hψa.comp 0 hs.contMDiff.contMDiffAt, by simp [hs0, hψ0],
    fun hc => ?_⟩
  have hd0 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℂ) I (ψ ∘ branchedSquare k) 0 u = 0 := by
    rw [mfderiv_comp 0 (hψa.mdifferentiableAt (by simp))
      (hs.contMDiff.mdifferentiable (by simp) 0), mfderiv_eq_fderiv]
    have h2 : HasFDerivAt (branchedSquare k)
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k)) ℂ).prod
          ((((2 : ℕ) : ℂ) * (0 : ℂ) ^ (2 - 1)) •
            ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k)) ℂ)) 0 := by
      refine hasFDerivAt_fst.prodMk ?_
      simpa using (hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : EuclideanSpace ℝ (Fin k) × ℂ))).pow 2
    rw [h2.fderiv]
    refine (congrArg (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℂ) I ψ (branchedSquare k 0))
      (show _ = (0 : EuclideanSpace ℝ (Fin k) × ℂ) from ?_)).trans (map_zero _)
    show ((0 : EuclideanSpace ℝ (Fin k)), ((2 : ℕ) : ℂ) * (0 : ℂ) ^ (2 - 1) * 1) = 0
    simp
  have hpre : IsOpen (branchedSquare k ⁻¹' V) := hV.preimage hs.continuous
  have h0' : (0 : EuclideanSpace ℝ (Fin k) × ℂ) ∈ branchedSquare k ⁻¹' V := by
    simpa [hs0] using h0
  have hQc : ContinuousAt (fun q => Q q u u) 0 :=
    ((hQ.continuousOn.continuousAt (hpre.mem_nhds h0')).clm_apply
      continuousAt_const).clm_apply continuousAt_const
  have hcl : ∃ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin k) × ℂ), q.2 ≠ 0 := by
    have ht : Tendsto (fun t : ℝ => ((0, (t : ℂ)) : EuclideanSpace ℝ (Fin k) × ℂ)) (𝓝[≠] 0)
        (𝓝 0) := by
      have : Continuous fun t : ℝ => ((0, (t : ℂ)) : EuclideanSpace ℝ (Fin k) × ℂ) := by fun_prop
      exact ((this.tendsto' 0 0 (by simp))).mono_left nhdsWithin_le_nhds
    exact ht.frequently (Eventually.frequently
      (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) => Complex.ofReal_ne_zero.2 ht))
  have hpos := (hQp 0 h0').2 u (by simp [u])
  have hne : ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin k) × ℂ), Q q u u ≠ g ((ψ ∘ branchedSquare k) q)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℂ) I (ψ ∘ branchedSquare k) q u)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℂ) I (ψ ∘ branchedSquare k) q u) :=
    (hQc.prodMk hc).eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (by
      dsimp only
      rw [hd0]
      simp [hpos.ne']))
  obtain ⟨q, hq2, hq, hqV⟩ := (hcl.and_eventually (hne.and (hpre.mem_nhds h0'))).exists
  exact hq (hpull q hqV hq2 u u)

variable [BoundarylessManifold I M]

/-- Near a point of its singular set a metric of cone angle `π` agrees with no metric of cone
angle `π` along a set whose closure misses the point. -/
theorem IsConeAnglePiMetric.mem_closure_of_eventuallyEq {k k' : ℕ} {S S' : Set M}
    {g g' : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (h : IsConeAnglePiMetric k I S g) (h' : IsConeAnglePiMetric k' I S' g') {p : M} (hp : p ∈ S)
    (e : ∀ᶠ x in 𝓝 p, g x = g' x) : p ∈ closure S' := by
  by_contra hn
  obtain ⟨f, u, hf, hf0, hc⟩ := h.exists_not_continuousAt
    (p := p) ⟨by rw [ModelWithCorners.interior_eq_univ]; trivial, hp⟩
  have hg' : ContinuousAt (fun y => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (g' y)) (f 0) := by
    rw [hf0]
    refine h'.contMDiffOn.continuousOn.continuousAt ?_
    rw [ModelWithCorners.interior_eq_univ, ← compl_eq_univ_sdiff]
    exact mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hn)
      (compl_subset_compl.2 subset_closure)
  refine hc ((continuousAt_form_mfderiv hf hg' u).congr ?_)
  filter_upwards [hf.continuousAt.eventually (hf0.symm ▸ e)] with q hq
  rw [hq]

/-- Near a point of its singular set a metric of cone angle `π` on `ℝ × M` is the cylinder of no
metric of cone angle `π` along a set whose closure misses the slice of the point. -/
theorem IsConeAnglePiMetric.mem_closure_of_cylinder {k k' : ℕ} {S : Set (ℝ × M)} {K : Set M}
    {g : ∀ y : ℝ × M, TangentSpace (𝓘(ℝ, ℝ).prod I) y →L[ℝ]
      TangentSpace (𝓘(ℝ, ℝ).prod I) y →L[ℝ] ℝ}
    {a : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (h : IsConeAnglePiMetric k (𝓘(ℝ, ℝ).prod I) S g) (h' : IsConeAnglePiMetric k' I K a)
    {p : ℝ × M} (hp : p ∈ S)
    (e : ∀ᶠ x in 𝓝 p, ∀ v w : ℝ × E, g x v w = v.1 * w.1 + a x.2 v.2 w.2) :
    p.2 ∈ closure K := by
  by_contra hn
  obtain ⟨f, u, hf, hf0, hc⟩ := h.exists_not_continuousAt
    (p := p) ⟨by rw [ModelWithCorners.interior_eq_univ]; trivial, hp⟩
  have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℂ) 𝓘(ℝ, ℝ) ∞ (fun q => (f q).1) 0 :=
    contMDiffAt_fst.comp 0 hf
  have h2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℂ) I ∞ (fun q => (f q).2) 0 :=
    contMDiffAt_snd.comp 0 hf
  have ha : ContinuousAt (fun y => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (a y)) (f 0).2 := by
    rw [hf0]
    refine h'.contMDiffOn.continuousOn.continuousAt ?_
    rw [ModelWithCorners.interior_eq_univ, ← compl_eq_univ_sdiff]
    exact mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hn)
      (compl_subset_compl.2 subset_closure)
  have h1c : ContinuousAt (fun q => fderiv ℝ (fun q => (f q).1) q u) 0 :=
    ((contMDiffAt_iff_contDiffAt.1 h1).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const
  refine hc (((h1c.mul h1c).add (continuousAt_form_mfderiv h2 ha u)).congr ?_)
  have hd : ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin k) × ℂ),
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℂ) (𝓘(ℝ, ℝ).prod I) f q :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hf.of_le (by simp))).mono
      fun q hq => hq.mdifferentiableAt (by simp)
  filter_upwards [hd, hf.continuousAt.eventually (hf0.symm ▸ e)] with q hq he
  refine Eq.trans ?_ (he _ _).symm
  have d1 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℂ) 𝓘(ℝ, ℝ) (fun q => (f q).1) q u =
      ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℂ) (𝓘(ℝ, ℝ).prod I) f q u : ℝ × E)).1 := by
    rw [show (fun q => (f q).1) = Prod.fst ∘ f from rfl,
      mfderiv_comp q mdifferentiableAt_fst hq, mfderiv_fst]
    rfl
  have d2 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℂ) I (fun q => (f q).2) q u =
      ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℂ) (𝓘(ℝ, ℝ).prod I) f q u : ℝ × E)).2 := by
    rw [show (fun q => (f q).2) = Prod.snd ∘ f from rfl,
      mfderiv_comp q mdifferentiableAt_snd hq, mfderiv_snd]
    rfl
  rw [mfderiv_eq_fderiv] at d1
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [← d1, ← d2]
  rfl

/-- A metric of cone angle `π` has at most one closed singular set. -/
theorem IsConeAnglePiMetric.subset {k k' : ℕ} {S S' : Set M}
    {g : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (h : IsConeAnglePiMetric k I S g) (h' : IsConeAnglePiMetric k' I S' g) (hS' : IsClosed S') :
    S ⊆ S' := fun _ hp =>
  hS'.closure_subset (h.mem_closure_of_eventuallyEq h' hp (Eventually.of_forall fun _ => rfl))

/-- Over an open set of times in which a metric of cone angle `π` is a cylinder, its singular set
lies over the closed singular set of the slice. -/
theorem IsConeAnglePiMetric.mem_of_cylinder {k k' : ℕ} {S : Set (ℝ × M)} {K : Set M}
    {g : ∀ y : ℝ × M, TangentSpace (𝓘(ℝ, ℝ).prod I) y →L[ℝ]
      TangentSpace (𝓘(ℝ, ℝ).prod I) y →L[ℝ] ℝ}
    {a : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (h : IsConeAnglePiMetric k (𝓘(ℝ, ℝ).prod I) S g) (h' : IsConeAnglePiMetric k' I K a)
    (hK : IsClosed K) {T : Set ℝ} (hT : IsOpen T)
    (e : ∀ x : ℝ × M, x.1 ∈ T → ∀ v w : ℝ × E, g x v w = v.1 * w.1 + a x.2 v.2 w.2)
    {t : ℝ} (ht : t ∈ T) {y : M} (hy : (t, y) ∈ S) : y ∈ K :=
  hK.closure_subset (h.mem_closure_of_cylinder h' hy
    (Filter.mem_of_superset ((hT.preimage continuous_fst).mem_nhds
      (show (t, y) ∈ Prod.fst ⁻¹' T from ht)) fun x hx => e x hx))

end Manifold
