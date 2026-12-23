import Canon.Other.Proofs.Lemmas.Manifold.Morse
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Equivariant
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthModel
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Defs
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveMap
import Canon.Other.Proofs.Skein.Curves

/-!
# One stabilisation of a splitting, as a property

A set stabilises another one if, in a chart in which the frontier of the second is a plane, the
two agree outside a ball and the frontier of the first carries inside the ball two curves meeting
once, one bounding a disc below and the other one a disc above; and in a further chart the two
sets are the negative sides of the model functions of a birth. No uniqueness is claimed or
needed.

## Main definitions

* `centredChartBall φ R`: the preimage of a ball under a chart;
* `SimpleClosedCurve.BoundsSmoothDiscIn x W`: the curve bounds a smooth disc with inside in `W`;
* `IsBirthBend U V`: the sets are the negative sides of the functions of the model birth;
* `IsStabilisationSet U V`: `V` is `U` with one handle inserted in a chart.

## Main results

* `IsStabilisationSet.image`: diffeomorphisms carry stabilisations to stabilisations;
* `IsStabilisationSet.exists_of_isFlowMovable`: so a stabilisation of a set follows its moves.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The points of the domain of a chart sent into the ball of radius `R` about the origin. -/
def centredChartBall (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (R : ℝ) : Set M :=
  φ.source ∩ φ ⁻¹' Metric.ball 0 R

/-- The curve bounds a smooth immersed injective disc whose inside lies in `W`. -/
def SimpleClosedCurve.BoundsSmoothDiscIn (x : SimpleClosedCurve (𝓡 3) M) (W : Set M) : Prop :=
  ∃ d : ℂ → M, ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ d ∧
    (∀ z, ‖z‖ ≤ 1 → Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) d z)) ∧
    InjOn d (Metric.closedBall 0 1) ∧ d '' Metric.sphere 0 1 = x.range ∧
    d '' Metric.ball 0 1 ⊆ W

variable [IsManifold (𝓡 3) ∞ M]

/-- In a chart about a ball of radius `128`, `U` and `V` are the negative sides of the two model
functions of a birth of different signs, and outside the chart they agree. -/
def IsBirthBend (U V : Set M) : Prop :=
  ∃ (ψ : OpenPartialHomeomorph M BirthModel.Space) (s s' : ℝ), s ^ 2 = 1 ∧ s' ^ 2 = 1 ∧ s ≠ s' ∧
    Metric.closedBall 0 128 ⊆ ψ.target ∧
    (∀ x ∈ ψ.source, (x ∈ U ↔ BirthModel.flat s s' (ψ x) < 0) ∧
      (x ∈ V ↔ BirthModel.height s s' 0 (ψ x) < 0)) ∧
    ∀ x ∉ ψ.source, (x ∈ V ↔ x ∈ U)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A homeomorphism carries a bend of a birth to one. -/
theorem IsBirthBend.image {U V : Set M} (h : IsBirthBend U V) (e : M ≃ₜ M) :
    IsBirthBend (e '' U) (e '' V) := by
  obtain ⟨ψ, s, s', hs, hs', hne, hball, hin, hout⟩ := h
  have hmem : ∀ (S : Set M) x, x ∈ e '' S ↔ e.symm x ∈ S := fun S x =>
    Set.ext_iff.1 (e.image_eq_preimage_symm S) x
  exact ⟨e.symm.toOpenPartialHomeomorph.trans ψ, s, s', hs, hs', hne, by simpa using hball,
    fun x hx => by simpa only [hmem] using! hin _ (by simpa using hx),
    fun x hx => by simpa only [hmem] using hout _ (by simpa using hx)⟩

/-- `V` is the lower side of the regular zero level of a function, agrees with `U` outside a ball
of a chart in which `U` is a half-space, and on that level, inside the ball, two curves meet once
transversely, the first bounding a disc below and the second one above; and `V` is `U` bent as
by a birth. -/
def IsStabilisationSet (U V : Set M) : Prop :=
  ∃ (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (h : M → ℝ) (R : ℝ)
    (a b : SimpleClosedCurve (𝓡 3) M),
    φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M ∧ φ.target = univ ∧ 0 < R ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h ∧ (∀ x, h x = 0 → ¬IsCriticalPoint (𝓡 3) h x) ∧
      V = {x | h x < 0} ∧ (∀ x ∈ φ.source, x ∈ U ↔ φ x 0 < 0) ∧
      (∀ x, (x ∉ φ.source ∨ R ≤ ‖φ x‖) → (x ∈ V ↔ x ∈ U)) ∧
      a.range ⊆ centredChartBall φ R ∧ b.range ⊆ centredChartBall φ R ∧
      (∀ t, h (a t) = 0) ∧ (∀ t, h (b t) = 0) ∧
      (∃ s t, a s = b t ∧ a.range ∩ b.range = {a s} ∧
        LinearIndependent ℝ ![a.velocity s, b.velocity t]) ∧
      a.BoundsSmoothDiscIn (V ∩ centredChartBall φ R) ∧
      b.BoundsSmoothDiscIn ((closure V)ᶜ ∩ centredChartBall φ R) ∧ IsBirthBend U V

/-- A diffeomorphism carries a stabilisation to a stabilisation. -/
theorem IsStabilisationSet.image {U V : Set M} (h : IsStabilisationSet U V)
    (e : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) : IsStabilisationSet (e '' U) (e '' V) := by
  obtain ⟨φ, f, R, a, b, hφ, htgt, hR, hf, hreg, hV, hU, hout, ha, hb, hfa, hfb,
    ⟨s, t, hst, hmeet, hind⟩, hda, hdb, hbend⟩ := h
  set ψ := e.symm.toHomeomorph.toOpenPartialHomeomorph.trans φ
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M :=
    ψ.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hφ).comp e.symm.contMDiff.contMDiffOn fun x hx => hx.2)
      (e.contMDiff.comp_contMDiffOn
        ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono fun y hy => hy.1))
  have hmem : ∀ (S : Set M) (x : M), x ∈ e '' S ↔ e.symm x ∈ S := fun S x =>
    ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ (e.symm_apply_apply y).symm ▸ hy,
      fun hx => ⟨_, hx, e.apply_symm_apply x⟩⟩
  have hinj : Injective e := e.injective
  have hball : e '' centredChartBall φ R = centredChartBall ψ R := by
    ext x
    rw [hmem]
    simp [centredChartBall, ψ]
  have hd : ∀ {c : SimpleClosedCurve (𝓡 3) M} {W W' : Set M}, c.BoundsSmoothDiscIn W →
      e '' W ⊆ W' → (c.mapDiffeomorph e).BoundsSmoothDiscIn W' := by
    rintro c W W' ⟨d, hd, himm, hinj, hrim, hin⟩ hW
    refine ⟨e ∘ d, e.contMDiff.comp hd, fun z hz => ?_, e.injective.comp_injOn hinj, ?_, ?_⟩
    · rw [mfderiv_comp z (e.mdifferentiable (by simp) _) (hd.mdifferentiableAt (by simp))]
      exact ((e.mfderivToContinuousLinearEquiv (by simp) (d z)).injective).comp (himm z hz)
    · rw [image_comp, hrim, SimpleClosedCurve.range_mapDiffeomorph]
    · rw [image_comp]; exact (image_mono hin).trans hW
  refine ⟨ψ, f ∘ e.symm, R, a.mapDiffeomorph e, b.mapDiffeomorph e, hψ, ?_, hR,
    hf.comp e.symm.contMDiff, fun x hx hc => hreg _ hx
      ((isCriticalPoint_comp_diffeomorph_iff e.symm).1 hc), ?_, fun x hx => ?_, fun x hx => ?_,
    ?_, ?_, fun u => ?_, fun u => ?_, ⟨s, t, ?_, ?_, ?_⟩, hd hda ?_, hd hdb ?_,
    hbend.image e.toHomeomorph⟩
  · simp [ψ, htgt]
  · ext x; rw [hmem, hV]; rfl
  · rw [hmem]
    exact hU _ (by simpa [ψ] using hx)
  · rw [hmem, hmem]
    exact hout _ (by simpa [ψ] using hx)
  · rw [SimpleClosedCurve.range_mapDiffeomorph, ← hball]; exact image_mono ha
  · rw [SimpleClosedCurve.range_mapDiffeomorph, ← hball]; exact image_mono hb
  · simp [hfa]
  · simp [hfb]
  · simp [hst]
  · rw [SimpleClosedCurve.range_mapDiffeomorph, SimpleClosedCurve.range_mapDiffeomorph,
      ← image_inter hinj, hmeet, image_singleton]
    rfl
  · have hv : ∀ (c : SimpleClosedCurve (𝓡 3) M) u, (c.mapDiffeomorph e).velocity u =
        mfderiv (𝓡 3) (𝓡 3) e (c u) (c.velocity u) := fun c u => by
      change mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (e ∘ c.toFun) u (1 : ℝ) = _
      rw [mfderiv_comp u (e.contMDiff.mdifferentiableAt (by simp))
        (c.contMDiff_toFun.mdifferentiableAt (by simp))]
      rfl
    rw [hv a, hv b, show b t = a s from hst.symm]
    set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) e (a s)
    change LinearIndependent ℝ ![L (a.velocity s), L (b.velocity t)]
    rw [show ![L (a.velocity s), L (b.velocity t)] = L ∘ ![a.velocity s, b.velocity t] from
      funext fun i => by fin_cases i <;> rfl]
    exact hind.map' L.toLinearMap (LinearMap.ker_eq_bot.2
      (e.mfderivToContinuousLinearEquiv (by simp) (a s)).injective)
  · rw [image_inter hinj, hball]
  · rw [image_inter hinj, hball, image_compl_eq (show Bijective e from e.bijective),
      show e '' closure V = closure (e '' V) from e.toHomeomorph.image_closure V]

/-- A stabilisation of a set is moved to one of any set to which that set is moved. -/
theorem IsStabilisationSet.exists_of_isFlowMovable {U U' V : Set M} (h : IsStabilisationSet U V)
    (hU : IsFlowMovable 3 U U') : ∃ V', IsStabilisationSet U' V' ∧ IsFlowMovable 3 V V' := by
  induction hU with
  | refl => exact ⟨V, h, .refl⟩
  | tail _ hs ih =>
    obtain ⟨V', hV', hm⟩ := ih
    obtain ⟨ψ, Y, hY, hψ, rfl⟩ := hs
    exact ⟨ψ 1 '' V', hV'.image (hψ.timeDiffeo 1), hm.tail ⟨ψ, Y, hY, hψ, rfl⟩⟩

end Canon
