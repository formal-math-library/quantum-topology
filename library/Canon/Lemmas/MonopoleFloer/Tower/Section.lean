/-
Sections of the line bundle of a basepoint that do not vanish at reducible critical points.
-/
import Canon.Lemmas.MonopoleFloer.CriticalKinds
import Canon.Lemmas.MonopoleFloer.Tower.Classes
import Canon.Lemmas.MonopoleFloer.Tower.Eigenvectors
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.AtlasFunctions

/-!
# Linear sections

The integrals of the spinors of a phase atlas give sections of the line bundle of a basepoint that
are complex linear in the spinor.  Some of them vanish at no critical point.

## Main results

* `FurtherProofs.MonopoleKnot.PhaseAtlas.spinors_add_spinorSMul`: the integrals are complex linear
  in the spinor.
* `FurtherProofs.MonopoleKnot.PhaseAtlas.exists_forall_spinors_ne_zero`: an integral that vanishes
  at none of countably many pairs.
* `MonopoleFloer.HasOneZero.exists_linear_section`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ComplexConjugate
open Set Manifold MeasureTheory MonopoleFloer
open SeibergWitten (direction spinorSMul)

noncomputable section

namespace FurtherProofs.MonopoleKnot

namespace PhaseAtlas

open SeibergWitten

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (P : PhaseAtlas e) {he : IsLocalFrameOn (𝓡 3) Space ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
    ∀ x, u x ≠ 0)

include hu

/-- **The integrals of the spinors are complex linear** in the spinor. -/
theorem spinors_add_spinorSMul {U : Y → Fin P.card → ℍ[ℝ]} (hU : Continuous U)
    {b : Y → Fin 3 → ℝ} {φ η : Y → ℍ[ℝ]} (hφ : IsSmoothField (b, φ))
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η) (z : ℂ) :
    P.spinors he u U (b, fun y => φ y + spinorSMul (direction he u y) z (η y)) =
      P.spinors he u U (b, φ) + z * P.spinors he u U (b, η) := by
  have hi (k : Fin P.card) {V : Y → ℍ[ℝ]} (hV : Continuous V) {ψ : Y → ℍ[ℝ]}
      (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) : Integrable (fun y => P.weight k y *
        ⟪V y, spinorSMul (direction he u y) (P.factor k b y) (ψ y)⟫) (frameVolume e) :=
    integrable_frameVolume he ((P.contMDiff_weight k).continuous.mul (hV.inner
      ((P.isSmoothFunctionFamily_spinorSMul he (contMDiff_direction he u hu.1 hu.2) k
        (isSmoothFunctionFamily_const (P := ℝ) hφ.1)
          (isSmoothFunctionFamily_const hψ)).contMDiff 0).continuous))
  have h (k : Fin P.card) {V : Y → ℍ[ℝ]} (hV : Continuous V) :
      P.spinor he u k V (b, fun y => φ y + spinorSMul (direction he u y) z (η y)) =
        P.spinor he u k V (b, φ) +
          P.spinor he u k (fun y => spinorSMul (direction he u y) (conj z) (V y)) (b, η) := by
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
      (integral_add (hi k hV hφ.2) (hi k (continuous_spinorSMul (he := he) hu hV _) hη))
    simp only [spinorSMul_add, inner_add_right, mul_add, spinorSMul_comm _ _ z,
      inner_spinorSMul_right _ z]
  have hk (k : Fin P.card) : Continuous fun y => U y k := (continuous_apply k).comp hU
  have h1 := P.sum_spinor_eq (he := he) hu hU (conj z) (x := (b, η)) ⟨hφ.1, hη⟩
  have h2 := P.sum_spinor_eq (he := he) hu hU (Complex.I * conj z) (x := (b, η)) ⟨hφ.1, hη⟩
  simp only [← spinorSMul_spinorSMul (direction_sq_add_sq_add_sq he u (hu.2 _))] at h2
  refine Complex.ext ?_ ?_
  · simp only [spinors, h _ (hk _), Finset.sum_add_distrib, h1]
    simp
  · simp only [spinors, h _ (continuous_spinorSMul (he := he) hu (hk _) _), Finset.sum_add_distrib,
      h2]
    simp

variable [T2Space Y]

/-- **An integral that vanishes at none of countably many pairs** whose spinors are not zero. -/
theorem exists_forall_spinors_ne_zero {ι : Type*} [Countable ι] {x : ι → MonopoleFloer.Field Y}
    (hx : ∀ i, IsSmoothField (x i)) (h0 : ∀ i, (x i).2 ≠ 0) :
    ∃ U : C(Y, Fin P.card → ℍ[ℝ]), ∀ i, P.spinors he u U (x i) ≠ 0 := by
  choose L hL using fun i => P.exists_clm_spinors (he := he) hu (hx i)
  have h (i : ι) : Dense {U | L i U ≠ 0} := by
    refine interior_eq_empty_iff_dense_compl.1 (not_nonempty_iff_eq_empty.1 fun h1 => ?_)
    obtain ⟨U, hU⟩ := P.exists_spinors_eq (he := he) hu (hx i) (h0 i) 1
    have h2 : U ∈ (L i).ker :=
      (Submodule.eq_top_of_nonempty_interior' (L i).ker h1).symm ▸ Submodule.mem_top
    exact one_ne_zero (hU.symm.trans ((hL i U).symm.trans h2))
  obtain ⟨U, hU⟩ := (dense_iInter_of_isOpen
    (fun i => isOpen_ne_fun (L i).continuous continuous_const) h).nonempty
  exact ⟨U, fun i => hL i U ▸ mem_iInter.1 hU i⟩

end PhaseAtlas

end FurtherProofs.MonopoleKnot

namespace MonopoleFloer

open FurtherProofs.MonopoleKnot

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}

/-- **A section that is complex linear in the spinor** and does not vanish at the critical
points. -/
theorem HasOneZero.exists_linear_section (h : HasOneZero he u q a) (p : Y) :
    ∃ σ : BlownUp Y → ℂ, IsBasepointSection e (direction he u) p σ ∧
      (∀ b r φ η, IsSmoothField (b, φ) → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η → ∀ z : ℂ,
        σ ⟨b, r, fun y => φ y + spinorSMul (direction he u y) z (η y)⟩ =
          σ ⟨b, r, φ⟩ + z * σ ⟨b, r, η⟩) ∧
      ∀ c, IsCriticalPoint he u q c → σ c ≠ 0 := by
  have hu := And.intro h.contMDiff_field h.field_ne_zero
  obtain ⟨F⟩ := h.nonempty_diracBasis
  obtain ⟨P⟩ := nonempty_phaseAtlas he
  have hF (n : ℤ) : F.vector n ≠ 0 := fun hn => by simpa [hn] using F.integral_norm_sq n
  obtain ⟨U, hU⟩ := P.exists_forall_spinors_ne_zero (he := he) hu (x := fun n => (a, F.vector n))
    (fun n => ⟨h.contMDiff, F.contMDiff_vector n⟩) hF
  borelize Y
  let D : SliceDatum :=
    ⟨Y, e, he, u, h.contMDiff_field, h.field_ne_zero, q, h.isTame, univ, fun _ _ _ _ => trivial⟩
  obtain ⟨τ, hτ⟩ := D.exists_isBasepointFactor P p
  have hS := SliceDatum.isEquivariantFunction_spinors (D := D) P U
  let σ (c : BlownUp Y) : ℂ := τ (c.form, 0) * P.spinors he u U (c.form, c.spinor)
  have hσ : IsBasepointSection e (direction he u) p σ := by
    refine (isBasepointSection_direction_iff he u).2 ⟨fun c g hg hc => ?_, fun k G hG => ?_⟩
    · have h1 := hτ.apply_gaugeField (x := (c.form, 0)) ⟨hc.1, contMDiff_const⟩ hg
      rw [show gaugeField D.isLocalFrameOn D.field g (c.form, 0) =
        ((gaugeField he u g (c.form, c.spinor)).1, 0) from
          Prod.ext rfl (funext fun y => by simp [gaugeField, spinorSMul])] at h1
      refine (congrArg (τ ((gaugeField he u g (c.form, c.spinor)).1, 0) * ·)
        (hS.apply_gaugeField hc hg)).trans ?_
      rw [← mul_assoc, h1, mul_assoc]
    · exact (hτ.contDiff (z := fun t => ((G t).form, 0)) ⟨hG.1.1, contMDiff_const⟩).mul
        (hS.contDiff hG.1)
  have hl : ∀ b r φ η, IsSmoothField (b, φ) → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η → ∀ z : ℂ,
      σ ⟨b, r, fun y => φ y + spinorSMul (direction he u y) z (η y)⟩ =
        σ ⟨b, r, φ⟩ + z * σ ⟨b, r, η⟩ := fun b r φ η hφ hη z => by
    simp only [σ, P.spinors_add_spinorSMul (he := he) hu U.continuous hφ hη z]
    ring
  refine ⟨σ, hσ, hl, fun c hc h0 => ?_⟩
  obtain ⟨f, hf, hcf⟩ := h.exists_eq_sub c.form hc.1.1.1 (h.isCriticalPoint_iff.1 hc).2.2.1
  have hg := exp_mem_gaugeGroup hf (-1)
  set g : Y → ℂ := fun y => Complex.exp ((-1 * f y : ℝ) * Complex.I)
  have ha : (c.gauge (e := e) he u g).form = a := by
    refine (congrArg Prod.fst (gaugeField_exp (he := he) (u := u) hf (c.form, c.spinor)
      (-1))).trans (funext fun y => funext fun k => ?_)
    simp [orbitPath, hcf]
  obtain ⟨⟨h1, -, h2⟩, -, -, h3⟩ := h.isCriticalPoint_iff.1 (hc.gauge hu.1 hu.2 h.isTame hg)
  rw [ha] at h3
  obtain ⟨n, z, -, hn⟩ := F.exists_eq _ (c.gauge (e := e) he u g).spinor h1.2
    (fun h4 => by simp [h4] at h2) h3
  have h4 : σ (c.gauge (e := e) he u g) = 0 := by
    rw [((isBasepointSection_direction_iff he u).1 hσ).1 c g hg hc.1.1, h0, mul_zero]
  have h5 := P.spinors_add_spinorSMul (he := he) hu U.continuous (b := a) (φ := 0)
    ⟨h.contMDiff, contMDiff_const⟩ (F.contMDiff_vector n) z
  have h6 : P.spinors he u U (a, 0) = 0 := by
    simp [PhaseAtlas.spinors, PhaseAtlas.spinor, spinorSMul, Complex.ext_iff]
  simp only [Pi.zero_apply, zero_add, ← hn, h6] at h5
  have h7 : τ (a, 0) ≠ 0 := norm_ne_zero_iff.1 (by simp [hτ.norm_eq_one])
  simp only [σ, ha, h5, mul_eq_zero, h7, hU, or_false, false_or] at h4
  simp [hn, h4, spinorSMul] at h2

end MonopoleFloer
