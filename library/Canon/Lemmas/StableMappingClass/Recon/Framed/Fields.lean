/-
Tangent vectors in complex manifolds which depend on a parameter, and framings with vectors
constant in fibred charts.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Family.FibredChart
import Canon.Lemmas.StableMappingClass.Recon.Framed.LimitVectors
import Canon.Lemmas.StableMappingClass.Recon.Framed.Reparametrise
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Vectors depending on a parameter, holomorphic framings

Limits of tangent vectors are unique, and tangent vectors are carried by holomorphic maps and
multiplied by scalars continuously.  A framing is holomorphic when round each mark it is constant
in a fibred chart.  Near every parameter a ball family has one with prescribed vectors there.

## Main definitions

* `StableMappingClass.Recon.IsFibredChartAt B Φ`: a fibred chart of a ball family.
* `StableMappingClass.Recon.Framing.IsHolomorphic`.
* `StableMappingClass.Recon.Framing.scale`: a framing multiplied by constants.

## Main results

* `StableMappingClass.Recon.exists_isHolomorphic_framing`.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

section Tangent

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ω M] [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ω N]
  {α : Type*} {l : Filter α} {p : α → M} {w : α → E} {p₀ : M} {w₀ : E}

/-- Tangent vectors converge exactly when their points and their readings in a chart do. -/
theorem tendsto_tangent_iff :
    Tendsto (fun a => (⟨p a, w a⟩ : TangentBundle 𝓘(ℂ, E) M)) l (𝓝 ⟨p₀, w₀⟩) ↔
      Tendsto p l (𝓝 p₀) ∧ Tendsto
        (fun a => (trivializationAt E (TangentSpace 𝓘(ℂ, E)) p₀
          (⟨p a, w a⟩ : TangentBundle 𝓘(ℂ, E) M)).2) l
        (𝓝 (trivializationAt E (TangentSpace 𝓘(ℂ, E)) p₀
          (⟨p₀, w₀⟩ : TangentBundle 𝓘(ℂ, E) M)).2) :=
  (trivializationAt E (TangentSpace 𝓘(ℂ, E)) p₀).tendsto_nhds_iff
    (FiberBundle.mem_trivializationAt_proj_source (x := (⟨p₀, w₀⟩ : TangentBundle 𝓘(ℂ, E) M)))

/-- Scalars times tangent vectors converge to the product of the limits. -/
theorem tendsto_smul_tangent {c : α → ℂ} {c₀ : ℂ} (hc : Tendsto c l (𝓝 c₀))
    (h : Tendsto (fun a => (⟨p a, w a⟩ : TangentBundle 𝓘(ℂ, E) M)) l (𝓝 ⟨p₀, w₀⟩)) :
    Tendsto (fun a => (⟨p a, c a • w a⟩ : TangentBundle 𝓘(ℂ, E) M)) l (𝓝 ⟨p₀, c₀ • w₀⟩) := by
  obtain ⟨hp, hw⟩ := tendsto_tangent_iff.1 h
  set e := trivializationAt E (TangentSpace 𝓘(ℂ, E)) p₀
  have hlin : ∀ q ∈ e.baseSet, ∀ (b : ℂ) (v : E),
      (e (⟨q, b • v⟩ : TangentBundle 𝓘(ℂ, E) M)).2 =
        b • (e (⟨q, v⟩ : TangentBundle 𝓘(ℂ, E) M)).2 := fun q hq b v => (e.linear ℂ hq).map_smul b v
  have h0 : p₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p₀
  refine tendsto_tangent_iff.2 ⟨hp, ?_⟩
  rw [hlin p₀ h0]
  exact (hc.smul hw).congr' ((hp.eventually (e.open_baseSet.mem_nhds h0)).mono
    fun a ha => (hlin _ ha _ _).symm)

/-- Limits of tangent vectors are unique. -/
theorem eq_of_tendsto_tangent [T2Space M] [NeBot l] {p₁ : M} {w₁ : E}
    (h : Tendsto (fun a => (⟨p a, w a⟩ : TangentBundle 𝓘(ℂ, E) M)) l (𝓝 ⟨p₀, w₀⟩))
    (h' : Tendsto (fun a => (⟨p a, w a⟩ : TangentBundle 𝓘(ℂ, E) M)) l (𝓝 ⟨p₁, w₁⟩)) :
    p₀ = p₁ ∧ w₀ = w₁ := by
  obtain ⟨hp, hw⟩ := tendsto_tangent_iff.1 h
  obtain ⟨hp', hw'⟩ := tendsto_tangent_iff.1 h'
  obtain rfl := tendsto_nhds_unique hp hp'
  refine ⟨rfl, ?_⟩
  have h0 := tendsto_nhds_unique hw hw'
  set e := trivializationAt E (TangentSpace 𝓘(ℂ, E)) p₀
  have hm : p₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p₀
  exact (e.continuousLinearEquivAt ℂ p₀ hm).injective h0

/-- The scalars converge when the multiples of converging nonzero tangent vectors do. -/
theorem tendsto_of_smul_tangent {c : α → ℂ} {c₀ : ℂ} (hw₀ : w₀ ≠ 0)
    (h : Tendsto (fun a => (⟨p a, w a⟩ : TangentBundle 𝓘(ℂ, E) M)) l (𝓝 ⟨p₀, w₀⟩))
    (h' : Tendsto (fun a => (⟨p a, c a • w a⟩ : TangentBundle 𝓘(ℂ, E) M)) l
      (𝓝 ⟨p₀, c₀ • w₀⟩)) : Tendsto c l (𝓝 c₀) := by
  obtain ⟨hp, hw⟩ := tendsto_tangent_iff.1 h
  obtain ⟨-, hcw⟩ := tendsto_tangent_iff.1 h'
  set e := trivializationAt E (TangentSpace 𝓘(ℂ, E)) p₀
  have h0 : p₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p₀
  have hlin : ∀ q ∈ e.baseSet, ∀ (b : ℂ) (v : E),
      (e (⟨q, b • v⟩ : TangentBundle 𝓘(ℂ, E) M)).2 =
        b • (e (⟨q, v⟩ : TangentBundle 𝓘(ℂ, E) M)).2 :=
    fun q hq b v => (e.linear ℂ hq).map_smul b v
  have hne : (e (⟨p₀, w₀⟩ : TangentBundle 𝓘(ℂ, E) M)).2 ≠ 0 := fun hz =>
    hw₀ ((e.continuousLinearEquivAt ℂ p₀ h0).map_eq_zero_iff.1 hz)
  obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := ℂ) hne
  rw [hlin p₀ h0] at hcw
  have h1 := (f.continuous.tendsto _).comp hw
  have h2 := ((f.continuous.tendsto _).comp hcw).div h1 (by rw [hf]; exact one_ne_zero)
  rw [map_smul, hf, smul_eq_mul, mul_one, div_one] at h2
  refine h2.congr' ?_
  filter_upwards [hp.eventually (e.open_baseSet.mem_nhds h0),
    h1.eventually_ne (b₂ := (0 : ℂ)) (by rw [hf]; exact one_ne_zero)] with a ha ha'
  simp only [Pi.div_apply, comp_apply, hlin _ ha, map_smul, smul_eq_mul] at ha' ⊢
  exact mul_div_cancel_right₀ _ ha'

/-- A holomorphic map carries converging tangent vectors to converging ones. -/
theorem tendsto_tangentMap [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] {f : M → N}
    {U : Set M} (hU : IsOpen U) (hf : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, F) f U) (hp₀ : p₀ ∈ U)
    (h : Tendsto (fun a => (⟨p a, w a⟩ : TangentBundle 𝓘(ℂ, E) M)) l (𝓝 ⟨p₀, w₀⟩)) :
    Tendsto (fun a => (⟨f (p a), mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) f (p a) (w a)⟩ :
      TangentBundle 𝓘(ℂ, F) N)) l (𝓝 ⟨f p₀, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) f p₀ w₀⟩) :=
  (continuousAt_tangentMap hU hf (p := ⟨p₀, w₀⟩) hp₀).tendsto.comp h

end Tangent

variable {g n d : ℕ} {B : BallFamilyData g n d}

/-- A fibred chart of a ball family: holomorphic both ways, with the projection as second
coordinate. -/
structure IsFibredChartAt (B : BallFamilyData g n d)
    (Φ : OpenPartialHomeomorph B.total (ℂ × (Fin d → ℂ))) : Prop where
  snd_eq : ∀ y ∈ Φ.source, (Φ y).2 = B.proj y
  mdifferentiableOn : MDifferentiableOn 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) Φ Φ.source
  mdifferentiableOn_symm :
    MDifferentiableOn 𝓘(ℂ, ℂ × (Fin d → ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ) Φ.symm Φ.target

/-- A framing is holomorphic when round every mark it is constant in a fibred chart. -/
def Framing.IsHolomorphic (v : Framing B) : Prop :=
  ∀ (j : Fin n) (b : BallBase d), ∃ Φ, IsFibredChartAt B Φ ∧
    B.incl b ((B.curve b).mark j) ∈ Φ.source ∧
    ∀ᶠ b' in 𝓝 b, mfderiv 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) (Φ ∘ B.incl b') ((B.curve b').mark j)
      (v.vector b' j) = ((1 : ℂ), (0 : Fin d → ℂ))

/-- The marks move continuously in the total space. -/
theorem BallFamilyData.continuous_incl_mark (B : BallFamilyData g n d) (j : Fin n) :
    Continuous fun b : BallBase d => B.incl b ((B.curve b).mark j) := by
  simp only [(B.isFibre_incl _).2.2.2.2 j]
  exact (B.isSection_sect j).1.continuousOn.comp_continuous continuous_subtype_val fun b => b.2

namespace IsFibredChartAt

variable {Φ : OpenPartialHomeomorph B.total (ℂ × (Fin d → ℂ))} (hΦ : IsFibredChartAt B Φ)
  {b : BallBase d} {y : (B.curve b).carrier}
include hΦ

/-- A tangent vector of a fibre from its reading in a fibred chart. -/
theorem mfderiv_symm_apply (hy : B.incl b y ∈ Φ.source) (v : ℂ) :
    mfderiv 𝓘(ℂ, ℂ × (Fin d → ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ) Φ.symm (Φ (B.incl b y))
        (mfderiv 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) (Φ ∘ B.incl b) y v) =
      mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.incl b) y v := by
  have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) (Φ ∘ B.incl b) y :=
    ((hΦ.mdifferentiableOn _ hy).mdifferentiableAt (Φ.open_source.mem_nhds hy)).comp y
      ((B.isFibre_incl b).1 y)
  have hs : MDifferentiableAt 𝓘(ℂ, ℂ × (Fin d → ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ) Φ.symm
      ((Φ ∘ B.incl b) y) :=
    (hΦ.mdifferentiableOn_symm _ (Φ.map_source hy)).mdifferentiableAt
      (Φ.open_target.mem_nhds (Φ.map_source hy))
  have he : Φ.symm ∘ Φ ∘ B.incl b =ᶠ[𝓝 y] B.incl b :=
    ((B.isFibre_incl b).1.continuous.continuousAt.preimage_mem_nhds
      (Φ.open_source.mem_nhds hy) |> eventuallyEq_of_mem) fun x hx => Φ.left_inv hx
  exact (mfderiv_comp_apply y hs hd v).symm.trans (DFunLike.congr_fun he.mfderiv_eq v)

/-- Some vector of the fibre reads `(1, 0)`. -/
theorem exists_vector (hy : B.incl b y ∈ Φ.source) :
    ∃ v : ℂ, v ≠ 0 ∧ mfderiv 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) (Φ ∘ B.incl b) y v =
      ((1 : ℂ), (0 : Fin d → ℂ)) := by
  let D : ℂ →L[ℂ] ℂ × (Fin d → ℂ) := mfderiv 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) (Φ ∘ B.incl b) y
  have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) (Φ ∘ B.incl b) y :=
    ((hΦ.mdifferentiableOn _ hy).mdifferentiableAt (Φ.open_source.mem_nhds hy)).comp y
      ((B.isFibre_incl b).1 y)
  have hinj : Injective D := fun u v h => by
    refine (B.isFibre_incl b).2.2.1 y ?_
    rw [← hΦ.mfderiv_symm_apply hy u, ← hΦ.mfderiv_symm_apply hy v]
    exact congrArg _ h
  have hsnd : ∀ u, (D u).2 = 0 := fun u => by
    have he : (fun x => ((Φ ∘ B.incl b) x).2) =ᶠ[𝓝 y] fun _ => (b : Fin d → ℂ) :=
      ((B.isFibre_incl b).1.continuous.continuousAt.preimage_mem_nhds
        (Φ.open_source.mem_nhds hy) |> eventuallyEq_of_mem) fun x hx => by
        simp only [comp_apply, hΦ.snd_eq _ hx, B.proj_incl]
    have h := mfderiv_comp_apply y
      (ContinuousLinearMap.snd ℂ ℂ (Fin d → ℂ)).mdifferentiableAt hd u
    rw [ContinuousLinearMap.mfderiv_eq] at h
    refine h.symm.trans ?_
    refine (DFunLike.congr_fun (he.mfderiv_eq.trans mfderiv_const) u).trans ?_
    rfl
  have ha : (D 1).1 ≠ 0 := fun h =>
    one_ne_zero (hinj ((Prod.ext h (hsnd 1) : D 1 = 0).trans D.map_zero.symm))
  refine ⟨(D 1).1⁻¹, inv_ne_zero ha, ?_⟩
  change D (D 1).1⁻¹ = _
  have h : D ((D 1).1⁻¹ • (1 : ℂ)) = (D 1).1⁻¹ • D 1 := D.map_smul _ _
  rw [smul_eq_mul, mul_one] at h
  rw [h]
  exact Prod.ext (inv_mul_cancel₀ ha) (by rw [Prod.smul_snd, hsnd, smul_zero])

end IsFibredChartAt

/-- Vectors constant in fibred charts vary continuously in the total space. -/
theorem continuous_of_eventually_constant {u : BallBase d → ℂ} {j : Fin n}
    (h : ∀ b, ∃ Φ, IsFibredChartAt B Φ ∧ B.incl b ((B.curve b).mark j) ∈ Φ.source ∧
      ∀ᶠ b' in 𝓝 b, mfderiv 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) (Φ ∘ B.incl b') ((B.curve b').mark j)
        (u b') = ((1 : ℂ), (0 : Fin d → ℂ))) :
    Continuous fun b : BallBase d =>
      (⟨B.incl b ((B.curve b).mark j), mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.incl b)
        ((B.curve b).mark j) (u b)⟩ : TangentBundle 𝓘(ℂ, Fin (d + 1) → ℂ) B.total) := by
  refine continuous_iff_continuousAt.2 fun b => ?_
  obtain ⟨Φ, hΦ, hb, hev⟩ := h b
  have hsrc : ∀ᶠ b' in 𝓝 b, B.incl b' ((B.curve b').mark j) ∈ Φ.source :=
    (B.continuous_incl_mark j).continuousAt.eventually_mem (Φ.open_source.mem_nhds hb)
  have hc : Tendsto (fun b' : BallBase d => Φ (B.incl b' ((B.curve b').mark j))) (𝓝 b)
      (𝓝 (Φ (B.incl b ((B.curve b).mark j)))) :=
    (Φ.continuousAt hb).tendsto.comp (B.continuous_incl_mark j).continuousAt
  have hT : Tendsto (fun b' : BallBase d => (⟨Φ (B.incl b' ((B.curve b').mark j)),
      ((1 : ℂ), (0 : Fin d → ℂ))⟩ : TangentBundle 𝓘(ℂ, ℂ × (Fin d → ℂ)) (ℂ × (Fin d → ℂ))))
      (𝓝 b) (𝓝 ⟨Φ (B.incl b ((B.curve b).mark j)), ((1 : ℂ), (0 : Fin d → ℂ))⟩) := by
    refine tendsto_tangent_iff.2 ⟨hc, ?_⟩
    simp only [trivializationAt_model_space_apply]
    exact tendsto_const_nhds
  have h2 := tendsto_tangentMap Φ.open_target hΦ.mdifferentiableOn_symm (Φ.map_source hb) hT
  have he : ∀ b' : BallBase d, B.incl b' ((B.curve b').mark j) ∈ Φ.source →
      mfderiv 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) (Φ ∘ B.incl b') ((B.curve b').mark j)
        (u b') = ((1 : ℂ), (0 : Fin d → ℂ)) →
      (⟨Φ.symm (Φ (B.incl b' ((B.curve b').mark j))),
        mfderiv 𝓘(ℂ, ℂ × (Fin d → ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ) Φ.symm
          (Φ (B.incl b' ((B.curve b').mark j))) ((1 : ℂ), (0 : Fin d → ℂ))⟩ :
        TangentBundle 𝓘(ℂ, Fin (d + 1) → ℂ) B.total) =
      ⟨B.incl b' ((B.curve b').mark j), mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.incl b')
        ((B.curve b').mark j) (u b')⟩ := fun b' hb' hu => by
    rw [← hu, hΦ.mfderiv_symm_apply hb', Φ.left_inv hb']
  rw [he b hb hev.self_of_nhds] at h2
  exact h2.congr' ((hsrc.and hev).mono fun b' h' => he b' h'.1 h'.2)

/-- A framing multiplied by constants at the marks. -/
def Framing.scale (v : Framing B) (t : Fin n → ℂˣ) : Framing B where
  vector b j := t j * v.vector b j
  vector_ne b j := mul_ne_zero (t j).ne_zero (v.vector_ne b j)
  continuous_vector j := continuous_iff_continuousAt.2 fun b => by
    have h := tendsto_smul_tangent (M := B.total) (c := fun _ : BallBase d => (t j : ℂ))
      tendsto_const_nhds ((v.continuous_vector j).continuousAt (x := b))
    have e : ∀ b' : BallBase d, mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.incl b')
        ((B.curve b').mark j) ((t j : ℂ) * v.vector b' j) =
        (t j : ℂ) • (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.incl b') ((B.curve b').mark j)
          (v.vector b' j)) := fun b' =>
      (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.incl b') ((B.curve b').mark j)).map_smul
        (t j : ℂ) (v.vector b' j)
    simp only [ContinuousAt, e]
    exact h

/-- The classes of a scaled framing. -/
@[simp] theorem Framing.classMap_scale (v : Framing B) (t : Fin n → ℂˣ) (b : BallBase d) :
    (v.scale t).classMap b = t • v.classMap b :=
  rfl

/-- A scaled holomorphic framing is holomorphic. -/
theorem Framing.IsHolomorphic.scale {v : Framing B} (hv : v.IsHolomorphic) (t : Fin n → ℂˣ) :
    (v.scale t).IsHolomorphic := fun j b => by
  obtain ⟨Φ, hΦ, hb, hev⟩ := hv j b
  set L : (ℂ × (Fin d → ℂ)) ≃L[ℂ] ℂ × (Fin d → ℂ) :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (t j : ℂ)⁻¹ (inv_ne_zero (t j).ne_zero))).prodCongr
      (ContinuousLinearEquiv.refl ℂ _)
  have hLm : MDifferentiable 𝓘(ℂ, ℂ × (Fin d → ℂ)) 𝓘(ℂ, ℂ × (Fin d → ℂ)) L :=
    L.toContinuousLinearMap.mdifferentiable
  refine ⟨Φ.transHomeomorph L.toHomeomorph, ⟨fun y hy => hΦ.snd_eq y hy,
    hLm.comp_mdifferentiableOn hΦ.mdifferentiableOn, hΦ.mdifferentiableOn_symm.comp
      L.symm.toContinuousLinearMap.mdifferentiable.mdifferentiableOn fun _ h => h⟩, hb, ?_⟩
  filter_upwards [hev, (B.continuous_incl_mark j).continuousAt.eventually_mem
    (Φ.open_source.mem_nhds hb)] with b' hb' hs
  have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) (Φ ∘ B.incl b') ((B.curve b').mark j) :=
    ((hΦ.mdifferentiableOn _ hs).mdifferentiableAt (Φ.open_source.mem_nhds hs)).comp _
      ((B.isFibre_incl b').1 _)
  let D : ℂ →L[ℂ] ℂ × (Fin d → ℂ) :=
    mfderiv 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) (Φ ∘ B.incl b') ((B.curve b').mark j)
  have hD : D ((t j : ℂ) * v.vector b' j) = (t j : ℂ) • ((1 : ℂ), (0 : Fin d → ℂ)) :=
    (D.map_smul (t j : ℂ) (v.vector b' j)).trans (congrArg _ hb')
  change mfderiv 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) (L.toContinuousLinearMap ∘ (Φ ∘ B.incl b'))
    ((B.curve b').mark j) ((t j : ℂ) * v.vector b' j) = _
  refine (mfderiv_comp_apply _ L.toContinuousLinearMap.mdifferentiableAt hd _).trans ?_
  rw [ContinuousLinearMap.mfderiv_eq]
  refine (congrArg L hD).trans (Prod.ext ?_ ?_)
  · change (t j : ℂ)⁻¹ • ((t j : ℂ) • (1 : ℂ)) = 1
    rw [inv_smul_smul₀ (t j).ne_zero]
  · change (t j : ℂ) • (0 : Fin d → ℂ) = 0
    rw [smul_zero]

/-- A fibred chart restricts to the family over a smaller ball. -/
theorem IsFibredChartAt.exists_restrict {Φ : OpenPartialHomeomorph B.total (ℂ × (Fin d → ℂ))}
    (hΦ : IsFibredChartAt B Φ) {c : Fin d → ℂ} {r : ℝ} (hr : 0 < r) (hsub : ball c r ⊆ ball 0 1) :
    ∃ Ψ, IsFibredChartAt (B.restrict hr hsub) Ψ ∧
      ∀ x : B.overBall c r, (x : B.total) ∈ Φ.source → x ∈ Ψ.source := by
  by_cases hne : Nonempty (B.overBall c r)
  swap
  · obtain ⟨x, hx⟩ : ∃ x : B.total, x ∈ B.overBall c r := by
      obtain ⟨q⟩ := (B.curve (ballShift hr hsub (ballCentre d))).connected.toNonempty
      obtain ⟨y, -⟩ := Quot.exists_rep q
      exact ⟨_, B.incl_mem_overBall hr hsub _ y⟩
    exact absurd ⟨⟨x, hx⟩⟩ hne
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  set A : (ℂ × (Fin d → ℂ)) ≃ₜ ℂ × (Fin d → ℂ) :=
    { toFun := fun p => (p.1, (r : ℂ)⁻¹ • (p.2 - c))
      invFun := fun p => (p.1, c + (r : ℂ) • p.2)
      left_inv := fun p => Prod.ext rfl (by simp [smul_inv_smul₀ hr0])
      right_inv := fun p => Prod.ext rfl (by simp [-Complex.coe_smul, inv_smul_smul₀ hr0])
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hA : MDifferentiable 𝓘(ℂ, ℂ × (Fin d → ℂ)) 𝓘(ℂ, ℂ × (Fin d → ℂ)) A :=
    (differentiable_fst.prodMk
      ((differentiable_snd.sub_const c).fun_const_smul ((r : ℂ)⁻¹))).mdifferentiable
  have hA' : MDifferentiable 𝓘(ℂ, ℂ × (Fin d → ℂ)) 𝓘(ℂ, ℂ × (Fin d → ℂ)) A.symm :=
    (differentiable_fst.prodMk
      ((differentiable_snd.fun_const_smul (r : ℂ)).const_add c)).mdifferentiable
  set Φ' := Φ.subtypeRestr hne
  refine ⟨Φ'.transHomeomorph A, ⟨fun y hy => ?_, ?_, fun p hp => ?_⟩, fun x hx => ?_⟩
  · exact congrArg (fun w : Fin d → ℂ => (r : ℂ)⁻¹ • (w - c))
      (hΦ.snd_eq _ ((Φ.subtypeRestr_source hne).subset hy))
  · exact hA.comp_mdifferentiableOn (hΦ.mdifferentiableOn.comp
      (contMDiff_subtype_val.mdifferentiable one_ne_zero).mdifferentiableOn
      (Φ.subtypeRestr_source hne).subset)
  · have h : MDifferentiableOn 𝓘(ℂ, ℂ × (Fin d → ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ)
        (fun q => Φ.symm (A.symm q)) (Φ'.transHomeomorph A).target :=
      hΦ.mdifferentiableOn_symm.comp hA'.mdifferentiableOn
        fun q hq => Φ.subtypeRestr_target_subset hne hq
    exact mdifferentiableWithinAt_opens_iff.1 ((h p hp).congr
      (fun q hq => Φ.subtypeRestr_symm_apply hne hq) (Φ.subtypeRestr_symm_apply hne hp))
  · exact (Φ.subtypeRestr_source hne).symm.subset hx

/-- Near every parameter a ball family has a holomorphic framing with prescribed vectors there. -/
theorem exists_isHolomorphic_framing (B : BallFamilyData g n d) (b₀ : BallBase d)
    (a : Fin n → ℂ) (ha : ∀ j, a j ≠ 0) :
    ∃ (r : ℝ) (hr : 0 < r) (hsub : ball (b₀ : Fin d → ℂ) r ⊆ ball 0 1)
      (v : Framing (B.restrict hr hsub)), v.IsHolomorphic ∧
        ballShift hr hsub (ballCentre d) = b₀ ∧ v.vector (ballCentre d) = a := by
  choose Φ hmem _ _ hsnd hd hd' using fun j => Moduli.exists_fibredChart isOpen_univ
    B.mdifferentiable_proj.mdifferentiableOn (mem_univ (B.incl b₀ ((B.curve b₀).mark j)))
    (B.surjective_mfderiv _) (by simp)
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 fun j =>
    (B.continuous_incl_mark j).continuousAt.eventually_mem ((Φ j).open_source.mem_nhds (hmem j)))
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.1 isOpen_ball _ b₀.2
  have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  have hsub : ball (b₀ : Fin d → ℂ) (min r₁ r₂) ⊆ ball 0 1 :=
    (ball_subset_ball (min_le_right _ _)).trans hball₂
  choose Ψ hΨ hsrc using fun j =>
    (⟨hsnd j, hd j, hd' j⟩ : IsFibredChartAt B (Φ j)).exists_restrict hr hsub
  have hmark : ∀ (b : BallBase d) (j : Fin n), (B.restrict hr hsub).incl b
      (((B.restrict hr hsub).curve b).mark j) ∈ (Ψ j).source := fun b j =>
    hsrc j _ (hball (ballShift hr hsub b)
      (mem_ball.2 ((mem_ball.1 (ballShift_mem hr hsub b)).trans_le (min_le_left _ _))) j)
  choose u hu hu' using fun b j => (hΨ j).exists_vector (hmark b j)
  set v : Framing (B.restrict hr hsub) :=
    ⟨u, hu, fun j => continuous_of_eventually_constant fun b =>
      ⟨Ψ j, hΨ j, hmark b j, Eventually.of_forall fun b' => hu' b' j⟩⟩
  have hv : v.IsHolomorphic := fun j b =>
    ⟨Ψ j, hΨ j, hmark b j, Eventually.of_forall fun b' => hu' b' j⟩
  refine ⟨_, hr, hsub, v.scale fun j => Units.mk0 (a j / u (ballCentre d) j)
    (div_ne_zero (ha j) (hu _ j)), hv.scale _, Subtype.ext ?_, funext fun j => ?_⟩
  · change (b₀ : Fin d → ℂ) + _ • (0 : Fin d → ℂ) = b₀
    rw [smul_zero, add_zero]
  · change a j / u (ballCentre d) j * u (ballCentre d) j = a j
    exact div_mul_cancel₀ _ (hu _ j)

end StableMappingClass.Recon
