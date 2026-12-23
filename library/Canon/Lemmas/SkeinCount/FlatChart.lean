/-
Charts of the flat brane.
-/
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.SkeinCount.Adapted.Chain
import Canon.Lemmas.SkeinCount.FlatBrane
import Canon.Lemmas.SkeinCount.FlatChain

/-!
# Charts of the flat brane

Maps which open a neighbourhood of the origin to `ℂ³` and respect the real space, the chain and the
direction of the field are charts of the flat brane.

## Main definitions and results

* `SkeinsOnBranes.Flat.IsOpening`: such maps.
* `SkeinsOnBranes.Flat.IsOpening.isAdaptedChart`: they identify the neighbourhood with the model.
-/

open Filter Module Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.Flat

/-- The map `Φ` **opens** the neighbourhood `U` of the origin to the whole space, with the inverse
`Ψ`: it is the identity to first order at the origin, and it respects the real space, the chain and
the direction of the field.  So `U` contains the whole real lines of this direction that it meets, as
a cylinder does. -/
structure IsOpening (U : Set (Fin 3 → ℂ)) (Φ Ψ : (Fin 3 → ℂ) → Fin 3 → ℂ) : Prop where
  isOpen : IsOpen U
  zero_mem : 0 ∈ U
  contDiffAt : ∀ x ∈ U, ContDiffAt ℝ ∞ Φ x
  contDiff_inverse : ContDiff ℝ ∞ Ψ
  inverse_mem : ∀ y, Ψ y ∈ U
  inverse_apply : ∀ x ∈ U, Ψ (Φ x) = x
  apply_inverse : ∀ y, Φ (Ψ y) = y
  hasFDerivAt_zero : HasFDerivAt Φ (ContinuousLinearMap.id ℝ (Fin 3 → ℂ)) 0
  isReal_iff : ∀ x ∈ U, (∀ k, (Φ x k).im = 0) ↔ ∀ k, (x k).im = 0
  chain_iff : ∀ x ∈ U, (Φ x 0).im = 0 ∧ (Φ x 1).im = 0 ↔ (x 0).im = 0 ∧ (x 1).im = 0
  apply_line : ∀ m, real m ∈ U → ∃ r : ℝ, r ≠ 0 ∧
    ∀ t : ℝ, Φ (real (m + t • field)) = Φ (real m) + t • (Pi.single 2 (r : ℂ) : Fin 3 → ℂ)

namespace IsOpening

variable {U : Set (Fin 3 → ℂ)} {Φ Ψ : (Fin 3 → ℂ) → Fin 3 → ℂ} (h : IsOpening U Φ Ψ)

include h

theorem isPreconnected : IsPreconnected U := by
  rw [show U = range Ψ from Set.ext fun x =>
    ⟨fun hx => ⟨Φ x, h.inverse_apply x hx⟩, fun ⟨y, hy⟩ => hy ▸ h.inverse_mem y⟩]
  exact isPreconnected_range h.contDiff_inverse.continuous

theorem injective_fderiv {x : Fin 3 → ℂ} (hx : x ∈ U) : Function.Injective (fderiv ℝ Φ x) := by
  have h1 := ((h.contDiff_inverse.differentiable (by simp)) (Φ x)).hasFDerivAt.comp x
    ((h.contDiffAt x hx).differentiableAt (by simp)).hasFDerivAt
  have h2 := (((eventuallyEq_of_mem (h.isOpen.mem_nhds hx) h.inverse_apply :
    Ψ ∘ Φ =ᶠ[𝓝 x] id)).hasFDerivAt_iff.1 h1).unique (hasFDerivAt_id x)
  exact Function.LeftInverse.injective (g := fderiv ℝ Ψ (Φ x)) (DFunLike.congr_fun h2)

/-- The map on the real space. -/
theorem preservesAt_real {m : EuclideanSpace ℝ (Fin 3)} (hm : real m ∈ U) :
    (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 3 → ℝ) (realFrame 3).orientation)
      (fun m' k => (Φ (real m') k).re) m := by
  let f : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ := fun m' k => (Φ (real m') k).re
  let D := real ⁻¹' U
  have hD : IsOpen D := h.isOpen.preimage real.continuous
  have hpre : IsPreconnected D := by
    let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y =>
      WithLp.toLp 2 fun k => (Ψ (real y) k).re
    have hg (y) : real (g y) = Ψ (real y) := by
      have h1 := (h.isReal_iff _ (h.inverse_mem (real y))).1 fun k => by
        rw [h.apply_inverse]
        exact Complex.ofReal_im _
      exact funext fun k => Complex.ext rfl (h1 k).symm
    have he : D = range g := by
      ext m'
      constructor
      · intro hm'
        obtain ⟨y, hy⟩ := mem_range_real.2 ((h.isReal_iff _ hm').2 fun k => Complex.ofReal_im _)
        exact ⟨y, real_injective (by rw [hg, hy, h.inverse_apply _ hm'])⟩
      · rintro ⟨y, rfl⟩
        show real (g y) ∈ U
        exact (hg y).symm ▸ h.inverse_mem _
    rw [he]
    refine isPreconnected_range ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_))
    exact Complex.continuous_re.comp ((continuous_apply k).comp
      (h.contDiff_inverse.continuous.comp real.continuous))
  have hΦ {m'} (hm' : m' ∈ D) : ContDiffAt ℝ ∞ (fun y => Φ (real y)) m' :=
    (h.contDiffAt _ hm').comp m' real.contDiff.contDiffAt
  have hf {m'} (hm' : m' ∈ D) : ContDiffAt ℝ ∞ f m' := contDiffAt_pi.2 fun k =>
    Complex.reCLM.contDiff.contDiffAt.comp m' (contDiffAt_pi.1 (hΦ hm') k)
  have hinj {m'} (hm' : m' ∈ D) : Function.Injective (fderiv ℝ f m') := by
    have h1 := ((hΦ hm').differentiableAt (by simp)).hasFDerivAt
    have h2 := ((h.contDiffAt _ hm').differentiableAt (by simp)).hasFDerivAt.comp m'
      real.hasFDerivAt
    have him (v k) : (fderiv ℝ (fun y => Φ (real y)) m' v k).im = 0 := by
      have h3 := Complex.imCLM.hasFDerivAt.comp m' ((hasFDerivAt_pi'.1 h1) k)
      have h4 : (fun y => (Φ (real y) k).im) =ᶠ[𝓝 m'] fun _ => (0 : ℝ) :=
        eventuallyEq_of_mem (hD.mem_nhds hm') fun y hy =>
          (h.isReal_iff _ hy).2 (fun k => Complex.ofReal_im _) k
      exact DFunLike.congr_fun ((h4.hasFDerivAt_iff.1 h3).unique (hasFDerivAt_const _ _)) v
    have hre (v k) : fderiv ℝ f m' v k = (fderiv ℝ (fun y => Φ (real y)) m' v k).re := by
      have h3 := Complex.reCLM.hasFDerivAt.comp m' ((hasFDerivAt_pi'.1 h1) k)
      have h4 := (hasFDerivAt_pi'.1 ((hf hm').differentiableAt (by simp)).hasFDerivAt) k
      exact DFunLike.congr_fun (h4.unique h3) v
    intro v w hvw
    refine real_injective (h.injective_fderiv hm' ?_)
    have h3 : fderiv ℝ (fun y => Φ (real y)) m' v = fderiv ℝ (fun y => Φ (real y)) m' w :=
      funext fun k => Complex.ext (by rw [← hre, ← hre, hvw]) (by rw [him, him])
    rwa [h1.unique h2] at h3
  refine Manifold.Orientation.PreservesAt.of_isPreconnected hpre
    (fun m' hm' => ((hf hm').of_le (by simp)).contMDiffAt) (fun m' hm' => ?_)
    (x₀ := 0) (show real 0 ∈ U from (map_zero real).symm ▸ h.zero_mem) ?_ hm
  · rw [mfderiv_eq_fderiv]
    exact ⟨hinj hm', (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)
      (f := (fderiv ℝ f m').toLinearMap)).1 (hinj hm')⟩
  · obtain ⟨A, hA, hA'⟩ := preservesAt_coordinates 0
    refine ⟨A, fun v => (hA v).trans ?_, hA'⟩
    have h1 : HasFDerivAt f ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] Fin 3 → ℝ)) 0 := by
      have h2 : HasFDerivAt Φ (ContinuousLinearMap.id ℝ (Fin 3 → ℂ)) (real 0) := by
        rw [map_zero]
        exact h.hasFDerivAt_zero
      refine hasFDerivAt_pi'.2 fun k => (Complex.reCLM.hasFDerivAt.comp 0
        (((hasFDerivAt_pi'.1 h2) k).comp 0 real.hasFDerivAt)).congr_fderiv ?_
      ext v
      simp [real_apply]
    rw [h1.hasMFDerivAt.mfderiv]
    exact DFunLike.congr_fun ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] Fin 3 → ℝ).hasFDerivAt.hasMFDerivAt.mfderiv) v

/-- Such a map is an adapted chart of the flat brane. -/
theorem isAdaptedChart (s : ℝ) : brane.IsAdaptedChart s U Φ := by
  refine BraneFamily.IsPointChart.isAdaptedChart ⟨h.isOpen,
    ⟨fun _ _ => mem_univ _, fun x hx y hy hxy => ?_,
      fun y _ => ⟨Ψ y, h.inverse_mem y, h.apply_inverse y⟩⟩,
    fun x hx => (h.contDiffAt x hx).contMDiffAt.contMDiffWithinAt, fun x hx => ?_,
    fun x hx => mem_range_real.trans (h.isReal_iff x hx).symm,
    fun m hm => ?_, fun w hw => ?_, fun x hx hx' h0 h1 => ?_⟩ fun m hm => h.preservesAt_real hm
  · rw [← h.inverse_apply x hx, hxy, h.inverse_apply y hy]
  · refine Manifold.Orientation.PreservesAt.of_isPreconnected h.isPreconnected
      (fun y hy => ((h.contDiffAt y hy).of_le (by simp)).contMDiffAt) (fun y hy => ?_)
      (x₀ := 0) h.zero_mem ?_ hx
    · rw [mfderiv_eq_fderiv]
      exact ⟨h.injective_fderiv hy,
        (LinearMap.injective_iff_surjective (f := (fderiv ℝ Φ y).toLinearMap)).1
          (h.injective_fderiv hy)⟩
    · refine ⟨LinearEquiv.refl ℝ (Fin 3 → ℂ), fun v => ?_,
        Manifold.Orientation.reindex_finCongr_map_refl (E := Fin 3 → ℂ) _ _⟩
      rw [mfderiv_eq_fderiv, h.hasFDerivAt_zero.fderiv]
      rfl
  · obtain ⟨r, hr, hline⟩ := h.apply_line m hm
    refine ⟨r, hr, ?_⟩
    have h1 := ((h.contDiffAt _ hm).differentiableAt (by simp)).hasFDerivAt.comp m real.hasFDerivAt
    have h2 : HasLineDerivAt ℝ (Φ ∘ real) (Pi.single 2 (r : ℂ) : Fin 3 → ℂ) m field := by
      show HasDerivAt (fun t : ℝ => Φ (real (m + t • field))) _ 0
      simp only [hline]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (Pi.single 2 (r : ℂ) : Fin 3 → ℂ)).const_add (Φ (real m))
    exact (DFunLike.congr_fun h1.hasMFDerivAt.mfderiv _).trans ((h1.hasLineDerivAt field).unique h2)
  · obtain ⟨h0, h1⟩ := (h.chain_iff _ hw).2 (im_chainMap w)
    exact ⟨h0, h1, rfl, injective_mfderiv_chainMap w⟩
  · obtain ⟨h2, h3⟩ := (h.chain_iff x hx).1 ⟨h0, h1⟩
    exact existsUnique_chainMap hx' h2 h3

end IsOpening

end SkeinsOnBranes.Flat
