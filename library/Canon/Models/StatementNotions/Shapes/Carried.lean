/-
Diagrams carried by diffeomorphisms that fix the unit sphere.
-/
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Canon.Models.StatementNotions.Shapes.Compose
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Carried diagrams

An orientation-preserving diffeomorphism of `ℝ⁴` that fixes the unit sphere and keeps the closed
ball carries a diagram to a diagram, with the same value: its differential turns no outward
vector inwards.

## Main results

* `Lasagna.Diagram.exists_carried`: the carried diagram.
* `Lasagna.Theory.totalMap_eq_of_carried`: a diagram with one ball fixed by the diffeomorphism has
  the map of the carried one.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Filter

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A diffeomorphism that fixes the sphere and keeps the ball keeps vectors outward. -/
theorem inner_fderiv_pos_of_fixed (f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4)
    (hball : f '' closedBall 0 1 = closedBall 0 1) (hfix : ∀ p ∈ sphere (0 : E4) 1, f p = p)
    {p : E4} (hp : p ∈ sphere (0 : E4) 1) {a : E4} (ha : 0 < inner ℝ a p) :
    0 < inner ℝ (fderiv ℝ (f : E4 → E4) p a) p := by
  have hp1 : inner ℝ p p = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 hp, one_pow]
  have hd : ∀ x, DifferentiableAt ℝ (f : E4 → E4) x :=
    fun x => mdifferentiableAt_iff_differentiableAt.1 (f.mdifferentiable (by simp) x)
  have htan : ∀ τ : E4, inner ℝ τ p = (0 : ℝ) → fderiv ℝ (f : E4 → E4) p τ = τ := by
    intro τ hτ
    have hpos : ∀ s : ℝ, ‖p + s • τ‖ ≠ 0 := fun s h0 => by
      have h1 : inner ℝ (p + s • τ) p = (1 : ℝ) := by
        rw [inner_add_left, real_inner_smul_left, hτ, hp1]; ring
      rw [norm_eq_zero.1 h0, inner_zero_left] at h1
      exact zero_ne_one h1
    have hlin : HasDerivAt (fun s : ℝ => p + s • τ) τ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const τ).const_add p
    have hn : HasDerivAt (fun s : ℝ => ‖p + s • τ‖) 0 0 := by
      have hsq := (hlin.norm_sq).sqrt (by simpa using pow_ne_zero 2 (hpos 0))
      simp only [Real.sqrt_sq (norm_nonneg _)] at hsq
      refine hsq.congr_deriv ?_
      simp [real_inner_comm τ p, hτ]
    have hγ : HasDerivAt (fun s : ℝ => ‖p + s • τ‖⁻¹ • (p + s • τ)) τ 0 := by
      refine (((hn.inv (hpos 0))).smul hlin).congr_deriv ?_
      simp [mem_sphere_zero_iff_norm.1 hp]
    have hmem : ∀ s : ℝ, ‖p + s • τ‖⁻¹ • (p + s • τ) ∈ sphere (0 : E4) 1 := fun s => by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos s)]
    have hp0 : ‖p + (0 : ℝ) • τ‖⁻¹ • (p + (0 : ℝ) • τ) = p := by
      simp [mem_sphere_zero_iff_norm.1 hp]
    have h2 := ((hd p).hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) hγ hp0.symm
    have h3 : HasDerivAt ((f : E4 → E4) ∘ fun s : ℝ => ‖p + s • τ‖⁻¹ • (p + s • τ)) τ 0 :=
      hγ.congr_of_eventuallyEq (Eventually.of_forall fun s => hfix _ (hmem s))
    exact h2.unique h3
  set u := fderiv ℝ (f : E4 → E4) p p with hu
  have hnn : 0 ≤ inner ℝ u p := by
    have hlin : HasDerivAt (fun s : ℝ => s • p) p 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const p
    have h2 := ((hd p).hasFDerivAt).comp_hasDerivAt_of_eq (1 : ℝ) hlin (one_smul ℝ p).symm
    have h : HasDerivAt (fun s : ℝ => inner ℝ (f (s • p)) p) (inner ℝ u p) 1 :=
      (h2.inner ℝ (hasDerivAt_const (1 : ℝ) p)).congr_deriv (by simp [hu])
    have hs : Tendsto (slope (fun s : ℝ => inner ℝ (f (s • p)) p) 1) (𝓝[<] 1)
        (𝓝 (inner ℝ u p)) :=
      (hasDerivAt_iff_tendsto_slope.1 h).mono_left (nhdsWithin_mono _ fun s hs => ne_of_lt hs)
    refine ge_of_tendsto hs ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs'
    have hle : inner ℝ (f (s • p)) p ≤ (1 : ℝ) := by
      have hmem : f (s • p) ∈ closedBall (0 : E4) 1 := hball ▸ mem_image_of_mem f
        (mem_closedBall_zero_iff.2 (by
          rw [norm_smul, mem_sphere_zero_iff_norm.1 hp, mul_one, Real.norm_eq_abs,
            abs_of_pos hs'.1]
          exact hs'.2.le))
      refine (real_inner_le_norm _ _).trans ?_
      rw [mem_sphere_zero_iff_norm.1 hp, mul_one]
      exact mem_closedBall_zero_iff.1 hmem
    rw [slope_def_field, one_smul, hfix p hp, hp1]
    exact div_nonneg_of_nonpos (by linarith) (by linarith [hs'.2])
  have hne : inner ℝ u p ≠ (0 : ℝ) := fun h0 => by
    have hinj : Injective (fderiv ℝ (f : E4 → E4) p) := by
      rw [← mfderiv_eq_fderiv]
      exact (f.mfderivToContinuousLinearEquiv (by simp) p).injective
    have : u = p := hinj (htan u h0)
    rw [this, hp1] at h0
    exact one_ne_zero h0
  have he : a = inner ℝ a p • p + (a - inner ℝ a p • p) := by abel
  rw [he, map_add, map_smul, htan (a - inner ℝ a p • p) (by
    rw [inner_sub_left, real_inner_smul_left, hp1, mul_one, sub_self]), inner_add_left,
    real_inner_smul_left, inner_sub_left, real_inner_smul_left, hp1, mul_one, sub_self, add_zero]
  exact mul_pos ha (lt_of_le_of_ne hnn (Ne.symm hne))

variable {ι : Type} [Finite ι] {Ls : ι → SphereLink} {K K' : SphereLink}

/-- **The carried diagram.** -/
theorem Diagram.exists_carried (D : Diagram Ls K) (f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4)
    (hf : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f)
    (hball : f '' closedBall 0 1 = closedBall 0 1) (hfix : ∀ p ∈ sphere (0 : E4) 1, f p = p) :
    ∃ D' : Diagram Ls K, (∀ i, D'.ball i = (D.ball i).push f hf) ∧
      D'.surface = D.surface.push f := by
  have hnball : f '' Metric.ball 0 1 = Metric.ball 0 1 := by
    have hs : f '' sphere (0 : E4) 1 = sphere 0 1 :=
      ((image_congr hfix).trans (image_id' _))
    rw [← closedBall_sdiff_sphere, image_sdiff (f := ⇑f) f.injective, hball, hs]
  have hsm : ∀ p : sphere (0 : E4) 1, (Ball.standard.push f hf).sphereMap p =
      Ball.standard.sphereMap p := fun p => hfix p p.2
  refine ⟨⟨fun i => (D.ball i).push f hf, D.surface.push f, fun i j h => ?_, fun i => ?_,
    fun i => (D.crosses' i).push f hf, fun i => ?_, ?_, ?_, ?_⟩, fun _ => rfl, rfl⟩
  · simp only [Ball.image_push]
    exact disjoint_image_of_injective f.injective (D.disjoint' h)
  · change f '' D.surface.carrier ∩ _ = (f ∘ (D.ball i).sphereMap) '' _
    rw [Ball.image_push, ← image_inter (f := ⇑f) f.injective, D.inter_image', image_comp]
  · rw [Ball.image_push, ← hnball]
    exact image_mono (D.image_subset' i)
  · change f '' D.surface.carrier ⊆ _
    rw [← hball]
    exact image_mono D.carrier_subset'
  · obtain ⟨h1, h2, h3⟩ := D.crosses_standard'.push f hf
    rw [funext hsm] at h1 h2 h3
    refine ⟨h1, fun v hv => ?_, h3⟩
    obtain ⟨a, ha, ha'⟩ := h2 v hv
    refine ⟨fderiv ℝ (f : E4 → E4) v.proj a,
      inner_fderiv_pos_of_fixed f hball hfix v.proj.2 ha, ?_⟩
    have e1 : (Ball.standard.push f hf).toFun v.proj = Ball.standard.toFun v.proj := hsm v.proj
    have e2 : mfderiv (𝓡 4) (𝓡 4) (Ball.standard.push f hf).toFun v.proj a =
        fderiv ℝ (f : E4 → E4) v.proj a := by
      rw [mfderiv_eq_fderiv]
      rfl
    have e3 : mfderiv (𝓡 4) (𝓡 4) Ball.standard.toFun v.proj
        (fderiv ℝ (f : E4 → E4) v.proj a) = fderiv ℝ (f : E4 → E4) v.proj a := by
      rw [mfderiv_eq_fderiv, show Ball.standard.toFun = id from rfl, fderiv_id]
      rfl
    rw [e2, e1] at ha'
    rw [e3]
    exact ha'
  · change f '' D.surface.boundary = _ ∪ ⋃ i, (f ∘ (D.ball i).sphereMap) '' _
    rw [D.boundary_eq', image_union, image_iUnion, ← image_comp]
    exact congrArg₂ (· ∪ ·) (image_congr fun p _ => hfix _ p.2)
      (iUnion_congr fun i => (image_comp _ _ _).symm)

/-- **A diagram with one ball keeps its map** when it is carried by a diffeomorphism that fixes
the unit sphere and the sphere of the ball. -/
theorem Theory.totalMap_eq_of_carried {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)
    (D D' : Diagram (fun _ : Unit => K) K') (f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4)
    (hf : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f)
    (hball : f '' closedBall 0 1 = closedBall 0 1) (hfix : ∀ p ∈ sphere (0 : E4) 1, f p = p)
    (hb : ∀ p ∈ closedBall (0 : E4) 1,
      f ((D.ball ()).toFun p) = (D'.ball ()).toFun p)
    (hc : f '' D.surface.carrier = D'.surface.carrier)
    (hfr : Prod.map (tangentMap (𝓡 4) (𝓡 4) f) (tangentMap (𝓡 4) (𝓡 4) f) '' D.surface.frames =
      D'.surface.frames)
    (hn : tangentMap (𝓡 4) (𝓡 4) f '' D.surface.normal = D'.surface.normal) :
    A.totalMap D' = A.totalMap D := by
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Theory.totalMap_of]
  have hG : IsCarriedTo f (Equiv.refl Unit)
      (fun _ => Diffeomorph.refl (𝓡 3) (sphere (0 : E4) 1) ∞) D.ball (fun _ => K) D.surface
      D'.ball (fun _ => K) D'.surface :=
    ⟨hc, hfr, hn, fun i => by
      show f '' ((D.ball i).toFun '' closedBall 0 1) = (D'.ball i).toFun '' closedBall 0 1
      rw [image_image]
      exact image_congr hb,
      fun i p => hb p (sphere_subset_closedBall p.2),
      fun _ => Manifold.Orientation.preserves_diffeomorph_refl _, fun _ => K.isMappedTo_refl⟩
  refine (A.of_evaluate_eq_of_isCarriedTo D D' hG hf hball hfix (d := fun _ => d) (d' := fun _ => d)
    (v := fun _ => x) (v' := fun _ => x) fun _ => congrArg _ (A.transport_refl' _ _ _ _ _).symm).trans ?_
  rw [koszulSign_refl, Units.val_one, one_smul]

end Lasagna

end
