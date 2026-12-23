/-
Gauge transformations over a full part of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Readings
import Canon.Lemmas.WebFoams.Detection.Complement

/-!
# Gauge transformations over a full part of an orbifold

A bundle over an orbifold of dimension three is trivialised over a full part.  Gauge transformations
over the part, between connections over the orbifold, are restrictions of gauge transformations over
the orbifold.  So connections without parallel sections are irreducible over the part, and coclosed
one-forms which are exact over the part vanish.

## Main results

* `FurtherProofs.Orbifold.RegularPart.IsFull.preconnectedSpace`: full parts are connected.
* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.exists_mem_gaugeGroup`: gauge
  transformations.
* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.isIrreducible`: irreducible connections.
* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.eq_zero_of_covDeriv`: coclosed forms.
-/

open scoped Manifold ContDiff Quaternion
open Set Function Manifold TopologicalSpace
open InstantonFloer.Closed (OrientedFrame Form)
open FurtherProofs.InstantonKnot (formMap_apply_eq re_apply_of_map_mul rotateForm
  rotateForm_apply)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X]
  {U : Opens (RegularPart (𝓡 3) X)}

variable (U) in
/-- The inclusion of the part. -/
private def incl (x : U) : X := x.1.1

private theorem isOpenEmbedding_incl : Topology.IsOpenEmbedding (incl U) :=
  isOpenEmbedding_val.comp U.2.isOpenEmbedding_subtypeVal

/-- The complement of a full part is slight. -/
private theorem isSlight_range (hU : IsFull U) :
    IsSlight (𝓡 3) (proj ⁻¹' range (incl U) : Set (Cover (𝓡 3) X))ᶜ := by
  refine (congrArg (IsSlight (𝓡 3)) (Set.ext fun y => ?_)).mp hU
  refine ⟨fun hy ⟨x, hx⟩ => ?_, fun hy hr hU => hy ⟨⟨below y hr, hU⟩, rfl⟩⟩
  have hr : y ∈ regular := lift_mem_regular_iff.1 (hx ▸ x.1.2)
  refine hy hr ((congrArg (· ∈ U) (Subtype.ext hx : x.1 = below y hr)).mp x.2)

/-- **Full parts are connected.** -/
theorem RegularPart.IsFull.preconnectedSpace [PreconnectedSpace X] (hU : IsFull U) :
    PreconnectedSpace U := by
  refine ⟨isOpenEmbedding_incl.isInducing.isPreconnected_image.1 ?_⟩
  rw [image_univ]
  exact isPreconnected_of_isSlight (isSlight_range hU)

namespace QuaternionBundle.Trivialization

variable {T : MetricFrame (𝓡 3) X 3} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {F : QuaternionBundle T} (V : F.Trivialization e) {a b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- Smooth functions over the part as sections over the orbifold. -/
private theorem exists_extension {g : U → ℍ[ℝ]} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) :
    ∃ v : X → ℍ[ℝ], (∀ x : U, v x.1.1 = V.toFibre x (g x)) ∧ ∀ x : U, F.IsSmoothAt v x.1.1 := by
  have hv (x : U) : extend (incl U) (fun x => V.toFibre x (g x)) (0 : X → ℍ[ℝ]) x.1.1 =
      V.toFibre x (g x) := isOpenEmbedding_incl.injective.extend_apply _ (0 : X → ℍ[ℝ]) x
  refine ⟨_, hv, fun x => V.isSmoothAt_iff.2 ?_⟩
  simp only [hv, LinearIsometryEquiv.symm_apply_apply]
  exact hg x

/-- One-forms which vanish over the part. -/
private theorem eq_of_form_eq {x : U} (h : ∀ i, V.form a i x = V.form b i x) :
    a x.1.1 = b x.1.1 := by
  have h1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 (V.matrix_mem x)).1
  refine (rotateForm (V.matrix x) h1).injective (PiLp.ext fun i => (V.toFibre x).symm.injective ?_)
  simpa only [form, formMap_apply_eq, ← rotateForm_apply _ h1] using h i

variable (hU : IsFull U) (ha : F.IsConnection a)
include hU ha

/-- **Gauge transformations over the part** between connections over the orbifold are restrictions
of gauge transformations over the orbifold. -/
theorem exists_mem_gaugeGroup (hb : F.IsConnection b) {g : U → ℍ[ℝ]}
    (hg : g ∈ InstantonFloer.Closed.gaugeGroup U)
    (h1 : InstantonFloer.Closed.gaugeTransform e g (V.connection a) = V.connection b) :
    ∃ u ∈ F.gaugeGroup, (∀ x : U, u x.1.1 = V.toFibre x (g x)) ∧ F.gaugeTransform u a = b := by
  obtain ⟨v, hv, h2⟩ := V.exists_extension hg.1
  have h3 (x : U) : (V.toFibre x).symm (v x.1.1) = g x := by
    rw [hv, LinearIsometryEquiv.symm_apply_apply]
  have hmul (x : U) (p q : ℍ[ℝ]) : (V.toFibre x).symm (p * q) =
      (V.toFibre x).symm p * (V.toFibre x).symm q :=
    (V.toFibre x).injective (by simp [V.isBundleMap.map_mul])
  -- the derivative of the section
  have h4 (x : U) : F.covForm a v x.1.1 = WithLp.toLp 2 fun i => v x.1.1 * (b - a) x.1.1 i := by
    refine V.eq_of_form_eq (b := fun y => WithLp.toLp 2 fun i => v y * (b - a) y i) fun i => ?_
    rw [← V.covDeriv_eq (h2 x), funext h3, form, formMap_apply_eq]
    simp only [← mul_smul_comm, ← Finset.mul_sum, hmul, h3]
    rw [← formMap_apply_eq, ← form, ← V.connection_sub, ← h1]
    have h5 : g x ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.2 x])
    show e.deriv i g x + ⁅V.connection a i x, g x⁆ = g x * ((g x)⁻¹ * V.connection a i x * g x +
      (g x)⁻¹ * e.deriv i g x - V.connection a i x)
    rw [mul_sub, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h5, one_mul,
      one_mul, Ring.lie_def]
    abel
  obtain ⟨u, hu, huv, hub⟩ := exists_mem_gaugeGroup_of_isSlight (isSlight_range hU) ha hb
    (forall_mem_range.2 h2) (forall_mem_range.2 fun x => (congrArg norm (hv x)).trans
      (((V.toFibre x).norm_map _).trans (hg.2 x))) fun i => forall_mem_range.2 fun x => by
        have h5 : F.deriv i v x.1.1 + ⁅a x.1.1 i, v x.1.1⁆ = v x.1.1 * (b - a) x.1.1 i :=
          congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i) (h4 x)
        rw [Pi.sub_apply, PiLp.sub_apply, mul_sub, Ring.lie_def] at h5
        refine (eq_sub_of_add_eq h5).trans ?_
        show _ = v x.1.1 * b x.1.1 i - a x.1.1 i * v x.1.1
        abel
  exact ⟨u, hu, fun x => (huv (mem_range_self x)).trans (hv x), hub⟩

/-- **Irreducible connections** are irreducible over the part. -/
theorem isIrreducible [PreconnectedSpace X]
    (h0 : ∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) → F.covForm a f = 0 → f = 0) :
    InstantonFloer.Closed.IsIrreducible e (V.connection a) := by
  intro g hg h1
  have := hU.preconnectedSpace
  obtain ⟨u, hu, hug, hua⟩ := V.exists_mem_gaugeGroup hU ha ha hg h1
  -- the imaginary part is parallel
  have h2 : (fun x => u x - star (u x)) = 0 := by
    refine h0 _ (hu.1.sub (isSmooth_star hu.1)) (fun x => by simp)
      (funext fun x => PiLp.ext fun i => ?_)
    have h2 : F.deriv i (fun x => u x - star (u x)) x = F.deriv i u x - star (F.deriv i u x) := by
      rw [MetricBundle.deriv_sub (hu.1.isDiffAt x) ((isSmooth_star hu.1).isDiffAt x),
        deriv_star (hu.1.isDiffAt x)]
    have h3 : F.deriv i u x = u x * a x i - a x i * u x := by
      have h3 := congrArg (fun b : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => u x * b i) (congrFun hua x)
      simp only [gaugeTransform_apply, mul_add, mul_assoc,
        mul_inv_cancel_left₀ (ne_zero_of_mem_gaugeGroup hu x)] at h3
      exact eq_sub_of_add_eq' h3
    rw [QuaternionBundle.covForm_apply, h2, h3, Ring.lie_def, star_sub, star_mul, star_mul,
      Quaternion.star_eq_neg.2 (ha.2 x i)]
    change _ = 0
    noncomm_ring
  have h3 (x : U) : g x = 1 ∨ g x = -1 := by
    have h3 : u x.1.1 * u x.1.1 = 1 := by
      refine (congrArg (u x.1.1 * ·) (sub_eq_zero.1 (congrFun h2 x.1.1))).trans ?_
      show u x.1.1 * star (u x.1.1) = 1
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu.2, one_mul,
        Quaternion.coe_one]
    have h4 : V.toFibre x 1 = 1 := by
      refine (mul_eq_left₀ (norm_ne_zero_iff.1 ?_)).1 ((V.isBundleMap.map_mul x 1 1).symm.trans
        (congrArg _ (one_mul 1)))
      rw [LinearIsometryEquiv.norm_map, norm_one]
      exact one_ne_zero
    refine mul_self_eq_one_iff.1 ((V.toFibre x).injective ?_)
    rw [V.isBundleMap.map_mul, h4, ← hug, h3]
  -- the real part is continuous
  by_contra! h4
  obtain ⟨⟨x, hx⟩, y, hy⟩ := And.intro (Function.ne_iff.1 h4.1) (Function.ne_iff.1 h4.2)
  obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge
    (Quaternion.continuous_re.comp hg.1.continuous) (c := 0)
    ⟨x, by simp [(h3 x).resolve_left hx]⟩ ⟨y, by simp [(h3 y).resolve_right hy]⟩
  rcases h3 z with h5 | h5 <;> simp [h5] at hz

/-- **Coclosed forms which are exact over the part** vanish. -/
theorem eq_zero_of_covDeriv [CompactSpace X] [T2Space X] (hb : F.IsConnection b)
    (h0 : F.covDivergence a b = 0) {ξ : U → ℍ[ℝ]} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ)
    (h1 : InstantonFloer.Closed.covDeriv e (V.connection a) ξ = V.form b) : b = 0 := by
  obtain ⟨f, hf, h2⟩ := V.exists_extension hξ
  refine eq_zero_of_isSlight (isSlight_range hU) ha.1 hb.1 h0 (forall_mem_range.2 h2)
    (forall_mem_range.2 fun x => V.eq_of_form_eq fun i => ?_)
  have h3 : (fun y : U => (V.toFibre y).symm (f y.1.1)) = ξ := funext fun y => by
    rw [hf, LinearIsometryEquiv.symm_apply_apply]
  rw [← V.covDeriv_eq (h2 x), h3, h1]

end QuaternionBundle.Trivialization

end FurtherProofs.Orbifold
