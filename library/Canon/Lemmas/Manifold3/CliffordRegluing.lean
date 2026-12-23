/-
The sphere as a regluing of the two solid tori along the Clifford torus.
-/
import Canon.Lemmas.Kirby.UnknotTrace
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.WRT.CliffordSplitting
import Canon.Manifold3.OrientedRegluing
import Canon.Manifold3.Regluing
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Regluing the two solid tori of the 3-sphere

The full twists of the two solid tori along their cores turn the regluing by
`(z, w) ↦ (z w, z⁻¹)`, the torus `|z₂| ≥ |z₁|` being the first piece, into the sphere with its
orientation.  A regluing in which the angle around one core is a function of the angle around the
other is not simply connected; this is the case for the inverse map.

## Main results

* `Manifold3.CliffordRegluing.isOrientedRegluing_sphere`: the sphere as a regluing.
* `Manifold3.CliffordRegluing.not_simplyConnectedSpace`: the criterion.
-/

open Set Function Filter
open scoped Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.CliffordRegluing

open WRT.Clifford

/-- The 3-sphere. -/
abbrev S3 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The direction of a complex number, `1` for the number `0`. -/
def dir (a : ℂ) : Circle :=
  if h : a = 0 then 1 else ⟨a / ‖a‖, mem_sphere_zero_iff_norm.2 (by simp [h])⟩

theorem coe_dir {a : ℂ} (h : a ≠ 0) : (dir a : ℂ) = a / ‖a‖ := by simp [dir, h]

theorem dir_mul {r : ℝ} (hr : 0 < r) (u : Circle) : dir ((r : ℂ) * u) = u := by
  ext
  rw [coe_dir (by simp [hr.ne'])]
  simp [Circle.norm_coe, abs_of_pos hr, hr.ne']

theorem coord₁_ne_zero_of_notMem_upper {x : S3} (hx : x ∉ upper) :
    coord₁ (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
  refine (normSq₁_pos_iff _).1 ?_
  have h1 := normSq_add x
  have h2 := mt (mem_upper_iff x).2 hx
  linarith [not_lt.1 h2]

theorem coord₂_ne_zero_of_notMem_lower {x : S3} (hx : x ∉ lower) :
    coord₂ (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
  refine (normSq₂_pos_iff _).1 ?_
  have h2 := mt (mem_lower_iff x).2 hx
  linarith [not_lt.1 h2]

/-- The exchange of the two complex coordinates of `ℝ⁴`. -/
def swapCoords : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 2 * Equiv.swap 1 3)

theorem swapCoords_apply (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    swapCoords x i = x (![2, 3, 0, 1] i) := by
  fin_cases i <;> rfl

theorem coord₁_swapCoords (x : EuclideanSpace ℝ (Fin 4)) : coord₁ (swapCoords x) = coord₂ x := by
  simp [coord₁, coord₂, swapCoords_apply]

theorem coord₂_swapCoords (x : EuclideanSpace ℝ (Fin 4)) : coord₂ (swapCoords x) = coord₁ x := by
  simp [coord₁, coord₂, swapCoords_apply]

/-- The exchange of the coordinates on the sphere keeps every orientation. -/
theorem preservesAt_swapCoords (o : Manifold.Orientation (𝓡 3) S3) (x : S3) :
    o.PreservesAt o (Manifold.sphereEquiv swapCoords) x := by
  have hdet : 0 < LinearMap.det (swapCoords.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
      Matrix.det_succ_row_zero]
    simp [Matrix.det_fin_three, LinearMap.toMatrix_apply, swapCoords_apply,
      EuclideanSpace.basisFun_apply, Fin.succAbove]
  have hp := (Manifold.preserves_sphereEquiv_iff 3 swapCoords).2 hdet
  rcases Manifold.eq_sphereOrientation_or_eq_neg 3 (by norm_num) o with rfl | rfl
  · exact hp x
  · exact Manifold.Orientation.preservesAt_neg_neg_iff.2 (hp x)

/-- The full twist of the solid torus with core `z₂ = 0`: `(a, b) ↦ (a, (a/|a|) b)`, the full
twist of the other solid torus read in exchanged coordinates. -/
def twist : S3 → S3 :=
  Manifold.sphereEquiv swapCoords ∘ Kirby.fullTwistSphere 1 ∘ Manifold.sphereEquiv swapCoords

theorem bijective_twist : Bijective twist := by
  have hR : Bijective (Kirby.fullTwistSphere 1) := bijective_iff_has_inverse.2
    ⟨Kirby.fullTwistSphere (-1),
      fun x => (Kirby.fullTwistSphere_fullTwistSphere _ _ x).trans
        (Subtype.ext (by simpa [Kirby.coe_fullTwistSphere] using Kirby.fullTwist_zero x.1)),
      fun x => (Kirby.fullTwistSphere_fullTwistSphere _ _ x).trans
        (Subtype.ext (by simpa [Kirby.coe_fullTwistSphere] using Kirby.fullTwist_zero x.1))⟩
  exact (Manifold.sphereEquiv swapCoords).bijective.comp
    (hR.comp (Manifold.sphereEquiv swapCoords).bijective)

/-- The twist is smooth and keeps orientation off the core of the other solid torus. -/
theorem contMDiffAt_twist (o : Manifold.Orientation (𝓡 3) S3) {x : S3}
    (h : coord₁ (x : EuclideanSpace ℝ (Fin 4)) ≠ 0) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ twist x ∧ o.PreservesAt o twist x := by
  have hS : ∀ y, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (Manifold.sphereEquiv swapCoords) y := fun y =>
    ((Manifold.contMDiff_sphereEquiv (n := 3) swapCoords).of_le le_top).contMDiffAt
  have hm : Manifold.sphereEquiv swapCoords x ∈ Knot.SphereTube.greatCircle.complement :=
    (Manifold3.UnknotSurgery.mem_complement_greatCircle _).2
      (show coord₂ (swapCoords x) ≠ 0 by rwa [coord₂_swapCoords])
  have hF := Kirby.contMDiffAt_fullTwistSphere 1 hm
  refine ⟨(hS _).comp x (hF.comp x (hS x)), ?_⟩
  exact (preservesAt_swapCoords o _).comp
    ((Kirby.preservesAt_fullTwistSphere 1 o hm).comp (preservesAt_swapCoords o x)
      (hF.mdifferentiableAt (by simp)) ((hS x).mdifferentiableAt (by simp)))
    ((hS _).mdifferentiableAt (by simp)) ((hF.comp x (hS x)).mdifferentiableAt (by simp))

theorem weight_zero_symm : √(1 - weight 0) = √(weight 0) := by
  norm_num [weight]

theorem wCoord_fullTwistSphere (x : S3) :
    coord₂ (Kirby.fullTwistSphere 1 x : EuclideanSpace ℝ (Fin 4)) = coord₂ x := by
  simp [Kirby.coe_fullTwistSphere, Kirby.fullTwist, coord₂]

/-- The bicollar at level zero, in coordinates, after the twist of the first piece. -/
theorem fullTwistSphere_bicollar (z w : Circle) :
    Kirby.fullTwistSphere 1 (bicollar ((z, w), 0)) = bicollar ((z * w, w), 0) := by
  have hp : 0 < √(weight 0) := Real.sqrt_pos.2 (weight_pos 0)
  have hne : Knot.SphereTube.wCoord (bicollar ((z, w), 0)).1 ≠ 0 :=
    show coord₂ (bicollar ((z, w), 0)).1 ≠ 0 by rw [coord₂_bicollar]; simp [hp.ne']
  apply Subtype.ext
  rw [Kirby.coe_fullTwistSphere, Kirby.fullTwist_eq_twistFun 1 hne]
  have hd : Manifold3.UnknotSurgery.phase (Knot.SphereTube.wCoord (bicollar ((z, w), 0)).1) =
      (w : ℂ) :=
    show coord₂ (bicollar ((z, w), 0)).1 / (‖coord₂ (bicollar ((z, w), 0)).1‖ : ℂ) = w by
      rw [coord₂_bicollar]
      simp [Circle.norm_coe, abs_of_pos hp, hp.ne']
  simp only [Manifold3.UnknotSurgery.twistFun, hd, neg_neg, zpow_one]
  ext i
  fin_cases i <;>
    simp [Manifold3.UnknotSurgery.ofCoords, bicollar, Complex.spherePair, Knot.SphereTube.zCoord,
      Knot.SphereTube.wCoord] <;> ring

theorem twist_bicollar (z w : Circle) :
    twist (bicollar ((z, w), 0)) = bicollar ((z, z * w), 0) := by
  have hswap : ∀ u v : Circle,
      Manifold.sphereEquiv swapCoords (bicollar ((u, v), 0)) = bicollar ((v, u), 0) := fun u v => by
    have e1 : coord₁ (swapCoords (bicollar ((u, v), 0)).1) =
        coord₁ (bicollar ((v, u), 0)).1 := by
      rw [coord₁_swapCoords, coord₁_bicollar, coord₂_bicollar, weight_zero_symm]
    have e2 : coord₂ (swapCoords (bicollar ((u, v), 0)).1) =
        coord₂ (bicollar ((v, u), 0)).1 := by
      rw [coord₂_swapCoords, coord₁_bicollar, coord₂_bicollar, weight_zero_symm]
    apply Subtype.ext
    ext i
    fin_cases i
    exacts [congrArg Complex.re e1, congrArg Complex.im e1, congrArg Complex.re e2,
      congrArg Complex.im e2]
  simp only [twist, comp_apply, hswap, fullTwistSphere_bicollar, mul_comm w z]

/-- **The sphere, with its orientation, is the regluing of the two solid tori by
`(z, w) ↦ (z w, z⁻¹)`**, the torus `|z₂| ≥ |z₁|` being the first piece. -/
theorem isOrientedRegluing_sphere (o : Manifold.Orientation (𝓡 3) S3)
    (hs : IsTwoSidedSplitting (lower : Set S3)ᶜ (↑upper)ᶜ)
    (ψ : ↥((lower : Set S3)ᶜ ∩ (↑upper)ᶜ) ≃ₜ ↥((lower : Set S3)ᶜ ∩ (↑upper)ᶜ))
    (hψ : ∀ (y : ↥((lower : Set S3)ᶜ ∩ (↑upper)ᶜ)) (z w : Circle),
      (y : S3) = bicollar ((z, w), 0) → (ψ y : S3) = bicollar ((z * w, z⁻¹), 0)) :
    IsOrientedRegluing o (lower : Set S3)ᶜ (↑upper)ᶜ ψ o := by
  let R := Kirby.fullTwistSphere 1
  have hR : Bijective R := bijective_iff_has_inverse.2 ⟨Kirby.fullTwistSphere (-1),
    fun x => by
      simp only [R, Kirby.fullTwistSphere_fullTwistSphere]
      exact Subtype.ext (Kirby.fullTwist_zero _),
    fun x => by
      simp only [R, Kirby.fullTwistSphere_fullTwistSphere]
      exact Subtype.ext (Kirby.fullTwist_zero _)⟩
  have him : ∀ {f : S3 → S3}, Bijective f → ∀ A : Set S3, (∀ x, f x ∈ A ↔ x ∈ A) → f '' A = A :=
    fun {f} hf A hA => by
      ext y
      obtain ⟨x, rfl⟩ := hf.surjective y
      rw [hf.injective.mem_set_image, hA]
  have hl : ∀ x : S3, R x ∈ lower ↔ x ∈ lower := fun x => by
    simp only [mem_lower_iff, ← norm_coord₂_sq, R, wCoord_fullTwistSphere]
  have hu : ∀ x : S3, R x ∈ upper ↔ x ∈ upper := fun x => by
    simp only [mem_upper_iff, ← norm_coord₂_sq, R, wCoord_fullTwistSphere]
  have hsl : ∀ x : S3, Manifold.sphereEquiv swapCoords x ∈ lower ↔ x ∈ upper := fun x => by
    rw [mem_lower_iff, mem_upper_iff, ← norm_coord₂_sq, Manifold.coe_sphereEquiv, coord₂_swapCoords,
      norm_coord₁_sq]
    constructor <;> intro hx <;> linarith [normSq_add x]
  have hsu : ∀ x : S3, Manifold.sphereEquiv swapCoords x ∈ upper ↔ x ∈ lower := fun x => by
    rw [mem_lower_iff, mem_upper_iff, ← norm_coord₂_sq, Manifold.coe_sphereEquiv, coord₂_swapCoords,
      norm_coord₁_sq]
    constructor <;> intro hx <;> linarith [normSq_add x]
  have hu' : ∀ x : S3, twist x ∈ upper ↔ x ∈ upper := fun x => by
    simp only [twist, comp_apply]
    rw [hsu]
    refine (hl _).trans (hsl x)
  have i₁ := him hR (lower : Set S3)ᶜ fun x => (hl x).not
  have i₂ := him bijective_twist (upper : Set S3)ᶜ fun x => (hu' x).not
  have i₀ := him hR ((lower : Set S3)ᶜ ∩ (↑upper)ᶜ) fun x => and_congr (hl x).not (hu x).not
  have hmem : ∀ x : S3, x ∈ (lower : Set S3)ᶜ → x ∈ Knot.SphereTube.greatCircle.complement :=
    fun x hx => (Manifold3.UnknotSurgery.mem_complement_greatCircle x).2
      (coord₂_ne_zero_of_notMem_lower hx)
  refine ⟨hs, ψ.isHomeomorph, R, twist, ?_, ?_, ?_, ?_, fun y => ?_, fun x hx =>
    contMDiffAt_twist o (coord₁_ne_zero_of_notMem_upper
      (interior_subset (s := (upper : Set S3)ᶜ) hx)), fun x hx =>
    ⟨Kirby.contMDiffAt_fullTwistSphere 1 (hmem x (interior_subset hx)),
      Kirby.preservesAt_fullTwistSphere 1 o (hmem x (interior_subset hx))⟩⟩
  · have : CompactSpace ↥((lower : Set S3)ᶜ) :=
      isCompact_iff_compactSpace.1 lower.2.isClosed_compl.isCompact
    exact (continuous_iff_continuousAt.2 fun x : ↥((lower : Set S3)ᶜ) =>
      (Kirby.contMDiffAt_fullTwistSphere 1 (hmem x.1 x.2)).continuousAt.comp
        continuous_subtype_val.continuousAt).isClosedEmbedding
      (hR.injective.comp Subtype.val_injective)
  · have : CompactSpace ↥((upper : Set S3)ᶜ) :=
      isCompact_iff_compactSpace.1 upper.2.isClosed_compl.isCompact
    exact (continuous_iff_continuousAt.2 fun x : ↥((upper : Set S3)ᶜ) =>
      (contMDiffAt_twist o (coord₁_ne_zero_of_notMem_upper x.2)).1.continuousAt.comp
        continuous_subtype_val.continuousAt).isClosedEmbedding
      (bijective_twist.injective.comp Subtype.val_injective)
  · rw [i₁, i₂]
    exact hs.2.2.1
  · rw [i₁, i₂, i₀]
  · have hy : (y : S3) ∈ bicollar '' (univ ×ˢ {0}) := by
      rw [image_bicollar_zero]
      exact fun h => h.elim y.2.1 y.2.2
    obtain ⟨⟨⟨z, w⟩, t⟩, ⟨-, ht⟩, hzw⟩ := hy
    obtain rfl : t = 0 := ht
    rw [hψ y z w hzw.symm, ← hzw, twist_bicollar]
    simp only [R, fullTwistSphere_bicollar]
    congr 3
    ext
    simp

/-- A regluing of the two solid tori, `|z₂| ≥ |z₁|` first, in which `k` takes the angle around
the second core of the image of `(z, w)` to the angle `w` around the first is not simply
connected. -/
theorem not_simplyConnectedSpace {N : Type*} [TopologicalSpace N] [LocallyPathConnectedSpace N]
    {ψ : ↥((lower : Set S3)ᶜ ∩ (↑upper)ᶜ) → ↥((lower : Set S3)ᶜ ∩ (↑upper)ᶜ)}
    (k : C(Circle, Circle))
    (hψ : ∀ (y : ↥((lower : Set S3)ᶜ ∩ (↑upper)ᶜ)) (z w : Circle),
      (y : S3) = bicollar ((z, w), 0) →
        ∃ z' w', (ψ y : S3) = bicollar ((z', w'), 0) ∧ k z' = w)
    (h : IsRegluing (lower : Set S3)ᶜ (↑upper)ᶜ ψ N) : ¬ SimplyConnectedSpace N := by
  intro hN
  obtain ⟨g⟩ := h
  have hdir : ∀ {A : Set S3} (c : EuclideanSpace ℝ (Fin 4) → ℂ), Continuous c →
      (∀ x : A, c (x.1 : EuclideanSpace ℝ (Fin 4)) ≠ 0) →
      Continuous fun x : A => dir (c (x.1 : EuclideanSpace ℝ (Fin 4))) := fun {A} c hc hA => by
    refine continuous_induced_rng.2 ?_
    refine ((hc.comp (continuous_subtype_val.comp continuous_subtype_val)).div
      (Complex.continuous_ofReal.comp
        (hc.comp (continuous_subtype_val.comp continuous_subtype_val)).norm)
      fun x => ?_).congr fun x => ?_
    · simpa using hA x
    · exact (coe_dir (hA x)).symm
  let u : ↥((lower : Set S3)ᶜ) ⊕ ↥((upper : Set S3)ᶜ) → Circle :=
    Sum.elim (fun x => dir (coord₂ x.1.1)) fun x => k (dir (coord₁ x.1.1))
  have hu : Continuous u :=
    (hdir coord₂ contDiff_coord₂.continuous fun x => coord₂_ne_zero_of_notMem_lower x.2).sumElim
      (k.continuous.comp
        (hdir coord₁ contDiff_coord₁.continuous fun x => coord₁_ne_zero_of_notMem_upper x.2))
  have hd₂ : ∀ z w : Circle, dir (coord₂ (bicollar ((z, w), 0)).1) = w := fun z w => by
    rw [coord₂_bicollar]
    exact dir_mul (Real.sqrt_pos.2 (weight_pos 0)) w
  have hd₁ : ∀ z w : Circle, dir (coord₁ (bicollar ((z, w), 0)).1) = z := fun z w => by
    rw [coord₁_bicollar]
    exact dir_mul (Real.sqrt_pos.2 (by linarith [weight_lt_one 0])) z
  let p : C(N, Circle) := ⟨Quot.lift u (by
    rintro _ _ ⟨y, rfl, rfl⟩
    have hy : (y : S3) ∈ bicollar '' (univ ×ˢ {0}) := by
      rw [image_bicollar_zero]
      exact fun h => h.elim y.2.1 y.2.2
    obtain ⟨⟨⟨z, w⟩, t⟩, ⟨-, ht⟩, hzw⟩ := hy
    obtain rfl : t = 0 := ht
    obtain ⟨z', w', hψy, hk⟩ := hψ y z w hzw.symm
    simp only [u, Sum.elim_inl, Sum.elim_inr, hψy, ← hzw, hd₁, hd₂, hk]) ∘ g,
    (continuous_quot_lift _ hu).comp g.continuous⟩
  let c : ℝ → S3 := fun t => bicollar ((1, Circle.exp t), 0)
  have hc : Continuous c := contMDiff_bicollar.continuous.comp
    ((continuous_const.prodMk Circle.exp.continuous).prodMk continuous_const)
  have hcm : ∀ t, c t ∈ (lower : Set S3)ᶜ := fun t => by
    simp [c, bicollar_mem_lower_iff]
  let γ : C(ℝ, N) := ⟨fun t => g.symm (Quot.mk _ (Sum.inl ⟨c t, hcm t⟩)),
    g.symm.continuous.comp (continuous_quot_mk.comp (continuous_inl.comp (hc.subtype_mk _)))⟩
  have hpγ : ∀ t, p (γ t) = Circle.exp t := fun t => by
    simp only [p, γ, ContinuousMap.coe_mk, comp_apply, Homeomorph.apply_symm_apply]
    exact hd₂ _ _
  obtain ⟨G, ⟨hG0, hG⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts p (γ 0)
    (0 : ℝ) (hpγ 0).symm
  have hGγ : G ∘ γ = id := Circle.isCoveringMap_exp.eq_of_comp_eq (G.continuous.comp γ.continuous)
    continuous_id (funext fun t => (congrFun hG (γ t)).trans (hpγ t)) 0 hG0
  have hloop : γ (2 * Real.pi) = γ 0 := by simp [γ, c]
  have := congrFun hGγ (2 * Real.pi)
  rw [comp_apply, hloop, hG0] at this
  simp [Real.pi_ne_zero] at this

end Manifold3.CliffordRegluing
