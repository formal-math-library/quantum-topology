/-
Filling the complement of an embedded solid torus: invariance under homeomorphisms of the
ambient space, change of the longitude, isotopies of the slope, existence, independence of the
thickness of the solid torus; the complement of the core circle as the interior of the exterior.
-/
import Canon.Lemmas.Manifold3.SolidTorusSurgery
import Canon.Lemmas.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.DehnFillingSlope
import Canon.Lemmas.Manifold3.DehnFillingExists
import Canon.Lemmas.Manifold3.DehnFillingUnique
import Canon.Lemmas.Manifold3.DehnFillingBoundary
import Canon.Lemmas.TopManifold.OpenEmbedding
import Canon.Lemmas.TopManifold.PlanarDomain
import Canon.Lemmas.Knot.SolidTorusTwist
import Canon.Lemmas.Knot.SolidTorusOpen
import Canon.Lemmas.Knot.TubeNeighbourhood
import Canon.Lemmas.Topology.ClosedQuotient
import Canon.Knot.Peripheral

/-!
# Solid torus surgery: invariance properties and existence

Let `ν` be a map of the solid torus `S¹ × D²` into a space `M` and let `κ` be a closed curve in
the solid torus. This file is about the Dehn fillings of the complement of the image of the open
solid torus under `ν`, along the image of the boundary torus and the curve `ν ∘ κ`.

* `Manifold3.exists_isDehnFilling_compl_image_comp_homeomorph_iff`: they do not change when `ν`
  is composed with a homeomorphism `h` of `M` onto another space
  (`Manifold3.exists_isDehnFilling_compl_image_of_homeomorph` is one direction, for a map `ν'`
  with `ν' x = h (ν x)`).
* `Manifold3.exists_isDehnFilling_compl_image_comp_iff`: reparametrising the solid torus by a
  map `τ` that keeps the open solid torus and the boundary torus replaces `κ` by `τ ∘ κ`.
* `Manifold3.exists_isDehnFilling_compl_image_twist_iff`: for the `k`-fold twist
  `(a, w) ↦ (a, aᵏ w)`, which replaces the longitude `λ` of the solid torus by `λ + k μ`, the
  curve `u ↦ (uᵠ, uᵖ)` becomes the curve `u ↦ (uᵠ, u^(p + k q))`.
* `Manifold3.exists_isDehnFilling_compl_image_slope`: for an embedding `ν` into a Hausdorff
  space, whose complement of the open solid torus is a 3-manifold with the boundary torus in its
  boundary, and coprime `p`, `q` there is a Dehn filling along the curve `u ↦ ν (uᵠ, uᵖ)`.
* `Manifold3.isTopologicalManifold_compl_image_comp_solidTorusShrink`,
  `Manifold3.preimage_image_comp_solidTorusShrink_subset_boundary`: in a 3-manifold, the
  complement of the open solid torus of half the thickness, `ν ∘ Manifold3.solidTorusShrink`, is
  a 3-manifold with the thinner boundary torus in its boundary, provided the image of the open
  solid torus is open; nothing is asked of the boundary torus of `ν` itself, which may be wild.
* `Manifold3.exists_isDehnFilling_compl_image_shrink_iff`: in a 3-manifold, the Dehn fillings
  along the curve `u ↦ (uᵠ, uᵖ)` do not change when `ν` is replaced by its restriction
  `ν ∘ Manifold3.solidTorusShrink` to the solid torus of half the thickness, provided the image
  of the open solid torus is open and its complement is a 3-manifold with the boundary torus in
  its boundary. One direction, `Manifold3.IsDehnFillingGluing.exists_shrink`, adds the collar
  between the two solid tori to the complement; the other follows from the existence and the
  uniqueness of Dehn fillings.
-/

open Set Metric Topology

universe u

namespace Manifold3

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

/-- A homeomorphism `h` of `M` onto `M'` restricts to a homeomorphism of the complement of a
subset `A` onto the complement of a subset `A'`, provided `A'` is the image of `A`. -/
theorem exists_homeomorph_compl_of_image_eq (h : M ≃ₜ M') {A : Set M} {A' : Set M'}
    (hA : h '' A = A') : ∃ e : ↥Aᶜ ≃ₜ ↥A'ᶜ, ∀ x, (e x : M') = h x := by
  have h1 : h '' Aᶜ = A'ᶜ := by rw [image_compl_eq h.bijective, hA]
  exact ⟨(h.image Aᶜ).trans (Homeomorph.setCongr h1), fun _ => rfl⟩

/-- Let `h` be a homeomorphism of `M` onto `M'`, and let `ν`, `ν'` be maps of the solid torus into
`M` and `M'` with `ν' = h ∘ ν`. A Dehn filling of the complement of the open solid torus of `ν`,
along its boundary torus and the curve `ν ∘ κ`, is a Dehn filling of the complement of the open
solid torus of `ν'`, along its boundary torus and the curve `ν' ∘ κ`. -/
theorem exists_isDehnFilling_compl_image_of_homeomorph (h : M ≃ₜ M')
    {ν : Circle × closedBall (0 : ℂ) 1 → M} {ν' : Circle × closedBall (0 : ℂ) 1 → M'}
    (hν : ∀ x, ν' x = h (ν x)) (κ : Circle → Circle × closedBall (0 : ℂ) 1)
    {W : Type*} [TopologicalSpace W]
    (H : ∃ c : Circle → ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
      (∀ u, (c u : M) = ν (κ u)) ∧
        IsDehnFilling ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
          (fun _ : Fin 1 => Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1})) (fun _ => c) W) :
    ∃ c : Circle → ↥(ν' '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
      (∀ u, (c u : M') = ν' (κ u)) ∧
        IsDehnFilling ↥(ν' '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
          (fun _ : Fin 1 => Subtype.val ⁻¹' (ν' '' {x | ‖(x.2 : ℂ)‖ = 1})) (fun _ => c) W := by
  obtain ⟨c, hc, hfill⟩ := H
  have himg : ∀ S : Set (Circle × closedBall (0 : ℂ) 1), h '' (ν '' S) = ν' '' S := by
    intro S
    rw [image_image]
    exact image_congr fun x _ => (hν x).symm
  obtain ⟨e, he⟩ := exists_homeomorph_compl_of_image_eq h (himg {x | ‖(x.2 : ℂ)‖ < 1})
  refine ⟨fun u => e (c u), fun u => by rw [he, hc, hν], ?_⟩
  have hfill' := IsDehnFilling.of_homeomorph e hfill
  have hT : (fun _ : Fin 1 => e '' (Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1}))) =
      fun _ : Fin 1 => Subtype.val ⁻¹' (ν' '' {x | ‖(x.2 : ℂ)‖ = 1}) := by
    have hB := himg {x | ‖(x.2 : ℂ)‖ = 1}
    funext _
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      show (e x : M') ∈ ν' '' {x | ‖(x.2 : ℂ)‖ = 1}
      rw [he, ← hB]
      exact mem_image_of_mem h hx
    · intro hy
      have hy' : (y : M') ∈ h '' (ν '' {x | ‖(x.2 : ℂ)‖ = 1}) := by
        rw [hB]
        exact hy
      obtain ⟨z, hz, hzy⟩ := hy'
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      have h1 : h (e.symm y : M) = h z := by
        rw [← he, e.apply_symm_apply, hzy]
      rw [mem_preimage, h.injective h1]
      exact hz
  rw [hT] at hfill'
  exact hfill'

/-- **Solid torus surgery is invariant under homeomorphisms of the ambient space.** Let `h` be a
homeomorphism of `M` onto `M'` and `ν` a map of the solid torus into `M`. The Dehn fillings of
the complement of the open solid torus of `h ∘ ν`, along its boundary torus and the curve
`h ∘ ν ∘ κ`, are the Dehn fillings of the complement of the open solid torus of `ν`, along its
boundary torus and the curve `ν ∘ κ`. -/
theorem exists_isDehnFilling_compl_image_comp_homeomorph_iff (h : M ≃ₜ M')
    (ν : Circle × closedBall (0 : ℂ) 1 → M) (κ : Circle → Circle × closedBall (0 : ℂ) 1)
    (W : Type*) [TopologicalSpace W] :
    (∃ c : Circle → ↥((h ∘ ν) '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
      (∀ u, (c u : M') = (h ∘ ν) (κ u)) ∧
        IsDehnFilling ↥((h ∘ ν) '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
          (fun _ : Fin 1 => Subtype.val ⁻¹' ((h ∘ ν) '' {x | ‖(x.2 : ℂ)‖ = 1}))
          (fun _ => c) W) ↔
      ∃ c : Circle → ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
        (∀ u, (c u : M) = ν (κ u)) ∧
          IsDehnFilling ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
            (fun _ : Fin 1 => Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1})) (fun _ => c) W :=
  ⟨exists_isDehnFilling_compl_image_of_homeomorph h.symm
      (fun x => (h.symm_apply_apply (ν x)).symm) κ,
    exists_isDehnFilling_compl_image_of_homeomorph h (fun _ => rfl) κ⟩

/-- **Reparametrising the solid torus.** Let `τ` be a self-map of the solid torus `S¹ × D²` which
maps the open solid torus onto itself and the boundary torus onto itself. The Dehn fillings of
the complement of the open solid torus of `ν ∘ τ`, along its boundary torus and the curve
`ν ∘ τ ∘ κ`, are the Dehn fillings of the complement of the open solid torus of `ν`, along its
boundary torus and the same curve. -/
theorem exists_isDehnFilling_compl_image_comp_iff
    (τ : Circle × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1)
    (hlt : τ '' {x | ‖(x.2 : ℂ)‖ < 1} = {x | ‖(x.2 : ℂ)‖ < 1})
    (heq : τ '' {x | ‖(x.2 : ℂ)‖ = 1} = {x | ‖(x.2 : ℂ)‖ = 1})
    (ν : Circle × closedBall (0 : ℂ) 1 → M) (κ : Circle → Circle × closedBall (0 : ℂ) 1)
    (W : Type*) [TopologicalSpace W] :
    (∃ c : Circle → ↥((ν ∘ τ) '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
      (∀ u, (c u : M) = (ν ∘ τ) (κ u)) ∧
        IsDehnFilling ↥((ν ∘ τ) '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
          (fun _ : Fin 1 => Subtype.val ⁻¹' ((ν ∘ τ) '' {x | ‖(x.2 : ℂ)‖ = 1}))
          (fun _ => c) W) ↔
      ∃ c : Circle → ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
        (∀ u, (c u : M) = ν (τ (κ u))) ∧
          IsDehnFilling ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
            (fun _ : Fin 1 => Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1})) (fun _ => c) W := by
  have h1 : (ν ∘ τ) '' {x | ‖(x.2 : ℂ)‖ < 1} = ν '' {x | ‖(x.2 : ℂ)‖ < 1} := by
    rw [image_comp, hlt]
  have h2 : (ν ∘ τ) '' {x | ‖(x.2 : ℂ)‖ = 1} = ν '' {x | ‖(x.2 : ℂ)‖ = 1} := by
    rw [image_comp, heq]
  have hE : ((ν ∘ τ) '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ = (ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ := by rw [h1]
  have hmem : ∀ {y : M}, y ∈ ((ν ∘ τ) '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ ↔
      y ∈ (ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ := fun {y} => by rw [hE]
  constructor
  · rintro ⟨c, hc, hfill⟩
    refine ⟨fun u => ⟨c u, hmem.1 (c u).2⟩, fun u => hc u, ?_⟩
    rw [h2] at hfill
    exact (isDehnFilling_subtype_congr hE _ (fun _ => c) _ (fun _ _ => rfl) W).1 hfill
  · rintro ⟨c, hc, hfill⟩
    refine ⟨fun u => ⟨c u, hmem.2 (c u).2⟩, fun u => hc u, ?_⟩
    rw [h2]
    exact (isDehnFilling_subtype_congr hE _ _ (fun _ => c) (fun _ _ => rfl) W).2 hfill

/-- The `k`-fold twist `(a, w) ↦ (a, aᵏ w)` of the solid torus is undone by the `-k`-fold
twist. -/
theorem solidTorusTwist_solidTorusTwist_neg (k : ℤ) (y : Circle × closedBall (0 : ℂ) 1) :
    Knot.solidTorusTwist k (Knot.solidTorusTwist (-k) y) = y := by
  refine Prod.ext rfl (Subtype.ext ?_)
  show ((y.1 ^ k : Circle) : ℂ) * (((y.1 ^ (-k) : Circle) : ℂ) * (y.2 : ℂ)) = (y.2 : ℂ)
  rw [← mul_assoc, ← Circle.coe_mul, ← zpow_add, add_neg_cancel, zpow_zero, Circle.coe_one,
    one_mul]

/-- A map `ν` of the solid torus is an embedding exactly if its composition with the `k`-fold
twist of the solid torus is one. -/
theorem isEmbedding_comp_solidTorusTwist_iff (k : ℤ) (ν : Circle × closedBall (0 : ℂ) 1 → M) :
    IsEmbedding (ν ∘ Knot.solidTorusTwist k) ↔ IsEmbedding ν := by
  refine ⟨fun h => ?_, fun h => h.comp (Knot.isEmbedding_solidTorusTwist k)⟩
  have h1 : ν = (ν ∘ Knot.solidTorusTwist k) ∘ Knot.solidTorusTwist (-k) := by
    funext y
    show ν y = ν (Knot.solidTorusTwist k (Knot.solidTorusTwist (-k) y))
    rw [solidTorusTwist_solidTorusTwist_neg]
  rw [h1]
  exact h.comp (Knot.isEmbedding_solidTorusTwist (-k))

/-- The `k`-fold twist `(a, w) ↦ (a, aᵏ w)` of the solid torus maps the set of the points at a
given distance from the core circle onto itself. -/
theorem image_solidTorusTwist_norm (k : ℤ) (P : ℝ → Prop) :
    Knot.solidTorusTwist k '' {x | P ‖(x.2 : ℂ)‖} = {x | P ‖(x.2 : ℂ)‖} := by
  have hn : ∀ (j : ℤ) (x : Circle × closedBall (0 : ℂ) 1),
      ‖((Knot.solidTorusTwist j x).2 : ℂ)‖ = ‖(x.2 : ℂ)‖ := by
    intro j x
    show ‖((x.1 ^ j : Circle) : ℂ) * (x.2 : ℂ)‖ = ‖(x.2 : ℂ)‖
    rw [norm_mul, Circle.norm_coe, one_mul]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    show P ‖((Knot.solidTorusTwist k x).2 : ℂ)‖
    rw [hn]
    exact hx
  · intro hy
    refine ⟨Knot.solidTorusTwist (-k) y, ?_, solidTorusTwist_solidTorusTwist_neg k y⟩
    show P ‖((Knot.solidTorusTwist (-k) y).2 : ℂ)‖
    rw [hn]
    exact hy

/-- **Change of the longitude.** Let `ν` be a map of the solid torus and let `ν'` be `ν` composed
with the `k`-fold twist `(a, w) ↦ (a, aᵏ w)`: the two maps have the same image and the same
meridian, and the longitude of `ν'` is the longitude of `ν` plus `k` meridians. The Dehn fillings
for `ν'` along the curve `u ↦ (uᵠ, uᵖ)`, of class `p μ + q λ'`, are the Dehn fillings for `ν`
along the curve `u ↦ (uᵠ, u^(p + k q))`, of class `(p + k q) μ + q λ`. -/
theorem exists_isDehnFilling_compl_image_twist_iff (k p q : ℤ)
    (ν : Circle × closedBall (0 : ℂ) 1 → M) (W : Type*) [TopologicalSpace W] :
    (∃ c : Circle → ↥((ν ∘ Knot.solidTorusTwist k) '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
      (∀ u, (c u : M) = (ν ∘ Knot.solidTorusTwist k) (u ^ q, ⟨((u ^ p : Circle) : ℂ),
        mem_closedBall_zero_iff.mpr (Circle.norm_coe (u ^ p)).le⟩)) ∧
        IsDehnFilling ↥((ν ∘ Knot.solidTorusTwist k) '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
          (fun _ : Fin 1 =>
            Subtype.val ⁻¹' ((ν ∘ Knot.solidTorusTwist k) '' {x | ‖(x.2 : ℂ)‖ = 1}))
          (fun _ => c) W) ↔
      ∃ c : Circle → ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
        (∀ u, (c u : M) = ν (u ^ q, ⟨((u ^ (p + k * q) : Circle) : ℂ),
          mem_closedBall_zero_iff.mpr (Circle.norm_coe (u ^ (p + k * q))).le⟩)) ∧
          IsDehnFilling ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
            (fun _ : Fin 1 => Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1})) (fun _ => c) W := by
  have hκ : ∀ u : Circle, Knot.solidTorusTwist k (u ^ q, ⟨((u ^ p : Circle) : ℂ),
      mem_closedBall_zero_iff.mpr (Circle.norm_coe (u ^ p)).le⟩) =
      (u ^ q, ⟨((u ^ (p + k * q) : Circle) : ℂ),
        mem_closedBall_zero_iff.mpr (Circle.norm_coe (u ^ (p + k * q))).le⟩) := by
    intro u
    refine Prod.ext rfl (Subtype.ext ?_)
    show (((u ^ q) ^ k : Circle) : ℂ) * ((u ^ p : Circle) : ℂ) = ((u ^ (p + k * q) : Circle) : ℂ)
    rw [← Circle.coe_mul, ← zpow_mul, ← zpow_add, add_comm, mul_comm]
  have h := exists_isDehnFilling_compl_image_comp_iff (Knot.solidTorusTwist k)
    (image_solidTorusTwist_norm k (· < 1)) (image_solidTorusTwist_norm k (· = 1)) ν
    (fun u => (u ^ q, ⟨((u ^ p : Circle) : ℂ),
      mem_closedBall_zero_iff.mpr (Circle.norm_coe (u ^ p)).le⟩)) W
  simp only [hκ] at h
  exact h

/-- The map `(u, v) ↦ (uᵠ vˢ, uᵖ vʳ)` of the torus `S¹ × S¹`; it maps the circle `v = 1` onto
the curve `u ↦ (uᵠ, uᵖ)`. -/
noncomputable def torusSlopeMap (p q r s : ℤ) (x : Circle × Circle) : Circle × Circle :=
  (x.1 ^ q * x.2 ^ s, x.1 ^ p * x.2 ^ r)

/-- The map `(u, v) ↦ (uᵠ vˢ, uᵖ vʳ)` of the torus is continuous. -/
theorem continuous_torusSlopeMap (p q r s : ℤ) : Continuous (torusSlopeMap p q r s) :=
  ((continuous_fst.zpow q).mul (continuous_snd.zpow s)).prodMk
    ((continuous_fst.zpow p).mul (continuous_snd.zpow r))

/-- Two maps of the torus of the form `(u, v) ↦ (uᵠ vˢ, uᵖ vʳ)` compose to the identity if the
product of their matrices of exponents is the identity matrix. -/
theorem torusSlopeMap_torusSlopeMap {p q r s p' q' r' s' : ℤ} (h1 : q * q' + p * s' = 1)
    (h2 : s * q' + r * s' = 0) (h3 : q * p' + p * r' = 0) (h4 : s * p' + r * r' = 1)
    (x : Circle × Circle) :
    torusSlopeMap p' q' r' s' (torusSlopeMap p q r s x) = x := by
  obtain ⟨u, v⟩ := x
  refine Prod.ext ?_ ?_
  · show (u ^ q * v ^ s) ^ q' * (u ^ p * v ^ r) ^ s' = u
    rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm,
      ← zpow_add, ← zpow_add, h1, h2, zpow_one, zpow_zero, mul_one]
  · show (u ^ q * v ^ s) ^ p' * (u ^ p * v ^ r) ^ r' = v
    rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm,
      ← zpow_add, ← zpow_add, h3, h4, zpow_one, zpow_zero, one_mul]

/-- **Existence of the surgery.** Let `ν` be an embedding of the solid torus `S¹ × D²` into a
Hausdorff space `M` such that the complement of the image of the open solid torus is a
3-manifold with the image of the boundary torus in its boundary, and let `p`, `q` be coprime
integers. Then some space is a Dehn filling of this complement, along the image of the boundary
torus and the curve `u ↦ ν (uᵠ, uᵖ)`. -/
theorem exists_isDehnFilling_compl_image_slope {M : Type u} [TopologicalSpace M] [T2Space M]
    {ν : Circle × closedBall (0 : ℂ) 1 → M} (hν : IsEmbedding ν) {p q : ℤ}
    (hpq : IsCoprime p q)
    (hN : TopManifold.IsTopologicalManifold 3 ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ)
    (hbd : Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1}) ⊆
      TopManifold.boundary 3 ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ) :
    ∃ (W : Type u) (_ : TopologicalSpace W),
      ∃ c : Circle → ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
        (∀ u, (c u : M) = ν (u ^ q, ⟨((u ^ p : Circle) : ℂ),
          mem_closedBall_zero_iff.mpr (Circle.norm_coe (u ^ p)).le⟩)) ∧
          IsDehnFilling ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
            (fun _ : Fin 1 => Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1})) (fun _ => c) W := by
  obtain ⟨a, b, hab⟩ := hpq
  have hleft : ∀ x, torusSlopeMap (-p) b q a (torusSlopeMap p q b (-a) x) = x :=
    torusSlopeMap_torusSlopeMap (by linarith) (by ring) (by ring) (by linarith)
  have hright : ∀ x, torusSlopeMap p q b (-a) (torusSlopeMap (-p) b q a x) = x :=
    torusSlopeMap_torusSlopeMap (by linarith) (by ring) (by ring) (by linarith)
  -- the boundary torus of the solid torus, parametrised along the slope
  let d : Circle → closedBall (0 : ℂ) 1 := fun u =>
    ⟨(u : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩
  have hd : Continuous d := continuous_subtype_val.subtype_mk _
  have hdinj : Function.Injective d := fun u v h =>
    Circle.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) h)
  let A : Circle × Circle → Circle × closedBall (0 : ℂ) 1 := fun x =>
    ((torusSlopeMap p q b (-a) x).1, d (torusSlopeMap p q b (-a) x).2)
  have hA : Continuous A :=
    (continuous_fst.comp (continuous_torusSlopeMap p q b (-a))).prodMk
      (hd.comp (continuous_snd.comp (continuous_torusSlopeMap p q b (-a))))
  have hAinj : Function.Injective A := by
    intro x y hxy
    have hxy' : ((torusSlopeMap p q b (-a) x).1, d (torusSlopeMap p q b (-a) x).2) =
        ((torusSlopeMap p q b (-a) y).1, d (torusSlopeMap p q b (-a) y).2) := hxy
    have h1 : torusSlopeMap p q b (-a) x = torusSlopeMap p q b (-a) y :=
      Prod.ext (Prod.ext_iff.1 hxy').1 (hdinj (Prod.ext_iff.1 hxy').2)
    rw [← hleft x, ← hleft y, h1]
  have hAn : ∀ x, ‖((A x).2 : ℂ)‖ = 1 := fun x => Circle.norm_coe _
  let φ : Circle × Circle → ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ := fun x =>
    ⟨ν (A x), apply_mem_compl_image_of_norm_eq_one hν.injective (hAn x)⟩
  have hφ : IsClosedEmbedding φ :=
    ((hν.continuous.comp hA).subtype_mk _).isClosedEmbedding fun x y hxy =>
      hAinj (hν.injective (congrArg Subtype.val hxy))
  have hrange : range φ = Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1}) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨A x, hAn x, rfl⟩
    · rintro ⟨x, hx, hxy⟩
      have hx' : ‖(x.2 : ℂ)‖ = 1 := hx
      let v : Circle := ⟨(x.2 : ℂ), mem_sphere_zero_iff_norm.2 hx'⟩
      refine ⟨torusSlopeMap (-p) b q a (x.1, v), Subtype.ext ?_⟩
      rw [← hxy]
      show ν (A (torusSlopeMap (-p) b q a (x.1, v))) = ν x
      congr 1
      show ((torusSlopeMap p q b (-a) (torusSlopeMap (-p) b q a (x.1, v))).1,
        d (torusSlopeMap p q b (-a) (torusSlopeMap (-p) b q a (x.1, v))).2) = x
      rw [hright]
  obtain ⟨W, tW, hW⟩ := exists_isDehnFilling (fun _ : Fin 1 => φ) (fun _ => hφ)
    (fun i k hik => absurd (Subsingleton.elim i k) hik) hN fun _ => hrange.trans_subset hbd
  refine ⟨W, tW, fun u => φ (u, 1), fun u => ?_, ?_⟩
  · show ν (A (u, 1)) = _
    congr 1
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show u ^ q * 1 ^ (-a) = u ^ q
      rw [one_zpow, mul_one]
    · show ((u ^ p * 1 ^ b : Circle) : ℂ) = ((u ^ p : Circle) : ℂ)
      rw [one_zpow, mul_one]
  · rw [hrange] at hW
    exact hW

section Thickness

open SolidTorusExtension

/-- The solid torus `S¹ × D²` shrunk to half its thickness: the map `(a, w) ↦ (a, w/2)` of
`Knot.halfSolidTorus`, as a map of the closed solid torus into itself. -/
noncomputable def solidTorusShrink (x : Circle × closedBall (0 : ℂ) 1) :
    Circle × closedBall (0 : ℂ) 1 :=
  ((Knot.halfSolidTorus x).1,
    ⟨((Knot.halfSolidTorus x).2 : ℂ), ball_subset_closedBall (Knot.halfSolidTorus x).2.2⟩)

/-- Shrinking the solid torus halves the distance to the core circle. -/
theorem norm_solidTorusShrink (x : Circle × closedBall (0 : ℂ) 1) :
    ‖((solidTorusShrink x).2 : ℂ)‖ = ‖(x.2 : ℂ)‖ / 2 := by
  show ‖(x.2 : ℂ) / 2‖ = ‖(x.2 : ℂ)‖ / 2
  rw [norm_div, Complex.norm_ofNat]

/-- Shrinking the solid torus is injective. -/
theorem injective_solidTorusShrink : Function.Injective solidTorusShrink := by
  intro x y h
  have h1 : (solidTorusShrink x).1 = (solidTorusShrink y).1 := congrArg Prod.fst h
  have h2 : (x.2 : ℂ) / 2 = (y.2 : ℂ) / 2 :=
    congrArg (fun z : Circle × closedBall (0 : ℂ) 1 => (z.2 : ℂ)) h
  have h3 : (x.2 : ℂ) = (y.2 : ℂ) := by
    have := congrArg (fun z : ℂ => z * 2) h2
    simpa using this
  exact Prod.ext h1 (Subtype.ext h3)

/-- Shrinking the solid torus is continuous. -/
theorem continuous_solidTorusShrink : Continuous solidTorusShrink :=
  continuous_fst.prodMk
    (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).div_const 2) _)

/-- Shrinking the solid torus is an embedding. -/
theorem isEmbedding_solidTorusShrink : IsEmbedding solidTorusShrink :=
  (continuous_solidTorusShrink.isClosedEmbedding injective_solidTorusShrink).isEmbedding

/-- Shrinking the solid torus maps the core circle onto itself. -/
theorem image_solidTorusShrink_core :
    solidTorusShrink '' {p | (p.2 : ℂ) = 0} = {p | (p.2 : ℂ) = 0} := by
  ext x
  constructor
  · rintro ⟨x₀, hx₀, rfl⟩
    have h0 : (x₀.2 : ℂ) = 0 := hx₀
    show (x₀.2 : ℂ) / 2 = 0
    rw [h0, zero_div]
  · intro hx
    have h0 : (x.2 : ℂ) = 0 := hx
    refine ⟨x, hx, Prod.ext rfl (Subtype.ext ?_)⟩
    show (x.2 : ℂ) / 2 = (x.2 : ℂ)
    rw [h0, zero_div]

/-- Every point of the solid torus at distance at most `1/2` from the core circle is the shrunk
image of a point. -/
theorem exists_solidTorusShrink_eq (x : Circle × closedBall (0 : ℂ) 1)
    (hx : ‖(x.2 : ℂ)‖ ≤ 1 / 2) : ∃ x₀, solidTorusShrink x₀ = x := by
  have hmem : (2 : ℂ) * (x.2 : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_ofNat]
    linarith
  refine ⟨(x.1, ⟨2 * (x.2 : ℂ), hmem⟩), Prod.ext rfl (Subtype.ext ?_)⟩
  show (2 : ℂ) * (x.2 : ℂ) / 2 = (x.2 : ℂ)
  ring

/-- Shrinking the solid torus maps the open solid torus onto the open solid torus of half the
thickness. -/
theorem image_solidTorusShrink_lt :
    solidTorusShrink '' {x | ‖(x.2 : ℂ)‖ < 1} = {x | ‖(x.2 : ℂ)‖ < 1 / 2} := by
  ext x
  constructor
  · rintro ⟨x₀, hx₀, rfl⟩
    have h0 : ‖(x₀.2 : ℂ)‖ < 1 := hx₀
    show ‖((solidTorusShrink x₀).2 : ℂ)‖ < 1 / 2
    rw [norm_solidTorusShrink]
    linarith
  · intro hx
    have h0 : ‖(x.2 : ℂ)‖ < 1 / 2 := hx
    obtain ⟨x₀, hx₀⟩ := exists_solidTorusShrink_eq x h0.le
    refine ⟨x₀, ?_, hx₀⟩
    show ‖(x₀.2 : ℂ)‖ < 1
    have h1 := norm_solidTorusShrink x₀
    rw [hx₀] at h1
    linarith

/-- The solid torus `D² × S¹` shrunk to half its thickness: `(z, v) ↦ (z/2, v)`. -/
noncomputable def solidTorusHalf (x : closedBall (0 : ℂ) 1 × Circle) :
    closedBall (0 : ℂ) 1 × Circle :=
  ((solidTorusShrink (x.2, x.1)).2, x.2)

/-- Shrinking the solid torus `D² × S¹` halves the distance to the core circle. -/
theorem norm_solidTorusHalf (x : closedBall (0 : ℂ) 1 × Circle) :
    ‖((solidTorusHalf x).1 : ℂ)‖ = ‖(x.1 : ℂ)‖ / 2 :=
  norm_solidTorusShrink (x.2, x.1)

/-- Shrinking the solid torus `D² × S¹` is a closed embedding. -/
theorem isClosedEmbedding_solidTorusHalf : IsClosedEmbedding solidTorusHalf := by
  have hc : Continuous solidTorusHalf :=
    (continuous_snd.comp (continuous_solidTorusShrink.comp
      (continuous_snd.prodMk continuous_fst))).prodMk continuous_snd
  refine hc.isClosedEmbedding fun x y h => ?_
  have ha : (solidTorusHalf x).2 = (solidTorusHalf y).2 := congrArg Prod.snd h
  have hb : (solidTorusHalf x).1 = (solidTorusHalf y).1 := congrArg Prod.fst h
  have h1 : solidTorusShrink (x.2, x.1) = solidTorusShrink (y.2, y.1) := Prod.ext ha hb
  have h2 : (x.2, x.1) = (y.2, y.1) := injective_solidTorusShrink h1
  exact Prod.ext (Prod.ext_iff.1 h2).2 (Prod.ext_iff.1 h2).1

/-- Every point of the solid torus `D² × S¹` at distance at most `1/2` from the core circle is
the shrunk image of a point. -/
theorem exists_solidTorusHalf_eq (v : closedBall (0 : ℂ) 1 × Circle)
    (hv : ‖(v.1 : ℂ)‖ ≤ 1 / 2) : ∃ v₀, solidTorusHalf v₀ = v := by
  obtain ⟨x₀, hx₀⟩ := exists_solidTorusShrink_eq (v.2, v.1) hv
  refine ⟨(x₀.2, x₀.1), ?_⟩
  show ((solidTorusShrink (x₀.1, x₀.2)).2, x₀.1) = v
  rw [Prod.mk.eta, hx₀]
  have h1 : x₀.1 = v.2 := congrArg Prod.fst hx₀
  rw [h1]

/-- The points of the solid torus `S¹ × D²` at distance at least `1/2` from the core circle. -/
abbrev SolidTorusShell : Type := {x : Circle × closedBall (0 : ℂ) 1 // 1 / 2 ≤ ‖(x.2 : ℂ)‖}

/-- The shell of the solid torus is compact. -/
theorem compactSpace_solidTorusShell : CompactSpace SolidTorusShell := by
  have hc : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hcl : IsClosed {x : Circle × closedBall (0 : ℂ) 1 | 1 / 2 ≤ ‖(x.2 : ℂ)‖} :=
    isClosed_le continuous_const
      (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
  exact isCompact_iff_compactSpace.1 hcl.isCompact

/-- The annulus `1/2 ≤ |z| ≤ 1` of the complex plane. -/
def shellAnnulus : Set ℂ := closedBall (0 : ℂ) 1 \ ball (0 : ℂ) (1 / 2)

/-- A point lies in the annulus `1/2 ≤ |z| ≤ 1` exactly when it lies in the closed unit disc
outside the open disc of radius `1/2`. -/
theorem mem_shellAnnulus_iff (z : ℂ) :
    z ∈ shellAnnulus ↔ ‖z - 0‖ ≤ 1 ∧ ∀ _ : Unit, (1 / 2 : ℝ) ≤ ‖z - 0‖ := by
  simp [shellAnnulus]

/-- The shell of the solid torus is the product of the annulus `1/2 ≤ |z| ≤ 1` and the circle:
the point `(a, w)` goes to `(w, a)`. -/
noncomputable def shellHomeomorph : SolidTorusShell ≃ₜ shellAnnulus × Circle where
  toFun x := (⟨(x.1.2 : ℂ), (mem_shellAnnulus_iff _).2
    ⟨by simpa using mem_closedBall_zero_iff.1 x.1.2.2, fun _ => by simpa using x.2⟩⟩, x.1.1)
  invFun p := ⟨(p.2, ⟨(p.1 : ℂ), by simpa using ((mem_shellAnnulus_iff _).1 p.1.2).1⟩),
    by simpa using ((mem_shellAnnulus_iff _).1 p.1.2).2 ()⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The shell of the solid torus is a three-manifold with boundary. -/
theorem isTopologicalManifold_solidTorusShell :
    TopManifold.IsTopologicalManifold 3 SolidTorusShell :=
  (TopManifold.isTopologicalManifold_prod_circle_of_roundHoles (b := fun _ : Unit => (0 : ℂ))
    (r := fun _ => 1 / 2) one_pos (fun _ => by norm_num) mem_shellAnnulus_iff
    (fun _ => by norm_num) fun j k hjk => absurd (Subsingleton.elim j k) hjk).of_homeomorph
    shellHomeomorph.symm

/-- The boundary of the shell of the solid torus consists of the outer torus `|w| = 1` and the
inner torus `|w| = 1/2`. -/
theorem boundary_solidTorusShell :
    TopManifold.boundary 3 SolidTorusShell =
      {x | ‖(x.1.2 : ℂ)‖ = 1 ∨ ‖(x.1.2 : ℂ)‖ = 1 / 2} := by
  rw [← TopManifold.preimage_boundary shellHomeomorph,
    TopManifold.boundary_prod_circle_of_roundHoles (b := fun _ : Unit => (0 : ℂ))
      (r := fun _ => 1 / 2) one_pos (fun _ => by norm_num) mem_shellAnnulus_iff
      (fun _ => by norm_num) fun j k hjk => absurd (Subsingleton.elim j k) hjk]
  ext x
  simp [shellHomeomorph]

/-- The distance of a point of the shell to the core circle, as a point of the unit interval. -/
noncomputable def shellRadius (x : SolidTorusShell) : unitInterval :=
  ⟨‖(x.1.2 : ℂ)‖, norm_nonneg _, mem_closedBall_zero_iff.1 x.1.2.2⟩

/-- The direction `w/|w|` of the disc coordinate of a point `(a, w)` of the shell. -/
noncomputable def shellDir (x : SolidTorusShell) : Circle :=
  toCircle ((x.1.2 : ℂ) / ‖(x.1.2 : ℂ)‖) (by
    have h : ‖(x.1.2 : ℂ)‖ ≠ 0 := (lt_of_lt_of_le (by norm_num) x.2).ne'
    rw [norm_div, Complex.norm_real, norm_norm, div_self h])

/-- The radius of a point of the shell is continuous. -/
theorem continuous_shellRadius : Continuous shellRadius :=
  Continuous.subtype_mk (continuous_norm.comp
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))) _

/-- The direction of a point of the shell is continuous. -/
theorem continuous_shellDir : Continuous shellDir := by
  have h1 : Continuous fun x : SolidTorusShell => (x.1.2 : ℂ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  refine Continuous.subtype_mk (h1.div (Complex.continuous_ofReal.comp (continuous_norm.comp h1))
    fun x => ?_) _
  have h : ‖(x.1.2 : ℂ)‖ ≠ 0 := (lt_of_lt_of_le (by norm_num) x.2).ne'
  exact Complex.ofReal_ne_zero.2 h

/-- A point of the shell is given by its circle coordinate, its radius and its direction. -/
theorem shell_coe_snd (x : SolidTorusShell) :
    (x.1.2 : ℂ) = ((shellRadius x : ℝ) : ℂ) * (shellDir x : ℂ) := by
  have h : ((‖(x.1.2 : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by
    have h' : ‖(x.1.2 : ℂ)‖ ≠ 0 := (lt_of_lt_of_le (by norm_num) x.2).ne'
    exact_mod_cast h'
  show (x.1.2 : ℂ) = ((‖(x.1.2 : ℂ)‖ : ℝ) : ℂ) * ((x.1.2 : ℂ) / ((‖(x.1.2 : ℂ)‖ : ℝ) : ℂ))
  field_simp

/-- A point of the shell on the boundary torus `|w| = 1` is given by its circle coordinate and
its direction. -/
theorem shell_eq_of_norm_eq_one (x : SolidTorusShell) (hx : ‖(x.1.2 : ℂ)‖ = 1) :
    x.1 = (x.1.1, circleToDisc (shellDir x)) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  show (x.1.2 : ℂ) = (x.1.2 : ℂ) / ((‖(x.1.2 : ℂ)‖ : ℝ) : ℂ)
  rw [hx]
  simp

/-- A point of the boundary torus of `S¹ × D²` is given by its circle coordinate and the
direction of its shrunk image. -/
theorem shrink_dir_eq (x : Circle × closedBall (0 : ℂ) 1) (hx : ‖(x.2 : ℂ)‖ = 1)
    (h : 1 / 2 ≤ ‖((solidTorusShrink x).2 : ℂ)‖) :
    (x.1, circleToDisc (shellDir ⟨solidTorusShrink x, h⟩)) = x := by
  refine Prod.ext rfl (Subtype.ext ?_)
  show (x.2 : ℂ) / 2 / ((‖(x.2 : ℂ) / 2‖ : ℝ) : ℂ) = (x.2 : ℂ)
  rw [norm_div, Complex.norm_ofNat, hx]
  push_cast
  field_simp

/-- The shell `1/2 ≤ |w|` of the solid torus `S¹ × D²`, mapped into the solid torus `D² × S¹`
by a homeomorphism `σ` of the torus applied at each radius:
`(a, w) ↦ (|w| σ₁(a, w/|w|), σ₂(a, w/|w|))`. -/
noncomputable def shellMap (σ : Circle × Circle ≃ₜ Circle × Circle) (x : SolidTorusShell) :
    closedBall (0 : ℂ) 1 × Circle :=
  polarPoint (shellRadius x, σ (x.1.1, shellDir x))

section ShellMap

variable (σ : Circle × Circle ≃ₜ Circle × Circle)

/-- The shell map is continuous. -/
theorem continuous_shellMap : Continuous (shellMap σ) :=
  continuous_polarPoint.comp (continuous_shellRadius.prodMk (σ.continuous.comp
    ((continuous_fst.comp continuous_subtype_val).prodMk continuous_shellDir)))

/-- The shell map keeps the distance to the core circle. -/
theorem norm_shellMap (x : SolidTorusShell) : ‖((shellMap σ x).1 : ℂ)‖ = ‖(x.1.2 : ℂ)‖ :=
  norm_polarPoint _

/-- The shell map is injective. -/
theorem injective_shellMap : Function.Injective (shellMap σ) := by
  intro x y h
  have hr : shellRadius x = shellRadius y := by
    apply Subtype.ext
    show ‖(x.1.2 : ℂ)‖ = ‖(y.1.2 : ℂ)‖
    rw [← norm_shellMap σ x, ← norm_shellMap σ y, h]
  have hpos : 0 < (shellRadius y : ℝ) := lt_of_lt_of_le (by norm_num) y.2
  unfold shellMap at h
  rw [hr] at h
  obtain ⟨h1, h2⟩ := polarPoint_injective_of_pos hpos h
  have h3 : (x.1.1, shellDir x) = (y.1.1, shellDir y) := σ.injective (Prod.ext h1 h2)
  have h4 : x.1.1 = y.1.1 := (Prod.ext_iff.1 h3).1
  have h5 : shellDir x = shellDir y := (Prod.ext_iff.1 h3).2
  apply Subtype.ext
  refine Prod.ext h4 (Subtype.ext ?_)
  rw [shell_coe_snd x, shell_coe_snd y, hr, h5]

/-- The shell map covers the collar `1/2 ≤ |z|` of the solid torus `D² × S¹`. -/
theorem exists_shellMap_eq (v : closedBall (0 : ℂ) 1 × Circle) (hv : 1 / 2 ≤ ‖(v.1 : ℂ)‖) :
    ∃ x, shellMap σ x = v := by
  obtain ⟨⟨r, u, w⟩, h⟩ := surjective_polarPoint v
  have hr : (r : ℝ) = ‖(v.1 : ℂ)‖ := by rw [← h, norm_polarPoint]
  have hr0 : (r : ℝ) ≠ 0 := by rw [hr]; exact (lt_of_lt_of_le (by norm_num) hv).ne'
  have hn : ‖((r : ℝ) : ℂ) * ((σ.symm (u, w)).2 : ℂ)‖ = r := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg r.2.1]
  have hmem : ((r : ℝ) : ℂ) * ((σ.symm (u, w)).2 : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, hn]
    exact r.2.2
  have hshell : (1 : ℝ) / 2 ≤ ‖((r : ℝ) : ℂ) * ((σ.symm (u, w)).2 : ℂ)‖ := by
    rw [hn, hr]
    exact hv
  refine ⟨⟨((σ.symm (u, w)).1, ⟨((r : ℝ) : ℂ) * ((σ.symm (u, w)).2 : ℂ), hmem⟩), hshell⟩, ?_⟩
  have h1 : shellRadius ⟨((σ.symm (u, w)).1,
      ⟨((r : ℝ) : ℂ) * ((σ.symm (u, w)).2 : ℂ), hmem⟩), hshell⟩ = r := Subtype.ext hn
  have h2 : shellDir ⟨((σ.symm (u, w)).1,
      ⟨((r : ℝ) : ℂ) * ((σ.symm (u, w)).2 : ℂ), hmem⟩), hshell⟩ = (σ.symm (u, w)).2 := by
    apply Circle.ext
    show ((r : ℝ) : ℂ) * ((σ.symm (u, w)).2 : ℂ) /
      ((‖((r : ℝ) : ℂ) * ((σ.symm (u, w)).2 : ℂ)‖ : ℝ) : ℂ) = ((σ.symm (u, w)).2 : ℂ)
    rw [hn]
    have hr' : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0
    field_simp
  unfold shellMap
  rw [h1, h2]
  show polarPoint (r, σ ((σ.symm (u, w)).1, (σ.symm (u, w)).2)) = v
  rw [Prod.mk.eta, σ.apply_symm_apply]
  exact h

/-- On the boundary torus `|w| = 1` the shell map is the homeomorphism `σ` of the torus. -/
theorem shellMap_of_norm_eq_one (x : SolidTorusShell) (hx : ‖(x.1.2 : ℂ)‖ = 1) :
    shellMap σ x = torusToSolidTorus (σ (x.1.1, shellDir x)) := by
  have h1 : shellRadius x = 1 := Subtype.ext hx
  unfold shellMap
  rw [h1]
  refine Prod.ext (Subtype.ext ?_) rfl
  show (((1 : unitInterval) : ℝ) : ℂ) * ((σ (x.1.1, shellDir x)).1 : ℂ) =
    ((σ (x.1.1, shellDir x)).1 : ℂ)
  simp

/-- On the inner torus `|w| = 1/2` the shell map is the homeomorphism `σ` of the torus, followed
by the inclusion of the torus as the torus of radius `1/2` of the solid torus `D² × S¹`. -/
theorem shellMap_of_norm_eq_half (x : SolidTorusShell) (hx : ‖(x.1.2 : ℂ)‖ = 1 / 2) :
    shellMap σ x = solidTorusHalf (torusToSolidTorus (σ (x.1.1, shellDir x))) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  show ((‖(x.1.2 : ℂ)‖ : ℝ) : ℂ) * ((σ (x.1.1, shellDir x)).1 : ℂ) =
    ((σ (x.1.1, shellDir x)).1 : ℂ) / 2
  rw [hx]
  push_cast
  ring

end ShellMap

section Sets

variable {X : Type*} {ν : Circle × closedBall (0 : ℂ) 1 → X}

/-- The complement of the open solid torus of `ν` lies in the complement of the open solid torus
of the shrunk map `ν ∘ solidTorusShrink`. -/
theorem compl_image_subset_compl_image_shrink :
    (ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ ⊆ ((ν ∘ solidTorusShrink) '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ := by
  rintro y hy ⟨x, hx, hxy⟩
  refine hy ⟨solidTorusShrink x, ?_, hxy⟩
  have hx' : ‖(x.2 : ℂ)‖ < 1 := hx
  show ‖((solidTorusShrink x).2 : ℂ)‖ < 1
  rw [norm_solidTorusShrink]
  linarith

/-- For an injective map `ν`, the image of the shell `1/2 ≤ |w|` lies in the complement of the
open solid torus of the shrunk map `ν ∘ solidTorusShrink`. -/
theorem apply_mem_compl_image_shrink (hν : Function.Injective ν) (x : SolidTorusShell) :
    ν x.1 ∈ ((ν ∘ solidTorusShrink) '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ := by
  rintro ⟨x', hx', hxy⟩
  have h1 : solidTorusShrink x' = x.1 := hν hxy
  have h2 := norm_solidTorusShrink x'
  rw [h1] at h2
  have h3 : ‖(x'.2 : ℂ)‖ < 1 := hx'
  have h4 := x.2
  linarith

/-- A point of the complement of the open solid torus of the shrunk map lies in the complement
of the open solid torus of `ν` or in the image of the shell `1/2 ≤ |w|`. -/
theorem mem_compl_image_or_exists_of_mem_compl_image_shrink {y : X}
    (hy : y ∈ ((ν ∘ solidTorusShrink) '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ) :
    y ∈ (ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ ∨ ∃ x : SolidTorusShell, ν x.1 = y := by
  by_cases h : y ∈ ν '' {x | ‖(x.2 : ℂ)‖ < 1}
  · right
    obtain ⟨x, hx, rfl⟩ := h
    refine ⟨⟨x, ?_⟩, rfl⟩
    by_contra hlt
    rw [not_le] at hlt
    have hmem : (2 : ℂ) * (x.2 : ℂ) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_ofNat]
      linarith
    refine hy ⟨(x.1, ⟨2 * (x.2 : ℂ), hmem⟩), ?_, ?_⟩
    · show ‖(2 : ℂ) * (x.2 : ℂ)‖ < 1
      rw [norm_mul, Complex.norm_ofNat]
      linarith
    · show ν (solidTorusShrink (x.1, ⟨2 * (x.2 : ℂ), hmem⟩)) = ν x
      congr 1
      refine Prod.ext rfl (Subtype.ext ?_)
      show (2 : ℂ) * (x.2 : ℂ) / 2 = (x.2 : ℂ)
      ring
  · exact Or.inl h

/-- A point of the solid torus whose image lies in the complement of the open solid torus lies
on the boundary torus. -/
theorem norm_eq_one_of_apply_mem_compl_image {x : Circle × closedBall (0 : ℂ) 1}
    (h : ν x ∈ (ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ) : ‖(x.2 : ℂ)‖ = 1 := by
  have h1 := mem_closedBall_zero_iff.1 x.2.2
  by_contra hne
  exact h ⟨x, lt_of_le_of_ne h1 hne, rfl⟩

/-- The inclusion of the complement of the open solid torus of `ν` into the complement of the
open solid torus of the shrunk map. -/
def complToComplShrink (ν : Circle × closedBall (0 : ℂ) 1 → X)
    (y : ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ) :
    ↥((ν ∘ solidTorusShrink) '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ :=
  ⟨y.1, compl_image_subset_compl_image_shrink y.2⟩

/-- The map of the shell `1/2 ≤ |w|` into the complement of the open solid torus of the shrunk
map. -/
def shellToComplShrink (hν : Function.Injective ν) (x : SolidTorusShell) :
    ↥((ν ∘ solidTorusShrink) '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ :=
  ⟨ν x.1, apply_mem_compl_image_shrink hν x⟩

/-- A point of the complement of the open solid torus of the shrunk map lies on its boundary
torus exactly if it is the image of a point of the inner torus `|w| = 1/2` of the shell. -/
theorem mem_preimage_image_shrink_iff (hν : Function.Injective ν)
    (y : ↥((ν ∘ solidTorusShrink) '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ) :
    y ∈ Subtype.val ⁻¹' ((ν ∘ solidTorusShrink) '' {x | ‖(x.2 : ℂ)‖ = 1}) ↔
      ∃ x : SolidTorusShell, ‖(x.1.2 : ℂ)‖ = 1 / 2 ∧ shellToComplShrink hν x = y := by
  constructor
  · rintro ⟨x₀, hx₀, hy⟩
    have hx₀' : ‖(x₀.2 : ℂ)‖ = 1 := hx₀
    have hn : ‖((solidTorusShrink x₀).2 : ℂ)‖ = 1 / 2 := by rw [norm_solidTorusShrink, hx₀']
    exact ⟨⟨solidTorusShrink x₀, hn.ge⟩, hn, Subtype.ext hy⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨x₀, hx₀⟩ := exists_solidTorusShrink_eq x.1 hx.le
    refine ⟨x₀, ?_, ?_⟩
    · show ‖(x₀.2 : ℂ)‖ = 1
      have h1 := norm_solidTorusShrink x₀
      rw [hx₀, hx] at h1
      linarith
    · show ν (solidTorusShrink x₀) = ν x.1
      rw [hx₀]

end Sets

section Gluing

variable {ν : Circle × closedBall (0 : ℂ) 1 → M}

/-- The restriction of a tube of a subset `K` to the solid torus of half the thickness, rescaled
to the full solid torus, is again a tube of `K`. -/
theorem isTube_comp_solidTorusShrink {K : Set M} (h : Knot.IsTube K ν) :
    Knot.IsTube K (ν ∘ solidTorusShrink) := by
  refine h.comp_of_image_core isEmbedding_solidTorusShrink image_solidTorusShrink_core ?_
  have ho : IsOpen {x : Circle × closedBall (0 : ℂ) 1 | ‖(x.2 : ℂ)‖ < 1 / 2} :=
    isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
      continuous_const
  refine Filter.mem_of_superset (ho.mem_nhdsSet.2 fun p hp => ?_) ?_
  · have hp' : (p.2 : ℂ) = 0 := hp
    show ‖(p.2 : ℂ)‖ < 1 / 2
    rw [hp']
    norm_num
  · rw [← image_solidTorusShrink_lt]
    exact image_subset_range _ _

/-- If the image of the open solid torus under an embedding `ν` is open, so is the image of the
open solid torus of half the thickness. -/
theorem isOpen_image_comp_solidTorusShrink (hν : IsEmbedding ν)
    (hopen : IsOpen (ν '' {x | ‖(x.2 : ℂ)‖ < 1})) :
    IsOpen ((ν ∘ solidTorusShrink) '' {x | ‖(x.2 : ℂ)‖ < 1}) := by
  have ho : IsOpen {x : Circle × closedBall (0 : ℂ) 1 | ‖(x.2 : ℂ)‖ < 1 / 2} :=
    isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
      continuous_const
  obtain ⟨V, hV, hVeq⟩ := hν.isInducing.isOpen_iff.1 ho
  have hset : (ν ∘ solidTorusShrink) '' {x | ‖(x.2 : ℂ)‖ < 1} =
      V ∩ ν '' {x | ‖(x.2 : ℂ)‖ < 1} := by
    rw [image_comp, image_solidTorusShrink_lt]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : ‖(x.2 : ℂ)‖ < 1 / 2 := hx
      have hxV : x ∈ ν ⁻¹' V := by
        rw [hVeq]
        exact hx
      have hx1 : ‖(x.2 : ℂ)‖ < 1 := by linarith
      exact ⟨hxV, x, hx1, rfl⟩
    · rintro ⟨hyV, x, -, rfl⟩
      have hxV : x ∈ ν ⁻¹' V := hyV
      rw [hVeq] at hxV
      exact ⟨x, hxV, rfl⟩
  rw [hset]
  exact hV.inter hopen

/-- If the open solid torus of `ν` is open, the inclusion of its complement into the complement
of the open solid torus of the shrunk map is a closed embedding. -/
theorem isClosedEmbedding_complToComplShrink (hopen : IsOpen (ν '' {x | ‖(x.2 : ℂ)‖ < 1})) :
    IsClosedEmbedding (complToComplShrink ν) := by
  refine ⟨IsEmbedding.inclusion compl_image_subset_compl_image_shrink, ?_⟩
  have h : range (complToComplShrink ν) = Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact x.2
    · intro hy
      exact ⟨⟨y.1, hy⟩, rfl⟩
  rw [h]
  exact hopen.isClosed_compl.preimage continuous_subtype_val

/-- For an embedding `ν` into a Hausdorff space, the map of the shell into the complement of the
open solid torus of the shrunk map is a closed embedding. -/
theorem isClosedEmbedding_shellToComplShrink [T2Space M] (hν : IsEmbedding ν) :
    IsClosedEmbedding (shellToComplShrink hν.injective) := by
  have hc := compactSpace_solidTorusShell
  refine ((hν.continuous.comp continuous_subtype_val).subtype_mk _).isClosedEmbedding ?_
  intro x y hxy
  exact Subtype.ext (hν.injective (congrArg Subtype.val hxy))

/-- For an embedding `ν` into a Hausdorff space with the image of the open solid torus open, the
map of the part `|w| < 1` of the shell into the complement of the open solid torus of the shrunk
map is an open embedding. -/
theorem isOpenEmbedding_shellToComplShrink_comp_val [T2Space M] (hν : IsEmbedding ν)
    (hopen : IsOpen (ν '' {x | ‖(x.2 : ℂ)‖ < 1})) :
    IsOpenEmbedding fun x : {x : SolidTorusShell | ‖(x.1.2 : ℂ)‖ < 1} =>
      shellToComplShrink hν.injective x.1 := by
  refine ⟨(isClosedEmbedding_shellToComplShrink hν).isEmbedding.comp .subtypeVal, ?_⟩
  have h : (range fun x : {x : SolidTorusShell | ‖(x.1.2 : ℂ)‖ < 1} =>
      shellToComplShrink hν.injective x.1) = Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ < 1}) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1.1, x.2, rfl⟩
    · rintro ⟨x₀, hx₀, hy⟩
      rcases mem_compl_image_or_exists_of_mem_compl_image_shrink y.2 with h | ⟨x, hx⟩
      · exact absurd ⟨x₀, hx₀, hy⟩ h
      · have hxx : x.1 = x₀ := hν.injective (hx.trans hy.symm)
        exact ⟨⟨x, show ‖(x.1.2 : ℂ)‖ < 1 from hxx ▸ hx₀⟩, Subtype.ext hx⟩
  rw [h]
  exact hopen.preimage continuous_subtype_val

/-- **The complement of a thinner solid torus is a 3-manifold.** Let `ν` embed the solid torus
`S¹ × D²` in a 3-manifold with the image of the open solid torus open. The complement of the
image of the open solid torus of half the thickness is a 3-manifold with boundary: off the
closed thinner solid torus it is an open subset of the ambient manifold, and inside the solid
torus of `ν` it is the shell `1/2 ≤ |w| < 1`. -/
theorem isTopologicalManifold_compl_image_comp_solidTorusShrink
    (hM : TopManifold.IsTopologicalManifold 3 M) (hν : IsEmbedding ν)
    (hopen : IsOpen (ν '' {x | ‖(x.2 : ℂ)‖ < 1})) :
    TopManifold.IsTopologicalManifold 3
      ↥((ν ∘ solidTorusShrink) '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ := by
  have := hM.t2Space
  have := hM.secondCountableTopology
  refine TopManifold.isTopologicalManifold_of_forall_exists_chart fun y => ?_
  by_cases hy : (y : M) ∈ ν '' {x | ‖(x.2 : ℂ)‖ < 1}
  · -- inside the solid torus of `ν`: a point of the shell
    have ho : IsOpen {x : SolidTorusShell | ‖(x.1.2 : ℂ)‖ < 1} :=
      isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp
        (continuous_snd.comp continuous_subtype_val))) continuous_const
    obtain ⟨x₀, hx₀, hxy⟩ := hy
    rcases mem_compl_image_or_exists_of_mem_compl_image_shrink y.2 with h | ⟨x, hx⟩
    · exact absurd ⟨x₀, hx₀, hxy⟩ h
    · have hxx : x.1 = x₀ := hν.injective (hx.trans hxy.symm)
      obtain ⟨Φ, hΦ⟩ := (isTopologicalManifold_solidTorusShell.of_isOpen
        ho).exists_halfSpace_chart_apply (isOpenEmbedding_shellToComplShrink_comp_val hν hopen)
        ⟨x, show ‖(x.1.2 : ℂ)‖ < 1 from hxx ▸ hx₀⟩
      exact ⟨Φ, (Subtype.ext hx : shellToComplShrink hν.injective x = y) ▸ hΦ⟩
  · -- off the solid torus of `ν`: a point of an open subset of the ambient manifold
    have hK : IsCompact (ν '' {x | ‖(x.2 : ℂ)‖ ≤ 1 / 2}) := by
      have hc : CompactSpace (closedBall (0 : ℂ) 1) :=
        isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
      exact ((isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
        continuous_const).isCompact).image hν.continuous
    have hU : IsOpen (ν '' {x | ‖(x.2 : ℂ)‖ ≤ 1 / 2})ᶜ := hK.isClosed.isOpen_compl
    have hsub : (ν '' {x | ‖(x.2 : ℂ)‖ ≤ 1 / 2})ᶜ ⊆
        ((ν ∘ solidTorusShrink) '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ := by
      rw [image_comp, image_solidTorusShrink_lt]
      exact compl_subset_compl.2 (image_mono fun x (hx : ‖(x.2 : ℂ)‖ < 1 / 2) => hx.le)
    have hyU : (y : M) ∈ (ν '' {x | ‖(x.2 : ℂ)‖ ≤ 1 / 2})ᶜ := by
      rintro ⟨x, hx, hxy⟩
      exact hy ⟨x, lt_of_le_of_lt (hx : ‖(x.2 : ℂ)‖ ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1),
        hxy⟩
    obtain ⟨Φ, hΦ⟩ := (hM.of_isOpen hU).exists_halfSpace_chart_apply
      (IsOpenEmbedding.inclusion hsub (hU.preimage continuous_subtype_val)) ⟨(y : M), hyU⟩
    exact ⟨Φ, hΦ⟩

/-- For an embedding `ν` into a Hausdorff space with the image of the open solid torus open, the
boundary torus of the solid torus of half the thickness consists of boundary points of the
complement of the thinner open solid torus. -/
theorem preimage_image_comp_solidTorusShrink_subset_boundary [T2Space M] (hν : IsEmbedding ν)
    (hopen : IsOpen (ν '' {x | ‖(x.2 : ℂ)‖ < 1})) :
    Subtype.val ⁻¹' ((ν ∘ solidTorusShrink) '' {x | ‖(x.2 : ℂ)‖ = 1}) ⊆
      TopManifold.boundary 3 ↥((ν ∘ solidTorusShrink) '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (mem_preimage_image_shrink_iff hν.injective y).1 hy
  have ho : IsOpen {x : SolidTorusShell | ‖(x.1.2 : ℂ)‖ < 1} :=
    isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val))) continuous_const
  have h := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3)
    (isOpenEmbedding_shellToComplShrink_comp_val hν hopen)
    ⟨x, show ‖(x.1.2 : ℂ)‖ < 1 by rw [hx]; norm_num⟩
  rw [TopManifold.boundary_subtype_of_isOpen ho, mem_preimage, boundary_solidTorusShell] at h
  exact h.2 (Or.inr hx)

/-- The complement of the open solid torus of the shrunk map is the union of the complement of
the open solid torus of `ν` and of the image of the shell, glued along the boundary torus: the
sum of the two inclusions is a quotient map. -/
theorem isQuotientMap_sumElim_complToComplShrink [T2Space M] (hν : IsEmbedding ν)
    (hopen : IsOpen (ν '' {x | ‖(x.2 : ℂ)‖ < 1})) :
    IsQuotientMap (Sum.elim (complToComplShrink ν) (shellToComplShrink hν.injective)) := by
  have h1 := isClosedEmbedding_complToComplShrink hopen
  have h2 := isClosedEmbedding_shellToComplShrink hν
  refine (h1.isClosedMap.sumElim h2.isClosedMap).isQuotientMap
    (h1.continuous.sumElim h2.continuous) fun y => ?_
  rcases mem_compl_image_or_exists_of_mem_compl_image_shrink y.2 with h | ⟨x, hx⟩
  · exact ⟨Sum.inl ⟨y.1, h⟩, rfl⟩
  · exact ⟨Sum.inr x, Subtype.ext hx⟩

/-- The gluing maps of a Dehn filling of the complement of the open solid torus of `ν` identify
the boundary torus of the solid torus `D² × S¹` with the image of the boundary torus of
`S¹ × D²`: there is a homeomorphism `σ` of the torus such that the point `(u, v)` of the
boundary of `D² × S¹` is glued to the image of the point `σ⁻¹ (u, v)`. -/
theorem exists_homeomorph_torus_of_gluing {W : Type*} [TopologicalSpace W] (hν : IsEmbedding ν)
    {j : ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ → W} {g : closedBall (0 : ℂ) 1 × Circle → W}
    (hj : IsEmbedding j) (hg : IsEmbedding g)
    (hbd : g '' {x | ‖(x.1 : ℂ)‖ = 1} =
      j '' (Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1}))) :
    ∃ σ : Circle × Circle ≃ₜ Circle × Circle,
      ∀ (p : Circle × Circle) (y : ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ),
        (y : M) = ν (p.1, circleToDisc p.2) → g (torusToSolidTorus (σ p)) = j y := by
  obtain ⟨a₁, ha₁⟩ := exists_homeomorph_of_range_eq_image (b := g ∘ torusToSolidTorus) (j := j)
    (T := Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1}))
    (hg.comp isEmbedding_torusToSolidTorus) hj
    (by rw [range_comp, range_torusToSolidTorus, hbd])
  have hd : IsEmbedding circleToDisc :=
    (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : Circle → ℂ)).codRestrict _ _
  have hb₂ : IsEmbedding (fun p : Circle × Circle => ν (p.1, circleToDisc p.2)) :=
    hν.comp (IsEmbedding.id.prodMap hd)
  have hr₂ : range (fun p : Circle × Circle => ν (p.1, circleToDisc p.2)) =
      (Subtype.val : ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ → M) ''
        (Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1})) := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      have hn : ‖(((p.1, circleToDisc p.2) : Circle × closedBall (0 : ℂ) 1).2 : ℂ)‖ = 1 :=
        Circle.norm_coe p.2
      exact ⟨⟨_, apply_mem_compl_image_of_norm_eq_one hν.injective hn⟩,
        ⟨(p.1, circleToDisc p.2), hn, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨x, hx, hxy⟩, rfl⟩
      have hx' : ‖(x.2 : ℂ)‖ = 1 := hx
      refine ⟨(x.1, toCircle (x.2 : ℂ) hx'), ?_⟩
      rw [← hxy]
      rfl
  obtain ⟨a₂, ha₂⟩ := exists_homeomorph_of_range_eq_image
    (b := fun p : Circle × Circle => ν (p.1, circleToDisc p.2))
    (j := (Subtype.val : ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ → M))
    (T := Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1})) hb₂ IsEmbedding.subtypeVal hr₂
  refine ⟨a₂.trans a₁.symm, fun p y hy => ?_⟩
  have h1 : (a₂ p : ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ) = y := Subtype.ext ((ha₂ p).trans hy.symm)
  show g (torusToSolidTorus (a₁.symm (a₂ p))) = j y
  have h2 := ha₁ (a₁.symm (a₂ p))
  rw [Homeomorph.apply_symm_apply, h1] at h2
  exact h2.symm

/-- **Gluing maps for a thinner solid torus.** Let `ν` embed the solid torus `S¹ × D²` in a
Hausdorff space with the image of the open solid torus open, and let `j`, `g` be gluing maps of
a Dehn filling of the complement of that image along the curve `ν ∘ κ` on the boundary torus.
Then the complement of the image of the open solid torus of half the thickness has gluing maps
into the same space, along the curve `ν ∘ solidTorusShrink ∘ κ`: the attached solid torus is
`g` on the solid torus of half the thickness, and its collar is added to the complement. -/
theorem IsDehnFillingGluing.exists_shrink [T2Space M] (hν : IsEmbedding ν)
    (hopen : IsOpen (ν '' {x | ‖(x.2 : ℂ)‖ < 1})) {W : Type*} [TopologicalSpace W]
    {j : ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ → W} {g : closedBall (0 : ℂ) 1 × Circle → W}
    {c : Circle → ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ}
    {κ : Circle → Circle × closedBall (0 : ℂ) 1} (hκ : ∀ u, ‖((κ u).2 : ℂ)‖ = 1)
    (hc : ∀ u, (c u : M) = ν (κ u))
    (h : IsDehnFillingGluing j (fun _ : Fin 1 => g)
      (fun _ => Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1})) (fun _ => c))
    {c' : Circle → ↥((ν ∘ solidTorusShrink) '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ}
    (hc' : ∀ u, (c' u : M) = ν (solidTorusShrink (κ u))) :
    ∃ j' : ↥((ν ∘ solidTorusShrink) '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ → W,
      IsDehnFillingGluing j' (fun _ : Fin 1 => g ∘ solidTorusHalf)
        (fun _ => Subtype.val ⁻¹' ((ν ∘ solidTorusShrink) '' {x | ‖(x.2 : ℂ)‖ = 1}))
        (fun _ => c') := by
  obtain ⟨hj, hg, -, hcov, hint, hbd, hmer⟩ := h
  have hg0 : IsClosedEmbedding g := hg 0
  have hint0 : range j ∩ range g = j '' (Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1})) :=
    hint 0
  have hbd0 : g '' {x | ‖(x.1 : ℂ)‖ = 1} =
    j '' (Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1})) := hbd 0
  have hmer0 : ∀ u, g (solidTorusMeridian u) = j (c u) := hmer 0
  have hcov0 : ∀ w : W, w ∈ range j ∨ w ∈ range g := by
    intro w
    have hw : w ∈ range j ∪ ⋃ _ : Fin 1, range g := hcov ▸ mem_univ w
    rcases hw with hw | hw
    · exact Or.inl hw
    · obtain ⟨_, hw⟩ := mem_iUnion.1 hw
      exact Or.inr hw
  obtain ⟨σ, hσ⟩ := exists_homeomorph_torus_of_gluing hν hj.isEmbedding hg0.isEmbedding hbd0
  -- a point of the attached solid torus which lies in the image of `j` is on the boundary
  have hnorm : ∀ (y : ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ) (v : closedBall (0 : ℂ) 1 × Circle),
      j y = g v → ‖(v.1 : ℂ)‖ = 1 := by
    intro y v hyv
    have hmem : g v ∈ range j ∩ range g := ⟨⟨y, hyv⟩, ⟨v, rfl⟩⟩
    rw [hint0, ← hbd0] at hmem
    obtain ⟨v', hv', hv'v⟩ := hmem
    rw [← hg0.injective hv'v]
    exact hv'
  -- on the boundary torus the two maps to be glued agree
  have hcompat : ∀ (y : ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ) (x : SolidTorusShell),
      (y : M) = ν x.1 → j y = g (shellMap σ x) := by
    intro y x hyx
    have hx1 : ‖(x.1.2 : ℂ)‖ = 1 :=
      norm_eq_one_of_apply_mem_compl_image (ν := ν) (by rw [← hyx]; exact y.2)
    rw [shellMap_of_norm_eq_one σ x hx1]
    refine (hσ (x.1.1, shellDir x) y ?_).symm
    rw [hyx]
    exact congrArg ν (shell_eq_of_norm_eq_one x hx1)
  have hcompat' : ∀ (y : ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ) (x : SolidTorusShell),
      j y = g (shellMap σ x) → (y : M) = ν x.1 := by
    intro y x hyx
    have hx1 : ‖(x.1.2 : ℂ)‖ = 1 := by
      rw [← norm_shellMap σ x]
      exact hnorm y _ hyx
    have hmem : ν x.1 ∈ (ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ :=
      apply_mem_compl_image_of_norm_eq_one hν.injective hx1
    have h1 := hcompat ⟨ν x.1, hmem⟩ x rfl
    have h2 : y = ⟨ν x.1, hmem⟩ := hj.injective (hyx.trans h1.symm)
    rw [h2]
  have hq := isQuotientMap_sumElim_complToComplShrink hν hopen
  have hsh : IsClosedEmbedding (shellMap σ) := by
    have hcs := compactSpace_solidTorusShell
    exact (continuous_shellMap σ).isClosedEmbedding (injective_shellMap σ)
  have hgs : IsClosedEmbedding (g ∘ shellMap σ) := hg0.comp hsh
  obtain ⟨j', hj', hj'π⟩ := exists_isClosedEmbedding_of_isQuotientMap hq
    (F := Sum.elim j (g ∘ shellMap σ)) (hj.continuous.sumElim hgs.continuous)
    (hj.isClosedMap.sumElim hgs.isClosedMap) (by
      rintro (y | x) (y' | x')
      · show complToComplShrink ν y = complToComplShrink ν y' ↔ j y = j y'
        constructor
        · intro h
          have hv : (complToComplShrink ν y : M) = complToComplShrink ν y' :=
            congrArg Subtype.val h
          rw [show y = y' from Subtype.ext hv]
        · intro h
          rw [hj.injective h]
      · show complToComplShrink ν y = shellToComplShrink hν.injective x' ↔
          j y = g (shellMap σ x')
        constructor
        · intro h
          have hv : (complToComplShrink ν y : M) = shellToComplShrink hν.injective x' :=
            congrArg Subtype.val h
          exact hcompat y x' hv
        · intro h
          exact Subtype.ext (hcompat' y x' h)
      · show shellToComplShrink hν.injective x = complToComplShrink ν y' ↔
          g (shellMap σ x) = j y'
        constructor
        · intro h
          have hv : (shellToComplShrink hν.injective x : M) = complToComplShrink ν y' :=
            congrArg Subtype.val h
          exact (hcompat y' x hv.symm).symm
        · intro h
          exact Subtype.ext (hcompat' y' x h.symm).symm
      · show shellToComplShrink hν.injective x = shellToComplShrink hν.injective x' ↔
          g (shellMap σ x) = g (shellMap σ x')
        constructor
        · intro h
          have hv : (shellToComplShrink hν.injective x : M) =
              shellToComplShrink hν.injective x' := congrArg Subtype.val h
          rw [show x = x' from Subtype.ext (hν.injective hv)]
        · intro h
          rw [injective_shellMap σ (hg0.injective h)])
  have hj1 : ∀ y, j' (complToComplShrink ν y) = j y := fun y => hj'π (Sum.inl y)
  have hj2 : ∀ x, j' (shellToComplShrink hν.injective x) = g (shellMap σ x) :=
    fun x => hj'π (Sum.inr x)
  have hT' := mem_preimage_image_shrink_iff hν.injective
  refine ⟨j', hj', fun _ => hg0.comp isClosedEmbedding_solidTorusHalf,
    fun i k hik => absurd (Subsingleton.elim i k) hik, ?_, fun _ => ?_, fun _ => ?_,
    fun _ u => ?_⟩
  · rw [eq_univ_iff_forall]
    intro w
    rcases hcov0 w with ⟨y, rfl⟩ | ⟨v, rfl⟩
    · exact Or.inl ⟨complToComplShrink ν y, hj1 y⟩
    · rcases le_total (1 / 2) ‖(v.1 : ℂ)‖ with hv | hv
      · obtain ⟨x, rfl⟩ := exists_shellMap_eq σ v hv
        exact Or.inl ⟨shellToComplShrink hν.injective x, hj2 x⟩
      · obtain ⟨v₀, rfl⟩ := exists_solidTorusHalf_eq v hv
        exact Or.inr (mem_iUnion.2 ⟨0, v₀, rfl⟩)
  · ext w
    constructor
    · rintro ⟨⟨y', rfl⟩, v, hv⟩
      have hv' : g (solidTorusHalf v) = j' y' := hv
      obtain ⟨a, rfl⟩ := hq.surjective y'
      rcases a with y | x
      · exfalso
        have h1 : j y = g (solidTorusHalf v) := (hj1 y).symm.trans hv'.symm
        have h2 := hnorm y _ h1
        rw [norm_solidTorusHalf] at h2
        have h3 := mem_closedBall_zero_iff.1 v.1.2
        linarith
      · have h1 : shellMap σ x = solidTorusHalf v :=
          hg0.injective ((hj2 x).symm.trans hv'.symm)
        have h2 : ‖(x.1.2 : ℂ)‖ = 1 / 2 := by
          have h3 := norm_shellMap σ x
          rw [h1, norm_solidTorusHalf] at h3
          have h4 := mem_closedBall_zero_iff.1 v.1.2
          have h5 := x.2
          linarith
        exact ⟨_, (hT' _).2 ⟨x, h2, rfl⟩, rfl⟩
    · rintro ⟨y', hy', rfl⟩
      refine ⟨⟨y', rfl⟩, ?_⟩
      obtain ⟨x, hx, rfl⟩ := (hT' y').1 hy'
      have hle : ‖((shellMap σ x).1 : ℂ)‖ ≤ 1 / 2 := by rw [norm_shellMap, hx]
      obtain ⟨v₀, hv₀⟩ := exists_solidTorusHalf_eq (shellMap σ x) hle
      refine ⟨v₀, ?_⟩
      show g (solidTorusHalf v₀) = _
      rw [hv₀, hj2]
  · ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv' : ‖(v.1 : ℂ)‖ = 1 := hv
      have hh : ‖((solidTorusHalf v).1 : ℂ)‖ = 1 / 2 := by rw [norm_solidTorusHalf, hv']
      obtain ⟨x, hx⟩ := exists_shellMap_eq σ (solidTorusHalf v) hh.ge
      have hx2 : ‖(x.1.2 : ℂ)‖ = 1 / 2 := by rw [← norm_shellMap σ x, hx, hh]
      refine ⟨shellToComplShrink hν.injective x, (hT' _).2 ⟨x, hx2, rfl⟩, ?_⟩
      rw [hj2, hx]
      rfl
    · rintro ⟨y', hy', rfl⟩
      obtain ⟨x, hx, rfl⟩ := (hT' y').1 hy'
      have hle : ‖((shellMap σ x).1 : ℂ)‖ ≤ 1 / 2 := by rw [norm_shellMap, hx]
      obtain ⟨v₀, hv₀⟩ := exists_solidTorusHalf_eq (shellMap σ x) hle
      refine ⟨v₀, ?_, ?_⟩
      · show ‖(v₀.1 : ℂ)‖ = 1
        have h1 := norm_solidTorusHalf v₀
        rw [hv₀, norm_shellMap, hx] at h1
        linarith
      · show g (solidTorusHalf v₀) = _
        rw [hv₀, hj2]
  · have hx2 : ‖((solidTorusShrink (κ u)).2 : ℂ)‖ = 1 / 2 := by
      rw [norm_solidTorusShrink, hκ u]
    have h1 : c' u = shellToComplShrink hν.injective ⟨solidTorusShrink (κ u), hx2.ge⟩ :=
      Subtype.ext (hc' u)
    show g (solidTorusHalf (solidTorusMeridian u)) = j' (c' u)
    rw [h1, hj2, shellMap_of_norm_eq_half σ _ hx2]
    congr 2
    apply hg0.injective
    rw [hmer0 u]
    refine (hσ _ (c u) ?_).symm
    rw [hc u]
    exact congrArg ν (shrink_dir_eq (κ u) (hκ u) hx2.ge).symm

/-- **A thinner solid torus, one direction.** Let `ν` embed the solid torus `S¹ × D²` in a
3-manifold with the image of the open solid torus open, and let `κ` be a closed curve on
the boundary torus of `S¹ × D²`. A Dehn filling of the complement of the open solid torus of
`ν`, along its boundary torus and the curve `ν ∘ κ`, is also a Dehn filling of the complement of
the open solid torus of half the thickness, along its boundary torus and the curve `κ` pushed
radially onto it. -/
theorem exists_isDehnFilling_compl_image_shrink (hM : TopManifold.IsTopologicalManifold 3 M)
    (hν : IsEmbedding ν) (hopen : IsOpen (ν '' {x | ‖(x.2 : ℂ)‖ < 1}))
    {κ : Circle → Circle × closedBall (0 : ℂ) 1} (hκ : ∀ u, ‖((κ u).2 : ℂ)‖ = 1)
    {W : Type*} [TopologicalSpace W]
    (H : ∃ c : Circle → ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
      (∀ u, (c u : M) = ν (κ u)) ∧
        IsDehnFilling ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
          (fun _ : Fin 1 => Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1})) (fun _ => c) W) :
    ∃ c : Circle → ↥((ν ∘ solidTorusShrink) '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
      (∀ u, (c u : M) = (ν ∘ solidTorusShrink) (κ u)) ∧
        IsDehnFilling ↥((ν ∘ solidTorusShrink) '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
          (fun _ : Fin 1 => Subtype.val ⁻¹' ((ν ∘ solidTorusShrink) '' {x | ‖(x.2 : ℂ)‖ = 1}))
          (fun _ => c) W := by
  have := hM.t2Space
  obtain ⟨c, hc, hfill⟩ := H
  obtain ⟨j, g, hgl⟩ := hfill.exists_gluing
  have hg : g = fun _ => g 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [hg] at hgl
  have hn : ∀ u, (1 : ℝ) / 2 ≤ ‖((solidTorusShrink (κ u)).2 : ℂ)‖ := by
    intro u
    rw [norm_solidTorusShrink, hκ u]
  obtain ⟨j', hj'⟩ := hgl.exists_shrink hν hopen hκ hc
    (c' := fun u => shellToComplShrink hν.injective ⟨solidTorusShrink (κ u), hn u⟩)
    (fun _ => rfl)
  exact ⟨_, fun _ => rfl, hj'.isDehnFilling_of_subset_boundary
    (isTopologicalManifold_compl_image_comp_solidTorusShrink hM hν hopen)
    fun _ => preimage_image_comp_solidTorusShrink_subset_boundary hν hopen⟩

end Gluing

/-- **The surgery does not depend on the thickness of the solid torus.** Let `ν` embed the solid
torus `S¹ × D²` in a 3-manifold with the image of the open solid torus open, so that the
complement of this image is a 3-manifold with the image of the boundary torus in its boundary,
and let `ν ∘ solidTorusShrink` be its restriction to the solid torus of half the thickness,
rescaled. The Dehn fillings of the complement of the thinner open solid torus, along its boundary
torus and its curve `u ↦ (uᵠ, uᵖ)`, are the Dehn fillings of the complement of the open solid
torus of `ν`, along its boundary torus and its curve `u ↦ (uᵠ, uᵖ)`. -/
theorem exists_isDehnFilling_compl_image_shrink_iff {M : Type u} [TopologicalSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M)
    {ν : Circle × closedBall (0 : ℂ) 1 → M} (hν : IsEmbedding ν)
    (hopen : IsOpen (ν '' {x | ‖(x.2 : ℂ)‖ < 1}))
    (hN : TopManifold.IsTopologicalManifold 3 ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ)
    (hbd : Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1}) ⊆
      TopManifold.boundary 3 ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ)
    (p q : ℤ) (W : Type*) [TopologicalSpace W] :
    (∃ c : Circle → ↥((ν ∘ solidTorusShrink) '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
      (∀ u, (c u : M) = (ν ∘ solidTorusShrink) (u ^ q, ⟨((u ^ p : Circle) : ℂ),
        mem_closedBall_zero_iff.mpr (Circle.norm_coe (u ^ p)).le⟩)) ∧
        IsDehnFilling ↥((ν ∘ solidTorusShrink) '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
          (fun _ : Fin 1 => Subtype.val ⁻¹' ((ν ∘ solidTorusShrink) '' {x | ‖(x.2 : ℂ)‖ = 1}))
          (fun _ => c) W) ↔
      ∃ c : Circle → ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
        (∀ u, (c u : M) = ν (u ^ q, ⟨((u ^ p : Circle) : ℂ),
          mem_closedBall_zero_iff.mpr (Circle.norm_coe (u ^ p)).le⟩)) ∧
          IsDehnFilling ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
            (fun _ : Fin 1 => Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1})) (fun _ => c) W := by
  have hκ : ∀ u : Circle, ‖((((u ^ q, ⟨((u ^ p : Circle) : ℂ),
      mem_closedBall_zero_iff.mpr (Circle.norm_coe (u ^ p)).le⟩) :
      Circle × closedBall (0 : ℂ) 1)).2 : ℂ)‖ = 1 := fun u => Circle.norm_coe (u ^ p)
  have := hM.t2Space
  refine ⟨?_, exists_isDehnFilling_compl_image_shrink hM hν hopen hκ⟩
  rintro ⟨c', hc', hfill'⟩
  -- the slope is a simple closed curve, so `p` and `q` are coprime
  have hpq : IsCoprime p q := by
    obtain ⟨j', g', hj', hg', -, -, -, -, hmer'⟩ := hfill'.exists_gluing
    apply isCoprime_of_injective_zpow_zpow
    intro u v huv
    have huv' : (u ^ q, u ^ p) = (v ^ q, v ^ p) := huv
    have h1 : u ^ q = v ^ q := (Prod.ext_iff.1 huv').1
    have h2 : u ^ p = v ^ p := (Prod.ext_iff.1 huv').2
    have h3 : c' u = c' v := by
      apply Subtype.ext
      rw [hc' u, hc' v, h1, h2]
    have hmu : g' 0 (solidTorusMeridian u) = j' (c' u) := hmer' 0 u
    have hmv : g' 0 (solidTorusMeridian v) = j' (c' v) := hmer' 0 v
    have h4 : g' 0 (solidTorusMeridian u) = g' 0 (solidTorusMeridian v) := by
      rw [hmu, hmv, h3]
    have h5 := (hg' 0).injective h4
    exact Circle.ext (congrArg (fun x : closedBall (0 : ℂ) 1 × Circle => (x.1 : ℂ)) h5)
  obtain ⟨W₀, tW₀, c₀, hc₀, hfill₀⟩ := exists_isDehnFilling_compl_image_slope hν hpq hN hbd
  obtain ⟨c₁, hc₁, hfill₁⟩ := exists_isDehnFilling_compl_image_shrink hM hν hopen hκ
    ⟨c₀, hc₀, hfill₀⟩
  have hcc : c₁ = c' := funext fun u => Subtype.ext ((hc₁ u).trans (hc' u).symm)
  rw [hcc] at hfill₁
  obtain ⟨e⟩ := hfill₁.nonempty_homeomorph hfill'
  exact ⟨c₀, hc₀, hfill₀.of_homeomorph_right e⟩

end Thickness

end Manifold3
