/-
Tests for Dehn filling along an embedded torus with an integral slope.
-/
import Canon.Manifold3.TorusFilling
import Canon.Manifold3.DehnFilling.Sanity
import Canon.Topology.ThreeManifold.TuraevViro.Growth.Sanity
import Canon.Lemmas.Torus.Automorphism
import Canon.Lemmas.Torus.CircleCurve

/-!
# Tests for `Manifold3.IsTorusFilling`

* Properties: homeomorphic spaces are fillings together, the slope is a pair of coprime integers,
  the pairs `(p, q)` and `(-p, -q)` give the same fillings, a torus that is not embedded has none.
* The notion of the sources: on a torus in the boundary of a 3-manifold the fillings are those of
  `Manifold3.IsDehnFilling` along the curve `u ↦ e (u ^ p, u ^ q)`, and there is one for every
  coprime pair.
* Values: the solid torus, with its boundary parametrised meridian first, has the three-sphere as
  a filling exactly for the slopes `(p, ± 1)`, and `S² × S¹` for the slope `(1, 0)`.
-/

namespace Manifold3

open Set Metric Topology

universe v

namespace IsTorusFillingTest

variable {M : Type*} [TopologicalSpace M] {e : Circle × Circle → M} {p q : ℤ}
  {N : Type*} [TopologicalSpace N]

/-- Property. A space homeomorphic to a filling is a filling. -/
theorem isTorusFilling_congr {N' : Type*} [TopologicalSpace N'] (h : N ≃ₜ N') :
    IsTorusFilling e p q N ↔ IsTorusFilling e p q N' := by
  constructor
  · rintro ⟨he, φ, hφ, ⟨f⟩⟩
    exact ⟨he, φ, hφ, ⟨h.symm.trans f⟩⟩
  · rintro ⟨he, φ, hφ, ⟨f⟩⟩
    exact ⟨he, φ, hφ, ⟨h.trans f⟩⟩

/-- Property. A slope is a pair of coprime integers. -/
theorem isCoprime_of_isTorusFilling (h : IsTorusFilling e p q N) : IsCoprime p q := by
  obtain ⟨-, φ, hφ, -⟩ := h
  refine Torus.slopeMap_injective_iff.1 fun u v huv => ?_
  have h1 : φ (1, u) = φ (1, v) := by
    rw [hφ u, hφ v]
    exact huv
  exact congrArg Prod.snd (φ.injective h1)

/-- Property. Reversing the curve does not change the slope. -/
theorem isTorusFilling_neg_iff : IsTorusFilling e (-p) (-q) N ↔ IsTorusFilling e p q N := by
  suffices h : ∀ a b : ℤ, IsTorusFilling e a b N → IsTorusFilling e (-a) (-b) N by
    exact ⟨fun hn => by simpa using h _ _ hn, h p q⟩
  rintro a b ⟨he, φ, hφ, ⟨f⟩⟩
  refine ⟨he, ((Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle)).trans φ,
    fun u => ?_, ⟨f.trans ?_⟩⟩
  · simp [hφ, zpow_neg]
  · -- reflecting the disc of the solid torus carries the one gluing to the other
    let r : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun w =>
      ⟨starRingEnd ℂ (w : ℂ), by simp [mem_closedBall_zero_iff.1 w.2]⟩
    have hrc : Continuous r := by
      refine Continuous.subtype_mk ?_ _
      exact Complex.continuous_conj.comp continuous_subtype_val
    have hrr : ∀ w, r (r w) = w := fun w => Subtype.ext (Complex.conj_conj _)
    let c : M ⊕ (Σ _ : Unit, Circle × closedBall (0 : ℂ) 1) →
        M ⊕ (Σ _ : Unit, Circle × closedBall (0 : ℂ) 1) :=
      Sum.map id fun x => ⟨x.1, x.2.1, r x.2.2⟩
    have hcc : Continuous c := continuous_id.sumMap
      (continuous_sigma fun i => (continuous_sigmaMk (i := i)).comp
        (continuous_fst.prodMk (hrc.comp continuous_snd)))
    have hinv : ∀ x, c (c x) = x := by
      rintro (x | ⟨i, z, w⟩)
      · rfl
      · simp [c, hrr]
    have hb : ∀ u : Circle, r ⟨(u : ℂ), mem_closedBall_zero_iff.2 u.norm_coe.le⟩ =
        ⟨((u⁻¹ : Circle) : ℂ), mem_closedBall_zero_iff.2 (u⁻¹).norm_coe.le⟩ := fun u =>
      Subtype.ext (Circle.coe_inv_eq_conj u).symm
    refine
      { toFun := Quot.map c ?_
        invFun := Quot.map c ?_
        left_inv := ?_
        right_inv := ?_
        continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp hcc)
        continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp hcc) }
    · rintro _ _ ⟨i, z, u, rfl, rfl⟩
      exact ⟨i, z, u⁻¹, by simp [c, hb], by simp [c]⟩
    · rintro _ _ ⟨i, z, u, rfl, rfl⟩
      exact ⟨i, z, u⁻¹, by simp [c, hb], by simp [c]⟩
    · rintro ⟨x⟩
      exact congrArg (Quot.mk _) (hinv x)
    · rintro ⟨x⟩
      exact congrArg (Quot.mk _) (hinv x)

/-- Non-example. A map of the torus that is not an embedding has no filling. -/
theorem not_isTorusFilling_const (x : M) : ¬ IsTorusFilling (fun _ => x) p q N := by
  rintro ⟨he, -⟩
  have := congrArg Prod.fst (he.injective (a₁ := ((1 : Circle), (1 : Circle)))
    (a₂ := (-1, 1)) rfl)
  exact absurd this.symm (by
    intro h
    have h2 := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at h2)

/-- The notion of the sources. For a torus in the boundary of a 3-manifold the fillings with
slope `p/q` are the Dehn fillings along the curve `u ↦ e (u ^ p, u ^ q)`. -/
theorem isTorusFilling_iff_isDehnFilling (hM : TopManifold.IsTopologicalManifold 3 M)
    (he : IsEmbedding e) (hb : range e ⊆ TopManifold.boundary 3 M) :
    IsTorusFilling e p q N ↔
      IsDehnFilling M (fun _ : Unit => range e) (fun _ u => e (u ^ p, u ^ q)) N := by
  have : T2Space M := hM.2.1
  have key : ∀ φ : (Circle × Circle) ≃ₜ (Circle × Circle),
      (∀ u : Circle, φ (1, u) = (u ^ p, u ^ q)) →
        IsDehnFilling M (fun _ : Unit => range e) (fun _ u => e (u ^ p, u ^ q))
          (DehnFilling fun _ : Unit => (⟨e, he.continuous⟩ : C(Circle × Circle, M)).comp
            (φ : C(Circle × Circle, Circle × Circle))) := by
    intro φ hφ
    have hr : range (e ∘ φ) = range e := φ.surjective.range_comp e
    have h := (DehnFilling.isDehnFillingGluing
      (fun _ : Unit => (⟨e, he.continuous⟩ : C(Circle × Circle, M)).comp
        (φ : C(Circle × Circle, Circle × Circle))) (fun _ => he.injective.comp φ.injective)
      fun i j hij => absurd (Subsingleton.elim i j) hij).isDehnFilling_of_subset_boundary hM
        fun _ => (hr.subset.trans hb)
    simpa [ContinuousMap.coe_comp, hr, hφ] using h
  constructor
  · rintro ⟨_, φ, hφ, ⟨f⟩⟩
    exact (isDehnFilling_congr_right f.symm).1 (key φ hφ)
  · intro h
    obtain ⟨a, b, hab⟩ : IsCoprime p q := Torus.slopeMap_injective_iff.1 fun u v huv =>
      (h.curve ()).2.1 (congrArg e huv)
    have hdet : (-b) * q - p * a = -1 := by linarith
    let φ : (Circle × Circle) ≃ₜ (Circle × Circle) :=
      (Homeomorph.prodComm Circle Circle).trans
        (Torus.linDiffeomorph (a := p) (b := -b) (c := q) (d := a) (by linarith)).toHomeomorph
    have hφ : ∀ u : Circle, φ (1, u) = (u ^ p, u ^ q) := fun u => by
      show Torus.linMap p (-b) q a (u, 1) = _
      simp [Torus.linMap]
    obtain ⟨f⟩ := h.nonempty_homeomorph (key φ hφ)
    exact ⟨he, φ, hφ, ⟨f⟩⟩

/-- Existence. A torus in the boundary of a 3-manifold has a filling for exactly the coprime
pairs. -/
theorem exists_isTorusFilling_iff {M : Type v} [TopologicalSpace M] {e : Circle × Circle → M}
    (hM : TopManifold.IsTopologicalManifold 3 M) (he : IsClosedEmbedding e)
    (hb : range e ⊆ TopManifold.boundary 3 M) (p q : ℤ) :
    (∃ (N : Type v) (_ : TopologicalSpace N), IsTorusFilling e p q N) ↔ IsCoprime p q := by
  rw [← exists_isDehnFilling_zpow_iff hM he hb p q]
  simp only [isTorusFilling_iff_isDehnFilling hM he.isEmbedding hb]

/-- The boundary torus of the solid torus `D² × S¹`, meridian first. -/
def boundaryTorus (x : Circle × Circle) : closedBall (0 : ℂ) 1 × Circle :=
  (⟨(x.1 : ℂ), mem_closedBall_zero_iff.2 x.1.norm_coe.le⟩, x.2)

/-- The boundary torus is embedded. -/
theorem isEmbedding_boundaryTorus : IsEmbedding boundaryTorus := by
  have hc : Continuous boundaryTorus := by
    unfold boundaryTorus
    fun_prop
  refine (hc.isClosedEmbedding fun x y h => ?_).isEmbedding
  exact Prod.ext (Subtype.ext (congrArg (fun z => (z.1 : ℂ)) h))
    (congrArg (fun z : closedBall (0 : ℂ) 1 × Circle => z.2) h)

/-- The image of the boundary torus. -/
theorem range_boundaryTorus :
    range boundaryTorus = {x : closedBall (0 : ℂ) 1 × Circle | ‖(x.1 : ℂ)‖ = 1} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.1.norm_coe
  · intro hx
    exact ⟨(⟨x.1, mem_sphere_zero_iff_norm.2 hx⟩, x.2), rfl⟩

/-- The fillings of the solid torus are its Dehn fillings along the curves of the slopes. -/
theorem isTorusFilling_solidTorus_iff (p q : ℤ) {M : Type*} [TopologicalSpace M] :
    IsTorusFilling boundaryTorus p q M ↔
      IsDehnFilling (closedBall (0 : ℂ) 1 × Circle) (fun _ : Unit => range boundaryTorus)
        (fun _ u => boundaryTorus (u ^ p, u ^ q)) M := by
  refine isTorusFilling_iff_isDehnFilling isDehnFilling_solidTorus_meridian.1
    isEmbedding_boundaryTorus ?_
  obtain ⟨x, hx, hT⟩ := isDehnFilling_solidTorus_meridian.2.1 ()
  rw [range_boundaryTorus]
  exact hT.subset.trans (connectedComponentIn_subset _ _)

/-- Example and value. Filling the solid torus along its meridian, the slope `(1, 0)`, gives
`S² × S¹`. -/
theorem isTorusFilling_solidTorus_one_zero :
    IsTorusFilling boundaryTorus 1 0 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
  refine (isTorusFilling_solidTorus_iff 1 0).2 ?_
  have hc : (fun (_ : Unit) (u : Circle) => boundaryTorus (u ^ (1 : ℤ), u ^ (0 : ℤ))) =
      fun _ => solidTorusMeridian := by
    funext _ u
    simp [boundaryTorus, solidTorusMeridian]
  rw [hc, range_boundaryTorus]
  exact isDehnFilling_solidTorus_meridian

/-- Value. The three-sphere is the filling of the solid torus along exactly the slopes that go
once around the circle factor. -/
theorem isTorusFilling_solidTorus_sphere_iff (p q : ℤ) :
    IsTorusFilling boundaryTorus p q (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔
      q = 1 ∨ q = -1 := by
  rw [isTorusFilling_solidTorus_iff, range_boundaryTorus,
    ← isDehnFilling_solidTorus_zpow_sphere_iff q p]
  exact ⟨fun h => h.reindex (Equiv.equivPUnit (Fin 1)),
    fun h => h.reindex (Equiv.equivPUnit (Fin 1)).symm⟩

/-- Non-example. The meridian slope does not give the three-sphere. -/
theorem not_isTorusFilling_solidTorus_one_zero_sphere :
    ¬ IsTorusFilling boundaryTorus 1 0 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  rw [isTorusFilling_solidTorus_sphere_iff]
  omega

/-- Property. A homeomorphism of the space carries fillings along a torus to fillings along its
image. -/
theorem isTorusFilling_map {M' : Type*} [TopologicalSpace M'] (h : M ≃ₜ M')
    (hF : IsTorusFilling e p q N) : IsTorusFilling (h ∘ e) p q N := by
  obtain ⟨he, φ, hφ, ⟨f⟩⟩ := hF
  refine ⟨h.isEmbedding.comp he, φ, hφ, ⟨f.trans ?_⟩⟩
  exact
    { toFun := Quot.map (Sum.map h id) (by
        rintro _ _ ⟨i, z, u, rfl, rfl⟩
        exact ⟨i, z, u, rfl, rfl⟩)
      invFun := Quot.map (Sum.map h.symm id) (by
        rintro _ _ ⟨i, z, u, rfl, rfl⟩
        exact ⟨i, z, u, rfl, congrArg Sum.inl (h.symm_apply_apply _)⟩)
      left_inv := by
        rintro ⟨x | x⟩ <;> simp [Quot.map] <;> rfl
      right_inv := by
        rintro ⟨x | x⟩ <;> simp [Quot.map] <;> rfl
      continuous_toFun :=
        continuous_quot_lift _ (continuous_quot_mk.comp (h.continuous.sumMap continuous_id))
      continuous_invFun :=
        continuous_quot_lift _ (continuous_quot_mk.comp (h.symm.continuous.sumMap continuous_id)) }

/-- Non-example. The solid torus with its factors in the other order, filled along its meridian,
is not the three-sphere. -/
theorem not_isTorusFilling_circle_prod_disc_sphere :
    ¬ IsTorusFilling (fun x : Circle × Circle => (x.2, SolidTorusUnion.boundaryPoint x.1)) 1 0
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun h =>
  not_isTorusFilling_solidTorus_one_zero_sphere (isTorusFilling_map (Homeomorph.prodComm _ _) h)

end IsTorusFillingTest

end Manifold3
