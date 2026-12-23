/-
The monopole homology of a surface in its product with the circle.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.MonopoleFloer.TopDegreeSum
import Canon.Lemmas.SingularHomology.EulerUniverse
import Canon.Lemmas.Surface.TypeEuler

/-!
# The monopole homology of a surface in its product with the circle

Let `R` be a level in the product `Y` of the circle and a closed surface of genus at least two.  Then
`HM(Y | R)` is `ℤ`.  The map dual to a second surface may be constant on the circles.  Then the
homology lies in degree zero for that surface.

## Main results

* `MonopoleFloer.ProductClosure.exists_structure`: the spin-c structure with the group `ℤ`.
* `MonopoleFloer.ProductClosure.isCheckHomologySum`: the homology.
* `MonopoleFloer.ProductClosure.isHomologySum`: its summands.
* `MonopoleFloer.ProductClosure.exists_hasChernValue_zero`: a structure with the value zero.
-/

open scoped Manifold ContDiff
open Set Manifold Function
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace MonopoleFloer.ProductClosure

attribute [local instance] finrank_real_complex_fact'

section Cover

variable {S Y : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {c : Circle}
  {Φ : (Circle × S) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 2), 𝓡 3⟯ Y}

/-- The product of the surface and the line covers the product with the circle. -/
def cover (c : Circle) (Φ : (Circle × S) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 2), 𝓡 3⟯ Y) (q : S × ℝ) : Y :=
  Φ (c⁻¹ * Circle.exp (2 * Real.pi * q.2), q.1)

/-- The cover is a local diffeomorphism. -/
theorem isLocalDiffeomorph_cover :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (cover c Φ) := by
  let R : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle :=
    { Equiv.mulLeft c⁻¹ with
      contMDiff_toFun := contMDiff_mul_left
      contMDiff_invFun := contMDiff_mul_left }
  intro q
  exact (((Diffeomorph.refl (𝓡 2) S ∞).isLocalDiffeomorph q.1).prodMap
    (isLocalDiffeomorph_circleExp_mul Real.two_pi_pos.ne' q.2)).comp _ _
      (((Diffeomorph.prodComm (𝓡 2) (𝓡 1) S Circle ∞).trans
        ((R.prodCongr (Diffeomorph.refl (𝓡 2) S ∞)).trans Φ)).isLocalDiffeomorph _)

/-- The cover has period one. -/
theorem cover_add_one (p : S) (t : ℝ) : cover c Φ (p, t + 1) = cover c Φ (p, t) := by
  rw [cover, cover, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]

/-- One period covers once. -/
theorem bijOn_cover : BijOn (cover c Φ) (univ ×ˢ Ico 0 1) univ := by
  refine ⟨fun _ _ => trivial, fun q hq q' hq' h => ?_, fun y _ => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (Φ.injective h)
    have h3 {t : ℝ} (ht : t ∈ Ico 0 1) : 2 * Real.pi * t ∈ Ico 0 (2 * Real.pi) :=
      ⟨mul_nonneg Real.two_pi_pos.le ht.1, mul_lt_of_lt_one_right Real.two_pi_pos ht.2⟩
    exact Prod.ext h2 (mul_left_cancel₀ Real.two_pi_pos.ne'
      (Circle.exp_injOn_Ico (by simp) (h3 hq.2) (h3 hq'.2) (mul_left_cancel h1)))
  · obtain ⟨⟨a, p⟩, rfl⟩ := Φ.toEquiv.surjective y
    obtain ⟨t, ht, h⟩ := Periodic.exists_mem_Ico₀ (f := fun t => cover c Φ (p, t))
      (cover_add_one p) one_pos (Complex.arg (c * a : Circle) / (2 * Real.pi))
    refine ⟨(p, t), ⟨trivial, ht⟩, h.symm.trans ?_⟩
    simp only [cover]
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg, inv_mul_cancel_left]
    rfl

end Cover

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {R : InstantonFloer.Admissible.FibreSurface (𝓡 3) Y}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {g : ℕ} {c : Circle} {Φ : (Circle × S) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 2), 𝓡 3⟯ Y}

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 2) ∞ S] in
/-- The map dual to the surface is the projection to the circle. -/
theorem map_cover (hΦ : ∀ a p, R.map (Φ (a, p)) = c * a) (p : S) (t : ℝ) :
    R.map (cover c Φ (p, t)) = Complex.exp (2 * Real.pi * t * .I) := by
  rw [cover, hΦ, ← Circle.coe_mul, mul_inv_cancel_left, Circle.coe_exp]
  push_cast
  rfl

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 2) ∞ S] in
/-- A level is a copy of the surface. -/
theorem nonempty_homeomorph (hΦ : ∀ a p, R.map (Φ (a, p)) = c * a) : Nonempty (R.carrier ≃ₜ S) := by
  have h (a p) : Φ (a, p) ∈ R.carrier ↔ a = c⁻¹ := by
    rw [InstantonFloer.Admissible.FibreSurface.carrier, R.2.1]
    refine Iff.trans (?_ : R.map (Φ (a, p)) = 1 ↔ c * a = 1) mul_eq_one_iff_eq_inv'
    rw [hΦ, ← Circle.coe_mul, Circle.coe_eq_one]
  exact ⟨{
    toFun := fun y => (Φ.symm y).2
    invFun := fun p => ⟨Φ (c⁻¹, p), (h _ p).2 rfl⟩
    left_inv := fun ⟨y, hy⟩ => by
      obtain ⟨⟨a, p⟩, rfl⟩ := Φ.toEquiv.surjective y
      obtain rfl := (h a p).1 hy
      exact Subtype.ext (congrArg (fun q : Circle × S => Φ (_, q.2)) (Φ.symm_apply_apply _))
    right_inv := fun p => congrArg Prod.snd (Φ.symm_apply_apply _)
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }⟩

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 2) ∞ S] in
/-- A level has the genus of the surface. -/
theorem genus_eq (hS : Surface.IsOfType S g 0 0) (hΦ : ∀ a p, R.map (Φ (a, p)) = c * a) :
    R.genus = g := by
  obtain ⟨e⟩ := nonempty_homeomorph hΦ
  rw [InstantonFloer.Admissible.FibreSurface.genus, AlgebraicTopology.eulerCharacteristic_congr e,
    hS.eulerCharacteristic_eq_of_compact.2]
  omega

/-- **The spin-c structure of a product.** One of the structures with the top value on a level has the
group `ℤ`, and all others have the trivial group.  Its first Chern class vanishes on the surfaces
whose dual map is constant on the circles. -/
theorem exists_structure (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    (hΦ : ∀ a p, R.map (Φ (a, p)) = c * a) :
    ∃ s₀ ∈ spincStructures oY R,
      (∀ θ, IsCircleMap θ → (∀ a p, θ (Φ (a, p)) = θ (Φ (1, p))) → HasChernValue oY s₀ θ 0) ∧
      ∀ T ⊆ spincStructures oY R, (s₀ ∈ T → IsHomologySum oY T (ModuleCat.of ℤ ℤ)) ∧
        (s₀ ∉ T → IsHomologySum oY T (ModuleCat.of ℤ PUnit)) := by
  obtain ⟨s₀, h1, h2, h3⟩ := exists_isHomologySum_product oY hS hg ⟨R.2.2.1, R.2.2.2.1⟩
    isLocalDiffeomorph_cover cover_add_one bijOn_cover (map_cover hΦ)
  rw [← genus_eq hS hΦ] at h1 h3
  exact ⟨s₀, h1, fun θ hθ h => h2 θ hθ fun p t => (h _ p).trans (h _ p).symm, h3⟩

/-- **The homology of a surface in its product with the circle is `ℤ`.** -/
theorem isCheckHomologySum (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    (hΦ : ∀ a p, R.map (Φ (a, p)) = c * a) : IsCheckHomologySum oY R (ModuleCat.of ℤ ℤ) := by
  obtain ⟨_, h1, _, h3⟩ := exists_structure hS hg hΦ
  obtain ⟨e⟩ := nonempty_homeomorph hΦ
  have := hS.connectedSpace
  exact ⟨isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous),
    by rw [genus_eq hS hΦ]; omega, (h3 _ Subset.rfl).1 h1⟩

/-- **It lies in degree zero** for a surface whose dual map is constant on the circles. -/
theorem isHomologySum (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    (hΦ : ∀ a p, R.map (Φ (a, p)) = c * a) {θ : Y → ℂ} (hθ : IsCircleMap θ)
    (h : ∀ a p, θ (Φ (a, p)) = θ (Φ (1, p))) :
    IsHomologySum oY (spincStructures oY R ∩ {s | HasChernValue oY s θ (2 * 0)})
        (ModuleCat.of ℤ ℤ) ∧
      ∀ i ≠ 0, IsHomologySum oY (spincStructures oY R ∩ {s | HasChernValue oY s θ (2 * i)})
        (ModuleCat.of ℤ PUnit) := by
  obtain ⟨s₀, h1, h2, h3⟩ := exists_structure hS hg hΦ
  refine ⟨(h3 _ inter_subset_left).1 ⟨h1, h2 θ hθ h⟩,
    fun i hi => (h3 _ inter_subset_left).2 fun h' => hi ?_⟩
  have := FurtherProofs.MonopoleKnot.hasChernValue_unique h'.2 (h2 θ hθ h)
  omega

/-- Some spin-c structure of a product has the value zero on all surfaces. -/
theorem exists_hasChernValue_zero (hS : Surface.IsOfType S g 0 0)
    (hΦ : ∀ a p, R.map (Φ (a, p)) = c * a) :
    ∃ s : Manifold.VectorFieldClass (𝓡 3) Y, ∀ θ, IsCircleMap θ → HasChernValue oY s θ 0 := by
  obtain ⟨e, he, -, ho, -⟩ := FurtherProofs.MonopoleKnot.exists_parallel_frame oY hS
    ⟨R.2.2.1, R.2.2.2.1⟩ isLocalDiffeomorph_cover cover_add_one bijOn_cover (map_cover hΦ)
  exact ⟨_, fun θ hθ => hasChernValue_frame he ho 0 hθ⟩

end MonopoleFloer.ProductClosure
