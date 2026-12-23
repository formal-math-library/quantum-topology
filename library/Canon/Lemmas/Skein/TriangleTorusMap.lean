/-
Existence and uniqueness of the map of Costantino and Lê.
-/
import Canon.Skein.TriangleTorusMap
import Canon.Lemmas.Skein.TriangleTorusCorners

/-!
# The map of Costantino and Lê exists and is unique

The isomorphism of Theorem 7.11 has the corner values of `Skein.IsTriangleTorusMap.cornerValue`,
so on every space of glued triangles the map `Θ` exists
(`Skein.IsTriangleTorusMap.exists_ofSide`); wherever it exists it is unique
(`Skein.IsTriangleTorusMap.eq`).
-/

open scoped Manifold ContDiff TensorProduct
open Set Function Surface Surface.IdealRealization Surface.IdealTriangulation

noncomputable section

universe u v

namespace Skein

namespace IsTriangleTorusMap

open TriangleQuantumTorus (genUnit coe_genUnit gen)

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- The value for the states `(+, +)` is the generator of the corner. -/
theorem cornerValue_pos_pos (i : Fin 3) :
    cornerValue r i 1 1 = (genUnit (r ^ 2) i : TriangleQuantumTorus R (r ^ 2)) := by
  rw [cornerValue, if_pos rfl, if_pos rfl, coe_genUnit]

/-- The value for the states `(-, +)` is zero. -/
theorem cornerValue_neg_pos (i : Fin 3) : cornerValue (R := R) r i (-1) 1 = 0 := by
  rw [cornerValue, if_neg (by decide), if_pos rfl]

/-- The value for the states `(-, -)` is the inverse of the generator of the corner. -/
theorem cornerValue_neg_neg (i : Fin 3) :
    cornerValue r i (-1) (-1) = ((genUnit (r ^ 2) i)⁻¹ : (TriangleQuantumTorus R (r ^ 2))ˣ) := by
  rw [cornerValue, if_neg (by decide), if_neg (by decide), ← coe_genUnit, Ring.inverse_unit]

/-- The value for the states `(+, -)` is `r⁻¹` times the generator of the next corner times the
inverse of the generator of the one after. -/
theorem cornerValue_pos_neg (i : Fin 3) :
    cornerValue r i 1 (-1) = ((r⁻¹ : Rˣ) : R) • ((genUnit (r ^ 2) (i + 1) :
        TriangleQuantumTorus R (r ^ 2)) *
      ((genUnit (r ^ 2) (i + 2))⁻¹ : (TriangleQuantumTorus R (r ^ 2))ˣ)) := by
  rw [cornerValue, if_pos rfl, if_neg (by decide), ← coe_genUnit, ← coe_genUnit,
    Ring.inverse_unit]

/-- For equal states the value is a power of the generator of the corner. -/
theorem cornerValue_self (i : Fin 3) (ε : ℤˣ) :
    cornerValue r i ε ε =
      ((genUnit (r ^ 2) i ^ (ε : ℤ) : (TriangleQuantumTorus R (r ^ 2))ˣ) :
        TriangleQuantumTorus R (r ^ 2)) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [Units.val_one, zpow_one, cornerValue_pos_pos]
  · rw [Units.val_neg, Units.val_one, zpow_neg, zpow_one, cornerValue_neg_neg]

variable (R r) in
/-- **Theorem 7.11 of Costantino and Lê, for the model triangle.** -/
theorem exists_isTriangleIso :
    ∃ ι : ReducedStatedSkein ModelTriangle.orientation.{u} R r ≃ₐ[R]
        TriangleQuantumTorus R (r ^ 2),
      IsTriangleIso ModelTriangle.triangulation.{u} ι := by
  obtain ⟨e, he⟩ := ReducedStatedSkein.exists_algEquiv_triangleTorus.{u} R r
  refine ⟨e, fun i μ ν K p₁ p₂ hK h₁ h₂ => ?_⟩
  have h := he i K p₁ p₂ h₁ h₂
  rcases Int.units_eq_one_or μ with rfl | rfl <;> rcases Int.units_eq_one_or ν with rfl | rfl
  · exact (h.1 1 hK).trans (cornerValue_self i 1).symm
  · exact (h.2.2 hK).trans (cornerValue_pos_neg i).symm
  · exact (h.2.1 hK).trans (cornerValue_neg_pos i).symm
  · exact (h.1 (-1) hK).trans (cornerValue_self i (-1)).symm

section Triangle

variable {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o : Manifold.Orientation (𝓡∂ 2) D}
  {τ : IdealTriangulation D Unit (Fin 3)}

/-- The isomorphism with the corner values is unique. -/
theorem IsTriangleIso.eq (hτ : τ.IsSmooth (𝓡∂ 2) o)
    {ι ι' : ReducedStatedSkein o R r ≃ₐ[R] TriangleQuantumTorus R (r ^ 2)}
    (h : IsTriangleIso τ ι) (h' : IsTriangleIso τ ι') : ι = ι' := by
  have key : ι.toAlgHom.comp (ReducedStatedSkein.ofStatedSkein o R r) =
      ι'.toAlgHom.comp (ReducedStatedSkein.ofStatedSkein o R r) :=
    algHom_ext_of_cornerArcs hτ fun i K p₁ p₂ ε h₁ h₂ =>
      ⟨fun hK => (h i _ _ K p₁ p₂ hK h₁ h₂).trans (h' i _ _ K p₁ p₂ hK h₁ h₂).symm,
        fun hK => (h i _ _ K p₁ p₂ hK h₁ h₂).trans (h' i _ _ K p₁ p₂ hK h₁ h₂).symm⟩
  refine AlgEquiv.ext fun y => ?_
  obtain ⟨x, rfl⟩ : ∃ x, ReducedStatedSkein.ofStatedSkein o R r x = y :=
    Quotient.inductionOn y fun x => ⟨x, rfl⟩
  exact DFunLike.congr_fun key x

end Triangle

/-- **The map exists on every space of glued triangles.** -/
theorem exists_ofSide {ι : Type u} [Fintype ι] {E : Type v} {side : ι → Fin 3 → E}
    [hs : Fact (SideLeTwo side)] (hsurj : ∀ e, ∃ i k, side i k = e) :
    ∃ Θ : ReducedStatedSkein (IdealRealization.orientation (side := side)) R r →ₐ[R]
        ⨂[R] _ : ι, TriangleQuantumTorus R (r ^ 2),
      IsTriangleTorusMap ModelTriangle.orientation.{u} (ofSide side hsurj hs.out)
        ModelTriangle.triangulation.{u} Θ := by
  set o := IdealRealization.orientation (side := side)
  obtain ⟨ρ₀, hρ₀⟩ := exists_isTriangularDecomposition_of_isSmooth (o := o) R r
    ModelTriangle.isSmooth_triangulation.{u} (isSmooth_ofSide hsurj)
  obtain ⟨e, he⟩ := exists_isTriangleIso.{u} R r
  set φ := e.toAlgHom.comp (ReducedStatedSkein.ofStatedSkein ModelTriangle.orientation.{u} R r)
  let P : (⨂[R] _ : ι, StatedSkein ModelTriangle.orientation.{u} R r) →ₐ[R]
      ⨂[R] _ : ι, TriangleQuantumTorus R (r ^ 2) :=
    PiTensorProduct.liftAlgHom
      ((PiTensorProduct.tprod R).compLinearMap fun _ => φ.toLinearMap)
      (by simp; rfl)
      (fun x y => by simp [PiTensorProduct.tprod_mul_tprod]; rfl)
  have hP : ∀ x, P x = PiTensorProduct.map (fun _ => φ.toLinearMap) x := fun x => rfl
  have hle : StatedSkein.badArcIdeal o R r ≤ TwoSidedIdeal.ker (P.comp ρ₀).toRingHom := by
    refine TwoSidedIdeal.span_le.2 ?_
    rintro _ ⟨K, hK, rfl⟩
    refine (TwoSidedIdeal.mem_ker _).2 ((hP _).trans (hρ₀.map_apply_mk_eq_zero_of_isBadArc φ
      (fun i K p₁ p₂ hK h₁ h₂ => ?_) hK))
    exact (he i _ _ K p₁ p₂ hK h₁ h₂).trans (cornerValue_neg_pos i)
  refine ⟨RingCon.liftₐ _ (P.comp ρ₀) fun x y hxy => ?_, ρ₀, e, hρ₀, he, fun _ => rfl⟩
  have h1 := (TwoSidedIdeal.mem_ker _).1 (hle ((TwoSidedIdeal.rel_iff _ x y).1 hxy))
  rw [map_sub, sub_eq_zero] at h1
  exact h1

/-- **Uniqueness**: a triangulation and a triangle have at most one map of Costantino and Lê. -/
theorem eq {S D : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
    [IsManifold (𝓡∂ 2) ∞ D] {o : Manifold.Orientation (𝓡∂ 2) S}
    {o' : Manifold.Orientation (𝓡∂ 2) D} {F E : Type*} {Δ : IdealTriangulation S F E}
    {τ : IdealTriangulation D Unit (Fin 3)}
    {Θ Θ' : ReducedStatedSkein o R r →ₐ[R] ⨂[R] _ : F, TriangleQuantumTorus R (r ^ 2)}
    (h : IsTriangleTorusMap o' Δ τ Θ) (h' : IsTriangleTorusMap o' Δ τ Θ') : Θ = Θ' := by
  obtain ⟨ρ, ι, hρ, hι, hΘ⟩ := h
  obtain ⟨ρ', ι', hρ', hι', hΘ'⟩ := h'
  have := Δ.finite_faces
  cases nonempty_fintype F
  obtain rfl := hρ.eq hρ'
  obtain rfl := IsTriangleIso.eq hρ.2.1 hι hι'
  refine AlgHom.ext fun y => ?_
  obtain ⟨x, rfl⟩ : ∃ x, ReducedStatedSkein.ofStatedSkein o R r x = y :=
    Quotient.inductionOn y fun x => ⟨x, rfl⟩
  exact (hΘ x).trans (hΘ' x).symm

end IsTriangleTorusMap

end Skein
