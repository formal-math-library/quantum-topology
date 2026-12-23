import Canon.Lemmas.MainEquivalence.CasselmanShalika.RadicalLoops

/-!
# Quotients of arcs of a Borel subgroup times translations

Let `g` and `g'` be arcs of a Borel subgroup, and let `t` be the parameter. The loops `g t ^ ν₁` and
`g' t ^ ν₀` differ by the product of a translation and a loop of the unipotent radical, up to arcs.
If the latter is an arc, `g t ^ ν₀` and `g' t ^ ν₀` have the same class.

## Main result

* `SatakeTheory.MainEquivalence.exists_radical_quotient`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement TensorProduct
open SatakeTheory.OpenWindow
open LaurentSeries (mapCoeffAlgHom)

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {ι : Type u} {D : CellDatum k H ι Λ (Λ →+ ℤ)}
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus)
  (hinj : Function.Injective P.productHom) {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
  (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)

include hev htor hinj hr in
/-- **Quotients of arcs of the Borel subgroup times translations** are translations times loops of
the unipotent radical, up to arcs. -/
theorem exists_radical_quotient {A B : CommAlgCat.{u} k} (φ : A ≅ B)
    (g : ArcGroup k (H ⧸ P.borel) A) (g' : ArcGroup k (H ⧸ P.borel) B) (ν₁ ν₀ : Λ →+ ℤ) (n : ℕ) :
    ∃ v : LoopGroup k H A, (∀ a ∈ P.radical, v.val.ofConv a = 0) ∧
      loopTorsorClass k H B ((pointsMap k H (mapCoeffAlgHom φ.hom.hom)
        (Points.comap (borelMap P) (ArcGroup.toLoopGroup k (H ⧸ P.borel) A g) *
          constantLoop k H A (P.loopPoint (n • ν₁))))⁻¹ *
            (Points.comap (borelMap P) (ArcGroup.toLoopGroup k (H ⧸ P.borel) B g') *
              constantLoop k H B (P.loopPoint (n • ν₀)))) =
        loopTorsorClass k H B (pointsMap k H (mapCoeffAlgHom φ.hom.hom)
          ((constantLoop k H A (P.loopPoint (n • (ν₁ - ν₀))))⁻¹ * v)) ∧
      (v ∈ (ArcGroup.toLoopGroup k H A).range →
        loopTorsorClass k (H ⧸ P.borel) B (pointsMap k (H ⧸ P.borel) (mapCoeffAlgHom φ.hom.hom)
          (ArcGroup.toLoopGroup k (H ⧸ P.borel) A g * constantLoop k (H ⧸ P.borel) A
            (AffineGrassmannian.tPow k (H ⧸ P.borel) (borelCocharacter P ν₀) ^ n))) =
          loopTorsorClass k (H ⧸ P.borel) B (ArcGroup.toLoopGroup k (H ⧸ P.borel) B g' *
            constantLoop k (H ⧸ P.borel) B
              (AffineGrassmannian.tPow k (H ⧸ P.borel) (borelCocharacter P ν₀) ^ n))) := by
  let g₀ : ArcGroup k (H ⧸ P.borel) A :=
    pointsMap k (H ⧸ P.borel) (PowerSeries.mapAlgHom φ.inv.hom) g'
  obtain ⟨v, τ, hv, h⟩ := exists_radical_loop hinj hr (g⁻¹ * g₀) (n • ν₀)
  let M := pointsMap k H (mapCoeffAlgHom φ.hom.hom)
  let a := Points.comap (borelMap P) (ArcGroup.toLoopGroup k (H ⧸ P.borel) A g)
  let a₀ := Points.comap (borelMap P) (ArcGroup.toLoopGroup k (H ⧸ P.borel) A g₀)
  have hM (x) : M (constantLoop k H A x) = constantLoop k H B x := map_constantLoop k H φ.hom x
  have hg : Points.comap (borelMap P) (ArcGroup.toLoopGroup k (H ⧸ P.borel) B g') = M a₀ := by
    have h₁ : pointsMap k (H ⧸ P.borel) (PowerSeries.mapAlgHom φ.hom.hom) g₀ = g' := by
      exact congr($(((arcGroupFunctor k (H ⧸ P.borel)).mapIso φ).inv_hom_id) g')
    have h₂ : ArcGroup.toLoopGroup k (H ⧸ P.borel) B g' =
        pointsMap k (H ⧸ P.borel) (mapCoeffAlgHom φ.hom.hom)
          (ArcGroup.toLoopGroup k (H ⧸ P.borel) A g₀) := by
      rw [← h₁]
      exact congr($((arcGroupToLoopGroup k (H ⧸ P.borel)).naturality φ.hom) g₀)
    rw [h₂]
    rfl
  have hτ (τ) : M (ArcGroup.toLoopGroup k H A τ) = ArcGroup.toLoopGroup k H B
      (pointsMap k H (PowerSeries.mapAlgHom φ.hom.hom) τ) :=
    (congr($((arcGroupToLoopGroup k H).naturality φ.hom) τ)).symm
  have h₁ : (constantLoop k H A (P.loopPoint (n • ν₀)))⁻¹ * (a⁻¹ * a₀) *
      constantLoop k H A (P.loopPoint (n • ν₀)) = v * ArcGroup.toLoopGroup k H A τ := by
    rw [← h, map_mul, map_mul, map_inv, map_inv]
  refine ⟨v, hv, ?_, fun h' => ?_⟩
  · have h₂ : (M (a * constantLoop k H A (P.loopPoint (n • ν₁))))⁻¹ *
        (M a₀ * constantLoop k H B (P.loopPoint (n • ν₀))) =
          M ((constantLoop k H A (P.loopPoint (n • (ν₁ - ν₀))))⁻¹ * v) *
            ArcGroup.toLoopGroup k H B (pointsMap k H (PowerSeries.mapAlgHom φ.hom.hom) τ) := by
      have h₃ : constantLoop k H A (P.loopPoint (n • ν₁)) =
          constantLoop k H A (P.loopPoint (n • ν₀)) *
            constantLoop k H A (P.loopPoint (n • (ν₁ - ν₀))) := by
        have h₄ : n • ν₁ = n • ν₀ + n • (ν₁ - ν₀) := by rw [← nsmul_add, add_sub_cancel]
        rw [h₄, P.loopPoint_add]
        exact map_mul ((loopGroupPresheaf k H).map (constantHom k A)).hom _ _
      rw [← hM, ← hτ, ← map_mul, ← map_mul, ← map_inv, ← map_mul, mul_assoc _ v, ← h₁, h₃]
      congr 1
      group
    rw [hg]
    exact congrArg (loopTorsorClass k H B) h₂ |>.trans (loopTorsorClass_mul k H B _ _)
  · have : Algebra.FinitePresentation k (H ⧸ P.borel) :=
      Algebra.FinitePresentation.of_finiteType.1 inferInstance
    obtain ⟨v', rfl⟩ := h'
    rw [loopTorsorClass_eq_iff_of_surjective (κ := borelMap P) Ideal.Quotient.mk_surjective,
      map_mul _ (ArcGroup.toLoopGroup k (H ⧸ P.borel) B g'), hg, comap_constantLoop hev htor, ← hM]
    have h₂ : Points.comap (borelMap P) (pointsMap k (H ⧸ P.borel) (mapCoeffAlgHom φ.hom.hom)
        (ArcGroup.toLoopGroup k (H ⧸ P.borel) A g * constantLoop k (H ⧸ P.borel) A
          (AffineGrassmannian.tPow k (H ⧸ P.borel) (borelCocharacter P ν₀) ^ n))) =
        M (a * constantLoop k H A (P.loopPoint (n • ν₀))) := by
      rw [← comap_constantLoop hev htor, ← map_mul]
      rfl
    refine ⟨pointsMap k H (PowerSeries.mapAlgHom φ.hom.hom) (v' * τ), ?_⟩
    have h₃ (x y c : LoopGroup k H A) :
        M (c⁻¹ * (x⁻¹ * y) * c) = (M (x * c))⁻¹ * (M y * M c) := by
      simp only [map_mul, map_inv, mul_inv_rev, mul_assoc]
    rw [h₂, ← hτ, map_mul, ← h₁, h₃]

end SatakeTheory.MainEquivalence

end
