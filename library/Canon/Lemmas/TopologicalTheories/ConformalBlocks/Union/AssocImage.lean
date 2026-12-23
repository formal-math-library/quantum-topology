/-
Moving the brackets of a disjoint union of three labelled surfaces on products of sections.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Laws
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.Assoc

/-!
# The morphism which moves the brackets

The morphism which moves the brackets of a disjoint union of three labelled marked surfaces
carries the Lagrangian subgroup to the Lagrangian subgroup, so its scalar is one, and it carries a
product of three sections to their product with the brackets moved.

## Main results

* `FarTopology.ConformalBlocks.IsFrameExponent.exists_zero`: equal subgroups have exponent zero.
* `FarTopology.ConformalBlocks.push_assocDiffeo`: the subgroups correspond.
* `FarTopology.ConformalBlocks.labeledProduct_sumAssoc`: products of three sections correspond.
-/

open Set Filter Function Topology BordismB BordismB.MarkedSurface CFT LieAlgebra AlgebraicTopology
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace FarTopology.ConformalBlocks

/-- The frame exponent of the identity matrix is zero. -/
theorem frameExponent_one (n : ℕ) : frameExponent (1 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
  have hmap : (1 : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  have harg : frameArgument (1 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
    rw [frameArgument, hmap, inv_one, one_mul, Matrix.charpoly_one]
    have hroots : (((Polynomial.X : Polynomial ℂ) - 1) ^ Fintype.card (Fin n)).roots =
        Fintype.card (Fin n) • {(1 : ℂ)} := by
      rw [Polynomial.roots_pow, ← map_one Polynomial.C, Polynomial.roots_X_sub_C]
    rw [hroots]
    simp [Multiset.map_nsmul, Multiset.sum_nsmul]
  simp [frameExponent, harg]

variable {S : MarkedSurface}

/-- A subgroup with normalised forms has frame exponent zero with itself. -/
theorem IsFrameExponent.exists_zero [ChartedSpace ℂ S.surface.carrier]
    {L L' : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)} {Λ : ℂ}
    (h : IsFrameExponent S.surface L L' Λ) : IsFrameExponent S.surface L L 0 := by
  obtain ⟨⟨C, rfl⟩, hL, -, n, R, ⟨a, b, γ, δ, η, hai, has, -, -, hloop, hη, hper⟩, -⟩ := h
  have h := IsPeriodRatio.isFrameExponent C hL hL (R := 1) ⟨a, a, γ, γ, η, hai, has, hai, has,
    fun i => ⟨(hloop i).1, (hloop i).1⟩, hη,
    fun i j => ⟨(hper i j).1, by rw [(hper i j).1, Matrix.one_apply]⟩⟩
  rwa [frameExponent_one] at h

/-- **Moving the brackets carries the Lagrangian subgroup of a disjoint union of three to that
of the other.** -/
theorem push_assocDiffeo (S T U : MarkedSurface) :
    Morphism.push (Quot.mk _ (assocDiffeo S T U)) ((S.union T).union U).lagrangian =
      (S.union (T.union U)).lagrangian := by
  have hc : ∀ {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
      (f : C(A, B)) (g : C(B, C)) (a : singularCohomologyB ℤ C ℤ 1),
      singularCohomologyB.map ℤ ℤ 1 f (singularCohomologyB.map ℤ ℤ 1 g a) =
        singularCohomologyB.map ℤ ℤ 1 (g.comp f) a := fun f g a => by
    rw [singularCohomologyB.map_comp]; rfl
  ext a
  change (_ ∈ S.lagrangian ∧ _ ∈ T.lagrangian) ∧ _ ∈ U.lagrangian ↔
    _ ∈ S.lagrangian ∧ (_ ∈ T.lagrangian ∧ _ ∈ U.lagrangian)
  refine Iff.trans (and_congr (and_congr ?_ ?_) ?_) and_assoc
  · exact iff_of_eq (congrArg (· ∈ S.lagrangian) ((congrArg _ (hc _ _ a)).trans (hc _ _ a)))
  · exact iff_of_eq (congrArg (· ∈ T.lagrangian)
      (((congrArg _ (hc _ _ a)).trans (hc _ _ a)).trans
        (hc (⟨Sum.inl, continuous_inl⟩ : C(T.surface.carrier, (T.union U).surface.carrier))
          (⟨Sum.inr, continuous_inr⟩ :
            C((T.union U).surface.carrier, (S.union (T.union U)).surface.carrier)) a).symm))
  · exact iff_of_eq (congrArg (· ∈ U.lagrangian) ((hc _ _ a).trans
      (hc (⟨Sum.inr, continuous_inr⟩ : C(U.surface.carrier, (T.union U).surface.carrier))
        (⟨Sum.inr, continuous_inr⟩ :
          C((T.union U).surface.carrier, (S.union (T.union U)).surface.carrier)) a).symm))

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {X Y Z : MarkedSurface.Labeled (LevelLabel hN K)}

/-- **Products of sections are associative**: the image of a product of three under the morphism
which moves the brackets is the product with the brackets moved. -/
theorem labeledProduct_sumAssoc (t : (sectionSpace X ⊗[ℂ] sectionSpace Y) ⊗[ℂ] sectionSpace Z)
    {Ξ : sectionSpace (X.sum (Y.sum Z))}
    (h : IsSectionImage (MarkedSurface.Labeled.sumAssoc X Y Z)
      (labeledProduct (X.sum Y) Z (TensorProduct.map (labeledProduct X Y) LinearMap.id t)) Ξ) :
    Ξ = labeledProduct X (Y.sum Z) (TensorProduct.map LinearMap.id (labeledProduct Y Z)
      (TensorProduct.assoc ℂ (sectionSpace X) (sectionSpace Y) (sectionSpace Z) t)) := by
  refine Subtype.ext (funext fun n => funext fun c' => ?_)
  set φ := assocDiffeo X.toMarkedSurface Y.toMarkedSurface Z.toMarkedSurface
  have himg : PointedCurve.IsImage φ (c'.image ⟨φ.1.symm, φ.2.symm⟩) c' :=
    (c'.isImage_image ⟨φ.1.symm, φ.2.symm⟩).symm
  have h₁ := h φ rfl n (c'.image ⟨φ.1.symm, φ.2.symm⟩) c' himg
  rw [ghostFactor_eq_one _ (push_assocDiffeo _ _ _) rfl] at h₁
  rw [one_smul] at h₁
  refine ((isPushforward_iff _).1 h₁).trans ?_
  clear h h₁
  induction t with
  | zero => simp [map_zero]
  | tmul x Θ =>
    induction x with
    | zero => simp [TensorProduct.zero_tmul]
    | tmul Φ Ψ =>
      exact ((isPushforward_iff _).1 (isPushforward_sectionProduct_assoc (hN := hN)
        (l := labelWeight ((X.sum Y).sum Z)) (l₁₂ := labelWeight (X.sum Y))
        (l' := labelWeight (X.sum (Y.sum Z))) (l₂₃ := labelWeight (Y.sum Z))
        (l₁ := labelWeight X) (l₂ := labelWeight Y) (l₃ := labelWeight Z)
        himg (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (by rintro ⟨((a | b) | d), hp⟩ <;> rfl) Φ Ψ Θ)).symm
    | add x y hx hy =>
      simp only [TensorProduct.add_tmul, map_add, Submodule.coe_add, Pi.add_apply, hx, hy]
  | add x y hx hy => simp only [map_add, Submodule.coe_add, Pi.add_apply, hx, hy]

end FarTopology.ConformalBlocks

end
