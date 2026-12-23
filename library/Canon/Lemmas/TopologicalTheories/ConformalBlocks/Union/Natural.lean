/-
Products of sections under disjoint unions of morphisms.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Laws
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Wall.Surface
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.Assoc
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.FrameSum

/-!
# Naturality of products of sections

A disjoint union of two morphisms carries the sum of two subgroups to the sum of their images,
so its scalar is the product of the two scalars; it carries a product of sections to the product
of their images.

## Main results

* `FarTopology.ConformalBlocks.push_sum`: images of sums of subgroups.
* `FarTopology.ConformalBlocks.pushForm_productForm`: push-forwards of products of forms.
* `FarTopology.ConformalBlocks.labeledProduct_map`: products of sections are natural.
-/

open Set Filter Function Topology BordismB BordismB.MarkedSurface CFT AlgebraicTopology
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S S' T T' : MarkedSurface} {n : ℕ}

/-- **A disjoint union of diffeomorphisms carries the sum of two subgroups to the sum of their
images.** -/
theorem push_sum (φ : Morphism.MarkedDiffeo S S') (ψ : Morphism.MarkedDiffeo T T')
    (L : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1))
    (M : Submodule ℤ (singularCohomologyB ℤ T.surface.carrier ℤ 1)) :
    Morphism.push (Quot.mk _ (φ.sum ψ)) (sumSubgroup L M) =
      sumSubgroup (Morphism.push (Quot.mk _ φ) L) (Morphism.push (Quot.mk _ ψ) M) := by
  have hc : ∀ {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
      (f : C(A, B)) (g : C(B, C)) (a : singularCohomologyB ℤ C ℤ 1),
      singularCohomologyB.map ℤ ℤ 1 f (singularCohomologyB.map ℤ ℤ 1 g a) =
        singularCohomologyB.map ℤ ℤ 1 (g.comp f) a := fun f g a => by
    rw [singularCohomologyB.map_comp]; rfl
  ext a
  change _ ∈ L ∧ _ ∈ M ↔ _ ∈ L ∧ _ ∈ M
  refine and_congr (iff_of_eq (congrArg (· ∈ L) ?_)) (iff_of_eq (congrArg (· ∈ M) ?_))
  · exact (hc _ _ a).trans (hc (⟨φ.1, φ.1.continuous⟩ : C(S.surface.carrier, S'.surface.carrier))
      (⟨Sum.inl, continuous_inl⟩ : C(S'.surface.carrier, (S'.union T').surface.carrier)) a).symm
  · exact (hc _ _ a).trans (hc (⟨ψ.1, ψ.1.continuous⟩ : C(T.surface.carrier, T'.surface.carrier))
      (⟨Sum.inr, continuous_inr⟩ : C(T'.surface.carrier, (S'.union T').surface.carrier)) a).symm

/-- The image of a split curve under a disjoint union of diffeomorphisms is split with the same
numbering. -/
theorem IsSplit.of_isImage_sum {φ : Morphism.MarkedDiffeo S S'}
    {ψ : Morphism.MarkedDiffeo T T'} {c : PointedCurve (S.union T) n}
    {c' : PointedCurve (S'.union T') n} (h : PointedCurve.IsImage (φ.sum ψ) c c') {m₁ m₂ : ℕ}
    {v : Fin m₁ ⊕ Fin m₂ ≃ Fin n} (hv : IsSplit c' v) : IsSplit c v := by
  constructor
  · intro k
    rcases hx : c.point (.inr (v (.inl k))) with x | x
    · exact ⟨x, rfl⟩
    · obtain ⟨y, hy⟩ := hv.1 k
      exact absurd (hy.trans ((h.2.1 _).trans (congrArg (φ.sum ψ).1 hx))) Sum.inl_ne_inr
  · intro k
    rcases hx : c.point (.inr (v (.inr k))) with x | x
    · obtain ⟨y, hy⟩ := hv.2 k
      exact absurd (hy.trans ((h.2.1 _).trans (congrArg (φ.sum ψ).1 hx))) Sum.inr_ne_inl
    · exact ⟨x, rfl⟩

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- **The push-forward of a product of forms** under a disjoint union of diffeomorphisms is the
product of the push-forwards. -/
theorem pushForm_productForm {m₁ m₂ : ℕ} (φ : Morphism.MarkedDiffeo S S')
    (ψ : Morphism.MarkedDiffeo T T') {l : (S.union T).points → Weight N K}
    {l₁ : S.points → Weight N K} {l₂ : T.points → Weight N K}
    {l' : (S'.union T').points → Weight N K} {l₁' : S'.points → Weight N K}
    {l₂' : T'.points → Weight N K}
    (hl : ∀ p : (S.union T).points,
      l' ⟨(φ.sum ψ).1 p, ((φ.sum ψ).2.apply_mem_points_iff p).2 p.2⟩ = l p)
    (hφ : ∀ p : S.points, l₁' ⟨φ.1 p, (φ.2.apply_mem_points_iff p).2 p.2⟩ = l₁ p)
    (hψ : ∀ p : T.points, l₂' ⟨ψ.1 p, (ψ.2.apply_mem_points_iff p).2 p.2⟩ = l₂ p)
    (hl₁ : ∀ p, l (MarkedSurface.sumInl S T p) = l₁ p)
    (hl₂ : ∀ p, l (MarkedSurface.sumInr S T p) = l₂ p)
    (hl₁' : ∀ p, l' (MarkedSurface.sumInl S' T' p) = l₁' p)
    (hl₂' : ∀ p, l' (MarkedSurface.sumInr S' T' p) = l₂' p)
    (v : Fin m₁ ⊕ Fin m₂ ≃ Fin n) (a b : ℂ) (A : Module.Dual ℂ (StateSpace hN l₁ m₁))
    (B : Module.Dual ℂ (StateSpace hN l₂ m₂)) :
    pushForm hN (φ.sum ψ) l l' hl ((a * b) • productForm hN hl₁ hl₂ v (A ⊗ₜ B)) =
      productForm hN hl₁' hl₂' v
        (pushForm hN φ l₁ l₁' hφ (a • A) ⊗ₜ pushForm hN ψ l₂ l₂' hψ (b • B)) := by
  simp only [map_smul, TensorProduct.smul_tmul_smul]
  refine congrArg ((a * b) • ·) ?_
  refine PiTensorProduct.ext (MultilinearMap.ext fun w => ?_)
  refine ((congrArg _ (pullTensor_tprod hl w)).trans (productForm_tprod hN hl₁ hl₂ v A B _)).trans
    (Eq.trans ?_ (productForm_tprod hN hl₁' hl₂' v _ _ w).symm)
  refine congrArg₂ (· * ·) (Eq.trans ?_ (congrArg A (pullTensor_tprod hφ _)).symm)
    (Eq.trans ?_ (congrArg B (pullTensor_tprod hψ _)).symm)
  · refine congrArg A (congrArg _ (funext fun i => ?_))
    rcases i with p | k <;>
    exact (moduleCast_trans _ _ _).trans (moduleCast_trans _ _ _).symm
  · refine congrArg B (congrArg _ (funext fun i => ?_))
    rcases i with p | k <;>
    exact (moduleCast_trans _ _ _).trans (moduleCast_trans _ _ _).symm

/-- **A disjoint union of two morphisms acts by the product** of their actions on a power of the
ghost theory. -/
theorem ghostFactor_sum (α : ℂ) {S S' T T' : MarkedSurface} (f : S.Morphism S') (g : T.Morphism T')
    {m₁ m₂ m : ℕ} {c₁ : PointedCurve S' m₁} {c₂ : PointedCurve T' m₂}
    {c : PointedCurve (S'.union T') m}
    (hd₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := c₁.complexStructure.Curve)
      (M' := c.complexStructure.Curve) Sum.inl)
    (hd₂ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := c₂.complexStructure.Curve)
      (M' := c.complexStructure.Curve) Sum.inr) :
    ghostFactor α (Morphism.sum f g) c = ghostFactor α f c₁ * ghostFactor α g c₂ := by
  obtain ⟨φ, hφ⟩ := Quot.exists_rep f.isotopyClass
  obtain ⟨ψ, hψ⟩ := Quot.exists_rep g.isotopyClass
  obtain ⟨k₁, per₁, hper₁⟩ := exists_isPeriodMap c₁.complexStructure
  obtain ⟨k₂, per₂, hper₂⟩ := exists_isPeriodMap c₂.complexStructure
  have hf := isCupLagrangian_push f.isotopyClass S.isIntegralLagrangian
  have hg := isCupLagrangian_push g.isotopyClass T.isIntegralLagrangian
  have hsum := IsFrameExponent.sum (C := c.complexStructure) hd₁ hd₂ hper₁ hper₂ hf
    S'.isIntegralLagrangian hg T'.isIntegralLagrangian
    (isFrameExponent_frameLogarithm c₁ ⟨_, hf⟩ ⟨_, S'.isIntegralLagrangian⟩)
    (isFrameExponent_frameLogarithm c₂ ⟨_, hg⟩ ⟨_, T'.isIntegralLagrangian⟩)
  have hpush : Morphism.push (Morphism.sum f g).isotopyClass (S.union T).lagrangian =
      sumSubgroup (Morphism.push f.isotopyClass S.lagrangian)
        (Morphism.push g.isotopyClass T.lagrangian) := by
    rw [Morphism.sum, ← hφ, ← hψ]
    exact push_sum φ ψ _ _
  rw [← hpush] at hsum
  have hw : (Morphism.sum f g).weight = f.weight + g.weight := rfl
  rw [ghostFactor_eq α hsum, ghostFactor, ghostFactor, ← Complex.exp_add, hw]
  congr 1
  push_cast
  ring

variable {X X' Y Y' : MarkedSurface.Labeled (LevelLabel hN K)}

/-- **Products of sections are natural**: a disjoint union of two morphisms carries the product
of a tensor of sections to the product of its image under the images of the two. -/
theorem labeledProduct_map {f : X ⟶ X'} {g : Y ⟶ Y'} {h : X.sum Y ⟶ X'.sum Y'}
    (hh : h.toMorphism = Morphism.sum f.toMorphism g.toMorphism)
    {F : sectionSpace X →ₗ[ℂ] sectionSpace X'} {G : sectionSpace Y →ₗ[ℂ] sectionSpace Y'}
    (hF : ∀ Φ, IsSectionImage f Φ (F Φ)) (hG : ∀ Ψ, IsSectionImage g Ψ (G Ψ))
    {t : sectionSpace X ⊗[ℂ] sectionSpace Y} {Ξ : sectionSpace (X'.sum Y')}
    (hΞ : IsSectionImage h (labeledProduct X Y t) Ξ) :
    Ξ = labeledProduct X' Y' (TensorProduct.map F G t) := by
  obtain ⟨φ, hφ⟩ := Quot.exists_rep f.toMorphism.isotopyClass
  obtain ⟨ψ, hψ⟩ := Quot.exists_rep g.toMorphism.isotopyClass
  have hcl : Quot.mk _ (φ.sum ψ) = h.toMorphism.isotopyClass := by
    rw [hh, Morphism.sum, ← hφ, ← hψ]
    rfl
  refine Subtype.ext (funext fun n => funext fun c' => ?_)
  set χ := φ.sum ψ
  let c := c'.image ⟨χ.1.symm, χ.2.symm⟩
  have himg : PointedCurve.IsImage χ c c' := (c'.isImage_image ⟨χ.1.symm, χ.2.symm⟩).symm
  obtain ⟨m₁, m₂, v, hv'⟩ := exists_isSplit c'
  have hv : IsSplit c v := IsSplit.of_isImage_sum himg hv'
  have himg₁ : PointedCurve.IsImage φ hv.left hv'.left :=
    (isPiece_inl _ _).isImage_restrictCurve (isPiece_inl _ _) (fun _ => rfl) himg
      hv.mem_range_inl_iff hv'.mem_range_inl_iff
  have himg₂ : PointedCurve.IsImage ψ hv.right hv'.right :=
    (isPiece_inr _ _).isImage_restrictCurve (isPiece_inr _ _) (fun _ => rfl) himg
      hv.mem_range_inr_iff hv'.mem_range_inr_iff
  set z₁ := ghostFactor (centralCharge N K / 2) f.toMorphism hv'.left
  set z₂ := ghostFactor (centralCharge N K / 2) g.toMorphism hv'.right
  have hz : ghostFactor (centralCharge N K / 2) h.toMorphism c' = z₁ * z₂ := by
    rw [hh]
    exact ghostFactor_sum _ _ _ ((isPiece_inl _ _).mdifferentiable c'.complexStructure)
      ((isPiece_inr _ _).mdifferentiable c'.complexStructure)
  have e := (isPushforward_iff _).1 (hΞ χ hcl n c c' himg)
  rw [hz] at e
  have a : (labeledProduct X Y t).1 n c = splitValue (hN := hN)
      (l := labelWeight (X.sum Y)) (l₁ := labelWeight X) (l₂ := labelWeight Y)
      (fun _ => rfl) (fun _ => rfl) hv t :=
    sectionProduct_apply _ _ hv _
  have a' : (labeledProduct X' Y' (TensorProduct.map F G t)).1 n c' = splitValue (hN := hN)
      (l := labelWeight (X'.sum Y')) (l₁ := labelWeight X') (l₂ := labelWeight Y')
      (fun _ => rfl) (fun _ => rfl) hv' (TensorProduct.map F G t) :=
    sectionProduct_apply _ _ hv' _
  rw [e, a, a']
  refine LinearMap.congr_fun
    (f := (pushForm hN χ _ _ _).toLinearMap ∘ₗ ((z₁ * z₂) • splitValue _ _ hv))
    (g := splitValue _ _ hv' ∘ₗ TensorProduct.map F G) (TensorProduct.ext' fun Φ Ψ => ?_) t
  show pushForm hN χ _ _ _ ((z₁ * z₂) • productForm hN _ _ v (Φ.1 m₁ hv.left ⊗ₜ Ψ.1 m₂ hv.right)) =
    productForm hN _ _ v ((F Φ).1 m₁ hv'.left ⊗ₜ (G Ψ).1 m₂ hv'.right)
  refine (pushForm_productForm φ ψ _
    (fun p => congrArg LevelLabel.weight (f.preservesLabels φ hφ p))
    (fun p => congrArg LevelLabel.weight (g.preservesLabels ψ hψ p)) _ _ _ _ v z₁ z₂ _ _).trans
    (congrArg _ (congrArg₂ (· ⊗ₜ ·) ?_ ?_))
  · exact ((isPushforward_iff _).1 (hF Φ φ hφ _ _ _ himg₁)).symm
  · exact ((isPushforward_iff _).1 (hG Ψ ψ hψ _ _ _ himg₂)).symm

end FarTopology.ConformalBlocks

end
