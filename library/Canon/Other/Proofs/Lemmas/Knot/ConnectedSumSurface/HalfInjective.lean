import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.Splitting
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.TietzeExtension

/-!
# Each part of a split exterior is a retract

When an exterior is split into two others along halves of their boundary tori, a meridian angle on
one part and an extension of the angle along the seam retract the whole onto the other part, so
paths of a part that are homotopic in the whole are homotopic in that part.

## Main results

* `Canon.IsExteriorSplitting.homotopic_of_map_left`
* `Canon.IsExteriorSplitting.homotopic_of_map_right`
-/

noncomputable section

open Set Topology Real
open scoped ComplexConjugate

namespace Canon

/-- Paths of a retract that are homotopic in the space are homotopic in the retract. -/
lemma homotopic_of_map_of_retraction {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    (i : C(A, X)) {r : C(X, A)} (hr : ∀ a, r (i a) = a) {a b : A} {γ δ : Path a b}
    (h : (γ.map i.continuous).Homotopic (δ.map i.continuous)) : γ.Homotopic δ := by
  obtain ⟨H⟩ := h
  refine ⟨⟨⟨⟨r ∘ H, r.continuous.comp H.continuous⟩, fun t => ?_, fun t => ?_⟩, fun u t ht => ?_⟩⟩
  · exact (congrArg r (H.apply_zero t)).trans (hr _)
  · exact (congrArg r (H.apply_one t)).trans (hr _)
  · exact (congrArg r (H.prop' u t ht)).trans (hr _)

/-- The union of `A` and `B`, glued only along the image of a part of a torus in `B` on whose
first factor an angle `φ` gives the point of `A`, retracts onto `A` by a meridian angle on `B`. -/
lemma exists_retraction_of_seam {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] [T2Space B] [NormalSpace B] [TopologicalSpace X] [T2Space X]
    (j : C(A, X)) (k : C(B, X)) (hj : Function.Injective j) (hk : Function.Injective k)
    (hcov : range j ∪ range k = univ) (TA : C(Torus, A)) (TB : C(Torus, B))
    (hTB : Function.Injective TB) (ψ : C(B, Circle)) (hψ : ∀ t, ψ (TB t) = t.2) (φ : C(Circle, ℝ))
    (hseam : ∀ x y, j x = k y →
      ∃ z w, y = TB (z, w) ∧ x = TA (Circle.exp (φ z), w)) :
    ∃ r : C(X, A), ∀ a, r (j a) = a := by
  obtain ⟨θ, hθ⟩ := (φ.comp ContinuousMap.fst).exists_extension'
    (TB.continuous.isClosedEmbedding hTB)
  let f : C(A ⊕ B, A) := ⟨Sum.elim id fun y => TA (Circle.exp (θ y), ψ y), by fun_prop⟩
  let both : C(A ⊕ B, X) := ⟨Sum.elim j k, by fun_prop⟩
  have hboth : IsQuotientMap both := both.continuous.isClosedMap.isQuotientMap both.continuous
    fun x => (hcov.symm ▸ mem_univ x : x ∈ range j ∪ range k).elim
      (fun ⟨p, h⟩ => ⟨.inl p, h⟩) fun ⟨y, h⟩ => ⟨.inr y, h⟩
  have hs : ∀ x y, j x = k y → x = TA (Circle.exp (θ y), ψ y) := fun x y e => by
    obtain ⟨z, w, rfl, rfl⟩ := hseam x y e
    rw [hψ, show θ (TB (z, w)) = φ z from congrFun hθ (z, w)]
  have hfac : Function.FactorsThrough f both := by
    rintro (x | y) (x' | y') h
    · exact hj h
    · exact hs x y' h
    · exact (hs x' y h.symm).symm
    · exact congrArg (fun y => TA (Circle.exp (θ y), ψ y)) (hk h)
  exact ⟨hboth.lift f hfac, fun a => DFunLike.congr_fun (hboth.lift_comp f hfac) (.inl a)⟩

lemma exp_arcsin_of_re_nonneg {z : Circle} (hz : 0 ≤ (z : ℂ).re) :
    Circle.exp (arcsin (z : ℂ).im) = z := by
  have h : Complex.arg (z : ℂ) = arcsin (z : ℂ).im := by
    rw [Complex.arg_of_re_nonneg hz, Circle.norm_coe, div_one]
  rw [← h, Circle.exp_arg]

namespace IsExteriorSplitting

variable {τ₁ τ₂ τ : SolidTorus → SphereThree} {h₁ : IsTube τ₁} {h₂ : IsTube τ₂} {h : IsTube τ}
  {i₁ : knotExterior τ₁ → knotExterior τ} {i₂ : knotExterior τ₂ → knotExterior τ}

/-- A meridian angle on the second part retracts the whole onto the first. -/
theorem exists_retraction_left (s : IsExteriorSplitting h₁ h₂ h i₁ i₂)
    (ψ : C(knotExterior τ₂, Circle)) (hψ : ∀ t, ψ (h₂.isTubeFamily.boundaryTorus () t) = t.2) :
    ∃ r : C(knotExterior τ, knotExterior τ₁), ∀ x, r (i₁ x) = x := by
  have := isCompact_iff_compactSpace.1 h₁.isClosed_knotExterior.isCompact
  have := isCompact_iff_compactSpace.1 h₂.isClosed_knotExterior.isCompact
  refine exists_retraction_of_seam ⟨i₁, s.isClosedEmbedding_left.continuous⟩
    ⟨i₂, s.isClosedEmbedding_right.continuous⟩ s.isClosedEmbedding_left.injective
    s.isClosedEmbedding_right.injective s.range_union_range
    ⟨_, h₁.continuous_boundaryTorus⟩ ⟨_, h₂.continuous_boundaryTorus⟩
    (fun _ _ e => SolidTorus.boundaryMap_injective
      (h₂.isEmbedding.injective (congrArg Subtype.val e))) ψ hψ
    ⟨fun z => arcsin (z : ℂ).im, by fun_prop⟩ fun x y e => ?_
  obtain ⟨z, z', w, hz, hzz, rfl, rfl⟩ := (s.eq_iff x y).1 e
  refine ⟨z', w, rfl, ?_⟩
  have him : (z' : ℂ).im = (z : ℂ).im := by simp [hzz]
  simp [him, exp_arcsin_of_re_nonneg hz]

/-- A meridian angle on the first part retracts the whole onto the second. -/
theorem exists_retraction_right (s : IsExteriorSplitting h₁ h₂ h i₁ i₂)
    (ψ : C(knotExterior τ₁, Circle)) (hψ : ∀ t, ψ (h₁.isTubeFamily.boundaryTorus () t) = t.2) :
    ∃ r : C(knotExterior τ, knotExterior τ₂), ∀ x, r (i₂ x) = x := by
  have := isCompact_iff_compactSpace.1 h₁.isClosed_knotExterior.isCompact
  have := isCompact_iff_compactSpace.1 h₂.isClosed_knotExterior.isCompact
  refine exists_retraction_of_seam ⟨i₂, s.isClosedEmbedding_right.continuous⟩
    ⟨i₁, s.isClosedEmbedding_left.continuous⟩ s.isClosedEmbedding_right.injective
    s.isClosedEmbedding_left.injective (by rw [union_comm]; exact s.range_union_range)
    ⟨_, h₂.continuous_boundaryTorus⟩ ⟨_, h₁.continuous_boundaryTorus⟩
    (fun _ _ e => SolidTorus.boundaryMap_injective
      (h₁.isEmbedding.injective (congrArg Subtype.val e))) ψ hψ
    ⟨fun z => π - arcsin (z : ℂ).im, by fun_prop⟩ fun y x e => ?_
  obtain ⟨z, z', w, hz, hzz, rfl, rfl⟩ := (s.eq_iff x y).1 e.symm
  refine ⟨z, w, rfl, ?_⟩
  have hz' : z' = Circle.exp π * z⁻¹ := Subtype.ext (by
    simp [hzz, Circle.coe_exp, Complex.inv_eq_conj (Circle.norm_coe z)])
  simp [hz', Circle.exp_sub, exp_arcsin_of_re_nonneg hz, div_eq_mul_inv]

/-- Paths of the first part that are homotopic in the whole are homotopic there. -/
theorem homotopic_of_map_left (s : IsExteriorSplitting h₁ h₂ h i₁ i₂)
    (ψ : C(knotExterior τ₂, Circle)) (hψ : ∀ t, ψ (h₂.isTubeFamily.boundaryTorus () t) = t.2)
    {a b : knotExterior τ₁} {γ δ : Path a b}
    (hγ : (γ.map s.isClosedEmbedding_left.continuous).Homotopic
      (δ.map s.isClosedEmbedding_left.continuous)) : γ.Homotopic δ := by
  obtain ⟨r, hr⟩ := s.exists_retraction_left ψ hψ
  exact homotopic_of_map_of_retraction ⟨i₁, s.isClosedEmbedding_left.continuous⟩ hr hγ

/-- Paths of the second part that are homotopic in the whole are homotopic there. -/
theorem homotopic_of_map_right (s : IsExteriorSplitting h₁ h₂ h i₁ i₂)
    (ψ : C(knotExterior τ₁, Circle)) (hψ : ∀ t, ψ (h₁.isTubeFamily.boundaryTorus () t) = t.2)
    {a b : knotExterior τ₂} {γ δ : Path a b}
    (hγ : (γ.map s.isClosedEmbedding_right.continuous).Homotopic
      (δ.map s.isClosedEmbedding_right.continuous)) : γ.Homotopic δ := by
  obtain ⟨r, hr⟩ := s.exists_retraction_right ψ hψ
  exact homotopic_of_map_of_retraction ⟨i₂, s.isClosedEmbedding_right.continuous⟩ hr hγ

end IsExteriorSplitting

end Canon
