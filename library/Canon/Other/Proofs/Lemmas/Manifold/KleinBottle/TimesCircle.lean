import Canon.Other.Proofs.Lemmas.Manifold.FlatTorus
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The product of a Klein bottle and a circle

The quotient of the flat 3-torus by the free involution `(a, b, c) ↦ (a + 1/2, -b, c)` is a closed
connected 3-manifold that is not orientable.
-/

noncomputable section

open Set Function Topology

namespace Canon.KleinBottleTimesCircle

/-- The group of two elements. -/
abbrev Deck : Type := Multiplicative (ZMod 2)

/-- The 3-torus that is folded. -/
def Cover : Type := FlatTorus.Space 3

instance : TopologicalSpace Cover := inferInstanceAs (TopologicalSpace (Fin 3 → UnitAddCircle))
instance : T2Space Cover := inferInstanceAs (T2Space (Fin 3 → UnitAddCircle))
instance : CompactSpace Cover := inferInstanceAs (CompactSpace (Fin 3 → UnitAddCircle))
instance : SecondCountableTopology Cover :=
  inferInstanceAs (SecondCountableTopology (Fin 3 → UnitAddCircle))

/-- The involution `(a, b, c) ↦ (a + 1/2, -b, c)`. -/
def flip (p : Cover) : Cover := ![p 0 + ((1 / 2 : ℝ) : UnitAddCircle), -p 1, p 2]

theorem flip_flip (p : Cover) : flip (flip p) = p := by
  funext i
  fin_cases i
  · show p 0 + ((1 / 2 : ℝ) : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle) = p 0
    rw [add_assoc, ← QuotientAddGroup.mk_add, add_eq_left]
    exact (AddCircle.coe_eq_zero_iff 1).2 ⟨1, by norm_num⟩
  · exact neg_neg (p 1)
  · rfl

theorem continuous_flip : Continuous flip := by
  show Continuous fun p : Fin 3 → UnitAddCircle =>
    ![p 0 + ((1 / 2 : ℝ) : UnitAddCircle), -p 1, p 2]
  fun_prop

theorem flip_ne (p : Cover) : flip p ≠ p := fun h => by
  have h0 : p 0 + ((1 / 2 : ℝ) : UnitAddCircle) = p 0 := congrFun h 0
  rw [add_eq_left] at h0
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff 1).1 h0
  have h2 : ((2 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by simp at hk; push_cast; linarith
  have := Int.cast_injective (α := ℝ) h2
  omega

theorem eq_one_or (g : Deck) : g = 1 ∨ g = Multiplicative.ofAdd 1 := by
  revert g
  decide

instance : MulAction Deck Cover where
  smul g p := if g = 1 then p else flip p
  one_smul p := if_pos rfl
  mul_smul g h p := by
    show (if g * h = 1 then p else flip p) =
      (if g = 1 then (if h = 1 then p else flip p) else flip (if h = 1 then p else flip p))
    rcases eq_one_or g with rfl | rfl <;> rcases eq_one_or h with rfl | rfl <;>
      simp +decide [flip_flip]

instance : ContinuousConstSMul Deck Cover where
  continuous_const_smul g := by
    show Continuous fun p : Cover => if g = 1 then p else flip p
    by_cases h : g = 1
    · simp only [h, if_pos]; exact continuous_id
    · simp only [h, if_false]; exact continuous_flip

instance : IsCancelSMul Deck Cover :=
  isCancelSMul_iff_eq_one_of_smul_eq.2 fun (g : Deck) (p : Cover) h => by
    by_contra hg
    exact flip_ne p ((if_neg hg).symm.trans h)

/-- The product of a Klein bottle and a circle, as a quotient of the 3-torus. -/
def Space : Type := Quotient (MulAction.orbitRel Deck Cover)

instance : TopologicalSpace Space :=
  inferInstanceAs (TopologicalSpace (Quotient (MulAction.orbitRel Deck Cover)))

instance : CompactSpace Space :=
  inferInstanceAs (CompactSpace (Quotient (MulAction.orbitRel Deck Cover)))

instance : T2Space Space :=
  t2Space_of_properlyDiscontinuousSMul_of_t2Space (Γ := Deck) (T := Cover)

instance : SecondCountableTopology Space :=
  ContinuousConstSMul.secondCountableTopology (Γ := Deck) (T := Cover)

/-- The projection of the torus onto the product of a Klein bottle and a circle. -/
def fold (p : Cover) : Space := Quotient.mk (MulAction.orbitRel Deck Cover) p

theorem fold_eq_iff {p q : Cover} : fold p = fold q ↔ p = q ∨ p = flip q := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := Quotient.exact h
    rcases eq_one_or g with rfl | rfl
    · exact Or.inl ((one_smul Deck q).symm.trans hg).symm
    · exact Or.inr hg.symm
  · rintro (rfl | rfl)
    · rfl
    · exact Quotient.sound ⟨Multiplicative.ofAdd 1, rfl⟩

theorem isCoveringMap_fold : IsCoveringMap fold :=
  (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    (G := Deck) (E := Cover)).isCoveringMap

/-- The projection from Euclidean space. -/
def proj (v : EuclideanSpace ℝ (Fin 3)) : Space :=
  Quotient.mk (MulAction.orbitRel Deck Cover) (FlatTorus.quot v)

theorem isLocalHomeomorph_quot :
    IsLocalHomeomorph (FlatTorus.quot : EuclideanSpace ℝ (Fin 3) → FlatTorus.Space 3) := by
  intro v
  refine ⟨(FlatTorus.chart v).symm, ?_, funext fun y => (FlatTorus.chart_symm_apply v y).symm⟩
  simp [FlatTorus.chart_target, FlatTorus.box]

theorem isLocalHomeomorph_proj : IsLocalHomeomorph proj :=
  IsLocalHomeomorph.comp
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
      (G := Deck) (E := Cover)).isCoveringMap.isLocalHomeomorph
    isLocalHomeomorph_quot

theorem surjective_proj : Surjective proj :=
  Quotient.mk_surjective.comp FlatTorus.isOpenQuotientMap_quot.surjective

theorem isClosedTopologicalManifold : IsClosedTopologicalManifold 3 Space :=
  letI := isLocalHomeomorph_proj.chartedSpace (H := EuclideanSpace ℝ (Fin 3)) surjective_proj
  ⟨inferInstance, inferInstance, inferInstance, manifoldInterior_eq_univ_of_chartedSpace⟩

theorem connectedSpace : ConnectedSpace Space :=
  surjective_proj.connectedSpace isLocalHomeomorph_proj.continuous

theorem not_isOrientableManifold : ¬ IsOrientableManifold 3 Space := by
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let R := Submodule.reflection (ℝ ∙ e)ᗮ
  refine not_isOrientableManifold_of_reversing_deck isLocalHomeomorph_proj
    R.toContinuousLinearEquiv ?_ (EuclideanSpace.single 0 (1 / 2)) fun v => ?_
  · have he : e ≠ 0 := by simp [e]
    show LinearMap.det R.toLinearEquiv.toLinearMap < 0
    simp only [R]
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton he]
    norm_num
  · refine Quotient.sound ⟨Multiplicative.ofAdd 1, ?_⟩
    show flip (FlatTorus.quot v) = _
    have hR : R v = v - (2 * v 1) • e := by
      have h1 : inner ℝ e v = v 1 := by simp [e, EuclideanSpace.inner_single_left]
      have h2 : ‖e‖ = 1 := by simp [e]
      simp only [R]
      rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, h1, h2]
      simp [two_smul, two_mul, add_smul, neg_sub]
    funext i
    show flip (FlatTorus.quot v) i = (((R v + EuclideanSpace.single 0 (1 / 2 : ℝ)).ofLp i : ℝ) : UnitAddCircle)
    rw [hR]
    fin_cases i <;> simp [flip, FlatTorus.quot, e, two_mul]

end Canon.KleinBottleTimesCircle
