/-
Representations by Hilbert spaces with a cyclic vector are fixed by the state of that vector.
-/
import Canon.Lemmas.PlanarAlgebra.Annular.StarRep.Corner
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Uniqueness from the state of a cyclic vector

Two families of vectors with dense spans and equal inner products differ by one unitary. So two
representations by Hilbert spaces, each irreducible and with a nonzero vector at the same object,
are unitarily isomorphic when the two vectors give the same state on the maps at that object.

## Main results

* `StarFamily.exists_linearIsometryEquiv_of_inner_eq`: unitary from equal inner products.
* `StarFamily.exists_intertwiner_of_state_eq`: intertwining unitaries from equal states.
-/

open scoped InnerProductSpace
open Submodule

namespace StarFamily

/-- Two families of vectors with dense spans and the same inner products are carried to each
other by a unitary. -/
theorem exists_linearIsometryEquiv_of_inner_eq {J E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {v : J → E} {w : J → F}
    (hv : (span ℂ (Set.range v)).topologicalClosure = ⊤)
    (hw : (span ℂ (Set.range w)).topologicalClosure = ⊤)
    (h : ∀ i j, ⟪v i, v j⟫_ℂ = ⟪w i, w j⟫_ℂ) : ∃ U : E ≃ₗᵢ[ℂ] F, ∀ j, U (v j) = w j := by
  have hdv : DenseRange (Finsupp.linearCombination ℂ v) := by
    rw [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination]
    exact dense_iff_topologicalClosure_eq_top.2 hv
  have hdw : DenseRange (Finsupp.linearCombination ℂ w) := by
    rw [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination]
    exact dense_iff_topologicalClosure_eq_top.2 hw
  have hn : ∀ l, ‖Finsupp.linearCombination ℂ w l‖ = ‖Finsupp.linearCombination ℂ v l‖ := by
    intro l
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ)]
    simp_rw [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, h]
  refine ⟨(LinearEquiv.refl ℂ (J →₀ ℂ)).extendOfIsometry (Finsupp.linearCombination ℂ v)
    (Finsupp.linearCombination ℂ w) hdv hdw hn, fun j => ?_⟩
  simpa using LinearEquiv.extendOfIsometry_eq (LinearEquiv.refl ℂ (J →₀ ℂ))
    (Finsupp.linearCombination ℂ v) (Finsupp.linearCombination ℂ w) hdv hdw hn
    (Finsupp.single j 1)

variable {ι : Type*} {H : ι → ι → Type*} {V W : ι → Type*}
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℂ (W x)]
  {act : ∀ x y, H x y → V x →L[ℂ] V y} {act' : ∀ x y, H x y → W x →L[ℂ] W y}

/-- The span of the images of a nonzero vector under all maps to one object is dense when the
representation is irreducible. -/
theorem span_range_act_topologicalClosure_eq_top (comp : ∀ {x y z}, H y z → H x y → H x z)
    (hcomp : ∀ {x y z} (g : H y z) (f : H x y) v,
      act _ _ (comp g f) v = act _ _ g (act _ _ f v))
    (one : ∀ x, H x x) (hone : ∀ x v, act _ _ (one x) v = v) (hirr : ClosedIrreducible act)
    {x : ι} {v : V x} (hv : v ≠ 0) (y : ι) :
    (span ℂ (Set.range fun f : H x y => act x y f v)).topologicalClosure = ⊤ := by
  have hU : (ℂ ∙ v) ≠ ⊥ := by simpa using hv
  refine top_le_iff.1 ((orbit_topologicalClosure_eq_top @comp @hcomp one hone hirr hU y).ge.trans
    (topologicalClosure_mono ?_))
  refine iSup_le fun f => ?_
  rw [LinearMap.map_span, Set.image_singleton, span_singleton_le_iff_mem]
  exact subset_span ⟨f, rfl⟩

/-- Two irreducible representations by Hilbert spaces, with vectors at the same object of which
one is nonzero and which give the same state on the maps at that object, are isomorphic by
intertwining unitaries that carry the one vector to the other. -/
theorem exists_intertwiner_of_state_eq [∀ x, CompleteSpace (V x)] [∀ x, CompleteSpace (W x)]
    (comp : ∀ {x y z}, H y z → H x y → H x z)
    (hcomp : ∀ {x y z} (g : H y z) (f : H x y) v,
      act _ _ (comp g f) v = act _ _ g (act _ _ f v))
    (hcomp' : ∀ {x y z} (g : H y z) (f : H x y) v,
      act' _ _ (comp g f) v = act' _ _ g (act' _ _ f v))
    (one : ∀ x, H x x) (hone : ∀ x v, act _ _ (one x) v = v)
    (hone' : ∀ x v, act' _ _ (one x) v = v)
    (adj : ∀ {x y}, H x y → H y x)
    (hadj : ∀ {x y} (f : H x y) v w, ⟪act _ _ f v, w⟫_ℂ = ⟪v, act _ _ (adj f) w⟫_ℂ)
    (hadj' : ∀ {x y} (f : H x y) v w, ⟪act' _ _ f v, w⟫_ℂ = ⟪v, act' _ _ (adj f) w⟫_ℂ)
    (hirr : ClosedIrreducible act) (hirr' : ClosedIrreducible act')
    {x : ι} {v : V x} (hv : v ≠ 0) {w : W x}
    (hstate : ∀ f : H x x, ⟪v, act x x f v⟫_ℂ = ⟪w, act' x x f w⟫_ℂ) :
    ∃ U : ∀ y, V y ≃ₗᵢ[ℂ] W y,
      (∀ y z (f : H y z) (u : V y), U z (act y z f u) = act' y z f (U y u)) ∧ U x v = w := by
  have hw : w ≠ 0 := by
    intro h
    have := hstate (one x)
    rw [hone, hone', h, inner_zero_left] at this
    exact hv (inner_self_eq_zero.1 this)
  have hd := span_range_act_topologicalClosure_eq_top @comp @hcomp one hone hirr hv
  have hd' := span_range_act_topologicalClosure_eq_top @comp @hcomp' one hone' hirr' hw
  choose U hU using fun y => exists_linearIsometryEquiv_of_inner_eq (hd y) (hd' y) fun f g => by
    rw [hadj, hadj', ← hcomp, ← hcomp', hstate]
  refine ⟨U, fun y z g => ?_, ?_⟩
  · have he : (U z).toContinuousLinearEquiv.toContinuousLinearMap.comp (act y z g)
        = (act' y z g).comp (U y).toContinuousLinearEquiv.toContinuousLinearMap := by
      refine ContinuousLinearMap.ext_on (dense_iff_topologicalClosure_eq_top.2 (hd y)) ?_
      rintro _ ⟨f, rfl⟩
      change U z (act y z g (act x y f v)) = act' y z g (U y (act x y f v))
      rw [← hcomp, hU, hU, hcomp']
    exact fun u => congr($he u)
  · have := hU x (one x)
    rwa [hone, hone'] at this

end StarFamily
