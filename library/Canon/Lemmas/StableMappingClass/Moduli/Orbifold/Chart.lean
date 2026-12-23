/-
An orbifold chart as a quotient map of an oriented manifold.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Basic.OrbifoldChart
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.RealCoordinates
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Transfer.Basic
import Canon.Lemmas.Duality.Orientation
import Canon.Lemmas.Duality.OrientationPush
import Mathlib.Algebra.Group.Action.Basic

/-!
# Orbifold charts as quotient maps

The domain of an orbifold chart is an oriented manifold of dimension `2d` on which the group of
the chart acts preserving the orientation, and the chart map is an open map onto its target whose
fibres are the orbits.  Compact subsets of the target have compact preimages.

## Main definitions

* `StableMappingClass.Moduli.OrbifoldChart.map`: the chart map on the domain.
* `StableMappingClass.Moduli.OrbifoldChart.coord`: the real coordinates on the domain.
* `StableMappingClass.Moduli.OrbifoldChart.orientation`: the complex orientation of the domain.

## Main results

* `StableMappingClass.Moduli.OrbifoldChart.isCompact_preimage`: compact preimages.
* `StableMappingClass.Moduli.OrbifoldChart.mapsOrientation_translate`: the group preserves the
  orientation.
-/

namespace Duality
end Duality

open AlgebraicTopology Set Topology Module Manifold Duality

universe u

noncomputable section

namespace StableMappingClass

variable {M M' : Type} [TopologicalSpace M] [TopologicalSpace M'] {n : ℕ}
  {π : M → EuclideanSpace ℝ (Fin n)} {π' : M' → EuclideanSpace ℝ (Fin n)}
  {e' : OpenPartialHomeomorph M' (EuclideanSpace ℝ (Fin n))} {f : C(M, M')}
  {A : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)} {z : singularChain M n} {x : M}

/-- **Maps which are orientation preserving affine maps in charts preserve the local orientation
classes.** -/
theorem IsOrientationCycleAt.singularChainPush_of_eventually_of_det_pos
    (hf : Function.Injective f) (hx' : f x ∈ e'.source) (he' : Set.EqOn e' π' e'.source)
    (hA : ∀ᶠ y in 𝓝 x, π' (f y) = A (π y)) (hdet : 0 < LinearMap.det A.linear)
    (hz : IsOrientationCycleAt π z x) :
    IsOrientationCycleAt π' (singularChainPush n f z) (f x) := by
  obtain ⟨a', ha', t₀, b, b', ht₀, h₀, hb', hdetb, hbb', hh⟩ :=
    IsOrientationCycleAt.exists_homologousRel_singularChainPush_of_eventually (hz := hz)
      hf hx' he' hA hdet.ne'
  refine ⟨e', a', ha', t₀, b', hx', he', ht₀, h₀, hb', ?_, hh⟩
  rw [show (b' : Fin n → EuclideanSpace ℝ (Fin n)) = A.linear ∘ b from funext hbb',
    Basis.det_comp]
  exact mul_pos hdet hdetb

end StableMappingClass

namespace StableMappingClass.Moduli

namespace OrbifoldChart

variable {d : ℕ} {X : Type u} [TopologicalSpace X] (c : OrbifoldChart d X)

instance : MulAction c.G c.source where
  smul γ v := ⟨c.act γ v, c.act_mem γ v v.2⟩
  one_smul v := Subtype.ext (by
    change c.act 1 (v : Fin d → ℂ) = v
    rw [map_one]
    rfl)
  mul_smul γ γ' v := Subtype.ext (by
    change c.act (γ * γ') (v : Fin d → ℂ) = c.act γ (c.act γ' v)
    rw [map_mul]
    rfl)

/-- The action on the domain is the linear action. -/
@[simp]
theorem coe_smul (γ : c.G) (v : c.source) : ((γ • v : c.source) : Fin d → ℂ) = c.act γ v :=
  rfl

instance : ContinuousConstSMul c.G c.source where
  continuous_const_smul γ :=
    ((c.act γ).continuous.comp continuous_subtype_val).subtype_mk _

/-- The chart map on the domain. -/
def map : C(c.source, X) :=
  ⟨fun v => c.toFun v, c.continuousOn.domRestrict⟩

/-- The fibres of the chart map are the orbits. -/
theorem map_eq_iff (v w : c.source) : c.map v = c.map w ↔ ∃ γ : c.G, γ • v = w :=
  (c.eq_iff v v.2 w w.2).trans
    (exists_congr fun γ => (Subtype.ext_iff (a1 := γ • v) (a2 := w)).symm)

/-- The chart map is invariant. -/
theorem map_smul (γ : c.G) (v : c.source) : c.map (γ • v) = c.map v :=
  ((c.map_eq_iff v _).2 ⟨γ, rfl⟩).symm

/-- The chart map is open. -/
theorem isOpenMap_map : IsOpenMap c.map := fun U hU => by
  have h : c.map '' U = c.toFun '' (Subtype.val '' U) := by rw [image_image]; rfl
  rw [h]
  exact c.isOpen_image _ (Subtype.coe_image_subset _ _)
    (c.isOpen_source.isOpenMap_subtype_val U hU)

/-- The image of the chart map is the target. -/
theorem range_map : range c.map = c.target :=
  (image_eq_range c.toFun c.source).symm

/-- **Compact subsets of the target have compact preimages.** -/
theorem isCompact_preimage [T2Space X] {K : Set X} (hK : IsCompact K) (hKc : K ⊆ c.target) :
    IsCompact (c.map ⁻¹' K) := by
  have hloc : LocallyCompactSpace c.source := c.isOpen_source.locallyCompactSpace
  choose C hC hCmem using fun v : c.source => exists_compact_mem_nhds v
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun v => c.map '' interior (C v))
    (fun v => c.isOpenMap_map _ isOpen_interior) fun x hx => by
      obtain ⟨v, rfl⟩ := c.range_map.symm.subset (hKc hx)
      exact mem_iUnion.2 ⟨v, mem_image_of_mem _ (mem_interior_iff_mem_nhds.2 (hCmem v))⟩
  have hcl : IsClosed (c.map ⁻¹' K) := hK.isClosed.preimage c.map.continuous
  refine IsCompact.of_isClosed_subset
    (isCompact_iUnion fun γ : c.G => s.finite_toSet.isCompact_biUnion
    fun v _ => (hC v).image (continuous_const_smul γ)) hcl fun w hw => ?_
  obtain ⟨v, hv, u, hu, huw⟩ := mem_iUnion₂.1 (hs hw)
  obtain ⟨γ, hγ⟩ := (c.map_eq_iff u w).1 huw
  exact mem_iUnion.2 ⟨γ, mem_biUnion hv ⟨u, interior_subset hu, hγ⟩⟩

/-- The real coordinates on the domain. -/
def coord : C(c.source, EuclideanSpace ℝ (Fin (2 * d))) :=
  ⟨fun v => realCoord d v, (realCoord d).continuous.comp continuous_subtype_val⟩

/-- The coordinates are an open embedding. -/
theorem isOpenEmbedding_coord : IsOpenEmbedding c.coord :=
  (realCoord d).toHomeomorph.isOpenEmbedding.comp c.isOpen_source.isOpenEmbedding_subtypeVal

/-- The **complex orientation** of the domain. -/
def orientation (z : singularChain c.source (2 * d)) (v : c.source) : Prop :=
  IsOrientationCycleAt c.coord z v

/-- The complex orientation is an orientation. -/
theorem isOrientation_orientation : IsOrientation c.orientation :=
  isOrientation_of_isLocalHomeomorph c.isOpenEmbedding_coord.isLocalHomeomorph

/-- **The group preserves the complex orientation.** -/
theorem mapsOrientation_translate (γ : c.G) :
    ∀ (z : singularChain c.source (2 * d)) (v : c.source), c.orientation z v →
      c.orientation (singularChainPush (2 * d) (translateMap c.G γ) z)
        (translateMap c.G γ v) := fun z v hz => by
  obtain ⟨e, hv, he⟩ :=
    exists_chart_of_isLocalHomeomorph c.isOpenEmbedding_coord.isLocalHomeomorph (γ • v)
  let A : EuclideanSpace ℝ (Fin (2 * d)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * d)) :=
    (realCoord d).toLinearEquiv.toLinearMap ∘ₗ
      (c.act γ).toLinearEquiv.toLinearMap.restrictScalars ℝ ∘ₗ
      (realCoord d).toLinearEquiv.symm.toLinearMap
  refine IsOrientationCycleAt.singularChainPush_of_eventually_of_det_pos (hz := hz)
    (MulAction.injective γ) hv he (A := A.toAffineMap) (Filter.Eventually.of_forall fun w => ?_)
    (det_realCoord_conj_pos (c.act γ))
  change realCoord d (c.act γ (w : Fin d → ℂ)) =
    realCoord d (c.act γ ((realCoord d).symm (realCoord d w)))
  rw [ContinuousLinearEquiv.symm_apply_apply]

end OrbifoldChart

end StableMappingClass.Moduli
