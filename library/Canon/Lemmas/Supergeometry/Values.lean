import Canon.Lemmas.Supergeometry.Calculus

/-!
# Values of functions on supermanifolds

## Main definitions

* `Supermanifold.evalAt M y`: the value at the point `y` of the functions on an open set.

## Main results

* `Supermanifold.exists_isUnit_restrict`: a function is invertible near the points where its value
  is not zero.
* `Supermanifold.evalAt_pullback`: morphisms preserve values.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

variable {M T : Supermanifold.{u}} {U V : Opens M.space}

/-- The value of functions on an open set at one of its points. -/
def evalAt (M : Supermanifold.{u}) {U : Opens M.space} (y : U) : M.functions U →ₐ[ℝ] ℝ :=
  ExteriorAlgebra.algebraMapInv.comp (M.chartEval y.1 (M.mem_chartDomain y.1) y.2)

theorem evalAt_restrict (h : V ≤ U) (y : V) (a : M.functions U) :
    M.evalAt y (M.restrict h a) = M.evalAt ⟨y.1, h y.2⟩ a :=
  congrArg ExteriorAlgebra.algebraMapInv (M.chartEval_restrict _ _ _ _ _)

/-- A function is invertible near the points where its value is not zero. -/
theorem exists_isUnit_restrict (b : M.functions V) (y : V) (hb : M.evalAt y b ≠ 0) :
    ∃ (U : Opens M.space) (hU : U ≤ V), y.1 ∈ U ∧ IsUnit (M.restrict hU b) := by
  obtain ⟨q, hq⟩ := y
  let g := M.chartTriv q _ (M.chartCoords_le q V)
    (M.restrict (M.chartPreimage_chartCoords_le q V) b)
  have hc : Continuous fun z => ExteriorAlgebra.algebraMapInv (g.1 z) := by
    have e : (fun z => ExteriorAlgebra.algebraMapInv (g.1 z)) = fun z =>
        ∑ s, (grassmannBasis M.oddDim).repr (g.1 z) s *
          ExteriorAlgebra.algebraMapInv (grassmannBasis M.oddDim s) := by
      funext z
      conv_lhs => rw [← (grassmannBasis M.oddDim).sum_repr (g.1 z)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun s _ => (map_smul _ _ _).trans (smul_eq_mul _ _)
    rw [e]
    exact continuous_finsetSum _ fun s _ => (g.2 s).continuous.mul continuous_const
  let V' : Opens (EuclideanSpace ℝ (Fin M.evenDim)) :=
    ⟨Subtype.val '' {z | ExteriorAlgebra.algebraMapInv (g.1 z) ≠ 0},
      (M.chartCoords q V).2.isOpenMap_subtype_val _ (isOpen_ne_fun hc continuous_const)⟩
  have hV' : V' ≤ M.chartCoords q V := by rintro _ ⟨z, -, rfl⟩; exact z.2
  refine ⟨chartPreimage (M.chartMap q) V', (chartPreimage_mono (M.chartMap q) hV').trans
    (M.chartPreimage_chartCoords_le q V), ⟨⟨q, M.mem_chartDomain q⟩, ⟨_, hb, rfl⟩, rfl⟩, ?_⟩
  rw [← M.restrict_restrict (chartPreimage_mono (M.chartMap q) hV')]
  let T' := M.chartTriv q V' (hV'.trans (M.chartCoords_le q V))
  have h : IsUnit (T' (M.restrict (chartPreimage_mono (M.chartMap q) hV')
      (M.restrict (M.chartPreimage_chartCoords_le q V) b))) := by
    refine isUnit_of_body_ne_zero _ fun z => ?_
    rw [M.chartTriv_restrict q V' _ hV' (M.chartCoords_le q V)]
    obtain ⟨z', hz', e⟩ := z.2
    rw [show (⟨z.1, hV' z.2⟩ : M.chartCoords q V) = z' from Subtype.ext e.symm]
    exact hz'
  simpa using h.map T'.symm

theorem evalAt_ne_zero {a : M.functions U} (ha : IsUnit a) (y : U) : M.evalAt y a ≠ 0 :=
  (ha.map (M.evalAt y)).ne_zero

/-- Morphisms preserve the values of functions. -/
theorem evalAt_pullback (f : Hom T M) (a : M.functions U)
    (t : Opens.comap f.toContinuousMap U) :
    T.evalAt t (f.pullback U a) = M.evalAt ⟨f.toContinuousMap t.1, t.2⟩ a := by
  by_contra h
  obtain ⟨V, hV, hx, hu⟩ := exists_isUnit_restrict
    (a - algebraMap ℝ _ (T.evalAt t (f.pullback U a))) ⟨f.toContinuousMap t.1, t.2⟩ (by
      rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply]
      exact sub_ne_zero.2 (Ne.symm h))
  refine evalAt_ne_zero (hu.map (f.pullback V).toAlgHom)
    (⟨t.1, hx⟩ : Opens.comap f.toContinuousMap V) ?_
  rw [f.pullback_restrict, evalAt_restrict, map_sub, map_sub,
    show f.pullback U (algebraMap ℝ _ _) = _ from (f.pullback U).toAlgHom.commutes _,
    AlgHom.commutes, Algebra.algebraMap_self_apply]
  exact sub_self _

/-- The value of a function depends continuously on the point. -/
theorem continuous_evalAt (a : M.functions U) : Continuous fun y : U => M.evalAt y a := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  let g := M.chartTriv q.1 _ (M.chartCoords_le q.1 U)
    (M.restrict (M.chartPreimage_chartCoords_le q.1 U) a)
  have hg : Continuous fun z => ExteriorAlgebra.algebraMapInv (g.1 z) := by
    have e : (fun z => ExteriorAlgebra.algebraMapInv (g.1 z)) = fun z =>
        ∑ s, (grassmannBasis M.oddDim).repr (g.1 z) s *
          ExteriorAlgebra.algebraMapInv (grassmannBasis M.oddDim s) := funext fun z => by
      conv_lhs => rw [← (grassmannBasis M.oddDim).sum_repr (g.1 z)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun s _ => (map_smul _ _ _).trans (smul_eq_mul _ _)
    rw [e]
    exact continuous_finsetSum _ fun s _ => (g.2 s).continuous.mul continuous_const
  have hD : IsOpen {y : U | y.1 ∈ M.chartDomain q.1} :=
    (M.chartDomain q.1).2.preimage continuous_subtype_val
  have hc : ContinuousOn (fun y : U => M.evalAt y a) {y : U | y.1 ∈ M.chartDomain q.1} := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hg.comp (?_ : Continuous fun z : {y : U | y.1 ∈ M.chartDomain q.1} =>
      M.chartPoint q.1 z.2 z.1.2)).congr fun z => M.algebraMapInv_chartEval a q.1 z.2 z.1.2
    exact (continuous_subtype_val.comp ((M.chartMap q.1).continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).subtype_mk _
  exact hc.continuousAt (hD.mem_nhds (M.mem_chartDomain q.1))

end Supermanifold

end
