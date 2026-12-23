import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldDegree
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CubeChain
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.SphereAntipode

/-!
# The degree of the turn from a field to its turned opposite

For fields `v` and `w` independent off a closed set `C`, and a weight `ρ` equal to one near `C`,
turning `v` through the angle `π ρ` towards `w` is a homotopy without zeros off `C`. The degree of
the turn on a two-chain with boundary off `C` vanishes on the chains null away from `C`; on a
chain with boundary where `ρ = 0` it is the difference of the degrees of the turned field and `v`.

## Main definitions

* `Canon.FieldDegree.turnedField`
* `Canon.FieldDegree.IsTurn`, `Canon.FieldDegree.IsTurn.degree`

## Main results

* `Canon.FieldDegree.IsTurn.degree_eq_zero_of_isNullAway`
* `Canon.FieldDegree.IsTurn.fieldInvariant_sub_turned`
-/

noncomputable section

open Set Filter Topology
open scoped Real

namespace Canon.FieldDegree

/-- The field `v` turned towards `w` through the angle `π ρ`; it is `-v` where `ρ = 1`. -/
def turnedField (v w : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)))
    (ρ : (EuclideanSpace ℝ (Fin 3)) → ℝ) (x : (EuclideanSpace ℝ (Fin 3))) : (EuclideanSpace ℝ (Fin 3)) :=
  Real.cos (π * ρ x) • v x + Real.sin (π * ρ x) • w x

/-- Fields on a set, independent off a closed part of it near which the weight is one. -/
structure IsTurn (E C : Set (EuclideanSpace ℝ (Fin 3)))
    (v w : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) (ρ : (EuclideanSpace ℝ (Fin 3)) → ℝ) : Prop where
  continuousOn_left : ContinuousOn v E
  continuousOn_right : ContinuousOn w E
  continuousOn_weight : ContinuousOn ρ E
  ne_zero : ∀ x ∈ E, v x ≠ 0
  independent : ∀ x ∈ E, x ∉ C → LinearIndependent ℝ ![v x, w x]
  weight_eq_one : ∀ x ∈ C, ρ =ᶠ[𝓝 x] fun _ => 1

variable {E C : Set (EuclideanSpace ℝ (Fin 3))} {v w : (EuclideanSpace ℝ (Fin 3)) →
    (EuclideanSpace ℝ (Fin 3))} {ρ : (EuclideanSpace ℝ (Fin 3)) → ℝ}

namespace IsTurn

/-- The turn, as a map of the cylinder over the set. -/
def map (h : IsTurn E C v w ρ) : C(↥E × ℝ, (EuclideanSpace ℝ (Fin 3))) where
  toFun q := Real.cos (π * (q.2 * ρ q.1)) • v q.1 + Real.sin (π * (q.2 * ρ q.1)) • w q.1
  continuous_toFun := by
    have hv : Continuous fun x : E => v x := h.continuousOn_left.domRestrict
    have hw : Continuous fun x : E => w x := h.continuousOn_right.domRestrict
    have hρ : Continuous fun x : E => ρ x := h.continuousOn_weight.domRestrict
    exact ((Real.continuous_cos.comp (continuous_const.mul
      (continuous_snd.mul (hρ.comp continuous_fst)))).smul (hv.comp continuous_fst)).add
      ((Real.continuous_sin.comp (continuous_const.mul
      (continuous_snd.mul (hρ.comp continuous_fst)))).smul (hw.comp continuous_fst))

variable (h : IsTurn E C v w ρ)
include h

theorem map_zero_right (x : E) : h.map (x, 0) = v x := by simp [map]

theorem map_one_right (x : E) : h.map (x, 1) = turnedField v w ρ x := by
  simp [map, turnedField]

theorem map_ne_zero {q : ↥E × ℝ} (hq : (q.1 : (EuclideanSpace ℝ (Fin 3))) ∉ C) : h.map q ≠ 0 := fun
    h0 => by
  obtain ⟨hc, hs⟩ := LinearIndependent.pair_iff.1 (h.independent _ q.1.2 hq) _ _ h0
  have := Real.sin_sq_add_cos_sq (π * (q.2 * ρ q.1))
  rw [hs, hc] at this
  norm_num at this

theorem turnedField_ne_zero {x : (EuclideanSpace ℝ (Fin 3))} (hx : x ∈ E) : turnedField v w ρ x ≠ 0
    := by
  by_cases hC : x ∈ C
  · simp [turnedField, (h.weight_eq_one x hC).self_of_nhds, h.ne_zero x hx]
  · rw [← h.map_one_right ⟨x, hx⟩]
    exact h.map_ne_zero hC

theorem continuousOn_turnedField : ContinuousOn (turnedField v w ρ) E :=
  ((Real.continuous_cos.comp_continuousOn (continuousOn_const.mul h.continuousOn_weight)).smul
    h.continuousOn_left).add
    ((Real.continuous_sin.comp_continuousOn (continuousOn_const.mul h.continuousOn_weight)).smul
      h.continuousOn_right)

theorem map_mapsTo : MapsTo h.map ((((↑) : E → (EuclideanSpace ℝ (Fin 3))) ⁻¹' C)ᶜ ×ˢ univ) {0}ᶜ :=
  fun _ hq => h.map_ne_zero hq.1

/-- The prism of a chain with boundary off `C` is taken to a cycle away from the origin. -/
theorem isCycleAway_pushChain_prismChain {S : singularChains E 2}
    (hS : IsCycleAway (((↑) : E → (EuclideanSpace ℝ (Fin 3))) ⁻¹' C) S) :
    IsCycleAway {0} (pushChain h.map 3 (prismChain E 1 2 S)) := by
  rw [isCycleAway_succ, ← pushChain_singularBoundary, singularBoundary_prismChain, map_sub,
    map_sub, ← pushChain_comp, ← pushChain_comp]
  refine sub_mem (sub_mem (pushChain_mem _ (fun x => ?_) S) (pushChain_mem _ (fun x => ?_) S))
    (pushChain_mem_chainsWithin h.map h.map_mapsTo
      (prismChain_mem_chainsWithin 1 (isCycleAway_succ.1 hS)))
  · show h.map (x, 1) ≠ 0
    rw [h.map_one_right]
    exact h.turnedField_ne_zero x.2
  · show h.map (x, 0) ≠ 0
    rw [h.map_zero_right]
    exact h.ne_zero x x.2

/-- The degree of the turn on a two-chain. -/
def degree (S : singularChains E 2) : ℤ :=
  chainDegree 0 (pushChain h.map 3 (prismChain E 1 2 S))

theorem degree_add {S S' : singularChains E 2} (hS : IsCycleAway
    (((↑) : E → (EuclideanSpace ℝ (Fin 3))) ⁻¹' C) S)
    (hS' : IsCycleAway (((↑) : E → (EuclideanSpace ℝ (Fin 3))) ⁻¹' C) S') :
    h.degree (S + S') = h.degree S + h.degree S' := by
  rw [degree, degree, degree, map_add, map_add, chainDegree, chainDegree, chainDegree,
    degreeAt_add (h.isCycleAway_pushChain_prismChain hS) (h.isCycleAway_pushChain_prismChain hS'),
    mul_add]

theorem degree_zsmul {S : singularChains E 2} (hS : IsCycleAway
    (((↑) : E → (EuclideanSpace ℝ (Fin 3))) ⁻¹' C) S)
    (k : ℤ) : h.degree (k • S) = k * h.degree S := by
  rw [degree, degree, map_zsmul, map_zsmul, chainDegree, chainDegree,
    degreeAt_zsmul (h.isCycleAway_pushChain_prismChain hS), mul_left_comm]

/-- The turn has degree zero on the chains null away from `C`. -/
theorem degree_eq_zero_of_isNullAway {S : singularChains E 2}
    (hS : IsNullAway (((↑) : E → (EuclideanSpace ℝ (Fin 3))) ⁻¹' C) S) : h.degree S = 0 := by
  obtain ⟨a, ha⟩ := hS
  rw [degree, chainDegree, degreeAt_eq_zero_of_isNullAway, mul_zero]
  refine ⟨-pushChain h.map 4 (prismChain E 1 3 a), ?_⟩
  rw [map_neg, ← pushChain_singularBoundary, sub_neg_eq_add, singularBoundary_prismChain, map_sub,
    map_sub, ← pushChain_comp, ← pushChain_comp]
  rw [add_sub_left_comm, ← map_sub, ← map_sub]
  refine add_mem (sub_mem (pushChain_mem _ (fun x => ?_) a) (pushChain_mem _ (fun x => ?_) a))
    (pushChain_mem_chainsWithin h.map h.map_mapsTo (prismChain_mem_chainsWithin 1 ha))
  · show h.map (x, 1) ≠ 0
    rw [h.map_one_right]
    exact h.turnedField_ne_zero x.2
  · show h.map (x, 0) ≠ 0
    rw [h.map_zero_right]
    exact h.ne_zero x x.2

/-- The image of the prism over a cycle where the weight is zero bounds a chain of degree zero. -/
theorem exists_boundary_eq_prism_of_weight_zero {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hρK : ∀ x ∈ K, ρ x = 0)
    (hKC : Disjoint K C) {b : singularChains E 1}
    (hb : b ∈ chainsWithin (((↑) : E → (EuclideanSpace ℝ (Fin 3))) ⁻¹' K) 1)
        (hb0 : singularBoundary E 0 b = 0) :
    ∃ r, singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 r = pushChain h.map 2 (prismChain E 1 1 b) ∧
      IsCycleAway {0} r ∧ degreeAt 0 r = 0 := by
  set K' : Set E := ((↑) : E → (EuclideanSpace ℝ (Fin 3))) ⁻¹' K
  obtain ⟨y, rfl⟩ := exists_pushChain_eq hb
  have hy0 : singularBoundary K' 0 y = 0 := pushChain_subtypeInclusion_injective _ (by
    rw [pushChain_singularBoundary, hb0, map_zero])
  -- the prism over the cycle collapses onto it
  set p : C(↥K' × ℝ, ↥K') := ⟨Prod.fst, continuous_fst⟩
  have hq : singularBoundary K' 1 (pushChain p 2 (prismChain K' 1 1 y)) = 0 := by
    rw [← pushChain_singularBoundary, singularBoundary_prismChain, hy0, map_zero, sub_zero,
      map_sub, ← pushChain_comp, ← pushChain_comp]
    exact sub_self _
  let fv : C(↥K', (EuclideanSpace ℝ (Fin 3))) :=
    ⟨fun x => v (x : E), h.continuousOn_left.domRestrict.comp continuous_subtype_val⟩
  let fw : C(↥K', (EuclideanSpace ℝ (Fin 3))) :=
    ⟨fun x => w (x : E), h.continuousOn_right.domRestrict.comp continuous_subtype_val⟩
  obtain ⟨r, hr⟩ := exists_boundary_eq_of_cycle
    (z := pushChain fv 2 (pushChain p 2 (prismChain K' 1 1 y)))
    (by rw [← pushChain_singularBoundary, hq, map_zero])
  refine ⟨r, ?_, isCycleAway_succ.2 ?_, degreeAt_eq_zero_of_linearIndependent (m := 1) ⟨1, rfl⟩
    fv fw (fun x => h.independent _ (x : E).2 (hKC.notMem_of_mem_left x.2)) hq hr⟩
  · rw [hr, ← pushChain_prismChain, ← pushChain_comp, ← pushChain_comp]
    refine congrArg (fun f => pushChain f 2 (prismChain K' 1 1 y)) (ContinuousMap.ext fun x => ?_)
    show v (x.1 : E) = h.map ((x.1 : E), x.2)
    simp [map, hρK _ x.1.2]
  · rw [hr]
    exact pushChain_mem fv (B := ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))))
        (fun x => h.ne_zero _ (x : E).2) _

/-- On a chain with boundary where the weight is zero, the degree of the turn is the difference of
the degrees of the turned field and the field. -/
theorem sphereDegree_fieldPush_sub_turned {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hρK : ∀ x ∈ K, ρ x = 0)
    (hKC : Disjoint K C) {S : singularChains E 2}
    (hSK : pushChain (subtypeInclusion E) 1 (singularBoundary E 1 S) ∈ chainsWithin K 1) :
    sphereDegree (fieldPush v 2 (pushChain (subtypeInclusion E) 2 S) -
        fieldPush (turnedField v w ρ) 2 (pushChain (subtypeInclusion E) 2 S)) = -h.degree S := by
  set K' : Set E := ((↑) : E → (EuclideanSpace ℝ (Fin 3))) ⁻¹' K
  have hb : singularBoundary E 1 S ∈ chainsWithin K' 1 := by
    have := chainRestriction_mem_preimage (U := E) hSK
    rwa [chainRestriction_pushChain] at this
  have hsub : K' ⊆ (((↑) : E → (EuclideanSpace ℝ (Fin 3))) ⁻¹' C)ᶜ := fun x hx =>
      hKC.notMem_of_mem_left (a := (x : (EuclideanSpace ℝ (Fin 3)))) hx
  have hS : IsCycleAway (((↑) : E → (EuclideanSpace ℝ (Fin 3))) ⁻¹' C) S :=
    (isCycleAway_succ (z := S)).2 (chainsWithin_mono hsub hb)
  obtain ⟨r, hr, hcr, hr0⟩ := h.exists_boundary_eq_prism_of_weight_zero hρK hKC hb
    (singularBoundary_boundary S)
  set c := pushChain h.map 3 (prismChain E 1 2 S) + r
  have hcd : degreeAt 0 c = degreeAt 0 (pushChain h.map 3 (prismChain E 1 2 S)) := by
    rw [degreeAt_add (h.isCycleAway_pushChain_prismChain hS) hcr, hr0, add_zero]
  have hc : singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 c = fieldPush (turnedField v w ρ) 2
      (pushChain (subtypeInclusion E) 2 S) -
      fieldPush v 2 (pushChain (subtypeInclusion E) 2 S) := by
    rw [fieldPush_eq_pushChain h.continuousOn_turnedField,
      fieldPush_eq_pushChain h.continuousOn_left, map_add, hr, ← pushChain_singularBoundary,
      singularBoundary_prismChain, map_sub, map_sub, ← pushChain_comp, ← pushChain_comp,
      sub_add_cancel]
    congr 1
    · exact congrArg (fun f => pushChain f 2 S) (ContinuousMap.ext h.map_one_right)
    · exact congrArg (fun f => pushChain f 2 S) (ContinuousMap.ext h.map_zero_right)
  have hS2 := pushChain_mem (subtypeInclusion E) (B := E) (fun x => x.2) S
  rw [sphereDegree_eq (c := -c) (sub_mem
      (fieldPush_mem h.continuousOn_left (fun x hx => h.ne_zero x hx) hS2)
      (fieldPush_mem h.continuousOn_turnedField (fun x hx => h.turnedField_ne_zero hx) hS2))
      (by rw [map_neg, hc, neg_sub]),
    chainDegree, degree, chainDegree, ← hcd, ← mul_neg]
  congr 1
  have := degreeAt_zsmul (isCycleAway_succ.2 (by
    rw [hc]
    exact sub_mem (fieldPush_mem h.continuousOn_turnedField (fun x hx => h.turnedField_ne_zero hx)
      hS2) (fieldPush_mem h.continuousOn_left (fun x hx => h.ne_zero x hx) hS2)) :
      IsCycleAway {0} c) (-1)
  simpa using this

/-- For a chain with boundary where the weight is zero the invariants of the field and of the
turned field, without a chain of indices, differ by minus the degree of the turn. -/
theorem fieldInvariant_sub_turned {K : Set (EuclideanSpace ℝ (Fin 3))} (hρK : ∀ x ∈ K, ρ x = 0)
    (hKC : Disjoint K C)
    {S cb : singularChains (EuclideanSpace ℝ (Fin 3)) 2} (hS : S ∈ chainsWithin E 2)
    (hSK : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S ∈ chainsWithin K 1)
    (hcb : cb ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
    (hb : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 cb = fieldPush v 1
        (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S)) :
    fieldInvariant v S cb 0 - fieldInvariant (turnedField v w ρ) S cb 0 =
      -h.degree (chainRestriction E 2 S) := by
  have hmain := h.sphereDegree_fieldPush_sub_turned hρK hKC (S := chainRestriction E 2 S)
    (by rw [pushChain_singularBoundary, pushChain_chainRestriction hS]; exact hSK)
  rw [pushChain_chainRestriction hS] at hmain
  have hbt : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 cb =
      fieldPush (turnedField v w ρ) 1 (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S) :=
    hb.trans (fieldPush_congr (fun x hx => by simp [turnedField, hρK x hx]) hSK)
  have hv := fieldPush_mem h.continuousOn_left (B := ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))))
    (fun x hx => h.ne_zero x hx) hS
  have ht := fieldPush_mem h.continuousOn_turnedField (B := ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))))
    (fun x hx => h.turnedField_ne_zero hx) hS
  have hdv := singularBoundary_fieldPush h.continuousOn_left hS
  have hdt := singularBoundary_fieldPush h.continuousOn_turnedField hS
  have hadd := sphereDegree_add (sub_mem ht hcb) (by rw [map_sub, hdt, hbt, sub_self])
    (sub_mem hv ht) (by rw [map_sub, hdv, hdt, ← hb, ← hbt, sub_self])
  rw [add_comm, sub_add_sub_cancel] at hadd
  simp only [fieldInvariant, map_zero, sub_zero]
  linarith

end IsTurn

end Canon.FieldDegree

end
