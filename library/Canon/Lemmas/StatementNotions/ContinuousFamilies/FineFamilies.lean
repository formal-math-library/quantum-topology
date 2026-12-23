/-
Piecewise-linear families in the fine space of homeomorphisms.
-/
import Canon.Lemmas.StatementNotions.ContinuousFamilies.FineSpace
import Canon.Lemmas.StatementNotions.ContinuousFamilies.SemilinearFamilies
import Canon.Lemmas.StatementNotions.PLProducts.SimplexFibres

/-!
# Piecewise-linear families in the fine space of homeomorphisms

A piecewise-linear family of homeomorphisms over a compact semilinear set is continuous for the
finest topology for which the families over simplices are so.

## Main results

* `PLBlob.FineHomeoSpace.continuous_of_isPLFamily`: the continuity.
* `PLBlob.FineHomeoSpace.mem_families_of_push`: if a singular simplex moves only inside an attached
  cell, by a piecewise-linear family of maps of the cell, then it stays a piecewise-linear family.
-/

open PiecewiseLinear SingularSubdivision Set Topology

noncomputable section

namespace PLBlob

open PLProducts

namespace FineHomeoSpace

variable {k : ℕ} {X : Manifold (k + 1)} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {P : Set V} {f : P → FineHomeoSpace X}

/-- Piecewise-linear families over polytopes are continuous. -/
theorem continuous_of_isPolytope (hP : IsPolytope P)
    (hf : IsPLFamily fun p => ⇑(toHomeoSpace X (f p))) : Continuous f := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · exact continuous_of_discreteTopology
  obtain ⟨e⟩ := hP.nonempty_plHomeo hne (isPolytope_stdSimplex (Module.finrank ℝ (vectorSpan ℝ P)))
    ⟨_, single_mem_stdSimplex ℝ 0⟩ (finrank_vectorSpan_stdSimplex _).symm
  have h := hf.comp_param e.symm.isPL
  let σ : HomeoSpace.families X (Module.finrank ℝ (vectorSpan ℝ P)) :=
    ⟨⟨fun t => toHomeoSpace X (f (e.symm t)), HomeoSpace.continuous_iff.2 h.continuous_uncurry⟩, h⟩
  exact ((family σ).continuous.comp e.continuous).congr fun p => congrArg f (e.symm_apply_apply p)

/-- Piecewise-linear families over compact semilinear sets are continuous. -/
theorem continuous_of_isPLFamily (hc : IsCompact P) (hP : IsSemilinear P)
    (hf : IsPLFamily fun p => ⇑(toHomeoSpace X (f p))) : Continuous f := by
  obtain ⟨T, hT, hTP, rfl⟩ := exists_isPolytope_cover hc hP
  have := hT.to_subtype
  refine (locallyFinite_of_finite fun D : T => (Subtype.val ⁻¹' D.1 : Set (⋃₀ T))).continuous
    (iUnion_eq_univ_iff.2 fun p => ?_) (fun D => (hTP D D.2).isCompact.isClosed.preimage
      continuous_subtype_val) fun D => ?_
  · obtain ⟨D, hD, hp⟩ := p.2
    exact ⟨⟨D, hD⟩, hp⟩
  · have h := continuous_of_isPolytope (hTP D D.2)
      (hf.comp_param (isPL_inclusion (subset_sUnion_of_mem D.2)))
    exact continuousOn_iff_continuous_domRestrict.2
      (h.comp (f := fun p : (Subtype.val ⁻¹' D.1 : Set (⋃₀ T)) => (⟨p.1.1, p.2⟩ : D.1))
        (by fun_prop))

variable (X) in
/-- The piecewise-linear families over simplices, among the singular simplices. -/
def families (n : ℕ) : Set C(Splx n, FineHomeoSpace X) :=
  {σ | (toHomeoSpace X).comp σ ∈ HomeoSpace.families X n}

/-- A piecewise-linear family is moved only inside an attached cell, by a piecewise-linear family of
maps of the cell. Then the result is piecewise linear. -/
theorem mem_families_of_push {Q : Set (FineHomeoSpace X)} {d : ℕ} {χ : cube d → FineHomeoSpace X}
    (hχ : IsPLFamily fun u => ⇑(toHomeoSpace X (χ u)))
    (hbd : ∀ u, χ u ∈ Q ↔ ∃ i, u.1 i = 0 ∨ u.1 i = 1) {n : ℕ} {σ : C(Splx n, FineHomeoSpace X)}
    (hσ : σ ∈ families X n) (hσQ : range σ ⊆ Q ∪ range χ) {m : ℕ} (w : Fin (m + 1) → Splx n)
    {r : Splx m → cube d → cube d} (hr : IsPLFamily r) {τ : C(Splx m, FineHomeoSpace X)}
    (h1 : ∀ t, σ (affine w t) ∈ Q → τ t = σ (affine w t))
    (h2 : ∀ t u, χ u ∉ Q → σ (affine w t) = χ u → τ t = χ (r t u)) : τ ∈ families X m := by
  have hσ' : IsPLFamily fun t => ⇑(toHomeoSpace X (σ (affine w t))) :=
    IsPLFamily.comp_param (f := fun t => ⇑(toHomeoSpace X (σ t))) hσ (isPL_affine w)
  have hΔ := (isPolytope_stdSimplex m).isPolyhedron.isSemilinear
  have hcube := (isPolytope_cube d).isPolyhedron.isSemilinear
  let U := Fin (m + 1) → ℝ
  let W := Fin d → ℝ
  let E := Fin X.ambientDim → ℝ
  have hcS : IsCompact (stdSimplex ℝ (Fin (m + 1))) := isCompact_stdSimplex ℝ _
  have hcC : IsCompact (cube d) := isCompact_Icc
  -- the relations between parameters and points
  have hO : IsSemilinear {u : W | ∀ i, ¬ (u i = 0 ∨ u i = 1)} := .forall_finite fun i =>
    ((isSemilinear_eq (AffineMap.proj i) (.const ℝ W (0 : ℝ))).or
      (isSemilinear_eq (AffineMap.proj i) (.const ℝ W (1 : ℝ)))).not
  have hE := HomeoSpace.isSemilinear_eq hcS hΔ hσ' hcC hcube hχ
  have hσG := HomeoSpace.isSemilinear_graph hcS hΔ hσ'
  have hχG := HomeoSpace.isSemilinear_graph hcC hcube hχ
  have hr' := IsPL.isSemilinear_graph (hcS.prod hcC)
    ((hΔ.preimage (AffineMap.fst : U × W →ᵃ[ℝ] U)).and
      (hcube.preimage (AffineMap.snd : U × W →ᵃ[ℝ] W))) hr
  let t : ((U × E) × E) × W × W →ᵃ[ℝ] U := AffineMap.fst.comp (AffineMap.fst.comp AffineMap.fst)
  let x : ((U × E) × E) × W × W →ᵃ[ℝ] E := AffineMap.snd.comp (AffineMap.fst.comp AffineMap.fst)
  let y : ((U × E) × E) × W × W →ᵃ[ℝ] E := AffineMap.snd.comp AffineMap.fst
  let u : ((U × E) × E) × W × W →ᵃ[ℝ] W := AffineMap.fst.comp AffineMap.snd
  let v : ((U × E) × E) × W × W →ᵃ[ℝ] W := AffineMap.snd.comp AffineMap.snd
  have key1 := ((hE.preimage (t.prod u)).and ((hO.preimage u).and
    ((hr'.preimage ((t.prod u).prod v)).and (hχG.preimage ((v.prod x).prod y))))).exists_snd
  have key2 := ((hE.and (hO.preimage AffineMap.snd)).exists_snd.not.preimage
    (AffineMap.fst.comp AffineMap.fst : (U × E) × E →ᵃ[ℝ] U)).and hσG
  refine isPL_of_isSemilinear_graph ?_ (Eq.subst (Set.ext fun z => ?_) (key1.or key2))
  · have := HomeoSpace.continuous_iff.1 ((toHomeoSpace X).comp τ).continuous
    exact this.comp (f := fun z : (stdSimplex ℝ (Fin (m + 1)) ×ˢ X.carrier : Set (U × E)) =>
      ((⟨z.1.1, z.2.1⟩ : Splx m), (⟨z.1.2, z.2.2⟩ : X))) (by fun_prop)
  have hO' (a : cube d) : (∀ i, ¬ (a.1 i = 0 ∨ a.1 i = 1)) ↔ χ a ∉ Q := by
    rw [hbd, not_exists]
  obtain ⟨⟨p, q⟩, s⟩ := z
  have hval (hq : q ∈ X.carrier) {f g : FineHomeoSpace X} (h : f = g) :
      (toHomeoSpace X f ⟨q, hq⟩ : E) = toHomeoSpace X g ⟨q, hq⟩ := h ▸ rfl
  constructor
  · rintro (⟨⟨a, b⟩, ⟨hp, ha, hpa⟩, h, ⟨_, hb⟩, hb', hq, hs⟩ | ⟨hQ, hp, hq, hs⟩)
    · exact ⟨⟨hp, hq⟩, (hval hq ((h2 ⟨p, hp⟩ ⟨a, ha⟩ ((hO' ⟨a, ha⟩).1 h) hpa).trans
        (congrArg χ (Subtype.ext hb : _ = ⟨b, hb'⟩)))).trans hs⟩
    · refine ⟨⟨hp, hq⟩, (hval hq (h1 ⟨p, hp⟩ (by_contra fun h => ?_))).trans hs⟩
      obtain ⟨a, ha⟩ := (hσQ ⟨_, rfl⟩).resolve_left h
      exact hQ ⟨a.1, ⟨hp, a.2, ha.symm⟩, (hO' a).2 (ha ▸ h)⟩
  · rintro ⟨⟨hp, hq⟩, hs⟩
    by_cases h : σ (affine w ⟨p, hp⟩) ∈ Q
    · refine .inr ⟨?_, hp, hq, (hval hq (h1 _ h)).symm.trans hs⟩
      rintro ⟨a, ⟨_, ha, hpa⟩, ha'⟩
      exact (hO' ⟨a, ha⟩).1 ha' (Eq.subst (motive := (· ∈ Q)) hpa h)
    · obtain ⟨a, ha⟩ := (hσQ ⟨_, rfl⟩).resolve_left h
      exact .inl ⟨(a, r ⟨p, hp⟩ a), ⟨hp, a.2, ha.symm⟩, (hO' a).2 (ha ▸ h), ⟨⟨hp, a.2⟩, rfl⟩,
        Subtype.coe_prop _, hq, (hval hq (h2 _ a (ha ▸ h) ha.symm)).symm.trans hs⟩

end FineHomeoSpace

end PLBlob

end
