/-
Periods over the simplices of a triangulation of class `C¹`.
-/
import Canon.EulerStructure.Canonical
import Canon.Lemmas.Manifold.DeRhamPeriods.ClassPeriods
import Canon.Lemmas.Manifold.DeRhamPeriods.Flattening
import Canon.Triangulation.FundamentalClass

/-!
# Periods over the simplices of a triangulation of class `C¹`

A triangulation of class `C¹` is of that class on each closed simplex only; the flattenings of its
simplices extend to open sets.  Hence on a relative cycle of simplicial chains the class with the
periods of a closed form has the value given by the integrals of the form over the simplices, with
derivatives within them.  These integrals satisfy Stokes' formula and vanish on the simplices in
the subset when the form integrates to zero there.

## Main results

* `Manifold.DeRhamPeriods.isClassWithinSimplex_toSingular`
* `Manifold.DeRhamPeriods.HasPeriods.evalChain_toSSet`: the values on simplicial relative cycles.
* `Manifold.DeRhamPeriods.integral_extDeriv_eq_sum_face`: Stokes' formula for a simplex.
* `Manifold.DeRhamPeriods.integral_simplex_eq_zero`
-/

open Set Finsupp SingularSubdivision AlgebraicTopology AbstractSimplicialComplex MeasureTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Manifold.DeRhamPeriods

open LocalCohomology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : TriangulationB M} {q : ℕ}

/-- A simplex of a triangulation of class `C¹` is of that class on the closed standard simplex. -/
theorem isClassWithinSimplex_toSingular (hT : T.IsOfClass I 1) (s : T.Simplex q) :
    IsClassWithinSimplex I 1 s.toSingular := by
  obtain ⟨g, hg, hgc, -⟩ := hT.2 s.1 s.2.1
  have hmem : ∀ t : Splx q, (stdSimplex.map s.vertex t : Fin T.numVertices → ℝ) ∈ closedFace s.1 :=
    map_mem_closedFace _ (Finset.orderEmbOfFin_mem _ _)
  let L : (Fin (q + 1) → ℝ) →L[ℝ] Fin T.numVertices → ℝ :=
    LinearMap.toContinuousLinearMap (FunOnFinite.linearMap ℝ ℝ s.vertex)
  exact ⟨g ∘ L, hgc.comp L.contDiff.contMDiff.contMDiffOn fun t ht => hmem ⟨t, ht⟩,
    fun t => hg ⟨_, T.complex.map_mem_realization s.vertex s.2.1 (Finset.orderEmbOfFin_mem _ _) t⟩
      (hmem t)⟩

omit [IsManifold I ∞ M] in
/-- The integral of a form over the flattening of a family of simplices of class `C¹` on the
closed simplex, each read by a map agreeing with it on the affine simplex. -/
theorem formIntegral_flattenChain_mapDomain {ι : Type*} {σ : ι → C(Splx q, M)}
    (hσ : ∀ i, IsClassWithinSimplex I 1 (σ i)) {f : ι → (Fin q → ℝ) → M}
    (hf : ∀ i x (hx : x ∈ affineSimplex q), f i x = σ i (affineSimplex.toStdSimplex ⟨x, hx⟩))
    (η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) (a : ι →₀ ℤ) :
    formIntegral I η (flattenChain M q (mapDomain σ a)) =
      a.sum fun i m => (m : ℝ) * ∫ x in affineSimplex q, η (f i x) fun j =>
        mfderivWithin 𝓘(ℝ, Fin q → ℝ) I (f i) (affineSimplex q) x (Pi.single j (1 : ℝ)) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [mapDomain_add, map_add, map_add, ha, hb,
      sum_add_index' (fun _ => by simp) fun _ _ _ => by push_cast; ring]
  | single i m =>
    rw [mapDomain_single, flattenChain_single, ← smul_single_one (σ i |>.comp (flatten q)) m,
      map_smul, integral_flatten one_ne_zero (hσ i) (hf i) η, sum_single_index (by simp),
      zsmul_eq_mul]

omit [IsManifold I ∞ M] in
/-- The faces of a simplex of a triangulation as singular simplices. -/
theorem toSingular_comp_face (s : T.Simplex (q + 1)) (i : Fin (q + 2)) :
    s.toSingular.comp (SingularSubdivision.face q i) = (s.face i).toSingular := by
  have h := congrArg (simplexEquiv (TopCat.of M) q) (s.toSSet_δ i)
  rwa [simplexEquiv_δ, TriangulationB.Simplex.toSSet, TriangulationB.Simplex.toSSet,
    show simplexEquiv (TopCat.of M) (q + 1) = TopCat.toSSetObjEquiv _ _ from rfl,
    show simplexEquiv (TopCat.of M) q = TopCat.toSSetObjEquiv _ _ from rfl,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h

/-- A form which integrates to zero over the chains in `R` integrates to zero over the simplices
of a triangulation of class `C¹` in `R`. -/
theorem integral_simplex_eq_zero {R : Set M} (hT : T.IsOfClass I 1)
    {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hR : ∀ r ∈ chainsIn R q, formIntegral I η r = 0) {s : T.Simplex q} (hs : T.simplex s.1 ⊆ R)
    {f : (Fin q → ℝ) → M}
    (hf : ∀ x (hx : x ∈ affineSimplex q),
      f x = s.toSingular (affineSimplex.toStdSimplex ⟨x, hx⟩)) :
    (∫ x in affineSimplex q, η (f x) fun j =>
      mfderivWithin 𝓘(ℝ, Fin q → ℝ) I f (affineSimplex q) x (Pi.single j (1 : ℝ))) = 0 := by
  rw [← integral_flatten one_ne_zero (isClassWithinSimplex_toSingular hT s) hf η]
  refine hR _ (single_mem_chainsIn ?_ 1)
  rintro _ ⟨t, rfl⟩
  exact hs ⟨_, map_mem_closedFace _ (Finset.orderEmbOfFin_mem _ _) _, rfl⟩

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]

/-- **Stokes' formula on a simplex of a triangulation of class `C¹`.** -/
theorem integral_extDeriv_eq_sum_face (hT : T.IsOfClass I 1)
    {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (hη : IsSmoothForm I η)
    (s : T.Simplex (q + 1)) {g : (Fin (q + 1) → ℝ) → M}
    (hg : ∀ x (hx : x ∈ affineSimplex (q + 1)),
      g x = s.toSingular (affineSimplex.toStdSimplex ⟨x, hx⟩))
    {f : T.Simplex q → (Fin q → ℝ) → M}
    (hf : ∀ t x (hx : x ∈ affineSimplex q),
      f t x = t.toSingular (affineSimplex.toStdSimplex ⟨x, hx⟩)) :
    (∫ x in affineSimplex (q + 1), extDeriv I η (g x) fun j =>
        mfderivWithin 𝓘(ℝ, Fin (q + 1) → ℝ) I g (affineSimplex (q + 1)) x (Pi.single j (1 : ℝ))) =
      ∑ i : Fin (q + 2), (-1 : ℝ) ^ (i : ℕ) * ∫ x in affineSimplex q, η (f (s.face i) x) fun j =>
        mfderivWithin 𝓘(ℝ, Fin q → ℝ) I (f (s.face i)) (affineSimplex q) x
          (Pi.single j (1 : ℝ)) := by
  have hs := isClassWithinSimplex_toSingular hT s
  rw [← integral_flatten one_ne_zero hs hg (extDeriv I η),
    formIntegral_extDeriv hη (single_mem_supported ℤ 1
      (flatten_mem_smoothMapsOfClass (by simp) hs)),
    ← flattenChain_single, sbdry_flattenChain, sbdry_single, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul, toSingular_comp_face, flattenChain_single,
    integral_flatten one_ne_zero (isClassWithinSimplex_toSingular hT _) (hf _) η, zsmul_eq_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one]

variable {P : (q : ℕ) → (x : M) → Submodule ℝ (TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)}

/-- **The periods on simplicial cycles.**  The class with the periods of a closed form `η` takes
on a relative cycle of simplices of a triangulation of class `C¹` the sum of the integrals of `η`
over them. -/
theorem HasPeriods.evalChain_toSSet {R : Set M} {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    {ξ : relativeCohomology ℝ M ℝ R q} (hξ : HasPeriods R η ξ) (hη : η ∈ cocyclesOn P univ q)
    (hR : ∀ r ∈ chainsIn R q, formIntegral I η r = 0)
    (hs : CanSmooth I R (fun j => smoothMapsOfClass I M 1 j) (univ : Set M))
    (hT : T.IsOfClass I 1) {a : T.Simplex q →₀ ℤ}
    (ha : (mapDomain TriangulationB.Simplex.toSSet a : singularChain M q) ∈ relativeCycles M R q)
    {f : T.Simplex q → (Fin q → ℝ) → M}
    (hf : ∀ s x (hx : x ∈ affineSimplex q),
      f s x = s.toSingular (affineSimplex.toStdSimplex ⟨x, hx⟩)) :
    relativeCohomology.evalChain ℝ ℝ (mapDomain TriangulationB.Simplex.toSSet a) ha ξ =
      a.sum fun s m => (m : ℝ) * ∫ x in affineSimplex q, η (f s x) fun j =>
        mfderivWithin 𝓘(ℝ, Fin q → ℝ) I (f s) (affineSimplex q) x (Pi.single j (1 : ℝ)) := by
  set z : SChain M q := mapDomain (fun s : T.Simplex q => s.toSingular) a with hzdef
  have hz : chainEquiv (TopCat.of M) q (mapDomain TriangulationB.Simplex.toSSet a) = z := by
    simp only [chainEquiv, Finsupp.domLCongr_apply, Finsupp.domCongr_apply, ← mapDomain_comp,
      Finsupp.equivMapDomain_eq_mapDomain]
    exact congrArg (mapDomain · a) (funext fun s => Equiv.apply_symm_apply _ _)
  have hsymm : (chainEquiv (TopCat.of M) q).symm z = mapDomain TriangulationB.Simplex.toSSet a := by
    rw [← hz, LinearEquiv.symm_apply_apply]
  have hzR : IsRelCycle R q z := hz ▸ mem_relativeCycles_iff_isRelCycle.1 ha
  have hzF : ((chainEquiv (TopCat.of M) q).symm (flattenChain M q z) : singularChain M q) ∈
      relativeCycles M R q := mem_relativeCycles_iff_isRelCycle.2 <| by
    rw [show chainEquiv (TopCat.of M) q ((chainEquiv (TopCat.of M) q).symm (flattenChain M q z)) =
      flattenChain M q z from (chainEquiv (TopCat.of M) q).apply_symm_apply _]
    exact hzR.flattenChain
  have hzc : flattenChain M q z ∈ supported ℤ ℤ (smoothMapsOfClass I M 1 q) :=
    flattenChain_mem_supported (by simp) fun σ hσ => by
      classical
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support (hzdef ▸ hσ))
      exact isClassWithinSimplex_toSingular hT s
  have e : ∀ (c : singularChain M q) (hc : c ∈ relativeCycles M R q),
      c = mapDomain TriangulationB.Simplex.toSSet a →
        relativeCohomology.evalChain ℝ ℝ c hc ξ =
          relativeCohomology.evalChain ℝ ℝ (mapDomain TriangulationB.Simplex.toSSet a) ha ξ := by
    rintro c hc rfl
    rfl
  rw [← e _ (by rw [hsymm]; exact ha) hsymm, ← evalChain_flattenChain hzR _ hzF ξ,
    hξ.formIntegral_eq hη hR hs hzc hzF]
  exact formIntegral_flattenChain_mapDomain (isClassWithinSimplex_toSingular hT) hf η a

end Manifold.DeRhamPeriods
