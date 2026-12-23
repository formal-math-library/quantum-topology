/-
The relative class of a manifold and the signed tetrahedra, in any universe.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.CubicIntegral
import Canon.Lemmas.Gauge.CheegerChernSimons.CubicIntegralChain
import Canon.Lemmas.Gauge.CheegerChernSimons.RelativeFundamentalChain
import Canon.Lemmas.Geometry.Manifold.ChainIntegralPush
import Canon.Lemmas.Manifold.HomeomorphPullbackIntegral
import Canon.Lemmas.Ptolemy.LocalClass
import Canon.Lemmas.SingularHomology.HomotopyBoundary
import Mathlib.Topology.Instances.Shrink

/-!
# The relative class

Let `U` be an open set containing the boundary of a compact oriented 3-manifold. A smooth chain
in the interior, with boundary in `U`, computes the cubic integral of every connection whose
cubic form vanishes on `U`, and for every triangulation of the collapsed manifold its collapsed
image differs from the signed chain of the tetrahedra by a boundary and a chain avoiding a given
point of an open tetrahedron off `U`. A manifold of any universe is homeomorphic to one whose
points form a small type, where singular homology is available; charts, orientation, forms and
chains are carried along.

## Main results

* `Ptolemy.exists_relativeClass`.
* `BoundaryCollapse.congr`: homeomorphisms carrying boundary to boundary on collapsed spaces.
-/

noncomputable section

open Set Module AlgebraicTopology SingularSubdivision Finsupp Gauge
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

universe u v w

/-- A Kolmogorov space with a countable basis is a small type. -/
theorem TopologicalSpace.small_of_secondCountable (X : Type u) [TopologicalSpace X] [T0Space X]
    [SecondCountableTopology X] : Small.{0} X := by
  obtain ⟨b, hbc, -, hb⟩ := exists_countable_basis X
  have := hbc.to_subtype
  refine small_of_injective (f := fun x : X => {s : b | x ∈ (s : Set X)}) fun x y h =>
    ((inseparable_iff_forall_isOpen).2 fun O hO => ?_).eq
  have h' : ∀ s ∈ b, x ∈ s ↔ y ∈ s := fun s hs => Set.ext_iff.1 h ⟨s, hs⟩
  constructor
  · intro hx
    obtain ⟨s, hs, hxs, hsO⟩ := hb.exists_subset_of_mem_open hx hO
    exact hsO ((h' s hs).1 hxs)
  · intro hy
    obtain ⟨s, hs, hys, hsO⟩ := hb.exists_subset_of_mem_open hy hO
    exact hsO ((h' s hs).2 hys)

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type w} [TopologicalSpace N] [ChartedSpace H' N]

/-- The chain of continuous maps of the image of a smooth chain. -/
theorem toSChain_pushChain {f : M → N} (hf : ContMDiff I J ∞ f) {k : ℕ}
    (c : SmoothSimplex I M k →₀ ℤ) :
    toSChain k (pushChain hf k c) = push ⟨f, hf.continuous⟩ k (toSChain k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a =>
    rw [pushChain_single]
    simp only [toSChain, push, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl

end Manifold

namespace BoundaryCollapse

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {M' : Type w} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']

/-- The map of collapsed spaces given by a homeomorphism that carries boundary to boundary. -/
def map (e : M' ≃ₜ M) (hb : ∀ x ∈ (𝓡∂ 3).boundary M', e x ∈ (𝓡∂ 3).boundary M) :
    C(BoundaryCollapse M', BoundaryCollapse M) :=
  ⟨Quot.map e fun x _ hxy => ⟨hb x hxy.1, connectedComponentIn_mono (e x)
      (show e '' (𝓡∂ 3).boundary M' ⊆ (𝓡∂ 3).boundary M from image_subset_iff.2 hb)
      (e.continuous.continuousOn.image_connectedComponentIn_subset hxy.1
        (mem_image_of_mem e hxy.2))⟩,
    continuous_quot_lift _ (continuous_quot_mk.comp e.continuous)⟩

/-- The collapsed spaces of manifolds related by a homeomorphism carrying boundary onto boundary
are homeomorphic. -/
def congr (e : M' ≃ₜ M) (hb : ∀ x, e x ∈ (𝓡∂ 3).boundary M ↔ x ∈ (𝓡∂ 3).boundary M') :
    BoundaryCollapse M' ≃ₜ BoundaryCollapse M where
  toFun := map e fun x => (hb x).2
  invFun := map e.symm fun x hx => (hb _).1 (by rwa [e.apply_symm_apply])
  left_inv p := Quot.inductionOn p fun x => congrArg (Quot.mk _) (e.symm_apply_apply x)
  right_inv p := Quot.inductionOn p fun x => congrArg (Quot.mk _) (e.apply_symm_apply x)
  continuous_toFun := (map e _).continuous
  continuous_invFun := (map e.symm _).continuous

end BoundaryCollapse

namespace Ptolemy

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]

/-- **The relative class.** For an open set `U` containing the boundary there is a smooth chain
in the interior with boundary in `U` that computes the cubic integrals of the connections with
cubic form zero on `U` and, for every triangulation of the collapsed manifold, differs from the
signed chain of its tetrahedra by a boundary and a chain avoiding the point, off `U`, of an open
tetrahedron. -/
theorem exists_relativeClass (o : Manifold.Orientation (𝓡∂ 3) M) {U : Set M} (hU : IsOpen U)
    (hbU : (𝓡∂ 3).boundary M ⊆ U) :
    ∃ z : Manifold.SmoothSimplex (𝓡∂ 3) M 3 →₀ ℤ,
      (∀ σ ∈ z.support, ∀ t, (𝓡∂ 3).IsInteriorPoint (σ.1 t)) ∧
      (∀ σ ∈ (sbdry M 2 (Manifold.toSChain 3 z)).support, range σ ⊆ U) ∧
      (∀ (n : ℕ) (A : Connection (𝓡∂ 3) M (specialLinearMker n)),
        (∀ x ∈ U, A.cubicFormOf (traceCLM n) x = 0) →
        cubicIntegral o A =
          ⟨Manifold.chainIntegral (𝓡∂ 3) (fun x =>
              Complex.reCLM.compContinuousAlternatingMap (A.cubicFormOf (traceCLM n) x)) z,
            Manifold.chainIntegral (𝓡∂ 3) (fun x =>
              Complex.imCLM.compContinuousAlternatingMap (A.cubicFormOf (traceCLM n) x)) z⟩) ∧
      ∀ {τ : Type v} [Fintype τ] (g : TetrahedralGluing τ) (h : g.space ≃ₜ BoundaryCollapse M)
        (hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices) (ε : τ → ℤ),
        HasSigns o g (g.complementMap h hcone) ε → ∀ (t₀ : τ), ∀ y ∈ openTetrahedron,
        tetrahedronMap g (g.complementMap h hcone) t₀ y ∉ U →
          ∃ (b : SChain (BoundaryCollapse M) 4) (e : SChain (BoundaryCollapse M) 3),
            push ⟨Quot.mk _, continuous_quot_mk⟩ 3 (Manifold.toSChain 3 z) -
                ∑ t, single (collapsedTetrahedron g h t) (ε t) =
              sbdry (BoundaryCollapse M) 3 b + e ∧
            ∀ τ' ∈ e.support,
              (Quot.mk _ (tetrahedronMap g (g.complementMap h hcone) t₀ y) : BoundaryCollapse M) ∉
                range τ' := by
  classical
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have : Small.{0} M := TopologicalSpace.small_of_secondCountable M
  let e : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  have : T2Space (Shrink.{0} M) := e.symm.t2Space
  have : CompactSpace (Shrink.{0} M) := e.symm.compactSpace
  let _ := e.chartedSpacePullback (H := EuclideanHalfSpace 3)
  have := e.isManifold_pullback (𝓡∂ 3) ∞
  have := e.isManifold_pullback (𝓡∂ 3) 1
  let o' := e.orientationPullback (𝓡∂ 3) o
  have hbd : ∀ x, e x ∈ (𝓡∂ 3).boundary M ↔ x ∈ (𝓡∂ 3).boundary (Shrink.{0} M) := fun _ => Iff.rfl
  obtain ⟨z', hzi, hzb, hzl, hz⟩ := Manifold.exists_relativeFundamentalChain o'
    (hU.preimage e.continuous) (fun x hx => hbU ((hbd x).2 hx))
  have he : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ e := e.contMDiff_pullback (𝓡∂ 3) ∞
  let f : C(Shrink.{0} M, M) := ⟨e, e.continuous⟩
  have hzf : Manifold.toSChain 3 (Manifold.pushChain (J := 𝓡∂ 3) he 3 z') =
      push f 3 (Manifold.toSChain 3 z') := Manifold.toSChain_pushChain he z'
  have hint : ∀ η : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 3]→L[ℝ] ℝ,
      Manifold.IsSmoothForm (𝓡∂ 3) η → (∀ x ∈ U, η x = 0) →
        Manifold.integral (𝓡∂ 3) o η =
          Manifold.chainIntegral (𝓡∂ 3) η (Manifold.pushChain (J := 𝓡∂ 3) he 3 z') := by
    intro η hη hηU
    have hp : Manifold.pullback (𝓡∂ 3) (𝓡∂ 3) e η = fun x => η (e x) :=
      funext fun x => e.pullback_pullback_apply (𝓡∂ 3) η x
    rw [Manifold.chainIntegral_pushChain, ← hz _ (hη.pullback he) fun x hx => by
        rw [hp]; exact hηU (e x) hx,
      hp, e.integral_pullback (𝓡∂ 3) o hη.continuousInCharts finrank_euclideanSpace_fin.symm]
  refine ⟨Manifold.pushChain (J := 𝓡∂ 3) he 3 z', fun σ hσ t => ?_, fun σ hσ => ?_,
    fun n A hA => ?_, fun {τ} _ g h hcone ε hε t₀ y hy hyU => ?_⟩
  · obtain ⟨σ', hσ', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
    exact hzi σ' hσ' t
  · rw [hzf, ← push_sbdry] at hσ
    obtain ⟨σ', hσ', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
    rintro _ ⟨t, rfl⟩
    have h1 := smallSupp_schainEquiv_iff.2 hzb
    rw [schainEquiv_boundary, Manifold.schainEquiv_toSingularChain] at h1
    obtain ⟨_, rfl, hs⟩ := h1 σ' hσ'
    exact hs (mem_range_self t)
  · have hs := A.isSmoothForm_cubicFormOf
    have h0 : ∀ (L : ℂ →L[ℝ] ℝ), ∀ x ∈ U,
        L.compContinuousAlternatingMap (A.cubicFormOf (traceCLM n) x) = 0 := fun L x hx => by
      rw [hA x hx]
      ext v
      exact map_zero L
    rw [cubicIntegral, Manifold.integral_eq_re_im _ o hs finrank_euclideanSpace_fin.symm,
      hint _ (Manifold.IsSmoothForm.clm_comp contMDiff_const hs) (h0 _),
      hint _ (Manifold.IsSmoothForm.clm_comp contMDiff_const hs) (h0 _)]
  · let q := BoundaryCollapse.congr e hbd
    let h' : g.space ≃ₜ BoundaryCollapse (Shrink.{0} M) := h.trans q.symm
    have hcone' : BoundaryCollapse.conePoints (Shrink.{0} M) ⊆ h' '' g.idealVertices := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨p, hp, hpe⟩ := hcone ⟨e x, (hbd x).2 hx, rfl⟩
      exact ⟨p, hp, q.symm_apply_eq.2 hpe⟩
    set ι := g.complementMap h hcone
    set ι' := g.complementMap h' hcone'
    have hι : ∀ z, e (ι' z) = ι z := fun z => by
      refine eq_of_mk_eq_of_notMem_boundary (g.notMem_boundary_complementMap h hcone z) ?_
      exact (congrArg q (g.mk_complementMap h' hcone' z)).trans
        ((q.apply_symm_apply _).trans (g.mk_complementMap h hcone z).symm)
    have hmap : ∀ t v, e (tetrahedronMap g ι' t v) = tetrahedronMap g ι t v := fun t v => by
      unfold tetrahedronMap
      split_ifs <;> exact hι _
    have hε' : HasSigns o' g ι' ε := ⟨hε.isOrdered, g.isEmbedding_complementMap h' hcone', fun t => by
      obtain ⟨A, hA, hA'⟩ := hε.sign t
      refine ⟨A, ?_, ?_⟩
      · show _ ∧ _ = o.toFun (e _) ∨ _ ∧ _ = -o.toFun (e _)
        rw [hmap]
        exact hA
      · simpa only [Homeomorph.extChartAt_pullback_apply, hmap] using hA'⟩
    have hloc := hzl (tetrahedronMap g ι' t₀ y) fun hc => hyU (hmap t₀ y ▸ hc)
    obtain ⟨b, c, hbc, hc⟩ := hε'.exists_push_sub_eq t₀ hy hloc
    rw [Manifold.chainEquiv_toSingularChain] at hbc
    let qc : C(BoundaryCollapse (Shrink.{0} M), BoundaryCollapse M) := ⟨q, q.continuous⟩
    refine ⟨push qc 4 b, push qc 3 c, ?_, fun τ' hτ' => ?_⟩
    · have h1 := congrArg (push qc 3) hbc
      rw [map_sub, map_add, map_sum, push_sbdry, push_push] at h1
      rw [hzf, push_push]
      refine Eq.trans (congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun t _ => ?_)) h1
      rw [push_single]
      congr 1
      exact ContinuousMap.ext fun x => (q.apply_symm_apply _).symm
    · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ')
      rintro ⟨x, hx⟩
      refine hc σ hσ ⟨x, q.injective (hx.trans ?_)⟩
      exact congrArg (Quot.mk _) (hmap t₀ y).symm

end Ptolemy

end
