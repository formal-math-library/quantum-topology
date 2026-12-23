import Canon.Lemmas.Tangle.Higher.TangInStraight
import Canon.Lemmas.Tangle.Higher.TangInSimplex
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Slices, dimensions and configurations of framed tangles in a framed manifold

Each slice of a tangle at a point of the box is compact, its members have dimension `k`, and for
`k = 0` the tangles at a single parameter are exactly the finite subsets of the manifold.
-/

open scoped Manifold ContDiff Topology

open HigherBord Module

namespace HigherTangle

universe u

variable {r : ℕ} {V : Type u} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin r)) V]
  [IsManifold (𝓡 r) ∞ V]
  {τ : StableFraming (𝓡 r) V (Fin 0 → ℝ) (EuclideanSpace ℝ (Fin r))} {k l : ℕ}
  {q : Fin (0 + k) → ℕ}

/-- The slice at a point of the box at a parameter is compact. -/
theorem TangInSimplex.isCompact_slice (σ : TangInSimplex τ k q l) (t : Fin (0 + k) → ℝ)
    (s : ExtSimplex l) (h : (t, s) ∈ boxFamily σ.I) : IsCompact {v : V | (v, t, s) ∈ σ.M} := by
  convert (σ.proper {(t, s)} (Set.singleton_subset_iff.2 h) isCompact_singleton).image
    continuous_fst using 1
  ext v
  constructor
  · intro hv
    exact ⟨(v, t, s), ⟨hv, rfl⟩, rfl⟩
  · rintro ⟨⟨v', t', s'⟩, ⟨hv, hts⟩, rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Set.mem_singleton_iff.1 hts)
    exact hv

/-- The members of a family of tangles have dimension `k`. -/
theorem TangInSimplex.finrank_tangentSpaceAt_member (σ : TangInSimplex τ k q l) (s : ExtSimplex l)
    (x : member σ.M s) :
    finrank ℝ (tangentSpaceAt ((𝓡 r).prod (𝓡 (0 + k))) (member σ.M s) x.1 :
      Submodule ℝ (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin (0 + k)))) = k := by
  obtain ⟨F, hF⟩ := (σ.framing s).isSubmanifold x.1 x.2
  rw [tangentSpaceAt_eq_ker x.2 hF]
  have h := LinearMap.finrank_range_add_finrank_ker
    (fderiv ℝ F (extChartAt ((𝓡 r).prod (𝓡 (0 + k))) x.1 x.1) :
      EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin (0 + k)) →ₗ[ℝ] Fin r → ℝ)
  rw [LinearMap.range_eq_top.2 hF.surjective_fderiv, finrank_top] at h
  simp only [finrank_fin_fun, finrank_prod, finrank_euclideanSpace_fin] at h
  refine Nat.add_left_cancel (n := r) (h.trans ?_)
  omega

/-- An open subset of `V × ℝ^k` is not a member of a family of tangles, unless `r = 0` or it is
empty. -/
theorem TangInSimplex.member_ne_of_isOpen (hr : r ≠ 0) (σ : TangInSimplex τ k q l)
    (s : ExtSimplex l) {U : Set (V × EuclideanSpace ℝ (Fin (0 + k)))} (hU : IsOpen U)
    (hne : U.Nonempty) : member σ.M s ≠ U := by
  rintro rfl
  obtain ⟨x, hx⟩ := hne
  obtain ⟨F, hF⟩ := (σ.framing s).isSubmanifold x hx
  have hd : fderiv ℝ F (extChartAt ((𝓡 r).prod (𝓡 (0 + k))) x x) = 0 := by
    obtain ⟨-, -, W, hW, hxW, hMW⟩ := hF
    set φ := extChartAt ((𝓡 r).prod (𝓡 (0 + k))) x
    have hn : φ.symm ⁻¹' member σ.M s ∩ φ.target ∩ W ∈ 𝓝 (φ x) := by
      refine Filter.inter_mem (Filter.inter_mem ?_ ?_) (hW.mem_nhds hxW)
      · refine (continuousAt_extChartAt_symm x).preimage_mem_nhds (hU.mem_nhds ?_)
        rwa [φ.left_inv (mem_extChartAt_source x)]
      · exact (isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)
    rw [hMW] at hn
    have hev : F =ᶠ[𝓝 (φ x)] fun _ => 0 := by
      filter_upwards [hn] with z hz using hz.1.1
    rw [hev.fderiv_eq]
    simp
  obtain ⟨v, hv⟩ := hF.surjective_fderiv (Pi.single ⟨0, Nat.pos_of_ne_zero hr⟩ 1)
  rw [hd] at hv
  simpa using congrFun hv ⟨0, Nat.pos_of_ne_zero hr⟩

/-- A point of a tangle of dimension zero is isolated in its member. -/
theorem TangInSimplex.isDiscrete_member {q : Fin (0 + 0) → ℕ} (σ : TangInSimplex τ 0 q l)
    (s : ExtSimplex l) : IsDiscrete (member σ.M s) := by
  rw [isDiscrete_iff_nhdsNE]
  intro x hx
  obtain ⟨F, hF⟩ := (σ.framing s).isSubmanifold x hx
  have hF0 := hF.apply_eq_zero hx
  have hs := hF.surjective_fderiv
  obtain ⟨hFs, -, W, hW, hxW, hMW⟩ := hF
  set φ := extChartAt ((𝓡 r).prod (𝓡 (0 + 0))) x
  set L := fderiv ℝ F (φ x)
  have hinj : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (L : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin (0 + 0)) →ₗ[ℝ] Fin r → ℝ))
      (by simp)).2 hs
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith
    (L : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin (0 + 0)) →ₗ[ℝ] Fin r → ℝ)
    (LinearMap.ker_eq_bot.2 hinj)
  have hev : ∀ᶠ z in 𝓝[≠] (φ x), F z ≠ 0 :=
    ((hFs.differentiable (by simp) (φ x)).hasFDerivAt).eventually_ne ⟨K, hK⟩
  rw [← Filter.empty_mem_iff_bot]
  have h1 : Filter.Tendsto φ (𝓝[≠] x) (𝓝[≠] φ x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuousAt_extChartAt (I := (𝓡 r).prod (𝓡 (0 + 0))) x).tendsto).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds ((isOpen_extChartAt_source (I := (𝓡 r).prod (𝓡 (0 + 0))) x).mem_nhds
      (mem_extChartAt_source x)), self_mem_nhdsWithin] with z hz hzx
    exact fun h => hzx (φ.injOn hz (mem_extChartAt_source x) h)
  have h2 : ∀ᶠ z in 𝓝[≠] x, z ∉ member σ.M s := by
    filter_upwards [h1.eventually hev, nhdsWithin_le_nhds ((isOpen_extChartAt_source (I := (𝓡 r).prod (𝓡 (0 + 0))) x).mem_nhds
      (mem_extChartAt_source x)), nhdsWithin_le_nhds
        ((continuousAt_extChartAt (I := (𝓡 r).prod (𝓡 (0 + 0))) x).preimage_mem_nhds (hW.mem_nhds hxW))] with z hz hzs hzW hzM
    have h : φ z ∈ φ.symm ⁻¹' member σ.M s ∩ φ.target ∩ W :=
      ⟨⟨by simpa [φ.left_inv hzs] using hzM, φ.map_source hzs⟩, hzW⟩
    rw [hMW] at h
    exact hz h.1.1
  exact Filter.mem_inf_of_inter h2 (Filter.mem_principal_self _) fun z hz => hz.1 hz.2

/-- The members of the tangles of dimension zero are finite. -/
theorem TangInSimplex.finite_member {q : Fin (0 + 0) → ℕ} (σ : TangInSimplex τ 0 q l)
    (s : ExtSimplex l) : (member σ.M s).Finite := by
  refine IsCompact.finite ?_ (σ.isDiscrete_member s)
  have hbox : ((fun i => Fin.elim0 i : Fin (0 + 0) → ℝ), s) ∈ boxFamily σ.I :=
    fun i => Fin.elim0 i
  convert (σ.isCompact_slice _ s hbox).image
    (continuous_id.prodMk (continuous_const (y := (0 : EuclideanSpace ℝ (Fin (0 + 0)))))) using 1
  ext ⟨v, t⟩
  constructor
  · intro h
    refine ⟨v, ?_, Prod.ext rfl (PiLp.ext fun i => Fin.elim0 i)⟩
    show (v, _, s) ∈ σ.M
    rwa [show (fun i => Fin.elim0 i : Fin (0 + 0) → ℝ) = fun j => t j from funext fun i => Fin.elim0 i]
  · rintro ⟨v', h, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    show (v', _, s) ∈ σ.M
    rwa [show (fun j => (0 : EuclideanSpace ℝ (Fin (0 + 0))) j) =
      (fun i => Fin.elim0 i : Fin (0 + 0) → ℝ) from funext fun i => Fin.elim0 i]

/-- With no box direction a tangle at a single parameter is determined by its member. -/
theorem TangInSimplex.eq_of_member_eq {q : Fin (0 + 0) → ℕ} {σ σ' : TangInSimplex τ 0 q 0}
    (h : member σ.M (ExtSimplex.vertex 0) = member σ'.M (ExtSimplex.vertex 0)) : σ = σ' := by
  have hM : σ.M = σ'.M := by
    ext ⟨v, t, s⟩
    obtain rfl := ExtSimplex.eq_vertex_zero s
    exact Set.ext_iff.1 h (v, WithLp.toLp 2 t)
  refine TangInSimplex.ext_framing (funext fun i => Fin.elim0 i) hM fun s v hv hv' t => ?_
  have htop : ∀ P : RealGrassmannian r (EuclideanSpace ℝ (Fin r ⊕ Fin (0 + 0))),
      P.toSubmodule = ⊤ := fun P =>
    Submodule.eq_top_of_finrank_eq (P.2.2.trans (by simp))
  exact Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff
    ((σ.framing s).toFun ⟨v, hv⟩ t).2.1 ((σ'.framing s).toFun ⟨v, hv'⟩ t).2.1).mpr
      ((htop _).trans (htop _).symm))

end HigherTangle
