/-
Fundamental cycles under orientation-preserving homeomorphisms.
-/
import Canon.Lemmas.AlgebraicTopology.LocalDetectionExcision
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Manifold.LocalCycleConstancy
import Canon.Manifold.OrientedHomeomorphic

/-!
# The local class and fundamental cycles under orientation-preserving homeomorphisms

A homeomorphism which preserves orientation in the sense of the local degree
(`Manifold.Orientation.HomeomorphPreserves`) carries the chains that represent the orientation at
an interior point to chains that represent it at the image.  No derivative is used: a small affine
simplex around the point, mapped by the homeomorphism, is deformed through the given deformation
of its chart expression to the affine simplex of the linear map, and the boundary of the simplex
misses the point during the deformation.

## Main results

* `Manifold.IsLocalCycleAt.push_homeomorphPreserves`: the image of the local class.
* `Manifold.IsFundamentalCycle.push_homeomorphPreserves`: the image of a fundamental cycle.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology
open scoped Manifold Topology

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {o : Orientation I M} {o' : Orientation I' M'}

/-- **Orientation-preserving homeomorphisms carry the local class to the local class.**  If `z`
represents the orientation at the interior point `x` and the homeomorphism `h` preserves
orientation and sends `x` to an interior point, then the image of `z` represents the orientation
at `h x`. -/
theorem IsLocalCycleAt.push_homeomorphPreserves {n : ℕ} (hn : finrank ℝ E = n)
    {z : singularChain M n} {x : M} (h : M ≃ₜ M') (hh : o.HomeomorphPreserves o' h)
    (hx : I.IsInteriorPoint x) (hx' : I'.IsInteriorPoint (h x)) (hz : IsLocalCycleAt o z x) :
    IsLocalCycleAt o' (singularChainPush n (h : C(M, M')) z) (h x) := by
  classical
  subst hn
  obtain ⟨A, U, G, hA, hU, hUs, hUm, hG, hGy⟩ := hh x hx
  let A' : E ≃ₗ[ℝ] E' := A
  set φ := extChartAt I x with hφ
  set ψ := extChartAt I' (h x) with hψ
  set p : E := φ x with hpdef
  have hφp : φ.symm p = x := extChartAt_to_inv x
  -- near `p` the deformation stays inside the chart at `h x`
  set D₀ : Set E := interior φ.target ∩ φ.symm ⁻¹' interior U
  have hD₀ : IsOpen D₀ :=
    ((continuousOn_extChartAt_symm x).mono interior_subset).isOpen_inter_preimage isOpen_interior
      isOpen_interior
  have hpD₀ : p ∈ D₀ :=
    ⟨I.isInteriorPoint_iff.1 hx, by
      rw [Set.mem_preimage, hφp]; exact mem_interior_iff_mem_nhds.2 hU⟩
  have hD₀U : ∀ q ∈ D₀, φ.symm q ∈ U := fun q hq => interior_subset hq.2
  have hK : ContinuousOn (fun qs : E × ℝ => G (φ.symm qs.1, qs.2)) (D₀ ×ˢ Set.Icc (0 : ℝ) 1) :=
    hG.comp ((((continuousOn_extChartAt_symm x).comp continuousOn_fst
      fun qs hqs => interior_subset hqs.1.1)).prodMk continuousOn_snd)
      fun qs hqs => ⟨hD₀U _ hqs.1, hqs.2⟩
  have hKp : ∀ s ∈ Set.Icc (0 : ℝ) 1, G (φ.symm p, s) = ψ (h x) := fun s hs => by
    rw [hφp]
    exact (((hGy x (mem_of_mem_nhds hU)).2.2 s hs)).2 rfl
  have hT : interior ψ.target ∈ 𝓝 (ψ (h x)) :=
    isOpen_interior.mem_nhds (I'.isInteriorPoint_iff.1 hx')
  have hev : ∀ᶠ q in 𝓝 p, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      q ∈ D₀ ∧ G (φ.symm q, s) ∈ interior ψ.target := by
    refine (isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun q s => s ∈ Set.Icc (0 : ℝ) 1 → q ∈ D₀ ∧ G (φ.symm q, s) ∈ interior ψ.target)
      fun s hs => ?_).mono fun q hq s hs => hq s hs hs
    have h1 := hK (p, s) ⟨hpD₀, hs⟩
    have h2 : ∀ᶠ qs in 𝓝[D₀ ×ˢ Set.Icc (0 : ℝ) 1] (p, s),
        G (φ.symm qs.1, qs.2) ∈ interior ψ.target :=
      h1.preimage_mem_nhdsWithin (by simpa [hKp s hs] using hT)
    have h3 : ∀ᶠ qs : E × ℝ in 𝓝 (p, s), qs.1 ∈ D₀ :=
      continuousAt_fst.eventually_mem (hD₀.mem_nhds hpD₀)
    rw [eventually_nhdsWithin_iff] at h2
    filter_upwards [h2, h3] with qs hqs hq hs'
    exact ⟨hq, hqs ⟨hq, hs'⟩⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hev
  set D : Set E := Metric.ball p r
  have hDn : D ∈ 𝓝 p := Metric.ball_mem_nhds p hr
  have hDG : ∀ q ∈ D, ∀ s ∈ Set.Icc (0 : ℝ) 1, G (φ.symm q, s) ∈ ψ.target :=
    fun q hq s hs => interior_subset (hball hq s hs).2
  have hDD : ∀ q ∈ D, q ∈ D₀ := fun q hq => (hball hq 0 ⟨le_rfl, zero_le_one⟩).1
  have hDt : ∀ q ∈ D, q ∈ φ.target := fun q hq => interior_subset (hDD q hq).1
  have hDx : ∀ q ∈ D, φ.symm q = x → q = p := fun q hq e => by
    rw [← φ.right_inv (hDt q hq), e]
  -- a small simplex around `p` which represents the orientation at `x`
  obtain ⟨v, hv⟩ := exists_basis_sum_norm_lt E hr
  set a := frameSimplex v p with hadef
  have ha : ∀ t, SingularSimplex.affine a t ∈ D := fun t =>
    mem_ball_iff_norm.2 ((norm_affine_frameSimplex_sub_le v _ t).trans_lt hv)
  obtain ⟨t₀, ht₀, h₀⟩ := exists_pos_affine_frameSimplex_eq v (p := p) (q := p) fun i => by
    rw [sub_self, map_zero]
    simpa using pow_pos (inv_pos.2 (by positivity : (0 : ℝ) < (finrank ℝ E : ℝ) + 1)) 2
  have hv' : ∀ (i : Fin (finrank ℝ E)) (k : Fin (finrank ℝ E + 1)), (k : ℕ) = i + 1 →
      v i = a k - a 0 := by
    intro i k hk
    obtain rfl : k = i.succ := Fin.ext (by simpa using hk)
    exact (frameSimplex_succ_sub_zero v _ i).symm
  obtain ⟨c, hc⟩ : ∃ c : ℤ, v.orientation = o.toFun x ∧ c = 1 ∨
      v.orientation = -o.toFun x ∧ c = -1 := by
    rcases v.orientation_eq_or_eq_neg (o.toFun x) with e | e
    · exact ⟨1, Or.inl ⟨e.symm, rfl⟩⟩
    · exact ⟨-1, Or.inr ⟨e ▸ (neg_neg v.orientation).symm, rfl⟩⟩
  have hg : ContinuousOn φ.symm D := (continuousOn_extChartAt_symm x).mono hDt
  have hτ : IsLocalCycleAt o (Finsupp.single (affineSimplexOn hg a ha) c) x :=
    isLocalCycleAt_single_affineSimplexOn_of_eq rfl hg hDn hφp hx hDx
      (ContinuousLinearEquiv.refl ℝ E)
      ((hasFDerivAt_id (𝕜 := ℝ) p).congr_of_eventuallyEq
        (Filter.mem_of_superset hDn fun q hq => φ.right_inv (hDt q hq)))
      a ha t₀ ht₀ h₀ v hv' c hc
  have h1 : HomologousRel {h x}ᶜ
      (singularChainPush _ (h : C(M, M')) (Finsupp.single (affineSimplexOn hg a ha) c))
      (singularChainPush _ (h : C(M, M')) z) := by
    simpa [Set.image_singleton] using
      (hτ.homologousRel rfl hx hz).singularChainPush_compl
        (f := (h : C(M, M'))) h.injective
  -- the affine simplex of the linear map, read through the chart at `h x`
  have hlin : ∀ q ∈ D, ψ (h x) + A' (q - p) = G (φ.symm q, 1) := fun q hq => by
    have e := (hGy _ (hD₀U q (hDD q hq))).2.1
    rw [φ.right_inv (hDt q hq)] at e
    exact (add_comm _ _).trans (sub_eq_iff_eq_add.1 e).symm
  have : FiniteDimensional ℝ E' := A'.finiteDimensional
  set g' : E → M' := fun q => ψ.symm (ψ (h x) + A' (q - p)) with hg'def
  have hg't : ∀ q ∈ D, ψ (h x) + A' (q - p) ∈ ψ.target := fun q hq => by
    rw [hlin q hq]
    exact hDG q hq 1 ⟨zero_le_one, le_rfl⟩
  have hA'c : Continuous A' := A'.toLinearMap.continuous_of_finiteDimensional
  have hg' : ContinuousOn g' D :=
    (continuousOn_extChartAt_symm (h x)).comp
      (continuous_const.add (hA'c.comp (continuous_id.sub continuous_const))).continuousOn hg't
  have hg'p : g' p = h x := by simp [hg'def, hψ]
  have hg'x : ∀ q ∈ D, g' q = h x → q = p := fun q hq e => by
    have e' : ψ (h x) + A' (q - p) = ψ (h x) := by
      rw [← ψ.right_inv (hg't q hq)]
      exact congrArg ψ e
    rw [add_eq_left, LinearEquiv.map_eq_zero_iff, sub_eq_zero] at e'
    exact e'
  have hL : HasFDerivAt (fun q => ψ (g' q))
      ((A'.toContinuousLinearEquiv : E ≃L[ℝ] E') : E →L[ℝ] E') p := by
    refine HasFDerivAt.congr_of_eventuallyEq ?_
      (Filter.mem_of_superset hDn fun q hq => ψ.right_inv (hg't q hq))
    exact (((A'.toContinuousLinearEquiv : E ≃L[ℝ] E') : E →L[ℝ] E').hasFDerivAt.comp p
      ((hasFDerivAt_id p).sub_const p)).const_add (ψ (h x))
  let vx : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := v
  let b' : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace I' (h x)) :=
    (vx.map A).reindex
      (finCongr A.finrank_eq)
  have hn' : finrank ℝ E' = finrank ℝ E := A'.finrank_eq.symm
  have hb' : ∀ (i : Fin (finrank ℝ E')) (k : Fin (finrank ℝ E + 1)), (k : ℕ) = i + 1 →
      b' i = A'.toContinuousLinearEquiv (a k - a 0) := by
    intro i k hk
    have e : b' i = A (vx ((finCongr A.finrank_eq).symm i)) := by
      simp only [b', Basis.reindex_apply]
      rfl
    rw [e]
    exact congrArg A (hv' ((finCongr A.finrank_eq).symm i) k hk)
  have hbo : b'.orientation = _root_.Orientation.reindex ℝ (TangentSpace I' (h x))
      (finCongr A.finrank_eq) (_root_.Orientation.map (Fin (finrank ℝ E)) A
        vx.orientation) := by
    rw [Basis.orientation_reindex, Basis.orientation_map]
    rfl
  have hc' : b'.orientation = o'.toFun (h x) ∧ c = 1 ∨
      b'.orientation = -o'.toFun (h x) ∧ c = -1 := by
    rcases hc with ⟨e, hc⟩ | ⟨e, hc⟩
    · refine Or.inl ⟨?_, hc⟩
      rw [hbo]
      exact (congrArg (fun w => _root_.Orientation.reindex ℝ (TangentSpace I' (h x))
        (finCongr A.finrank_eq) (_root_.Orientation.map (Fin (finrank ℝ E)) A w)) e).trans hA
    · refine Or.inr ⟨?_, hc⟩
      rw [hbo, ← hA]
      exact ((congrArg (fun w => _root_.Orientation.reindex ℝ (TangentSpace I' (h x))
        (finCongr A.finrank_eq) (_root_.Orientation.map (Fin (finrank ℝ E)) A w)) e).trans
        (congrArg _ (_root_.Orientation.map_neg A (o.toFun x)))).trans
        (_root_.Orientation.reindex_neg _ _)
  have h2 : IsLocalCycleAt o' (Finsupp.single (affineSimplexOn hg' a ha) c) (h x) :=
    isLocalCycleAt_single_affineSimplexOn_of_eq hn' hg' hDn hg'p hx' hg'x
      A'.toContinuousLinearEquiv hL a ha t₀ ht₀ h₀ b' hb' c hc'
  refine h2.of_homologousRel (HomologousRel.trans ?_ h1)
  -- the deformation of the image of the simplex
  have hcont : Continuous fun ts : stdSimplex ℝ (Fin (finrank ℝ E + 1)) × unitInterval =>
      ψ.symm (G (φ.symm (SingularSimplex.affine a ts.1), (ts.2 : ℝ))) := by
    refine (continuousOn_extChartAt_symm (h x)).comp_continuous
      (hK.comp_continuous (f := fun ts : stdSimplex ℝ (Fin (finrank ℝ E + 1)) × unitInterval =>
        (SingularSimplex.affine a ts.1, (ts.2 : ℝ))) (by fun_prop)
        fun ts => ⟨hDD _ (ha ts.1), ts.2.2⟩) fun ts => hDG _ (ha ts.1) _ ts.2.2
  let K : C(stdSimplex ℝ (Fin (finrank ℝ E + 1)) × unitInterval, M') := ⟨_, hcont⟩
  have hKS : ∀ t : stdSimplex ℝ (Fin (finrank ℝ E + 1)), (∃ i, t i = 0) → ∀ s,
      K (t, s) ∈ ({h x}ᶜ : Set M') := by
    rintro t ⟨i, hi⟩ s (e : ψ.symm (G (φ.symm (SingularSimplex.affine a t), (s : ℝ))) = h x)
    have e' : G (φ.symm (SingularSimplex.affine a t), (s : ℝ)) = ψ (h x) := by
      rw [← ψ.right_inv (hDG _ (ha t) _ s.2), e]
    have e'' := hDx _ (ha t) (((hGy _ (hD₀U _ (hDD _ (ha t)))).2.2 _ s.2).1 e')
    have hli : LinearIndependent ℝ fun j : Fin (finrank ℝ E) => a j.succ - a 0 := by
      simpa [hadef, frameSimplex_succ_sub_zero] using v.linearIndependent
    have := eq_of_affine_eq_of_linearIndependent hli (e''.trans h₀.symm) i
    exact (ht₀ i).ne' (this ▸ hi)
  have h0 : ∀ t : stdSimplex ℝ (Fin (finrank ℝ E + 1)),
      h (φ.symm (SingularSimplex.affine a t)) = K (t, 0) := fun t => by
    have hU' := hD₀U _ (hDD _ (ha t))
    change _ = ψ.symm (G (φ.symm (SingularSimplex.affine a t), ((0 : unitInterval) : ℝ)))
    rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, (hGy _ hU').1, ψ.left_inv (hUm hU')]
  have h1' : ∀ t : stdSimplex ℝ (Fin (finrank ℝ E + 1)),
      g' (SingularSimplex.affine a t) = K (t, 1) := fun t => by
    change ψ.symm (ψ (h x) + A' (SingularSimplex.affine a t - p)) =
      ψ.symm (G (φ.symm (SingularSimplex.affine a t), ((1 : unitInterval) : ℝ)))
    rw [hlin _ (ha t)]
    rfl
  have key := (homologousRel_single_ofMap_of_homotopy {h x}ᶜ K hKS
    (σ₀ := (h : C(M, M')).comp ⟨fun t => φ.symm (SingularSimplex.affine a t),
      hg.comp_continuous (SingularSimplex.affine a).continuous ha⟩)
    (σ₁ := ⟨fun t => g' (SingularSimplex.affine a t),
      hg'.comp_continuous (SingularSimplex.affine a).continuous ha⟩) h0 h1').symm.zsmul c
  rw [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one] at key
  rw [singularChainPush_single]
  convert key using 2
  all_goals
    refine SingularSimplex.ext_toMap fun t => ?_
    simp [toMap_singularSimplexMap, affineSimplexOn]

/-- **Orientation-preserving homeomorphisms carry fundamental cycles to fundamental cycles**,
when they carry interior points to interior points and boundary points to boundary points. -/
theorem IsFundamentalCycle.push_homeomorphPreserves {n : ℕ} {z : singularChain M n}
    (hz : IsFundamentalCycle o z) (h : M ≃ₜ M') (hh : o.HomeomorphPreserves o' h)
    (hE : finrank ℝ E' = n) (hint : ∀ x, I.IsInteriorPoint x ↔ I'.IsInteriorPoint (h x)) :
    IsFundamentalCycle o' (singularChainPush n (h : C(M, M')) z) := by
  obtain ⟨hn, hb, hloc⟩ := isFundamentalCycle_iff.1 hz
  refine isFundamentalCycle_iff.2 ⟨hE, ?_, fun y hy => ?_⟩
  · rw [singularChainBoundary_singularChainPush]
    refine singularChainPush_mem_singularChainsIn _ _ (fun x hx => ?_) hb
    exact (I'.isBoundaryPoint_iff_not_isInteriorPoint _).2 fun hx' =>
      (I.isBoundaryPoint_iff_not_isInteriorPoint _).1 hx ((hint x).2 hx')
  · obtain ⟨x, rfl⟩ := h.surjective y
    exact (hloc x ((hint x).2 hy)).push_homeomorphPreserves hn h hh ((hint x).2 hy) hy

end Manifold
