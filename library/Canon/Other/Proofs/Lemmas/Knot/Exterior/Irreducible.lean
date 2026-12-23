import Canon.Other.Proofs.Lemmas.Manifold.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Retraction
import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# The exterior of a tube in the 3-sphere is irreducible

A tame sphere in the exterior misses the tube. Seen from a point of the core it is a tame sphere
of three-space, and the ball that it bounds there cannot contain the connected punctured open tube,
which reaches infinity, so the ball lies in the exterior.

## Main results

* `Canon.IsTube.isIrreducible_knotExterior`
-/

noncomputable section

open Set Metric Topology

namespace Canon

/-- A collar of a 2-sphere in a space consists of interior points. -/
theorem mem_manifoldInterior_of_sphere_collar {M : Type*} [TopologicalSpace M] {S : Set M}
    (g : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {c : S × Ioo (-1 : ℝ) 1 → M}
    (hc : IsOpenEmbedding c) (q : S × Ioo (-1 : ℝ) 1) : c q ∈ manifoldInterior 3 M := by
  have : Nonempty (S × Ioo (-1 : ℝ) 1) := ⟨q⟩
  let sh : Ioo (-1 : ℝ) 1 → Ioi (0 : ℝ) := fun t => ⟨t.1 + 2, by
    show 0 < t.1 + 2
    linarith [t.2.1]⟩
  have hsh : IsOpenEmbedding sh := by
    refine IsOpenEmbedding.of_comp _ isOpen_Ioi.isOpenEmbedding_subtypeVal ?_
    exact (Homeomorph.addRight (2 : ℝ)).isOpenEmbedding.comp
      isOpen_Ioo.isOpenEmbedding_subtypeVal
  let i : S × Ioo (-1 : ℝ) 1 → EuclideanSpace ℝ (Fin 3) := fun q =>
    ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).symm (g q.1, sh q.2)).1
  have hi : IsOpenEmbedding i := isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
    ((homeomorphUnitSphereProd _).symm.isOpenEmbedding.comp (g.isOpenEmbedding.prodMap hsh))
  exact ⟨(hc.toOpenPartialHomeomorph c).symm.trans (hi.toOpenPartialHomeomorph i), by simp⟩

/-- The open solid torus minus a point of its core is connected. -/
theorem isPreconnected_openPart_sdiff_singleton (z₀ : Circle) :
    IsPreconnected (SolidTorus.openPart \ {SolidTorus.core z₀}) := by
  have : PreconnectedSpace Circle :=
    (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
  let P : Set SolidTorus := SolidTorus.openPart ∩ {p | (p.2 : ℂ) ≠ 0}
  have hP : IsPreconnected P := by
    have hsub : Ioo (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self
    have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
    let m : Circle × Circle × Ioo (0 : ℝ) 1 → SolidTorus := fun q =>
      (q.1, ⟨(q.2.2.1 : ℂ) * q.2.1, mem_closedBall_zero_iff.2 (by
        simpa [abs_of_pos q.2.2.2.1, Circle.norm_coe] using q.2.2.2.2.le)⟩)
    have hm : P = range m := by
      ext p
      constructor
      · rintro ⟨h1, h2⟩
        have hn : (0 : ℝ) < ‖(p.2 : ℂ)‖ := norm_pos_iff.2 h2
        refine ⟨(p.1, ⟨(p.2 : ℂ) / ‖(p.2 : ℂ)‖, mem_sphere_zero_iff_norm.2 (by
          rw [norm_div, Complex.norm_real, norm_norm, div_self hn.ne'])⟩, ⟨_, hn, h1⟩),
          Prod.ext rfl (Subtype.ext ?_)⟩
        show (‖(p.2 : ℂ)‖ : ℂ) * ((p.2 : ℂ) / ‖(p.2 : ℂ)‖) = p.2
        exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hn.ne')
      · rintro ⟨q, rfl⟩
        refine ⟨?_, ?_⟩
        · show ‖((q.2.2.1 : ℂ) * q.2.1)‖ < 1
          simpa [abs_of_pos q.2.2.2.1, Circle.norm_coe] using q.2.2.2.2
        · exact mul_ne_zero (Complex.ofReal_ne_zero.2 q.2.2.2.1.ne') (Circle.coe_ne_zero _)
    rw [hm]
    exact isPreconnected_range (by fun_prop)
  refine hP.subset_closure (fun p hp => ⟨hp.1, fun h => hp.2 ?_⟩) fun p hp => ?_
  · rw [mem_singleton_iff] at h
    subst h
    simp [SolidTorus.core]
  rcases eq_or_ne (p.2 : ℂ) 0 with h0 | h0
  swap
  · exact subset_closure ⟨hp.1, h0⟩
  let u : ℕ → SolidTorus := fun n =>
    (p.1, ⟨((1 / (n + 2) : ℝ) : ℂ), mem_closedBall_zero_iff.2 (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [div_le_one (by positivity)]
      linarith)⟩)
  refine mem_closure_of_tendsto (f := u) (b := Filter.atTop) ?_ (Filter.Eventually.of_forall
    fun n => ?_)
  · refine tendsto_const_nhds.prodMk_nhds (tendsto_subtype_rng.2 ?_)
    show Filter.Tendsto (fun n : ℕ => ((1 / (n + 2) : ℝ) : ℂ)) Filter.atTop (𝓝 (p.2 : ℂ))
    rw [h0, ← Complex.ofReal_zero]
    refine (Complex.continuous_ofReal.tendsto 0).comp ?_
    exact tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  · refine ⟨?_, ?_⟩
    · show ‖((1 / (n + 2) : ℝ) : ℂ)‖ < 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        div_lt_one (by positivity)]
      linarith
    · show ((1 / (n + 2) : ℝ) : ℂ) ≠ 0
      exact Complex.ofReal_ne_zero.2 (by positivity)

variable {τ : SolidTorus → SphereThree}

/-- The exterior of a tube in the 3-sphere is irreducible as soon as it is a manifold with
boundary. -/
theorem IsTube.isIrreducible_knotExterior (hτ : IsTube τ)
    (hM : IsTopologicalManifoldWithBoundary 3 (knotExterior τ)) :
    IsIrreducible (knotExterior τ) := by
  refine ⟨hM, fun S ⟨g⟩ ⟨c, hc, hc₀⟩ => ?_⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have hint : manifoldInterior 3 SphereThree = univ := manifoldInterior_eq_univ_of_chartedSpace
  have hE : knotExterior τ = (τ '' SolidTorus.openPart)ᶜ := by
    simp only [tubeExterior, iUnion_const]
  -- the collar misses the tube
  have hout : ∀ q, (c q : SphereThree) ∉ range τ := fun q h => by
    have hb : c q ∈ manifoldBoundary 3 (knotExterior τ) := by
      rw [hτ.manifoldBoundary_knotExterior hint]
      obtain ⟨-, ⟨t, rfl⟩, e⟩ : (c q : SphereThree) ∈ τ '' SolidTorus.boundary :=
        hτ.knotExterior_inter_range ▸ ⟨(c q).2, h⟩
      exact ⟨t, Subtype.ext e⟩
    exact hb (mem_manifoldInterior_of_sphere_collar g hc q)
  let c' : S × Ioo (-1 : ℝ) 1 → SphereThree := fun q => (c q).1
  have hc' : IsOpenEmbedding c' := by
    refine .of_continuous_injective_isOpenMap (continuous_subtype_val.comp hc.continuous)
      (Subtype.val_injective.comp hc.injective) fun V hV => ?_
    obtain ⟨W, hW, hWV⟩ := isOpen_induced_iff.1 (hc.isOpenMap V hV)
    have : c' '' V = W ∩ (range τ)ᶜ := by
      refine Subset.antisymm ?_ fun y hy => ?_
      · rintro _ ⟨q, hq, rfl⟩
        exact ⟨(hWV.symm.subset (mem_image_of_mem c hq) : c q ∈ Subtype.val ⁻¹' W), hout q⟩
      · have hyE : y ∈ knotExterior τ :=
          (hτ.knotExterior_union_range.symm ▸ mem_univ y :
            y ∈ knotExterior τ ∪ range τ).resolve_right hy.2
        obtain ⟨q, hq, e⟩ :=
          hWV.subset (show (⟨y, hyE⟩ : knotExterior τ) ∈ _ ⁻¹' W from hy.1)
        exact ⟨q, hq, congrArg Subtype.val e⟩
    rw [this]
    exact hW.inter (isCompact_range hτ.isEmbedding.continuous).isClosed.isOpen_compl
  -- seen from a point of the core
  let p : SphereThree := τ (SolidTorus.core 1)
  have hpt : p ∈ τ '' SolidTorus.openPart :=
    ⟨_, by simp [SolidTorus.openPart, SolidTorus.core], rfl⟩
  let e := stereographic' 3 p
  have hes : e.source = {p}ᶜ := stereographic'_source p
  have het : e.target = univ := stereographic'_target p
  have hcs : ∀ q, c' q ∈ e.source := fun q => by
    rw [hes]
    exact fun h => hout q ⟨_, h.symm⟩
  let d : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioo (-1 : ℝ) 1 →
      EuclideanSpace ℝ (Fin 3) :=
    fun q => e (c' (g.symm q.1, q.2))
  have hd : IsOpenEmbedding d := by
    have h := hc'.comp (g.symm.prodCongr (Homeomorph.refl _)).isOpenEmbedding
    refine .of_continuous_injective_isOpenMap
      (e.continuousOn.comp_continuous h.continuous fun q => hcs _)
      (fun q q' hqq => h.injective (e.injOn (hcs _) (hcs _) hqq)) fun V hV => ?_
    show IsOpen ((e ∘ (c' ∘ g.symm.prodCongr (Homeomorph.refl (Ioo (-1 : ℝ) 1)))) '' V)
    rw [image_comp]
    exact e.isOpen_image_of_subset_source (h.isOpenMap V hV)
      (image_subset_iff.2 fun q _ => hcs _)
  obtain ⟨B, hBc, hfr, hBin, hBout, hBcl, φ, hφ⟩ :=
    exists_ball_of_collar one_lt_rank_euclideanSpace_three hd
  have hfr' : frontier B = e '' (Subtype.val '' S) := by
    rw [hfr]
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      exact
        ⟨_, ⟨_, (g.symm u).2, rfl⟩, congrArg e (congrArg Subtype.val (hc₀ (g.symm u))).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨g ⟨x, hx⟩, ?_⟩
      show e (c (g.symm (g ⟨x, hx⟩), _)).1 = e x.1
      rw [g.symm_apply_apply, hc₀]
  -- the punctured tube is outside
  let T : Set SphereThree := τ '' (SolidTorus.openPart \ {SolidTorus.core 1})
  have hTs : T ⊆ e.source := by
    rintro _ ⟨a, ha, rfl⟩
    rw [hes]
    exact fun h => ha.2 (hτ.isEmbedding.injective h)
  have hTc : IsPreconnected (e '' T) :=
    ((isPreconnected_openPart_sdiff_singleton 1).image _
      hτ.isEmbedding.continuous.continuousOn).image
      _ (e.continuousOn.mono hTs)
  have hTB : e '' T ⊆ Bᶜ := by
    refine (hTc.subset_or_subset isOpen_interior hBc.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) fun v hv => ?_).elim (fun h => ?_) id
    · refine or_iff_not_imp_right.2 fun hvB => ?_
      have hvB' : v ∈ closure (interior B) := hBcl.symm ▸ not_not.1 hvB
      by_contra hvi
      have hvf : v ∈ frontier B := by
        rw [frontier, hBc.isClosed.closure_eq]
        exact ⟨not_not.1 hvB, hvi⟩
      rw [hfr'] at hvf
      obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hv
      obtain ⟨x, hx, hxe⟩ := hvf
      obtain ⟨x, -, rfl⟩ := hx
      have hxs : (x : SphereThree) ∈ e.source := by
        rw [hes]
        exact fun hh => hE.subset x.2 (hh ▸ hpt)
      exact hE.subset x.2 (e.injOn hxs (hTs ⟨a, ha, rfl⟩) hxe ▸ mem_image_of_mem τ ha.1)
    · exfalso
      let K := e.symm '' B
      have hK : IsClosed K := (hBc.image_of_continuousOn
        (e.symm.continuousOn.mono (by simp [het]))).isClosed
      have hTK : T ⊆ K := fun y hy =>
        ⟨e y, interior_subset (h (mem_image_of_mem e hy)), e.left_inv (hTs hy)⟩
      have hpT : p ∈ closure T := by
        refine image_closure_subset_closure_image hτ.isEmbedding.continuous ⟨_, ?_, rfl⟩
        let u : ℕ → SolidTorus := fun n =>
          (1, ⟨((1 / (n + 2) : ℝ) : ℂ), mem_closedBall_zero_iff.2 (by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
              div_le_one (by positivity)]
            linarith)⟩)
        refine mem_closure_of_tendsto (f := u) (b := Filter.atTop)
          (tendsto_const_nhds.prodMk_nhds (tendsto_subtype_rng.2 ?_))
          (Filter.Eventually.of_forall fun n => ⟨?_, fun he => ?_⟩)
        · show Filter.Tendsto (fun n : ℕ => ((1 / (n + 2) : ℝ) : ℂ)) Filter.atTop
            (𝓝 ((SolidTorus.core 1).2 : ℂ))
          simp only [SolidTorus.core, ← Complex.ofReal_zero]
          exact (Complex.continuous_ofReal.tendsto 0).comp (tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
        · show ‖((1 / (n + 2) : ℝ) : ℂ)‖ < 1
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
            div_lt_one (by positivity)]
          linarith
        · have : ((1 / (n + 2) : ℝ) : ℂ) = 0 := congrArg (fun q : SolidTorus => (q.2 : ℂ)) he
          exact absurd (Complex.ofReal_eq_zero.1 this) (by positivity)
      obtain ⟨v, -, hv⟩ := hK.closure_subset_iff.2 hTK hpT
      have := e.map_target (het.symm ▸ mem_univ v)
      rw [hv, hes] at this
      exact this rfl
  have hBE : ∀ v ∈ B, (e.symm v : SphereThree) ∈ knotExterior τ := fun v hv => by
    rw [hE]
    rintro ⟨a, ha, hav⟩
    have hs : e.symm v ∈ e.source := e.map_target (het.symm ▸ mem_univ v)
    have hne : a ≠ SolidTorus.core 1 := fun h => by
      rw [hes] at hs
      exact hs (hav ▸ h ▸ rfl)
    exact hTB ⟨_, ⟨a, ⟨ha, hne⟩, rfl⟩,
      by rw [hav, e.right_inv (het.symm ▸ mem_univ v)]⟩ hv
  classical
  let r : EuclideanSpace ℝ (Fin 3) → knotExterior τ := fun v =>
    if h : (e.symm v : SphereThree) ∈ knotExterior τ then ⟨_, h⟩
    else hτ.isTubeFamily.boundaryTorus () (1, 1)
  have hr : ∀ v ∈ B, (r v : SphereThree) = e.symm v :=
    fun v hv => by simp only [r, dif_pos (hBE v hv)]
  have hb := boundsBall_image φ hφ (p := r)
    (IsInducing.subtypeVal.continuousOn_iff.2
      ((e.symm.continuousOn.mono (by simp [het])).congr hr))
    fun v hv w hw h => e.symm.injOn (by simp [het]) (by simp [het])
      (by rw [← hr v hv, ← hr w hw, h])
  have hfB : frontier B ⊆ B := hBc.isClosed.frontier_subset
  have himg : r '' frontier B = S := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨v, hv, rfl⟩
      have hvB := hfB hv
      rw [hfr'] at hv
      obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hv
      have hxs : (x : SphereThree) ∈ e.source := by
        rw [hes]
        exact fun hh => hE.subset x.2 (hh ▸ hpt)
      convert hx
      exact Subtype.ext ((hr _ hvB).trans (e.left_inv hxs))
    · have hxs : (x : SphereThree) ∈ e.source := by
        rw [hes]
        exact fun hh => hE.subset x.2 (hh ▸ hpt)
      have hv : e x.1 ∈ frontier B := hfr' ▸ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, hv, Subtype.ext ((hr _ (hfB hv)).trans (e.left_inv hxs))⟩
  rwa [himg] at hb

end Canon
