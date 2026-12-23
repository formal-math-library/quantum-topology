/-
Surgery on bordisms relative to the boundary, smooth and topological.
-/
import Canon.Export.TQFT.BordismSurgery
import Canon.Lemmas.FiniteTypeFoundations.Topology.OpenSolidTori

/-!
# Surgery relative to the boundary

Surgery along a framed link in the interior of a compact 3-manifold keeps the boundary.
`Export.IsSurgeryRelBoundary` says this for smooth bordisms with collars of their ends,
`FiniteTypeFoundations.IsSurgeryRelBoundary` for spaces with a parametrised boundary.

## Main results

* `SharedLemmasB.SurgeryRelBoundary.isSurgeryRelBoundary_boundaryParam`: smooth surgery on a bordism
  is surgery on its space, parametrised by the two ends.
-/

open Set Metric Topology Clasper
open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB.SurgeryRelBoundary

section Tori

variable {ι : Type*} {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  {κ : ι → ℝ × ℂ → M} {ν : ι → ℝ × ℂ → M'} {f : M → M'} {r : ℝ}

/-- The solid tori of radius `r`. -/
def tori (κ : ι → ℝ × ℂ → M) (r : ℝ) : Set M :=
  ⋃ x, κ x '' (univ ×ˢ closedBall (0 : ℂ) r)

/-- Finitely many solid tori are compact. -/
theorem isCompact_tori [Finite ι]
    (hc : ∀ x, ContinuousOn (κ x) (univ ×ˢ closedBall (0 : ℂ) r))
    (hp : ∀ x (t t' : ℝ) (w : ℂ), ‖w‖ ≤ r →
      Complex.exp ((t : ℂ) * Complex.I) = Complex.exp ((t' : ℂ) * Complex.I) →
      κ x (t, w) = κ x (t', w)) : IsCompact (tori κ r) := by
  refine isCompact_iUnion fun x => ?_
  have h : κ x '' (univ ×ˢ closedBall (0 : ℂ) r) =
      κ x '' (Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : ℂ) r) := by
    refine Subset.antisymm ?_ (image_mono (prod_mono (subset_univ _) Subset.rfl))
    rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    obtain ⟨s, hs, hts⟩ : ∃ s ∈ Icc 0 (2 * Real.pi),
        Complex.exp ((s : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I) := by
      obtain ⟨s, hs, h⟩ := (show Function.Periodic
        (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) (2 * Real.pi) from fun t => by
          push_cast
          rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]).exists_mem_Ico₀
        Real.two_pi_pos t
      exact ⟨s, Ico_subset_Icc_self hs, h.symm⟩
    exact ⟨(s, w), ⟨hs, hw⟩, hp x s t w (by simpa using hw) hts⟩
  rw [h]
  exact (isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn
    ((hc x).mono (prod_mono (subset_univ _) Subset.rfl))

end Tori

section Regluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M'] {ι : Type*} {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
  {κ : ι → ℝ × ℂ → M} {ν : ι → ℝ × ℂ → M'} {f : M → M'}

/-- Off the cores, a regluing of a compact manifold is an open embedding, also at the boundary. -/
theorem isOpenEmbedding_of_isTubeRegluing [CompactSpace M] [T2Space M] [T2Space M']
    (hκ : IsFramedTubes o κ) (hκo : FiniteTypeFoundations.IsOpenSolidTori κ)
    (h : IsTubeRegluing o κ o' f ν) :
    IsOpenEmbedding ((GraphClasper.tubeCores κ)ᶜ.domRestrict f) := by
  obtain ⟨_, hκs, -, hκi⟩ := hκ
  obtain ⟨hf, hfi, -, hνs, -, hνi, hcore, hcov, hglue⟩ := h
  have hmem {w : ℂ} {t : ℝ} {r : ℝ} (hw : ‖w‖ ≤ r) :
      ((t, w) : ℝ × ℂ) ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) r := ⟨trivial, by simpa using hw⟩
  have hmem' {w : ℂ} {t : ℝ} {r : ℝ} (hw : ‖w‖ < r) :
      ((t, w) : ℝ × ℂ) ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) r := ⟨trivial, by simpa using hw⟩
  have hoff (x : ι) (t : ℝ) {w : ℂ} (h0 : w ≠ 0) (h1 : ‖w‖ ≤ 1) :
      κ x (t, w) ∈ (GraphClasper.tubeCores κ)ᶜ := by
    rintro hc
    obtain ⟨x', t', he⟩ := mem_iUnion.1 hc
    exact h0 ((hκi x' x _ (hmem (by simp)) _ (hmem h1)).1 he).2.1.symm
  have hnorm (s : ℝ) (v : ℂ) : ‖(‖v‖ : ℂ) * Complex.exp ((s : ℂ) * Complex.I)‖ = ‖v‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
  have hglue₁ (x : ι) (t : ℝ) {w : ℂ} (h0 : w ≠ 0) (h1 : ‖w‖ < 1) :
      f (κ x (t, w)) = ν x (-w.arg, (‖w‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
    have h := hglue x t w.arg ‖w‖ ⟨norm_pos_iff.2 h0, h1⟩
    rwa [Complex.norm_mul_exp_arg_mul_I] at h
  have hglue₂ (x : ι) (s : ℝ) {v : ℂ} (h0 : v ≠ 0) (h1 : ‖v‖ < 1) :
      ν x (s, v) = f (κ x (v.arg, (‖v‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I))) := by
    have h := hglue x v.arg (-s) ‖v‖ ⟨norm_pos_iff.2 h0, h1⟩
    rwa [Complex.norm_mul_exp_arg_mul_I, neg_neg, eq_comm] at h
  have hne (s : ℝ) {v : ℂ} (h0 : v ≠ 0) : (‖v‖ : ℂ) * Complex.exp ((s : ℂ) * Complex.I) ≠ 0 :=
    norm_pos_iff.1 (by rw [hnorm]; exact norm_pos_iff.2 h0)
  refine .of_continuous_injective_isOpenMap hf.continuousOn.domRestrict
    (injOn_iff_injective.1 hfi) fun U hU => isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨⟨p, hp⟩, hpU, rfl⟩
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hU
  change p ∈ O at hpU
  change _ ∈ 𝓝 (f p)
  obtain ⟨r, ⟨hr0, hr1⟩, hpr⟩ : ∃ r ∈ Ioo (0 : ℝ) 1, p ∉ tori κ r := by
    by_cases hx : ∃ x t w, ‖w‖ < 1 ∧ κ x (t, w) = p
    · obtain ⟨x, t, w, hw, rfl⟩ := hx
      have h0 : w ≠ 0 := by
        rintro rfl
        exact hp (mem_iUnion.2 ⟨x, t, rfl⟩)
      have hw0 := norm_pos_iff.2 h0
      refine ⟨‖w‖ / 2, ⟨by positivity, by linarith⟩, fun hc => ?_⟩
      obtain ⟨x', ⟨t', w'⟩, ⟨-, hw'⟩, he⟩ := mem_iUnion.1 hc
      have hw'' : ‖w'‖ ≤ ‖w‖ / 2 := by simpa using hw'
      have := ((hκi x' x _ (hmem (by linarith)) _ (hmem hw.le)).1 he).2.1
      simp only at this
      rw [this] at hw''
      linarith
    · refine ⟨1 / 2, by norm_num, fun hc => hx ?_⟩
      obtain ⟨x', ⟨t', w'⟩, ⟨-, hw'⟩, he⟩ := mem_iUnion.1 hc
      have hw'' : ‖w'‖ ≤ 1 / 2 := by simpa using hw'
      exact ⟨x', t', w', by linarith, he⟩
  let K : Set M := (⋃ x, κ x '' (univ ×ˢ ball (0 : ℂ) r))ᶜ
  have hK : IsClosed K := by
    refine (isOpen_iUnion fun x => ?_).isClosed_compl
    have h := (hκo.1 x).2 _ ((isOpen_univ.prod isOpen_ball).preimage continuous_subtype_val :
      IsOpen (Subtype.val ⁻¹' ((univ : Set ℝ) ×ˢ ball (0 : ℂ) r)))
    convert h using 1
    ext q
    constructor
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      have hw' : ‖w‖ < r := by simpa using hw
      exact ⟨⟨(t, w), hmem' (hw'.trans hr1)⟩, hmem' hw', rfl⟩
    · rintro ⟨⟨q, _⟩, hq, rfl⟩
      exact ⟨q, hq, rfl⟩
  have hKC : K ⊆ (GraphClasper.tubeCores κ)ᶜ := fun q hq hc => by
    obtain ⟨x, t, rfl⟩ := mem_iUnion.1 hc
    exact hq (mem_iUnion.2 ⟨x, (t, 0), hmem' (by simpa using hr0), rfl⟩)
  have hN : IsClosed (tori ν r) := (isCompact_tori (fun x => (hνs x).continuousOn.mono
    (prod_mono Subset.rfl (closedBall_subset_ball hr1))) fun x t t' w hw he =>
      (hνi x x _ (hmem' (hw.trans_lt hr1)) _ (hmem' (hw.trans_lt hr1))).2 ⟨rfl, rfl, he⟩).isClosed
  have hF : IsClosed (f '' (K \ O)) :=
    ((hK.sdiff hO).isCompact.image_of_continuousOn
      (hf.continuousOn.mono (sdiff_subset.trans hKC))).isClosed
  refine Filter.mem_of_superset ((hN.union hF).isOpen_compl.mem_nhds ?_) ?_
  · rintro (hc | ⟨q, ⟨hqK, hqO⟩, he⟩)
    · obtain ⟨x, ⟨s, v⟩, ⟨-, hv⟩, he⟩ := mem_iUnion.1 hc
      have hv' : ‖v‖ ≤ r := by simpa using hv
      by_cases h0 : v = 0
      · subst h0
        exact hcore x s (he ▸ mem_image_of_mem f hp)
      · rw [hglue₂ x s h0 (hv'.trans_lt hr1)] at he
        refine hpr (mem_iUnion.2 ⟨x, (v.arg, (‖v‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)),
          hmem ((hnorm (-s) v).le.trans hv'), ?_⟩)
        exact hfi (hoff x _ (hne _ h0) ((hnorm _ v).le.trans (hv'.trans hr1.le))) hp he
    · exact hqO ((hfi (hKC hqK) hp he) ▸ hpU)
  · intro q hq
    rw [compl_union] at hq
    obtain ⟨hq1, hq2⟩ := hq
    suffices h : ∃ a ∈ K, f a = q by
      obtain ⟨a, ha, rfl⟩ := h
      have haO : a ∈ O := by_contra fun h => hq2 ⟨a, ⟨ha, h⟩, rfl⟩
      exact ⟨⟨a, hKC ha⟩, haO, rfl⟩
    have hqc := hcov.ge (mem_univ q)
    rcases hqc with ⟨a, ha, rfl⟩ | hqc
    · refine ⟨a, fun hc => hq1 ?_, rfl⟩
      obtain ⟨x, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hc
      have hw' : ‖w‖ < r := by simpa using hw
      have h0 : w ≠ 0 := by
        rintro rfl
        exact ha (mem_iUnion.2 ⟨x, t, rfl⟩)
      exact mem_iUnion.2 ⟨x, _, hmem ((hnorm t w).le.trans hw'.le),
        (hglue₁ x t h0 (hw'.trans hr1)).symm⟩
    · obtain ⟨x, ⟨s, v⟩, ⟨-, hv⟩, rfl⟩ := mem_iUnion.1 hqc
      have hv' : ‖v‖ < 1 := by simpa using hv
      have hvr : r < ‖v‖ := lt_of_not_ge fun h => hq1 (mem_iUnion.2 ⟨x, (s, v), hmem h, rfl⟩)
      have h0 : v ≠ 0 := norm_pos_iff.1 (hr0.trans hvr)
      refine ⟨_, fun hc => ?_, (hglue₂ x s h0 hv').symm⟩
      obtain ⟨x', ⟨t, w⟩, ⟨-, hw⟩, he⟩ := mem_iUnion.1 hc
      have hw' : ‖w‖ < r := by simpa using hw
      have h2 := ((hκi x' x _ (hmem (hw'.trans hr1).le) _
        (hmem ((hnorm _ v).le.trans hv'.le))).1 he).2.1
      simp only at h2
      rw [h2, hnorm] at hw'
      exact (hw'.trans hvr).false

end Regluing

section Bordism

variable {M N : BordismB.ClosedOrientedManifold 2} {W W' : BordismB M N}

/-- The boundary of a bordism, parametrised by its two ends. -/
def boundaryParam (W : BordismB M N) : M.carrier ⊕ N.carrier → W.carrier :=
  Sum.elim (fun y => W.inCollar (0, y)) fun y => W.outCollar (0, y)

/-- The parametrised points are the boundary points. -/
theorem range_boundaryParam (W : BordismB M N) :
    range (boundaryParam W) = (𝓡∂ (2 + 1)).boundary W.carrier := by
  have h0 {X : Type} (p : EuclideanHalfSpace 1 × X) (hp : p.1.1 0 = 0) : p = (0, p.2) :=
    Prod.ext (Subtype.ext (PiLp.ext fun i => by rw [Subsingleton.elim i 0, hp]; rfl)) rfl
  rw [boundaryParam, Sum.elim_range, W.boundary_eq]
  congr 1 <;> ext q
  · exact ⟨fun ⟨y, h⟩ => ⟨(0, y), rfl, h⟩, fun ⟨p, hp, h⟩ => ⟨p.2, h0 p hp ▸ h⟩⟩
  · exact ⟨fun ⟨y, h⟩ => ⟨(0, y), rfl, h⟩, fun ⟨p, hp, h⟩ => ⟨p.2, h0 p hp ▸ h⟩⟩

/-- **Smooth and topological surgery.**  The result of surgery relative to the boundary on a bordism
is the result of surgery on its space, with the boundary parametrised by the two ends. -/
theorem isSurgeryRelBoundary_boundaryParam {ι : Type*} {κ : ι → ℝ × ℂ → W.carrier}
    {f : W.carrier → W'.carrier} {ν : ι → ℝ × ℂ → W'.carrier}
    (h : Export.IsSurgeryRelBoundary W W' κ f ν) :
    FiniteTypeFoundations.IsSurgeryRelBoundary κ (boundaryParam W) (boundaryParam W') := by
  obtain ⟨hκ, hr⟩ := h.isFramedSurgery
  have hM (V : BordismB M N) (p : V.carrier) :
      ∃ ψ : OpenPartialHomeomorph V.carrier (EuclideanHalfSpace 3), p ∈ ψ.source :=
    ⟨chartAt _ p, mem_chart_source _ p⟩
  have hb : (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 ⊆ univ ×ˢ closedBall (0 : ℂ) 1 :=
    prod_mono Subset.rfl ball_subset_closedBall
  have hκo : FiniteTypeFoundations.IsOpenSolidTori κ :=
    FiniteTypeFoundations.isOpenSolidTori_of_injective (hM W)
      (fun x => (hκ.2.1 x).continuousOn.mono hb)
      fun x x' q hq q' hq' => hκ.2.2.2 x x' q (hb hq) q' (hb hq')
  have hν := FiniteTypeFoundations.isOpenSolidTori_of_injective (hM W')
    (fun x => (hr.2.2.2.1 x).continuousOn) hr.2.2.2.2.2.1
  refine ⟨hκo, fun y hy => ?_, f, ν, ⟨isOpenEmbedding_of_isTubeRegluing hκ hκo hr, hν,
    hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2⟩, ?_⟩
  · obtain ⟨x, t, he⟩ := mem_iUnion.1 hy
    have h1 := h.core_interior x t
    have h2 : boundaryParam W y ∈ (𝓡∂ (2 + 1)).boundary W.carrier :=
      range_boundaryParam W ▸ mem_range_self y
    rw [← he] at h2
    exact ((𝓡∂ (2 + 1)).disjoint_interior_boundary (M := W.carrier)).le_bot ⟨h1, h2⟩
  · obtain ⟨ε, hε, h1⟩ := h.map_inCollar
    obtain ⟨ε', hε', h2⟩ := h.map_outCollar
    rintro (y | y)
    · exact h1 (0, y) hε
    · exact h2 (0, y) hε'

end Bordism

end SharedLemmasB.SurgeryRelBoundary
