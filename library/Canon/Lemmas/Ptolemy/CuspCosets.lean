/-
The vertices of a lifted triangulation and the ideal points of the completed cover.
-/
import Canon.Lemmas.Ptolemy.CuspCells
import Canon.Ptolemy.LiftedVertex

/-!
# The ideal points are vertices of the lifted triangulation

A point of the universal cover near a corner of a lifted tetrahedron is near a vertex of the lifted
triangulation. By the identifications across faces this vertex is unique and locally constant, so on
a connected deep set of a ball it is one vertex: every ideal point is a vertex, equivariantly, and
this is the vertex of each cell there. A decoration thus gives an equivariant coset at each ideal
point.

Route: induction along identifications; local constancy is pushed down along the quotient map.

## Main definitions and results

* `Ptolemy.LiftedVertex.IsNear`: the vertex near a point.
* `Ptolemy.LiftedVertex.exists_ballVertex`: the vertices at the ideal points.
* `Ptolemy.DecoratedRepresentation.exists_ballCoset`: the cosets at the ideal points.
-/

noncomputable section

open Set Topology Filter CuspChains
open scoped Manifold

universe u v w w'

namespace TetrahedralGluing

variable {τ : Type v} (g : TetrahedralGluing τ)

/-- The point is over a point of a tetrahedron with a coordinate over `2 / 3`. -/
def NearCorner : g.space → Prop :=
  Quot.lift (fun x => ∃ i, 2 / 3 < (x.2 : Fin 4 → ℝ) i) fun x y ⟨a, _, _, hc⟩ => propext
    ⟨fun ⟨i, hi⟩ => ⟨g.vertexMap (x.1, a) i, (hc i).symm ▸ hi⟩,
      fun ⟨k, hk⟩ => ⟨(g.vertexMap (x.1, a)).symm k, by
        rw [← hc, Equiv.apply_symm_apply]
        exact hk⟩⟩

lemma isOpen_nearCorner : IsOpen {p | g.NearCorner p} := by
  rw [← isQuotientMap_quot_mk.isOpen_preimage, isOpen_sigma_iff]
  intro t
  show IsOpen {x : stdSimplex ℝ (Fin 4) | ∃ i, 2 / 3 < x.1 i}
  rw [ofPred_exists]
  exact isOpen_iUnion fun i =>
    isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)

lemma nearCorner_of_mem {p : g.space} (hp : p ∈ g.idealVertices) : g.NearCorner p := by
  obtain ⟨x, rfl⟩ := Quot.exists_rep p
  obtain ⟨i, hi⟩ := isCornerPoint_of_mem hp
  exact ⟨i, by rw [hi]; norm_num⟩

/-- Near a vertex, off it, every point is near a corner and no vertex. -/
lemma eventually_nearCorner {v : g.space} (hv : v ∈ g.idealVertices) :
    ∀ᶠ p in 𝓝 v, g.NearCorner p ∧ (p ∈ g.idealVertices → p = v) := by
  refine Filter.Eventually.and (g.isOpen_nearCorner.mem_nhds (g.nearCorner_of_mem hv)) ?_
  filter_upwards [(isClosed_of_subset_idealVertices (g := g)
    (S := g.idealVertices \ {v}) sdiff_subset).isOpen_compl.mem_nhds (fun hh => hh.2 rfl)]
    with p hp hp'
  by_contra hne
  exact hp ⟨hp', hne⟩

end TetrahedralGluing

namespace Ptolemy

open TetrahedralGluing

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [PathConnectedSpace M] [LocallyPathConnectedSpace M] {x₀ : M} {τ : Type v}
  {g : TetrahedralGluing τ} {h : g.space ≃ₜ BoundaryCollapse M}
  {hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices}

namespace LiftedVertex

/-- The point of the cover is in a lifted tetrahedron, near its corner `v`. -/
def IsNear (w : UniversalCover M x₀) (v : LiftedVertex g (g.complementMap h hcone) x₀) : Prop :=
  ∃ (z : IdealPoint τ) (i : Fin 4)
    (ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre z.1.1))),
    2 / 3 < z.coord i ∧
      g.liftCell h hcone z.1.1 ξ ⟨z.1.2, g.mem_offCones h hcone z.2⟩ = w ∧
      .mk z.1.1 ξ i = v

/-- The translate is near the translated vertex. -/
lemma IsNear.smul {w : UniversalCover M x₀} {v : LiftedVertex g (g.complementMap h hcone) x₀}
    (hv : IsNear w v) (p : FundamentalGroup M x₀) :
    IsNear (UniversalCover.loopTrans (MulOpposite.op p⁻¹) w) (p • v) := by
  obtain ⟨z, i, ξ, hi, rfl, rfl⟩ := hv
  exact ⟨z, i, (FundamentalGroup.toPath p⁻¹).trans ξ, hi,
    (g.liftCell_loopTrans h hcone (MulOpposite.op p⁻¹) z.1.1 ξ _).symm, rfl⟩

/-- **A point is near one vertex at most.** -/
theorem IsNear.unique {w : UniversalCover M x₀}
    {v v' : LiftedVertex g (g.complementMap h hcone) x₀} (hv : IsNear w v) (hv' : IsNear w v') :
    v = v' := by
  obtain ⟨z, i, ξ, hi, hw, rfl⟩ := hv
  obtain ⟨z', k, ξ', hk, hw', rfl⟩ := hv'
  let L : ∀ (z : IdealPoint τ), Path.Homotopic.Quotient x₀
      (g.complementMap h hcone (g.centre z.1.1)) → UniversalCover M x₀ := fun z η =>
    g.liftCell h hcone z.1.1 η ⟨z.1.2, g.mem_offCones h hcone z.2⟩
  let T : IdealPoint τ → IdealPoint τ → Prop := fun z z' =>
    ∀ i ξ, 2 / 3 < z.coord i → ∃ k ξ', 2 / 3 < z'.coord k ∧ L z' ξ' = L z ξ ∧
      (mk z'.1.1 ξ' k : LiftedVertex g (g.complementMap h hcone) x₀) = mk z.1.1 ξ i
  have heq : g.idealMk z = g.idealMk z' := by
    have e := congrArg UniversalCover.proj (hw.trans hw'.symm)
    rw [g.proj_liftCell h hcone, g.proj_liftCell h hcone, g.offConesMap_eq_complementMap h hcone,
      g.offConesMap_eq_complementMap h hcone] at e
    exact (g.isEmbedding_complementMap h hcone).injective e
  have hT := g.idealMk_induction (R := fun z z' => T z z' ∧ T z' z)
    (fun z => ⟨fun i ξ hi => ⟨i, ξ, hi, rfl, rfl⟩, fun i ξ hi => ⟨i, ξ, hi, rfl, rfl⟩⟩)
    (fun _ _ h => h.symm) (fun z z' z'' h h' => by
      refine ⟨fun i ξ hi => ?_, fun i ξ hi => ?_⟩
      · obtain ⟨k, η, hk, e, e'⟩ := h.1 i ξ hi
        obtain ⟨l, θ, hl, f, f'⟩ := h'.1 k η hk
        exact ⟨l, θ, hl, f.trans e, f'.trans e'⟩
      · obtain ⟨k, η, hk, e, e'⟩ := h'.2 i ξ hi
        obtain ⟨l, θ, hl, f, f'⟩ := h.2 k η hk
        exact ⟨l, θ, hl, f.trans e, f'.trans e'⟩)
    (fun z z' hz => by
      obtain ⟨a, ha, ht, hc⟩ := hz
      obtain ⟨⟨t', x'⟩, hx'⟩ := z'
      obtain rfl : (g.partner (z.1.1, a)).1 = t' := ht
      have hac : g.acrossPoint (z.1.1, a) z.1.2 = x' := Subtype.ext (funext fun b => by
        show z.coord ((g.vertexMap (z.1.1, a)).symm b) = x'.1 b
        refine (hc _).symm.trans ?_
        rw [Equiv.apply_symm_apply]
        rfl)
      subst hac
      have hcr : ∀ η, L ⟨⟨_, g.acrossPoint (z.1.1, a) z.1.2⟩, hx'⟩
          (η.trans (Path.Homotopic.Quotient.mk
            ((g.crossing (z.1.1, a)).map (g.complementMap h hcone).continuous))) = L z η :=
        fun η => g.liftCell_crossing h hcone (z.1.1, a) η z.1.2 ha (g.mem_offCones h hcone z.2)
      have hne : ∀ i, 2 / 3 < z.coord i → i ≠ a := fun i hi hh => by
        have : z.coord i = 0 := by rw [hh]; exact ha
        linarith
      refine ⟨fun i ξ hi => ⟨g.vertexMap (z.1.1, a) i, _, lt_of_lt_of_eq hi (hc i).symm, hcr ξ,
        (Quot.sound ⟨a, hne i hi, rfl⟩).symm⟩, fun k η hk => ?_⟩
      set i := (g.vertexMap (z.1.1, a)).symm k
      have hi : 2 / 3 < z.coord i := hk
      refine ⟨i, η.trans (Path.Homotopic.Quotient.mk
        ((g.crossing (z.1.1, a)).map (g.complementMap h hcone).continuous)).symm, hi, ?_, ?_⟩
      all_goals
        have hη : (η.trans (Path.Homotopic.Quotient.mk
            ((g.crossing (z.1.1, a)).map (g.complementMap h hcone).continuous)).symm).trans
            (Path.Homotopic.Quotient.mk
              ((g.crossing (z.1.1, a)).map (g.complementMap h hcone).continuous)) = η := by
          rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
            Path.Homotopic.Quotient.trans_refl]
      · exact (hcr _).symm.trans (congrArg (L _) hη)
      · refine (Quot.sound ⟨a, hne i hi, rfl⟩ : Quot.mk _ _ = _).trans ?_
        dsimp only
        rw [show g.vertexMap (z.1.1, a) i = k from Equiv.apply_symm_apply _ k]
        exact congrArg (mk _ · k) hη)
    heq
  obtain ⟨l, θ, hl, e, e'⟩ := hT.1 i ξ hi
  obtain rfl : l = k := z'.eq_of_two_thirds_lt hl (lt_trans (by norm_num) hk)
  obtain rfl : θ = ξ' := g.liftCell_injective h hcone (e.trans (hw.trans hw'.symm))
  exact e'.symm

/-- A point over a point near a corner and no vertex is near a vertex. -/
lemma exists_isNear {w : UniversalCover M x₀} (hB : w.proj ∉ (𝓡∂ 3).boundary M)
    (hn : g.NearCorner (h.symm (Quot.mk _ w.proj)))
    (hv : h.symm (Quot.mk _ w.proj) ∉ g.idealVertices) :
    ∃ v : LiftedVertex g (g.complementMap h hcone) x₀, IsNear w v := by
  obtain ⟨x, hx⟩ := Quot.exists_rep (h.symm (Quot.mk _ w.proj))
  rw [← hx] at hn hv
  obtain ⟨i, hi⟩ := hn
  let z : IdealPoint τ := ⟨x, g.ne_one_of_notMem hv⟩
  have e : w.proj = g.offConesMap h hcone z.1.1 ⟨z.1.2, g.mem_offCones h hcone z.2⟩ := by
    have := congrArg BoundaryCollapse.interiorLift ((g.mk_offConesMap h hcone z.1.1
      ⟨z.1.2, g.mem_offCones h hcone z.2⟩).trans ((congrArg h hx).trans (h.apply_symm_apply _)))
    rw [BoundaryCollapse.interiorLift_mk (g.offConesMap_notMem_boundary h hcone _ _),
      BoundaryCollapse.interiorLift_mk hB] at this
    exact (Option.some_injective _ this).symm
  obtain ⟨ξ, hξ⟩ := g.exists_liftCell_eq h hcone _ _ w e
  exact ⟨_, z, i, ξ, hi, hξ, rfl⟩

/-- **The vertex near a point is locally constant.** -/
theorem eventually_isNear {w : UniversalCover M x₀}
    {v : LiftedVertex g (g.complementMap h hcone) x₀} (hv : IsNear w v) :
    ∀ᶠ w' in 𝓝 w, IsNear w' v := by
  obtain ⟨e, hwe, hep⟩ := (isCoveringMap_universalCover (x₀ := x₀)).isLocalHomeomorph w
  let ι := g.complementMap h hcone
  let A : Set ↥(g.idealVerticesᶜ) :=
    {p | g.NearCorner p.1 ∧ ι p ∈ e.target ∧ IsNear (e.symm (ι p)) v}
  have hlift : ∀ (z : IdealPoint τ) ξ, g.liftCell h hcone z.1.1 ξ
      ⟨z.1.2, g.mem_offCones h hcone z.2⟩ ∈ e.source →
      ι (g.idealMk z) ∈ e.target ∧ e.symm (ι (g.idealMk z)) =
        g.liftCell h hcone z.1.1 ξ ⟨z.1.2, g.mem_offCones h hcone z.2⟩ := fun z ξ hz => by
    have hp : e (g.liftCell h hcone z.1.1 ξ ⟨z.1.2, g.mem_offCones h hcone z.2⟩) =
        ι (g.idealMk z) := by
      rw [← hep, g.proj_liftCell h hcone, g.offConesMap_eq_complementMap h hcone]
    exact ⟨hp ▸ e.map_source hz, by rw [← hp, e.left_inv hz]⟩
  have hA : IsOpen A := by
    rw [← g.isQuotientMap_idealMk.isOpen_preimage]
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    obtain ⟨⟨i, hi⟩, hzt, hzv⟩ := hz
    replace hi : 2 / 3 < z.coord i := hi
    have hpr : (e.symm (ι (g.idealMk z))).proj =
        g.offConesMap h hcone z.1.1 ⟨z.1.2, g.mem_offCones h hcone z.2⟩ := by
      rw [g.offConesMap_eq_complementMap h hcone, hep, e.right_inv hzt]
    obtain ⟨ξ, hξ⟩ := g.exists_liftCell_eq h hcone _ _ _ hpr
    have hvz : mk z.1.1 ξ i = v := IsNear.unique ⟨z, i, ξ, hi, hξ, rfl⟩ hzv
    have hopen : IsOpen (g.offCones h z.1.1) := (g.isOpen_compl_conePoints h hcone).preimage
      (h.continuous.comp (continuous_quot_mk.comp continuous_sigmaMk))
    let O : Set ↥(g.offCones h z.1.1) :=
      {y | 2 / 3 < y.1.1 i} ∩ g.liftCell h hcone z.1.1 ξ ⁻¹' e.source
    have hO : IsOpen O := (isOpen_lt continuous_const ((continuous_apply i).comp
      (continuous_subtype_val.comp continuous_subtype_val))).inter
        (e.open_source.preimage (g.liftCell h hcone z.1.1 ξ).continuous)
    refine Filter.mem_of_superset (((continuous_subtype_val (p := fun w : Σ _ : τ,
        stdSimplex ℝ (Fin 4) => ∀ i, (w.2 : Fin 4 → ℝ) i ≠ 1)).isOpen_preimage _
      ((isOpenMap_sigmaMk (ι := τ) (σ := fun _ => stdSimplex ℝ (Fin 4)) (i := z.1.1)) _
        (hopen.isOpenEmbedding_subtypeVal.isOpenMap _ hO))).mem_nhds
      ⟨z.1.2, ⟨⟨z.1.2, g.mem_offCones h hcone z.2⟩, ⟨hi, by
        show _ ∈ e.source
        rw [hξ]
        exact e.map_target hzt⟩, rfl⟩, rfl⟩) ?_
    rintro ⟨⟨t, y⟩, hy⟩ ⟨_, ⟨y', ⟨hy1, hy2⟩, rfl⟩, hty⟩
    obtain rfl : z.1.1 = t := congrArg Sigma.fst hty
    obtain rfl : y'.1 = y := eq_of_heq (Sigma.mk.inj hty).2
    obtain ⟨ht, he⟩ := hlift ⟨⟨_, y'.1⟩, hy⟩ ξ hy2
    exact ⟨⟨i, hy1⟩, ht, ⟨⟨⟨_, y'.1⟩, hy⟩, i, ξ, hy1, he.symm, hvz⟩⟩
  obtain ⟨z, i, ξ, hi, hzw, hzv⟩ := hv
  have hA0 : g.idealMk z ∈ A := by
    obtain ⟨ht, he⟩ := hlift z ξ (hzw.symm ▸ hwe)
    exact ⟨⟨i, hi⟩, ht, ⟨z, i, ξ, hi, he.symm, hzv⟩⟩
  have hAX : IsOpen (Subtype.val '' A : Set g.space) :=
    (isClosed_of_subset_idealVertices
      (g := g) subset_rfl).isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap _ hA
  have hw' : h.symm (Quot.mk _ w.proj) = (g.idealMk z).1 := by
    rw [← hzw, g.proj_liftCell h hcone, g.mk_offConesMap h hcone, h.symm_apply_apply]
    rfl
  filter_upwards [((hAX.preimage (h.symm.continuous.comp continuous_quot_mk)).preimage
    (isCoveringMap_universalCover (x₀ := x₀)).continuous).mem_nhds ⟨_, hA0, hw'.symm⟩,
    e.open_source.mem_nhds hwe, ((g.isOpen_compl_conePoints h hcone).preimage
      (continuous_quot_mk.comp (isCoveringMap_universalCover (x₀ := x₀)).continuous)).mem_nhds
        (show (Quot.mk _ w.proj : BoundaryCollapse M) ∉ BoundaryCollapse.conePoints M by
          rw [← hzw, g.proj_liftCell h hcone, g.mk_offConesMap h hcone]
          exact g.mem_offCones h hcone z.2)] with y hyA hye hyB
  obtain ⟨p, ⟨-, -, hp⟩, hpy⟩ := hyA
  have hyp : ι p = y.proj := by
    have hp1 := g.mk_complementMap h hcone p
    rw [show p.1 = h.symm (Quot.mk _ y.proj) from hpy, h.apply_symm_apply] at hp1
    have := congrArg BoundaryCollapse.interiorLift hp1
    rw [BoundaryCollapse.interiorLift_mk (g.notMem_boundary_complementMap h hcone p),
      BoundaryCollapse.interiorLift_mk fun hb => hyB ⟨_, hb, rfl⟩] at this
    exact Option.some_injective _ this
  rwa [hyp, hep, e.left_inv hye] at hp

/-- The points of a connected set that are near vertices are near one vertex. -/
theorem exists_forall_isNear {D : Set (UniversalCover M x₀)} (hD : IsPreconnected D)
    (hne : D.Nonempty)
    (hmem : ∀ w ∈ D, ∃ v : LiftedVertex g (g.complementMap h hcone) x₀, IsNear w v) :
    ∃ v : LiftedVertex g (g.complementMap h hcone) x₀, ∀ w ∈ D, IsNear w v := by
  have := isPreconnected_iff_preconnectedSpace.1 hD
  choose v hv using fun w : D => hmem w.1 w.2
  have hloc : IsLocallyConstant v := (IsLocallyConstant.iff_eventually_eq _).2 fun w => by
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (eventually_isNear (hv w))] with w' hw'
    exact (hv w').unique hw'
  obtain ⟨w₀, hw₀⟩ := hne
  exact ⟨v ⟨w₀, hw₀⟩, fun w hw =>
    hloc.apply_eq_of_preconnectedSpace ⟨w₀, hw₀⟩ ⟨w, hw⟩ ▸ hv ⟨w, hw⟩⟩

variable {H : Type w} {P : Type w'} [TopologicalSpace H] [MulAction (FundamentalGroup M x₀) H]
  [MulAction (FundamentalGroup M x₀) P] {S : BallSystem (FundamentalGroup M x₀) H P}
  {j : H → UniversalCover M x₀} {cone : P → BoundaryCollapse M} (hS : IsCollarSystem S j cone)
include hS

/-- Deep in a ball there is one vertex. -/
lemma exists_eventually_isNear (q : P) :
    ∃ v : LiftedVertex g (g.complementMap h hcone) x₀,
      ∀ᶠ z in deepFilter S j cone q, IsNear (j z) v := by
  obtain ⟨v, hv, hvq⟩ := hcone (hS.cone_mem q)
  have hW := h.symm.continuous.continuousAt.preimage_mem_nhds (x := cone q)
    (show {p | g.NearCorner p ∧ (p ∈ g.idealVertices → p = v)} ∈ 𝓝 (h.symm (cone q)) by
      rw [← hvq, h.symm_apply_apply]
      exact g.eventually_nearCorner hv)
  obtain ⟨D, hD, hDc, hDW⟩ := hS.exists_deep q _ hW
  have := hS.neBot q
  obtain ⟨v', hv'⟩ := exists_forall_isNear (hcone := hcone)
    (hDc.image j hS.isEmbedding.continuous.continuousOn) ((Filter.nonempty_of_mem hD).image j) (by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := hDW hz
    have hB : (j z).proj ∉ (𝓡∂ 3).boundary M := hS.range_eq.le (mem_range_self z)
    refine exists_isNear hB h1 fun hh => hB ?_
    have e : (Quot.mk _ (j z).proj : BoundaryCollapse M) = cone q := by
      rw [← hvq, ← h2 hh]
      exact (h.apply_symm_apply _).symm
    rw [← BoundaryCollapse.preimage_conePoints]
    show (Quot.mk _ (j z).proj : BoundaryCollapse M) ∈ BoundaryCollapse.conePoints M
    rw [e]
    exact hS.cone_mem q)
  exact ⟨v', Filter.mem_of_superset hD fun z hz => hv' _ (mem_image_of_mem j hz)⟩

/-- **Every ideal point is one vertex of the lifted triangulation**, equivariantly. -/
theorem exists_ballVertex :
    ∃ v : P → LiftedVertex g (g.complementMap h hcone) x₀,
      (∀ (p : FundamentalGroup M x₀) q, v (p • q) = p • v q) ∧
      (∀ q, ∀ᶠ z in deepFilter S j cone q, IsNear (j z) (v q)) ∧
      ∀ (t : τ) (ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t))) (i : Fin 4)
        (q : P), g.coverCell h hcone hS t ξ (stdSimplex.vertex i) = S.ideal q →
        .mk t ξ i = v q := by
  choose v hv using fun q => exists_eventually_isNear (hcone := hcone) hS q
  refine ⟨v, fun p q => ?_, hv, fun t ξ i q hq => ?_⟩
  · have ht : Tendsto (fun z : H => p • z) (deepFilter S j cone q)
        (deepFilter S j cone (p • q)) := by
      refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
      · rw [hS.cone_smul]
        refine (tendsto_comap.mono_left inf_le_left).congr fun z => ?_
        show (Quot.mk _ (j z).proj : BoundaryCollapse M) = Quot.mk _ (j (p • z)).proj
        rw [hS.map_smul]
        rfl
      · exact (mem_inf_of_right (mem_principal_self _) : S.ball q ∈ deepFilter S j cone q) |>
          (fun hb => Filter.mem_of_superset hb fun z hz => (S.smul_mem_ball p q z).2 hz)
    have := hS.neBot q
    obtain ⟨z, hz, hz'⟩ := ((hv q).and (ht.eventually (hv (p • q)))).exists
    rw [hS.map_smul] at hz'
    exact hz'.unique (hz.smul p)
  · classical
    have hx : (stdSimplex.vertex i : stdSimplex ℝ (Fin 4)) ∉ g.offCones h t := fun hx => by
      exact Sum.inl_ne_inr ((g.cellFun_of_mem h hcone hS hx).symm.trans hq)
    have hq' : g.idealAt h hcone hS t ξ _ hx = q :=
      Sum.inr.inj ((g.cellFun_of_notMem h hcone hS hx).symm.trans hq)
    have := g.neBot_punctured h hcone t (stdSimplex.vertex i)
    obtain ⟨y, hy, hy'⟩ := ((((g.tendsto_liftH h hcone hS t ξ _ hx).eventually
      (hv _))).and (show ∀ᶠ y in g.punctured h t (stdSimplex.vertex i),
        2 / 3 < y.1.1 i from tendsto_comap.eventually
          ((isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)).mem_nhds
            (show (2 : ℝ) / 3 < Pi.single (M := fun _ : Fin 4 => ℝ) i 1 i by
              simp; norm_num)))).exists
    have hne : ∀ k, y.1.1 k ≠ 1 := fun k hk => by
      obtain rfl : i = k := by
        by_contra hne'
        have : y.1.1 i = 0 := coord_eq_zero_of_eq_one hk hne'
        linarith
      refine hx ((show y.1 = stdSimplex.vertex i from Subtype.ext (funext fun c => ?_)) ▸ y.2)
      rcases eq_or_ne c i with rfl | hc
      · exact hk.trans (Pi.single_eq_same (M := fun _ : Fin 4 => ℝ) _ _).symm
      · exact (coord_eq_zero_of_eq_one hk hc).trans
          (Pi.single_eq_of_ne (M := fun _ : Fin 4 => ℝ) hc _).symm
    rw [g.j_liftH h hcone hS, hq'] at hy
    exact IsNear.unique ⟨⟨⟨t, y.1⟩, hne⟩, i, ξ, hy', rfl, rfl⟩ hy

end LiftedVertex

namespace DecoratedRepresentation

variable {n : ℕ}

/-- A decoration is equivariant. -/
theorem vertexCoset_smul {Y : Type*} [TopologicalSpace Y] {ι : C(↥(g.idealVerticesᶜ), Y)} {y₀ : Y}
    (d : DecoratedRepresentation g ι y₀ n) (p : FundamentalGroup Y y₀) (v : LiftedVertex g ι y₀) :
    d.vertexCoset (p • v) = d.rep p • d.vertexCoset v := by
  obtain ⟨t, ξ, i⟩ := v
  exact d.coset_equivariant p t ξ i

variable (d : DecoratedRepresentation g (g.complementMap h hcone) x₀ n)

/-- The point of the cover is near a vertex with the coset `c`. -/
def HasCoset (w : UniversalCover M x₀)
    (c : Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) : Prop :=
  ∃ v, LiftedVertex.IsNear w v ∧ d.vertexCoset v = c

variable {d} in
/-- **The coset near a vertex is unique.** -/
theorem HasCoset.unique {w : UniversalCover M x₀}
    {c c' : Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n}
    (hc : d.HasCoset w c) (hc' : d.HasCoset w c') : c = c' := by
  obtain ⟨v, hv, rfl⟩ := hc
  obtain ⟨v', hv', rfl⟩ := hc'
  rw [hv.unique hv']

variable {d} in
/-- The translate has the translated coset. -/
lemma HasCoset.smul {w : UniversalCover M x₀}
    {c : Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n}
    (hc : d.HasCoset w c) (p : FundamentalGroup M x₀) :
    d.HasCoset (UniversalCover.loopTrans (MulOpposite.op p⁻¹) w) (d.rep p • c) := by
  obtain ⟨v, hv, rfl⟩ := hc
  exact ⟨p • v, hv.smul p, d.vertexCoset_smul p v⟩

/-- **A decoration gives an equivariant coset at every ideal point**, and the coset at every
ideal vertex of every cell is that of the ideal point. -/
theorem exists_ballCoset {H : Type w} {P : Type w'} [TopologicalSpace H]
    [MulAction (FundamentalGroup M x₀) H] [MulAction (FundamentalGroup M x₀) P]
    {S : BallSystem (FundamentalGroup M x₀) H P} {j : H → UniversalCover M x₀}
    {cone : P → BoundaryCollapse M} (hS : IsCollarSystem S j cone) :
    ∃ v : P → Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n,
      (∀ (p : FundamentalGroup M x₀) q, v (p • q) = d.rep p • v q) ∧
      (∀ q, ∀ᶠ z in deepFilter S j cone q, d.HasCoset (j z) (v q)) ∧
      ∀ (t : τ) (ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t))) (i : Fin 4)
        (q : P), g.coverCell h hcone hS t ξ (stdSimplex.vertex i) = S.ideal q →
        d.coset t ξ i = v q := by
  obtain ⟨v, hv, hvn, hvc⟩ := LiftedVertex.exists_ballVertex (hcone := hcone) hS
  exact ⟨fun q => d.vertexCoset (v q),
    fun p q => (congrArg d.vertexCoset (hv p q)).trans (d.vertexCoset_smul p _),
    fun q => (hvn q).mono fun _ hz => ⟨_, hz, rfl⟩,
    fun t ξ i q hq => congrArg d.vertexCoset (hvc t ξ i q hq)⟩

end DecoratedRepresentation

end Ptolemy

end
