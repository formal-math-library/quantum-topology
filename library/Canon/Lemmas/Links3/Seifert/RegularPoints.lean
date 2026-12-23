/-
The regular points of the base of a Seifert fibration and its local trivialisations.
-/
import Canon.Lemmas.FurtherTheory.Manifold3.WindingAnnulus
import Canon.Lemmas.Manifold3.LevelTorus
import Canon.Lemmas.Manifold3.SeifertFibred.Section
import Canon.Lemmas.NormalSurfaces.SeifertBase.Charts
import Canon.Published3.Seifert.Base
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Regular points and local trivialisations

A point of the base of a Seifert fibration is regular exactly when the projection to the base is a
trivial circle bundle over a neighbourhood of it.

## Main results

* `Published3.Seifert.exists_trivialization`: over a regular point there is a trivialisation.
* `Published3.Seifert.mem_regularPoints_of_trivialization`: the converse.
-/

open Set Topology Metric Bundle Manifold3 NormalSurfaces.SeifertBase

namespace Published3.Seifert

variable {M : Type*} [TopologicalSpace M] (S : SeifertFibration M)

/-- Around a point of the closed disc there is, inside any given neighbourhood, a neighbourhood that
is homeomorphic to the closed disc. -/
theorem exists_nhds_homeomorph_disc (v : closedBall (0 : ℂ) 1) {O : Set (closedBall (0 : ℂ) 1)}
    (hO : O ∈ 𝓝 v) : ∃ K ⊆ O, K ∈ 𝓝 v ∧ Nonempty (K ≃ₜ closedBall (0 : ℂ) 1) := by
  obtain ⟨r, hr, hrO⟩ := nhds_basis_closedBall.mem_iff.1 hO
  set s : Set ℂ := closedBall (v : ℂ) r ∩ closedBall 0 1 with hs
  have hconv : Convex ℝ s := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have hclosed : IsClosed s := isClosed_closedBall.inter isClosed_closedBall
  have hint : (interior s).Nonempty := by
    have hv : (v : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]
      exact v.2
    obtain ⟨w, hw, hwv⟩ := Metric.mem_closure_iff.1 hv r hr
    refine ⟨w, interior_maximal (inter_subset_inter ball_subset_closedBall ball_subset_closedBall)
      (isOpen_ball.inter isOpen_ball) ⟨?_, hw⟩⟩
    rwa [mem_ball, dist_comm]
  obtain ⟨h, -, hh, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hint
    (isBounded_closedBall.subset inter_subset_left)
  rw [hclosed.closure_eq] at hh
  refine ⟨closedBall v r, hrO, closedBall_mem_nhds v hr, ⟨?_⟩⟩
  have e₁ : (closedBall v r : Set (closedBall (0 : ℂ) 1)) ≃ₜ s :=
    { toFun := fun x => ⟨x.1.1, x.2, x.1.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact e₁.trans ((h.image s).trans (Homeomorph.setCongr hh))

variable {S}

/-- Two points lie on one fibre of the solid torus of type `(0, 1)` when they have one disc
coordinate. -/
theorem fibredSolidTorus_zero_one_iff {x y : closedBall (0 : ℂ) 1 × Circle} :
    fibredSolidTorus 0 1 x y ↔ x.1 = y.1 := by
  constructor
  · rintro ⟨θ, h, -⟩
    exact Subtype.ext (by simpa using h.symm)
  · intro h
    exact ⟨y.2 / x.2, by simp [h], by simp⟩

/-- A point over which the projection is locally a trivial circle bundle is regular. -/
theorem mem_regularPoints_of_trivialization {b : Quotient S.fibres}
    (e : Trivialization Circle (Quotient.mk S.fibres)) (hb : b ∈ e.baseSet) :
    b ∈ regularPoints S := by
  obtain ⟨D, hD⟩ := exists_discChart S b
  obtain ⟨v, rfl⟩ := interior_subset hD
  obtain ⟨K, hKe, hK, ⟨h⟩⟩ := exists_nhds_homeomorph_disc v
    ((e.open_baseSet.preimage D.isClosedEmbedding_disc.continuous).mem_nhds hb)
  have hB : D.disc '' K ⊆ e.baseSet := image_subset_iff.2 hKe
  have hBn : D.disc '' K ∈ 𝓝 (D.disc v) := by
    rw [D.isClosedEmbedding_disc.isInducing.nhds_eq_comap] at hK
    obtain ⟨G, hG, hGK⟩ := hK
    filter_upwards [hG, isOpen_interior.mem_nhds hD] with c hc hcr
    obtain ⟨w, rfl⟩ := interior_subset hcr
    exact mem_image_of_mem _ (hGK hc)
  refine ⟨Quotient.mk S.fibres ⁻¹' (D.disc '' K), (e.preimageHomeomorph hB).trans
    (((D.isClosedEmbedding_disc.isEmbedding.homeomorphImage K).symm.trans h).prodCongr
      (.refl _)), ?_, ?_, ?_⟩
  · refine mem_nhdsSet_iff_forall.2 fun x hx => ?_
    exact S.continuous_fibreMk.continuousAt.preimage_mem_nhds (by rwa [← hx] at hBn)
  · intro x y hxy hx
    rwa [mem_preimage, ← Quotient.sound hxy]
  · ext x y
    refine Iff.trans ?_ fibredSolidTorus_zero_one_iff.symm
    simp [Setoid.comap_rel, Subtype.ext_iff, Quotient.eq]

/-- Over a neighbourhood of a regular point the projection is a trivial circle bundle. -/
theorem exists_trivialization {b : Quotient S.fibres} (hb : b ∈ regularPoints S) :
    ∃ e : Trivialization Circle (Quotient.mk S.fibres), b ∈ e.baseSet := by
  classical
  obtain ⟨N, e, hN, hsat, he⟩ := hb
  have hrel : ∀ x y : N, S.fibres x y ↔ (e x).1 = (e y).1 := fun x y =>
    (Setoid.ext_iff.1 he x y).trans fibredSolidTorus_zero_one_iff
  set f : M → Quotient S.fibres := Quotient.mk S.fibres with hf
  have hfo : IsOpenMap f := S.isOpenMap_fibreMk
  have hfc : Continuous f := S.continuous_fibreMk
  set U : Set (Quotient S.fibres) := interior (f '' N) with hU
  have hUN : ∀ {x}, f x ∈ U → x ∈ N := fun hx => by
    obtain ⟨y, hy, hyx⟩ := interior_subset hx
    exact hsat y _ (Quotient.exact hyx) hy
  have hbU : b ∈ U := by
    obtain ⟨O, hO, hbO, hON⟩ := mem_nhdsSet_iff_exists.1 hN
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective b
    exact interior_maximal (image_mono hON) (hfo O hO) (mem_image_of_mem f (hbO rfl))
  -- the coordinates of the solid torus, and the disc coordinate on the base
  let g : M → closedBall (0 : ℂ) 1 × Circle := fun x =>
    if hx : x ∈ N then e ⟨x, hx⟩ else (⟨0, mem_closedBall_self zero_le_one⟩, 1)
  have hg : ∀ x : N, g x = e x := fun x => dif_pos x.2
  let s : Quotient S.fibres → M := Function.surjInv Quotient.mk_surjective
  have hs : ∀ c, f (s c) = c := Function.surjInv_eq Quotient.mk_surjective
  have hz : ∀ {x}, f x ∈ U → (g (s (f x))).1 = (g x).1 := fun {x} hx => by
    have hx' := hUN (x := s (f x)) ((hs (f x)).symm ▸ hx)
    rw [hg ⟨_, hx'⟩, hg ⟨x, hUN hx⟩]
    exact (hrel _ _).1 (Quotient.exact (hs (f x)))
  have hgc : ContinuousOn g (f ⁻¹' U) := by
    refine ContinuousOn.mono (s := N) ?_ fun x hx => hUN hx
    rw [continuousOn_iff_continuous_domRestrict]
    exact e.continuous.congr fun x => (hg x).symm
  have hUo : IsOpen (f ⁻¹' U) := isOpen_interior.preimage hfc
  have hzc : ContinuousOn (fun c => (g (s c)).1) U := fun c hc => by
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective c
    refine ContinuousAt.continuousWithinAt (Filter.Tendsto.mono_left ?_ (hfo.nhds_le x))
    refine Filter.tendsto_map'_iff.2 ?_
    have h1 : Filter.Tendsto (fun y => (g y).1) (𝓝 x) (𝓝 (g x).1) :=
      (continuous_fst.continuousAt.comp (hgc.continuousAt (hUo.mem_nhds hc)))
    change Filter.Tendsto _ _ (𝓝 (g (s (f x))).1)
    rw [hz hc]
    exact h1.congr' (Filter.mem_of_superset (hUo.mem_nhds hc) fun y hy => (hz hy).symm)
  have hinv : ∀ c ∈ U, ∀ w : Circle, f (e.symm ((g (s c)).1, w)) = c := fun c hc w => by
    have hc' := hUN (x := s c) ((hs c).symm ▸ hc)
    conv_rhs => rw [← hs c]
    refine Quotient.sound ((hrel _ ⟨_, hc'⟩).2 ?_)
    rw [e.apply_symm_apply, hg ⟨_, hc'⟩]
  exact ⟨
    { toFun := fun x => (f x, (g x).2)
      invFun := fun c => e.symm ((g (s c.1)).1, c.2)
      source := f ⁻¹' U
      target := U ×ˢ univ
      map_source' := fun x hx => ⟨hx, mem_univ _⟩
      map_target' := fun c hc => mem_preimage.2 ((hinv c.1 hc.1 c.2).symm ▸ hc.1)
      left_inv' := fun x hx => by
        simp only [hz hx, Prod.mk.eta, hg ⟨x, hUN hx⟩, e.symm_apply_apply]
      right_inv' := fun c hc => Prod.ext (hinv c.1 hc.1 c.2) (by
        simp only [hg, e.apply_symm_apply])
      open_source := hUo
      open_target := isOpen_interior.prod isOpen_univ
      continuousOn_toFun := hfc.continuousOn.prodMk (continuous_snd.comp_continuousOn hgc)
      continuousOn_invFun := (continuous_subtype_val.comp e.symm.continuous).comp_continuousOn
        ((hzc.comp continuousOn_fst fun c hc => hc.1).prodMk continuousOn_snd)
      baseSet := U
      open_baseSet := isOpen_interior
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun x _ => rfl }, hbU⟩

/-- A partial homeomorphism turns an open embedding into its source into an open embedding. -/
theorem isOpenEmbedding_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (e : OpenPartialHomeomorph Y Z) {g : X → Y} (hg : IsOpenEmbedding g)
    (h : ∀ x, g x ∈ e.source) : IsOpenEmbedding (e ∘ g) :=
  .of_continuous_injective_isOpenMap (e.continuousOn.comp_continuous hg.continuous h)
    (fun x y hxy => hg.injective (e.injOn (h x) (h y) hxy)) fun O hO => by
      rw [image_comp]
      exact e.isOpen_image_of_subset_source (hg.isOpenMap O hO) (image_subset_iff.2 fun x _ => h x)

/-- A regular point in the interior of the base is the centre of a disc of regular fibres. -/
theorem exists_isRegularDisc {b : Quotient S.fibres} (hb : b ∈ regularPoints S)
    (hi : b ∈ Published3.Seifert.baseInterior S) :
    ∃ φ j, S.IsRegularDisc φ j ∧ j 0 = b := by
  obtain ⟨e, he⟩ := exists_trivialization hb
  obtain ⟨c, hc⟩ := exists_plane_chart S ⟨b, hi⟩
  have hO : IsOpen (NormalSurfaces.SeifertBase.baseInterior S) := isOpen_baseInterior S
  -- a disc around the point inside the domain of the trivialisation
  have hW : c.symm ⁻¹' (Subtype.val ⁻¹' e.baseSet) ∩ c.target ∈ 𝓝 (c ⟨b, hi⟩) := by
    refine Filter.inter_mem ((c.continuousAt_symm (c.map_source hc)).preimage_mem_nhds ?_)
      (c.open_target.mem_nhds (c.map_source hc))
    rw [c.left_inv hc]
    exact (e.open_baseSet.preimage continuous_subtype_val).mem_nhds he
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 hW
  have hd : ∀ v, discMap (c ⟨b, hi⟩) r v ∈ _ := fun v => hrW (discMap_mem_ball _ hr v)
  let j : ℂ → Quotient S.fibres := fun v => (c.symm (discMap (c ⟨b, hi⟩) r v)).1
  have hj : IsOpenEmbedding j := hO.isOpenEmbedding_subtypeVal.comp
    (isOpenEmbedding_comp c.symm (isOpenEmbedding_discMap _ hr) fun v => (hd v).2)
  have hje : ∀ v, j v ∈ e.baseSet := fun v => (hd v).1
  let φ : ℂ × Circle → M := e.toOpenPartialHomeomorph.symm ∘ Prod.map j id
  have hφ : IsOpenEmbedding φ := isOpenEmbedding_comp e.toOpenPartialHomeomorph.symm
    (hj.prodMap .id) fun a => e.mem_target.2 (hje a.1)
  have hπ : ∀ a, S.fibreMk (φ a) = j a.1 := fun a => e.proj_symm_apply' (hje a.1)
  refine ⟨φ, j, ⟨⟨hφ, isCoprime_zero_left.2 (by simp), one_ne_zero, fun a x => ?_⟩, hj, hπ⟩, ?_⟩
  · rw [← S.fibreMk_eq_iff, hπ]
    constructor
    · intro h
      have hx : x ∈ e.source := e.mem_source.2 (show S.fibreMk x ∈ _ from h ▸ hje a.1)
      refine ⟨(e x).2 / a.2, ?_⟩
      have h1 : φ (tubeAct 0 1 ((e x).2 / a.2) a) = e.toOpenPartialHomeomorph.symm (e x) := by
        refine congrArg e.toOpenPartialHomeomorph.symm (Prod.ext ?_ ?_)
        · exact (by simp [tubeAct, h] : j (tubeAct 0 1 ((e x).2 / a.2) a).1 = S.fibreMk x).trans
            (e.coe_fst hx).symm
        · simp [tubeAct]
      rw [h1]
      exact (e.left_inv hx).symm
    · rintro ⟨θ, rfl⟩
      rw [hπ]
      simp [tubeAct]
  · simp only [j, discMap_zero, c.left_inv hc]

/-- The fibres with a tube of type `(0, 1)` around them are the regular points in the interior of
the base. -/
theorem regularPart_eq (S : SeifertFibration M) :
    S.regularPart = regularPoints S ∩ Published3.Seifert.baseInterior S := by
  ext b
  constructor
  · intro hb
    obtain ⟨φ, j, h, rfl, -⟩ := S.exists_isRegularDisc hb Filter.univ_mem
    have hmem : ∀ {x v}, S.fibreMk x = j v → ∃ w, x = φ (v, w) := fun {x v} hx => by
      obtain ⟨θ, rfl⟩ := (h.isTube.rel_iff (v, 1) x).1
        (S.fibreMk_eq_iff.1 ((h.fibreMk_eq (v, 1)).trans hx.symm))
      exact ⟨θ, by simp [tubeAct]⟩
    refine ⟨?_, ?_⟩
    · let f : closedBall (0 : ℂ) 1 × Circle → M := φ ∘ Prod.map Subtype.val id
      have hf : IsEmbedding f :=
        h.isTube.isOpenEmbedding.isEmbedding.comp (IsEmbedding.subtypeVal.prodMap .id)
      have hπf : ∀ a, S.fibreMk (f a) = j a.1 := fun a => h.fibreMk_eq _
      refine ⟨range f, hf.toHomeomorph.symm, mem_nhdsSet_iff_exists.2 ⟨φ '' {a | ‖a.1‖ < 1},
        h.isTube.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_fst.norm continuous_const),
        fun x hx => ?_, ?_⟩, ?_, ?_⟩
      · obtain ⟨w, rfl⟩ := hmem (show S.fibreMk x = j 0 from hx)
        exact mem_image_of_mem φ (by simp)
      · rintro _ ⟨⟨v, w⟩, hv, rfl⟩
        exact ⟨(⟨v, mem_closedBall_zero_iff.2 (le_of_lt (show ‖v‖ < 1 from hv))⟩, w), rfl⟩
      · rintro _ y hxy ⟨a, rfl⟩
        obtain ⟨w, rfl⟩ := hmem (x := y) ((S.fibreMk_eq_iff.2 hxy).symm.trans (hπf a))
        exact ⟨(a.1, w), rfl⟩
      · ext ⟨_, a, rfl⟩ ⟨_, a', rfl⟩
        refine Iff.trans ?_ fibredSolidTorus_zero_one_iff.symm
        have hs : ∀ a, hf.toHomeomorph.symm ⟨f a, mem_range_self a⟩ = a :=
          hf.toHomeomorph.symm_apply_apply
        rw [hs, hs, ← h.isOpenEmbedding.injective.eq_iff.trans Subtype.val_inj, ← hπf, ← hπf,
          S.fibreMk_eq_iff]
        rfl
    · rintro ⟨x, hx, hx0⟩
      obtain ⟨w, rfl⟩ := hmem (show S.fibreMk x = j 0 from hx0)
      rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding h.isTube.isOpenEmbedding,
        TorusBoundary.boundary_complex_prod_circle] at hx
      exact hx
  · rintro ⟨hb, hi⟩
    obtain ⟨φ, j, h, rfl⟩ := exists_isRegularDisc hb hi
    exact h.range_subset (mem_range_self 0)

/-- The fibred solid torus is Seifert fibred by its fibres. -/
theorem exists_solidTorus {p : ℤ} {q : ℕ} (hpq : IsCoprime p q) (hq : q ≠ 0) :
    ∃ S : SeifertFibration (closedBall (0 : ℂ) 1 × Circle), S.fibres = fibredSolidTorus p q :=
  ⟨.ofLocalModels FurtherTheory.isOrientableManifold_discCircle (fibredSolidTorus p q) fun _ =>
    ⟨univ, p, q, Homeomorph.Set.univ _, Filter.univ_mem, fun _ _ _ _ => mem_univ _, hpq,
      Int.natCast_ne_zero.2 hq, fun _ _ => Iff.rfl⟩, rfl⟩

end Published3.Seifert
