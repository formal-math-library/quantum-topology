/-
Signs on the top simplices of a triangulation orient the manifold.
-/
import Canon.Lemmas.AlgebraicTopology.RelChainClassMap
import Canon.Lemmas.Checks.OpenClosed.BoundaryMaps
import Canon.Lemmas.Manifold.ChartSign
import Canon.Lemmas.Manifold.LocalCycleHomotopy
import Canon.Lemmas.ShortProofs.TuraevViro.Invariance.InteriorOrientation
import Canon.Lemmas.TopManifold.RelativeFundamentalClass
import Canon.Lemmas.Triangulation.BoundarySigns
import Canon.Lemmas.Triangulation.ClosedManifoldOrientation
import Canon.Triangulation.PositiveOrdering

/-!
# Orientations by signs of top simplices

A `C¹` triangulation of an oriented manifold with boundary gives a sign to every top simplex, and
the signed sum of the top simplices is a cycle modulo the boundary.  Conversely, signs whose sum is
a cycle modulo the boundary come from an orientation, for each triangulation.

## Main results

* `TriangulationB.exists_orientation_isFundamentalCycle`.
-/

open AlgebraicTopology Module Set Topology TopManifold TopologicalSpace
open scoped Manifold

noncomputable section

namespace TriangulationB

/-- The points of a simplex with positive coordinates form a connected set. -/
theorem isPreconnected_setOf_forall_pos (n : ℕ) :
    IsPreconnected {b : stdSimplex ℝ (Fin (n + 1)) | ∀ i, 0 < b i} := by
  refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 (Convex.isPreconnected ?_)
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  exact ⟨⟨_, convex_stdSimplex ℝ _ x.2 y.2 ha hb hab⟩,
    fun i => convex_Ioi (0 : ℝ) (hx i) (hy i) ha hb hab, rfl⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {T : TriangulationB M} {d : ℕ}

variable (I) in
include I in
/-- A simplex of the dimension of the manifold is a face of no other. -/
theorem Simplex.eq_of_subset (hd : finrank ℝ E = d) (s : T.Simplex d) {t : Finset _}
    (ht : t ∈ T.complex.faces) (hst : s.1 ⊆ t) : t = s.1 := by
  have hc : 0 < t.card := Finset.card_pos.2 (T.nonempty_of_mem t ht)
  have h := Simplex.le_finrank I (T := T) (d := t.card - 1)
    ⟨t, ht, (Nat.sub_add_cancel hc).symm⟩
  exact (Finset.eq_of_subset_of_card_le hst (by rw [s.2.2]; omega)).symm

/-- Points inside a top simplex are interior points of the manifold. -/
theorem Simplex.isInteriorPoint_toSingular (hd : finrank ℝ E = d) (s : T.Simplex d)
    {b : stdSimplex ℝ (Fin (d + 1))} (hb : ∀ i, b i ≠ 0) : I.IsInteriorPoint (s.toSingular b) := by
  let κ : stdSimplex ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d) := fun c =>
    WithLp.toLp 2 fun i => c i.succ
  have hκ : Continuous κ := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (continuous_apply _).comp continuous_subtype_val)
  have hsum : ∀ c : stdSimplex ℝ (Fin (d + 1)), c 0 = 1 - ∑ i, κ c i := fun c => by
    have h := c.2.2
    rw [Fin.sum_univ_succ] at h
    exact eq_sub_of_add_eq h
  have hκD : ∀ (c) (h : κ c ∈ openSimplex d), barycentric ⟨κ c, h⟩ = c := fun c h =>
    Subtype.ext (funext fun i => i.cases (hsum c).symm fun _ => rfl)
  have hpos : ∀ i, 0 < b i := fun i => (b.2.1 i).lt_of_ne (hb i).symm
  have hbD : κ b ∈ openSimplex d := ⟨fun i => hpos _, by linarith [hsum b, hpos 0]⟩
  let g : EuclideanSpace ℝ (Fin d) → M := fun t => by
    classical exact if h : t ∈ openSimplex d then s.toSingular (barycentric ⟨t, h⟩) else
      s.toSingular b
  have hg : ∀ t (h : t ∈ openSimplex d), g t = s.toSingular (barycentric ⟨t, h⟩) := fun t h =>
    dif_pos h
  have h := Manifold.isInteriorPoint_of_chart (I := I) (D := openSimplex d) (g := g) (by simp [hd])
    (openSimplex d).isOpen ?_ (fun t ht t' ht' e => ?_) (fun U hUD hU => ?_) hbD
  · rwa [hg _ hbD, hκD] at h
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (s.toSingular.continuous.comp ?_).congr fun t => (hg t.1 t.2).symm
    refine Continuous.subtype_mk (continuous_pi fun i => i.cases ?_ fun j => ?_) _
    · exact continuous_const.sub (continuous_finsetSum _ fun i _ => by fun_prop)
    · show Continuous fun t : openSimplex d => t.1 j
      fun_prop
  · rw [hg t ht, hg t' ht'] at e
    have e' := s.isEmbedding_toSingular.injective e
    ext i
    exact congrFun (congrArg Subtype.val e') i.succ
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨t, ht, rfl⟩
    have hc : ∀ i, barycentric ⟨t, hUD ht⟩ i ≠ 0 := fun i => i.cases
      (sub_pos.2 (hUD ht).2).ne' fun i => ((hUD ht).1 i).ne'
    rw [hg t (hUD ht), ← s.isEmbedding_toSingular.isInducing.map_nhds_of_mem _
      (s.range_toSingular_mem_nhds (fun _ => s.eq_of_subset I hd) hc)]
    refine Filter.mem_of_superset (Filter.image_mem_map ((hU.preimage hκ).mem_nhds ht)) ?_
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨κ c, hc, by rw [hg _ (hUD hc), hκD]⟩

/-- A chain of signs with boundary in the boundary generates the local homology inside the
manifold. -/
theorem span_relChainClass_signedChain (hd : finrank ℝ E = d + 1) {ε : T.Simplex (d + 1) → ℤˣ}
    (hε : singularChainBoundary M (d + 1) (T.signedChain ε) ∈ singularChainsIn M (I.boundary M) d)
    {x : M} (hx : I.IsInteriorPoint x) :
    Submodule.span ℤ {relChainClass ({x}ᶜ : Set M) (d + 1) (T.signedChain ε)} = ⊤ := by
  have : T2Space M := T.toHomeomorph.t2Space
  -- near an interior point the chain generates everywhere or nowhere
  have hnear : ∀ x : M, I.IsInteriorPoint x → ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ y' ∈ N,
      Submodule.span ℤ {relChainClass ({y}ᶜ : Set M) (d + 1) (T.signedChain ε)} = ⊤ →
        Submodule.span ℤ {relChainClass ({y'}ᶜ : Set M) (d + 1) (T.signedChain ε)} = ⊤ := by
    intro x hx
    obtain ⟨e, he⟩ := (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph I x).1 hx
    obtain ⟨N, hN, hNi, h⟩ := exists_nhds_relChainClass_of_mem_source e he
      ((Brouwer.isOpen_manifoldInterior I).mem_nhds hx) (d + 1)
    refine ⟨N, hN, fun y hy y' hy' => (h _ (singularChainsIn_mono (fun z hz hzN => ?_) _ hε)
      y hy y' hy').2⟩
    rw [← I.compl_interior] at hz
    exact hz (hNi hzN)
  -- inside a top simplex it generates at one point, hence at all
  have hin : ∀ (s : T.Simplex (d + 1)) (b : stdSimplex ℝ (Fin (d + 2))), (∀ i, 0 < b i) →
      Submodule.span ℤ {relChainClass ({s.toSingular b}ᶜ : Set M) (d + 1) (T.signedChain ε)} =
        ⊤ := by
    classical
    intro s b hb
    obtain ⟨b₀, hb₀, hgen⟩ := Simplex.exists_bijective_smul_ofSimplex.{0} d
    have hb₀' : singularChainBoundary M (d + 1) (T.signedChain ε) ∈
        singularChainsIn M {s.toSingular b₀}ᶜ d := by
      refine singularChainsIn_mono (fun z hz hzs => ?_) _ hε
      rw [← I.compl_interior, show z = s.toSingular b₀ from hzs] at hz
      exact hz (s.isInteriorPoint_toSingular hd hb₀)
    have h₀ : Submodule.span ℤ
        {relChainClass ({s.toSingular b₀}ᶜ : Set M) (d + 1) (T.signedChain ε)} = ⊤ := by
      rw [signedChain, relChainClass_sum_single_of_mem s hb₀ hb₀', relChainClass_single s hb₀]
      exact (span_smul_eq_top_iff (hgen T s fun _ => s.eq_of_subset I hd)).2 (ε s).isUnit
    have key := (isPreconnected_setOf_forall_pos (d + 1)).constant
      (f := fun b => decide (Submodule.span ℤ
        {relChainClass ({s.toSingular b}ᶜ : Set M) (d + 1) (T.signedChain ε)} = ⊤))
      (fun a ha => ?_) (show b₀ ∈ _ from fun i => lt_of_le_of_ne (b₀.2.1 i) (hb₀ i).symm)
      (show b ∈ _ from hb)
    · exact of_decide_eq_true (key.symm.trans (decide_eq_true h₀))
    · obtain ⟨N, hN, h⟩ := hnear (s.toSingular a)
        (s.isInteriorPoint_toSingular hd fun i => (ha i).ne')
      refine Filter.Tendsto.congr' (f₁ := fun _ => decide (Submodule.span ℤ
        {relChainClass ({s.toSingular a}ᶜ : Set M) (d + 1) (T.signedChain ε)} = ⊤)) ?_
          tendsto_const_nhds
      filter_upwards [mem_nhdsWithin_of_mem_nhds (s.toSingular.continuous.continuousAt hN)]
        with c hc
      exact decide_eq_decide.2 ⟨h _ (mem_of_mem_nhds hN) _ hc, h _ hc _ (mem_of_mem_nhds hN)⟩
  obtain ⟨N, hN, h⟩ := hnear x hx
  obtain ⟨s, b, hb, hbN⟩ : ∃ (s : T.Simplex (d + 1)) (b : stdSimplex ℝ (Fin (d + 2))),
      (∀ i, 0 < b i) ∧ s.toSingular b ∈ N := by
    have h := T.exists_simplex_toSingular_mem hx hN
    rw [hd] at h
    exact h
  exact h _ hbN _ (mem_of_mem_nhds hN) (hin s b hb)

omit [FiniteDimensional ℝ E] [ChartedSpace H M] in
/-- A chain that is a cycle modulo a closed set and generates the local homology off it belongs to
an orientation of the complement. -/
theorem exists_rOrientation_homologousRel [T2Space M] [RegularSpace M] {B : Set M}
    (hB : IsClosed B) {z : singularChain M (d + 1)}
    (hz : singularChainBoundary M (d + 1) z ∈ singularChainsIn M B d)
    (hgen : ∀ x ∉ B, Submodule.span ℤ {relChainClass ({x}ᶜ : Set M) (d + 1) z} = ⊤) :
    ∃ ν : ROrientation ℤ (d + 1) ↥Bᶜ, ∀ (x : ↥Bᶜ) (c : singularChain ↥Bᶜ (d + 1)),
      singularChainBoundary ↥Bᶜ (d + 1) c ∈ singularChainsIn ↥Bᶜ {x}ᶜ d →
        relChainClass ({x}ᶜ : Set ↥Bᶜ) (d + 1) c = (ν.toFun x).val →
          HomologousRel ({(x : M)}ᶜ : Set M)
            (singularChainPush (d + 1) ⟨Subtype.val, continuous_subtype_val⟩ c) z := by
  have hzx : ∀ x ∉ B, singularChainBoundary M (d + 1) z ∈ singularChainsIn M ({x}ᶜ : Set M) d :=
    fun x hx => singularChainsIn_mono (subset_compl_singleton_iff.2 hx) _ hz
  have hcl : ∀ x : ↥Bᶜ, (relativeHomology.map ℤ (ContinuousMap.id M)
      (subset_univ B) (subset_univ ({(x : M)}ᶜ : Set M)) (mapsTo_univ _ _)
      (mapsTo_id_compl_singleton_val x) (d + 1)).hom (relChainClass B (d + 1) z) =
      relChainClass ({(x : M)}ᶜ : Set M) (d + 1) z := fun x => by
    have h := map_relChainClass (n := d + 1) (ContinuousMap.id M)
      (mapsTo_id_compl_singleton_val x) hz
    rwa [show singularChainPush (d + 1) (ContinuousMap.id M) z = z from Finsupp.mapDomain_id] at h
  obtain ⟨ν, hν⟩ := exists_rOrientation_of_span_map_eq_top (R := ℤ) hB
    (relChainClass B (d + 1) z) fun x => by
      rw [hcl x]
      exact hgen x x.2
  refine ⟨ν, fun x c hc hcν => ?_⟩
  have h := map_relChainClass (n := d + 1)
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Bᶜ, M)) (mapsTo_val_compl_singleton x) hc
  rw [hcν, hν x, hcl x] at h
  exact homologousRel_of_relChainClass_eq (d := d) (by
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn d _ (mapsTo_val_compl_singleton x) hc)
    (hzx x x.2) h.symm

variable [IsManifold I 1 M]

variable (I) in
/-- An orientation of the interior is the restriction of one of the manifold. -/
theorem exists_restrictOpens_eq {U : Opens M} (hU : (U : Set M) = I.interior M)
    (oU : Manifold.Orientation I U) :
    ∃ o : Manifold.Orientation I M, o.restrictOpens U = oU := by
  obtain ⟨o, ho⟩ := ShortProofs.TVInvariance.exists_orientation_extend U (fun x N hN => by
    obtain ⟨V, hV, hxV, hVN, hc⟩ := Checks.exists_isOpen_isPreconnected_inter_interior (I := I) x hN
    obtain ⟨y, hy, hyV⟩ := (I.dense_interior (M := M)).exists_mem_open hV ⟨x, hxV⟩
    exact ⟨V, hV, hxV, hVN, by rwa [hU], y, hyV, by rwa [hU]⟩) oU
  refine ⟨o, ?_⟩
  have h : (o.restrictOpens U).toFun = oU.toFun := funext ho
  cases oU
  cases h
  rfl

/-- **The orientation of signs.**  Signs on the top simplices of a triangulation whose chain has its
boundary in the boundary of the manifold are those of an orientation. -/
theorem exists_orientation_isFundamentalCycle (hd : finrank ℝ E = d + 1)
    {ε : T.Simplex (d + 1) → ℤˣ}
    (hε : singularChainBoundary M (d + 1) (T.signedChain ε) ∈
      singularChainsIn M (I.boundary M) d) :
    ∃ o : Manifold.Orientation I M, Manifold.IsFundamentalCycle o (T.signedChain ε) := by
  have : T2Space M := T.toHomeomorph.t2Space
  have : CompactSpace M :=
    have : CompactSpace T.complex.stdRealization := inferInstance
    T.toHomeomorph.compactSpace
  have hB : IsClosed (I.boundary M) := by
    rw [← isOpen_compl_iff, ModelWithCorners.compl_boundary]
    exact Brouwer.isOpen_manifoldInterior I
  let U : Opens M := ⟨(I.boundary M)ᶜ, hB.isOpen_compl⟩
  have hUi : ∀ z : M, z ∈ U ↔ I.IsInteriorPoint z := fun z =>
    Set.ext_iff.1 ModelWithCorners.compl_boundary z
  have : BoundarylessManifold I U := ⟨fun z =>
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 ((hUi z).1 z.2)⟩
  obtain ⟨ν, hν⟩ := exists_rOrientation_homologousRel hB hε fun x hx =>
    span_relChainClass_signedChain hd hε ((hUi x).1 hx)
  obtain ⟨oU, hoU⟩ := SpineCalculus.exists_orientation_of_rOrientation (M := U) (I := I) hd
    d.succ_ne_zero ν
  obtain ⟨o, rfl⟩ := exists_restrictOpens_eq I (U := U) ModelWithCorners.compl_boundary oU
  refine ⟨o, hd, hε, fun x hx => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y : U, (y : M) = x := ⟨⟨x, (hUi x).2 hx⟩, rfl⟩
  obtain ⟨z, -, hz⟩ := Manifold.exists_forall_isLocalCycleAt (o.restrictOpens U) hd
    (isCompact_singleton (x := y)) fun _ _ => BoundarylessManifold.isInteriorPoint
  have hz : Manifold.IsLocalCycleAt (o.restrictOpens U) z y := hz y rfl
  have h1 := hz.push hd (⟨Subtype.val, continuous_subtype_val⟩ : C(U, M))
    BoundarylessManifold.isInteriorPoint hx
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero) (o.restrictOpens_preserves U _)
    fun _ hy => Subtype.ext hy
  exact h1.of_homologousRel (hν y z (hz.singularChainBoundary_mem hd) ((hoU y).2 z hz))

end TriangulationB
