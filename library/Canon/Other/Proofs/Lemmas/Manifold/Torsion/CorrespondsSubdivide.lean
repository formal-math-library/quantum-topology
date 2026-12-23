import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FieldIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.StiefelFieldSubdivision
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.Engulf
import Canon.Other.Proofs.Manifold.Torsion.SubdivisionEuler
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Analysis.Convex.Contractible

/-!
# The correspondence of Euler structures passes to subdivisions

The ball of a correspondence, pushed over the compact parts of the open simplices by an isotopy
that fixes the barycentres, carries the correspondence to a linear subdivision: off it the fields
of the two triangulations are homotopic, and in it the arcs are prolonged to the new centres.

## Main results

* `Canon.SmoothTriangulation.stiefelField_ne_zero_of_notMem_barycentres`;
* `Canon.SmoothTriangulation.Corresponds.subdivide`.
-/

noncomputable section

open Set Metric Filter Topology
open scoped Manifold unitInterval

namespace Canon

/-- Paths with the same ends in the range of an embedded simply connected space are homotopic. -/
theorem homotopic_of_mem_range {E X : Type*} [TopologicalSpace E] [SimplyConnectedSpace E]
    [TopologicalSpace X] {f : E → X} (hf : IsEmbedding f) {p q : X} {γ δ : Path p q}
    (hγ : ∀ t, γ t ∈ range f) (hδ : ∀ t, δ t ∈ range f) : γ.Homotopic δ := by
  choose g hg using hγ
  choose d hd using hδ
  obtain rfl : f (g 0) = p := (hg 0).trans γ.source
  obtain rfl : f (g 1) = q := (hg 1).trans γ.target
  have hgc : Continuous g := hf.continuous_iff.2 (γ.continuous.congr fun t => (hg t).symm)
  have hdc : Continuous d := hf.continuous_iff.2 (δ.continuous.congr fun t => (hd t).symm)
  let γ' : Path (g 0) (g 1) := ⟨⟨g, hgc⟩, rfl, rfl⟩
  let δ' : Path (g 0) (g 1) := ⟨⟨d, hdc⟩, hf.injective ((hd 0).trans δ.source),
    hf.injective ((hd 1).trans δ.target)⟩
  have eγ : γ'.map hf.continuous = γ := Path.ext (funext hg)
  have eδ : δ'.map hf.continuous = δ := Path.ext (funext hd)
  have h : (γ'.map hf.continuous).Homotopic (δ'.map hf.continuous) :=
    (SimplyConnectedSpace.paths_homotopic γ' δ').map ⟨f, hf.continuous⟩
  rwa [eγ, eδ] at h

namespace SmoothTriangulation

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] [Nonempty M] (T : SmoothTriangulation n M)

/-- The singular field of a triangulation vanishes at the barycentres. -/
theorem stiefelField_eq_zero_of_mem_barycentres {p : M} (hp : p ∈ T.barycentres) :
    T.stiefelField p = 0 := by
  obtain ⟨y, ⟨s, hs, hy⟩, rfl⟩ := hp
  have hne := (T.complex.isRelLowerSet_faces hs).1
  have hmem : (y : Fin T.numVertices → ℝ) ∈ closedSimplex s := by
    refine hy ▸ ⟨⟨fun i => ?_, ?_⟩, fun i hi => by simp [simplexBarycentre, hi]⟩
    · simp only [simplexBarycentre]
      split_ifs <;> positivity
    · simp [simplexBarycentre, Finset.sum_ite_mem, hne.card_pos.ne']
  have h0 : simplexField (y : Fin T.numVertices → ℝ) = 0 := by
    funext i
    have hk : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hne.card_pos.ne'
    simp only [simplexField, hy, simplexBarycentre, ite_pow, zero_pow two_ne_zero,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, Pi.zero_apply]
    split_ifs
    · field_simp; ring
    · simp
  rw [T.stiefelField_homeo hs y hmem, h0]
  exact map_zero _

/-- The singular field of a triangulation vanishes only at the barycentres. -/
theorem stiefelField_ne_zero_of_notMem_barycentres {p : M} (hp : p ∉ T.barycentres) :
    T.stiefelField p ≠ 0 := by
  classical
  obtain ⟨x, rfl⟩ := T.homeo.surjective p
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 x.2
  intro h
  rw [T.stiefelField_homeo ht x hxt] at h
  have h0 := T.injective_mfderivWithin t ht x hxt _ (sum_simplexField_eq_zero hxt)
    (fun v hv => by simp [simplexField, hxt.2 v hv]) h
  set x' : Fin T.numVertices → ℝ := (x : Fin T.numVertices → ℝ)
  set s := Finset.univ.filter fun i => x' i ≠ 0
  set Q := ∑ j, x' j ^ 2
  have hval : ∀ i ∈ s, x' i = Q := fun i hi =>
    (sub_eq_zero.1 ((mul_eq_zero.1 (congrFun h0 i)).resolve_left (Finset.mem_filter.1 hi).2)).symm
  have hsum : (s.card : ℝ) * Q = 1 := by
    rw [← hxt.1.2, ← Finset.sum_subset (s₁ := s) (Finset.subset_univ _)
      fun i _ hi => by simpa [s] using hi, Finset.sum_congr rfl hval]
    simp
  have hne : s.Nonempty := Finset.card_pos.1 (Nat.pos_of_ne_zero fun e => by simp [e] at hsum)
  have hst : s ⊆ t := fun i hi => by
    by_contra hit
    exact (Finset.mem_filter.1 hi).2 (hxt.2 i hit)
  refine hp ⟨x, ⟨s, (T.complex.isRelLowerSet_faces ht).2 hst hne, funext fun i => ?_⟩, rfl⟩
  by_cases hi : i ∈ s
  · rw [simplexBarycentre, if_pos hi]
    exact (hval i hi).trans (eq_inv_of_mul_eq_one_right hsum)
  · rw [simplexBarycentre, if_neg hi]
    simpa [s] using hi

/-- The correspondence passes to linear subdivisions. -/
theorem Corresponds.subdivide [T2Space M] [CompactSpace M]
    [CWComplex (univ : Set M)] [RelCWComplex.Finite (univ : Set M)] {T : SmoothTriangulation n M}
    {e : EulerStructure M} {u : NonsingularVectorField n M} (hu : T.Corresponds e u)
    (T' : SmoothTriangulation n M) (X' : CellularSubdivision M)
    (p : Fin T'.numVertices → Fin T.numVertices → ℝ)
    (hT' : letI := X'.cw; T'.IsBarycentricCellStructure)
    (hp : ∀ x : geometricRealization T'.complex, ∃ y : geometricRealization T.complex,
      (y : Fin T.numVertices → ℝ) = ∑ v, (x : Fin T'.numVertices → ℝ) v • p v ∧
        T'.homeo x = T.homeo y) :
    @SmoothTriangulation.Corresponds n M _ _ _ _ T' X'.cw X'.finite_space (X'.eulerEquiv e) u := by
  classical
  obtain ⟨⟨⟨cell, hcell⟩, hctr⟩, f, x₀, s, hf, ⟨z₀, hz₀, rfl⟩, rfl, harc, hhom⟩ := hu
  choose γ hγarc hγball using harc
  -- a margin, and the compact parts of the open simplices
  obtain ⟨δ, hδ, hsub⟩ := T.exists_areHomotopicOn_subdivision T' p hp
  set η := min δ (1 / ((T.numVertices : ℝ) + 1))
  have hη : 0 < η := lt_min hδ (by positivity)
  let K : Set M := T.homeo '' {x | ∀ i,
    (x : Fin T.numVertices → ℝ) i = 0 ∨ η ≤ (x : Fin T.numVertices → ℝ) i}
  have hKc : ∀ q ∉ K, q ∈ T.homeo '' {y | ∃ i, 0 < (y : Fin T.numVertices → ℝ) i ∧
      (y : Fin T.numVertices → ℝ) i < δ} := fun q hq => by
    obtain ⟨y, rfl⟩ := T.homeo.surjective q
    obtain ⟨i, hi⟩ := not_forall.1 fun h => hq ⟨y, h, rfl⟩
    push Not at hi
    obtain ⟨t, -, hyt⟩ := mem_iUnion₂.1 y.2
    exact ⟨y, ⟨i, (hyt.1.1 i).lt_of_ne' hi.1, hi.2.trans_le (min_le_left _ _)⟩, rfl⟩
  have hbK : T.barycentres ⊆ K := by
    rintro _ ⟨y, ⟨t, ht, hy⟩, rfl⟩
    refine ⟨y, fun i => ?_, rfl⟩
    rw [hy]
    by_cases hi : i ∈ t
    · refine Or.inr ((min_le_right _ _).trans ?_)
      rw [simplexBarycentre, if_pos hi, ← one_div]
      refine one_div_le_one_div_of_le (Nat.cast_pos.2 (Finset.card_pos.2 ⟨i, hi⟩)) ?_
      have : t.card ≤ T.numVertices := by simpa using t.card_le_univ
      exact (Nat.cast_le.2 this).trans (by linarith)
    · exact Or.inl (if_neg hi)
  have hb'K : T'.barycentres ⊆ K := fun q hq => by
    by_contra hqK
    obtain ⟨H, -, hne, -, hH1⟩ := hsub
    exact hne 1 ⟨q, hKc q hqK⟩ ((hH1 ⟨q, hKc q hqK⟩).trans
      (T'.stiefelField_eq_zero_of_mem_barycentres hq))
  -- the barycentres lie in the ball, which is pushed onto the compact parts
  have hbball : T.barycentres ⊆ f '' closedBall 0 1 := by
    rintro _ ⟨y, ⟨t, ht, hy⟩, rfl⟩
    obtain ⟨a, ha⟩ := cell.surjective ⟨t, ht⟩
    obtain ⟨y', ⟨t', ht', hy'⟩, he'⟩ := hctr a
    have hmem : RelCWComplex.map (C := (univ : Set M)) a.1 a.2 0 ∈
        RelCWComplex.openCell a.1 a.2 := ⟨0, mem_ball_self one_pos, rfl⟩
    rw [(hcell a).2, ha] at hmem
    obtain ⟨z, hz, hez⟩ := hmem
    obtain rfl : y' = z := T.homeo.injective (he'.trans hez.symm)
    have htt : t' = t := by
      ext i
      refine ⟨fun hi => ?_, fun hi => ?_⟩
      · by_contra hit
        have := hz.1.2 i hit
        simp [hy', simplexBarycentre, hi,
          ((T.complex.isRelLowerSet_faces ht').1.card_pos.ne')] at this
      · by_contra hit
        have := hz.2 i hi
        simp [hy', simplexBarycentre, hit] at this
    obtain rfl : y = y' := Subtype.ext (hy.trans (htt ▸ hy'.symm))
    have h1 := hγball a 1
    rw [(γ a).target] at h1
    exact he' ▸ h1
  obtain ⟨φ, hφ0, hφh, hφfix, -, hφK⟩ := T.toTriangulation.exists_engulf hη
    (hf.isOpenMap _ (isOpen_ball (x := 0) (ε := 2)))
    (hbball.trans (image_mono (closedBall_subset_ball one_lt_two)))
  let g : M ≃ₜ M := (hφh 1).homeomorph
  let two : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero
  let f' : EuclideanSpace ℝ (Fin n) → M := g ∘ f ∘ two
  have hf' : IsOpenEmbedding f' :=
    g.isOpenEmbedding.comp (hf.comp two.isOpenEmbedding)
  have hball : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ ≤ 2 → g (f z) ∈ f' '' closedBall 0 1 :=
    fun z hz => by
      refine ⟨two.symm z, ?_, congrArg (g ∘ f) (two.apply_symm_apply z)⟩
      rw [mem_closedBall, dist_zero_right]
      show ‖(2 : ℝ)⁻¹ • z‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
      linarith
  have hKball : K ⊆ f' '' closedBall 0 1 := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, he⟩ := hφK y hy
    exact he ▸ hball z (mem_ball_zero_iff.1 hz).le
  -- the new spider
  have hcK : ∀ b, X'.center b ∈ K := fun b => hb'K (hT'.2 b)
  choose zb hzb hzeq using fun b => hKball (hcK b)
  have hx₀ : g (f z₀) ∈ f' '' closedBall 0 1 :=
    hball z₀ ((mem_closedBall_zero_iff.1 hz₀).trans one_le_two)
  obtain ⟨z₀', hz₀', he₀⟩ := hx₀
  let arc : ∀ b, Path (g (f z₀)) (X'.center b) := fun b =>
    ((Path.segment z₀' (zb b)).map hf'.continuous).cast he₀.symm (hzeq b).symm
  have harcball : ∀ b t, arc b t ∈ f' '' closedBall 0 1 := fun b t =>
    ⟨_, (convex_closedBall 0 1).segment_subset hz₀' (hzb b)
      (by rw [segment_eq_image_lineMap]; exact ⟨t, t.2, rfl⟩), rfl⟩
  have := Fintype.ofFinite (Σ k, Cell M k)
  have := Fintype.ofFinite (Σ k, Cell X'.Space k)
  let s' : EulerSpider X'.Space (g (f z₀)) :=
    { arc := fun b => Path.Homotopic.Quotient.mk (arc b)
      sum_neg_one_pow := by
        have h := s.sum_neg_one_pow
        rw [finsum_eq_sum_of_fintype] at h ⊢
        have h' := X'.sum_cellSign_smul_carrier fun _ => (1 : ℤ)
        simp only [smul_eq_mul, mul_one] at h'
        exact h'.trans h }
  refine ⟨hT', f', g (f z₀), s', hf', ⟨z₀', hz₀', he₀⟩, ?_, fun b => ⟨arc b, rfl, harcball b⟩, ?_⟩
  · -- the Euler structure
    show EulerStructure.mk s'.toEulerChain = EulerStructure.mk (s.toEulerChain.subdivide X')
    refine Quotient.sound (EulerChain.homologyClassHom_injective ?_)
    rw [EulerChain.homologyClassHom_quotient, map_zero]
    let seg := fun b => s.toEulerChain.carrierSegment X' b
    let out : ∀ b, Path (g (f z₀)) (X'.center b) := fun b => (s'.arc b).out
    show EulerChain.chainClass (X := M) (∑ᶠ b, cellSign b • Hurewicz.chain (Hurewicz.pathSimplex
        (out b))) -
      EulerChain.chainClass (X := M) ((∑ᶠ a, cellSign a • Hurewicz.chain (Hurewicz.pathSimplex
        (s.arc a).out)) + ∑ᶠ b, cellSign b • Hurewicz.chain (Hurewicz.pathSimplex (seg b))) +
      ∑ᶠ b : Σ k, Cell X'.Space k, cellSign b • Hurewicz.pathClass (EulerChain.newSegment X'
        s'.toEulerChain b) = (0 : (singularChainComplex M).opcycles 1)
    simp only [finsum_eq_sum_of_fintype, map_add, map_sum, map_zsmul,
      EulerChain.chainClass_pathSimplex]
    have hγc : ∀ a, Hurewicz.pathClass (s.arc a).out = Hurewicz.pathClass (γ a) := fun a =>
      Hurewicz.pathClass_homotopic (Path.Homotopic.Quotient.eq.1
        ((Quotient.out_eq _).trans (hγarc a).symm))
    have hnew : ∀ b, Hurewicz.pathClass (out b) = Hurewicz.pathClass (arc b) := fun b =>
      Hurewicz.pathClass_homotopic (Path.Homotopic.Quotient.eq.1 (Quotient.out_eq _))
    have hself : ∀ b : Σ k, Cell X'.Space k,
        Hurewicz.pathClass (EulerChain.newSegment X' s'.toEulerChain b) =
          (0 : (singularChainComplex M).opcycles 1) := fun b =>
      (Hurewicz.pathClass_homotopic (show (EulerChain.newSegment X' s'.toEulerChain b).Homotopic
        (Path.refl (X'.center b)) from homotopic_of_mem_openCell (X := X'.Space)
          (cellSegment_mem _ _) fun _ => cellCenter_mem_openCell b)).trans
        (Hurewicz.pathClass_refl (X'.center b))
    -- the track of the head
    let H : ContinuousMap.Homotopy (ContinuousMap.id M) ⟨g, g.continuous⟩ :=
      { toContinuousMap := φ
        map_zero_left := hφ0
        map_one_left := fun _ => rfl }
    set τ := Hurewicz.pathClass (H.evalAt (f z₀))
    have key : ∀ b, Hurewicz.pathClass (arc b) + τ =
        Hurewicz.pathClass (γ (X'.carrier b)) + Hurewicz.pathClass (seg b) := by
      intro b
      set a := X'.carrier b
      have hc : cellCenter a.1 a.2 ∈ T.barycentres := hctr a
      have hgc : g (cellCenter a.1 a.2) = cellCenter a.1 a.2 := hφfix 1 _ hc
      let γg : Path (g (f z₀)) (cellCenter a.1 a.2) :=
        ((γ a).map g.continuous).cast rfl hgc.symm
      -- a segment within the compact part of the open simplex
      obtain ⟨ya, hya, hea⟩ : cellCenter a.1 a.2 ∈ T.openSimplexImage (cell a).1 :=
        (hcell a).2 ▸ cellCenter_mem_openCell a
      obtain ⟨yb, hyb, heb⟩ : X'.center b ∈ T.openSimplexImage (cell a).1 :=
        (hcell a).2 ▸ X'.center_mem_carrier b
      have hKcoord : ∀ {y : geometricRealization T.complex}, T.homeo y ∈ K →
          ∀ i, (y : Fin T.numVertices → ℝ) i = 0 ∨ η ≤ (y : Fin T.numVertices → ℝ) i := by
        rintro y ⟨y', hy', e⟩
        rwa [T.homeo.injective e] at hy'
      have hyam := hKcoord (hea.symm ▸ hbK hc)
      have hybm := hKcoord (heb.symm ▸ hcK b)
      let z : I → (Fin T.numVertices → ℝ) := fun t =>
        (1 - (t : ℝ)) • (ya : Fin T.numVertices → ℝ) + (t : ℝ) • (yb : Fin T.numVertices → ℝ)
      have hz : ∀ t i, i ∈ (cell a).1 → η ≤ z t i := fun t i hi => by
        have h1 := (hyam i).resolve_left (hya.2 i hi).ne'
        have h2 := (hybm i).resolve_left (hyb.2 i hi).ne'
        simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [t.2.1, t.2.2]
      have hz0 : ∀ t i, i ∉ (cell a).1 → z t i = 0 := fun t i hi => by
        simp [z, hya.1.2 i hi, hyb.1.2 i hi]
      have hzmem : ∀ t, z t ∈ closedSimplex (cell a).1 := fun t =>
        ⟨(convex_stdSimplex ℝ _) hya.1.1 hyb.1.1 (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _),
          hz0 t⟩
      let Z : I → geometricRealization T.complex := fun t =>
        ⟨z t, mem_iUnion₂.2 ⟨_, (cell a).2, hzmem t⟩⟩
      let seg' : Path (cellCenter a.1 a.2) (X'.center b) :=
        { toFun := fun t => T.homeo (Z t)
          continuous_toFun := T.homeo.continuous.comp
            (Continuous.subtype_mk (by fun_prop) _)
          source' := by
            rw [← hea]
            exact congrArg T.homeo (Subtype.ext (by simp [Z, z]))
          target' := by
            rw [← heb]
            exact congrArg T.homeo (Subtype.ext (by simp [Z, z])) }
      have hseg' : ∀ t, seg' t ∈ K := fun t => ⟨Z t, fun i => by
        by_cases hi : i ∈ (cell a).1
        exacts [Or.inr (hz t i hi), Or.inl (hz0 t i hi)], rfl⟩
      have h1 : (γg.trans seg').Homotopic (arc b) := by
        refine homotopic_of_mem_range hf'.isEmbedding (fun t => ?_)
          fun t => image_subset_range _ _ (harcball b t)
        rw [Path.trans_apply]
        split_ifs
        · obtain ⟨w, -, hw⟩ := hγball a _
          exact ⟨two.symm w, (congrArg (g ∘ f) (two.apply_symm_apply w)).trans (congrArg g hw)⟩
        · exact image_subset_range _ _ (hKball (hseg' _))
      have h2 : seg'.Homotopic (seg b) := by
        refine homotopic_of_mem_openCell (a := a) (fun t => ?_) (cellSegment_mem _ _)
        rw [(hcell a).2]
        exact ⟨Z t, ⟨hzmem t, fun i hi => hη.trans_le (hz t i hi)⟩, rfl⟩
      have h3 := Hurewicz.pathClass_homotopic (Path.Homotopic.map_trans_evalAt H (γ a))
      rw [Hurewicz.pathClass_trans, Hurewicz.pathClass_trans] at h3
      have hσ : Hurewicz.pathClass (H.evalAt (cellCenter a.1 a.2)) = 0 := by
        refine Eq.trans (congrArg Hurewicz.class' ?_)
          (Hurewicz.pathClass_refl (cellCenter a.1 a.2))
        ext w
        exact hφfix _ _ hc
      rw [hσ, add_zero] at h3
      rw [← Hurewicz.pathClass_homotopic h1, Hurewicz.pathClass_trans,
        Hurewicz.pathClass_homotopic h2, add_right_comm]
      refine congrArg (· + Hurewicz.pathClass (seg b)) ?_
      exact (add_comm _ _).trans h3.symm
    simp only [hγc, hnew]
    refine (congrArg₂ (· + ·) rfl (Finset.sum_eq_zero fun b _ =>
      (congrArg (cellSign b • ·) (hself b)).trans (zsmul_zero _))).trans ?_
    rw [add_zero]
    rw [← X'.sum_cellSign_smul_carrier fun a => Hurewicz.pathClass (γ a),
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    have h0 : ∑ b : Σ k, Cell X'.Space k, cellSign b • τ = 0 := by
      have h := s.sum_neg_one_pow
      rw [finsum_eq_sum_of_fintype] at h
      rw [X'.sum_cellSign_smul_carrier fun _ => τ]
      exact ((map_sum ((zmultiplesHom _) τ) _ _).symm.trans (congrArg _ h)).trans (map_zero _)
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← h0]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [neg_sub, sub_eq_iff_eq_add']
    exact ((zsmul_add _ _ _).symm.trans (congrArg (cellSign b • ·) (key b).symm)).trans
      (zsmul_add _ _ _)
  · -- the fields
    have h1 : AreHomotopicOn (g '' (f '' closedBall 0 1)ᶜ) u.toFun T.stiefelField :=
      AreHomotopicOn.image_isotopy u.continuous_toFun (fun x _ => u.ne_zero x)
        T.continuous_stiefelField
        (fun x hx => T.stiefelField_ne_zero_of_notMem_barycentres hx) φ hφ0 hφh hφfix
        (disjoint_left.2 fun x hx hx' => hx (hbball hx')) hhom.symm
    have hsubset : (f' '' closedBall 0 1)ᶜ ⊆ g '' (f '' closedBall 0 1)ᶜ := fun y hy => by
      refine ⟨g.symm y, ?_, g.apply_symm_apply y⟩
      rintro ⟨z, hz, he⟩
      refine hy ?_
      rw [← g.apply_symm_apply y, ← he]
      exact hball z ((mem_closedBall_zero_iff.1 hz).trans one_le_two)
    exact (hsub.mono (show (f' '' closedBall 0 1)ᶜ ⊆ _ from
      fun y hy => hKc y fun h => hy (hKball h))).symm.trans
      (h1.mono hsubset).symm

end SmoothTriangulation

end Canon

end
