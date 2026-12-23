/-
Sides of simply connected surfaces with boundary.
-/
import Canon.Bridge.Proofs.Manifold3.Sides.PushedOff
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# A simply connected surface is two-sided

Two charts in which a surface is the middle level either agree or are opposite in sign near each
of their common points, so the charts with a choice of sign form a double covering of the surface.
Over a simply connected compact surface it has a section, and the charts so directed glue to a
height.

## Main results

* `NormalSurfaces.Haken.Hierarchy.isTwoSided_of_simplyConnected`
-/

open Set Filter Topology SignType

namespace NormalSurfaces.Haken.Hierarchy

variable {M : Type*} [TopologicalSpace M] {D : Set M}
  {c e : OpenPartialHomeomorph M (EuclideanHalfSpace 2 × ℝ)} {s : M}

/-- Near a middle point of a chart there are points on each of its sides. -/
private theorem frequently_sign_eq (hs : s ∈ c.source) (hs0 : (c s).2 = 0) (σ : SignType) :
    ∃ᶠ x in 𝓝 s, sign (c x).2 = σ := by
  let γ : ℝ → EuclideanHalfSpace 2 × ℝ := fun t => ((c s).1, t)
  have hγ : γ 0 = c s := Prod.ext rfl hs0.symm
  have htgt : c.target ∈ 𝓝 (γ 0) := hγ.symm ▸ c.open_target.mem_nhds (c.map_source hs)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ c.target :=
    (show Continuous γ by fun_prop).continuousAt.eventually_mem htgt
  have hlim : Tendsto (fun t => c.symm (γ t)) (𝓝 0) (𝓝 s) := by
    have h1 : ContinuousAt c.symm (γ 0) := hγ.symm ▸ c.continuousAt_symm (c.map_source hs)
    have := h1.comp (show ContinuousAt γ 0 by fun_prop)
    simpa [ContinuousAt, hγ, c.left_inv hs, Function.comp_def] using this
  have hfr : ∃ᶠ t in 𝓝 (0 : ℝ), sign t = σ := by
    cases σ
    · exact Frequently.filter_mono (f := pure (0 : ℝ)) (frequently_pure.2 sign_zero)
        (pure_le_nhds _)
    · exact ((eventually_mem_nhdsWithin.mono fun t (ht : t < 0) => sign_neg ht).frequently
        (f := 𝓝[<] (0 : ℝ))).filter_mono nhdsWithin_le_nhds
    · exact ((eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) => sign_pos ht).frequently
        (f := 𝓝[>] (0 : ℝ))).filter_mono nhdsWithin_le_nhds
  exact hlim.frequently ((hfr.and_eventually hev).mono fun t h => by
    rw [c.right_inv h.2]
    exact h.1)

/-- Two charts do not both agree and disagree in sign near a common point of the surface. -/
private theorem not_agree_and_opposite (hs : s ∈ e.source) (hs0 : (e s).2 = 0)
    (h : ∀ᶠ x in 𝓝 s, sign (c x).2 = sign (e x).2)
    (h' : ∀ᶠ x in 𝓝 s, sign (c x).2 = -sign (e x).2) : False := by
  obtain ⟨x, hx, hc, hc'⟩ := ((frequently_sign_eq hs hs0 1).and_eventually (h.and h')).exists
  rw [hc, hx] at hc'
  exact absurd hc' (by decide)

/-- Two charts in which the surface is the middle level agree or disagree in sign near a common
point of it. -/
private theorem agree_or_opposite (hc : ∀ x ∈ c.source, x ∈ D ↔ (c x).2 = 0)
    (he : ∀ x ∈ e.source, x ∈ D ↔ (e x).2 = 0) (hsc : s ∈ c.source) (hse : s ∈ e.source)
    (hsD : s ∈ D) :
    (∀ᶠ x in 𝓝 s, sign (c x).2 = sign (e x).2) ∨
      ∀ᶠ x in 𝓝 s, sign (c x).2 = -sign (e x).2 := by
  obtain ⟨V, hV, hsV, hVc, hpos, hneg, -, -⟩ :=
    Canon.SurfaceSide.exists_box c hsc ((hc s hsc).1 hsD) e.open_source hse
  have hne : ∀ z ∈ V, (e z).2 = 0 → (c z).2 = 0 := fun z hz h =>
    (hc z (hVc hz).1).1 ((he z (hVc hz).2).2 h)
  have hzero : ∀ z ∈ V, (c z).2 = 0 → (e z).2 = 0 := fun z hz h =>
    (he z (hVc hz).2).1 ((hc z (hVc hz).1).2 h)
  have hsame : ∀ A : Set M, IsPreconnected A → A ⊆ V → (∀ z ∈ A, (c z).2 ≠ 0) →
      (∀ z ∈ A, sign (e z).2 = 1) ∨ ∀ z ∈ A, sign (e z).2 = -1 := by
    intro A hA hAV hA0
    have himg := hA.image (fun z => (e z).2) (continuous_snd.comp_continuousOn
      (e.continuousOn.mono fun z hz => (hVc (hAV hz)).2))
    rcases himg.subset_or_subset isOpen_Iio isOpen_Ioi
      (disjoint_left.2 fun r (h : r < 0) (h' : 0 < r) => lt_asymm h h')
      (by
        rintro _ ⟨z, hz, rfl⟩
        exact lt_or_gt_of_ne fun h => hA0 z hz (hne z (hAV hz) h)) with h | h
    exacts [Or.inr fun z hz => sign_neg (h (mem_image_of_mem _ hz)),
      Or.inl fun z hz => sign_pos (h (mem_image_of_mem _ hz))]
  have hboth : ∀ a : SignType, a ≠ 0 →
      ¬ ((∀ z ∈ {z | z ∈ V ∧ 0 < (c z).2}, sign (e z).2 = a) ∧
        ∀ z ∈ {z | z ∈ V ∧ (c z).2 < 0}, sign (e z).2 = a) := by
    rintro a ha ⟨h1, h2⟩
    obtain ⟨z, hz, hzV⟩ := ((frequently_sign_eq hse ((he s hse).1 hsD) (-a)).and_eventually
      (hV.eventually_mem hsV)).exists
    rcases lt_trichotomy (c z).2 0 with h | h | h
    · exact ha (by have := (h2 z ⟨hzV, h⟩).symm.trans hz; cases a <;> simp_all)
    · rw [hzero z hzV h, sign_zero] at hz; exact ha (by revert hz; cases a <;> decide)
    · exact ha (by have := (h1 z ⟨hzV, h⟩).symm.trans hz; cases a <;> simp_all)
  rcases hsame _ hpos (fun z hz => hz.1) (fun z hz => hz.2.ne') with hp | hp <;>
    rcases hsame _ hneg (fun z hz => hz.1) (fun z hz => hz.2.ne) with hn | hn
  · exact (hboth 1 one_ne_zero ⟨hp, hn⟩).elim
  · refine Or.inl ((hV.eventually_mem hsV).mono fun z hz => ?_)
    rcases lt_trichotomy (c z).2 0 with h | h | h
    · rw [sign_neg h, hn z ⟨hz, h⟩]
    · rw [h, hzero z hz h]
    · rw [sign_pos h, hp z ⟨hz, h⟩]
  · refine Or.inr ((hV.eventually_mem hsV).mono fun z hz => ?_)
    rcases lt_trichotomy (c z).2 0 with h | h | h
    · rw [sign_neg h, hn z ⟨hz, h⟩]
    · rw [h, hzero z hz h, sign_zero, neg_zero]
    · rw [sign_pos h, hp z ⟨hz, h⟩, neg_neg]
  · exact (hboth (-1) (by decide) ⟨hp, hn⟩).elim

/-- Charts about the points of a simply connected surface can be directed so that any two agree in
sign near their common points. -/
private theorem exists_directed_charts [SimplyConnectedSpace D] [LocallyPathConnectedSpace D]
    (c : D → OpenPartialHomeomorph M (EuclideanHalfSpace 2 × ℝ))
    (hc : ∀ s : D, (s : M) ∈ (c s).source)
    (hcD : ∀ s : D, ∀ x ∈ (c s).source, x ∈ D ↔ (c s x).2 = 0) :
    ∃ d : D → OpenPartialHomeomorph M (EuclideanHalfSpace 2 × ℝ),
      (∀ s : D, (s : M) ∈ (d s).source) ∧
      (∀ s : D, ∀ x ∈ (d s).source, x ∈ D ↔ (d s x).2 = 0) ∧
      ∀ p q s : D, (s : M) ∈ (d p).source → (s : M) ∈ (d q).source →
        ∀ᶠ x in 𝓝 (s : M), sign (d p x).2 = sign (d q x).2 := by
  classical
  let Same : D → D → M → Prop := fun i j y => ∀ᶠ x in 𝓝 y, sign (c i x).2 = sign (c j x).2
  let Opp : D → D → M → Prop := fun i j y => ∀ᶠ x in 𝓝 y, sign (c i x).2 = -sign (c j x).2
  have hor : ∀ i j : D, ∀ y : D, (y : M) ∈ (c i).source → (y : M) ∈ (c j).source →
      Same i j y ∨ Opp i j y := fun i j y hi hj =>
    agree_or_opposite (hcD i) (hcD j) hi hj y.2
  have hno : ∀ i j : D, ∀ y : D, (y : M) ∈ (c j).source → Same i j y → ¬ Opp i j y :=
    fun i j y hj h h' => not_agree_and_opposite hj ((hcD j _ hj).1 y.2) h h'
  let Z : FiberBundleCore D D Bool :=
    { baseSet := fun x => Subtype.val ⁻¹' (c x).source
      isOpen_baseSet := fun x => (c x).open_source.preimage continuous_subtype_val
      indexAt := id
      mem_baseSet_at := hc
      coordChange := fun i j y v => if Same i j y then v else !v
      coordChange_self := fun i y hy v => if_pos (Eventually.of_forall fun x => rfl)
      continuousOn_coordChange := fun i j => by
        rintro ⟨y, v⟩ ⟨⟨hi, hj⟩, -⟩
        refine ContinuousAt.continuousWithinAt ?_
        rcases hor i j y hi hj with h | h
        · refine (continuous_snd.continuousAt (x := (y, v))).congr ?_
          filter_upwards [(continuous_subtype_val.comp continuous_fst).continuousAt
            (eventually_eventually_nhds.2 h)] with p hp
          exact (if_pos hp).symm
        · refine ((continuous_of_discreteTopology (f := Bool.not)).comp
            continuous_snd).continuousAt.congr ?_
          filter_upwards [(continuous_subtype_val.comp continuous_fst).continuousAt
            (eventually_eventually_nhds.2 h), continuous_fst.continuousAt
            (((c j).open_source.preimage continuous_subtype_val).mem_nhds hj)] with p hp hpj
          exact (if_neg fun h' => hno i j p.1 hpj h' hp).symm
      coordChange_comp := fun i j k y ⟨⟨hi, hj⟩, hk⟩ v => by
        rcases hor i j y hi hj with h₁ | h₁ <;> rcases hor j k y hj hk with h₂ | h₂
        · rw [if_pos h₁, if_pos h₂, if_pos (h₁.mp (h₂.mono fun x hb ha => ha.trans hb))]
        · rw [if_pos h₁, if_neg fun h => hno j k y hk h h₂, if_neg fun h => hno i k y hk h
            (h₁.mp (h₂.mono fun x hb ha => ha.trans hb))]
        · rw [if_neg fun h => hno i j y hj h h₁, if_pos h₂, if_neg fun h => hno i k y hk h
            (h₁.mp (h₂.mono fun x hb ha => by rw [ha, hb]))]
        · rw [if_neg fun h => hno i j y hj h h₁, if_neg fun h => hno j k y hk h h₂, Bool.not_not,
            if_pos (h₁.mp (h₂.mono fun x hb ha => by rw [ha, hb, neg_neg]))] }
  have cov : IsCoveringMap Z.proj := FiberBundle.isCoveringMap
  obtain ⟨a₀⟩ : Nonempty D := inferInstance
  obtain ⟨s, ⟨-, hs⟩, -⟩ :=
    cov.existsUnique_continuousMap_lifts (ContinuousMap.id D) a₀ ⟨a₀, true⟩ rfl
  have hproj : ∀ y, (s y).proj = y := fun y => congrFun hs y
  let σ : D → D → Bool := fun x y => (Z.localTriv x (s y)).2
  have hσ : ∀ x, ∀ y ∈ Z.baseSet x, σ x y = Z.coordChange y x y (s y).2 := fun x y _ => by
    show Z.coordChange (Z.indexAt (s y).proj) x (s y).proj (s y).2 = _
    rw [hproj y]
    rfl
  have hloc : ∀ x : D, ∃ V : Set M, IsOpen V ∧ (x : M) ∈ V ∧ V ⊆ (c x).source ∧
      ∀ y : D, (y : M) ∈ V → σ x y = σ x x := fun x => by
    have hct : ContinuousAt (σ x) x := by
      have h₁ : s x ∈ (Z.localTriv x).source := by
        rw [Bundle.Trivialization.mem_source]
        show (s x).proj ∈ _
        rw [hproj x]
        exact hc x
      exact continuous_snd.continuousAt.comp
        (((Z.localTriv x).continuousOn.continuousAt
          ((Z.localTriv x).open_source.mem_nhds h₁)).comp s.continuous.continuousAt)
    obtain ⟨V, hV, hVsub⟩ :=
      (mem_nhds_induced _ _ _).1 (hct (isOpen_discrete {σ x x} |>.mem_nhds rfl))
    refine ⟨interior V ∩ (c x).source, isOpen_interior.inter (c x).open_source,
      ⟨mem_interior_iff_mem_nhds.2 hV, hc x⟩, inter_subset_right, fun y hy => ?_⟩
    exact hVsub (interior_subset (s := V) hy.1)
  choose V hV hxV hVs hVσ using hloc
  let ε : D → ℝ := fun x => if σ x x then 1 else -1
  have hε : ∀ x, ε x ≠ 0 := fun x => by simp only [ε]; split_ifs <;> norm_num
  refine ⟨fun x => ((c x).restrOpen (V x) (hV x)).transHomeomorph
    ((Homeomorph.refl _).prodCongr (Homeomorph.mulLeft₀ (ε x) (hε x))),
    fun x => ⟨hc x, hxV x⟩, fun x z hz => ?_, fun x z y hyx hyz => ?_⟩
  · show z ∈ D ↔ ε x * (c x z).2 = 0
    rw [mul_eq_zero, or_iff_right (hε x)]
    exact hcD x z hz.1
  · show ∀ᶠ w in 𝓝 (y : M), sign (ε x * (c x w).2) = sign (ε z * (c z w).2)
    have hbx : y ∈ Z.baseSet x := hyx.1
    have hbz : y ∈ Z.baseSet z := hyz.1
    have hrel : σ z y = Z.coordChange x z y (σ x y) := by
      rw [hσ z _ hbz, hσ x _ hbx]
      exact (Z.coordChange_comp _ x z _ ⟨⟨Z.mem_baseSet_at _, hbx⟩, hbz⟩ _).symm
    rw [hVσ x y hyx.2, hVσ z y hyz.2] at hrel
    have hrel' : σ z z = if Same x z y then σ x x else !σ x x := hrel
    rcases hor x z y hyx.1 hyz.1 with h | h
    · rw [if_pos h] at hrel'
      exact h.mono fun w hw => by simp only [ε, hrel', sign_mul, hw]
    · rw [if_neg fun h' => hno x z y hyz.1 h' h] at hrel'
      exact h.mono fun w hw => by
        cases hb : σ x x <;> simp [ε, hrel', hb, hw, Left.sign_neg]

/-- **A compact simply connected surface properly embedded in a 3-manifold is two-sided.** -/
theorem isTwoSided_of_simplyConnected (hM : Canon.IsTopologicalManifoldWithBoundary 3 M)
    (hK : IsCompact D) (hD : Canon.IsProperlyEmbeddedSurface D) [SimplyConnectedSpace D] :
    Canon.IsTwoSided D := by
  have := hM.t2Space
  have := hM.secondCountable
  have := hD.isSurface.locallyPathConnectedSpace
  have hchart : ∀ p : D, ∃ e : OpenPartialHomeomorph M (EuclideanHalfSpace 2 × ℝ),
      (p : M) ∈ e.source ∧ ∀ x ∈ e.source, x ∈ D ↔ (e x).2 = 0 := by
    intro p
    obtain ⟨U, hU, hpU, c, hc, hc₀⟩ := hD.isLocallyBicollared p
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hU
    obtain ⟨σ, hσ⟩ := hD.isSurface.exists_chart p
    let U := (Subtype.val ⁻¹' W : Set D)
    let z : U × Ioo (-1 : ℝ) 1 := (⟨p, hpU⟩, ⟨0, by simp⟩)
    have : Nonempty U := ⟨z.1⟩
    have : Nonempty (Ioo (-1 : ℝ) 1) := ⟨z.2⟩
    have hj : IsOpenEmbedding (Subtype.val : Ioo (-1 : ℝ) 1 → ℝ) :=
      isOpen_Ioo.isOpenEmbedding_subtypeVal
    let C := hc.toOpenPartialHomeomorph c
    let ψ := ((hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans σ).prod
      (hj.toOpenPartialHomeomorph _)
    have hCz : c z = p := hc₀ z.1
    refine ⟨(C.symm.trans ψ).restrOpen W hW, ⟨⟨?_, ?_⟩, hpU⟩, fun x hx => ?_⟩
    · exact ⟨z, trivial, hCz⟩
    · show C.symm p ∈ ψ.source
      rw [← hCz, show c z = C z from rfl, C.left_inv (mem_univ z)]
      simp [ψ, z, hσ]
    obtain ⟨⟨⟨q, -, rfl⟩, -⟩, hxW⟩ := hx
    have hq : C.symm (c q) = q := C.left_inv (mem_univ q)
    show c q ∈ D ↔ (ψ (C.symm (c q))).2 = 0
    rw [hq]
    show c q ∈ D ↔ (q.2 : ℝ) = 0
    constructor
    · intro hqD
      have : c (⟨⟨c q, hqD⟩, hxW⟩, ⟨0, by simp⟩) = c q := hc₀ _
      rw [← hc.injective this]
    · intro h0
      obtain ⟨u, t⟩ := q
      obtain rfl : t = ⟨0, by simp⟩ := Subtype.ext h0
      rw [hc₀ u]
      exact u.1.2
  choose e he heD using hchart
  obtain ⟨d, hd, hdD, hco⟩ := exists_directed_charts e he heD
  obtain ⟨N, f, hN, hDN, hf, hz, hloc⟩ := Canon.SurfaceSide.exists_height_of_coherent hM hK d hd
    hdD fun p q s hp hq => (hco p q s hp hq).mono fun x hx => by
      rw [← sign_eq_one_iff, ← sign_eq_one_iff, hx]
  exact Canon.SurfaceSide.isTwoSided_of_height hM hN hK hDN hD hf.continuousOn hz hloc

end NormalSurfaces.Haken.Hierarchy
