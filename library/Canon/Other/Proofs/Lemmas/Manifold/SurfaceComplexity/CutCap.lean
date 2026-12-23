import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.CutCapSeparating

/-!
# Cutting and capping lowers the weight

Cutting a compact surface along a collared circle that bounds no disc in it and capping the two
sides strictly lowers the weight, as soon as the closed pieces without homomorphisms to `ℤ/2` are
known to be spheres.

## Main results

* `Canon.IsCutAndCap.surfaceWeight_lt`
* `Canon.IsCutAndCap.connectedSpace_of_sphere`: a new sphere is the whole new surface.
-/

noncomputable section

open Set Function Topology Filter Metric

namespace Canon

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {e : C(Circle × ℝ, X)}
  {he : IsOpenEmbedding e} {j : C(Collar.rest e, Y)} {p q : Y}

/-- The logarithms of two factors add up to at most that of the product. -/
theorem log_add_log_le_log_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Nat.log 2 a + Nat.log 2 b ≤ Nat.log 2 (a * b) := by
  refine Nat.le_log_of_pow_le one_lt_two ?_
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.pow_log_le_self 2 (by omega)) (Nat.pow_log_le_self 2 (by omega))

/-- A surface of complexity zero has one homomorphism to `ℤ/2` and no boundary. -/
theorem eq_one_and_boundary_eq_empty_of_surfaceComplexity_eq_zero [CompactSpace X]
    [PathConnectedSpace X] (hX : IsTopologicalManifoldWithBoundary 2 X)
    (h : surfaceComplexity X = 0) : homTwoCard X = 1 ∧ manifoldBoundary 2 X = ∅ := by
  rw [surfaceComplexity, Nat.add_eq_zero_iff, Nat.log_eq_zero_iff] at h
  refine ⟨le_antisymm (by omega) (one_le_homTwoCard hX),
    eq_empty_iff_forall_notMem.2 fun x hx => ?_⟩
  have := hX.finite_connectedComponents_boundary
  rcases Nat.card_eq_zero.1 h.2 with he | hi
  · exact he.false (ConnectedComponents.mk ⟨x, hx⟩)
  · exact not_finite (ConnectedComponents (manifoldBoundary 2 X))

namespace IsCutAndCap

variable (h : IsCutAndCap he j p q)
include h

/-- If cutting a connected surface along a circle that bounds no disc gives a sphere component,
that sphere is all of the result. -/
theorem connectedSpace_of_sphere [T2Space X] [T2Space Y] [ConnectedSpace X] [LocallyConnectedSpace Y]
    (hno : ¬ BoundsDiscIn univ (e '' (univ ×ˢ {0}))) {y : Y}
    (hS : connectedComponent y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ConnectedSpace Y := by
  by_cases hne : connectedComponent p = connectedComponent q
  · refine connectedSpace_iff_connectedComponent.2 ⟨p, eq_univ_of_forall fun z => ?_⟩
    exact (h.mem_component_left_or_right z).elim id (hne.symm ▸ ·)
  exfalso
  have hdisj := connectedComponent_disjoint hne
  have hwall : ∀ u, e (u, (0 : ℝ)) ∉ Collar.rest e := fun u hu =>
    hu ⟨(u, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  have hnot : ∀ z, z = p ∨ z = q → z ∉ range j := fun z hz hr => by
    rw [h.range_eq] at hr
    exact hr hz
  rcases h.mem_component_left_or_right y with hy | hy <;> rw [← connectedComponent_eq hy] at hS
  · refine hno (boundsDiscIn_of_sphere he hwall j h.isOpenEmbedding.isEmbedding
      (C := connectedComponent p) ⟨p, mem_connectedComponent⟩ (fun z hz hzp => ?_)
      (hnot p (Or.inl rfl)) (fun u s hs => ⟨_, h.side_mem_left u hs⟩) (fun V hV => ?_) hS)
    · rw [h.range_eq]
      rintro (rfl | rfl)
      exacts [hzp rfl, disjoint_left.1 hdisj hz mem_connectedComponent]
    · obtain ⟨ε, hε, hεV⟩ := h.exists_eps_left hV
      exact ⟨ε, hε, fun u s hs hsε _ => hεV u s hs hsε⟩
  · let ν : Circle × ℝ ≃ₜ Circle × ℝ := (Homeomorph.refl Circle).prodCongr (Homeomorph.neg ℝ)
    have hν : (e ∘ ν) '' (univ ×ˢ {0}) = e '' (univ ×ˢ {0}) := by
      rw [image_comp]
      congr 1
      ext ⟨u, s⟩
      simp [ν, Prod.ext_iff, eq_comm]
    refine hno (hν ▸ boundsDiscIn_of_sphere (e' := e ∘ ν) (he.comp ν.isOpenEmbedding)
      (fun u => by simp [ν, hwall u]) j h.isOpenEmbedding.isEmbedding
      (C := connectedComponent q) ⟨q, mem_connectedComponent⟩ (fun z hz hzp => ?_)
      (hnot q (Or.inr rfl))
      (fun u s hs => ⟨_, h.side_mem_right u (neg_neg_of_pos hs)⟩) (fun V hV => ?_) hS)
    · rw [h.range_eq]
      rintro (rfl | rfl)
      exacts [disjoint_left.1 hdisj mem_connectedComponent hz, hzp rfl]
    · obtain ⟨ε, hε, hεV⟩ := h.exists_eps_right hV
      exact ⟨ε, hε, fun u s hs hsε _ => hεV u (-s) (neg_neg_of_pos hs) (neg_lt_neg hsε)⟩

/-- The weight drops when a connected surface is cut and capped along a circle that bounds no
disc. -/
theorem surfaceWeight_lt_of_connectedSpace [CompactSpace X] [CompactSpace Y] [ConnectedSpace X]
    (hX : IsTopologicalManifoldWithBoundary 2 X) (hY : IsTopologicalManifoldWithBoundary 2 Y)
    (hno : ¬ BoundsDiscIn univ (e '' (univ ×ˢ {0})))
    (hsphere : ∀ y : Y, manifoldBoundary 2 (connectedComponent y) = ∅ →
      homTwoCard (connectedComponent y) = 1 →
        Nonempty (connectedComponent y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    surfaceWeight Y < surfaceWeight X := by
  have := hX.t2Space
  have := hY.t2Space
  have := hX.locallyPathConnectedSpace
  have := hY.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨φ⟩ := h.nonempty_boundary_homeomorph
  have hb := natCard_connectedComponents_congr φ
  have hN := one_le_homTwoCard hX
  rw [surfaceWeight_of_connectedSpace (X := X)]
  by_cases hne : connectedComponent p = connectedComponent q
  · have : ConnectedSpace Y := by
      refine connectedSpace_iff_connectedComponent.2 ⟨p, eq_univ_of_forall fun y => ?_⟩
      exact (h.mem_component_left_or_right y).elim id (hne.symm ▸ ·)
    have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    rw [surfaceWeight_of_connectedSpace (X := Y)]
    refine Nat.pow_lt_pow_left ?_ two_ne_zero
    have h2 := Nat.log_mono_right (b := 2) (h.two_mul_homTwoCard_le hX hY)
    rw [mul_comm 2, Nat.log_mul_base one_lt_two
      (Nat.one_le_iff_ne_zero.1 (one_le_homTwoCard hY))] at h2
    simp only [surfaceComplexity, hb]
    omega
  · have hclop : ∀ z : Y, IsClopen (connectedComponent z) := fun z =>
      ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    have hdisj := connectedComponent_disjoint hne
    have hcompl : (connectedComponent p)ᶜ = connectedComponent q := Set.ext fun y =>
      ⟨(h.mem_component_left_or_right y).resolve_left, fun hy hy' => disjoint_left.1 hdisj hy' hy⟩
    have hpc : ∀ z : Y, PathConnectedSpace (connectedComponent z) := fun z =>
      isPathConnected_iff_pathConnectedSpace.1
        ((hclop z).isOpen.isConnected_iff_isPathConnected.1 isConnected_connectedComponent)
    have hcs : ∀ z : Y, ConnectedSpace (connectedComponent z) := fun z =>
      isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    have hcp : ∀ z : Y, CompactSpace (connectedComponent z) := fun z =>
      isCompact_iff_compactSpace.1 (hclop z).isClosed.isCompact
    have hCm : ∀ z : Y, IsTopologicalManifoldWithBoundary 2 (connectedComponent z) := fun z =>
      hY.of_isOpenEmbedding (hclop z).isOpen.isOpenEmbedding_subtypeVal
    rw [surfaceWeight_eq_add_of_isClopen hY (hclop p), hcompl, surfaceWeight_of_connectedSpace,
      surfaceWeight_of_connectedSpace]
    have hbsum := natCard_boundary_add hY (hclop p)
    rw [hcompl, ← hb] at hbsum
    have hlog := (log_add_log_le_log_mul (one_le_homTwoCard (hCm p))
      (one_le_homTwoCard (hCm q))).trans (Nat.log_mono_right (h.homTwoCard_mul_le hX hY hne))
    have hsum :
        surfaceComplexity (connectedComponent p) + surfaceComplexity (connectedComponent q) ≤
        surfaceComplexity X := by
      simp only [surfaceComplexity]
      omega
    have h0 : ∀ z, z = p ∨ z = q → surfaceComplexity (connectedComponent z) ≠ 0 := fun z hz h0 => by
      obtain ⟨h1, hemp⟩ := eq_one_and_boundary_eq_empty_of_surfaceComplexity_eq_zero (hCm z) h0
      obtain ⟨hS⟩ := hsphere z hemp h1
      have := h.connectedSpace_of_sphere hno hS
      exact hne (PreconnectedSpace.connectedComponent_eq_univ p |>.trans (PreconnectedSpace.connectedComponent_eq_univ q).symm)
    set a := surfaceComplexity (connectedComponent p)
    set b := surfaceComplexity (connectedComponent q)
    calc a ^ 2 + b ^ 2 < (a + b) ^ 2 := by
          nlinarith [Nat.pos_of_ne_zero (h0 p (.inl rfl)), Nat.pos_of_ne_zero (h0 q (.inr rfl))]
      _ ≤ surfaceComplexity X ^ 2 := Nat.pow_le_pow_left hsum 2

/-- The weight drops when a compact surface is cut and capped along a circle that bounds no disc
in it. -/
theorem surfaceWeight_lt [CompactSpace X] [CompactSpace Y]
    (hX : IsTopologicalManifoldWithBoundary 2 X) (hY : IsTopologicalManifoldWithBoundary 2 Y)
    (hno : ¬ BoundsDiscIn univ (e '' (univ ×ˢ {0})))
    (hsphere : ∀ y : Y, manifoldBoundary 2 (connectedComponent y) = ∅ →
      homTwoCard (connectedComponent y) = 1 →
        Nonempty (connectedComponent y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    surfaceWeight Y < surfaceWeight X := by
  have := hX.t2Space
  have := hY.t2Space
  have := hX.locallyPathConnectedSpace
  set X₀ := connectedComponent (e (1, 0)) with hX₀
  have hX₀c : IsClopen X₀ := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have : PreconnectedSpace Circle :=
    (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
  have hmem : ∀ z, e z ∈ X₀ := fun z =>
    (isPreconnected_range e.continuous).subset_connectedComponent (mem_range_self _)
      (mem_range_self z)
  have hA : ∀ x ∈ X₀ᶜ, x ∈ Collar.rest e := fun x hx ⟨z, _, hz⟩ => hx (hz ▸ hmem z)
  let B : Set Y := j '' (Subtype.val ⁻¹' X₀ᶜ)
  have hBc : IsClopen B := by
    refine ⟨(IsCompact.image ?_ j.continuous).isClosed,
      h.isOpenEmbedding.isOpenMap _ (hX₀c.compl.isOpen.preimage continuous_subtype_val)⟩
    refine IsEmbedding.subtypeVal.isCompact_iff.2 ?_
    rw [image_preimage_eq_of_subset fun x hx => ⟨⟨x, hA x hx⟩, rfl⟩]
    exact hX₀c.compl.isClosed.isCompact
  let iA : C((X₀ᶜ : Set X), Collar.rest e) := ⟨fun x => ⟨x, hA x x.2⟩, by fun_prop⟩
  have hAB : Nonempty ((X₀ᶜ : Set X) ≃ₜ B) := by
    have hiA : IsEmbedding iA := IsEmbedding.of_comp iA.continuous continuous_subtype_val
      (by exact IsEmbedding.subtypeVal)
    refine ⟨(h.isOpenEmbedding.isEmbedding.comp hiA).toHomeomorph.trans
      (Homeomorph.setCongr ?_)⟩
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨iA x, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨ψ⟩ := hAB
  let e₀ : C(Circle × ℝ, X₀) := ⟨fun z => ⟨e z, hmem z⟩, e.continuous.subtype_mk _⟩
  have he₀ : IsOpenEmbedding e₀ :=
    IsOpenEmbedding.of_comp e₀ hX₀c.isOpen.isOpenEmbedding_subtypeVal he
  have hr₀ : ∀ x : Collar.rest e₀, (x : X) ∈ Collar.rest e := fun x ⟨z, hz, hzx⟩ =>
    x.2 ⟨z, hz, Subtype.ext hzx⟩
  have hr : ∀ (x : X) (hx₀ : x ∈ X₀), x ∈ Collar.rest e → (⟨x, hx₀⟩ : X₀) ∈ Collar.rest e₀ :=
    fun x hx₀ hx ⟨z, hz, hzx⟩ => hx ⟨z, hz, congrArg Subtype.val hzx⟩
  let i₀ : C(Collar.rest e₀, Collar.rest e) := ⟨fun x => ⟨x.1.1, hr₀ x⟩, by fun_prop⟩
  have hi₀ : IsOpenEmbedding i₀ :=
    IsOpenEmbedding.of_comp i₀ (isClosed_wall e).isOpen_compl.isOpenEmbedding_subtypeVal
      (hX₀c.isOpen.isOpenEmbedding_subtypeVal.comp
        (isClosed_wall e₀).isOpen_compl.isOpenEmbedding_subtypeVal)
  have hj₀mem : ∀ x, j (i₀ x) ∈ Bᶜ := fun x ⟨x', hx', e'⟩ => by
    rw [h.isOpenEmbedding.injective e'] at hx'
    exact hx' x.1.2
  let j₀ : C(Collar.rest e₀, (Bᶜ : Set Y)) :=
    ⟨fun x => ⟨j (i₀ x), hj₀mem x⟩, (j.continuous.comp i₀.continuous).subtype_mk _⟩
  have hpB : ∀ y, y ∉ range j → y ∈ Bᶜ := fun y hy ⟨x, _, hx⟩ => hy ⟨x, hx⟩
  have hnot : ∀ y, y = p ∨ y = q → y ∉ range j := fun y hy hr' => by
    rw [h.range_eq] at hr'
    exact hr' hy
  let p₀ : (Bᶜ : Set Y) := ⟨p, hpB p (hnot p (Or.inl rfl))⟩
  let q₀ : (Bᶜ : Set Y) := ⟨q, hpB q (hnot q (Or.inr rfl))⟩
  have hBo := hBc.compl.isOpen
  have hint : ∀ y : (Bᶜ : Set Y), (y : Y) ∈ manifoldInterior 2 Y →
      y ∈ manifoldInterior 2 (Bᶜ : Set Y) := fun y hy => by
    by_contra hb
    exact (mem_manifoldBoundary_subtype_iff hBo y).1 hb hy
  have h₀ : IsCutAndCap he₀ j₀ p₀ q₀ :=
    { isOpenEmbedding := IsOpenEmbedding.of_comp j₀ hBo.isOpenEmbedding_subtypeVal
        (h.isOpenEmbedding.comp hi₀)
      ne := fun e' => h.ne (congrArg Subtype.val e')
      mem_interior_left := hint p₀ h.mem_interior_left
      mem_interior_right := hint q₀ h.mem_interior_right
      range_eq := by
        ext y
        constructor
        · rintro ⟨x, rfl⟩ hy
          refine hnot _ ?_ (mem_range_self (i₀ x))
          exact hy.imp (congrArg Subtype.val ·) (congrArg Subtype.val ·)
        · intro hy
          obtain ⟨x, hx⟩ : (y : Y) ∈ range j := by
            rw [h.range_eq]
            exact fun hy' => hy (hy'.imp (Subtype.ext ·) (Subtype.ext ·))
          have hx₀ : (x : X) ∈ X₀ := not_not.1 fun hc => y.2 ⟨x, hc, hx⟩
          exact ⟨⟨⟨x, hx₀⟩, hr x hx₀ x.2⟩, Subtype.ext hx⟩
      tendsto_left := tendsto_subtype_rng.2 h.tendsto_left
      tendsto_right := tendsto_subtype_rng.2 h.tendsto_right }
  have : ConnectedSpace X₀ := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have := isCompact_iff_compactSpace.1 hX₀c.isClosed.isCompact
  have := isCompact_iff_compactSpace.1 hBc.compl.isClosed.isCompact
  rw [surfaceWeight_eq_add_of_isClopen hX hX₀c, surfaceWeight_eq_add_of_isClopen hY hBc.compl,
    compl_compl, ← surfaceWeight_congr ψ, Nat.add_lt_add_iff_right]
  refine h₀.surfaceWeight_lt_of_connectedSpace
    (hX.of_isOpenEmbedding hX₀c.isOpen.isOpenEmbedding_subtypeVal)
    (hY.of_isOpenEmbedding hBo.isOpenEmbedding_subtypeVal) (fun hd => hno ?_) fun y hyemp hy1 => ?_
  · obtain ⟨d, hd₁, -, hd₃⟩ := hd
    refine ⟨Subtype.val ∘ d, IsEmbedding.subtypeVal.comp hd₁, subset_univ _, ?_⟩
    rw [image_comp, hd₃, ← image_comp]
    rfl
  · have himage : Subtype.val '' connectedComponent y = connectedComponent (y : Y) := by
      rw [← connectedComponentIn_eq_image y.2, hBc.compl.connectedComponentIn_eq y.2]
    let θ : connectedComponent y ≃ₜ connectedComponent (y : Y) :=
      (IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr himage)
    obtain ⟨S⟩ := hsphere y
      (by rw [← image_manifoldBoundary θ, hyemp, image_empty])
      (by rw [← homTwoCard_congr θ, hy1])
    exact ⟨θ.trans S⟩

end IsCutAndCap

end Canon
