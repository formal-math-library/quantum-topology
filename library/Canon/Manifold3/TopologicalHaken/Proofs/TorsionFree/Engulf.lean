/-
A side with an essential sphere engulfs the other side in a ball.
-/
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.Manifold3.IrreducibleComplement
import Canon.Manifold3.TopologicalHaken.Proofs.TorsionFree.Capped
import Canon.Other.Proofs.Lemmas.Manifold.SideCollarBoundary
import Canon.Other.Proofs.Lemmas.Topology.ClosedUnionConnected
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Sides

/-!
# Engulfing a side

Let a collared surface with an open band taken out leave two sides in a closed irreducible
3-manifold.  Either the first side is irreducible, or what is off it lies inside the unit ball of a
chart by three-space.  Then the second side is irreducible, as three-space is.

## Main results

* `NormalSurfaces.Haken.isTopologicalManifoldWithBoundary_of_level`
* `NormalSurfaces.Haken.side_outside_ball`
* `NormalSurfaces.Haken.isIrreducible_or_engulfed`
* `NormalSurfaces.Haken.isTopologicalManifoldWithBoundary_negSide`
* `NormalSurfaces.Haken.isIrreducible_of_engulfed`
-/

open Set Metric Topology Function Filter

namespace NormalSurfaces.Haken

/-- A set that lies above a level in a collar is a manifold with boundary the level. -/
theorem isTopologicalManifoldWithBoundary_of_level {X S : Type*} [TopologicalSpace X]
    [T2Space X] [SecondCountableTopology X] [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] (hX : Canon.manifoldInterior 3 X = univ)
    {c : S × ℝ → X} (hc : IsOpenEmbedding c) {a ε : ℝ} (hε : 0 < ε) {U : Set X}
    (hU : ∀ s t, |t - a| < ε → (c (s, t) ∈ U ↔ a ≤ t))
    (hopen : IsOpen (U \ range fun s => c (s, a))) :
    Canon.IsTopologicalManifoldWithBoundary 3 U ∧
      Subtype.val '' Canon.manifoldBoundary 3 U = range fun s => c (s, a) := by
  let φ : ℝ → ℝ := fun t => a - ε * (Homeomorph.unitBall t : ℝ)
  have hφ : IsOpenEmbedding φ := ((Homeomorph.mulLeft₀ (-ε) (neg_ne_zero.2 hε.ne')).trans
    (Homeomorph.addLeft a)).isOpenEmbedding.comp (isOpen_ball.isOpenEmbedding_subtypeVal.comp
      Homeomorph.unitBall.isOpenEmbedding) |> fun h => by
      convert h using 1
      funext t
      simp [φ, sub_eq_add_neg]
  have h0 : φ 0 = a := by simp [φ]
  have hsign : ∀ t, |φ t - a| < ε ∧ (a ≤ φ t ↔ t ≤ 0) := fun t => by
    have hb : |(Homeomorph.unitBall t : ℝ)| < 1 := by
      have := (Homeomorph.unitBall t).2
      rwa [mem_ball_zero_iff, Real.norm_eq_abs] at this
    refine ⟨?_, ?_⟩
    · rw [show φ t - a = -(ε * (Homeomorph.unitBall t : ℝ)) by simp [φ], abs_neg, abs_mul,
        abs_of_pos hε]
      exact mul_lt_of_lt_one_right hε hb
    · have hpos : 0 < (√(1 + ‖t‖ ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
      have hval : (Homeomorph.unitBall t : ℝ) = (√(1 + ‖t‖ ^ 2))⁻¹ * t := by
        show (√(1 + ‖t‖ ^ 2))⁻¹ • t = _
        rfl
      simp only [φ, le_sub_self_iff, hval]
      exact ⟨fun h => nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right h hε) hpos,
        fun h => mul_nonpos_of_nonneg_of_nonpos hε.le (mul_nonpos_of_nonneg_of_nonpos hpos.le h)⟩
  have h := Canon.isTopologicalManifoldWithBoundary_of_sideCollar hX
    (C := fun p : S × ℝ => c (p.1, φ p.2)) (hc.comp (IsOpenEmbedding.id.prodMap hφ)) (U := U)
    (fun p => (hU _ _ (hsign p.2).1).trans (hsign p.2).2) (by simpa [h0] using hopen)
  simpa [h0] using h

variable {M : Type} [TopologicalSpace M] (C : Canon.TwoSidedCut M) {a : ℝ} {A B : Set M}

/-- What is off a side: the closed band with the other side. -/
theorem compl_side (hdis : Disjoint A B)
    (hun : A ∪ B = (C.collar '' (univ ×ˢ Ioo (-a) a))ᶜ)
    (hposA : ∀ s t, C.collar (s, t) ∈ A ↔ a ≤ t) :
    Aᶜ = C.collar '' (univ ×ˢ Ioo (-a) a) ∪ B := by
  ext x
  constructor
  · intro hx
    by_contra h
    rw [mem_union, not_or] at h
    exact (hun.symm.subset h.1).elim hx h.2
  · rintro (⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ | hx) hA
    · exact absurd ((hposA s t).1 hA) (not_le.2 ht.2)
    · exact disjoint_left.1 hdis hA hx

/-- A side holds what is off a ball that holds the rest. -/
theorem side_outside_ball {g : (EuclideanSpace ℝ (Fin 3)) → M} (hg : IsOpenEmbedding g)
    (hdis : Disjoint A B) (hun : A ∪ B = (C.collar '' (univ ×ˢ Ioo (-a) a))ᶜ)
    (hposA : ∀ s t, C.collar (s, t) ∈ A ↔ a ≤ t)
    (hK : C.collar '' (univ ×ˢ Icc (-a) a) ∪ B ⊆ g '' ball 0 1) :
    (g '' ball 0 1)ᶜ ⊆ A ∧ ∀ v, 1 ≤ ‖v‖ → g v ∈ A := by
  have hout : (g '' ball 0 1)ᶜ ⊆ A := fun x hx => by_contra fun hxA =>
    hx (((compl_side C hdis hun hposA).subset hxA).elim (fun h => hK (.inl
      (image_mono (prod_mono_right Ioo_subset_Icc_self) h))) fun h => hK (.inr h))
  exact ⟨hout, fun v hv => hout fun h =>
    (mem_ball_zero_iff.1 (hg.injective.mem_set_image.1 h)).not_ge hv⟩

/-- Off its level a side is open. -/
theorem isOpen_side_diff_level [T2Space M] (ha : 0 < a) (hB : IsClosed B) (hdis : Disjoint A B)
    (hun : A ∪ B = (C.collar '' (univ ×ˢ Ioo (-a) a))ᶜ)
    (hposA : ∀ s t, C.collar (s, t) ∈ A ↔ a ≤ t) :
    IsOpen (A \ range fun s => C.collar (s, a)) := by
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  have hI : IsClosed (C.collar '' (univ ×ˢ Icc (-a) a)) :=
    ((isCompact_univ.prod isCompact_Icc).image C.isOpenEmbedding.continuous).isClosed
  rw [show A \ range (fun s => C.collar (s, a)) = (C.collar '' (univ ×ˢ Icc (-a) a) ∪ B)ᶜ from ?_]
  · exact (hI.union hB).isOpen_compl
  ext x
  constructor
  · rintro ⟨hx, hxl⟩ (⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ | hxB)
    · exact hxl ⟨s, congrArg (fun t => C.collar (s, t)) (le_antisymm ((hposA s t).1 hx) ht.2)⟩
    · exact disjoint_left.1 hdis hx hxB
  · intro hx
    rw [mem_compl_iff, mem_union, not_or] at hx
    refine ⟨by_contra fun hA => ?_, ?_⟩
    · have := (compl_side C hdis hun hposA).subset hA
      exact this.elim (fun h => hx.1 (image_mono (prod_mono_right Ioo_subset_Icc_self) h)) hx.2
    · rintro ⟨s, rfl⟩
      exact hx.1 ⟨(s, a), ⟨mem_univ _, (neg_le_self ha.le), le_rfl⟩, rfl⟩

variable [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.surface]
  [ConnectedSpace C.surface]

/-- **Engulfing.** In a closed irreducible manifold a side is irreducible, or what is off it with
its level lies in the open unit ball of a chart by three-space. -/
theorem isIrreducible_or_engulfed (hcl : Canon.manifoldInterior 3 M = univ)
    (hirr : Canon.IsIrreducible M) (ha : 0 < a) (hB : IsClosed B)
    (hBc : IsPreconnected B) (hdis : Disjoint A B)
    (hun : A ∪ B = (C.collar '' (univ ×ˢ Ioo (-a) a))ᶜ)
    (hposA : ∀ s t, C.collar (s, t) ∈ A ↔ a ≤ t)
    (hnegB : ∀ s t, C.collar (s, t) ∈ B ↔ t ≤ -a) :
    Canon.IsIrreducible A ∨ ∃ g : (EuclideanSpace ℝ (Fin 3)) → M, IsOpenEmbedding g ∧
      C.collar '' (univ ×ˢ Icc (-a) a) ∪ B ⊆ g '' ball 0 1 := by
  classical
  obtain ⟨hAm, -⟩ := isTopologicalManifoldWithBoundary_of_level hcl C.isOpenEmbedding ha
    (U := A) (fun s t _ => hposA s t) (isOpen_side_diff_level C ha hB hdis hun hposA)
  refine or_iff_not_imp_left.2 fun hne => ?_
  have hne' : ¬ Manifold3.IsIrreducible A := fun h =>
    hne (h.toOther (TopManifold.IsTopologicalManifold.ofOther hAm))
  rw [Manifold3.IsIrreducible] at hne'
  push Not at hne'
  obtain ⟨c, hc, hno⟩ := hne'
  have hcharts : ∀ q : M, ∃ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
      q ∈ ψ.source := fun q =>
    hcl.symm.subset (mem_univ q)
  have hc' : IsOpenEmbedding fun p => (c p : M) :=
    Manifold3.isOpenEmbedding_of_continuous_of_injective (E :=
        (EuclideanSpace ℝ (Fin 3))) rfl hcharts
      (continuous_subtype_val.comp hc.continuous) (Subtype.val_injective.comp hc.injective)
  obtain ⟨f, hf, ho, hS⟩ := hirr.toManifold3 (fun p => (c p : M)) hc'
  set K := C.collar '' (univ ×ˢ Icc (-a) a) ∪ B
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  have hI : IsCompact (C.collar '' (univ ×ˢ Icc (-a) a)) :=
    (isCompact_univ.prod isCompact_Icc).image C.isOpenEmbedding.continuous
  obtain ⟨s₀⟩ := (inferInstance : Nonempty C.surface)
  have hKc : IsPreconnected K :=
    ((isPreconnected_univ.prod isPreconnected_Icc).image _
      C.isOpenEmbedding.continuous.continuousOn).union'
    ⟨C.collar (s₀, -a), ⟨(s₀, -a), ⟨mem_univ _, le_rfl, neg_le_self ha.le⟩, rfl⟩,
      (hnegB _ _).2 le_rfl⟩ hBc
  -- the sphere is off it
  have hKS : ∀ p : sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1 × ℝ, (c p : M) ∉ K := by
    rintro p (⟨⟨s, t⟩, ⟨-, ht⟩, hst⟩ | hpB)
    · have hat : t = a := le_antisymm ht.2 ((hposA s t).1 (by rw [hst]; exact (c p).2))
      have hnhd : C.collar ⁻¹' range (fun q => (c q : M)) ∈ 𝓝 (s, t) :=
        C.isOpenEmbedding.continuous.continuousAt.preimage_mem_nhds
          (hc'.isOpen_range.mem_nhds ⟨p, hst.symm⟩)
      have hcont : Tendsto (fun u : ℝ => (s, u)) (𝓝[<] a) (𝓝 (s, t)) := by
        subst hat
        exact ((by fun_prop : Continuous fun u : ℝ => (s, u)).tendsto t).mono_left
          nhdsWithin_le_nhds
      obtain ⟨u, ⟨q, hq⟩, hu⟩ :=
        (Filter.Eventually.and (hcont.eventually hnhd) self_mem_nhdsWithin).exists
      exact absurd ((hposA s u).1 (hq ▸ (c q).2)) (not_le.2 hu)
    · exact disjoint_left.1 hdis (c p).2 hpB
  set O := f '' {x | ‖(x : (EuclideanSpace ℝ (Fin 3)))‖ < 1} with hO
  have : CompactSpace (closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hcl' : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hcov : K ⊆ O ∪ (range f)ᶜ := fun y hy => by
    by_cases hr : y ∈ range f
    · obtain ⟨x, rfl⟩ := hr
      refine .inl ⟨x, (mem_closedBall_zero_iff.1 x.2).lt_of_ne fun h1 => ?_, rfl⟩
      obtain ⟨u, hu⟩ := hS.subset (mem_image_of_mem f h1)
      exact hKS (u, 0) (show (c (u, 0) : M) ∈ K by rw [show (c (u, 0) : M) = f x from hu]; exact hy)
    · exact .inr hr
  rcases hKc.subset_or_subset ho hcl'.isOpen_compl
    (disjoint_compl_right.mono_left (image_subset_range _ _)) hcov with hin | hout
  · -- inside: the open ball is the chart
    let b : ball (0 : (EuclideanSpace ℝ (Fin 3))) 1 → closedBall (0 :
        (EuclideanSpace ℝ (Fin 3))) 1 := fun x => ⟨x, ball_subset_closedBall x.2⟩
    have hb : IsEmbedding (f ∘ b ∘ Homeomorph.unitBall) := hf.comp
      ((IsEmbedding.inclusion ball_subset_closedBall).comp Homeomorph.unitBall.isEmbedding)
    have hrange : range (f ∘ b ∘ Homeomorph.unitBall) = O := by
      rw [range_comp, range_comp, Homeomorph.range_coe, image_univ]
      congr 1
      ext x
      exact ⟨by rintro ⟨y, rfl⟩; exact mem_ball_zero_iff.1 y.2,
        fun hx => ⟨⟨x, mem_ball_zero_iff.2 hx⟩, rfl⟩⟩
    set g₀ := f ∘ b ∘ Homeomorph.unitBall
    have hg₀ : IsOpenEmbedding g₀ := ⟨hb, hrange ▸ ho⟩
    have hKcpt : IsCompact (g₀ ⁻¹' K) := hb.isCompact_preimage'
      (hI.union ((isCompact_range hf.continuous).of_isClosed_subset hB
        (subset_union_right.trans (hin.trans (image_subset_range _ _))))) (hrange ▸ hin)
    obtain ⟨R, hR, hsub⟩ := hKcpt.isBounded.subset_ball_lt 0 (0 : (EuclideanSpace ℝ (Fin 3)))
    refine ⟨g₀ ∘ Homeomorph.smulOfNeZero R hR.ne', hg₀.comp
      (Homeomorph.isOpenEmbedding _), fun y hy => ?_⟩
    obtain ⟨v, rfl⟩ := hrange ▸ hin hy
    refine ⟨R⁻¹ • v, ?_, by simp [smul_inv_smul₀ hR.ne']⟩
    have := mem_ball_zero_iff.1 (hsub hy)
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le]
    rwa [← div_eq_inv_mul, div_lt_one hR]
  · -- outside: the ball is in the side
    exfalso
    have hfA : range f ⊆ A := fun y hy => by_contra fun hyA => by
      have h := (compl_side C hdis hun hposA).subset hyA
      exact hout (h.elim (fun h => .inl (image_mono (prod_mono_right Ioo_subset_Icc_self) h))
        .inr) hy
    obtain ⟨f', hf', ho', hS'⟩ := Manifold3.exists_ball_subtype_of_range_subset hf ho
      (S := range fun x => c (x, 0)) (by rw [hS, ← range_comp]; rfl) hfA
    exact hno ⟨f', hf', ho', hS'⟩

omit [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.surface]
  [ConnectedSpace C.surface] in
/-- Off its level the side below the band is open. -/
theorem isOpen_negSide_diff_level (ha : 0 < a) (hA : IsClosed A) (hdis : Disjoint A B)
    (hun : A ∪ B = (C.collar '' (univ ×ˢ Ioo (-a) a))ᶜ)
    (hnegB : ∀ s t, C.collar (s, t) ∈ B ↔ t ≤ -a) :
    IsOpen (B \ range fun s => C.collar (s, -a)) := by
  let ρ : C.surface × ℝ ≃ₜ C.surface × ℝ := (Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)
  have hband : C.collar '' (univ ×ˢ Ioo (-a) a) =
      (fun p => C.collar (ρ p)) '' (univ ×ˢ Ioo (-a) a) := by
    ext x
    constructor
    · rintro ⟨⟨s, t⟩, ⟨-, h1, h2⟩, rfl⟩
      exact ⟨(s, -t), ⟨mem_univ _, by linarith, by linarith⟩, by simp [ρ]⟩
    · rintro ⟨⟨s, t⟩, ⟨-, h1, h2⟩, rfl⟩
      exact ⟨(s, -t), ⟨mem_univ _, by linarith, by linarith⟩, rfl⟩
  exact isOpen_side_diff_level
    { C with
      collar := fun p => C.collar (ρ p)
      isOpenEmbedding := C.isOpenEmbedding.comp ρ.isOpenEmbedding
      collar_zero := fun s => by simpa [ρ] using C.collar_zero s }
    ha hA hdis.symm (by rw [union_comm, hun, hband])
    (fun s t => (hnegB s (-t)).trans neg_le_neg_iff)

omit [ConnectedSpace C.surface] in
/-- In a manifold without boundary the side below the band is a manifold. -/
theorem isTopologicalManifoldWithBoundary_negSide (hcl : Canon.manifoldInterior 3 M = univ)
    (ha : 0 < a) (hA : IsClosed A) (hdis : Disjoint A B)
    (hun : A ∪ B = (C.collar '' (univ ×ˢ Ioo (-a) a))ᶜ)
    (hnegB : ∀ s t, C.collar (s, t) ∈ B ↔ t ≤ -a) :
    Canon.IsTopologicalManifoldWithBoundary 3 B :=
  (isTopologicalManifoldWithBoundary_of_level hcl (c := fun p => C.collar (p.1, -p.2))
    (C.isOpenEmbedding.comp ((Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding) ha
    (U := B) (fun s t _ => (hnegB s (-t)).trans neg_le_neg_iff)
    (isOpen_negSide_diff_level C ha hA hdis hun hnegB)).1

omit [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.surface]
  [ConnectedSpace C.surface] in
/-- A connected side holding what is off a ball leaves a connected trace in the chart. -/
theorem isPreconnected_preimage_side {g : (EuclideanSpace ℝ (Fin 3)) → M} (hg : IsOpenEmbedding g)
    (hA : IsClosed A) (hAc : IsPreconnected A) (hout : (g '' ball 0 1)ᶜ ⊆ A)
    (hout' : ∀ v, 1 ≤ ‖v‖ → g v ∈ A) : IsPreconnected (g ⁻¹' A) := by
  obtain ⟨hS, hB, -, hi⟩ := compl_ball_pieces hg
  have hU : IsPreconnected (A ∩ g '' closedBall 0 1) := by
    refine Canon.isPreconnected_of_union_of_inter (hA.inter hB) hS ?_ ?_
    · rw [show A ∩ g '' closedBall 0 1 ∪ (g '' ball 0 1)ᶜ = A from
        Subset.antisymm (union_subset inter_subset_left hout) fun x hx =>
          (em (x ∈ g '' ball 0 1)).imp (fun h => ⟨hx, image_mono ball_subset_closedBall h⟩) id]
      exact hAc
    · rw [inter_assoc, inter_comm (g '' closedBall 0 1), hi,
        inter_eq_right.2 fun x hx => hout (hi.symm.subset hx).1]
      exact (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1).image _
        hg.continuous.continuousOn
  obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (x := (0 :
      (EuclideanSpace ℝ (Fin 3)))) (r := 1)).2 zero_le_one
  have hu1 : 1 ≤ ‖u‖ := (mem_sphere_zero_iff_norm.1 hu).ge
  rw [show g ⁻¹' A = g ⁻¹' (A ∩ g '' closedBall 0 1) ∪ (ball 0 1)ᶜ from ?_]
  · exact (hU.preimage_of_isOpenMap hg.injective hg.isOpenMap
      (inter_subset_right.trans (image_subset_range _ _))).union'
        ⟨u, ⟨hout' u hu1, u, sphere_subset_closedBall hu, rfl⟩,
          fun h => (mem_ball_zero_iff.1 h).not_ge hu1⟩ isConnected_compl_unitBall.isPreconnected
  ext v
  refine ⟨fun hv => ?_, fun hv => hv.elim (·.1) fun h => hout' v
    (not_lt.1 fun h1 => h (mem_ball_zero_iff.2 h1))⟩
  exact (em (v ∈ ball 0 1)).imp (fun h => ⟨hv, v, ball_subset_closedBall h, rfl⟩) id

omit [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.surface]
  [ConnectedSpace C.surface] in
/-- What is off the interior of the second side: the first one with the closed band. -/
theorem compl_interior_negSide (ha : 0 < a) (hA : IsClosed A) (hdis : Disjoint A B)
    (hun : A ∪ B = (C.collar '' (univ ×ˢ Ioo (-a) a))ᶜ)
    (hposA : ∀ s t, C.collar (s, t) ∈ A ↔ a ≤ t)
    (hnegB : ∀ s t, C.collar (s, t) ∈ B ↔ t ≤ -a) :
    (interior B)ᶜ = A ∪ C.collar '' (univ ×ˢ Icc (-a) a) := by
  have hopen := isOpen_negSide_diff_level C ha hA hdis hun hnegB
  ext x
  constructor
  · intro hx
    by_contra h
    rw [mem_union, not_or] at h
    refine hx (interior_maximal (?_ : B \ range (fun s => C.collar (s, -a)) ⊆ B) hopen
      ⟨?_, fun ⟨s, hs⟩ => h.2 ⟨(s, -a), ⟨mem_univ _, le_rfl, neg_le_self ha.le⟩, hs⟩⟩)
    · exact sdiff_subset
    · exact ((compl_side C hdis hun hposA).subset h.1).resolve_left fun h' =>
        h.2 (image_mono (prod_mono_right Ioo_subset_Icc_self) h')
  · rintro (hx | ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩) hi
    · exact disjoint_left.1 hdis hx (interior_subset hi)
    · obtain rfl : t = -a := le_antisymm ((hnegB s t).1 (interior_subset hi)) ht.1
      have hn : C.collar ⁻¹' interior B ∈ 𝓝 (s, -a) :=
        (isOpen_interior.preimage C.isOpenEmbedding.continuous).mem_nhds hi
      have hcont : Tendsto (fun u : ℝ => (s, u)) (𝓝[>] (-a)) (𝓝 (s, -a)) :=
        ((by fun_prop : Continuous fun u : ℝ => (s, u)).tendsto (-a)).mono_left nhdsWithin_le_nhds
      obtain ⟨u, hu, hua⟩ :=
        (Filter.Eventually.and (hcont.eventually hn) self_mem_nhdsWithin).exists
      exact absurd ((hnegB s u).1 (interior_subset hu)) (not_le.2 hua)

omit [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.surface] in
/-- **The engulfed side.** A side in the ball is irreducible. -/
theorem isIrreducible_of_engulfed (hBm : Canon.IsTopologicalManifoldWithBoundary 3 B) {g :
    (EuclideanSpace ℝ (Fin 3)) → M}
    (hg : IsOpenEmbedding g) (ha : 0 < a) (hA : IsClosed A) (hAc : IsPreconnected A)
    (hdis : Disjoint A B)
    (hun : A ∪ B = (C.collar '' (univ ×ˢ Ioo (-a) a))ᶜ)
    (hposA : ∀ s t, C.collar (s, t) ∈ A ↔ a ≤ t)
    (hnegB : ∀ s t, C.collar (s, t) ∈ B ↔ t ≤ -a)
    (hK : C.collar '' (univ ×ˢ Icc (-a) a) ∪ B ⊆ g '' ball 0 1) :
    Canon.IsIrreducible B := by
  refine Manifold3.IsIrreducible.toOther ?_ (TopManifold.IsTopologicalManifold.ofOther hBm)
  obtain ⟨hout, hout'⟩ := side_outside_ball C hg hdis hun hposA hK
  set B₀ : Set (EuclideanSpace ℝ (Fin 3)) := g ⁻¹' B
  have hBg : B ⊆ range g := fun x hx => image_subset_range _ _ (hK (.inr hx))
  let e : B₀ ≃ₜ B := hg.isEmbedding.homeomorphImage B₀ |>.trans
    (Homeomorph.setCongr (image_preimage_eq_of_subset hBg))
  intro c hc
  refine Manifold3.forall_bicollar_exists_ball_of_homeomorph e
    (Manifold3.forall_bicollar_exists_ball_subset (F := (EuclideanSpace ℝ (Fin 3))) rfl
      (fun q => ⟨OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 3)), mem_univ q⟩) ?_ ?_
      fun c hc => Manifold3.exists_ball_of_bicollar_euclidean hc) c hc
  · -- off the side is connected
    rw [← hg.isOpenMap.preimage_interior_eq_interior_preimage hg.continuous, ← preimage_compl,
      compl_interior_negSide C ha hA hdis hun hposA hnegB, preimage_union]
    obtain ⟨s₀⟩ := (inferInstance : Nonempty C.surface)
    have hmem : C.collar (s₀, a) ∈ C.collar '' (univ ×ˢ Icc (-a) a) :=
      ⟨(s₀, a), ⟨mem_univ _, neg_le_self ha.le, le_rfl⟩, rfl⟩
    have hband : C.collar '' (univ ×ˢ Icc (-a) a) ⊆ range g := fun x hx =>
      image_subset_range _ _ (hK (.inl hx))
    obtain ⟨v, hv⟩ := hband hmem
    exact (isPreconnected_preimage_side hg hA hAc hout hout').union'
      ⟨v, show g v ∈ A from hv ▸ (hposA s₀ a).2 le_rfl, show g v ∈ _ from hv ▸ hmem⟩
      (((isPreconnected_univ.prod isPreconnected_Icc).image _
        C.isOpenEmbedding.continuous.continuousOn).preimage_of_isOpenMap hg.injective hg.isOpenMap
          hband)
  · intro hcpt
    refine NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin 3))
      ((hcpt.isBounded.union isBounded_ball (t := ball 0 1)).subset fun v _ => ?_)
    exact (em (v ∈ ball 0 1)).symm.imp (fun h hi => disjoint_left.1 hdis
      (hout' v (not_lt.1 fun h1 => h (mem_ball_zero_iff.2 h1))) (interior_subset hi :)) id

end NormalSurfaces.Haken
