/-
Loops of diffeomorphisms with enough fixed points twist no boundary circle.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.Proofs.BoundaryLoops
import Canon.Lemmas.StatementNotions.OpenModuli.IsotopyGroup

/-!
# Loops of diffeomorphisms twist no boundary circle

The track of a boundary point under a loop of diffeomorphisms of a compact connected oriented
surface is null-homotopic in the boundary if the loop fixes another boundary point, or if the
surface is neither a disc nor an annulus.

## Main results

* `StatementNotions.OpenModuli.noTwist_of_connectedSpace`.
* `StatementNotions.OpenModuli.twistsNone`.
-/

open Set Function Topology Manifold TopologicalSpace Metric Surface
open StableMappingClass.EarleEells
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

section Track

variable {Y : Type*} [TopologicalSpace Y]
  (H : (ContinuousMap.id Y).Homotopy (ContinuousMap.id Y))

/-- If a homotopy from the identity to itself fixes a point, then the track of every point of its
path component is null-homotopic. -/
theorem homotopic_refl_of_track {x y : Y} (hx : ∀ t, H (t, x) = x) (p : Path x y) {e : Path y y}
    (he : ∀ t, e t = H (t, y)) : e.Homotopic (Path.refl y) := by
  have h := Path.Homotopic.map_trans_evalAt H p
  rw [show H.evalAt x = Path.refl x from Path.ext (funext hx),
    show H.evalAt y = e from Path.ext (funext fun t => (he t).symm)] at h
  have h1 : (Path.Homotopic.Quotient.mk p).trans (.mk e) = .mk p :=
    (Path.Homotopic.Quotient.eq.2 h).trans (Path.Homotopic.Quotient.refl_trans (.mk p))
  have h2 := congrArg (Path.Homotopic.Quotient.mk p).symm.trans h1
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] at h2
  exact Path.Homotopic.Quotient.eq.1 h2

/-- The track of a point under a homotopy from the identity to itself is central. -/
theorem mem_center_of_track {y : Y} {e : Path y y} (he : ∀ t, e t = H (t, y)) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk e) ∈
      Subgroup.center (FundamentalGroup Y y) := by
  refine Subgroup.mem_center_iff.2 fun q => ?_
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  have h := Path.Homotopic.map_trans_evalAt H q
  rw [show H.evalAt y = e from Path.ext (funext fun t => (he t).symm)] at h
  exact (Path.Homotopic.Quotient.eq.2 h).symm

end Track

/-- The angle of a null-homotopic loop in an open circle has the same value at both ends. -/
theorem angle_eq_of_homotopic {Y : Type*} [TopologicalSpace Y] {c : Circle → Y}
    (hc : IsOpenEmbedding c) (hcl : IsClosed (range c)) {x : Y} {p : Path x x}
    (hp : p.Homotopic (Path.refl x)) {θ : C(I, ℝ)} (h : ∀ t, p t = c (Circle.exp (θ t))) :
    θ 0 = θ 1 := by
  have hρ : Continuous (invFun c) := continuous_iff_continuousAt.2 fun y => by
    by_cases hy : y ∈ range c
    · obtain ⟨z, rfl⟩ := hy
      refine hc.continuousAt_iff.1 ?_
      rw [(leftInverse_invFun hc.injective).comp_eq_id]
      exact continuousAt_id
    · refine (continuousAt_const (y := Classical.choice inferInstance)).congr ?_
      filter_upwards [hcl.isOpen_compl.mem_nhds hy] with y' hy'
      exact (invFun_neg hy').symm
  have h1 := hp.map ⟨_, hρ⟩
  have h2 : ∀ t, invFun c (p t) = Circle.exp (θ t) := fun t => by
    rw [h, leftInverse_invFun hc.injective]
  have h0 : invFun c x = Circle.exp (θ 0) := by rw [← h2, p.source]
  have h3 : θ = Circle.isCoveringMap_exp.liftPath (p.map hρ).toContinuousMap (θ 0) (h2 0) :=
    (Circle.isCoveringMap_exp.eq_liftPath_iff' _).2 ⟨funext fun t => (h2 t).symm, rfl⟩
  have h4 := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel h1 (θ 0) (h2 0) h0
  exact (((DFunLike.congr_fun h3 1).trans h4).trans
    (DFunLike.congr_fun (Circle.isCoveringMap_exp.liftPath_const h0) 1)).symm

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- The fundamental group of a compact oriented surface with boundary that is neither a disc nor an
annulus has no centre. -/
theorem center_fundamentalGroup_eq_bot [ConnectedSpace S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (hb : ((𝓡∂ 2).boundary S).Nonempty) (hdisc : IsEmpty (S ≃ₜ closedBall (0 : ℂ) 1))
    (hann : IsEmpty (S ≃ₜ Circle × I)) (x : S) : Subgroup.center (FundamentalGroup S x) = ⊥ := by
  obtain ⟨g, m, hS⟩ := exists_isOfType_succ o hb
  obtain ⟨_, _, _, _, h⟩ := exists_boundary_circles_basis hS
  obtain ⟨ψ, -⟩ := h x
  obtain ⟨a, b, hab⟩ := exists_not_commute o hb hdisc hann x
  have hn : Nontrivial ((Fin g ⊕ Fin g) ⊕ Fin m) := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    refine hab (ψ.injective ?_)
    rw [map_mul, map_mul]
    rcases isEmpty_or_nonempty ((Fin g ⊕ Fin g) ⊕ Fin m) with h | ⟨⟨i⟩⟩
    · exact Subsingleton.elim _ _
    · have := uniqueOfSubsingleton i
      exact mul_comm' _ _
  refine (Subgroup.eq_bot_iff_forall _).2 fun z hz => ψ.injective ?_
  have h1 : ψ z ∈ Subgroup.center (FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m)) :=
    Subgroup.mem_center_iff.2 fun w => by
      obtain ⟨w, rfl⟩ := ψ.surjective w
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hz]
  rw [FreeGroup.center_eq_bot, Subgroup.mem_bot] at h1
  rw [h1, map_one]

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The boundary points of a disc are joined by paths in the boundary. -/
theorem joined_boundary [ConnectedSpace S] (hdisc : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1))
    (x y : (𝓡∂ 2).boundary S) : Joined x y := by
  obtain ⟨c, -, -, hcb, -⟩ :=
    exists_boundary_circles_basis (isOfType_closedBall_complex.of_homeomorph hdisc.some.symm)
  rw [← boundary_eq] at hcb
  have hmem : ∀ z, c 0 z ∈ (𝓡∂ 2).boundary S := fun z => hcb ▸ mem_iUnion.2 ⟨0, mem_range_self z⟩
  have hsurj : ∀ x : (𝓡∂ 2).boundary S, ∃ z, ⟨c 0 z, hmem z⟩ = x := fun x => by
    obtain ⟨k, z, hz⟩ := mem_iUnion.1 (hcb.symm.subset x.2)
    exact ⟨z, Subtype.ext (by rwa [Subsingleton.elim (α := Fin 1) k 0] at hz)⟩
  obtain ⟨z, rfl⟩ := hsurj x
  obtain ⟨w, rfl⟩ := hsurj y
  exact (PathConnectedSpace.joined z w).map ((c 0).continuous.subtype_mk hmem)

/-- **A loop of diffeomorphisms twists no boundary circle** if it fixes a boundary point or the
surface is neither a disc nor an annulus. -/
theorem noTwist_of_connectedSpace [ConnectedSpace S] (o : Manifold.Orientation (𝓡∂ 2) S)
    {f : Move (𝓡∂ 2) ℝ S} (hf : f.IsLoop)
    (h : (∃ x ∈ (𝓡∂ 2).boundary S, ∀ t, f.toFun (t, x) = x) ∨
      IsEmpty (S ≃ₜ closedBall (0 : ℂ) 1) ∧ IsEmpty (S ≃ₜ Circle × I))
    {c : EuclideanHalfSpace 1 × Circle → S}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hinj : Injective c) :
    NoTwist f c := by
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ p x, R ≤ ‖p‖ → f.toFun (p, x) = x := by
    obtain ⟨R, hR⟩ := hf
    exact ⟨max R 1, lt_max_of_lt_right one_pos, fun p x hp => hR p x (le_of_max_le_left hp)⟩
  intro θ hθ hθc
  have hcont : Continuous f.toFun := f.contMDiff_toFun.continuous
  have hbd : ∀ t x, x ∈ (𝓡∂ 2).boundary S → f.toFun (t, x) ∈ (𝓡∂ 2).boundary S := fun t x hx =>
    (((member f t).isLocalDiffeomorph x).isBoundaryPoint_iff (by simp)).1 hx
  let τ : I → ℝ := fun s => R * (2 * s - 1)
  have hτ : Continuous τ := by fun_prop
  have hτ0 : ∀ x, f.toFun (τ 0, x) = x := fun x => hR _ x (by simp [τ, abs_of_pos hR0])
  have hτ1 : ∀ x, f.toFun (τ 1, x) = x := fun x => hR _ x (by norm_num [τ, abs_of_pos hR0])
  let H : (ContinuousMap.id S).Homotopy (ContinuousMap.id S) :=
    ⟨⟨fun q => f.toFun (τ q.1, q.2), by fun_prop⟩, hτ0, hτ1⟩
  let H' : (ContinuousMap.id ((𝓡∂ 2).boundary S)).Homotopy (ContinuousMap.id _) :=
    ⟨⟨fun q => ⟨f.toFun (τ q.1, q.2), hbd _ _ q.2.2⟩, by fun_prop⟩,
      fun x => Subtype.ext (hτ0 x), fun x => Subtype.ext (hτ1 x)⟩
  have hzero : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hcbd : ∀ z, c z ∈ (𝓡∂ 2).boundary S ↔ halfLineCoord z.1 = 0 := fun z =>
    ((hc z).isBoundaryPoint_iff (by simp)).symm.trans (isBoundaryPoint_cylinder_iff z)
  let b : Circle → (𝓡∂ 2).boundary S := fun z => ⟨c (halfLineMk 0, z), (hcbd _).2 hzero⟩
  have hbc : Continuous b :=
    (hc.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  have hbe : IsClosedEmbedding b := hbc.isClosedEmbedding fun z w hzw =>
    congrArg Prod.snd (hinj (congrArg Subtype.val hzw))
  have hbo : IsOpen (range b) := by
    have h1 : range b = Subtype.val ⁻¹' range c := by
      ext x
      refine ⟨fun ⟨z, hz⟩ => ⟨_, congrArg Subtype.val hz⟩, fun ⟨z, hz⟩ => ⟨z.2, Subtype.ext ?_⟩⟩
      rw [← hz]
      exact congrArg c (Prod.ext (halfLine_ext (hzero.trans ((hcbd z).1 (hz ▸ x.2)).symm)) rfl)
    rw [h1]
    exact hc.isOpen_range.preimage continuous_subtype_val
  let e : Path (b 1) (b 1) := H'.evalAt (b 1)
  -- the track of the point is null-homotopic in the boundary
  have he : e.Homotopic (Path.refl (b 1)) := by
    by_cases hdisc : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1)
    · rcases h with ⟨x, hx, hfix⟩ | ⟨h, -⟩
      · exact homotopic_refl_of_track H' (x := ⟨x, hx⟩) (fun t => Subtype.ext (hfix _))
          (joined_boundary hdisc _ _).somePath fun _ => rfl
      · exact absurd hdisc (not_nonempty_iff.2 h)
    · rw [not_nonempty_iff] at hdisc
      refine homotopic_refl_of_map o hdisc e ?_
      rcases h with ⟨x, hx, hfix⟩ | ⟨-, hann⟩
      · obtain ⟨g, m, hS⟩ := exists_isOfType_succ o ⟨x, hx⟩
        have := hS.pathConnectedSpace
        exact homotopic_refl_of_track H (fun t => hfix _) (PathConnectedSpace.somePath x _)
          fun _ => rfl
      · have h1 := mem_center_of_track H (e := e.map continuous_subtype_val) fun _ => rfl
        rw [center_fundamentalGroup_eq_bot o ⟨_, (b 1).2⟩ hdisc hann, Subgroup.mem_bot] at h1
        exact Path.Homotopic.Quotient.eq.1 h1
  have h01 : θ (-R) = θ R := by
    have h1 := angle_eq_of_homotopic ⟨hbe.isEmbedding, hbo⟩ hbe.isClosed_range he
      (θ := ⟨fun s => θ (τ s), hθ.comp hτ⟩) fun s => Subtype.ext (hθc _)
    simpa [τ, two_mul] using h1
  -- the angle is constant where the loop is the identity
  have hend : ∀ r : ℝ, |r| = R → ∀ t, θ ((1 + t ^ 2) * r) = θ r := fun r hr t => by
    have hone : ∀ t, Circle.exp (θ ((1 + t ^ 2) * r)) = 1 := fun t =>
      (congrArg Prod.snd (hinj ((hR ((1 + t ^ 2) * r) _ (by
        rw [Real.norm_eq_abs, abs_mul, hr, abs_of_pos (by positivity)]
        nlinarith [sq_nonneg t])).symm.trans (hθc _)))).symm
    have h1 := congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq
      (g₁ := fun t : ℝ => θ ((1 + t ^ 2) * r)) (g₂ := fun _ => θ r) (hθ.comp (by fun_prop))
      continuous_const (funext fun t => (hone t).trans (by simpa using (hone 0).symm)) 0
      (by simp)) t
    exact h1
  have hall : ∀ t, R ≤ |t| → θ t = θ R := fun t ht => by
    have h1 : (1 + √(|t| / R - 1) ^ 2) * R = |t| := by
      rw [Real.sq_sqrt (sub_nonneg.2 ((one_le_div hR0).2 ht)), add_sub_cancel,
        div_mul_cancel₀ _ hR0.ne']
    rcases abs_choice t with h2 | h2
    · rw [← h2, ← h1, hend R (abs_of_pos hR0)]
    · rw [← neg_eq_iff_eq_neg.2 h2, ← h1, ← mul_neg, hend (-R) (by rw [abs_neg, abs_of_pos hR0]),
        h01]
  exact ⟨R, fun t t' ht ht' => (hall t ht).trans (hall t' ht').symm⟩

/-- **Loops that fix a point on every boundary twist no boundary circle**, if the components without
fixed boundary points are neither discs nor annuli. -/
theorem twistsNone (o : Manifold.Orientation (𝓡∂ 2) S) {K : Set S}
    (h : ∀ x : S, (connectedComponent x ∩ (𝓡∂ 2).boundary S ∩ K).Nonempty ∨
      IsEmpty (connectedComponent x ≃ₜ closedBall (0 : ℂ) 1) ∧
        IsEmpty (connectedComponent x ≃ₜ Circle × I)) : TwistsNone K := by
  intro f hf hfK c hc hinj
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  let C : Opens S := ⟨connectedComponent (c (halfLineMk 0, 1)), isOpen_connectedComponent⟩
  have : CompactSpace C := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hCl : IsClopen (C : Set S) := isClopen_connectedComponent
  have := preconnectedSpace_cylinder
  have hcC : ∀ z, c z ∈ C := fun z => (isPreconnected_range hc.contMDiff.continuous)
    |>.subset_connectedComponent (mem_range_self _) (mem_range_self z)
  -- the part of the loop on the component of the circle
  obtain ⟨g, hgf, hgoff⟩ := exists_part hf hCl
  obtain ⟨k, hk, -⟩ := Move.exists_restrict (ι := ((↑) : C → S)) Subtype.val_injective
    (isLocalDiffeomorph_subtype_val C) g (K := C) hCl.1.isCompact (by simp) hgoff
  replace hk : ∀ t (x : C), (k.toFun (t, x) : S) = f.toFun (t, x) := fun t x =>
    (hk t x).trans (hgf t x x.2)
  obtain ⟨R, hR⟩ := hf
  have h1 := noTwist_of_connectedSpace (o.restrictOpens C) (f := k)
    ⟨R, fun t x ht => Subtype.ext ((hk t x).trans (hR t x ht))⟩ ((h _).imp_left ?_)
    (c := fun z => ⟨c z, hcC z⟩) (fun z => isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (isLocalDiffeomorph_subtype_val C _) (hc z)) fun z z' hz => hinj (congrArg Subtype.val hz)
  · exact fun θ hθ hθc => h1 θ hθ fun t => Subtype.ext ((hk t _).trans (hθc t))
  · rintro ⟨x, ⟨hxC, hxb⟩, hxK⟩
    exact ⟨⟨x, hxC⟩, ((isLocalDiffeomorph_subtype_val (n := ∞) C ⟨x, hxC⟩).isBoundaryPoint_iff
      (by simp)).2 hxb, fun t => Subtype.ext ((hk t _).trans (hfK t x hxK))⟩

end StatementNotions.OpenModuli
