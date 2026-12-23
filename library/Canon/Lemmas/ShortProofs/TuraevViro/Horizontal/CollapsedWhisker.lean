/-
The collapsed whiskering of a cobordism with corners.
-/
import Canon.Lemmas.Bordism.GluingUnique
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.InteriorPush

/-!
# The collapsed whiskering

Let `X` be a horizontal gluing of a cobordism with corners `W` from `S` to `S'` and the cylinder
over a bordism `l`, so that its source `A` is `S` glued to `l`.  After the sides are collapsed,
`X` is the union of the collapsed cylinder over `A` and of the collapsed `W`, along `S`: the
cylinder carries the part over `l` and the thickened source, and `W` is pushed off its source.  At
interior points both inclusions are induced by orientation-preserving local diffeomorphisms.

## Main results

* `exists_whiskerSink`: the map of the cylinder over `A`.
* `whiskerSink_left`, `whiskerSink_seam`: at interior points it is an
  orientation-preserving local diffeomorphism.
* `exists_collapsed_whisker_maps`: the decomposition.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

open BordismB

/-- An interior point is outside the foot of a collar. -/
theorem notMem_image_zero_of_isInteriorPoint {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {Y : Type} [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J 1 Y]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I 1 X] {c : EuclideanHalfSpace 1 × Y → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) {x : X} (hx : I.IsInteriorPoint x) :
    x ∉ c '' {p | p.1.1 0 = 0} := by
  rintro ⟨p, hp, rfl⟩
  exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1
    ((mem_boundary_halfLine_prod_iff p).2 (Or.inl hp))
    (((hc p).isInteriorPoint_iff (by simp)).2 hx)

variable {M N P : ClosedOrientedManifold 1}

/-- The collar of the side of a cylinder at a point over the incoming end. -/
theorem cylinder_inCollar_apply (S : BordismB M N) (s : EuclideanHalfSpace 1)
    (u : Icc (0 : ℝ) 1) (x : M.carrier) :
    (TwoBordism.cylinder S).inCollar (s, (cylinderDiffeomorph M).symm (u, x)) =
      (u, S.inCollar (s, x)) := by
  show sideCollar S.inCollar
    (s, cylinderDiffeomorph M ((cylinderDiffeomorph M).symm (u, x))) = _
  rw [(cylinderDiffeomorph M).apply_symm_apply]
  rfl

/-- The collar of the side of a cylinder at a point over the outgoing end. -/
theorem cylinder_outCollar_apply (S : BordismB M N) (s : EuclideanHalfSpace 1)
    (u : Icc (0 : ℝ) 1) (y : N.carrier) :
    (TwoBordism.cylinder S).outCollar (s, (cylinderDiffeomorph N).symm (u, y)) =
      (u, S.outCollar (s, y)) := by
  show sideCollar S.outCollar
    (s, cylinderDiffeomorph N ((cylinderDiffeomorph N).symm (u, y))) = _
  rw [(cylinderDiffeomorph N).apply_symm_apply]
  rfl

/-- The source of a cylinder. -/
theorem cylinder_sourceCollar_zero (S : BordismB M N) (p : S.carrier) :
    (TwoBordism.cylinder S).sourceCollar (halfLineMk 0, p) = ((0 : Icc (0 : ℝ) 1), p) :=
  Prod.ext (Subtype.ext ((cylinderInCollar_fst_eq_zero_iff (X := S.carrier) _).2
    (halfLineCoord_mk_of_nonneg le_rfl))) rfl

/-- The target of a cylinder. -/
theorem cylinder_targetCollar_zero (S : BordismB M N) (p : S.carrier) :
    (TwoBordism.cylinder S).targetCollar (halfLineMk 0, p) = ((1 : Icc (0 : ℝ) 1), p) :=
  Prod.ext (Subtype.ext ((cylinderOutCollar_fst_eq_one_iff (X := S.carrier) _).2
    (halfLineCoord_mk_of_nonneg le_rfl))) rfl

section Whiskering

variable {S S' : BordismB M N} {l : BordismB N P} {A B : BordismB M P}
  {W : BordismB.TwoBordism S S'} {X : BordismB.TwoBordism A B}
  {a₁ : S.carrier → A.carrier} {a₂ : l.carrier → A.carrier}
  {b₁ : S'.carrier → B.carrier} {b₂ : l.carrier → B.carrier}
  {j : W.carrier → X.carrier} {j' : (TwoBordism.cylinder l).carrier → X.carrier}
  (h : TwoBordism.IsHorizontalGluing W (TwoBordism.cylinder l) X a₁ a₂ b₁ b₂ j j')
  {e a δ : ℝ} (hd : IsPushData W e a δ)
include h hd

/-- On the common end the two pieces of the cylinder agree. -/
theorem sink_eq_right (v : Icc (0 : ℝ) 1) {p : S.carrier} {p' : l.carrier}
    (he : a₁ p = a₂ p') : j (sourceSink W e a δ (v, p)) = j' (v, p') := by
  obtain ⟨y, rfl, rfl⟩ := (h.1.eq_iff p p').1 he
  rw [hd.sourceSink_end, ← cylinder_inCollar_apply]
  exact (h.2.2.1.2.2.1.2 _ _).2 ⟨_, rfl, rfl⟩

/-- The cylinder over `A` maps to the whiskering. -/
theorem exists_whiskerSink : ∃ φ : Icc (0 : ℝ) 1 × A.carrier → X.carrier, Continuous φ ∧
    (∀ v p, φ (v, a₁ p) = j (sourceSink W e a δ (v, p))) ∧
    ∀ v p', φ (v, a₂ p') = j' (v, p') := by
  have hex : ∀ q : Icc (0 : ℝ) 1 × A.carrier, ∃ x : X.carrier,
      (∀ p, a₁ p = q.2 → x = j (sourceSink W e a δ (q.1, p))) ∧
        ∀ p', a₂ p' = q.2 → x = j' (q.1, p') := by
    rintro ⟨v, x⟩
    rcases h.1.exists_eq x with ⟨p, rfl⟩ | ⟨p', rfl⟩
    · exact ⟨_, fun q hq => by rw [h.1.injective_left hq],
        fun q hq => sink_eq_right h hd v hq.symm⟩
    · exact ⟨_, fun q hq => (sink_eq_right h hd v hq).symm,
        fun q hq => by rw [h.1.injective_right hq]⟩
  choose φ hφ₁ hφ₂ using hex
  refine ⟨φ, ?_, fun v p => hφ₁ (v, a₁ p) p rfl, fun v p' => hφ₂ (v, a₂ p') p' rfl⟩
  have hf : Continuous fun q : Icc (0 : ℝ) 1 × S.carrier => (q.1, a₁ q.2) :=
    continuous_fst.prodMk (h.1.continuous_left.comp continuous_snd)
  have hg : Continuous fun q : Icc (0 : ℝ) 1 × l.carrier => (q.1, a₂ q.2) :=
    continuous_fst.prodMk (h.1.continuous_right.comp continuous_snd)
  have hcover : (fun q : Icc (0 : ℝ) 1 × S.carrier => (q.1, a₁ q.2)) '' univ ∪
      (fun q : Icc (0 : ℝ) 1 × l.carrier => (q.1, a₂ q.2)) '' univ = univ := by
    refine eq_univ_of_forall fun q => ?_
    rcases h.1.exists_eq q.2 with ⟨p, hp⟩ | ⟨p, hp⟩
    · exact Or.inl ⟨(q.1, p), mem_univ _, Prod.ext rfl hp⟩
    · exact Or.inr ⟨(q.1, p), mem_univ _, Prod.ext rfl hp⟩
  rw [← continuousOn_univ, ← hcover]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isCompact_univ.image hf).isClosed
    (isCompact_univ.image hg).isClosed
  · exact continuousOn_image_of_comp isCompact_univ hf.continuousOn
      ((h.2.2.1.1.1.comp hd.continuous_sourceSink).continuousOn.congr
        fun q _ => hφ₁ _ q.2 rfl)
  · exact continuousOn_image_of_comp isCompact_univ hg.continuousOn
      (h.2.2.1.1.2.continuousOn.congr fun q _ => hφ₂ _ q.2 rfl)

variable {φ : Icc (0 : ℝ) 1 × A.carrier → X.carrier}
  (hφ₁ : ∀ v p, φ (v, a₁ p) = j (sourceSink W e a δ (v, p)))
  (hφ₂ : ∀ v p', φ (v, a₂ p') = j' (v, p'))

section
include hφ₁

/-- Over an interior point of `S` the map of the cylinder over `A` is an orientation-preserving
local diffeomorphism. -/
theorem whiskerSink_left {v : Icc (0 : ℝ) 1} (hv : (v : ℝ) ∈ Ioo (0 : ℝ) 1) {p : S.carrier}
    (hp : (𝓡∂ (1 + 1)).IsInteriorPoint p) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ φ (v, a₁ p) ∧
      ((Manifold.Orientation.icc 0 1).prod A.orientation).PreservesAt X.orientation φ
        (v, a₁ p) := by
  have hps := notMem_image_zero_of_isInteriorPoint S.isLocalDiffeomorph_outCollar hp
  have ha := h.1.isLocalDiffeomorphAt_left p hps
  have hL : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞
      (Prod.map id a₁ : Icc (0 : ℝ) 1 × S.carrier → _) (v, p) :=
    ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph v).prodMap ha
  have hk := hd.isLocalDiffeomorphAt_sourceSink hv hp
  have hint : ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).IsInteriorPoint (sourceSink W e a δ (v, p)) := by
    refine (hk.isInteriorPoint_iff (by simp)).1 ?_
    exact ModelWithCorners.interior_prod.ge ⟨Icc_isInteriorPoint_interior hv, hp⟩
  obtain ⟨hj, hjo⟩ := h.2.2.1.2.2.2.1 _
    (notMem_image_zero_of_isInteriorPoint W.isLocalDiffeomorph_outCollar hint)
  have heq : φ ∘ Prod.map id a₁ = j ∘ sourceSink W e a δ := funext fun q => hφ₁ q.1 q.2
  have hld : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ φ
      (v, a₁ p) :=
    isLocalDiffeomorphAt_of_comp_right (ψ := φ) (w := (v, p)) hL
      (by rw [heq]; exact IsLocalDiffeomorphAt.comp _ _ hk hj)
  refine ⟨hld, ?_⟩
  refine Manifold.Orientation.PreservesAt.of_comp_right (j := Prod.map id a₁) (w := (v, p))
    ((Manifold.Orientation.preservesAt_id _ v).prodMap (h.1.preservesAt_left p hps)
      mdifferentiableAt_id (ha.mdifferentiableAt (by simp))) ?_
    (hld.mdifferentiableAt (by simp)) (hL.mdifferentiableAt (by simp))
  rw [heq]
  exact hjo.comp (hd.preservesAt_sourceSink hv hp) (hj.mdifferentiableAt (by simp))
    (hk.mdifferentiableAt (by simp))

end

section
include hφ₁ hφ₂

/-- Over an interior point of the seam of `A` the map of the cylinder over `A` is an
orientation-preserving local diffeomorphism. -/
theorem whiskerSink_seam {v : Icc (0 : ℝ) 1} (hv : (v : ℝ) ∈ Ioo (0 : ℝ) 1) (y : N.carrier) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ φ
        (v, a₁ (S.outCollar (halfLineMk 0, y))) ∧
      ((Manifold.Orientation.icc 0 1).prod A.orientation).PreservesAt X.orientation φ
        (v, a₁ (S.outCollar (halfLineMk 0, y))) := by
  have hb := h.1.isLocalDiffeomorphAt_bicollar y
  have hb0 : bicollar S l a₁ a₂ (0, y) = a₁ (S.outCollar (halfLineMk 0, y)) :=
    h.1.bicollar_zero y
  have hproj : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 1)))
      ((𝓡∂ 1).prod (𝓘(ℝ, ℝ).prod (𝓡 1))) ∞
      (Prod.map (projIcc (0 : ℝ) 1 zero_le_one) id) ((v : ℝ), (0 : ℝ), y) :=
    isRealCoord_real.isLocalDiffeomorphAt_prod (I := 𝓘(ℝ, ℝ).prod (𝓡 1)) (N := ℝ × N.carrier)
      (isRealCoord_Icc (a := 0) (b := 1)) (U := Ioo 0 1) (V := Ioo 0 1) isOpen_Ioo isOpen_Ioo
      (φ := id) (ψ := id) contDiffOn_id contDiffOn_id
      (fun s hs _ => ⟨hs, Ioo_subset_Icc_self hs⟩) (fun _ hs _ => ⟨hs, mem_univ _⟩)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (p := ((v : ℝ), (0 : ℝ), y)) hv
  have hL : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 1)))
      ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞
      (fun q : ℝ × ℝ × N.carrier =>
        (projIcc (0 : ℝ) 1 zero_le_one q.2.1, bicollar S l a₁ a₂ (q.1, q.2.2)))
      ((0 : ℝ), (v : ℝ), y) :=
    IsLocalDiffeomorphAt.comp
      (g := Prod.map (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞) (bicollar S l a₁ a₂)) _ _
      (IsLocalDiffeomorphAt.comp (g := Prod.map (projIcc (0 : ℝ) 1 zero_le_one) id) _ _
        (isLocalDiffeomorphAt_exchange ((0 : ℝ), (v : ℝ), y)) hproj)
      (((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph _).prodMap hb)
  have hC : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ (1 + 1)) ∞
      ((cylinderDiffeomorph N).symm ∘ Prod.map (projIcc (0 : ℝ) 1 zero_le_one) id)
      ((v : ℝ), y) :=
    IsLocalDiffeomorphAt.comp _ _
      (isRealCoord_real.isLocalDiffeomorphAt_prod (I := 𝓡 1) (N := N.carrier)
        (isRealCoord_Icc (a := 0) (b := 1)) (U := Ioo 0 1) (V := Ioo 0 1) isOpen_Ioo isOpen_Ioo
        (φ := id) (ψ := id) contDiffOn_id contDiffOn_id
        (fun s hs _ => ⟨hs, Ioo_subset_Icc_self hs⟩) (fun _ hs _ => ⟨hs, mem_univ _⟩)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) (p := ((v : ℝ), y)) hv)
      ((cylinderDiffeomorph N).symm.isLocalDiffeomorph _)
  have hG : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 1)))
      ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞
      (fun q : ℝ × ℝ × N.carrier => seamBicollar W.outCollar (TwoBordism.cylinder l).inCollar j j'
        (q.1, (cylinderDiffeomorph N).symm (projIcc (0 : ℝ) 1 zero_le_one q.2.1, q.2.2)))
      ((0 : ℝ), (v : ℝ), y) :=
    IsLocalDiffeomorphAt.comp
      (g := seamBicollar W.outCollar (TwoBordism.cylinder l).inCollar j j') _ _
      (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph 0).prodMap hC)
      (h.2.2.1.2.2.2.2.2.1 _)
  have hψ : bendDepth a δ (-(0 : ℝ)) = 1 := bendDepth_of_nonpos hd.pos (by simp)
  have hβ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 1)))
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 1))) ∞
      (fun q : ℝ × ℝ × N.carrier => (q.1, q.2.1 * bendDepth a δ (-q.1), q.2.2))
      ((0 : ℝ), (v : ℝ), y) :=
    isLocalDiffeomorphAt_fibred (f := fun s v => v * bendDepth a δ (-s))
      (contDiff_snd.mul ((contDiff_bendDepth a δ).comp contDiff_fst.neg))
      ((hasDerivAt_id' (v : ℝ)).mul_const _) (by rw [hψ, one_mul]; exact one_ne_zero) y
  have hnhd : ∀ᶠ q in 𝓝 ((0 : ℝ), (v : ℝ), y), φ (projIcc (0 : ℝ) 1 zero_le_one q.2.1,
      bicollar S l a₁ a₂ (q.1, q.2.2)) = seamBicollar W.outCollar (TwoBordism.cylinder l).inCollar
        j j' (q.1, (cylinderDiffeomorph N).symm
          (projIcc (0 : ℝ) 1 zero_le_one (q.2.1 * bendDepth a δ (-q.1)), q.2.2)) := by
    filter_upwards [(isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ)).mem_nhds
      (show ((0 : ℝ), (v : ℝ), y) ∈ Ioo (-e) e ×ˢ (Ioo (0 : ℝ) 1 ×ˢ univ) from
        ⟨⟨by linarith [hd.pos, hd.lt], by linarith [hd.pos, hd.lt]⟩, hv, mem_univ _⟩)] with q hq
    unfold bicollar seamBicollar
    by_cases hs : q.1 ≤ 0
    · rw [if_pos hs, if_pos hs, hφ₁]
      refine congrArg j ((IsPushData.sourceSink_side _ _ ⟨neg_nonneg.2 hs,
        by linarith [hq.1.1]⟩).trans ?_)
      show sideCoord W (-q.1, _, q.2.2) = _
      rw [projIcc_of_mem _ (Ioo_subset_Icc_self hq.2.1)]
      rfl
    · rw [if_neg hs, if_neg hs, hφ₂, cylinder_inCollar_apply,
        bendDepth_of_nonpos hd.pos (by linarith), mul_one]
  have hld := isLocalDiffeomorphAt_of_eventually_comp_eq hL
    (IsLocalDiffeomorphAt.comp _ _ hβ (by simpa only [hψ, mul_one] using hG)) hnhd
  rw [show projIcc (0 : ℝ) 1 zero_le_one (v : ℝ) = v from projIcc_val _ v, hb0] at hld
  refine ⟨hld, Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt
    (n := ∞) (by simp) hld ?_⟩
  rw [← hb0]
  refine mem_closure_of_tendsto
    (f := fun s : ℝ => (v, bicollar S l a₁ a₂ (s, y))) (b := 𝓝[<] (0 : ℝ)) ?_ ?_
  · exact Tendsto.mono_left ((continuousAt_const.prodMk
      (hb.contMDiffAt.continuousAt.comp (f := fun s : ℝ => (s, y))
        (continuousAt_id.prodMk continuousAt_const))).tendsto) nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
    have hint : (𝓡∂ (1 + 1)).IsInteriorPoint (endCoord S (-s, y)) :=
      ((isLocalDiffeomorphAt_endCoord (neg_pos.2 hs) y).isInteriorPoint_iff (by simp)).1
        BoundarylessManifold.isInteriorPoint
    have hk := (whiskerSink_left h hd hφ₁ hv hint).2
    rw [show bicollar S l a₁ a₂ (s, y) = a₁ (endCoord S (-s, y)) from if_pos hs.le]
    exact hk

/-- At interior points the map of the cylinder over `A` is an orientation-preserving local
diffeomorphism. -/
theorem whiskerSink_interior {q : Icc (0 : ℝ) 1 × A.carrier}
    (hq : ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).IsInteriorPoint q) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ φ q ∧
      ((Manifold.Orientation.icc 0 1).prod A.orientation).PreservesAt X.orientation φ q := by
  obtain ⟨hv, hx⟩ := ModelWithCorners.interior_prod.le hq
  have hv' : (q.1 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    by_contra hn
    refine (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 ?_ hv
    show q.1 ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1)
    rw [boundary_Icc]
    rcases q.1.2.1.eq_or_lt with h0 | h0
    · exact Or.inl (Subtype.ext h0.symm)
    · exact Or.inr (Subtype.ext (q.1.2.2.eq_or_lt.resolve_right fun h1 => hn ⟨h0, h1⟩))
  obtain ⟨v, x⟩ := q
  rcases h.1.exists_eq x with ⟨p, rfl⟩ | ⟨p', rfl⟩
  · by_cases hp : p ∈ S.outCollar '' {q | q.1.1 0 = 0}
    · obtain ⟨y, rfl⟩ := (IsGluing.mem_outSeam_iff S p).1 hp
      exact whiskerSink_seam h hd hφ₁ hφ₂ hv' y
    · exact whiskerSink_left h hd hφ₁ hv'
        (((h.1.isLocalDiffeomorphAt_left p hp).isInteriorPoint_iff (by simp)).2 hx)
  by_cases hp : p' ∈ l.inCollar '' {q | q.1.1 0 = 0}
  · obtain ⟨y, rfl⟩ := (IsGluing.mem_inSeam_iff l p').1 hp
    rw [← (h.1.eq_iff _ _).2 ⟨y, rfl, rfl⟩]
    exact whiskerSink_seam h hd hφ₁ hφ₂ hv' y
  have ha := h.1.isLocalDiffeomorphAt_right p' hp
  have hint : ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).IsInteriorPoint (v, p') :=
    ModelWithCorners.interior_prod.ge ⟨hv, (ha.isInteriorPoint_iff (by simp)).2 hx⟩
  obtain ⟨hj, hjo⟩ := h.2.2.1.2.2.2.2.1 (v, p')
    (notMem_image_zero_of_isInteriorPoint (TwoBordism.cylinder l).isLocalDiffeomorph_inCollar hint)
  have hL : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞
      (Prod.map id a₂ : Icc (0 : ℝ) 1 × l.carrier → _) (v, p') :=
    ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph v).prodMap ha
  have heq : φ ∘ Prod.map id a₂ = j' := funext fun q => hφ₂ q.1 q.2
  have hld : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ φ
      (v, a₂ p') :=
    isLocalDiffeomorphAt_of_comp_right (ψ := φ) (w := (v, p')) hL (by rw [heq]; exact hj)
  refine ⟨hld, Manifold.Orientation.PreservesAt.of_comp_right (j := Prod.map id a₂) (w := (v, p'))
    ((Manifold.Orientation.preservesAt_id _ v).prodMap (h.1.preservesAt_right p' hp)
      mdifferentiableAt_id (ha.mdifferentiableAt (by simp))) ?_
    (hld.mdifferentiableAt (by simp)) (hL.mdifferentiableAt (by simp))⟩
  rw [heq]
  exact hjo

end

omit hd in
/-- No point from `W` is on the collapsed side of the whiskering. -/
theorem ne_sidePoint_of_gluing (w : W.carrier) (u : Icc (0 : ℝ) 1) (z : P.carrier) :
    j w ≠ sidePoint X u z := by
  obtain ⟨ε, hε, hout⟩ := h.2.2.2.2.1
  intro he
  have hz := hout (halfLineMk 0, (cylinderDiffeomorph P).symm (u, z))
    (Unoriented.BordismB.TwoBordism.halfLineMk_zero_coord_lt hε)
  obtain ⟨c, -, hc⟩ := (h.2.2.1.2.2.1.2 _ _).1 (he.trans hz.symm)
  rw [cylinder_outCollar_apply] at hc
  exact disjoint_left.1 l.disjoint_range ⟨_, (congrArg Prod.snd hc).symm⟩ ⟨_, rfl⟩

omit hd h in
/-- **The collapsed whiskering is the union of the collapsed cylinder over the source and the
collapsed cobordism along the old source.** -/
theorem exists_collapsed_whisker_maps
    (h : TwoBordism.IsHorizontalGluing W (TwoBordism.cylinder l) X a₁ a₂ b₁ b₂ j j') :
    ∃ (Φ : (TwoBordism.cylinder A).Collapsed → X.Collapsed) (Φ' : W.Collapsed → X.Collapsed)
      (φ : (TwoBordism.cylinder A).carrier → X.carrier) (φ' : W.carrier → X.carrier),
      Continuous Φ ∧ Continuous Φ' ∧ Injective Φ ∧ Injective Φ' ∧
      (∀ p, Φ (Quot.mk _ p) = Quot.mk _ (φ p)) ∧ (∀ p, Φ' (Quot.mk _ p) = Quot.mk _ (φ' p)) ∧
      range Φ ∪ range Φ' = univ ∧
      (∀ x y, Φ x = Φ' y ↔ ∃ q : S.carrier,
        x = Quot.mk _ ((TwoBordism.cylinder A).targetCollar (halfLineMk 0, a₁ q)) ∧
          y = Quot.mk _ (W.sourceCollar (halfLineMk 0, q))) ∧
      (∀ q : A.carrier,
        Φ (Quot.mk _ ((TwoBordism.cylinder A).sourceCollar (halfLineMk 0, q))) =
          Quot.mk _ (X.sourceCollar (halfLineMk 0, q))) ∧
      (∀ q : l.carrier,
        Φ (Quot.mk _ ((TwoBordism.cylinder A).targetCollar (halfLineMk 0, a₂ q))) =
          Quot.mk _ (X.targetCollar (halfLineMk 0, b₂ q))) ∧
      (∀ q : S'.carrier, Φ' (Quot.mk _ (W.targetCollar (halfLineMk 0, q))) =
        Quot.mk _ (X.targetCollar (halfLineMk 0, b₁ q))) ∧
      (∀ p, ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).IsInteriorPoint p →
        IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ φ p ∧
          (TwoBordism.cylinder A).orientation.PreservesAt X.orientation φ p) ∧
      ∀ p, ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).IsInteriorPoint p →
        IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ φ' p ∧
          W.orientation.PreservesAt X.orientation φ' p := by
  obtain ⟨e, a, δ, hd⟩ := exists_isPushData W
  obtain ⟨φ, hφc, hφ₁, hφ₂⟩ := exists_whiskerSink h hd
  obtain ⟨εo, hεo, hout⟩ := h.2.2.2.2.1
  obtain ⟨εs, hεs, hsrc⟩ := h.2.2.2.2.2.1
  obtain ⟨εt, hεt, htgt⟩ := h.2.2.2.2.2.2
  obtain ⟨εA, hεA, hAout⟩ := h.1.2.2.2.2.2.2.2
  have hz : ∀ {η : ℝ}, 0 < η → (halfLineMk 0).1 0 < η := fun hη =>
    Unoriented.BordismB.TwoBordism.halfLineMk_zero_coord_lt hη
  have hside : ∀ u z, sidePoint X u z = j' (u, l.outCollar (halfLineMk 0, z)) := fun u z => by
    rw [← cylinder_outCollar_apply]
    exact (hout (halfLineMk 0, (cylinderDiffeomorph P).symm (u, z)) (hz hεo)).symm
  have hAside : ∀ u z, sidePoint (TwoBordism.cylinder A) u z =
      (u, a₂ (l.outCollar (halfLineMk 0, z))) := fun u z => by
    rw [sidePoint, cylinder_outCollar_apply, hAout (halfLineMk 0, z) (hz hεA)]
  -- a point of the cylinder over a side point of the whiskering
  have hseg : ∀ v x u z, φ (v, x) = sidePoint X u z →
      (v, x) = sidePoint (TwoBordism.cylinder A) u z := by
    intro v x u z he
    rcases h.1.exists_eq x with ⟨p, rfl⟩ | ⟨p', rfl⟩
    · exact absurd ((hφ₁ v p).symm.trans he) (ne_sidePoint_of_gluing h _ u z)
    · rw [hside, hφ₂] at he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.2.2.1.2.1.2 he)
      exact (hAside _ z).symm
  -- a point of the cylinder over a point of `W`
  have hleft : ∀ v x w, φ (v, x) = j w → ∃ p, x = a₁ p ∧ sourceSink W e a δ (v, p) = w := by
    intro v x w he
    rcases h.1.exists_eq x with ⟨p, rfl⟩ | ⟨p', rfl⟩
    · exact ⟨p, rfl, h.2.2.1.2.1.1 ((hφ₁ v p).symm.trans he)⟩
    · rw [hφ₂] at he
      obtain ⟨c, hw, hc⟩ := (h.2.2.1.2.2.1.2 _ _).1 he.symm
      obtain ⟨⟨u, y⟩, rfl⟩ := (cylinderDiffeomorph N).symm.surjective c
      replace hc := hc.trans (cylinder_inCollar_apply l _ u y)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
      exact ⟨S.outCollar (halfLineMk 0, y), ((h.1.eq_iff _ _).2 ⟨y, rfl, rfl⟩).symm,
        (hd.sourceSink_end _ y).trans hw.symm⟩
  let Φ : (TwoBordism.cylinder A).Collapsed → X.Collapsed :=
    Quot.lift (fun p => Quot.mk _ (φ p)) fun p q hpq => by
      obtain ⟨z, u, u', rfl, rfl⟩ := (sameSegment_iff (TwoBordism.cylinder A) p q).1 hpq
      rw [hAside, hAside, hφ₂, hφ₂, ← hside, ← hside]
      exact mk_sidePoint X _ _ _
  let Φ' : W.Collapsed → X.Collapsed :=
    Quot.lift (fun p => Quot.mk _ (j (sourcePush W e a δ p))) fun p q hpq => by
      obtain ⟨y, u, u', rfl, rfl⟩ := (sameSegment_iff W p q).1 hpq
      rw [hd.sourcePush_sidePoint, hd.sourcePush_sidePoint]
  refine ⟨Φ, Φ', φ, j ∘ sourcePush W e a δ, continuous_quot_lift _ (continuous_quot_mk.comp hφc),
    continuous_quot_lift _
      (continuous_quot_mk.comp (h.2.2.1.1.1.comp hd.continuous_sourcePush)),
    ?_, ?_, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_,
    fun p hp => whiskerSink_interior h hd hφ₁ hφ₂ hp, ?_⟩
  · rintro ⟨⟨v, x⟩⟩ ⟨⟨v', x'⟩⟩ he
    rcases (collapsed_mk_eq_iff X).1 he with he | ⟨z, u, u', hp, hq⟩
    · rcases h.1.exists_eq x with ⟨p, rfl⟩ | ⟨p', rfl⟩
      · rw [hφ₁] at he
        obtain ⟨p₂, rfl, hs⟩ := hleft v' x' _ he.symm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hd.sourceSink_injective hs)
        rfl
      · rcases h.1.exists_eq x' with ⟨p, rfl⟩ | ⟨p₂, rfl⟩
        · rw [hφ₁] at he
          obtain ⟨p₃, hx, hs⟩ := hleft v _ _ he
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hd.sourceSink_injective hs)
          rw [hx]
        · rw [hφ₂, hφ₂] at he
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.2.2.1.2.1.2 he)
          rfl
    · rw [hseg v x u z hp, hseg v' x' u' z hq]
      exact mk_sidePoint (TwoBordism.cylinder A) u u' z
  · rintro ⟨p⟩ ⟨q⟩ he
    rcases (collapsed_mk_eq_iff X).1 he with he | ⟨z, u, u', hp, -⟩
    · exact (collapsed_mk_eq_iff W).2 (hd.sourcePush_eq_sourcePush (h.2.2.1.2.1.1 he))
    · exact absurd hp (ne_sidePoint_of_gluing h _ u z)
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨x, rfl⟩ := Quot.exists_rep x
    rcases h.2.2.1.2.2.1.1.ge (mem_univ x) with ⟨w, rfl⟩ | ⟨⟨v, p'⟩, rfl⟩
    · rcases hd.range_sourceSink_union_range_sourcePush.ge (mem_univ w) with
        ⟨⟨v, p⟩, rfl⟩ | ⟨p, rfl⟩
      · exact Or.inl ⟨Quot.mk _ (v, a₁ p), congrArg (Quot.mk _) (hφ₁ v p)⟩
      · exact Or.inr ⟨Quot.mk _ p, rfl⟩
    · exact Or.inl ⟨Quot.mk _ (v, a₂ p'), congrArg (Quot.mk _) (hφ₂ v p')⟩
  · rintro ⟨⟨v, x⟩⟩ ⟨w⟩
    constructor
    · intro he
      rcases (collapsed_mk_eq_iff X).1 he with he | ⟨z, u, u', -, hq⟩
      · obtain ⟨p, rfl, hs⟩ := hleft v x _ he
        obtain ⟨rfl, hw⟩ := hd.sourcePush_eq_sourceSink_iff.1 hs.symm
        exact ⟨p, by rw [cylinder_targetCollar_zero], hw⟩
      · exact absurd hq (ne_sidePoint_of_gluing h _ u' z)
    · rintro ⟨q, hx, hw⟩
      rw [hx, hw, cylinder_targetCollar_zero]
      exact congrArg (Quot.mk _) ((hφ₁ 1 q).trans (congrArg j (hd.sourceSink_one q)))
  · intro q
    rw [cylinder_sourceCollar_zero]
    refine congrArg (Quot.mk _) ?_
    rcases h.1.exists_eq q with ⟨p, rfl⟩ | ⟨p', rfl⟩
    · rw [hφ₁, hd.sourceSink_zero]
      exact (hsrc _ (hz hεs)).1 p
    · rw [hφ₂, ← cylinder_sourceCollar_zero]
      exact (hsrc _ (hz hεs)).2 p'
  · intro q
    rw [cylinder_targetCollar_zero]
    refine congrArg (Quot.mk _) ?_
    rw [hφ₂, ← cylinder_targetCollar_zero]
    exact (htgt _ (hz hεt)).2 q
  · exact fun q => congrArg (Quot.mk _)
      ((congrArg j (hd.sourcePush_targetCollar q)).trans ((htgt _ (hz hεt)).1 q))
  · intro p hp
    have hk := hd.isLocalDiffeomorphAt_sourcePush hp
    obtain ⟨hj, hjo⟩ := h.2.2.1.2.2.2.1 _ (notMem_image_zero_of_isInteriorPoint
      W.isLocalDiffeomorph_outCollar ((hk.isInteriorPoint_iff (by simp)).1 hp))
    exact ⟨IsLocalDiffeomorphAt.comp _ _ hk hj, hjo.comp (hd.preservesAt_sourcePush hp)
      (hj.mdifferentiableAt (by simp)) (hk.mdifferentiableAt (by simp))⟩

end Whiskering

end ShortProofs.TuraevViroExtended
