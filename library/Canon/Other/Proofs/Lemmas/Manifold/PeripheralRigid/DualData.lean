import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.ClosedComponents
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.FrameTree
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.PathIsoOps
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SlabShift
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.StepData
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.DualSurface
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.SideLabels

/-!
# The surface dual to a wall of the second manifold

Along a peripheral path structure a π₁-injective wall with free fundamental groups in the second
manifold gives a π₁-injective surface in the first, each component of which meets the boundary,
labelled by the tree of the wall; after sliding the wall along its slab the boundary correspondence
carries trace to trace and labels to labels.

## Main results

* `Canon.CutFrame.exists_dualData`
* `Canon.CutFrame.exists_notMem_slab`
-/

noncomputable section

open Set Filter Metric Topology
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)

namespace Canon

universe u

/-- A subgroup that embeds in a free group is free. -/
private theorem isFreeGroup_of_injective {G H : Type u} [Group G] [Group H] [IsFreeGroup H]
    {f : G →* H} (hf : Function.Injective f) : IsFreeGroup G :=
  IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hf).symm

/-- A trivial class in front renames the first end. -/
private theorem refl_cast_symm_trans {X : Type*} [TopologicalSpace X] {z x y : X} (h : z = x)
    (q : Quotient x y) : ((Quotient.refl x).cast rfl h).symm.trans q = q.cast h rfl := by
  subst h
  rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.cast_rfl_rfl,
    ← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]

/-- A trivial class behind renames the last end. -/
private theorem trans_refl_cast {X : Type*} [TopologicalSpace X] {z x : X} (h : z = x)
    (q : Quotient x x) : (q.trans ((Quotient.refl x).cast rfl h)).cast h rfl = q.cast h h := by
  subst h
  simp

variable {M M' : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [T2Space M'] {A A' : Type*} [TopologicalSpace A] [TopologicalSpace A'] {S' : Set M'}

omit [T2Space M'] in
/-- Near each boundary point some boundary point lies off the slab of half width five halves. -/
theorem CutFrame.exists_notMem_slab (D : CutFrame S') {i' : C(A', M')}
    (hrange' : range i' = manifoldBoundary 3 M') (b : A ≃ₜ A') (a : A) :
    ∃ a₀, i' (b a₀) ∉ D.slab '' {p | |(p.2 : ℝ)| ≤ 5 / 2} := by
  by_cases h : i' (b a) ∈ D.slab '' {p | |(p.2 : ℝ)| ≤ 5 / 2}
  · obtain ⟨⟨s, t⟩, -, hst⟩ := h
    have hs : (s : M') ∈ manifoldBoundary 3 M' :=
      (D.slab_mem_boundary (s, t)).1 (hst ▸ hrange' ▸ mem_range_self (b a))
    obtain ⟨a', ha'⟩ := hrange'.ge ((D.slab_mem_boundary (s, ⟨11 / 4, by norm_num⟩)).2 hs)
    refine ⟨b.symm a', ?_⟩
    rintro ⟨q, hq, hqe⟩
    rw [b.apply_symm_apply, ha'] at hqe
    obtain rfl := D.isOpenEmbedding.injective hqe
    norm_num at hq
  · exact ⟨a, h⟩

omit [IsManifold (𝓡∂ 3) ∞ M] [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M']
  [ChartedSpace (EuclideanHalfSpace 3) M'] in
/-- Labels by the tree read from a base point are labels read from the same point with another
name. -/
private theorem rebase (C : TwoSidedCut M') {i : C(A, M)} {i' : C(A', M')} (b₂ : A ≃ₜ A') (a₀ : A)
    {S : Set M} {x x' : M'} (h : x' = x) {ψ : FundamentalGroup M (i a₀) → FundamentalGroup M' x}
    {ψ' : FundamentalGroup M (i a₀) → FundamentalGroup M' x'}
    (hψ : ∀ g, (ψ' g).toPath = (ψ g).toPath.cast h h)
    {P : ∀ a, Quotient (i a₀) (i a) → Quotient x (i' (b₂ a))}
    {P' : ∀ a, Quotient (i a₀) (i a) → Quotient x' (i' (b₂ a))}
    (hP : ∀ a p, P' a p = (P a p).cast h rfl)
    (hex : ∃ (Lc : Labelling (fun g (v : Piece x C.surfaceᶜ) => ψ g • v) Sᶜ)
        (Ls : Labelling (fun g (e : Piece x C.surfaceᶜ × Piece x C.surfaceᶜ) => ψ g • e) S),
      Lc.HasSides Ls ∧
      (∀ x' hx p, (C.graph x).Adj (Ls.toFun x' hx p).1 (Ls.toFun x' hx p).2) ∧
      (∀ a (ha : i a ∈ S) (ha' : i' (b₂ a) ∈ C.surface) (p : Quotient (i a₀) (i a)),
        Ls.toFun (i a) ha p = (C.endsLabelling x).toFun (i' (b₂ a)) ha' (P a p)) ∧
      ∀ a (ha : i a ∈ Sᶜ) (ha' : i' (b₂ a) ∈ C.surfaceᶜ) (p : Quotient (i a₀) (i a)),
        Lc.toFun (i a) ha p = Piece.of ha' (P a p)) :
    ∃ (Lc : Labelling (fun g (v : Piece x' C.surfaceᶜ) => ψ' g • v) Sᶜ)
      (Ls : Labelling (fun g (e : Piece x' C.surfaceᶜ × Piece x' C.surfaceᶜ) => ψ' g • e) S),
      Lc.HasSides Ls ∧
      (∀ z hz p, (C.graph x').Adj (Ls.toFun z hz p).1 (Ls.toFun z hz p).2) ∧
      (∀ a (ha : i a ∈ S) (ha' : i' (b₂ a) ∈ C.surface) (p : Quotient (i a₀) (i a)),
        Ls.toFun (i a) ha p = (C.endsLabelling x').toFun (i' (b₂ a)) ha' (P' a p)) ∧
      ∀ a (ha : i a ∈ Sᶜ) (ha' : i' (b₂ a) ∈ C.surfaceᶜ) (p : Quotient (i a₀) (i a)),
        Lc.toFun (i a) ha p = Piece.of ha' (P' a p) := by
  subst h
  obtain rfl : ψ' = ψ := funext fun g => (hψ g).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)
  obtain rfl : P' = P := funext fun a => funext fun p =>
    (hP a p).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)
  exact hex

/-- A boundary correspondence, smooth near the boundary, and a π₁-injective wall with free groups
in the second manifold give a π₁-injective surface in the first, every component of which meets
the boundary, with labels by the tree of the wall that have sides, and a boundary homeomorphism
`b₂`, the given one followed by a slide along the slab, with its correspondence of classes, the
given one followed by the slide, under which the trace goes to that of the wall and labels to
labels. -/
theorem CutFrame.exists_dualData [CompactSpace M] [T2Space M] [PathConnectedSpace M]
    [CompactSpace M'] [PathConnectedSpace M'] (D : CutFrame S') (hS' : IsCompact S')
    (hinj' : IsPi1Injective S') (hfree : ∀ y : S', IsFreeGroup (FundamentalGroup S' y))
    (hirr : ∀ S : Set M, IsSmoothTwoSidedSurface S → ∀ x ∈ S,
      Nonempty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        BoundsBall (connectedComponentIn S x))
    {i : C(A, M)} (hi : IsEmbedding i) (hrange : range i = manifoldBoundary 3 M) {i' : C(A', M')}
    (hi' : IsEmbedding i') (hrange' : range i' = manifoldBoundary 3 M') (b : A ≃ₜ A')
    {bM : M → M'} {O : Set M} (hbdO : manifoldBoundary 3 M ⊆ O)
    (hbs : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ bM O) (hbM : ∀ a, bM (i a) = i' (b a))
    (Θ : BoundaryPathIso i i' (b : C(A, A'))) (a₀ : A)
    (hfar : i' (b a₀) ∉ D.slab '' {p | |(p.2 : ℝ)| ≤ 5 / 2}) :
    let C := D.twoSidedCut hS'
    ∃ (G : M' ≃ₜ M') (b₂ : A ≃ₜ A') (Θ₂ : BoundaryPathIso i i' (b₂ : C(A, A'))) (S : Set M)
      (Lc : Labelling (fun g (v : Piece (i' (b₂ a₀)) C.surfaceᶜ) => Θ₂.groupEquiv a₀ g • v) Sᶜ)
      (Ls : Labelling (fun g (e : Piece (i' (b₂ a₀)) C.surfaceᶜ × Piece (i' (b₂ a₀)) C.surfaceᶜ) =>
        Θ₂.groupEquiv a₀ g • e) S),
      (∀ a, G (i' (b a)) = i' (b₂ a)) ∧
      (∀ x y γ (hx : G (i' (b x)) = i' (b₂ x)) (hy : G (i' (b y)) = i' (b₂ y)),
        Θ₂.toEquiv x y γ = quotientHomeomorphEquiv G hx hy (Θ.toEquiv x y γ)) ∧
      IsSmoothTwoSidedSurface S ∧ IsPi1Injective S ∧
      (∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 M).Nonempty) ∧
      (∀ a, i a ∈ S ↔ i' (b₂ a) ∈ S') ∧
      Lc.HasSides Ls ∧
      (∀ x hx p, (C.graph (i' (b₂ a₀))).Adj (Ls.toFun x hx p).1 (Ls.toFun x hx p).2) ∧
      (∀ a (ha : i a ∈ S) (ha' : i' (b₂ a) ∈ C.surface) (p : Quotient (i a₀) (i a)),
        Ls.toFun (i a) ha p =
          (C.endsLabelling _).toFun (i' (b₂ a)) ha' (Θ₂.toEquiv a₀ a p)) ∧
      ∀ a (ha : i a ∈ Sᶜ) (ha' : i' (b₂ a) ∈ C.surfaceᶜ) (p : Quotient (i a₀) (i a)),
        Lc.toFun (i a) ha p = Piece.of ha' (Θ₂.toEquiv a₀ a p) := by
  intro C
  classical
  set x₀' := i' (b a₀)
  have : LocallyPathConnectedSpace M' := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have hloc := exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) (M := M')
  obtain ⟨La', Lb', L₀', hLa', hLb', hab', hends, hL₀'⟩ := D.exists_sideLabels hS' x₀' hloc
  obtain ⟨U, σ, δ, hU, hσ, hσI, hδ, hδ1, hK, hcross, hUmem, hσb, La, Lb, L₀, hab, hLa, hLb, hlab,
      hlab₀⟩ :=
    exists_traceData D hS' hi hrange hi' hrange' b hbdO hbs hbM Θ a₀ La' Lb' L₀' hLa' hLb'
      (P := fun u v => (C.graph x₀').Adj u v ∧ C.IsPositive u v) hab'
  let : MulAction (FundamentalGroup M (i a₀)) (Piece x₀' C.surfaceᶜ) :=
    MulAction.compHom _ (Θ.groupEquiv a₀).toMonoidHom
  obtain ⟨s, hs, S, hS, htr, hinj, hns, Lc, Ls, hadj, hedge, hvert, hout, hhalves⟩ :=
    exists_dualSurface (M := M) (x₀ := i a₀) hirr (C.isTree_graph hloc)
      (fun g => C.preservesAdj (Θ.groupEquiv a₀ g)) (pos := C.IsPositive)
      (fun g u v => C.isPositive_smul_iff (Θ.groupEquiv a₀ g) u v)
      (fun u v h => C.isPositive_iff_not hloc h) hU hσ hσI hδ hK hcross La Lb hab L₀ hLa hLb
  -- the stabilisers of edges are free
  have hstab : ∀ x hx p,
      IsFreeGroup (MulAction.stabilizer (FundamentalGroup M (i a₀)) (Ls.toFun x hx p)) := by
    intro x hx p
    obtain ⟨y, hy, q, hq⟩ := C.exists_ends_eq_of_adj (hadj x hx p)
    induction q using Path.Homotopic.Quotient.ind with | mk γ => ?_
    have hinjγ : Function.Injective
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.toMonoidHom.comp
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(C.surface, M'))
          (⟨y, hy⟩ : C.surface))) :=
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.injective.comp (hinj' ⟨y, hy⟩)
    have : IsFreeGroup (FundamentalGroup C.surface ⟨y, hy⟩) := hfree ⟨y, hy⟩
    have : IsFreeGroup (CharacterVariety.pi1Image C.surface ⟨y, hy⟩ γ) :=
      IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hinjγ)
    have hmem : ∀ g : MulAction.stabilizer (FundamentalGroup M (i a₀)) (Ls.toFun x hx p),
        Θ.groupEquiv a₀ g.1 ∈ CharacterVariety.pi1Image C.surface ⟨y, hy⟩ γ := fun g => by
      have hg : Θ.groupEquiv a₀ g.1 • Ls.toFun x hx p = Ls.toFun x hx p := g.2
      refine (C.mem_pi1Image_of_smul_ends hloc _ hy γ).1 ?_
      rcases Sym2.eq_iff.1 hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext (show _ • _ = _ by rw [h1]; exact congrArg Prod.fst hg)
          (show _ • _ = _ by rw [h2]; exact congrArg Prod.snd hg)
      · exact Prod.ext (show _ • _ = _ by rw [h1]; exact congrArg Prod.snd hg)
          (show _ • _ = _ by rw [h2]; exact congrArg Prod.fst hg)
    exact isFreeGroup_of_injective
      (f := (((Θ.groupEquiv a₀).toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ hmem))
      fun g g' h => Subtype.ext ((Θ.groupEquiv a₀).injective (congrArg Subtype.val h))
  have hmeet : ∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 M).Nonempty :=
    fun x hx => inter_manifoldBoundary_nonempty_of_isFreeGroup_stabilizer hS hinj Ls hstab hns hx
  have hsides : Lc.HasSides Ls := hS.hasSides_of_halvesMatch fun x hx O A B hO hxO =>
    hhalves x hx (hmeet x hx) O A B hO hxO
  -- the slide of the level of the trace onto the wall
  have hr : |3 * s| ≤ 3 / 2 := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 3 by norm_num)]
    linarith
  obtain ⟨G, F, hFfix, hFslab, hlevel, hGbd⟩ := D.exists_shift hS' hr
  let e := hi'.toHomeomorph
  have hGr : ∀ y : M', y ∈ range i' ↔ G y ∈ range i' := fun y => by
    rw [hrange']; exact (hGbd y).symm
  let b₂ : A ≃ₜ A' := b.trans ((e.trans (G.subtype hGr)).trans e.symm)
  have hb₂ : ∀ a, G (i' (b a)) = i' (b₂ a) := fun a => by
    show _ = i' (e.symm (G.subtype hGr (e (b a))))
    exact (congrArg Subtype.val (e.apply_symm_apply (G.subtype hGr (e (b a))))).symm
  let F' : ContinuousMap.Homotopy (i'.comp (b : C(A, A'))) (i'.comp (b₂ : C(A, A'))) :=
    { toFun := fun q => F (q.1, i' (b q.2))
      continuous_toFun := F.continuous.comp
        (continuous_fst.prodMk ((i'.continuous.comp b.continuous).comp continuous_snd))
      map_zero_left := fun a => F.apply_zero _
      map_one_left := fun a => (F.apply_one _).trans (hb₂ a) }
  obtain ⟨Θ₂, hΘ₂' ⟩ := Θ.exists_along_homotopy F'
  let τ : ∀ a, Quotient (i' (b a)) (i' (b₂ a)) := fun a => .mk (F'.evalAt a)
  have hΘ₂ : ∀ x y (γ : Quotient (i x) (i y)),
      Θ₂.toEquiv x y γ = (τ x).symm.trans ((Θ.toEquiv x y γ).trans (τ y)) := hΘ₂'
  have hconst : ∀ a, i' (b a) ∉ D.slab '' {p | |(p.2 : ℝ)| ≤ 5 / 2} →
      ∃ h : i' (b₂ a) = i' (b a), τ a = (Quotient.refl _).cast rfl h := fun a ha => by
    have h : i' (b₂ a) = i' (b a) := (hb₂ a).symm.trans ((F.apply_one _).symm.trans (hFfix _ ha 1))
    refine ⟨h, ?_⟩
    show Path.Homotopic.Quotient.mk (F'.evalAt a) = _
    rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hFfix _ ha t))
  have hlev : ∀ a, i' (b a) ∈ range D.slab → i' (b₂ a) ∈ range D.slab := fun a ha => by
    exact ((F.apply_one _).trans (hb₂ a)) ▸ hFslab _ ha 1
  -- a label constant in the slab, along the slide
  have hmove : ∀ (L : Labelling
    (fun (g : FundamentalGroup M' x₀') (v : Piece x₀' C.surfaceᶜ) => g • v)
      (range D.slab)) a (ha : i' (b a) ∈ range D.slab) (q : Quotient x₀' (i' (b a))),
      L.toFun _ (hlev a ha) (q.trans (τ a)) = L.toFun _ ha q := fun L a ha q => by
    exact L.map_path _ _ ha (hlev a ha) q _ fun t => hFslab _ ha t
  -- the trace
  have hσs : ∀ a, i' (b a) ∈ range D.slab → (σ (i a) = s ↔ D.level (i' (b₂ a)) = 0) ∧
      (σ (i a) < s ↔ D.level (i' (b₂ a)) < 0) ∧ (s < σ (i a) ↔ 0 < D.level (i' (b₂ a))) :=
    fun a ha => by
      obtain ⟨h1, h2, h3⟩ := hlevel _ ha
      rw [← hb₂, h1, h2, h3, hσb]
      refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h <;> linarith
  have hmemS : ∀ a, i a ∈ S ↔ i' (b₂ a) ∈ S' := fun a => by
    have hT : i a ∈ manifoldBoundary 3 M := hrange ▸ mem_range_self a
    constructor
    · intro h
      obtain ⟨⟨haU, -⟩, has⟩ := htr.le ⟨h, hT⟩
      by_contra hS2
      have hne : D.level (i' (b₂ a)) ≠ 0 := by
        intro h0
        obtain ⟨⟨z, t⟩, hz⟩ := hlev a ((hUmem a).1 haU)
        rw [← hz, D.level_slab] at h0
        rw [show t = (⟨0, by norm_num⟩ : Ioo (-3 : ℝ) 3) from Subtype.ext h0, D.slab_zero] at hz
        exact hS2 (hz ▸ z.2)
      exact hne ((hσs a ((hUmem a).1 haU)).1.1 has)
    · intro h
      have hz : D.slab (⟨_, h⟩, ⟨0, by norm_num⟩) = i' (b₂ a) := D.slab_zero ⟨_, h⟩
      have ha : i' (b a) ∈ range D.slab := by
        by_contra hno
        obtain ⟨he, -⟩ := hconst a fun ⟨p, _, hp⟩ => hno ⟨p, hp⟩
        exact hno (he ▸ ⟨_, hz⟩)
      refine (htr.ge ⟨⟨(hUmem a).2 ha, hT⟩, (hσs a ha).1.2 ?_⟩).1
      rw [← hz, D.level_slab]
  obtain ⟨hbase, hτ₀⟩ := hconst a₀ hfar
  -- a class from the base point, with either name
  have hfrom : ∀ a (p : Quotient (i a₀) (i a)), Θ₂.toEquiv a₀ a p =
      ((Θ.toEquiv a₀ a p).trans (τ a)).cast hbase rfl := fun a p => by
    rw [hΘ₂, hτ₀]
    exact refl_cast_symm_trans hbase _
  have hloop : ∀ g, (Θ₂.groupEquiv a₀ g).toPath = (Θ.groupEquiv a₀ g).toPath.cast hbase hbase :=
    fun g => by
      show Θ₂.toEquiv a₀ a₀ g.toPath = (Θ.toEquiv a₀ a₀ g.toPath).cast hbase hbase
      rw [hfrom, hτ₀]
      exact trans_refl_cast hbase _
  have hLs₀ : ∀ a (ha : i a ∈ S) (ha' : i' (b₂ a) ∈ C.surface) (p : Quotient (i a₀) (i a)),
      Ls.toFun (i a) ha p = (C.endsLabelling x₀').toFun (i' (b₂ a)) ha'
        ((Θ.toEquiv a₀ a p).trans (τ a)) := fun a ha ha' p => by
    have hT : i a ∈ manifoldBoundary 3 M := hrange ▸ mem_range_self a
    obtain ⟨⟨haU, -⟩, -⟩ := htr.le ⟨ha, hT⟩
    have hb := (hUmem a).1 haU
    rw [hedge (i a) ha hT haU p, (hlab a haU hb p).1, (hlab a haU hb p).2,
      ← hmove La' a hb, ← hmove Lb' a hb]
    exact (hends _ (hlev a hb) ha' _).symm
  have hLc₀ : ∀ a (ha : i a ∈ Sᶜ) (ha' : i' (b₂ a) ∈ C.surfaceᶜ) (p : Quotient (i a₀) (i a)),
      Lc.toFun (i a) ha p = Piece.of ha' ((Θ.toEquiv a₀ a p).trans (τ a)) := fun a ha ha' p => by
    have hT : i a ∈ manifoldBoundary 3 M := hrange ▸ mem_range_self a
    by_cases hb : i' (b a) ∈ range D.slab
    · have haU := (hUmem a).2 hb
      obtain ⟨h1, h2, h3⟩ := hσs a hb
      have hne : D.level (i' (b₂ a)) ≠ 0 := fun h0 => ha (htr.ge ⟨⟨haU, hT⟩, h1.2 h0⟩).1
      have hb₀ : i' (b₂ a) ∈ manifoldBoundary 3 M' \ {y ∈ range D.slab | D.level y = 0} :=
        ⟨hrange' ▸ mem_range_self _, fun h => hne h.2⟩
      rcases hne.lt_or_gt with hneg | hpos
      · rw [(hvert (i a) ha hT haU p).1 (h2.2 hneg), (hlab a haU hb p).1, ← hmove La' a hb,
          ← hLa' _ hb₀ (hlev a hb) hneg, hL₀' _ hb₀ ha']
        rfl
      · rw [(hvert (i a) ha hT haU p).2 (h3.2 hpos), (hlab a haU hb p).2, ← hmove Lb' a hb,
          ← hLb' _ hb₀ (hlev a hb) hpos, hL₀' _ hb₀ ha']
        rfl
    · have hnU : i a ∉ U := fun h => hb ((hUmem a).1 h)
      have hb₀ : i' (b a) ∈ manifoldBoundary 3 M' \ {y ∈ range D.slab | D.level y = 0} :=
        ⟨hrange' ▸ mem_range_self _, fun h => hb h.1⟩
      obtain ⟨he, hτ⟩ := hconst a fun ⟨q, _, hq⟩ => hb ⟨q, hq⟩
      have hbS : i' (b a) ∈ C.surfaceᶜ := he ▸ ha'
      rw [hout (i a) ha ⟨hT, fun h => hnU h.1⟩ (fun h => absurd h hnU) p,
        hlab₀ a ⟨hT, fun h => hnU h.1⟩ hb₀ p, hL₀' _ hb₀ hbS, hτ,
        ← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_cast]
      exact (Piece.of_trans hbS ha' _ _ fun _ => hbS).symm
  obtain ⟨Lc', Ls', hsides', hadj', hLs', hLc'⟩ :=
    rebase C b₂ a₀ hbase (ψ := Θ.groupEquiv a₀) hloop
      (P := fun a p => (Θ.toEquiv a₀ a p).trans (τ a)) hfrom
      ⟨Lc, Ls, hsides, hadj, hLs₀, hLc₀⟩
  refine ⟨G, b₂, Θ₂, S, Lc', Ls', hb₂, fun x y γ hx hy => ?_, hS, hinj, hmeet, hmemS, hsides',
    hadj', hLs', hLc'⟩
  rw [quotientHomeomorphEquiv_of_homotopy (Φ := Homeomorph.refl M') (Ψ := G) F
    (x' := i' (b x)) (y' := i' (b y)) rfl rfl hx hy, hΘ₂]
  congr 2
  generalize Θ.toEquiv x y γ = δ
  induction δ using Path.Homotopic.Quotient.ind with | mk d => ?_
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)

end Canon

end
