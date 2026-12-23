import Canon.Lemmas.StatementNotions.PLTopology.Decompositions

/-!
# Parts of gluing decompositions

A gluing decomposition of a compact piecewise-linear manifold `W` restricts to one of a part of `W`
whose preimages in all manifolds and seams of the decomposition are manifolds.  So are the preimages
of open and closed subsets.

## Main definitions

* `PLTopology.IsPiece a A`: the map `a` embeds a manifold of the same dimension, with image `A`.
* `PLTopology.IsAdapted s A`: the preimages of `A` in the manifolds and seams of the gluing
  decomposition `s` are manifolds.

## Main results

* `PLTopology.mem_boundary_of_injective`: boundary points in an embedded manifold of the same
  dimension are boundary points of it.
* `PLTopology.exists_gluing_restrict`, `PLTopology.exists_gluingSequence_restrict`: the restriction
  of a gluing and of a sequence of gluings to a part.
* `PLTopology.exists_isDecomposition_restrict`: the restriction of a gluing decomposition.
* `PLTopology.isAdapted_of_isClopen`: open and closed subsets are adapted.
-/

open Set Filter Topology PLBlob
open scoped Manifold

noncomputable section

namespace PLTopology

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ W] {k : ℕ}

/-- Boundary points of a manifold in an embedded manifold of the same dimension are boundary points
of the latter. -/
theorem mem_boundary_of_injective {L X : Manifold (k + 1)} {i : L → X} (hc : Continuous i)
    (hi : Function.Injective i) {l : L} (h : i l ∈ TopManifold.boundary (k + 1) X) :
    l ∈ TopManifold.boundary (k + 1) L := by
  obtain ⟨B, hBL, hB, ⟨e⟩⟩ := L.isLocallyCube l.1 l.2
  have hlB : l.1 ∈ B := mem_of_mem_nhdsWithin l.2 hB
  have hab : ∀ i, (0 : Fin (k + 1) → ℝ) i < (1 : Fin (k + 1) → ℝ) i := fun _ => zero_lt_one
  rw [← mem_boundarySet_iff, mem_boundarySet_iff_of_germ hBL subset_rfl e.toHomeomorph ⟨l, hlB⟩ hB
    self_mem_nhdsWithin, mem_boundarySet_Icc_iff hab (e.toHomeomorph ⟨l, hlB⟩).2]
  classical
  by_contra! hne
  obtain ⟨Φ, hΦ, h0⟩ := h
  let ψ : cube (k + 1) → X := fun z => i (inclusion hBL (e.symm z))
  have hψ : Continuous ψ := hc.comp ((continuous_inclusion hBL).comp e.symm.isPL.continuous)
  have hψi : Function.Injective ψ :=
    hi.comp ((inclusion_injective hBL).comp e.symm.toHomeomorph.injective)
  obtain ⟨G, hG, hGψ⟩ := isOpen_induced_iff.1 (Φ.open_source.preimage hψ)
  have hU : IsOpen (interior (cube (k + 1)) ∩ G) := isOpen_interior.inter hG
  have hUψ : ∀ z (hz : z ∈ interior (cube (k + 1)) ∩ G), ψ ⟨z, interior_subset hz.1⟩ ∈ Φ.source :=
    fun z hz => (Set.ext_iff.1 hGψ ⟨z, interior_subset hz.1⟩).1 hz.2
  let F : (Fin (k + 1) → ℝ) → EuclideanSpace ℝ (Fin (k + 1)) := fun z =>
    if hz : z ∈ cube (k + 1) then (Φ (ψ ⟨z, hz⟩)).1 else 0
  have hF : ∀ z (hz : z ∈ cube (k + 1)), F z = (Φ (ψ ⟨z, hz⟩)).1 := fun z hz => dif_pos hz
  have hFc : ContinuousOn F (interior (cube (k + 1)) ∩ G) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun z : ↥(interior (cube (k + 1)) ∩ G) =>
        (Φ (ψ ⟨z.1, interior_subset z.2.1⟩)).1 :=
      continuous_subtype_val.comp (Φ.continuousOn.comp_continuous
        (hψ.comp (continuous_subtype_val.subtype_mk _)) fun z => hUψ z.1 z.2)
    exact h1.congr fun z => (hF z.1 (interior_subset z.2.1)).symm
  have hFi : InjOn F (interior (cube (k + 1)) ∩ G) := fun z hz w hw hzw => by
    rw [hF z (interior_subset hz.1), hF w (interior_subset hw.1)] at hzw
    exact congrArg Subtype.val (hψi (Φ.injOn (hUψ z hz) (hUψ w hw) (Subtype.ext hzw)))
  have hO := Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp) hU hFc hFi
  let p : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hp : Function.Surjective p := fun c => ⟨EuclideanSpace.single 0 c, by simp [p]⟩
  have hsub : p '' (F '' (interior (cube (k + 1)) ∩ G)) ⊆ interior (Ici 0) :=
    interior_maximal (by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [hF z (interior_subset hz.1)]
      exact (Φ (ψ ⟨z, _⟩)).2) (p.isOpenMap hp _ hO)
  have hl : (e ⟨l, hlB⟩ : Fin (k + 1) → ℝ) ∈ interior (cube (k + 1)) ∩ G := by
    refine ⟨?_, (Set.ext_iff.1 hGψ (e ⟨l, hlB⟩)).2 ?_⟩
    · rw [interior_Icc_pi]
      exact fun j => ⟨lt_of_le_of_ne ((e ⟨l, hlB⟩).2.1 j) (hne j).1.symm,
        lt_of_le_of_ne ((e ⟨l, hlB⟩).2.2 j) (hne j).2⟩
    · simpa [ψ] using hΦ
  have := hsub ⟨_, ⟨_, hl, rfl⟩, rfl⟩
  rw [interior_Ici, mem_Ioi, hF _ (e ⟨l, hlB⟩).2] at this
  refine this.ne' ?_
  simpa [ψ, p] using h0

/-- A piecewise-linear map with values in an embedded manifold is piecewise linear as a map to that
manifold. -/
theorem exists_lift {P : Set V} {L : Manifold k} {Q : Set W} {i : L → Q} (hi : IsPL i)
    (hinj : Function.Injective i) {f : P → Q} (hf : IsPL f) (h : ∀ x, f x ∈ range i) :
    ∃ g : P → L, IsPL g ∧ ∀ x, i (g x) = f x := by
  obtain ⟨e, he⟩ := exists_plHomeo_range hi hinj
  let f' : P → ↥(Subtype.val '' range i : Set W) := fun x => ⟨f x, mem_image_of_mem _ (h x)⟩
  exact ⟨e.symm ∘ f', e.symm.isPL.comp ((isPL_iff_val fun _ => rfl).1 hf), fun x =>
    Subtype.ext ((he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply (f' x))))⟩

/-- A map is piecewise linear if its composite with an embedding is. -/
theorem isPL_of_comp_injective {P : Set V} {L : Manifold k} {Q : Set W} {i : L → Q} (hi : IsPL i)
    (hinj : Function.Injective i) {g : P → L} (h : IsPL (i ∘ g)) : IsPL g := by
  obtain ⟨g', hg', hgg'⟩ := exists_lift hi hinj h fun x => mem_range_self (g x)
  exact (funext fun x => hinj (hgg' x) : g' = g) ▸ hg'

/-- The map `a` embeds a manifold in one of the same dimension, with image `A`. -/
structure IsPiece {L X : Manifold k} (a : L → X) (A : Set X) : Prop where
  isPL : IsPL a
  injective : Function.Injective a
  range_eq : range a = A

/-- The **restriction of a gluing** to a part of the target. -/
theorem exists_gluing_restrict {X Y : Manifold (k + 1)} (g : Gluing X Y)
    {L L' : Manifold (k + 1)} {N : Manifold k}
    {a : L → Y} {a' : L' → X} {n : N → g.seam} {A : Set Y} (ha : IsPiece a A)
    (ha' : IsPiece a' (g.proj ⁻¹' A)) (hn : IsPiece n {p | g.proj (X.incl (g.fst p)) ∈ A}) :
    ∃ g' : Gluing L' L, ∀ x, a (g'.proj x) = g.proj (a' x) := by
  obtain ⟨ha, hai, rfl⟩ := ha
  obtain ⟨ha', hai', hA⟩ := ha'
  obtain ⟨hn, hni, hN⟩ := hn
  have hglue : ∀ p, g.proj (X.incl (g.fst p)) = g.proj (X.incl (g.snd p)) := fun p =>
    (g.proj_eq_iff _ _).2 (.inr ⟨p, .inl ⟨rfl, rfl⟩⟩)
  have hrange : ∀ b : X.boundary, g.proj (X.incl b) ∈ range a → X.incl b ∈ range (a' ∘ L'.incl) :=
    fun b hb => by
    obtain ⟨x, hx⟩ : X.incl b ∈ range a' := hA ▸ hb
    obtain ⟨c, rfl⟩ := Manifold.mem_range_incl_iff.2 (mem_boundary_of_injective ha'.continuous hai'
      (hx ▸ Manifold.mem_range_incl_iff.1 (mem_range_self b)))
    exact ⟨c, hx⟩
  have hnp : ∀ p, g.proj (X.incl (g.fst (n p))) ∈ range a := fun p => hN.subset (mem_range_self p)
  have hinj : Function.Injective (a' ∘ L'.incl) := hai'.comp L'.incl_injective
  obtain ⟨u, hu, hua⟩ := exists_lift ha hai (g.isPL_proj.comp ha') fun x =>
    hA.subset (mem_range_self x)
  obtain ⟨f, hf, hfa⟩ := exists_lift (ha'.comp L'.isPL_incl) hinj
    (X.isPL_incl.comp (g.isPL_fst.comp hn)) fun p => hrange _ (hnp p)
  obtain ⟨s, hs, hsa⟩ := exists_lift (ha'.comp L'.isPL_incl) hinj
    (X.isPL_incl.comp (g.isPL_snd.comp hn)) fun p => hrange _ (hglue (n p) ▸ hnp p)
  refine ⟨{ seam := N
            fst := f
            snd := s
            isPL_fst := hf
            isPL_snd := hs
            fst_injective := fun p q hpq => hni (g.fst_injective (X.incl_injective
              ((hfa p).symm.trans ((congrArg _ hpq).trans (hfa q)))))
            snd_injective := fun p q hpq => hni (g.snd_injective (X.incl_injective
              ((hsa p).symm.trans ((congrArg _ hpq).trans (hsa q)))))
            disjoint_range := disjoint_left.2 ?_
            proj := u
            isPL_proj := hu
            proj_surjective := fun y => ?_
            proj_eq_iff := fun x y => ?_ }, hua⟩
  · rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact disjoint_left.1 g.disjoint_range (mem_range_self (n p)) ⟨n q, X.incl_injective
      ((hsa q).symm.trans ((congrArg _ hq).trans (hfa p)))⟩
  · obtain ⟨x, hx⟩ := g.proj_surjective (a y)
    obtain ⟨x', rfl⟩ : x ∈ range a' := hA ▸ ⟨y, hx.symm⟩
    exact ⟨x', hai ((hua x').trans hx)⟩
  · rw [← hai.eq_iff, hua, hua]
    refine (g.proj_eq_iff _ _).trans (or_congr hai'.eq_iff ⟨?_, ?_⟩)
    · rintro ⟨p, h⟩
      obtain ⟨q, rfl⟩ : p ∈ range n := by
        rw [hN]
        rcases h with ⟨hx, -⟩ | ⟨-, hy⟩
        · exact ⟨u x, (hua x).trans (congrArg _ hx)⟩
        · exact ⟨u y, (hua y).trans (congrArg _ hy)⟩
      refine ⟨q, h.imp (fun h => ⟨hai' (h.1.trans (hfa q).symm), hai' (h.2.trans (hsa q).symm)⟩)
        fun h => ⟨hai' (h.1.trans (hsa q).symm), hai' (h.2.trans (hfa q).symm)⟩⟩
    · rintro ⟨q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      exacts [⟨n q, .inl ⟨hfa q, hsa q⟩⟩, ⟨n q, .inr ⟨hsa q, hfa q⟩⟩]

/-- The preimages of the subset `A` of the target in the manifolds and seams of a gluing
decomposition are compact manifolds. -/
def IsAdapted : ∀ {k : ℕ} {M W : Manifold k}, GluingSequence M W → Set W → Prop
  | k, M, _, .homeo e, A => ∃ (L : Manifold k) (a : L → M), IsPiece a (e ⁻¹' A)
  | _, _, _, @GluingSequence.glue k X _ _ g h, A => IsAdapted h A ∧
      (∃ (L : Manifold (k + 1)) (a : L → X), IsPiece a (g.proj ⁻¹' (h.proj ⁻¹' A))) ∧
        ∃ (N : Manifold k) (n : N → g.seam),
          IsPiece n {p | h.proj (g.proj (X.incl (g.fst p))) ∈ A}

/-- The **restriction of a gluing decomposition** to a part of the target. -/
theorem exists_gluingSequence_restrict {M W : Manifold k} (s : GluingSequence M W) {A : Set W}
    (hA : IsAdapted s A) {L : Manifold k} {a : L → W} (ha : IsPiece a A) :
    ∃ (L' : Manifold k) (a' : L' → M) (s' : GluingSequence L' L), IsPiece a' (s.proj ⁻¹' A) ∧
      ∀ x, a (s'.proj x) = s.proj (a' x) := by
  induction s with
  | homeo e =>
    refine ⟨L, e.symm ∘ a, .homeo (.refl _), ⟨e.symm.isPL.comp ha.isPL,
      (EquivLike.injective e.symm).comp ha.injective, ?_⟩, fun x => (e.apply_symm_apply (a x)).symm⟩
    rw [range_comp, ha.range_eq]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      show e (e.symm y) ∈ A
      rwa [e.apply_symm_apply]
    · exact fun hx => ⟨e x, hx, e.symm_apply_apply x⟩
  | glue g h ih =>
    obtain ⟨hA, ⟨L', a', ha'⟩, N, n, hn⟩ := hA
    obtain ⟨L₁, a₁, h', ha₁, hh'⟩ := ih hA ha
    obtain ⟨g', hg'⟩ := exists_gluing_restrict g ha₁ ha' hn
    exact ⟨L', a', .glue g' h', ha', fun x => (hh' _).trans (congrArg h.proj (hg' x))⟩

/-- A piecewise-linear function after a piecewise-linear map. -/
theorem isPLMap_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {P : Set V} {Q : Set W} {h : Q → ℝ} (hh : PL.IsPLMap 𝓘(ℝ, ℝ) h) {f : P → Q}
    (hf : IsPL f) : PL.IsPLMap 𝓘(ℝ, ℝ) (h ∘ f) :=
  IsPL.comp (g := fun y => (⟨h y, mem_univ _⟩ : (univ : Set ℝ))) hh hf

/-- An open and closed subset of a compact manifold is a compact manifold. -/
theorem exists_isPiece_of_isClopen (X : Manifold k) {C : Set X} (hC : IsClopen C) :
    ∃ (L : Manifold k) (i : L → X), IsPiece i C := by
  have hsub : Subtype.val '' C ⊆ X.carrier := Subtype.coe_image_subset _ _
  refine ⟨⟨X.ambientDim, Subtype.val '' C, hC.isClosed.isCompact.image continuous_subtype_val,
    ?_⟩, inclusion hsub, isPL_inclusion hsub, inclusion_injective hsub, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine isLocallyCube_of_sameGerm (sameGerm_of_eventually (mem_image_of_mem _ hx) ?_)
      (X.isLocallyCube x x.2)
    filter_upwards [eventually_nhdsWithin_iff.1 (mem_nhds_subtype_iff_nhdsWithin.1
      (hC.isOpen.mem_nhds hx))] with z hz
    exact ⟨fun h => hz h, fun h => hsub h⟩
  · rw [range_inclusion]
    ext x
    simp

/-- Open and closed subsets are adapted to every gluing decomposition. -/
theorem isAdapted_of_isClopen {M W : Manifold k} (s : GluingSequence M W) {C : Set W}
    (hC : IsClopen C) : IsAdapted s C := by
  induction s with
  | homeo e => exact exists_isPiece_of_isClopen _ (hC.preimage e.isPL.continuous)
  | glue g h ih =>
    have hc := h.isPL_proj.continuous.comp g.isPL_proj.continuous
    exact ⟨ih hC, exists_isPiece_of_isClopen _ (hC.preimage hc), exists_isPiece_of_isClopen _
      (hC.preimage (hc.comp ((Manifold.isPL_incl _).continuous.comp g.isPL_fst.continuous)))⟩

/-- A compact manifold of dimension zero is discrete. -/
theorem discreteTopology_zero (X : Manifold 0) : DiscreteTopology X := by
  refine discreteTopology_iff_singleton_mem_nhds.2 fun x => ?_
  obtain ⟨B, hB, hx, ⟨e⟩⟩ := X.isLocallyCube x x.2
  refine mem_of_superset (preimage_coe_mem_nhds_subtype.2 hx) fun y hy => ?_
  have := (EquivLike.injective e) (a₁ := ⟨y, hy⟩) (a₂ := ⟨x, mem_of_mem_nhdsWithin x.2 hx⟩)
    (Subtype.ext (Subsingleton.elim _ _))
  exact Subtype.ext (Subtype.mk.inj this)

/-- The **restriction of a gluing decomposition** to a part `A` of the target: the preimages of `A`
form a gluing decomposition of `A`. -/
theorem exists_isDecomposition_restrict {ι : Type*} [Finite ι] {X : ι → Manifold k}
    {Z W : Manifold k}
    {i : ∀ a, X a → Z} (hi : IsDisjointUnion i) (s : GluingSequence Z W) {A : Set W}
    (hA : IsAdapted s A) {L : Manifold k} {l : L → W} (hl : IsPiece l A) :
    ∃ (Y : ι → Manifold k) (r : ∀ a, Y a → X a) (q : ∀ a, Y a → L),
      (∀ a, IsPiece (r a) {x | s.proj (i a x) ∈ A}) ∧ IsDecomposition q ∧
        ∀ a y, l (q a y) = s.proj (i a (r a y)) := by
  obtain ⟨L', l', s', hl', hs'⟩ := exists_gluingSequence_restrict s hA hl
  choose Y j hj using fun a => exists_isPiece_of_isClopen L'
    (IsClopen.preimage ⟨(isCompact_range (hi.isPL a).continuous).isClosed, hi.isOpen_range a⟩
      hl'.isPL.continuous)
  choose r hr hri using fun a => exists_lift (hi.isPL a) (hi.injective a)
    (hl'.isPL.comp (hj a).isPL) fun y => (hj a).range_eq.subset (mem_range_self y)
  refine ⟨Y, r, fun a => s'.proj ∘ j a, fun a => ⟨hr a, fun x y hxy => ?_, ?_⟩,
    ⟨L', j, s', ⟨fun a => (hj a).isPL, ?_⟩, fun _ _ => rfl⟩, fun a y => ?_⟩
  · exact (hj a).injective (hl'.injective ((hri a x).symm.trans ((congrArg (i a) hxy).trans
      (hri a y))))
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact hl'.range_eq.subset ⟨j a y, (hri a y).symm⟩
    · intro hx
      obtain ⟨z, hz⟩ := hl'.range_eq.superset hx
      obtain ⟨y, rfl⟩ := (hj a).range_eq.superset ⟨x, hz.symm⟩
      exact ⟨y, hi.injective a ((hri a y).trans hz)⟩
  · refine ⟨fun ⟨a, y⟩ ⟨b, y'⟩ h => ?_, fun z => ?_⟩
    · have e := hi.eq_of_apply_eq ((hri a y).trans ((congrArg l' h).trans (hri b y').symm))
      obtain rfl : a = b := congrArg Sigma.fst e
      exact congrArg (Sigma.mk a) ((hj a).injective h)
    · obtain ⟨a, x, hx⟩ := hi.exists_eq (l' z)
      obtain ⟨y, rfl⟩ := (hj a).range_eq.superset ⟨x, hx⟩
      exact ⟨⟨a, y⟩, rfl⟩
  · exact (hs' _).trans (congrArg s.proj (hri a y).symm)

end PLTopology
