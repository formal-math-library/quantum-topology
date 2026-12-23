import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Manifold
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Manifold.ThreeManifold.IBundle
import Mathlib.Topology.LocalAtTarget

/-!
# A manifold made of products with the interval

Let a 3-manifold be covered by finitely many compact products with the interval which meet in
whole fibres, up to turning them over, and meet the boundary in their ends. Then it is an interval
bundle over a surface: the surface of the middle points, each neighbourhood in which is carried by
the ends of its fibres into the boundary.

## Main results

* `Canon.isIntervalBundleOverSurface_of_pieces`
-/

noncomputable section

open Set Function Topology Bundle
open scoped unitInterval

namespace Canon

/-- The interval turned over, or left as it is. -/
private def turn (ε : Bool) (s : I) : I := cond ε (σ s) s

private theorem turn_turn (ε : Bool) (s : I) : turn ε (turn ε s) = s := by
  cases ε <;> simp [turn]

private theorem continuous_turn (ε : Bool) : Continuous (turn ε) := by
  cases ε
  exacts [continuous_id, unitInterval.continuous_symm]

private theorem turn_end (ε : Bool) (s : I) : (turn ε s = 0 ∨ turn ε s = 1) ↔ (s = 0 ∨ s = 1) := by
  cases ε
  · rfl
  · show (σ s = 0 ∨ σ s = 1) ↔ _
    rw [unitInterval.symm_eq_zero, unitInterval.symm_eq_one, or_comm]

/-- The middle of the interval. -/
private def middle : I := ⟨1 / 2, by norm_num, by norm_num⟩

private theorem turn_middle (ε : Bool) : turn ε middle = middle := by
  cases ε
  · rfl
  · exact Subtype.ext (by norm_num [turn, middle])

/-- A 3-manifold made of finitely many compact products with the interval that meet in whole
fibres and have exactly their ends in the boundary is an interval bundle over a surface. -/
theorem isIntervalBundleOverSurface_of_pieces {W : Type} [TopologicalSpace W]
    (hW : IsTopologicalManifoldWithBoundary 3 W) {ι : Type} [Finite ι] {B : ι → Type}
    [∀ i, TopologicalSpace (B i)] [∀ i, CompactSpace (B i)] (φ : ∀ i, C(B i × I, W))
    (hinj : ∀ i, Injective (φ i)) (hcover : ∀ x, ∃ i q, φ i q = x)
    (hmeet : ∀ i j b c s t, φ i (b, s) = φ j (c, t) →
      ∃ ε : Bool, ∀ u, φ i (b, u) = φ j (c, cond ε (σ u) u))
    (hbd : ∀ i q, φ i q ∈ manifoldBoundary 3 W ↔ q.2 = 0 ∨ q.2 = 1) :
    IsIntervalBundleOverSurface W := by
  classical
  have := hW.t2Space
  have := hW.secondCountable
  -- the middle set and the projection
  let mid : Set W := ⋃ i, range fun b => φ i (b, middle)
  let P : (Σ i, B i × I) → W := fun q => φ q.1 q.2
  have hPc : Continuous P := continuous_sigma fun i => (φ i).continuous
  have hPs : Surjective P := fun x => let ⟨i, q, h⟩ := hcover x; ⟨⟨i, q⟩, h⟩
  have hQ : IsQuotientMap P := hPc.isClosedMap.isQuotientMap hPc hPs
  have hsame : ∀ {i j b c s t}, φ i (b, s) = φ j (c, t) → φ i (b, middle) = φ j (c, middle) := by
    intro i j b c s t h
    obtain ⟨ε, hε⟩ := hmeet i j b c s t h
    rw [hε middle]
    exact congrArg (fun u => φ j (c, u)) (turn_middle ε)
  have hbase : ∀ {i b c s t}, φ i (b, s) = φ i (c, t) → b = c := fun h =>
    congrArg Prod.fst (hinj _ h)
  choose pi pq hp using hcover
  let p : W → mid := fun x =>
    ⟨φ (pi x) ((pq x).1, middle), mem_iUnion.2 ⟨pi x, (pq x).1, rfl⟩⟩
  have hpP : ∀ i b s, (p (φ i (b, s)) : W) = φ i (b, middle) := fun i b s => hsame (hp _)
  have hpc : Continuous p := hQ.continuous_iff.2 (continuous_sigma fun i => Continuous.subtype_mk
    (((φ i).continuous.comp (continuous_fst.prodMk continuous_const)).congr
      fun q => (hpP i q.1 q.2).symm) _)
  have key : ∀ b₀ : mid, ∃ e : Trivialization I p, b₀ ∈ e.baseSet ∧
      ∀ x ∈ e.source, x ∈ manifoldBoundary 3 W ↔ (e x).2 = 0 ∨ (e x).2 = 1 := by
    intro b₀
    obtain ⟨i₀, c₀, hc₀⟩ := mem_iUnion.1 b₀.2
    -- orientations of the fibre over the point
    have hor : ∀ i, ∃ ε : Bool, ∀ c, φ i (c, middle) = b₀ →
        ∀ u, φ i₀ (c₀, u) = φ i (c, turn ε u) := by
      intro i
      by_cases h : ∃ c, φ i (c, middle) = (b₀ : W)
      · obtain ⟨c, hc⟩ := h
        obtain ⟨ε, hε⟩ := hmeet i₀ i c₀ c _ _ (hc₀.trans hc.symm)
        exact ⟨ε, fun c' hc' => hbase (hc'.trans hc.symm) ▸ hε⟩
      · exact ⟨false, fun c hc => absurd ⟨c, hc⟩ h⟩
    choose ε hε using hor
    -- where the orientations agree
    let away : Set mid := {x | ∃ i, (∀ c, φ i (c, middle) ≠ b₀) ∧ ∃ c, φ i (c, middle) = x}
    let clash : Set mid := {x | ∃ i j c d, φ i (c, middle) = x ∧ φ j (d, middle) = x ∧
      φ i (c, turn (ε i) 0) = φ j (d, turn (ε j) 1)}
    have hrange : ∀ (i : ι) {C : Set (B i)}, IsClosed C →
        IsClosed {x : mid | ∃ c ∈ C, φ i (c, middle) = x} := fun i C hC =>
      ((hC.isCompact.image ((φ i).continuous.comp
        (continuous_id.prodMk continuous_const))).isClosed.preimage continuous_subtype_val)
    have haway : IsClosed away := by
      have : away = ⋃ i ∈ {i | ∀ c, φ i (c, middle) ≠ b₀},
          {x : mid | ∃ c ∈ (univ : Set (B i)), φ i (c, middle) = x} := by
        ext x; simp [away]
      rw [this]
      exact (Set.toFinite _).isClosed_biUnion fun i _ => hrange i isClosed_univ
    have hclash : IsClosed clash := by
      have : clash = ⋃ i, ⋃ j, (Subtype.val : mid → W) ⁻¹'
          ((fun q : B i × B j => φ i (q.1, middle)) ''
            {q | φ i (q.1, middle) = φ j (q.2, middle) ∧
              φ i (q.1, turn (ε i) 0) = φ j (q.2, turn (ε j) 1)}) := by
        ext x
        simp only [clash, mem_iUnion, mem_preimage, mem_image, mem_ofPred_eq, Prod.exists]
        exact ⟨fun ⟨i, j, c, d, h1, h2, h3⟩ => ⟨i, j, c, d, ⟨h1.trans h2.symm, h3⟩, h1⟩,
          fun ⟨i, j, c, d, ⟨h1, h3⟩, h2⟩ => ⟨i, j, c, d, h2, h1 ▸ h2, h3⟩⟩
      rw [this]
      refine isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
        ((IsClosed.isCompact ?_).image (by fun_prop)).isClosed.preimage continuous_subtype_val
      exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
        (isClosed_eq (by fun_prop) (by fun_prop))
    have hb₀ : b₀ ∉ away ∪ clash := by
      rintro (⟨i, hi, c, hc⟩ | ⟨i, j, c, d, hc, hd, h⟩)
      · exact hi c hc
      · rw [← hε i c hc 0, ← hε j d hd 1] at h
        exact zero_ne_one (congrArg Prod.snd (hinj _ h))
    let U : Set mid := (away ∪ clash)ᶜ
    have hU : IsOpen U := (haway.union hclash).isOpen_compl
    -- the height over the good set
    let h : W → I := fun x => turn (ε (pi x)) (pq x).2
    have hh : ∀ i c s, p (φ i (c, s)) ∈ U → h (φ i (c, s)) = turn (ε i) s := by
      intro i c s hx
      set j := pi (φ i (c, s))
      set d := (pq (φ i (c, s))).1
      set t := (pq (φ i (c, s))).2
      have hd : φ j (d, t) = φ i (c, s) := hp _
      obtain ⟨η, hη⟩ := hmeet i j c d s t hd.symm
      have ht : t = turn η s := congrArg Prod.snd (hinj j (hd.trans (hη s)))
      show turn (ε j) t = _
      by_cases hij : turn (ε j) (turn η (turn (ε i) 0)) = 1
      · refine absurd (Or.inr ⟨i, j, c, d, (hpP i c s).symm, ?_, ?_⟩) hx
        · rw [hpP i c s]
          exact (hsame hd).symm ▸ rfl
        · rw [hη, ← hij]
          exact congrArg (fun u => φ j (d, u)) (by rw [turn_turn]; rfl)
      rw [ht]
      revert hij
      cases η <;> cases ε i <;> cases ε j <;> simp [turn]
    have hJ : ∀ x : mid, x ∈ U → ∀ i c, φ i (c, middle) = x →
        ∃ c', φ i (c', middle) = b₀ := fun x hx i c hc => by
      by_contra hno
      exact hx (Or.inl ⟨i, fun c' hc' => hno ⟨c', hc'⟩, c, hc⟩)
    let src : Set W := p ⁻¹' U
    have hsrc : IsOpen src := hU.preimage hpc
    have hq : IsQuotientMap (src.restrictPreimage P) :=
      (IsClosedMap.restrictPreimage hPc.isClosedMap src).isQuotientMap hPc.restrictPreimage
        (src.restrictPreimage_surjective hPs)
    have hhc : Continuous fun x : src => h x :=
      hq.continuous_iff.2 <| (((continuous_sigma (f := fun q : (Σ i, B i × I) => turn (ε q.1)
        q.2.2) fun i =>
        (continuous_turn (ε i)).comp continuous_snd)).comp continuous_subtype_val).congr
          fun q => (hh q.1.1 q.1.2.1 q.1.2.2 q.2).symm
    -- the inverse
    let G : (Σ i, B i × I) → mid × I := fun q =>
      (⟨φ q.1 (q.2.1, middle), mem_iUnion.2 ⟨q.1, q.2.1, rfl⟩⟩, q.2.2)
    have hGc : Continuous G := continuous_sigma fun i =>
      (((φ i).continuous.comp (continuous_fst.prodMk continuous_const)).subtype_mk _).prodMk
        continuous_snd
    have hGs : Surjective G := fun ⟨⟨x, hx⟩, u⟩ => by
      obtain ⟨i, c, rfl⟩ := mem_iUnion.1 hx
      exact ⟨⟨i, c, u⟩, rfl⟩
    choose gi gc hg using fun x : mid => mem_iUnion.1 x.2
    let inv : mid × I → W := fun q => φ (gi q.1) (gc q.1, turn (ε (gi q.1)) q.2)
    have hinv : ∀ i c u (hx : φ i (c, middle) ∈ mid), (⟨_, hx⟩ : mid) ∈ U →
        inv (⟨_, hx⟩, u) = φ i (c, turn (ε i) u) := by
      intro i c u hx hU'
      set j := gi ⟨_, hx⟩
      set d := gc ⟨_, hx⟩
      have hd : φ j (d, middle) = φ i (c, middle) := hg _
      obtain ⟨η, hη⟩ := hmeet j i d c middle middle hd
      show φ j (d, turn (ε j) u) = _
      by_cases hij : turn η (turn (ε j) 0) = turn (ε i) 1
      · exact absurd (Or.inr ⟨j, i, d, c, hd, rfl,
          (hη _).trans (congrArg (fun v => φ i (c, v)) hij)⟩) hU'
      rw [hη]
      refine congrArg (fun v => φ i (c, v)) ?_
      revert hij
      cases η <;> cases ε i <;> cases ε j <;> simp [turn]
    let tgt : Set (mid × I) := U ×ˢ univ
    have hqG : IsQuotientMap (tgt.restrictPreimage G) :=
      (IsClosedMap.restrictPreimage hGc.isClosedMap tgt).isQuotientMap hGc.restrictPreimage
        (tgt.restrictPreimage_surjective hGs)
    have hinvc : Continuous fun q : tgt => inv q :=
      hqG.continuous_iff.2 <| ((continuous_sigma
      (f := fun q : (Σ i, B i × I) => φ q.1 (q.2.1, turn (ε q.1) q.2.2)) fun i => (φ
        i).continuous.comp
        (continuous_fst.prodMk ((continuous_turn (ε i)).comp continuous_snd))).comp
          continuous_subtype_val).congr fun q => (hinv q.1.1 q.1.2.1 q.1.2.2 _ q.2.1).symm
    have hleft : ∀ x ∈ src, inv (p x, h x) = x := by
      intro x hx
      obtain ⟨⟨i, c, s⟩, rfl⟩ := hPs x
      have hU' : (⟨φ i (c, middle), mem_iUnion.2 ⟨i, c, rfl⟩⟩ : mid) = p (φ i (c, s)) :=
        Subtype.ext (hpP i c s).symm
      show inv (p (φ i (c, s)), h (φ i (c, s))) = φ i (c, s)
      rw [hh i c s hx, ← hU', hinv i c _ _ (hU' ▸ hx), turn_turn]
    have hright : ∀ q ∈ tgt, p (inv q) = q.1 ∧ h (inv q) = q.2 := by
      rintro ⟨x, u⟩ ⟨hx, -⟩
      have h1 : p (inv (x, u)) = x := Subtype.ext ((hpP _ _ _).trans (hg x))
      exact ⟨h1, (hh _ _ _ (by rw [h1]; exact hx)).trans (turn_turn _ _)⟩
    let e : Trivialization I p :=
      { toFun := fun x => (p x, h x)
        invFun := inv
        source := src
        target := tgt
        map_source' := fun x hx => ⟨hx, mem_univ _⟩
        map_target' := fun q hq' => by
          show p (inv q) ∈ U
          rw [(hright q hq').1]; exact hq'.1
        left_inv' := hleft
        right_inv' := fun q hq' => Prod.ext (hright q hq').1 (hright q hq').2
        open_source := hsrc
        open_target := hU.prod isOpen_univ
        continuousOn_toFun := hpc.continuousOn.prodMk
          (continuousOn_iff_continuous_domRestrict.2 hhc)
        continuousOn_invFun := continuousOn_iff_continuous_domRestrict.2 hinvc
        baseSet := U
        open_baseSet := hU
        source_eq := rfl
        target_eq := rfl
        proj_toFun := fun _ _ => rfl }
    refine ⟨e, hb₀, fun x hx => ?_⟩
    obtain ⟨⟨i, c, s⟩, rfl⟩ := hPs x
    show φ i (c, s) ∈ _ ↔ h (φ i (c, s)) = 0 ∨ h (φ i (c, s)) = 1
    rw [hh i c s hx, turn_end]
    exact hbd i (c, s)
  refine ⟨mid, inferInstance, ?_, p, fun b => let ⟨e, he, _⟩ := key b; ⟨e, he⟩⟩
  -- charts of the base from the ends of the fibres
  have hF := hW.manifoldInterior_boundary_eq_univ
  refine isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
    (eq_univ_of_forall fun b => ?_)
  obtain ⟨e, hb, hend⟩ := key b
  have hmem : ∀ x ∈ e.baseSet, (x, (0 : I)) ∈ e.target := fun x hx => by
    rw [e.target_eq]; exact ⟨hx, mem_univ _⟩
  let F := manifoldBoundary 3 W
  let k : e.baseSet → F := fun x => ⟨e.toOpenPartialHomeomorph.symm (x, 0),
    (hend _ (e.toOpenPartialHomeomorph.map_target (hmem x x.2))).2
      (Or.inl (by rw [e.apply_symm_apply (hmem x x.2)]))⟩
  have hkc : Continuous k := Continuous.subtype_mk (e.toOpenPartialHomeomorph.continuousOn_symm
    |>.comp_continuous (continuous_subtype_val.prodMk continuous_const) fun x => hmem x x.2) _
  have hk : IsOpenEmbedding k := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap hkc (fun x y hxy => ?_)
      fun s hs => ?_
    · have := congrArg (fun z : F => (e (z : W)).1) hxy
      simp only [k] at this
      rw [e.apply_symm_apply (hmem x x.2), e.apply_symm_apply (hmem y y.2)] at this
      exact Subtype.ext this
    · obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hs
      have : k '' (Subtype.val ⁻¹' O) = Subtype.val ⁻¹' (e.source ∩ e ⁻¹'
          ((O ∩ e.baseSet) ×ˢ {u : I | (u : ℝ) < 1})) := by
        ext z
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨e.toOpenPartialHomeomorph.map_target (hmem x x.2), ?_⟩
          rw [mem_preimage, show (k x : W) = e.toOpenPartialHomeomorph.symm (x.1, 0) from rfl,
            e.apply_symm_apply (hmem x x.2)]
          exact ⟨⟨hx, x.2⟩, by norm_num⟩
        · rintro ⟨hz, ⟨hzO, hzU⟩, hzl⟩
          have h0 : (e (z : W)).2 = 0 := ((hend _ hz).1 z.2).resolve_right fun h1 => by
            rw [h1] at hzl; simp at hzl
          refine ⟨⟨(e z).1, hzU⟩, hzO, Subtype.ext ?_⟩
          show e.toOpenPartialHomeomorph.symm ((e z).1, 0) = z
          rw [← h0]
          exact e.toOpenPartialHomeomorph.left_inv hz
      rw [this]
      exact (e.toOpenPartialHomeomorph.isOpen_inter_preimage ((hO.inter e.open_baseSet).prod
        (isOpen_lt continuous_subtype_val continuous_const))).preimage continuous_subtype_val
  obtain ⟨c, hc⟩ : k ⟨b, hb⟩ ∈ manifoldInterior 2 F := hF.symm ▸ mem_univ _
  have : Nonempty e.baseSet := ⟨⟨b, hb⟩⟩
  let j : OpenPartialHomeomorph mid e.baseSet :=
    ((e.open_baseSet.isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph Subtype.val).symm
  refine ⟨(j.trans (hk.toOpenPartialHomeomorph k)).trans c, ?_⟩
  have hjb : j b = ⟨b, hb⟩ := Subtype.ext <|
    ((e.open_baseSet.isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph Subtype.val).right_inv
      ⟨⟨b, hb⟩, mem_univ _, rfl⟩
  simp [j, hb, hjb] at hc ⊢
  exact hc

end Canon
