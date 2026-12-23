/-
Simple connectivity from an open cover whose cocycles are coboundaries.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Subpath

/-!
# Simple connectivity from cocycles on a cover

Let open simply connected sets with connected pairwise intersections cover a connected space.
If every labelling of pairs of the sets by elements of a group which is multiplicative on triples
that meet is the coboundary of a labelling of the sets, the space is simply connected: the classes
of the paths through the sets give such a labelling, so every point has one class of paths from
the base point compatible with all the sets, and a loop is subdivided into short pieces.

## Main results

* `simplyConnectedSpace_of_cocycles`: the criterion for a space.
* `isSimplyConnected_iUnion_of_cocycles`: the criterion for a union of open sets.
-/

open Set Topology unitInterval

universe u

variable {X : Type u} [TopologicalSpace X]

/-- Paths in a simply connected set with the same ends are homotopic in the whole space. -/
theorem IsSimplyConnected.homotopic_of_mem {s : Set X} (hs : IsSimplyConnected s) {x y : X}
    (p q : Path x y) (hp : ∀ t, p t ∈ s) (hq : ∀ t, q t ∈ s) : Path.Homotopic p q := by
  have := hs.simplyConnectedSpace
  have hx : x ∈ s := p.source ▸ hp 0
  have hy : y ∈ s := p.target ▸ hp 1
  let p' : Path (⟨x, hx⟩ : s) ⟨y, hy⟩ :=
    ⟨⟨fun t => ⟨p t, hp t⟩, p.continuous.subtype_mk _⟩, Subtype.ext p.source, Subtype.ext p.target⟩
  let q' : Path (⟨x, hx⟩ : s) ⟨y, hy⟩ :=
    ⟨⟨fun t => ⟨q t, hq t⟩, q.continuous.subtype_mk _⟩, Subtype.ext q.source, Subtype.ext q.target⟩
  exact (SimplyConnectedSpace.paths_homotopic p' q').map ⟨Subtype.val, continuous_subtype_val⟩

/-- The reverse of a composite of classes of paths. -/
theorem Path.Homotopic.Quotient.symm_trans_rev {x y z : X} (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) : (p.trans q).symm = q.symm.trans p.symm := by
  induction p with | _ p =>
  induction q with | _ q =>
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_symm]

/-- The reverse of the reverse of a class of paths. -/
theorem Path.Homotopic.Quotient.symm_symm' {x y : X} (p : Path.Homotopic.Quotient x y) :
    p.symm.symm = p := by
  induction p with | _ p =>
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]

/-- **A space is simply connected when all cocycles of a good cover are coboundaries.** -/
theorem simplyConnectedSpace_of_cocycles [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    {ι : Type*} (B : ι → Set X) (hcov : ∀ x, ∃ i, x ∈ B i) (hB : ∀ i, IsOpen (B i))
    (hsc : ∀ i, IsSimplyConnected (B i)) (hinter : ∀ i j, IsPreconnected (B i ∩ B j))
    (hpot : ∀ (H : Type u) [Group H] (ω : ι → ι → H),
      (∀ i j k, (B i ∩ B j ∩ B k).Nonempty → ω i j * ω j k = ω i k) →
        ∃ f : ι → H, ∀ i j, (B i ∩ B j).Nonempty → ω i j = (f i)⁻¹ * f j) :
    SimplyConnectedSpace X := by
  classical
  obtain ⟨x₀⟩ : Nonempty X := PathConnectedSpace.nonempty
  -- the class of the paths between two points inside one of the sets
  have hex : ∀ i a b, a ∈ B i → b ∈ B i → ∃ e : Path.Homotopic.Quotient a b,
      ∀ p : Path a b, (∀ t, p t ∈ B i) → Path.Homotopic.Quotient.mk p = e := fun i a b ha hb => by
    obtain ⟨p, hp⟩ := (hsc i).isPathConnected.joinedIn a ha b hb
    exact ⟨Path.Homotopic.Quotient.mk p, fun q hq => Path.Homotopic.Quotient.eq.2 ((hsc i).homotopic_of_mem q p hq hp)⟩
  choose e he using hex
  have hmem_trans : ∀ {s : Set X} {a b c : X} (p : Path a b) (q : Path b c),
      (∀ t, p t ∈ s) → (∀ t, q t ∈ s) → ∀ t, p.trans q t ∈ s := fun p q hp hq t => by
    rw [Path.trans_apply]
    split_ifs
    exacts [hp _, hq _]
  have hcomp : ∀ i a b c (ha : a ∈ B i) (hb : b ∈ B i) (hc : c ∈ B i),
      (e i a b ha hb).trans (e i b c hb hc) = e i a c ha hc := fun i a b c ha hb hc => by
    obtain ⟨p, hp⟩ := (hsc i).isPathConnected.joinedIn a ha b hb
    obtain ⟨q, hq⟩ := (hsc i).isPathConnected.joinedIn b hb c hc
    rw [← he i a b ha hb p hp, ← he i b c hb hc q hq, ← Path.Homotopic.Quotient.mk_trans]
    exact he i a c ha hc _ (hmem_trans p q hp hq)
  have hagree : ∀ i j a b (ha : a ∈ B i) (hb : b ∈ B i) (ha' : a ∈ B j) (hb' : b ∈ B j),
      e i a b ha hb = e j a b ha' hb' := fun i j a b ha hb ha' hb' => by
    have hc : IsPathConnected (B i ∩ B j) :=
      ((hB i).inter (hB j)).isConnected_iff_isPathConnected.1 ⟨⟨a, ha, ha'⟩, hinter i j⟩
    obtain ⟨p, hp⟩ := hc.joinedIn a ⟨ha, ha'⟩ b ⟨hb, hb'⟩
    rw [← he i a b ha hb p fun t => (hp t).1, ← he j a b ha' hb' p fun t => (hp t).2]
  -- for each set, a class from the base point to its points
  have harr : ∀ i, ∃ P : ∀ x ∈ B i, Path.Homotopic.Quotient x₀ x,
      ∀ x y hx hy, (P x hx).trans (e i x y hx hy) = P y hy := fun i => by
    rcases (B i).eq_empty_or_nonempty with h | ⟨a, ha⟩
    · exact ⟨fun x hx => absurd (h ▸ hx) (notMem_empty x),
        fun x y hx => absurd (h ▸ hx) (notMem_empty x)⟩
    · exact ⟨fun x hx => (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ a)).trans (e i a x ha hx),
        fun x y hx hy => by rw [Path.Homotopic.Quotient.trans_assoc, hcomp]⟩
  choose P hP using harr
  -- the labelling
  let H := FundamentalGroup X x₀
  let ω : ι → ι → H := fun i j =>
    if h : (B i ∩ B j).Nonempty then
      FundamentalGroup.fromArrow ((P j h.choose h.choose_spec.2).trans
        (P i h.choose h.choose_spec.1).symm)
    else 1
  have hω : ∀ i j x (hi : x ∈ B i) (hj : x ∈ B j),
      ω i j = FundamentalGroup.fromArrow ((P j x hj).trans (P i x hi).symm) := by
    intro i j x hi hj
    have h : (B i ∩ B j).Nonempty := ⟨x, hi, hj⟩
    have key : ∀ y (hi' : y ∈ B i) (hj' : y ∈ B j),
        (P j y hj').trans (P i y hi').symm = (P j x hj).trans (P i x hi).symm := by
      intro y hi' hj'
      rw [← hP j x y hj hj', ← hP i x y hi hi', hagree i j x y hi hi' hj hj']
      rw [Path.Homotopic.Quotient.symm_trans_rev, Path.Homotopic.Quotient.trans_assoc,
        ← Path.Homotopic.Quotient.trans_assoc (e j x y hj hj'),
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
    simp only [ω, dif_pos h]
    rw [key]
  obtain ⟨f, hf⟩ := hpot H ω fun i j k ⟨x, ⟨hi, hj⟩, hk⟩ => by
    rw [hω i j x hi hj, hω j k x hj hk, hω i k x hi hk]
    show ((P k x hk).trans (P j x hj).symm).trans ((P j x hj).trans (P i x hi).symm) = _
    rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc (P j x hj).symm, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  -- one class at each point
  let c : ∀ i x, x ∈ B i → Path.Homotopic.Quotient x₀ x := fun i x hx =>
    (FundamentalGroup.toArrow (f i)⁻¹).trans (P i x hx)
  have hc : ∀ i j x (hi : x ∈ B i) (hj : x ∈ B j), c i x hi = c j x hj := fun i j x hi hj => by
    have e1 : (f j)⁻¹ = (ω i j)⁻¹ * (f i)⁻¹ := by
      rw [hf i j ⟨x, hi, hj⟩, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one]
    simp only [c, e1, hω i j x hi hj]
    show _ = ((FundamentalGroup.toArrow (f i)⁻¹).trans
      ((P j x hj).trans (P i x hi).symm).symm).trans (P j x hj)
    rw [Path.Homotopic.Quotient.symm_trans_rev, Path.Homotopic.Quotient.symm_symm',
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  choose idx hidx using hcov
  let d : ∀ x, Path.Homotopic.Quotient x₀ x := fun x => c (idx x) x (hidx x)
  -- paths carry one class to the other
  have hpath : ∀ {a b : X} (γ : Path a b), (d a).trans (Path.Homotopic.Quotient.mk γ) = d b := by
    intro a b γ
    obtain ⟨t, ht0, htm, ⟨n, hn⟩, hcovt⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun i => γ ⁻¹' B i) (fun i => (hB i).preimage γ.continuous)
      fun s _ => mem_iUnion.2 ⟨idx (γ s), hidx (γ s)⟩
    have key : ∀ m, (d (γ 0)).trans (Path.Homotopic.Quotient.mk (γ.subpath 0 (t m))) = d (γ (t m)) := by
      intro m
      induction m with
      | zero =>
        rw [ht0, Path.subpath_self, Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
      | succ m ih =>
        rw [← Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.subpathTransSubpath γ 0 (t m) (t (m + 1))⟩,
          Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc, ih]
        obtain ⟨i, hi⟩ := hcovt m
        have hm : γ (t m) ∈ B i := hi ⟨le_rfl, htm m.le_succ⟩
        have hm' : γ (t (m + 1)) ∈ B i := hi ⟨htm m.le_succ, le_rfl⟩
        have hseg : ∀ s, γ.subpath (t m) (t (m + 1)) s ∈ B i := fun s => by
          have := mem_range_self (f := γ.subpath (t m) (t (m + 1))) s
          rw [Path.range_subpath_of_le _ _ _ (htm m.le_succ)] at this
          obtain ⟨r, hr, e'⟩ := this
          exact e' ▸ hi hr
        rw [he i _ _ hm hm' _ hseg, show d (γ (t m)) = c i _ hm from hc _ _ _ _ _,
          show d (γ (t (m + 1))) = c i _ hm' from hc _ _ _ _ _]
        simp only [c]
        rw [Path.Homotopic.Quotient.trans_assoc, hP]
    have h := key n
    rw [hn n le_rfl, Path.subpath_zero_one] at h
    have key' : ∀ {a' b'} (ha : a' = a) (hb : b' = b),
        (d a').trans (Path.Homotopic.Quotient.mk (γ.cast ha hb)) = d b' →
          (d a).trans (Path.Homotopic.Quotient.mk γ) = d b := by
      rintro _ _ rfl rfl h
      simpa using h
    exact key' γ.source γ.target h
  refine simply_connected_iff_paths_homotopic'.2 ⟨inferInstance, fun {a b} p q => Path.Homotopic.Quotient.eq.1 ?_⟩
  have h1 := congrArg ((d a).symm.trans ·) ((hpath p).trans (hpath q).symm)
  simpa [← Path.Homotopic.Quotient.trans_assoc] using h1

/-- **A union of open sets is simply connected when all its cocycles are coboundaries.** -/
theorem isSimplyConnected_iUnion_of_cocycles [LocallyPathConnectedSpace X] {ι : Type*}
    (B : ι → Set X) (hB : ∀ i, IsOpen (B i)) (hsc : ∀ i, IsSimplyConnected (B i))
    (hinter : ∀ i j, IsPreconnected (B i ∩ B j)) (hconn : IsConnected (⋃ i, B i))
    (hpot : ∀ (H : Type u) [Group H] (ω : ι → ι → H),
      (∀ i j k, (B i ∩ B j ∩ B k).Nonempty → ω i j * ω j k = ω i k) →
        ∃ f : ι → H, ∀ i j, (B i ∩ B j).Nonempty → ω i j = (f i)⁻¹ * f j) :
    IsSimplyConnected (⋃ i, B i) := by
  have hU : IsOpen (⋃ i, B i) := isOpen_iUnion hB
  have : PathConnectedSpace ↥(⋃ i, B i) :=
    isPathConnected_iff_pathConnectedSpace.1 (hU.isConnected_iff_isPathConnected.1 hconn)
  have : LocallyPathConnectedSpace ↥(⋃ i, B i) := hU.locallyPathConnectedSpace
  have himg : ∀ i, (Subtype.val '' (Subtype.val ⁻¹' B i : Set ↥(⋃ i, B i))) = B i := fun i => by
    rw [Subtype.image_preimage_coe, inter_eq_right]
    exact subset_iUnion B i
  refine simplyConnectedSpace_of_cocycles (fun i => Subtype.val ⁻¹' B i)
    (fun x => by simpa using mem_iUnion.1 x.2) (fun i => (hB i).preimage continuous_subtype_val)
    (fun i => ?_) (fun i j => ?_) fun H _ ω hω => ?_
  · rw [← IsEmbedding.subtypeVal.isSimplyConnected_image, himg]
    exact hsc i
  · rw [← IsInducing.subtypeVal.isPreconnected_image, ← preimage_inter, Subtype.image_preimage_coe,
      inter_eq_right.2 (inter_subset_left.trans (subset_iUnion B i))]
    exact hinter i j
  · obtain ⟨f, hf⟩ := hpot H ω fun i j k ⟨x, hx⟩ =>
      hω i j k ⟨⟨x, mem_iUnion.2 ⟨i, hx.1.1⟩⟩, hx⟩
    exact ⟨f, fun i j ⟨x, hx⟩ => hf i j ⟨x.1, hx⟩⟩
