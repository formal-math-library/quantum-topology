/-
The edges at a vertex of the tree of a cut are the boundary planes of its piece.
-/
import Canon.Bridge.Proofs.JSJ.Cut
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Labels

/-!
# The planes of a piece and the edges at its vertex

The complement of a collared set is pushed off the open band of the collar, paths with ends off
the band being homotopic to their pushes.  So the stabiliser of a vertex is the group of a compact
piece, and the boundary planes of the piece correspond to the edges at the vertex.

## Main results

* `LowDimensionalTopology.Chambers.exists_pushed`
* `LowDimensionalTopology.Chambers.range_pieceHom`
* `LowDimensionalTopology.Chambers.exists_planes`
-/

noncomputable section

open Set Topology
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)
open Canon (Piece TwoSidedCut)
open NormalSurfaces.TorusUniqueness (cutSet)

namespace LowDimensionalTopology.Chambers

/-- The push of a height off the open interval between the heights `-1` and `1`. -/
def outHeight (t : ℝ) : ℝ := if 0 < t then max t 1 else min t (-1)

/-- The pushed height has absolute value at least one. -/
theorem one_le_abs_outHeight (t : ℝ) : 1 ≤ |outHeight t| := by
  unfold outHeight
  split
  · exact (le_max_right _ _).trans (le_abs_self _)
  · exact le_trans (by linarith [min_le_right t (-1)]) (neg_le_abs _)

/-- Heights off the band are kept. -/
theorem outHeight_of_one_le {t : ℝ} (h : 1 ≤ |t|) : outHeight t = t := by
  unfold outHeight
  split
  · rename_i ht
    exact max_eq_left (by rwa [abs_of_pos ht] at h)
  · rename_i ht
    rw [abs_of_nonpos (not_lt.1 ht)] at h
    exact min_eq_left (by linarith)

/-- The push is continuous off zero. -/
theorem continuousAt_outHeight {t : ℝ} (ht : t ≠ 0) : ContinuousAt outHeight t := by
  rcases ht.lt_or_gt with h | h
  · refine ((continuous_id.min (continuous_const (y := (-1 : ℝ)))).continuousAt (x := t)).congr ?_
    filter_upwards [eventually_lt_nhds h] with s hs
    simp [outHeight, not_lt.2 hs.le]
  · refine ((continuous_id.max (continuous_const (y := (1 : ℝ)))).continuousAt (x := t)).congr ?_
    filter_upwards [eventually_gt_nhds h] with s hs
    simp [outHeight, hs]

variable {M : Type*} [TopologicalSpace M] [T2Space M] (C : TwoSidedCut M)

omit [T2Space M] in
/-- What is off the open band is off the middle. -/
theorem cutSet_subset_compl : cutSet C.collar ⊆ C.surfaceᶜ := fun y hy hyS =>
  hy ⟨(⟨y, hyS⟩, 0), by norm_num, C.collar_zero ⟨y, hyS⟩⟩

/-- **Paths of the complement with ends off the band are homotopic to paths off the band.** -/
theorem exists_pushed {a b : M} (η : Path a b) (hη : ∀ t, η t ∈ C.surfaceᶜ)
    (ha : a ∈ cutSet C.collar) (hb : b ∈ cutSet C.collar) :
    ∃ η' : Path a b, (∀ t, η' t ∈ cutSet C.collar) ∧ η'.Homotopic η := by
  classical
  have hc := C.isOpenEmbedding
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  have hcl : IsClosed (C.collar '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) := by
    rw [show {p : C.surface × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1) 1 by ext p; simp]
    exact ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
  let H : M × I → M := fun q => Function.extend C.collar
    (fun p => C.collar (p.1, AffineMap.lineMap p.2 (outHeight p.2) (q.2 : ℝ))) id q.1
  have hon : ∀ p u, H (C.collar p, u) =
      C.collar (p.1, AffineMap.lineMap p.2 (outHeight p.2) (u : ℝ)) :=
    fun p u => hc.injective.extend_apply _ _ p
  have hoff : ∀ y u, y ∈ cutSet C.collar → H (y, u) = y := fun y u hy => by
    by_cases h : y ∈ range C.collar
    · obtain ⟨p, rfl⟩ := h
      rw [hon, outHeight_of_one_le (not_lt.1 fun h' => hy ⟨p, abs_lt.1 h', rfl⟩),
        AffineMap.lineMap_same_apply]
    · exact Function.extend_apply' _ _ y h
  have hcont : ∀ y u, y ∈ C.surfaceᶜ → ContinuousAt H (y, u) := fun y u hy => by
    by_cases h : y ∈ range C.collar
    · obtain ⟨⟨s, t⟩, rfl⟩ := h
      have ht : t ≠ 0 := fun h0 => hy (C.collar_mem_surface_iff.2 h0)
      refine ((hc.prodMap IsOpenEmbedding.id).continuousAt_iff (x := ((s, t), u))).1 ?_
      have e : H ∘ Prod.map C.collar id = fun q : (C.surface × ℝ) × I =>
          C.collar (q.1.1, AffineMap.lineMap q.1.2 (outHeight q.1.2) (q.2 : ℝ)) :=
        funext fun q => hon q.1 q.2
      rw [e]
      refine hc.continuous.continuousAt.comp ((continuousAt_fst.fst).prodMk ?_)
      simp only [AffineMap.lineMap_apply_ring']
      have ho : ContinuousAt (fun q : (C.surface × ℝ) × I => outHeight q.1.2) ((s, t), u) :=
        ContinuousAt.comp (g := outHeight) (f := fun q : (C.surface × ℝ) × I => q.1.2)
          (x := ((s, t), u)) (continuousAt_outHeight ht) continuousAt_fst.snd
      exact (((continuous_subtype_val.comp continuous_snd).continuousAt).mul
        (ho.sub continuousAt_fst.snd)).add continuousAt_fst.snd
    · refine continuousAt_fst.congr ?_
      have hy' : y ∉ C.collar '' {p | p.2 ∈ Icc (-1 : ℝ) 1} := fun hm =>
        h (image_subset_range _ _ hm)
      filter_upwards [continuousAt_fst.preimage_mem_nhds (x := (y, u))
        (hcl.isOpen_compl.mem_nhds hy')] with q hq
      exact (hoff q.1 q.2 fun ⟨p, hp, e⟩ => hq ⟨p, Ioo_subset_Icc_self hp, e⟩).symm
  have hF : Continuous fun q : I × I => H (η q.2, q.1) := continuous_iff_continuousAt.2 fun q =>
    (hcont _ _ (hη q.2)).comp (f := fun q : I × I => (η q.2, q.1)) (by fun_prop)
  refine ⟨⟨⟨fun t => H (η t, 1), hF.comp (continuous_const.prodMk continuous_id)⟩,
    by simp [hoff a 1 ha], by simp [hoff b 1 hb]⟩, fun t => ?_, ?_⟩
  · show H (η t, 1) ∈ cutSet C.collar
    by_cases h : η t ∈ range C.collar
    · obtain ⟨p, hp⟩ := h
      rw [← hp, hon, show ((1 : I) : ℝ) = 1 from rfl, AffineMap.lineMap_apply_one]
      rintro ⟨q, hq, e⟩
      rw [hc.injective e] at hq
      exact absurd (abs_lt.2 hq) (not_lt.2 (one_le_abs_outHeight _))
    · have : η t ∈ cutSet C.collar := fun ⟨p, _, e⟩ => h ⟨p, e⟩
      exact (hoff _ 1 this).symm ▸ this
  refine Path.Homotopic.symm ⟨⟨⟨⟨fun q => H (η q.2, q.1), hF⟩, fun t => ?_, fun t => rfl⟩,
    fun u t ht => ?_⟩⟩
  · show H (η t, 0) = η t
    by_cases h : η t ∈ range C.collar
    · obtain ⟨p, hp⟩ := h
      rw [← hp, hon, show ((0 : I) : ℝ) = 0 from rfl, AffineMap.lineMap_apply_zero]
    · exact Function.extend_apply' _ _ _ h
  · show H (η t, u) = η t
    rcases ht with rfl | rfl
    · rw [η.source, hoff a u ha]
    · rw [η.target, hoff b u hb]

variable {C} {x₀ x : M} (hx : x ∈ cutSet C.collar)

/-- The piece off the band at a point. -/
abbrev piece (C : TwoSidedCut M) (x : M) : Set M := connectedComponentIn (cutSet C.collar) x

/-- The point of a piece that names it. -/
abbrev pieceBase : ↥(piece C x) := ⟨x, mem_connectedComponentIn hx⟩

/-- The homomorphism of the group of a piece into the group of the space along a path. -/
def pieceHom (γ : Path x₀ x) :
    FundamentalGroup ↥(piece C x) (pieceBase hx) →* FundamentalGroup M x₀ :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.toMonoidHom.comp
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(piece C x), M))
      (pieceBase hx))

omit [T2Space M] in
/-- The homomorphism goes out along the path and back. -/
theorem toPath_pieceHom (γ : Path x₀ x) (g : FundamentalGroup ↥(piece C x) (pieceBase hx)) :
    (pieceHom hx γ g).toPath = (qmk γ).trans
      ((Path.Homotopic.Quotient.map g.toPath ⟨Subtype.val, continuous_subtype_val⟩).trans
        (qmk γ).symm) :=
  rfl

omit [T2Space M] in
/-- A path off the band from a point of a piece stays in the piece. -/
theorem mem_piece_of_path {a b : M} (ha : a ∈ piece C x) (η : Path a b)
    (hη : ∀ t, η t ∈ cutSet C.collar) (t : I) : η t ∈ piece C x := by
  rw [piece, connectedComponentIn_eq ha]
  exact (isPreconnected_range η.continuous).subset_connectedComponentIn η.source_mem_range
    (range_subset_iff.2 hη) (mem_range_self t)

/-- **The stabiliser of a vertex is the group of its piece.** -/
theorem range_pieceHom (γ : Path x₀ x) :
    (pieceHom hx γ).range = MulAction.stabilizer (FundamentalGroup M x₀)
      (Piece.of (cutSet_subset_compl C hx) (qmk γ)) := by
  refine le_antisymm ?_ fun g hg => ?_
  · rintro _ ⟨g, rfl⟩
    rw [MulAction.mem_stabilizer_iff, Piece.smul_mk_eq_iff]
    let j : C(↥(piece C x), ↥C.surfaceᶜ) :=
      ⟨inclusion ((connectedComponentIn_subset _ _).trans (cutSet_subset_compl C)),
        continuous_inclusion _⟩
    exact ⟨FundamentalGroup.map j (pieceBase hx) g,
      congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm
        (Canon.fundamentalGroup_map_comp_apply
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥C.surfaceᶜ, M)) j (pieceBase hx) g).symm⟩
  · rw [MulAction.mem_stabilizer_iff, Piece.smul_mk_eq_iff] at hg
    obtain ⟨l, rfl⟩ := hg
    obtain ⟨η, rfl⟩ := Path.Homotopic.Quotient.mk_surjective l
    obtain ⟨η', hη', hh⟩ := exists_pushed C (η.map continuous_subtype_val) (fun t => (η t).2) hx hx
    let l' : Path (pieceBase hx) (pieceBase hx) :=
      ⟨⟨fun t => ⟨η' t, mem_piece_of_path (mem_connectedComponentIn hx) η' hη' t⟩,
        η'.continuous.subtype_mk _⟩, Subtype.ext η'.source, Subtype.ext η'.target⟩
    refine ⟨FundamentalGroup.fromPath (qmk l'), ?_⟩
    refine congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm ?_
    show qmk (l'.map continuous_subtype_val) = qmk (η.map continuous_subtype_val)
    rw [show l'.map continuous_subtype_val = η' from Path.ext rfl]
    exact Path.Homotopic.Quotient.eq.2 hh

omit [T2Space M] in
/-- The edge of a point of the collar is the piece of its foot. -/
theorem collarLabelling_eq {y : M} (hy : y ∈ range C.collar) (r : Quotient x₀ y)
    (q : C.surface × ℝ) (e : C.collar q = y) :
    C.collarLabelling.toFun y hy r =
      Piece.of q.1.2 ((r.cast rfl e).trans (C.out q.1 q.2).symm) := by
  subst e
  rw [C.collarLabelling_collar, Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

omit [T2Space M] in
/-- Path classes of an injective set are known from their images. -/
theorem eq_of_map_eq {X : Set M} (hinj : Canon.IsPi1Injective X) {a b : X} (p q : Quotient a b)
    (h : p.map (⟨Subtype.val, continuous_subtype_val⟩ : C(X, M)) =
      q.map ⟨Subtype.val, continuous_subtype_val⟩) :
    p = q := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
  let val : C(X, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have h1 : FundamentalGroup.fromPath (qmk (p.trans q.symm)) = 1 := by
    refine hinj a ?_
    rw [map_one]
    show qmk ((p.trans q.symm).map val.continuous) = Path.Homotopic.Quotient.refl (val a)
    rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans,
      show qmk (p.map val.continuous) = qmk (q.map val.continuous) from h,
      show q.symm.map val.continuous = (q.map val.continuous).symm from Path.ext rfl,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm]
  have h2 : (qmk p).trans (qmk q).symm = Path.Homotopic.Quotient.refl a := by
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
    exact h1
  have h3 := congrArg (fun r => r.trans (qmk q)) h2
  rwa [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] at h3

omit [T2Space M] in
/-- A path class cancels on the left. -/
theorem trans_left_cancel {a b c : M} (p : Quotient a b) {q r : Quotient b c}
    (h : p.trans q = p.trans r) : q = r := by
  simpa [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] using congrArg (fun u => p.symm.trans u) h

omit [T2Space M] in
/-- Recasting the end is injective. -/
theorem cast_right_injective {a b b' : M} (e : b' = b) {p q : Quotient a b}
    (h : p.cast rfl e = q.cast rfl e) : p = q := by
  subst e
  simpa using h

omit [T2Space M] in
/-- A recast middle end moves into the second class. -/
theorem cast_trans_cast {a b b' c c' d : M} (p : Quotient a b) (q : Quotient b c)
    (r : Quotient c d) (m : Path c' b') (e : c' = c) (e' : b' = d)
    (hr : r = qmk (m.cast e.symm e'.symm)) :
    ((p.trans q).cast rfl e).trans (qmk m) = (p.trans (q.trans r)).cast rfl e' := by
  subst e e' hr
  simp [Path.Homotopic.Quotient.trans_assoc]

/-- The end on the far side of the height `a`. -/
def farEnd (a : ℝ) (e : Piece x₀ C.surface) : Piece x₀ C.surfaceᶜ :=
  if 0 < a then C.minus e else C.plus e

omit [T2Space M] in
/-- The far end commutes with the group. -/
theorem farEnd_smul (a : ℝ) (g : FundamentalGroup M x₀) (e : Piece x₀ C.surface) :
    farEnd a (g • e) = g • farEnd a e := by
  unfold farEnd
  split
  exacts [C.minus_smul g e, C.plus_smul g e]

/-- **The boundary planes of a piece are the edges at its vertex.** -/
theorem exists_planes [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (hbd : Canon.manifoldBoundary 3 ↥(piece C x) =
      Subtype.val ⁻¹' (C.collar '' {p | p.2 = 1 ∨ p.2 = -1}))
    (hinj : Canon.IsPi1Injective (piece C x)) (γ : Path x₀ x) :
    ∃ f : Piece (pieceBase hx) (Canon.manifoldBoundary 3 ↥(piece C x)) → Piece x₀ C.surfaceᶜ,
      (∀ w, (C.graph x₀).Adj (Piece.of (cutSet_subset_compl C hx) (qmk γ)) (f w)) ∧
      Function.Injective f ∧
      (∀ a, (C.graph x₀).Adj (Piece.of (cutSet_subset_compl C hx) (qmk γ)) a → ∃ w, f w = a) ∧
      ∀ g w, f (g • w) = pieceHom hx γ g • f w := by
  classical
  set v := Piece.of (cutSet_subset_compl C hx) (qmk γ)
  let val : C(↥(piece C x), M) := ⟨Subtype.val, continuous_subtype_val⟩
  -- the coordinates of a boundary point
  have hz : ∀ {z : ↥(piece C x)}, z ∈ Canon.manifoldBoundary 3 ↥(piece C x) →
      ∃ p : C.surface × ℝ, (p.2 = 1 ∨ p.2 = -1) ∧ C.collar p = z := fun {z} hz => by
    rw [hbd] at hz
    exact hz
  have hzr : ∀ {z : ↥(piece C x)}, z ∈ Canon.manifoldBoundary 3 ↥(piece C x) →
      (z : M) ∈ range C.collar := fun h => let ⟨p, _, e⟩ := hz h; ⟨p, e⟩
  let height : ∀ z, z ∈ Canon.manifoldBoundary 3 ↥(piece C x) → ℝ :=
    fun z h => (C.coord ⟨(z : M), hzr h⟩).2
  have hcoord : ∀ {z} (h : z ∈ Canon.manifoldBoundary 3 ↥(piece C x)) {p : C.surface × ℝ},
      C.collar p = z → C.coord ⟨(z : M), hzr h⟩ = p := fun h p e =>
    C.isOpenEmbedding.injective ((C.collar_coord _).trans e.symm)
  have hpm : ∀ z h, height z h = 1 ∨ height z h = -1 := fun z h => by
    obtain ⟨p, hp, e⟩ := hz h
    rw [show height z h = p.2 from congrArg Prod.snd (hcoord h e)]
    exact hp
  -- the near end is the vertex
  have hnear : ∀ z (h : z ∈ Canon.manifoldBoundary 3 ↥(piece C x))
      (p : Quotient (pieceBase hx) z) {a : ℝ} (ha : a ≠ 0), 0 < a * height z h →
      C.side ha (C.collarLabelling.toFun (z : M) (hzr h) ((qmk γ).trans (p.map val))) = v :=
    fun z h p a ha hpos => by
      have h1 := C.endLabelling_eq_of ha (hzr h)
        (cutSet_subset_compl C (connectedComponentIn_subset _ _ z.2)) hpos
        ((qmk γ).trans (p.map val))
      rw [C.endLabelling_apply] at h1
      refine h1.trans ?_
      obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
      exact Piece.of_trans (cutSet_subset_compl C hx) _ _ (p.map continuous_subtype_val)
        fun t => cutSet_subset_compl C (connectedComponentIn_subset _ _ (p t).2)
  let edge : ∀ z, z ∈ Canon.manifoldBoundary 3 ↥(piece C x) → Quotient (pieceBase hx) z →
      Piece x₀ C.surface :=
    fun z h p => C.collarLabelling.toFun (z : M) (hzr h) ((qmk γ).trans (p.map val))
  have hedge : ∀ z h p, (0 < height z h → C.plus (edge z h p) = v) ∧
      (¬ 0 < height z h → C.minus (edge z h p) = v) := fun z h p =>
    ⟨fun hp => hnear z h p one_ne_zero (by simpa using hp), fun hp => hnear z h p _ (by
      rcases hpm z h with e | e
      · exact absurd (e ▸ one_pos) hp
      · rw [e]; norm_num)⟩
  let _ := MulAction.compHom (Piece x₀ C.surfaceᶜ) (pieceHom hx γ)
  let L : Canon.Labelling (fun (g : FundamentalGroup ↥(piece C x) (pieceBase hx))
      (u : Piece x₀ C.surfaceᶜ) => g • u) (Canon.manifoldBoundary 3 ↥(piece C x)) :=
    { toFun := fun z h p => farEnd (height z h) (edge z h p)
      map_loop := fun z h g p => by
        show _ = pieceHom hx γ g⁻¹ • farEnd (height z h) (edge z h p)
        rw [← farEnd_smul, map_inv]
        congr 1
        show _ = _ • C.collarLabelling.toFun _ _ _
        rw [← C.collarLabelling.map_loop, toPath_pieceHom]
        refine congrArg (C.collarLabelling.toFun _ _) ?_
        induction g using Path.Homotopic.Quotient.ind with | mk l => ?_
        induction p using Path.Homotopic.Quotient.ind with | mk q => ?_
        simp only [Path.Homotopic.Quotient.trans_assoc]
        rw [← Path.Homotopic.Quotient.trans_assoc (qmk γ).symm,
          Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
        congr 1
        exact congrArg qmk (Path.map_trans l q continuous_subtype_val)
      map_path := fun z w h h' p η hη => by
        have hconst : height w h' = height z h := by
          let hgt : I → ℝ := fun t => height (η t) (hη t)
          have hc : Continuous hgt := continuous_snd.comp
            (C.continuous_coord.comp (((continuous_subtype_val.comp η.continuous)).subtype_mk _))
          have hcongr : ∀ {z z'} (e : z = z') (h : z ∈ Canon.manifoldBoundary 3 ↥(piece C x)) h',
              height z h = height z' h' := fun {z z'} e h h' => by subst e; rfl
          by_contra hne
          have h0 : ∀ r, r ∈ uIcc (height z h) (height w h') → r = 1 ∨ r = -1 := fun r hr => by
            have := (isPreconnected_range hc).ordConnected.uIcc_subset
              ⟨0, hcongr η.source (hη 0) h⟩ ⟨1, hcongr η.target (hη 1) h'⟩ hr
            obtain ⟨t, rfl⟩ := this
            exact hpm (η t) (hη t)
          rcases hpm z h with e | e <;> rcases hpm w h' with e' | e' <;>
            first | exact hne (e'.trans e.symm) | simpa [e, e'] using h0 0 (by simp [e, e'])
        show farEnd (height w h') _ = farEnd (height z h) _
        rw [hconst]
        congr 1
        show C.collarLabelling.toFun _ _ _ = _
        rw [show (qmk γ).trans ((p.trans (qmk η)).map val) =
          ((qmk γ).trans (p.map val)).trans (qmk (η.map continuous_subtype_val)) by
            induction p using Path.Homotopic.Quotient.ind with | mk q => ?_
            rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans,
              ← Path.Homotopic.Quotient.mk_map, Path.map_trans, Path.Homotopic.Quotient.mk_trans]
            rfl]
        exact C.collarLabelling.map_path _ _ (hzr h) (hzr h') _ _ fun t => hzr (hη t) }
  -- every edge at the vertex comes from a plane
  have hsurj : ∀ (e : Piece x₀ C.surface) {a : ℝ} (ha : a = 1 ∨ a = -1),
      C.side (show a ≠ 0 by rcases ha with rfl | rfl <;> norm_num) e = v →
        ∃ w, Piece.lift L w = farEnd a e := fun e a ha he => by
    obtain ⟨y, hy, d, rfl⟩ := e.exists_of
    rw [C.side_of, eq_comm, Piece.of_eq_of_iff] at he
    obtain ⟨η, hη, hd⟩ := he
    have hzc : C.collar (⟨y, hy⟩, a) ∈ cutSet C.collar := by
      rintro ⟨q, hq, eq⟩
      rw [C.isOpenEmbedding.injective eq] at hq
      rcases ha with rfl | rfl <;> simp at hq
    obtain ⟨η', hη', hh⟩ := exists_pushed C η hη hx hzc
    have hP := mem_piece_of_path (mem_connectedComponentIn hx) η' hη'
    let z : ↥(piece C x) := ⟨C.collar (⟨y, hy⟩, a), η'.target ▸ hP 1⟩
    have hzb : z ∈ Canon.manifoldBoundary 3 ↥(piece C x) := by
      rw [hbd]
      exact ⟨(⟨y, hy⟩, a), ha, rfl⟩
    let P : Path (pieceBase hx) z := ⟨⟨fun t => ⟨η' t, hP t⟩, η'.continuous.subtype_mk _⟩,
      Subtype.ext η'.source, Subtype.ext η'.target⟩
    refine ⟨Piece.of hzb (qmk P), ?_⟩
    rw [Piece.lift_of]
    show farEnd (height z hzb) _ = _
    rw [show height z hzb = a from congrArg Prod.snd (hcoord hzb rfl)]
    congr 1
    show C.collarLabelling.toFun _ _ _ = _
    refine (collarLabelling_eq _ _ (⟨y, hy⟩, a) rfl).trans ?_
    congr 1
    rw [Path.Homotopic.Quotient.cast_rfl_rfl, ← Path.Homotopic.Quotient.mk_map,
      show P.map continuous_subtype_val = η' from Path.ext rfl,
      Path.Homotopic.Quotient.eq.2 hh, ← hd, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
  refine ⟨Piece.lift L, fun w => ?_, fun w w' hww => ?_, fun a ha => ?_,
    fun g w => Piece.lift_smul L g w⟩
  · obtain ⟨z, h, p, rfl⟩ := w.exists_of
    rw [Piece.lift_of]
    show (C.graph x₀).Adj v (farEnd (height z h) (edge z h p))
    unfold farEnd
    split
    · rename_i hp
      rw [← (hedge z h p).1 hp]
      exact (C.adj_ends hloc _).symm
    · rename_i hp
      rw [← (hedge z h p).2 hp]
      exact C.adj_ends hloc _
  · obtain ⟨z, h, p, rfl⟩ := w.exists_of
    obtain ⟨z', h', p', rfl⟩ := w'.exists_of
    rw [Piece.lift_of, Piece.lift_of] at hww
    change farEnd (height z h) (edge z h p) = farEnd (height z' h') (edge z' h' p') at hww
    have hsame : edge z h p = edge z' h' p' ∧ height z h = height z' h' := by
      unfold farEnd at hww
      rcases hpm z h with e | e <;> rcases hpm z' h' with e' | e' <;> rw [e, e'] at hww <;>
        norm_num at hww
      · exact ⟨C.ends_injective hloc hww (((hedge z h p).1 (by rw [e]; norm_num)).trans
          ((hedge z' h' p').1 (by rw [e']; norm_num)).symm), e.trans e'.symm⟩
      · exact absurd ⟨hww, ((hedge z h p).1 (by rw [e]; norm_num)).trans
          ((hedge z' h' p').2 (by rw [e']; norm_num)).symm⟩ (C.minus_ne_plus hloc _ _)
      · exact absurd ⟨((hedge z h p).2 (by rw [e]; norm_num)).trans
          ((hedge z' h' p').1 (by rw [e']; norm_num)).symm, hww⟩ (C.minus_ne_plus hloc _ _)
      · exact ⟨C.ends_injective hloc (((hedge z h p).2 (by rw [e]; norm_num)).trans
          ((hedge z' h' p').2 (by rw [e']; norm_num)).symm) hww, e.trans e'.symm⟩
    obtain ⟨⟨s, a⟩, ha, hs⟩ := hz h
    obtain ⟨⟨s', a'⟩, ha', hs'⟩ := hz h'
    obtain ⟨he, hh⟩ := hsame
    have ea : height z h = a := congrArg Prod.snd (hcoord h hs)
    have ea' : height z' h' = a' := congrArg Prod.snd (hcoord h' hs')
    obtain rfl : a' = a := ea'.symm.trans (hh.symm.trans ea)
    simp only [edge, collarLabelling_eq _ _ _ hs, collarLabelling_eq _ _ _ hs',
      Piece.of_eq_of_iff] at he
    obtain ⟨η, hη, he⟩ := he
    -- the path in the surface at the height of the two points
    let ηS : Path s s' := ⟨⟨fun t => ⟨η t, hη t⟩, η.continuous.subtype_mk _⟩,
      Subtype.ext η.source, Subtype.ext η.target⟩
    let l : Path (z : M) (z' : M) :=
      ((ηS.prod (Path.refl a')).map C.isOpenEmbedding.continuous).cast hs.symm hs'.symm
    have hlcut : ∀ t, l t ∈ cutSet C.collar := fun t => by
      rintro ⟨q, hq, eq⟩
      have : q = (ηS t, a') := C.isOpenEmbedding.injective eq
      rw [this] at hq
      rcases ha with ha | ha <;> simp only at ha <;> simp [ha] at hq
    have hlP := mem_piece_of_path z.2 l hlcut
    let L' : Path z z' := ⟨⟨fun t => ⟨l t, hlP t⟩, l.continuous.subtype_mk _⟩,
      Subtype.ext l.source, Subtype.ext l.target⟩
    refine Piece.of_eq_of_iff.2 ⟨L', fun t => ?_, eq_of_map_eq hinj _ _ ?_⟩
    · rw [hbd]
      exact ⟨(ηS t, a'), ha', rfl⟩
    have key := C.out_trans_collar (ηS.prod (Path.refl a'))
    rw [show (ηS.prod (Path.refl a')).map continuous_fst = ηS from Path.ext rfl,
      show ηS.map continuous_subtype_val = η from Path.ext rfl] at key
    have he' := congrArg (fun r => r.trans (C.out s' a')) he
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl] at he'
    rw [← key, ← Path.Homotopic.Quotient.trans_assoc (C.out s a').symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans] at he'
    refine trans_left_cancel (qmk γ) ?_
    refine cast_right_injective hs' (he'.trans ?_)
    induction p using Path.Homotopic.Quotient.ind with | mk q => ?_
    simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map]
    rw [show (q.trans L').map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(piece C x), M)).continuous =
      (q.map continuous_subtype_val).trans (L'.map continuous_subtype_val) from
        Path.map_trans _ _ _,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans]
    exact cast_trans_cast _ _ _ _ hs hs' (congrArg qmk (Path.ext rfl))
  · obtain ⟨e, he⟩ | ⟨e, he⟩ := (C.graph_adj_iff hloc).1 ha
    · obtain ⟨w, hw⟩ := hsurj e (a := -1) (.inr rfl) he.1
      exact ⟨w, hw.trans (by rw [farEnd, if_neg (by norm_num)]; exact he.2)⟩
    · obtain ⟨w, hw⟩ := hsurj e (a := 1) (.inl rfl) he.2
      exact ⟨w, hw.trans (by simpa [farEnd] using he.1)⟩

end LowDimensionalTopology.Chambers

end
