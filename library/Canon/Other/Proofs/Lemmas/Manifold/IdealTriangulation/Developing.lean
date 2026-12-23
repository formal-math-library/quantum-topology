import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.SideProgress
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.TriangleSymmetry
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Developing maps of crossing coverings

A position in the plane for every cusp of a crossing covering gives a developing map: on each
sheet over each face it is the straightened face followed by the affine map to the positions of
the three corners. It is continuous, and at the ends of a lift of an arc it tends to the positions
of the cusps. If the positions are on the unit circle and the straight triangles of a set of
sheets closed under crossing have disjoint interiors, meeting sides only as glued, then it maps
the part of the covering on these sheets injectively into the open disc.
-/

noncomputable section

open scoped Topology
open Set Filter Metric

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} {T : IdealTriangulation S} {A : Type*}
  {w : Fin T.numFaces → Fin 3 → Equiv.Perm A} (pos : T.Cusp w → ℂ) (e₀ : ℝ)

/-- The position of the corner `n` of a sheet over a face. -/
def cornerPos (f : Fin T.numFaces) (a : A) (n : Fin 3) : ℂ := pos (T.cuspMk w f n a)

/-- The affine map from the standard triangle to the triangle of the positions of the corners of
a sheet over a face. -/
def devAffine (f : Fin T.numFaces) (a : A) (z : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  stdTriangleCoord 0 z • cornerPos pos f a 0 + stdTriangleCoord 1 z • cornerPos pos f a 1 +
    stdTriangleCoord 2 z • cornerPos pos f a 2

/-- The developing map on one sheet over one face, straightened outside the margin `e₀`. -/
def devPiece (f : Fin T.numFaces) (a : A) (z : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  devAffine pos f a (T.straighten e₀ f z)

/-- The map on one piece is continuous. -/
lemma continuous_devPiece (f : Fin T.numFaces) (a : A) : Continuous (devPiece pos e₀ f a) := by
  refine Continuous.comp ?_ (T.continuous_straighten e₀ f)
  exact (((continuous_stdTriangleCoord 0).smul continuous_const).add
    ((continuous_stdTriangleCoord 1).smul continuous_const)).add
    ((continuous_stdTriangleCoord 2).smul continuous_const)

/-- Inside the margin the map on one piece is affine. -/
lemma devPiece_eq_devAffine {e₀ : ℝ} (he : 0 < e₀) (f : Fin T.numFaces) (a : A)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : ∀ j, e₀ ≤ stdTriangleCoord j z) :
    devPiece pos e₀ f a z = devAffine pos f a z := by
  rw [devPiece, T.straighten_eq_self he f hz]

/-- On a side the affine map interpolates between the two ends. -/
lemma devAffine_sidePath (f : Fin T.numFaces) (a : A) (k : Fin 3) (s : ℝ) :
    devAffine pos f a (sidePath k s) =
      (1 - s) • cornerPos pos f a k + s • cornerPos pos f a (k + 1) := by
  fin_cases k <;> simp [devAffine, stdTriangleCoord_sidePath, Fin.add_def] <;> ring

/-- The two sheets at a side give one value on it. -/
lemma devPiece_side_eq (f g : Fin T.numFaces) (a b : A) (k l : Fin 3) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hside : T.side f k = T.side g l)
    (hw : w f k a = w g l b) (hparam : T.sideParam f k s = T.sideParam g l t) :
    devPiece pos e₀ f a (sidePath k s) = devPiece pos e₀ g b (sidePath l t) := by
  rw [devPiece, devPiece, T.straighten_sidePath e₀ f k hs, T.straighten_sidePath e₀ g l ht,
    devAffine_sidePath, devAffine_sidePath, T.sideProgress_eq f k hs, T.sideProgress_eq g l ht]
  have hend : ∀ n m, (n = k ∨ n = k + 1) → (m = l ∨ m = l + 1) →
      T.sideEnd f k n = T.sideEnd g l m → cornerPos pos f a n = cornerPos pos g b m :=
    fun n m hn hm he => congrArg pos (Quot.sound ⟨k, l, hn, hm, hside, he, hw⟩)
  have hk : k + 1 ≠ k := (show ∀ j : Fin 3, j + 1 ≠ j by decide) k
  have hl : l + 1 ≠ l := (show ∀ j : Fin 3, j + 1 ≠ j by decide) l
  simp only [sideEnd] at hend
  rcases (T.sideParam_bijOn_and_ends f k).2 with ⟨a₀, a₁⟩ | ⟨a₀, a₁⟩ <;>
    rcases (T.sideParam_bijOn_and_ends g l).2 with ⟨b₀, b₁⟩ | ⟨b₀, b₁⟩
  · rw [hend k l (.inl rfl) (.inl rfl) (by simp [a₀, b₀]),
      hend (k + 1) (l + 1) (.inr rfl) (.inr rfl) (by simp [hk, hl, a₁, b₁])]
    simp [a₀, b₀, hparam]
  · rw [hend k (l + 1) (.inl rfl) (.inr rfl) (by simp [hl, a₀, b₁]),
      hend (k + 1) l (.inr rfl) (.inl rfl) (by simp [hk, a₁, b₀])]
    simp [a₀, b₀, hparam]
    ring
  · rw [hend k (l + 1) (.inl rfl) (.inr rfl) (by simp [hl, a₀, b₁]),
      hend (k + 1) l (.inr rfl) (.inl rfl) (by simp [hk, a₁, b₀])]
    simp [a₀, b₀, hparam]
    ring
  · rw [hend k l (.inl rfl) (.inl rfl) (by simp [a₀, b₀]),
      hend (k + 1) (l + 1) (.inr rfl) (.inr rfl) (by simp [hk, hl, a₁, b₁])]
    simp [a₀, b₀, hparam]

variable [TopologicalSpace A] [DiscreteTopology A]

/-- The point `e` of the covering lies in the sheet `a` over the face `f` at the point `z` of the
triangle: read in the face, or on a side in the star of its edge. -/
def InPiece (e : T.CrossingSpace w) (f : Fin T.numFaces) (z : EuclideanSpace ℝ (Fin 2)) (a : A) :
    Prop :=
  z ∈ stdTriangle ∧ T.face f z = (T.crossingProj w e).1 ∧
    ((z ∈ stdTriangleInterior ∧ T.sheet w (.inl f) e = a) ∨
      ∃ k, z ∈ stdTriangleSide k ∧ T.sheet w (.inr (T.side f k)) e = w f k a)

variable {pos e₀}

/-- Every preimage of the point below is in one piece. -/
lemma exists_inPiece_of_face_eq {e : T.CrossingSpace w} {f : Fin T.numFaces}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ stdTriangle)
    (hzx : T.face f z = (T.crossingProj w e).1) : ∃ a, InPiece e f z a := by
  rcases mem_stdTriangle_cases hz with hi | ⟨k, hk⟩ | ⟨n, rfl⟩
  · exact ⟨_, hz, hzx, .inl ⟨hi, rfl⟩⟩
  · exact ⟨(w f k)⁻¹ (T.sheet w (.inr (T.side f k)) e), hz, hzx, .inr ⟨k, hk, by simp⟩⟩
  · exact ((T.crossingProj w e).2 (hzx ▸ T.face_vertex_mem_marked f n)).elim

/-- Every point of the covering is in some piece. -/
lemma exists_inPiece (e : T.CrossingSpace w) : ∃ f z a, InPiece e f z a := by
  obtain ⟨f, z, hz, hzx⟩ :=
    (T.mem_marked_or_exists_face (T.crossingProj w e).1).resolve_left (T.crossingProj w e).2
  exact ⟨f, z, exists_inPiece_of_face_eq hz hzx⟩

/-- All pieces containing a point give it one value. -/
lemma InPiece.devPiece_eq {e : T.CrossingSpace w} {f g : Fin T.numFaces}
    {z y : EuclideanSpace ℝ (Fin 2)} {a b : A} (h : InPiece e f z a) (h' : InPiece e g y b) :
    devPiece pos e₀ f a z = devPiece pos e₀ g b y := by
  obtain ⟨hz, hzx, hzs⟩ := h
  obtain ⟨hy, hyx, hys⟩ := h'
  rcases hzs with ⟨hi, rfl⟩ | ⟨k, hk, ha⟩ <;> rcases hys with ⟨hi', rfl⟩ | ⟨l, hl, hb⟩
  · obtain ⟨rfl, rfl⟩ := T.eq_of_face_eq_interior hz hi' (hzx.trans hyx.symm)
    rfl
  · exact (disjoint_left.1 (T.edge_face_disjoint _ f) ((T.face_side g l).mapsTo hl)
      ⟨z, hi, hzx.trans hyx.symm⟩).elim
  · exact (disjoint_left.1 (T.edge_face_disjoint _ g) ((T.face_side f k).mapsTo hk)
      ⟨y, hi', hyx.trans hzx.symm⟩).elim
  · have hside : T.side f k = T.side g l := by_contra fun hne =>
      disjoint_left.1 (T.edge_disjoint hne) ((T.face_side f k).mapsTo hk)
        ((hzx.trans hyx.symm) ▸ (T.face_side g l).mapsTo hl)
    rw [← sidePath_image] at hk hl
    obtain ⟨s, hs, rfl⟩ := hk
    obtain ⟨t, ht, rfl⟩ := hl
    refine devPiece_side_eq pos e₀ f g a b k l (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht)
      hside (ha.symm.trans (hside ▸ hb)) ?_
    refine (T.edge (T.side f k)).injOn ((T.sideParam_bijOn_and_ends f k).1.mapsTo hs)
      ((T.sideParam_bijOn_and_ends g l).1.mapsTo ht) ?_
    rw [T.edge_sideParam f k (Ioo_subset_Icc_self hs), hzx, ← hyx, hside,
      T.edge_sideParam g l (Ioo_subset_Icc_self ht)]

variable (pos e₀)

/-- The developing map for the positions `pos`, straightened outside the margin `e₀`. -/
def devMap (e : T.CrossingSpace w) : ℂ :=
  devPiece pos e₀ (exists_inPiece e).choose (exists_inPiece e).choose_spec.choose_spec.choose
    (exists_inPiece e).choose_spec.choose

variable {pos e₀}

/-- The developing map on a piece. -/
lemma devMap_eq {e : T.CrossingSpace w} {f : Fin T.numFaces} {z : EuclideanSpace ℝ (Fin 2)}
    {a : A} (h : InPiece e f z a) : devMap pos e₀ e = devPiece pos e₀ f a z :=
  (exists_inPiece e).choose_spec.choose_spec.choose_spec.devPiece_eq h

/-- Inside the margin of a face the developing map is affine in the coordinate of the face. -/
lemma devMap_eq_devAffine (he : 0 < e₀) {e : T.CrossingSpace w} {f : Fin T.numFaces}
    {z : EuclideanSpace ℝ (Fin 2)} (hzx : T.face f z = (T.crossingProj w e).1)
    (hz : ∀ j, e₀ ≤ stdTriangleCoord j z) :
    devMap pos e₀ e = devAffine pos f (T.sheet w (.inl f) e) z := by
  have hi : z ∈ stdTriangleInterior :=
    mem_stdTriangleInterior_iff_coord.2 fun j => he.trans_le (hz j)
  rw [devMap_eq (show InPiece e f z _ from ⟨stdTriangleInterior_subset hi, hzx, .inl ⟨hi, rfl⟩⟩),
    devPiece_eq_devAffine pos he f _ hz]

/-- The developing map is continuous. -/
theorem continuous_devMap : Continuous (devMap (T := T) (w := w) pos e₀) := by
  refine continuous_iff_continuousAt.2 fun e => tendsto_nhds.2 fun V hV heV => ?_
  have hproj :=
    ((continuous_subtype_val.comp (T.isCoveringMap_crossingProj w).continuous).continuousAt
    (x := e))
  have key : ∀ f : Fin T.numFaces, ∀ᶠ e' in 𝓝 e, ∀ y a',
      InPiece e' f y a' → devPiece pos e₀ f a' y ∈ V := by
    intro f
    have hU : ∀ z : {z : EuclideanSpace ℝ (Fin 2) // z ∈ stdTriangle ∧
        T.face f z = (T.crossingProj w e).1}, ∃ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U ∧
          (z : EuclideanSpace ℝ (Fin 2)) ∈ U ∧
          ∀ᶠ e' in 𝓝 e, ∀ y ∈ U, ∀ a', InPiece e' f y a' → devPiece pos e₀ f a' y ∈ V := by
      rintro ⟨z, hz, hzx⟩
      obtain ⟨a, hp⟩ := exists_inPiece_of_face_eq (e := e) hz hzx
      have hzV : devPiece pos e₀ f a z ∈ V := devMap_eq hp ▸ heV
      have hopen := (continuous_devPiece pos e₀ f a).isOpen_preimage V hV
      rcases hp.2.2 with ⟨hi, ha⟩ | ⟨k, hk, ha⟩
      · have hint : IsOpen stdTriangleInterior := interior_stdTriangle ▸ isOpen_interior
        refine ⟨_, hint.inter hopen, ⟨hi, hzV⟩, ?_⟩
        have hmem : (T.crossingProj w e).1 ∈ T.openFace f := ⟨z, hi, hzx⟩
        filter_upwards [T.eventually_sheet_eq w (c := .inl f) (e := e) hmem] with e' hs' y hy a' hp'
        rcases hp'.2.2 with ⟨-, hb⟩ | ⟨l, hl, -⟩
        · rw [← hb, hs', ha]
          exact hy.2
        · exact (disjoint_left.1 (T.edge_face_disjoint _ f) ((T.face_side f l).mapsTo hl)
            ⟨y, hy.1, rfl⟩).elim
      · let U : Set (EuclideanSpace ℝ (Fin 2)) :=
          (⋃ (j) (_ : j ≠ k), stdTriangleClosedSector j)ᶜ ∩ devPiece pos e₀ f a ⁻¹' V
        refine ⟨U, IsOpen.inter (isClosed_iUnion_of_finite fun j =>
          isClosed_iUnion_of_finite fun _ =>
            (isCompact_stdTriangleClosedSector j).isClosed).isOpen_compl hopen,
          ⟨?_, hzV⟩, ?_⟩
        · simp only [mem_compl_iff, mem_iUnion, not_exists]
          exact fun j hj hzj => hj (eq_of_mem_side_of_mem_closedSector hk hzj).symm
        have hmem : (T.crossingProj w e).1 ∈ T.edgeStar (T.side f k) :=
          .inl (hzx ▸ (T.face_side f k).mapsTo hk)
        filter_upwards [T.eventually_sheet_eq w (c := .inr (T.side f k)) (e := e) hmem]
          with e' hs' y hy a' hp'
        have huniq : ∀ j, y ∈ stdTriangleClosedSector j → j = k := fun j hj =>
          by_contra fun hne => hy.1 (mem_iUnion₂.2 ⟨j, hne, hj⟩)
        obtain ⟨n, hn⟩ := exists_mem_stdTriangleClosedSector hp'.1
        obtain rfl := huniq n hn
        suffices w f n a' = w f n a by
          rw [(w f n).injective this]
          exact hy.2
        rcases hp'.2.2 with ⟨hyi, hb⟩ | ⟨l, hl, hb⟩
        · rw [← hb, ← T.sheet_edgeStar w (hp'.2.1 ▸ mem_image_of_mem _
            (mem_stdTriangleSector_of_unique hyi hn huniq)), hs', ha]
        · obtain rfl := eq_of_mem_side_of_mem_closedSector hl hn
          rw [← hb, hs', ha]
    choose U hUo hzU hev using hU
    let K := stdTriangle \ ⋃ z, U z
    have hK : IsCompact K := isCompact_stdTriangle.diff (isOpen_iUnion hUo)
    have hKx : (T.crossingProj w e).1 ∉ T.face f '' K := by
      rintro ⟨z, ⟨hz, hzU'⟩, hzx⟩
      exact hzU' (mem_iUnion.2 ⟨⟨z, hz, hzx⟩, hzU _⟩)
    have hfin : Finite {z : EuclideanSpace ℝ (Fin 2) // z ∈ stdTriangle ∧
        T.face f z = (T.crossingProj w e).1} := by
      refine Set.finite_coe_iff.2 ?_
      have hsub : {z | z ∈ stdTriangle ∧ T.face f z = (T.crossingProj w e).1} ⊆
          {z | z ∈ stdTriangleInterior ∧ T.face f z = (T.crossingProj w e).1} ∪
            ⋃ k, {z | z ∈ stdTriangleSide k ∧ T.face f z = (T.crossingProj w e).1} := by
        rintro z ⟨hz, hzx⟩
        rcases mem_stdTriangle_cases hz with hi | ⟨k, hk⟩ | ⟨n, rfl⟩
        · exact .inl ⟨hi, hzx⟩
        · exact .inr (mem_iUnion.2 ⟨k, hk, hzx⟩)
        · exact ((T.crossingProj w e).2 (hzx ▸ T.face_vertex_mem_marked f n)).elim
      refine (Set.Finite.union ?_ (Set.finite_iUnion fun k => ?_)).subset hsub
      · exact Set.Subsingleton.finite fun y hy z hz =>
            T.face_injOn f hy.1 hz.1 (hy.2.trans hz.2.symm)
      · exact Set.Subsingleton.finite fun y hy z hz =>
          (T.face_side f k).injOn hy.1 hz.1 (hy.2.trans hz.2.symm)
    have hKc : IsClosed (T.face f '' K) :=
      (hK.image_of_continuousOn ((T.face_continuousOn f).mono sdiff_subset)).isClosed
    filter_upwards [hproj.preimage_mem_nhds (hKc.isOpen_compl.mem_nhds hKx), eventually_all.2 hev]
      with e' he' hall y a' hp
    obtain ⟨z, hyz⟩ := mem_iUnion.1 (by_contra fun h => he' ⟨y, ⟨hp.1, h⟩, hp.2.1⟩)
    exact hall z y hyz a' hp
  filter_upwards [eventually_all.2 key] with e' he'
  obtain ⟨f, z, a, hp⟩ := exists_inPiece e'
  show devMap pos e₀ e' ∈ V
  exact devMap_eq hp ▸ he' f z a hp

/-- At the ends of a lift of a path to marked points the developing map tends to the positions of
the cusps. -/
theorem tendsto_devMap_end {X : Type*} {γ : X → S.carrier} {G : X → T.CrossingSpace w}
    {c : T.Cusp w} {l : Filter X} {v : S.carrier} (hv : v ∈ S.marked) (hγ : Tendsto γ l (𝓝 v))
    (hp : ∀ᶠ s in l, (T.crossingProj w (G s)).1 = γ s) (hc : ∀ᶠ s in l, T.HasCusp w (G s) c)
    (hpos : ∀ x, ‖pos x‖ = 1) :
    Tendsto (fun s => devMap pos e₀ (G s)) l (𝓝 (pos c)) := by
  refine Metric.tendsto_nhds.2 fun r hr => ?_
  choose ε hε₀ hε using fun p : Fin T.numFaces × Fin 3 =>
    T.exists_coord_straighten_gt e₀ p.1 p.2 (show 0 < r / 3 by positivity)
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, (∀ p, δ ∈ Ioo 0 (ε p)) ∧ δ ∈ Ioo 0 T.depth :=
    (eventually_all.2 fun p => Ioo_mem_nhdsGT (hε₀ p)).and
      (Ioo_mem_nhdsGT T.isSmallDepth_depth.1)
  obtain ⟨δ, hδε, hδ, hδd⟩ := hsmall.exists
  filter_upwards [hp, hc, hγ.eventually ((T.isOpen_cuspNhd δ v).mem_nhds (T.mem_cuspNhd hδ hv))]
    with s hs hcs hsv
  obtain ⟨⟨⟨f, n⟩, a⟩, hq⟩ :=
    exists_inCorner (hs ▸ hsv : (T.crossingProj w (G s)).1 ∈ T.cuspNhd δ v)
  have hqd : T.InCorner w T.depth (G s) ((f, n), a) := by
    obtain ⟨z, hz, hn, h⟩ := hq
    exact ⟨z, hz, (sub_le_sub_left hδd.le _).trans_lt hn, h⟩
  obtain rfl := cusp_unique hcs ⟨_, hqd, rfl⟩
  obtain ⟨z, hz, hn, h⟩ := hq
  dsimp only at hz hn h
  have hzt : z ∈ stdTriangle := by
    rcases h with ⟨hi, -⟩ | ⟨k, hk, -⟩
    exacts [stdTriangleInterior_subset hi, stdTriangleSide_subset k hk]
  rw [devMap_eq (show InPiece (G s) f z a from ⟨hzt, hz, h⟩), dist_eq_norm]
  set y := T.straighten e₀ f z
  have hy : 1 - r / 3 < stdTriangleCoord n y :=
    hε (f, n) z hzt ((sub_le_sub_left (hδε _).2.le _).trans_lt hn)
  have hnn := mem_stdTriangle_iff_coord.1 (T.straighten_mem_stdTriangle e₀ f hzt)
  have hsum := sum_stdTriangleCoord y
  show ‖devAffine pos f a y - cornerPos pos f a n‖ < r
  have split : devAffine pos f a y - cornerPos pos f a n =
      stdTriangleCoord 0 y • (cornerPos pos f a 0 - cornerPos pos f a n) +
        stdTriangleCoord 1 y • (cornerPos pos f a 1 - cornerPos pos f a n) +
        stdTriangleCoord 2 y • (cornerPos pos f a 2 - cornerPos pos f a n) := by
    simp only [devAffine, smul_sub]
    rw [show stdTriangleCoord 0 y = 1 - stdTriangleCoord 1 y - stdTriangleCoord 2 y by linarith]
    simp only [sub_smul, one_smul]
    ring
  rw [split]
  have hb : ∀ j, ‖stdTriangleCoord j y • (cornerPos pos f a j - cornerPos pos f a n)‖ ≤
      if j = n then 0 else 2 * stdTriangleCoord j y := fun j => by
    split_ifs with h'
    · simp [h']
    · rw [norm_smul, Real.norm_of_nonneg (hnn j), mul_comm 2]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (hnn j)
      rw [cornerPos, cornerPos, hpos, hpos]
      norm_num
  refine (norm_add₃_le).trans_lt ?_
  have := hb 0; have := hb 1; have := hb 2
  have := hnn 0; have := hnn 1; have := hnn 2
  fin_cases n <;> simp at * <;> linarith

/-- A condition on positions: they are on the unit circle, two corners of a sheet in `N` have
different positions, and the straight triangles of the sheets in `N` meet only as glued. -/
structure IsStraightTiling (pos : T.Cusp w → ℂ) (N : Fin T.numFaces → A → Prop) : Prop where
  norm_pos : ∀ c, ‖pos c‖ = 1
  cross : ∀ f g k l a b, T.side f k = T.side g l → w f k a = w g l b → N f a → N g b
  affine_injOn : ∀ f a, N f a → InjOn (devAffine pos f a) stdTriangle
  triangle_disjoint : ∀ f g a b, N f a → N g b → ∀ z ∈ stdTriangleInterior,
    ∀ y ∈ stdTriangleInterior, devAffine pos f a z = devAffine pos g b y → f = g ∧ a = b
  triangle_side : ∀ f g a b, N f a → N g b → ∀ z ∈ stdTriangleInterior, ∀ l,
    ∀ y ∈ stdTriangleSide l, devAffine pos f a z ≠ devAffine pos g b y
  side_meet : ∀ f g k l a b, N f a → N g b → ∀ z ∈ stdTriangleSide k, ∀ y ∈ stdTriangleSide l,
    devAffine pos f a z = devAffine pos g b y → T.side f k = T.side g l ∧ w f k a = w g l b

variable (pos) in
/-- The part of the covering on the sheets in `N`. -/
def devDomain (N : Fin T.numFaces → A → Prop) : Set (T.CrossingSpace w) :=
  {e | ∃ f z a, InPiece e f z a ∧ N f a}

/-- A point on the sheets in `N` has all its pieces there. -/
lemma IsStraightTiling.mem_domain {N : Fin T.numFaces → A → Prop} (h : IsStraightTiling pos N)
    {e : T.CrossingSpace w} (he : e ∈ devDomain N) {f : Fin T.numFaces}
    {z : EuclideanSpace ℝ (Fin 2)} {a : A} (hp : InPiece e f z a) : N f a := by
  obtain ⟨g, y, b, hq, hN⟩ := he
  obtain ⟨hz, hzx, hzs⟩ := hp
  obtain ⟨hy, hyx, hys⟩ := hq
  rcases hzs with ⟨hi, rfl⟩ | ⟨k, hk, ha⟩ <;> rcases hys with ⟨hi', rfl⟩ | ⟨l, hl, hb⟩
  · obtain ⟨rfl, rfl⟩ := T.eq_of_face_eq_interior hz hi' (hzx.trans hyx.symm)
    exact hN
  · exact (disjoint_left.1 (T.edge_face_disjoint _ f) ((T.face_side g l).mapsTo hl)
      ⟨z, hi, hzx.trans hyx.symm⟩).elim
  · exact (disjoint_left.1 (T.edge_face_disjoint _ g) ((T.face_side f k).mapsTo hk)
      ⟨y, hi', hyx.trans hzx.symm⟩).elim
  · have hside : T.side g l = T.side f k := by_contra fun hne =>
      disjoint_left.1 (T.edge_disjoint hne) ((T.face_side g l).mapsTo hl)
        ((hyx.trans hzx.symm) ▸ (T.face_side f k).mapsTo hk)
    exact h.cross g f l k b a hside (hb.symm.trans (hside ▸ ha)) hN

/-- A point on the sheets in `N` has all its nearby points on them: with `cross`, membership is
decided by the sheet in a chart. -/
lemma IsStraightTiling.eventually_mem_domain_iff {N : Fin T.numFaces → A → Prop}
    (h : IsStraightTiling pos N) (e : T.CrossingSpace w) :
    ∀ᶠ e' in 𝓝 e, (e' ∈ devDomain N ↔ e ∈ devDomain N) := by
  have hface : ∀ {e' : T.CrossingSpace w} {f}, (T.crossingProj w e').1 ∈ T.openFace f →
      (e' ∈ devDomain N ↔ N f (T.sheet w (.inl f) e')) := by
    rintro e' f ⟨z, hz, hzx⟩
    have hp : InPiece e' f z (T.sheet w (.inl f) e') :=
      ⟨stdTriangleInterior_subset hz, hzx, .inl ⟨hz, rfl⟩⟩
    exact ⟨fun he => h.mem_domain he hp, fun hN => ⟨f, z, _, hp, hN⟩⟩
  have hstar : ∀ {e' : T.CrossingSpace w} (f k),
      (T.crossingProj w e').1 ∈ T.edgeStar (T.side f k) →
      (e' ∈ devDomain N ↔ N f ((w f k)⁻¹ (T.sheet w (.inr (T.side f k)) e'))) := by
    intro e' f k hx
    obtain ⟨g, l, z, b, hp, hgl, hb⟩ : ∃ g l z b, InPiece e' g z b ∧ T.side g l = T.side f k ∧
        w g l b = T.sheet w (.inr (T.side f k)) e' := by
      simp only [edgeStar, mem_union, mem_iUnion] at hx
      rcases hx with hx | ⟨⟨g, l⟩, hgl, hx⟩
      · obtain ⟨z, hz, hzx⟩ := (T.face_side f k).surjOn hx
        exact ⟨f, k, z, _, ⟨stdTriangleSide_subset k hz, hzx, .inr ⟨k, hz, by simp⟩⟩, rfl,
          Equiv.apply_symm_apply _ _⟩
      · have hs := T.sheet_edgeStar w hx
        rw [hgl] at hs
        obtain ⟨z, hz, hzx⟩ := hx
        exact ⟨g, l, z, _, ⟨stdTriangleInterior_subset hz.1, hzx, .inl ⟨hz.1, rfl⟩⟩, hgl, hs.symm⟩
    have hw : w g l b = w f k ((w f k)⁻¹ (T.sheet w (.inr (T.side f k)) e')) := by simp [hb]
    exact ⟨fun he => h.cross g f l k _ _ hgl hw (h.mem_domain he hp),
      fun hN => ⟨g, z, b, hp, h.cross f g k l _ _ hgl.symm hw.symm hN⟩⟩
  have hproj :=
    (continuous_subtype_val.comp (T.isCoveringMap_crossingProj w).continuous).continuousAt
    (x := e)
  rcases T.exists_mem_openFace_or_edgeStar (T.crossingProj w e).2 with ⟨f, hf⟩ | ⟨i, hi⟩
  · filter_upwards [hproj.preimage_mem_nhds ((T.isOpen_openFace f).mem_nhds hf),
      T.eventually_sheet_eq w (c := .inl f) (e := e) hf] with e' he' hs
    rw [hface he', hface hf, hs]
  · obtain ⟨⟨f, k⟩, rfl⟩ := T.exists_side_eq i
    filter_upwards [hproj.preimage_mem_nhds ((T.isOpen_edgeStar _).mem_nhds hi),
      T.eventually_sheet_eq w (c := .inr (T.side f k)) (e := e) hi] with e' he' hs
    rw [hstar f k he', hstar f k hi, hs]

/-- A connected piece of the covering which meets the sheets in `N` lies on them. -/
theorem IsStraightTiling.mem_domain_of_isPreconnected {N : Fin T.numFaces → A → Prop}
    (h : IsStraightTiling pos N) {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {g : X → T.CrossingSpace w} (hg : ContinuousOn g s) {x y : X}
    (hx : x ∈ s) (hy : y ∈ s) (hN : g x ∈ devDomain N) : g y ∈ devDomain N := by
  classical
  have := hs.constant (f := fun z => decide (g z ∈ devDomain N)) (fun z hz => by
    refine (Filter.tendsto_congr' ?_).2 tendsto_const_nhds
    exact ((hg z hz).eventually (h.eventually_mem_domain_iff (g z))).mono fun _ hz' => by
      simp only [hz']) hx hy
  simpa [hN] using this.symm

/-- The sheets in `N` develop into the open disc. -/
theorem IsStraightTiling.devMap_mem_ball {N : Fin T.numFaces → A → Prop}
    (h : IsStraightTiling pos N) {e : T.CrossingSpace w} (he : e ∈ devDomain N) :
    devMap pos e₀ e ∈ ball (0 : ℂ) 1 := by
  obtain ⟨f, z, a, hp, hN⟩ := he
  rw [devMap_eq hp]
  set y := T.straighten e₀ f z with hydef
  have hy := T.straighten_mem_stdTriangle e₀ f hp.1
  have hv : ∀ n, y ≠ stdTriangleVertex n := fun n hyn => by
    rw [hydef, ← T.straighten_vertex e₀ f n] at hyn
    have := T.straighten_injOn e₀ f hp.1 (stdTriangleVertex_mem n) hyn
    exact (T.crossingProj w e).2 (hp.2.1 ▸ this ▸ T.face_vertex_mem_marked f n)
  have hinj := h.affine_injOn f a hN
  have hne : ∀ i j : Fin 3, i ≠ j → cornerPos pos f a i ≠ cornerPos pos f a j := by
    intro i j hij heq
    have hval : ∀ n, devAffine pos f a (stdTriangleVertex n) = cornerPos pos f a n := fun n => by
      fin_cases n <;> simp [devAffine, stdTriangleCoord_vertex]
    exact hij (injective_stdTriangleVertex (hinj (stdTriangleVertex_mem i) (stdTriangleVertex_mem j)
      (by rw [hval, hval, heq])))
  have hn : ∀ n, ‖cornerPos pos f a n‖ ≤ 1 := fun n => (h.norm_pos _).le
  have hnn : ∀ i, 0 ≤ stdTriangleCoord i y := mem_stdTriangle_iff_coord.1 hy
  have hsum := sum_stdTriangleCoord y
  have hlt : ∀ j, stdTriangleCoord j y < 1 := fun j => by
    by_contra hge
    refine hv j (eq_of_stdTriangleCoord_eq fun i => ?_)
    have := hnn 0; have := hnn 1; have := hnn 2
    rw [stdTriangleCoord_vertex]
    fin_cases i <;> fin_cases j <;> simp at hge ⊢ <;> linarith
  rw [mem_ball_zero_iff]
  show ‖devAffine pos f a y‖ < 1
  -- split off a coordinate that is neither zero nor one
  obtain ⟨j, hj⟩ : ∃ j, 0 < stdTriangleCoord j y := by
    by_contra! hle
    linarith [hle 0, hle 1, hle 2]
  set t := stdTriangleCoord j y with ht
  have ht1 : t < 1 := hlt j
  let u : ℂ := (stdTriangleCoord (j + 1) y / (1 - t)) • cornerPos pos f a (j + 1) +
    (stdTriangleCoord (j + 2) y / (1 - t)) • cornerPos pos f a (j + 2)
  have hsum' : t + stdTriangleCoord (j + 1) y + stdTriangleCoord (j + 2) y = 1 := by
    fin_cases j <;> simp [Fin.add_def, t] <;> linarith
  have hu : ‖u‖ ≤ 1 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg (hnn _) (by linarith)),
      Real.norm_of_nonneg (div_nonneg (hnn _) (by linarith))]
    refine (add_le_add (mul_le_of_le_one_right (div_nonneg (hnn _) (by linarith)) (hn _))
      (mul_le_of_le_one_right (div_nonneg (hnn _) (by linarith)) (hn _))).trans ?_
    rw [← add_div, div_le_one (by linarith)]
    linarith
  have hd : devAffine pos f a y = t • cornerPos pos f a j + (1 - t) • u := by
    have h1t : (1 - t) ≠ 0 := by linarith
    simp only [u, smul_add, smul_smul, mul_div_cancel₀ _ h1t]
    fin_cases j <;> simp [devAffine, Fin.add_def, t] <;> ring
  rw [hd]
  refine norm_combo_lt_of_ne (hn j) hu (fun heq => ?_) hj (by linarith) (by ring)
  have hju : 1 ≤ ‖u‖ := heq ▸ (h.norm_pos _).ge
  have j₁ : j + 1 ≠ j ∧ j + 2 ≠ j ∧ j + 1 ≠ j + 2 :=
    (show ∀ i : Fin 3, i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 1 ≠ i + 2 by decide) j
  rcases (hnn (j + 1)).eq_or_lt with h0 | h0
  · refine hne (j + 2) j j₁.2.1 ?_
    rw [heq]
    simp only [u, ← h0, zero_div, zero_smul, zero_add]
    rw [show stdTriangleCoord (j + 2) y = 1 - t by linarith, div_self (by linarith), one_smul]
  rcases (hnn (j + 2)).eq_or_lt with h1 | h1
  · refine hne (j + 1) j j₁.1 ?_
    rw [heq]
    simp only [u, ← h1, zero_div, zero_smul, add_zero]
    rw [show stdTriangleCoord (j + 1) y = 1 - t by linarith, div_self (by linarith), one_smul]
  refine absurd hju (not_le.2 (norm_combo_lt_of_ne (hn _) (hn _) (hne _ _ j₁.2.2)
    (div_pos h0 (by linarith)) (div_pos h1 (by linarith)) ?_))
  rw [← add_div, div_eq_one_iff_eq (by linarith : (1 : ℝ) - t ≠ 0)]
  linarith

/-- The developing map is injective on the sheets in `N`. -/
theorem IsStraightTiling.injOn_devMap {N : Fin T.numFaces → A → Prop}
    (h : IsStraightTiling pos N) : InjOn (devMap (T := T) (w := w) pos e₀) (devDomain N) := by
  intro e he e' he' heq
  obtain ⟨f, z, a, hp, hNa⟩ := id he
  obtain ⟨g, y, b, hq, hNb⟩ := id he'
  rw [devMap_eq hp, devMap_eq hq] at heq
  have hside : ∀ {e : T.CrossingSpace w} {f z a}, InPiece e f z a → ∀ {k}, z ∈ stdTriangleSide k →
      T.sheet w (.inr (T.side f k)) e = w f k a := by
    rintro e f z a ⟨-, -, ⟨hi, -⟩ | ⟨k', hk', hs⟩⟩ k hk
    · exact (disjoint_left.1 (T.edge_face_disjoint _ f) ((T.face_side f k).mapsTo hk)
        ⟨z, hi, rfl⟩).elim
    · obtain rfl : k' = k := by_contra fun hne =>
        disjoint_left.1 (disjoint_stdTriangleSide hne) hk' hk
      exact hs
  rcases hp.2.2 with ⟨hi, ha⟩ | ⟨k, hk, ha⟩ <;> rcases hq.2.2 with ⟨hi', hb⟩ | ⟨l, hl, hb⟩
  · have := T.straighten_mem_interior e₀ f hi
    have := T.straighten_mem_interior e₀ g hi'
    obtain ⟨rfl, rfl⟩ := h.triangle_disjoint f g a b hNa hNb _ (by assumption) _ (by assumption) heq
    obtain rfl := T.straighten_injOn e₀ f hp.1 hq.1
      (h.affine_injOn f a hNa (T.straighten_mem_stdTriangle e₀ f hp.1)
        (T.straighten_mem_stdTriangle e₀ f hq.1) heq)
    have hx : T.crossingProj w e = T.crossingProj w e' := Subtype.ext (hp.2.1.symm.trans hq.2.1)
    rw [← T.sheetPoint_sheet w (c := .inl f) (e := e) ⟨z, hi, hp.2.1⟩,
      ← T.sheetPoint_sheet w (c := .inl f) (e := e') ⟨z, hi, hq.2.1⟩, hx, ha, hb]
  · rw [← sidePath_image] at hl
    obtain ⟨t, ht, rfl⟩ := hl
    refine absurd ?_ (h.triangle_side f g a b hNa hNb _ (T.straighten_mem_interior e₀ f hi) l
      (T.straighten e₀ g (sidePath l t)) ?_)
    · exact heq
    · rw [T.straighten_sidePath e₀ g l (Ioo_subset_Icc_self ht)]
      exact sidePath_image l ▸ mem_image_of_mem _ ((T.sideProgress_spec g l).2.2.2.2 ht)
  · rw [← sidePath_image] at hk
    obtain ⟨t, ht, rfl⟩ := hk
    refine absurd ?_ (h.triangle_side g f b a hNb hNa _ (T.straighten_mem_interior e₀ g hi') k
      (T.straighten e₀ f (sidePath k t)) ?_)
    · exact heq.symm
    · rw [T.straighten_sidePath e₀ f k (Ioo_subset_Icc_self ht)]
      exact sidePath_image k ▸ mem_image_of_mem _ ((T.sideProgress_spec f k).2.2.2.2 ht)
  · have hsk : T.straighten e₀ f z ∈ stdTriangleSide k := by
      rw [← sidePath_image] at hk ⊢
      obtain ⟨t, ht, rfl⟩ := hk
      rw [T.straighten_sidePath e₀ f k (Ioo_subset_Icc_self ht)]
      exact mem_image_of_mem _ ((T.sideProgress_spec f k).2.2.2.2 ht)
    have hsl : T.straighten e₀ g y ∈ stdTriangleSide l := by
      rw [← sidePath_image] at hl ⊢
      obtain ⟨t, ht, rfl⟩ := hl
      rw [T.straighten_sidePath e₀ g l (Ioo_subset_Icc_self ht)]
      exact mem_image_of_mem _ ((T.sideProgress_spec g l).2.2.2.2 ht)
    obtain ⟨hsd, hw⟩ := h.side_meet f g k l a b hNa hNb _ hsk _ hsl heq
    have hxe : (T.crossingProj w e).1 ∈ (T.edge (T.side f k)).inner :=
      hp.2.1 ▸ (T.face_side f k).mapsTo hk
    -- the point of the second piece on the first face
    obtain ⟨y', hy', hy'x⟩ := (T.face_side f k).surjOn
      (show (T.crossingProj w e').1 ∈ (T.edge (T.side f k)).inner from
        hsd ▸ hq.2.1 ▸ (T.face_side g l).mapsTo hl)
    have hq' : InPiece e' f y' a := ⟨stdTriangleSide_subset k hy', hy'x,
      .inr ⟨k, hy', by rw [hsd, hb, hw]⟩⟩
    have : y' = z := by
      have hy'' : T.straighten e₀ f y' = T.straighten e₀ f z :=
        h.affine_injOn f a hNa (T.straighten_mem_stdTriangle e₀ f hq'.1)
          (T.straighten_mem_stdTriangle e₀ f hp.1) (((hq.devPiece_eq hq').symm).trans heq.symm)
      exact T.straighten_injOn e₀ f hq'.1 hp.1 hy''
    subst this
    have hx : T.crossingProj w e = T.crossingProj w e' := Subtype.ext (hp.2.1.symm.trans hy'x)
    rw [← T.sheetPoint_sheet w (c := .inr (T.side f k)) (e := e) (Or.inl hxe),
      ← T.sheetPoint_sheet w (c := .inr (T.side f k)) (e := e') (Or.inl (hx ▸ hxe)), hx,
      hside hp hk, hside hq' hk]

end Canon.IdealTriangulation

end
