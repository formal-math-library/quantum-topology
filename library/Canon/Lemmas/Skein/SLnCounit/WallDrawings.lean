/-
Drawings of two webs which are pictures in a box at the wall and agree outside it.
-/
import Canon.Lemmas.Skein.SLnCounit.CoherentDrawings
import Canon.Lemmas.Skein.SLnCounit.ReadingValue
import Canon.Lemmas.Skein.SLnCounit.WallBoxPicture

/-!
# The drawings of a relation at the wall

Two webs which agree outside a box at the wall and are straight pictures in it have drawings
which agree outside the box, have the pictures in it and the prescribed ends.  At all small sizes
the resolved drawings have the values of the webs, their pieces and squares lie in or out of the
box with their ends, and they agree outside it up to the level `1/2`.

## Main definitions

* `Skein.SLnCounit.IsWallDrawing`: the properties of a drawing.
* `Skein.SLnCounit.IsWallSize`: those of a size.

## Main results

* `Skein.SLnCounit.exists_wallDrawings`: the drawings.
* `Skein.SLnCounit.IsWallSize.mem_figure_snd_iff`: the squares outside agree.
-/

open scoped Manifold ContDiff Topology
open Set Filter RibbonGraphB

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] (v : Rˣ) {n : ℕ} {r ρ : ℝ}

/-- The box at the wall is closed. -/
theorem isClosed_wallBox (r ρ : ℝ) : IsClosed (wallBox r ρ) :=
  (isClosed_le (continuous_fst.sub continuous_const).abs continuous_const).inter
    ((isClosed_le (continuous_snd.fst.sub continuous_const).abs continuous_const).inter
      (isClosed_le continuous_const continuous_snd.snd))

/-- The vertex and the ends are inside the box. -/
theorem mem_interior_wallBox (hr : 0 < r) (hρ : ρ ∈ Ioo (0 : ℝ) 1) {p : ℝ × ℝ × ℝ}
    (hp : p = wallVertex r ∨ ∃ a, |a| < ρ ∧ p = wallEnd r a) : p ∈ interior (wallBox r ρ) := by
  have hopen : IsOpen {p : ℝ × ℝ × ℝ | |p.1 - 1 / 2| < r * ρ ∧ |p.2.1 - 1 / 2| < r * (6 / 5) ∧
      1 / 2 - r * (11 / 4) < p.2.2} :=
    (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
      ((isOpen_lt (continuous_snd.fst.sub continuous_const).abs continuous_const).inter
        (isOpen_lt continuous_const continuous_snd.snd))
  refine interior_maximal (s := wallBox r ρ)
    (fun q hq => ⟨le_of_lt hq.1, le_of_lt hq.2.1, le_of_lt hq.2.2⟩) hopen ?_
  have hrρ : 0 < r * ρ := mul_pos hr hρ.1
  rcases hp with rfl | ⟨a, ha, rfl⟩
  · simp only [wallVertex, mem_ofPred_eq, sub_self, abs_zero]
    exact ⟨hrρ, by positivity, by nlinarith⟩
  · have hra : |r * a| < r * ρ := by
      rw [abs_mul, abs_of_pos hr]
      exact mul_lt_mul_of_pos_left ha hr
    simp only [wallEnd, mem_ofPred_eq, add_sub_cancel_left]
    exact ⟨hra, hra.trans_le (mul_le_mul_of_nonneg_left (by linarith [hρ.2]) hr.le), by nlinarith⟩

/-- Vectors along one direction are along each other. -/
theorem cross_eq_zero_of_parallel {x w d : ℝ × ℝ × ℝ} (hd : d ≠ 0) (hx : cross x d = 0)
    (hw : cross w d = 0) : cross x w = 0 := by
  have key : ∀ {y : ℝ × ℝ × ℝ}, cross y d = 0 → y = (dot3 y d / dot3 d d) • d := by
    intro y hy
    have hdd := (dot3_self_pos hd).ne'
    simp only [cross, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hy
    obtain ⟨h1, h2, h3⟩ := hy
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp <;> simp only [dot3]
    · linear_combination d.2.1 * h3 - d.2.2 * h2
    · linear_combination d.2.2 * h1 - d.1 * h3
    · linear_combination d.1 * h2 - d.2.1 * h1
  rw [key hx, key hw]
  simp only [cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

/-- A curve which leaves a point with a velocity along finitely many lines leaves it straight. -/
theorem eventually_cross_eq_zero_of_finite {f : ℝ → ℝ × ℝ × ℝ} {w : ℝ × ℝ × ℝ}
    (hf : HasDerivWithinAt f w (Icc 0 1) 0) {S : Set (ℝ × ℝ × ℝ)} (hS : S.Finite)
    (h0 : (0 : ℝ × ℝ × ℝ) ∉ S)
    (h : ∀ᶠ u in 𝓝[Icc 0 1] (0 : ℝ), ∃ d ∈ S, cross (f u - f 0) d = 0) :
    ∀ᶠ u in 𝓝[Icc 0 1] (0 : ℝ), cross (f u - f 0) w = 0 := by
  have key : ∀ d ∈ S, ∀ᶠ u in 𝓝[Icc 0 1] (0 : ℝ),
      cross (f u - f 0) d = 0 → cross (f u - f 0) w = 0 := by
    intro d hd
    have hd0 : d ≠ 0 := fun h => h0 (h ▸ hd)
    by_cases hwd : cross w d = 0
    · exact Eventually.of_forall fun u hu => cross_eq_zero_of_parallel hd0 hu hwd
    have hc : Continuous fun y : ℝ × ℝ × ℝ => cross y d := by unfold cross; fun_prop
    have hlim : ∀ᶠ u in 𝓝[Icc 0 1 \ {0}] (0 : ℝ), cross (slope f 0 u) d ≠ 0 :=
      ((hc.tendsto w).comp (hasDerivWithinAt_iff_tendsto_slope.1 hf)).eventually_ne hwd
    rw [eventually_nhdsWithin_iff] at hlim ⊢
    filter_upwards [hlim] with u hu hI hz
    by_cases h00 : u = 0
    · rw [h00, sub_self]
      simp [cross]
    refine absurd ?_ (hu ⟨hI, h00⟩)
    rw [slope_def_module, sub_zero]
    simp only [cross, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hz ⊢
    obtain ⟨h1, h2, h3⟩ := hz
    exact ⟨by linear_combination u⁻¹ * h1, by linear_combination u⁻¹ * h2,
      by linear_combination u⁻¹ * h3⟩
  filter_upwards [h, (eventually_all_finite hS).2 key] with u hu hk
  obtain ⟨d, hd, hd'⟩ := hu
  exact hk d hd hd'

variable [NeZero n]

/-- **The drawing `D` with the choice `C` draws the web with the picture `F` in the box**: it has
the framed points `F` there, the ends of heights `a` and directions `k`, and in it at most the
vertex next to the wall, upright with the principal angles. -/
structure IsWallDrawing {N : Net n} (r ρ : ℝ)
    (F : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) (V : Set (ℝ × ℝ × ℝ)) {m : ℕ}
    (a : Fin m → ℝ) (k : Fin m → Bool) (γ : Reading N) (D : Drawing N) (C : Choice N) : Prop where
  /-- The drawing is one of a web. -/
  good : D.IsGood
  /-- The choice is adapted. -/
  adapted : C.IsAdapted D
  /-- It has the points of the reading at the ends. -/
  pos_eq : ∀ x, D.reading.pos x = γ.pos x
  /-- In the box it has the picture. -/
  framed_iff : ∀ z, z.1 ∈ wallBox r ρ → (z ∈ D.reading.framedPoints ↔ z ∈ F)
  /-- Its ends. -/
  ends : HasWallEnds D r a k
  /-- The vertices in the box. -/
  vertex : ∀ x c, N.attach x = .inr c → D.reading.pos x ∈ wallBox r ρ →
    D.reading.pos x ∈ V ∧ D.reading.pos x = wallVertex r ∧ D.reading.frame x = (1, 0, 0) ∧
      C.up c = (0, 0, 1) ∧ C.angle x = Complex.arg
        ⟨(chartCoord (C.up c) (D.reading.frame x) (D.away x)).1,
          (chartCoord (C.up c) (D.reading.frame x) (D.away x)).2.1⟩
  /-- The vertices of the picture are vertices. -/
  exists_vertex : ∀ p ∈ V, ∃ c, vertexPos D c = p

/-- **The size `η` is small for the drawing in the box**: it fits with the value of the reading,
collars drift little, and pieces and squares are in the box with their ends. -/
structure IsWallSize {N : Net n} (r ρ : ℝ) (γ : Reading N) (D : Drawing N) (C : Choice N)
    (η : ℝ) : Prop where
  /-- The size fits. -/
  fits : ∃ δ rv, Fits D C η δ rv
  /-- The resolved drawing has the value of the reading. -/
  value : shapeVal v D C η = readingVal v γ
  /-- The drift of the collars is small. -/
  small : ∀ i, η * |(D.away (N.freeEnd i)).1| < r * (1 - ρ)
  /-- The pieces are in the box with their ends. -/
  piece : ∀ x, ∀ u ∈ Icc 0 (2 * η),
    (endPiece D C η x u ∈ wallBox r ρ ↔ D.reading.pos x ∈ wallBox r ρ) ∧
      (D.edge x.1 (intoTime x.2 u) ∈ wallBox r ρ ↔ D.reading.pos x ∈ wallBox r ρ)
  /-- The squares are in the box with their vertices. -/
  square : ∀ c, ∀ q ∈ unitSquare,
    resolvedPlaque D C η c q ∈ wallBox r ρ ↔ vertexPos D c ∈ wallBox r ρ

variable {v}

/-- The squares of a drawing are in the box or outside. -/
theorem IsWallSize.square_or {N : Net n} {γ : Reading N} {D : Drawing N} {C : Choice N} {η : ℝ}
    (h : IsWallSize v r ρ γ D C η)
    {T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N)}
    (hT : T.shape = resolvedShape v D C η) {p : (unitSquare → ℝ × ℝ × ℝ) × CategoryTheory.Arrow
      (VectorCat R n v)} (hp : p ∈ T.figure.2) :
    (∀ x, p.1 x ∈ wallBox r ρ) ∨ ∀ x, p.1 x ∉ wallBox r ρ := by
  rw [couponFigure_eq v hT] at hp
  obtain ⟨c, rfl⟩ := hp
  by_cases hc : vertexPos D c ∈ wallBox r ρ
  · exact Or.inl fun x => (h.square c _ x.2).2 hc
  · exact Or.inr fun x hx => hc ((h.square c _ x.2).1 hx)

/-- **The squares outside the box agree.** -/
theorem IsWallSize.mem_figure_snd_iff {N N' : Net n} {γ : Reading N} {γ' : Reading N'}
    {D : Drawing N} {C : Choice N} {D' : Drawing N'} {C' : Choice N'} {η : ℝ}
    (h : IsWallSize v r ρ γ D C η) (h' : IsWallSize v r ρ γ' D' C' η) (hD : D.IsGood)
    (hD' : D'.IsGood) (hag : D.AgreesOutside (wallBox r ρ) C D' C')
    (hag' : D'.AgreesOutside (wallBox r ρ) C' D C)
    {T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N)}
    (hT : T.shape = resolvedShape v D C η)
    {T' : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N')}
    (hT' : T'.shape = resolvedShape v D' C' η) (p : (unitSquare → ℝ × ℝ × ℝ) × CategoryTheory.Arrow
      (VectorCat R n v)) (hp : ∀ x, p.1 x ∉ wallBox r ρ) :
    p ∈ T.figure.2 ↔ p ∈ T'.figure.2 := by
  rw [couponFigure_eq v hT, couponFigure_eq v hT']
  have hq : ((0, 0) : ℝ × ℝ) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨w, hk, -, hw⟩ := hag.resolvedPlaque_eq hD hD' fun hc =>
      hp ⟨_, hq⟩ ((h.square c _ hq).2 hc)
    exact ⟨w, by dsimp only; rw [hw, hk]⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨w, hk, -, hw⟩ := hag'.resolvedPlaque_eq hD' hD fun hc =>
      hp ⟨_, hq⟩ ((h'.square c _ hq).2 hc)
    exact ⟨w, by dsimp only; rw [hw, hk]⟩

/-- **The drawings of two webs with pictures in a box at the wall.** -/
theorem exists_wallDrawings (v : Rˣ) (hr : 0 < r) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {W : Fin 2 → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    (hag : ∀ i j, (W i).AgreeOutside (cubeCoord ⁻¹' wallBox r ρ) (W j))
    {F : Fin 2 → Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}
    {V : Fin 2 → Set (ℝ × ℝ × ℝ)} {m : Fin 2 → ℕ} {a : ∀ i, Fin (m i) → ℝ}
    {k : ∀ i, Fin (m i) → Bool}
    (hpic : ∀ i, IsBoxPicture r ρ (F i) (V i) (a i) (k i))
    (hF : ∀ i, {z ∈ cubeFrames (W i) | z.1 ∈ wallBox r ρ} = F i)
    (hV : ∀ i, cubeCoord '' (W i).vertices ∩ wallBox r ρ = V i)
    {s : ∀ i, Fin (m i) → Fin n}
    (hT : ∀ i q, cubeCoord '' (W i).states q ∩ wallBox r ρ =
      {p | ∃ j, s i j = q ∧ p = wallEnd r (a i j)})
    (hfar : ∀ i q, ∀ p ∈ cubeCoord '' (W i).states q, p ∉ wallBox r ρ → r ≤ |p.1 - 1 / 2|) :
    ∃ (N : Fin 2 → Net n) (γ : ∀ i, Reading (N i)) (σ : ∀ i, Fin (N i).ends → Fin n)
      (D : ∀ i, Drawing (N i)) (C : ∀ i, Choice (N i)),
      (∀ i, (γ i).Presents (σ i) (W i)) ∧
      (∀ i, IsWallDrawing r ρ (F i) (V i) (a i) (k i) (γ i) (D i) (C i)) ∧
      (∀ i j, (D i).AgreesOutside (wallBox r ρ) (C i) (D j) (C j)) ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), (∀ i, IsWallSize v r ρ (γ i) (D i) (C i) η) ∧
        ∀ i j z, z.1 ∉ wallBox r ρ → z.1.2.2 ≤ 1 / 2 → z ∈ resolvedPoints (D i) (C i) η →
          z ∈ resolvedPoints (D j) (C j) η := by
  classical
  choose N γ σ hweb hpres using fun i => exists_presents (W i)
  set B := wallBox r ρ
  have hB : IsClosed B := isClosed_wallBox r ρ
  -- the special points in the box
  have hspec : ∀ i, ∀ p ∈ specialPoints (W i), p ∈ B →
      p ∈ V i ∪ range fun j => wallEnd r (a i j) := by
    intro i p hp hpB
    rw [specialPoints, image_union, image_iUnion] at hp
    rcases hp with hp | hp
    · exact Or.inl (hV i ▸ ⟨hp, hpB⟩)
    · obtain ⟨q, hq⟩ := mem_iUnion.1 hp
      obtain ⟨j, -, hj⟩ := (hT i q).subset ⟨hq, hpB⟩
      exact Or.inr ⟨j, hj.symm⟩
  have hint : ∀ i, ∀ p ∈ V i ∪ range (fun j => wallEnd r (a i j)), p ∈ interior B := by
    rintro i p (hp | ⟨j, rfl⟩)
    · exact mem_interior_wallBox hr hρ (Or.inl ((hpic i).vertices_subset hp))
    · exact mem_interior_wallBox hr hρ (Or.inr ⟨_, (hpic i).abs_lt j, rfl⟩)
  have hfrontier : ∀ i, ∀ p ∈ specialPoints (W i), p ∉ frontier B := by
    intro i p hp hf
    by_cases hpB : p ∈ B
    · exact hf.2 (hint i p (hspec i p hp hpB))
    · exact hpB (hB.frontier_subset hf)
  have hG : ∀ i, IsInsideFraming B (W i) fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := fun i =>
    { contDiff := contDiff_const
      mem_frames := fun z hz hzB => (hpic i).framing z ((hF i).subset ⟨hz, hzB⟩)
      end_framing := fun p _ _ => ⟨1, one_pos, rfl⟩
      eventually_const := fun p _ _ => Eventually.of_forall fun _ => rfl
      notMem_frontier := hfrontier i }
  -- straightness
  have hposmem : ∀ i x, (γ i).pos x ∈ specialPoints (W i) := fun i x => by
    rw [(hpres i).specialPoints_eq]
    exact mem_range_self x
  have hline : ∀ i x, (γ i).pos x ∈ B → ∀ᶠ u in 𝓝[Icc 0 1] (0 : ℝ),
      cross ((γ i).edge x.1 (intoTime x.2 u) - (γ i).pos x) ((γ i).away x) = 0 := by
    intro i x hx
    obtain ⟨S, hS, hS0, hnear⟩ := (hpic i).straight _ (hspec i _ (hposmem i x) hx)
    have h0 : (γ i).edge x.1 (intoTime x.2 0) = (γ i).pos x := by
      rw [intoTime_zero]
      rfl
    have hd : HasDerivWithinAt (fun u => (γ i).edge x.1 (intoTime x.2 u)) ((γ i).away x)
        (Icc 0 1) 0 := by
      have := (hweb i).hasDerivWithinAt_intoTime x (left_mem_Icc.2 zero_le_one)
      rwa [intoTime_zero] at this
    have hev := eventually_cross_eq_zero_of_finite hd hS hS0 ?_
    · simpa only [h0] using hev
    have hcont : Tendsto (fun u => (γ i).edge x.1 (intoTime x.2 u)) (𝓝[Icc 0 1] 0)
        (𝓝 ((γ i).pos x)) := h0 ▸ hd.continuousWithinAt
    filter_upwards [hcont.eventually hnear, hcont.eventually
      (isOpen_interior.mem_nhds (hint i _ (hspec i _ (hposmem i x) hx))),
      self_mem_nhdsWithin] with u hu hB' hI
    simp only [h0]
    refine hu ((γ i).edge x.1 (intoTime x.2 u), (γ i).edgeVel x.1 (intoTime x.2 u),
      (γ i).edgeFraming x.1 (intoTime x.2 u)) ?_ rfl
    refine (hF i).subset ⟨(hpres i).framedPoints_eq ▸ ?_, interior_subset hB'⟩
    exact (γ i).edge_mem_framedPoints x.1 (intoTime_mem_Icc _ hI) (SameFrame.refl _ _)
  -- the drawings
  set μ : ∀ i, Reading (N i) → ℝ := fun i δ =>
    if h : δ.IsWeb then (readingVal_eq v h).choose else 1 with hμ
  obtain ⟨D, C, hfam, hagD, -, hframed, hframe⟩ := exists_coherent_drawings hB hag hG
    isOpen_univ (fun _ z _ _ => mem_univ _) (fun _ _ _ _ => rfl) hpres (μ := μ)
    (fun i δ h => by rw [hμ]; simp only [dif_pos h]; exact (readingVal_eq v h).choose_spec.1)
    one_pos
  choose Γ hΓc hΓw hΓ0 hnearD hgood hadapt hpos using hfam
  have hrv : ∀ i, drawingVal v (D i) (C i) = readingVal v (γ i) := by
    intro i
    have hw1 := hΓw i 1 ⟨zero_le_one, le_rfl⟩
    have hn := hnearD i
    simp only [hμ, dif_pos hw1] at hn
    rw [drawingVal_eq_goodVal v (hgood i) (hadapt i),
      ((readingVal_eq v hw1).choose_spec.2 (D i) hn (hgood i).toIsShaped).2, ← hΓ0 i]
    exact readingVal_eq_of_family v isPreconnected_Icc (hΓc i) (hΓw i)
      (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
  have hfr : ∀ i x, (D i).reading.pos x ∉ frontier B := fun i x =>
    hpos i x ▸ hfrontier i _ (hposmem i x)
  have hframed' : ∀ i z, z.1 ∈ B → (z ∈ (D i).reading.framedPoints ↔ z ∈ F i) := by
    intro i z hz
    rw [hframed i (hline i) z hz, ← hF i]
    exact ⟨fun h => ⟨h, hz⟩, fun h => h.1⟩
  refine ⟨N, γ, σ, D, C, hpres, fun i => ?_, hagD, ?_⟩
  · refine ⟨hgood i, hadapt i, hpos i, hframed' i, ⟨fun j => ?_, fun e => ?_⟩, fun x c hc hx => ?_,
      fun p hp => ?_⟩
    · obtain ⟨hst, hjB⟩ := (hT i (s i j)).symm.subset ⟨j, rfl, rfl⟩
      obtain ⟨e, -, he⟩ := (hpres i).mem_states_iff.1 hst
      have hpe : (D i).reading.pos ((N i).freeEnd e) = wallEnd r (a i j) := (hpos i _).trans he
      have hzF : ((D i).reading.pos ((N i).freeEnd e), (D i).reading.vel ((N i).freeEnd e),
          (D i).reading.frame ((N i).freeEnd e)) ∈ F i :=
        (hframed' i _ (hpe ▸ hjB)).1
          ((D i).reading.edge_mem_framedPoints _ (endTime_mem_unit _) (SameFrame.refl _ _))
      obtain ⟨v1, v2, v3⟩ := (hpic i).end_vel j _ hzF hpe
      have hfe : (D i).reading.frame ((N i).freeEnd e) = (1, 0, 0) :=
        (hframe i _ (he ▸ hjB)).1
      refine ⟨e, hpe, ?_, hfe, ?_, ?_⟩
      · have h1 := (hgood i).end_outward e
        simp only at v3
        cases hb : ((N i).freeEnd e).2 <;> cases hk : k i j <;>
          simp [hb, hk, outward] at h1 v3 ⊢ <;> linarith
      · show (-outward ((N i).freeEnd e).2 • (D i).reading.vel ((N i).freeEnd e)).1 = 0
        simp only at v1
        simp [v1]
      · show (-outward ((N i).freeEnd e).2 • (D i).reading.vel ((N i).freeEnd e)).2.1 = 0
        simp only at v2
        simp [v2]
    · rw [hpos i]
      have hst : (γ i).pos ((N i).freeEnd e) ∈ cubeCoord '' (W i).states (σ i e) :=
        (hpres i).mem_states_iff.2 ⟨e, rfl, rfl⟩
      by_cases heB : (γ i).pos ((N i).freeEnd e) ∈ B
      · obtain ⟨j, -, hj⟩ := (hT i _).subset ⟨hst, heB⟩
        exact Or.inl ⟨j, hj⟩
      · exact Or.inr (hfar i _ _ hst heB)
    · obtain ⟨hf, hup⟩ := hframe i x (hpos i x ▸ hx)
      obtain ⟨hup, hang⟩ := hup c hc
      have hv : (D i).reading.pos x ∈ V i := by
        rw [← hV i]
        exact ⟨(hpres i).mem_image_vertices_iff.2 ⟨x, c, hc, (hpos i x).symm⟩, hx⟩
      refine ⟨hv, (hpic i).vertices_subset hv, hf, ?_, hang⟩
      rw [hup, upOf, if_neg]
      simp
    · rw [← hV i] at hp
      obtain ⟨x, c, hc, hxp⟩ := (hpres i).mem_image_vertices_iff.1 hp.1
      exact ⟨c, by rw [← (pos_eq_vertexPos (hgood i).placed hc).1, hpos i x, hxp]⟩
  -- small sizes
  have hU : ∀ i x, (if (D i).reading.pos x ∈ B then interior B else Bᶜ) ∈
      𝓝 ((D i).reading.pos x) := fun i x => by
    split_ifs with hx
    · exact isOpen_interior.mem_nhds (by_contra fun h0 => hfr i x ⟨subset_closure hx, h0⟩)
    · exact hB.isOpen_compl.mem_nhds hx
  have hone : ∀ i, ∀ᶠ η in 𝓝[>] (0 : ℝ), IsWallSize v r ρ (γ i) (D i) (C i) η := by
    intro i
    obtain ⟨δ, rv, hev⟩ := drawingVal_eq v (hgood i) (hadapt i)
    have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ),
        ∀ e, η * |((D i).away ((N i).freeEnd e)).1| < r * (1 - ρ) := by
      refine eventually_all.2 fun e => Eventually.filter_mono nhdsWithin_le_nhds ?_
      exact (continuous_id.mul continuous_const).continuousAt.eventually_lt continuousAt_const
        (by simpa using mul_pos hr (sub_pos.2 hρ.2))
    filter_upwards [hev, hsmall, eventually_pieces_mem (C := C i) (hU i)
      (fun c => hU i ((N i).legEquiv c 0).1)] with η ⟨hf, hval⟩ hs hp
    obtain ⟨hpiece, hsquare⟩ := hp δ rv hf
    refine ⟨⟨δ, rv, hf⟩, hval.trans (hrv i), hs, fun x u hu => ?_, fun c q hq => ?_⟩
    · obtain ⟨h1, h2⟩ := hpiece x u hu
      by_cases hx : (D i).reading.pos x ∈ B
      · simp only [hx, if_true] at h1 h2
        exact ⟨iff_of_true (interior_subset h1) hx, iff_of_true (interior_subset h2) hx⟩
      · simp only [hx, if_false, mem_compl_iff] at h1 h2
        exact ⟨iff_of_false h1 hx, iff_of_false h2 hx⟩
    · have hc := hsquare c q hq
      show resolvedPlaque (D i) (C i) η c q ∈ B ↔
        (D i).reading.pos ((N i).legEquiv c 0).1 ∈ B
      by_cases hx : (D i).reading.pos ((N i).legEquiv c 0).1 ∈ B
      · simp only [hx, if_true] at hc
        exact iff_of_true (interior_subset hc) hx
      · simp only [hx, if_false, mem_compl_iff] at hc
        exact iff_of_false hc hx
  have htwo : ∀ i j, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ z, z.1 ∉ B → z.1.2.2 ≤ 1 / 2 →
      z ∈ resolvedPoints (D i) (C i) η → z ∈ resolvedPoints (D j) (C j) η := fun i j =>
    ((hagD i j).eventually_figure_subset hB (hgood i) (hgood j) (hadapt i) (hadapt j) (hagD j i)
      (hfr i) (hfr j)).mono fun η h z hn hl hz => h.1 z hz hn (Or.inl hl)
  exact (eventually_all.2 hone).and (eventually_all.2 fun i => eventually_all.2 (htwo i))

end Skein.SLnCounit

end
