/-
The parts of the space round the vertices in flat position.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.Filling
import Canon.Lemmas.NormalSurfaces.Crushing.FlatLinks

/-!
# Round the vertices

With the vertex links added, the points at level below `3 / 2` from a corner lie on rays from that
corner, which agree on glued faces.  So the points at level at most `c` from the corners at one
vertex form a cone on those at level `c`, and these are a copy of the link.

## Main definitions and results

* `NormalSurfaces.levelBall`, `NormalSurfaces.levelSphere`.
* `NormalSurfaces.IsFlatCoordinates.isConeOn_levelBall`: the cone.
* `NormalSurfaces.IsFlatCoordinates.nonempty_homeomorph_levelSphere`: the copy of the link.

This file contains lemmas and auxiliary definitions only.
-/

open Set Topology NormalSurface TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ} {t : τ} {v : g.space}

/-- The type of the triangle at a corner. -/
def cornerType (a : Fin 4) : Fin 7 := ⟨a.val, by omega⟩

/-- The level of a triangle is the level of its corner. -/
theorem discLevel_cornerType (a : Fin 4) (y : Fin 4 → ℝ) :
    discLevel x t (cornerType a) y = cornerLevel x t a y := by
  simp [discLevel, cornerType, a.isLt]

/-- A triangle cuts off its corner alone. -/
theorem separatedCorners_cornerType : ∀ a : Fin 4, separatedCorners (cornerType a) = {a} := by
  decide

/-- A point is on a ray from a corner: its level there is positive and below `3 / 2`. -/
def IsOnRay (x : τ × Fin 10 → ℕ) (p : Σ _ : τ, stdSimplex ℝ (Fin 4)) : Prop :=
  ∃ a, 0 < cornerLevel (withLinks x) p.1 a p.2 ∧ cornerLevel (withLinks x) p.1 a p.2 < 3 / 2

open Classical in
/-- The corner of the ray. -/
noncomputable def rayCorner (x : τ × Fin 10 → ℕ) (p : Σ _ : τ, stdSimplex ℝ (Fin 4)) : Fin 4 :=
  if h : IsOnRay x p then h.choose else 0

open Classical in
/-- A point moved along its ray to the level `c`. -/
noncomputable def rayPoint (g : TetrahedralGluing τ) (x : τ × Fin 10 → ℕ) (c : ℝ)
    (p : Σ _ : τ, stdSimplex ℝ (Fin 4)) : g.space :=
  if IsOnRay x p then
    toSpace g p.1 (discMove (withLinks x) p.1 (cornerType (rayCorner x p)) c p.2)
  else Quot.mk g.Glued p

open Classical in
/-- The level on the ray, zero off all rays. -/
noncomputable def rayLevel (x : τ × Fin 10 → ℕ) (p : Σ _ : τ, stdSimplex ℝ (Fin 4)) : ℝ :=
  if IsOnRay x p then cornerLevel (withLinks x) p.1 (rayCorner x p) p.2 else 0

/-- The motion along the rays in the glued space. -/
noncomputable def vertexRay (g : TetrahedralGluing τ) (x : τ × Fin 10 → ℕ) (c : ℝ)
    (z : g.space) : g.space :=
  rayPoint g x c z.out

/-- The level on the rays in the glued space. -/
noncomputable def vertexLevel (g : TetrahedralGluing τ) (x : τ × Fin 10 → ℕ) (z : g.space) : ℝ :=
  rayLevel x z.out

/-- The points at level at most `c` from the corners at `v`. -/
def levelBall (g : TetrahedralGluing τ) (x : τ × Fin 10 → ℕ) (v : g.space) (c : ℝ) :
    Set g.space :=
  ⋃ t, toSpace g t '' {y | ∃ a, g.vertex t a = v ∧ cornerLevel (withLinks x) t a y ≤ c}

/-- The points at level `c` from the corners at `v`. -/
def levelSphere (g : TetrahedralGluing τ) (x : τ × Fin 10 → ℕ) (v : g.space) (c : ℝ) :
    Set g.space :=
  ⋃ t, toSpace g t '' {y | ∃ a, g.vertex t a = v ∧ cornerLevel (withLinks x) t a y = c}

variable (hx : IsFlatCoordinates g x)

include hx

/-- A point is near one corner only. -/
theorem IsFlatCoordinates.eq_of_cornerLevel_lt {a b : Fin 4} {y : stdSimplex ℝ (Fin 4)}
    (ha : cornerLevel (withLinks x) t a y < 3 / 2) (hb : cornerLevel (withLinks x) t b y < 3 / 2) :
    a = b := by
  by_contra hab
  have h := hx.addLinks.cornerLevel_add_cornerLevel_ge (t := t) hab y
  rw [triangles_withLinks, triangles_withLinks] at h
  push_cast at h
  linarith [(Nat.cast_nonneg (triangles x t a) : (0 : ℝ) ≤ _),
    (Nat.cast_nonneg (triangles x t b) : (0 : ℝ) ≤ _)]

/-- The corner of a ray. -/
theorem IsFlatCoordinates.rayCorner_eq {a : Fin 4} {y : stdSimplex ℝ (Fin 4)}
    (h0 : 0 < cornerLevel (withLinks x) t a y) (h : cornerLevel (withLinks x) t a y < 3 / 2) :
    IsOnRay x ⟨t, y⟩ ∧ rayCorner x ⟨t, y⟩ = a := by
  have hp : IsOnRay x ⟨t, y⟩ := ⟨a, h0, h⟩
  refine ⟨hp, ?_⟩
  rw [rayCorner, dif_pos hp]
  exact hx.eq_of_cornerLevel_lt hp.choose_spec.2 h

/-- The data of a ray: the levels split the corners and the point is off both sides. -/
theorem IsFlatCoordinates.ray_sides {a : Fin 4} {y : stdSimplex ℝ (Fin 4)}
    (h0 : 0 < cornerLevel (withLinks x) t a y) (h : cornerLevel (withLinks x) t a y < 3 / 2) :
    ∃ top : ℝ, 2 ≤ top ∧
      IsLevelSplit (separatedCorners (cornerType a)) (discWeight (withLinks x) t (cornerType a))
        top ∧ 0 < ∑ i ∈ separatedCorners (cornerType a), (y : Fin 4 → ℝ) i ∧
          0 < ∑ i ∈ (separatedCorners (cornerType a))ᶜ, (y : Fin 4 → ℝ) i := by
  have hs := hx.addLinks.isLevelSplit t (cornerType a)
  have htop : (2 : ℝ) ≤
      (withLinks x (t, (cornerType a).castLE (by norm_num)) : ℝ) + 1 := by
    have : 1 ≤ withLinks x (t, (cornerType a).castLE (by norm_num)) := by
      simp [withLinks, cornerType, a.isLt]
    have : (1 : ℝ) ≤ withLinks x (t, (cornerType a).castLE (by norm_num)) := by exact_mod_cast this
    linarith
  refine ⟨_, htop, hs, hs.sides_pos (coord_nonneg y) (coord_sum y) ?_⟩
  rw [← discLevel_eq_sum, discLevel_cornerType]
  exact ⟨h0, by linarith⟩

/-- The coordinates of a point moved along its ray. -/
theorem IsFlatCoordinates.coe_rayMove {a : Fin 4} {y : stdSimplex ℝ (Fin 4)}
    (h0 : 0 < cornerLevel (withLinks x) t a y) (h : cornerLevel (withLinks x) t a y < 3 / 2)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 2) :
    (discMove (withLinks x) t (cornerType a) c y : Fin 4 → ℝ) =
      levelMove (separatedCorners (cornerType a)) (discWeight (withLinks x) t (cornerType a)) c y ∧
    cornerLevel (withLinks x) t a (discMove (withLinks x) t (cornerType a) c y) = c := by
  obtain ⟨top, htop, hs, hu, hv⟩ := hx.ray_sides h0 h
  have hmem : levelMove (separatedCorners (cornerType a))
      (discWeight (withLinks x) t (cornerType a)) c y ∈ stdSimplex ℝ (Fin 4) :=
    hs.levelMove_mem (coord_nonneg y) hu hv ⟨hc.1, hc.2.trans htop⟩
  have he : (discMove (withLinks x) t (cornerType a) c y : Fin 4 → ℝ) =
      levelMove (separatedCorners (cornerType a)) (discWeight (withLinks x) t (cornerType a))
        c y := by
    simp only [discMove, dif_pos hmem]
    rfl
  refine ⟨he, ?_⟩
  rw [← discLevel_cornerType, he, discLevel_eq_sum]
  exact hs.sum_levelMove (coord_nonneg y) hu hv

/-- Glued points are on one ray. -/
theorem IsFlatCoordinates.rayPoint_glued {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 2)
    {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)} (h : g.Glued p q) :
    rayPoint g x c p = rayPoint g x c q ∧ rayLevel x p = rayLevel x q := by
  obtain ⟨t, y⟩ := p
  obtain ⟨u, y'⟩ := q
  obtain ⟨a, ha, rfl, rfl⟩ := (g.glued_iff _ _).1 h
  set σ := g.vertexMap (t, a)
  have hlev : ∀ (z : stdSimplex ℝ (Fin 4)), (z : Fin 4 → ℝ) a = 0 → ∀ b, b ≠ a →
      cornerLevel (withLinks x) (g.partner (t, a)).1 (σ b) (permPoint σ z) =
        cornerLevel (withLinks x) t b z := fun z hz b hb =>
    hx.addLinks.cornerLevel_glued hb hz fun c => permPoint_apply σ z c
  have hbig : ∀ (u : τ) (b : Fin 4) (z : stdSimplex ℝ (Fin 4)), (z : Fin 4 → ℝ) b = 0 →
      ¬cornerLevel (withLinks x) u b z < 3 / 2 := fun u b z hz hlt => by
    have h := hx.addLinks.lt_cornerLevel_of_face (t := u) hz
    rw [triangles_withLinks, Nat.cast_add, Nat.cast_one] at h
    linarith [(Nat.cast_nonneg (triangles x u b) : (0 : ℝ) ≤ _)]
  by_cases hp : IsOnRay x ⟨t, y⟩
  · obtain ⟨b, h0, h1⟩ := id hp
    have hb : b ≠ a := by
      rintro rfl
      exact hbig _ _ _ ha h1
    obtain ⟨hp', hpe⟩ := hx.rayCorner_eq h0 h1
    have h0' : 0 < cornerLevel (withLinks x) (g.partner (t, a)).1 (σ b) (permPoint σ y) := by
      rw [hlev y ha b hb]
      exact h0
    have h1' : cornerLevel (withLinks x) (g.partner (t, a)).1 (σ b) (permPoint σ y) < 3 / 2 := by
      rw [hlev y ha b hb]
      exact h1
    obtain ⟨hq', hqe⟩ := hx.rayCorner_eq h0' h1'
    constructor
    · simp only [rayPoint, if_pos hp', if_pos hq', hpe, hqe]
      refine Quot.sound ((g.glued_iff _ _).2
        ⟨a, discMove_eq_zero ha, rfl, DFunLike.coe_injective ?_⟩)
      obtain ⟨hz, hzc⟩ := hx.coe_rayMove h0 h1 hc
      obtain ⟨top, -, hs, hu, hv⟩ := hx.ray_sides h0' h1'
      rw [(hx.coe_rayMove h0' h1' hc).1]
      symm
      refine hs.eq_levelMove (coord_nonneg _) hu hv
        (α := ((∑ l ∈ (separatedCorners (cornerType b))ᶜ, (y : Fin 4 → ℝ) l *
          discWeight (withLinks x) t (cornerType b) l) -
            c * ∑ l ∈ (separatedCorners (cornerType b))ᶜ, (y : Fin 4 → ℝ) l) /
          moveDet (separatedCorners (cornerType b)) (discWeight (withLinks x) t (cornerType b)) y)
        (β := (c * (∑ l ∈ separatedCorners (cornerType b), (y : Fin 4 → ℝ) l) -
          ∑ l ∈ separatedCorners (cornerType b), (y : Fin 4 → ℝ) l *
            discWeight (withLinks x) t (cornerType b) l) /
          moveDet (separatedCorners (cornerType b)) (discWeight (withLinks x) t (cornerType b)) y)
        (fun d => ?_) (coord_sum _) ?_
      · obtain ⟨e, rfl⟩ := σ.surjective d
        rw [permPoint_apply, permPoint_apply, hz]
        simp only [levelMove, separatedCorners_cornerType, Finset.mem_singleton,
          σ.injective.eq_iff]
      · rw [← discLevel_eq_sum, discLevel_cornerType, hlev _ (discMove_eq_zero ha) b hb]
        exact hzc
    · simp only [rayLevel, if_pos hp', if_pos hq', hpe, hqe, hlev y ha b hb]
  · have hq : ¬IsOnRay x ⟨(g.partner (t, a)).1, permPoint σ y⟩ := by
      rintro ⟨b', h0, h1⟩
      obtain ⟨b, rfl⟩ := σ.surjective b'
      have hb : b ≠ a := by
        rintro rfl
        exact hbig _ _ _ (by rw [permPoint_apply, ha]) h1
      rw [hlev y ha b hb] at h0 h1
      exact hp ⟨b, h0, h1⟩
    simp only [rayPoint, rayLevel, if_neg hp, if_neg hq, and_true]
    exact Quot.sound h

/-- The motion along the rays in a tetrahedron. -/
theorem IsFlatCoordinates.vertexRay_mk {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 2)
    (p : Σ _ : τ, stdSimplex ℝ (Fin 4)) :
    vertexRay g x c (Quot.mk g.Glued p) = rayPoint g x c p ∧
      vertexLevel g x (Quot.mk g.Glued p) = rayLevel x p :=
  ⟨congrArg (Quot.lift (rayPoint g x c) fun _ _ h => (hx.rayPoint_glued hc h).1)
      (Quot.out_eq (Quot.mk g.Glued p)),
    congrArg (Quot.lift (rayLevel x) fun _ _ h => (hx.rayPoint_glued hc h).2)
      (Quot.out_eq (Quot.mk g.Glued p))⟩

/-- At level zero from a corner is its vertex alone. -/
theorem IsFlatCoordinates.toSpace_eq_vertex {a : Fin 4} {y : stdSimplex ℝ (Fin 4)}
    (hy : cornerLevel (withLinks x) t a y = 0) : toSpace g t y = g.vertex t a := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    fun b _ => mul_nonneg (coord_nonneg y b) (Nat.cast_nonneg _)).1 hy
  have hoff : ∀ b, b ≠ a → (y : Fin 4 → ℝ) b = 0 := fun b hb => by
    refine (mul_eq_zero.1 (hz b (Finset.mem_univ b))).resolve_right ?_
    rw [hx.addLinks.edgeGaps_eq hb.symm]
    positivity
  refine congrArg (fun z => Quot.mk g.Glued ⟨t, z⟩) (DFunLike.coe_injective (funext fun b => ?_))
  rcases eq_or_ne b a with rfl | hb
  · have hsum := coord_sum y
    rw [Finset.sum_eq_single b (fun d _ hd => hoff d hd) (by simp)] at hsum
    show _ = (Pi.single b 1 : Fin 4 → ℝ) b
    rw [hsum, Pi.single_eq_same]
  · show _ = (Pi.single a 1 : Fin 4 → ℝ) b
    rw [hoff b hb, Pi.single_eq_of_ne hb]

/-- Everything about a point on a ray from `v`. -/
theorem IsFlatCoordinates.vertexRay_spec {a : Fin 4} (ha : g.vertex t a = v)
    {y : stdSimplex ℝ (Fin 4)} (h0 : 0 < cornerLevel (withLinks x) t a y)
    (h : cornerLevel (withLinks x) t a y < 3 / 2) :
    vertexLevel g x (toSpace g t y) = cornerLevel (withLinks x) t a y ∧
      vertexRay g x (cornerLevel (withLinks x) t a y) (toSpace g t y) = toSpace g t y ∧
        vertexRay g x 0 (toSpace g t y) = v ∧
          ∀ c ∈ Icc (0 : ℝ) 2,
            vertexRay g x c (toSpace g t y) ∈ levelSphere g x v c ∧
              vertexRay g x c (toSpace g t y) =
                toSpace g t (discMove (withLinks x) t (cornerType a) c y) ∧
              (0 < c → c < 3 / 2 → vertexLevel g x (vertexRay g x c (toSpace g t y)) = c ∧
                ∀ d ∈ Icc (0 : ℝ) 2, vertexRay g x d (vertexRay g x c (toSpace g t y)) =
                  vertexRay g x d (toSpace g t y)) := by
  obtain ⟨hp, hpe⟩ := hx.rayCorner_eq h0 h
  obtain ⟨top, htop, hs, hu, hv⟩ := hx.ray_sides h0 h
  have hmk : ∀ c ∈ Icc (0 : ℝ) 2, vertexRay g x c (toSpace g t y) =
      toSpace g t (discMove (withLinks x) t (cornerType a) c y) := fun c hc => by
    rw [(hx.vertexRay_mk hc _).1, rayPoint, if_pos hp, hpe]
  have hl : cornerLevel (withLinks x) t a y ∈ Icc (0 : ℝ) 2 := ⟨h0.le, by linarith⟩
  refine ⟨?_, ?_, ?_, fun c hc => ⟨?_, hmk c hc, fun hc0 hc1 => ?_⟩⟩
  · rw [(hx.vertexRay_mk (c := 0) (by norm_num) _).2, rayLevel, if_pos hp, hpe]
  · rw [hmk _ hl]
    refine congrArg (toSpace g t) (DFunLike.coe_injective ?_)
    rw [(hx.coe_rayMove h0 h hl).1, ← discLevel_cornerType, discLevel_eq_sum]
    exact hs.levelMove_self (coord_nonneg y) (coord_sum y) hu hv
  · rw [hmk 0 (by norm_num), ← ha]
    exact hx.toSpace_eq_vertex (hx.coe_rayMove h0 h (c := 0) (by norm_num)).2
  · rw [hmk c hc]
    exact mem_iUnion.2 ⟨t, _, ⟨a, ha, (hx.coe_rayMove h0 h hc).2⟩, rfl⟩
  · obtain ⟨he, hlev⟩ := hx.coe_rayMove h0 h hc
    obtain ⟨hp₂, hpe₂⟩ := hx.rayCorner_eq (t := t) (a := a)
      (y := discMove (withLinks x) t (cornerType a) c y) (by rwa [hlev]) (by rwa [hlev])
    rw [hmk c hc]
    refine ⟨?_, fun d hd => ?_⟩
    · rw [(hx.vertexRay_mk (c := 0) (by norm_num) _).2, rayLevel, if_pos hp₂, hpe₂, hlev]
    · rw [(hx.vertexRay_mk hd _).1, rayPoint, if_pos hp₂, hpe₂, hmk d hd]
      refine congrArg (toSpace g t) (DFunLike.coe_injective ?_)
      rw [(hx.coe_rayMove (t := t) (a := a)
          (y := discMove (withLinks x) t (cornerType a) c y) (by rwa [hlev]) (by rwa [hlev]) hd).1,
        (hx.coe_rayMove h0 h hd).1, he]
      exact hs.levelMove_levelMove (coord_nonneg y) hu hv ⟨hc0, by linarith⟩
        ⟨hd.1, hd.2.trans htop⟩

omit hx in
/-- The points of a level sphere about a vertex. -/
theorem mem_levelSphere_iff {c : ℝ} {z : g.space} :
    z ∈ levelSphere g x v c ↔ ∃ t a, ∃ y : stdSimplex ℝ (Fin 4), g.vertex t a = v ∧
      cornerLevel (withLinks x) t a y = c ∧ toSpace g t y = z := by
  simp only [levelSphere, mem_iUnion, mem_image, mem_ofPred_eq]
  exact ⟨fun ⟨t, y, ⟨a, h, h'⟩, e⟩ => ⟨t, a, y, h, h', e⟩,
    fun ⟨t, a, y, h, h', e⟩ => ⟨t, y, ⟨a, h, h'⟩, e⟩⟩

/-- The motion along the rays is continuous in the level and the point. -/
theorem IsFlatCoordinates.continuousOn_vertexRay [Finite τ] {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (3 / 2)) :
    ContinuousOn (fun q : ℝ × g.space => vertexRay g x q.1 q.2)
      (Icc (0 : ℝ) 2 ×ˢ levelSphere g x v c) := by
  have := g.t2Space_space
  let K : τ × Fin 4 → Set (stdSimplex ℝ (Fin 4)) := fun i =>
    {y | g.vertex i.1 i.2 = v ∧ cornerLevel (withLinks x) i.1 i.2 y = c}
  let m : τ × Fin 4 → ℝ × stdSimplex ℝ (Fin 4) → ℝ × g.space := fun i q =>
    (q.1, toSpace g i.1 q.2)
  have hm : ∀ i, Continuous (m i) := fun i => continuous_fst.prodMk ((continuous_quot_mk.comp
    (continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4)))).comp continuous_snd)
  have hKc : ∀ i, IsCompact (Icc (0 : ℝ) 2 ×ˢ K i) := fun i => by
    refine isCompact_Icc.prod (IsClosed.isCompact ?_)
    by_cases hv : g.vertex i.1 i.2 = v
    · simp only [K, hv, true_and]
      exact isClosed_eq (Eq.mp (by simp only [discLevel_cornerType])
        (continuous_discLevel (withLinks x) i.1 (cornerType i.2))) continuous_const
    · simp [K, hv]
  have hcover : Icc (0 : ℝ) 2 ×ˢ levelSphere g x v c = ⋃ i, m i '' (Icc (0 : ℝ) 2 ×ˢ K i) := by
    ext ⟨r, z⟩
    simp only [mem_prod, mem_levelSphere_iff, mem_iUnion, mem_image, Prod.exists]
    constructor
    · rintro ⟨hr, t, a, y, hv, hy, rfl⟩
      exact ⟨t, a, r, y, ⟨hr, hv, hy⟩, rfl⟩
    · rintro ⟨t, a, r', y, ⟨hr, hv, hy⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨hr, t, a, y, hv, hy, rfl⟩
  rw [hcover]
  refine (locallyFinite_of_finite _).continuousOn_iUnion
    (fun i => ((hKc i).image (hm i)).isClosed) fun i =>
      continuousOn_image_of_isCompact (hm i) (hKc i) ?_
  obtain ⟨t, a⟩ := i
  have hpos : ∀ q ∈ Icc (0 : ℝ) 2 ×ˢ K (t, a),
      0 < cornerLevel (withLinks x) t a q.2 ∧ cornerLevel (withLinks x) t a q.2 < 3 / 2 := by
    rintro q ⟨-, -, hy⟩
    exact ⟨hy.symm ▸ hc.1, hy.symm ▸ hc.2⟩
  refine ContinuousOn.congr ((continuous_quot_mk.comp
    (continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4)) (i := t))).comp_continuousOn
      (f := fun q : ℝ × stdSimplex ℝ (Fin 4) => discMove (withLinks x) t (cornerType a) q.1 q.2)
        ?_) fun q hq =>
        ((hx.vertexRay_spec hq.2.1 (hpos q hq).1 (hpos q hq).2).2.2.2 q.1 hq.1).2.1
  rw [IsInducing.subtypeVal.continuousOn_iff]
  refine ContinuousOn.congr ?_ fun q hq => (hx.coe_rayMove (hpos q hq).1 (hpos q hq).2 hq.1).1
  refine continuousOn_levelMove.comp (continuousOn_fst.prodMk
    (continuous_subtype_val.comp continuous_snd).continuousOn) fun q hq => ?_
  obtain ⟨top, -, hs, hu, hv⟩ := hx.ray_sides (hpos q hq).1 (hpos q hq).2
  exact (hs.moveDet_pos (coord_nonneg q.2) hu hv).ne'

/-- Facts about a point of a vertex sphere. -/
theorem IsFlatCoordinates.levelSphere_spec {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (3 / 2)) {z : g.space}
    (hz : z ∈ levelSphere g x v c) :
    vertexRay g x c z = z ∧ vertexRay g x 0 z = v ∧
      ∀ d ∈ Icc (0 : ℝ) 2, vertexRay g x d z ∈ levelSphere g x v d ∧
        (0 < d → d < 3 / 2 → vertexLevel g x (vertexRay g x d z) = d ∧
          ∀ e ∈ Icc (0 : ℝ) 2, vertexRay g x e (vertexRay g x d z) = vertexRay g x e z) := by
  obtain ⟨t, a, y, hv, hy, rfl⟩ := mem_levelSphere_iff.1 hz
  obtain ⟨-, h2, h3, h4⟩ := hx.vertexRay_spec hv (hy.symm ▸ hc.1) (hy.symm ▸ hc.2)
  rw [hy] at h2
  exact ⟨h2, h3, fun d hd => ⟨(h4 d hd).1, (h4 d hd).2.2⟩⟩

/-- A point at the level `c` from a corner. -/
private theorem IsFlatCoordinates.exists_cornerLevel_eq {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (3 / 2))
    (t : τ) (a : Fin 4) : ∃ w : stdSimplex ℝ (Fin 4), cornerLevel (withLinks x) t a w = c := by
  obtain ⟨b, hb⟩ : ∃ b : Fin 4, b ≠ a := ⟨a + 1, by fin_cases a <;> decide⟩
  have hgap : (c : ℝ) ≤ edgeGaps (withLinks x) t a b := by
    have : triangles (withLinks x) t a + 1 ≤ edgeGaps (withLinks x) t a b := by
      rw [hx.addLinks.edgeGaps_eq hb.symm]
      omega
    rw [triangles_withLinks] at this
    have : (2 : ℝ) ≤ edgeGaps (withLinks x) t a b := by exact_mod_cast (by omega :
      2 ≤ edgeGaps (withLinks x) t a b)
    linarith [hc.2]
  have hg0 : (0 : ℝ) < edgeGaps (withLinks x) t a b := hc.1.trans_le hgap
  let w : stdSimplex ℝ (Fin 4) := ⟨fun i =>
    (1 - c / edgeGaps (withLinks x) t a b) * (Pi.single a 1 : Fin 4 → ℝ) i +
      c / edgeGaps (withLinks x) t a b * (Pi.single b 1 : Fin 4 → ℝ) i,
    fun i => add_nonneg (mul_nonneg (sub_nonneg.2 ((div_le_one hg0).2 hgap))
      (by rw [Pi.single_apply]; split_ifs <;> norm_num))
      (mul_nonneg (div_nonneg hc.1.le hg0.le)
        (by rw [Pi.single_apply]; split_ifs <;> norm_num)),
    by simp [Finset.sum_add_distrib, ← Finset.mul_sum]⟩
  have hw : cornerLevel (withLinks x) t a w = c := by
    show ∑ i, ((1 - c / edgeGaps (withLinks x) t a b) * (Pi.single a 1 : Fin 4 → ℝ) i +
      c / edgeGaps (withLinks x) t a b * (Pi.single b 1 : Fin 4 → ℝ) i) *
        edgeGaps (withLinks x) t a i = c
    simp [add_mul, Finset.sum_add_distrib, Pi.single_apply, edgeGaps_self, hg0.ne']
  exact ⟨w, hw⟩

/-- The level of a vertex is zero. -/
private theorem IsFlatCoordinates.vertexLevel_vertex (t : τ) (a : Fin 4) :
    vertexLevel g x (g.vertex t a) = 0 := by
  rw [TetrahedralGluing.vertex, (hx.vertexRay_mk (c := 0) (by norm_num) _).2, rayLevel, if_neg]
  rintro ⟨b, hb0, hb⟩
  have hsum : ∀ b, cornerLevel (withLinks x) t b (Pi.single a 1 : Fin 4 → ℝ) =
      edgeGaps (withLinks x) t b a := fun b => by
    simp [cornerLevel, Pi.single_apply]
  change 0 < cornerLevel (withLinks x) t b (Pi.single a 1 : Fin 4 → ℝ) at hb0
  change cornerLevel (withLinks x) t b (Pi.single a 1 : Fin 4 → ℝ) < 3 / 2 at hb
  rw [hsum] at hb0 hb
  rcases eq_or_ne b a with rfl | hba
  · simp [edgeGaps_self] at hb0
  · have h2 : 2 ≤ edgeGaps (withLinks x) t b a := by
      rw [hx.addLinks.edgeGaps_eq hba, triangles_withLinks]
      omega
    have : (2 : ℝ) ≤ edgeGaps (withLinks x) t b a := by exact_mod_cast h2
    linarith

/-- **The part round a vertex is a cone on its boundary.** -/
theorem IsFlatCoordinates.isConeOn_levelBall [Finite τ] {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (3 / 2))
    (hv : ∃ t a, g.vertex t a = v) :
    IsConeOn (levelBall g x v c) (levelSphere g x v c) := by
  classical
  have hIcc : ∀ s : unitInterval, (1 - (s : ℝ)) * c ∈ Icc (0 : ℝ) 2 := fun s =>
    ⟨mul_nonneg (sub_nonneg.2 s.2.2) hc.1.le,
      (mul_le_of_le_one_left hc.1.le (sub_le_self 1 s.2.1)).trans (hc.2.le.trans (by norm_num))⟩
  have hsub : ∀ d ∈ Icc (0 : ℝ) c, levelSphere g x v d ⊆ levelBall g x v c := fun d hd =>
    iUnion_mono fun t => image_mono fun y hy => hy.imp fun a h => ⟨h.1, h.2.le.trans hd.2⟩
  refine ⟨fun q => vertexRay g x ((1 - (q.2 : ℝ)) * c) q.1, ?_, ?_, fun a => ?_, fun a b => ?_,
    fun p q hpq => ?_⟩
  · exact (hx.continuousOn_vertexRay hc).comp_continuous
      (f := fun q : levelSphere g x v c × unitInterval => ((1 - (q.2 : ℝ)) * c, (q.1 : g.space)))
      (by fun_prop) fun q => ⟨hIcc q.2, q.1.2⟩
  · refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨⟨z, s⟩, rfl⟩
      exact hsub _ ⟨(hIcc s).1, mul_le_of_le_one_left hc.1.le (sub_le_self 1 s.2.1)⟩
        ((hx.levelSphere_spec hc z.2).2.2 _ (hIcc s)).1
    · simp only [levelBall, mem_iUnion, mem_image, mem_ofPred_eq] at hz
      obtain ⟨t, y, ⟨a, hav, hle⟩, rfl⟩ := hz
      have hnn : 0 ≤ cornerLevel (withLinks x) t a y :=
        Finset.sum_nonneg fun b _ => mul_nonneg (coord_nonneg y b) (Nat.cast_nonneg _)
      rcases hnn.eq_or_lt with h0 | h0
      · have hy : toSpace g t y = v := (hx.toSpace_eq_vertex h0.symm).trans hav
        obtain ⟨t', a', ha'⟩ := hv
        obtain ⟨w, hw⟩ := hx.exists_cornerLevel_eq hc t' a'
        refine ⟨(⟨_, mem_levelSphere_iff.2 ⟨t', a', w, ha', hw, rfl⟩⟩, 1), ?_⟩
        show vertexRay g x ((1 - 1) * c) _ = _
        rw [sub_self, zero_mul, hy]
        exact (hx.levelSphere_spec hc (mem_levelSphere_iff.2 ⟨t', a', w, ha', hw, rfl⟩)).2.1
      · have hlt := hle.trans_lt hc.2
        obtain ⟨-, h2, -, h4⟩ := hx.vertexRay_spec hav h0 hlt
        obtain ⟨hmem, -, h5⟩ := h4 c ⟨hc.1.le, hc.2.le.trans (by norm_num)⟩
        have hl1 : 1 - cornerLevel (withLinks x) t a y / c ∈ Icc (0 : ℝ) 1 :=
          ⟨sub_nonneg.2 ((div_le_one hc.1).2 hle), sub_le_self 1 (div_nonneg h0.le hc.1.le)⟩
        refine ⟨(⟨_, hmem⟩, ⟨_, hl1⟩), ?_⟩
        show vertexRay g x ((1 - (1 - cornerLevel (withLinks x) t a y / c)) * c) _ = _
        rw [sub_sub_cancel, div_mul_cancel₀ _ hc.1.ne', (h5 hc.1 hc.2).2 _ ⟨h0.le, by linarith⟩, h2]
  · show vertexRay g x ((1 - 0) * c) a = a
    rw [sub_zero, one_mul]
    exact (hx.levelSphere_spec hc a.2).1
  · show vertexRay g x ((1 - 1) * c) a = vertexRay g x ((1 - 1) * c) b
    rw [sub_self, zero_mul, (hx.levelSphere_spec hc a.2).2.1, (hx.levelSphere_spec hc b.2).2.1]
  · have key : ∀ q : levelSphere g x v c × unitInterval, q.2 ≠ 1 →
        vertexLevel g x (vertexRay g x ((1 - (q.2 : ℝ)) * c) q.1) = (1 - (q.2 : ℝ)) * c ∧
          vertexRay g x c (vertexRay g x ((1 - (q.2 : ℝ)) * c) q.1) = q.1 ∧
            0 < (1 - (q.2 : ℝ)) * c := fun q hq => by
      have hs : (q.2 : ℝ) < 1 := lt_of_le_of_ne q.2.2.2 fun h => hq (Subtype.ext h)
      have hpos : 0 < (1 - (q.2 : ℝ)) * c := mul_pos (sub_pos.2 hs) hc.1
      obtain ⟨h1, -, h3⟩ := hx.levelSphere_spec hc q.1.2
      obtain ⟨h5, h6⟩ := (h3 _ (hIcc q.2)).2 hpos
        ((mul_le_of_le_one_left hc.1.le (sub_le_self 1 q.2.2.1)).trans_lt hc.2)
      exact ⟨h5, (h6 c ⟨hc.1.le, hc.2.le.trans (by norm_num)⟩).trans h1, hpos⟩
    have hv0 : vertexLevel g x v = 0 := by
      obtain ⟨t, a, rfl⟩ := hv
      exact hx.vertexLevel_vertex t a
    have hdeg : ∀ p q : levelSphere g x v c × unitInterval, p.2 = 1 → q.2 ≠ 1 →
        vertexRay g x ((1 - (p.2 : ℝ)) * c) p.1 ≠ vertexRay g x ((1 - (q.2 : ℝ)) * c) q.1 := by
      intro p q hp hq h
      obtain ⟨h5, -, hpos⟩ := key q hq
      rw [← h, hp] at h5
      simp only [Icc.coe_one, sub_self, zero_mul] at h5
      rw [(hx.levelSphere_spec hc p.1.2).2.1, hv0] at h5
      linarith
    by_cases hp : p.2 = 1
    · by_cases hq : q.2 = 1
      · exact .inr ⟨hp, hq⟩
      · exact absurd hpq (hdeg p q hp hq)
    · by_cases hq : q.2 = 1
      · exact absurd hpq.symm (hdeg q p hq hp)
      · obtain ⟨a1, a2, -⟩ := key p hp
        obtain ⟨b1, b2, -⟩ := key q hq
        have hd : (1 - (p.2 : ℝ)) * c = (1 - (q.2 : ℝ)) * c := by
          rw [← a1, ← b1]
          exact congrArg (vertexLevel g x) hpq
        refine .inl (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
        · rw [← a2, ← b2]
          exact congrArg (vertexRay g x c) hpq
        · have := mul_right_cancel₀ hc.1.ne' hd
          linarith

/-- **The boundary round a vertex is a copy of the link.** -/
theorem IsFlatCoordinates.nonempty_homeomorph_levelSphere [Finite τ] {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) (3 / 2)) :
    Nonempty (flatLink g x v ≃ₜ levelSphere g x v c) := by
  have := g.t2Space_space
  have h1 : (1 : ℝ) ∈ Ioo (0 : ℝ) (3 / 2) := by norm_num
  have h1' : (1 : ℝ) ∈ Icc (0 : ℝ) 2 := by norm_num
  have hc' : c ∈ Icc (0 : ℝ) 2 := ⟨hc.1.le, hc.2.le.trans (by norm_num)⟩
  have : CompactSpace (flatLink g x v) := by
    refine isCompact_iff_compactSpace.1 (isCompact_iUnion fun t => (IsClosed.isCompact ?_).image
      (continuous_quot_mk.comp (continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4)))))
    rw [show {y : stdSimplex ℝ (Fin 4) | ∃ a, g.vertex t a = v ∧
        cornerLevel (withLinks x) t a y = 1} = ⋃ a ∈ {a | g.vertex t a = v},
          {y : stdSimplex ℝ (Fin 4) | cornerLevel (withLinks x) t a y = 1} by ext; simp]
    exact (Set.toFinite _).isClosed_biUnion fun a _ => isClosed_eq
      (Eq.mp (by simp only [discLevel_cornerType])
        (continuous_discLevel (withLinks x) t (cornerType a))) continuous_const
  have hz1 : ∀ z : flatLink g x v, (z : g.space) ∈ levelSphere g x v 1 := fun z => z.2
  let f : flatLink g x v → levelSphere g x v c := fun z =>
    ⟨_, ((hx.levelSphere_spec h1 (hz1 z)).2.2 c hc').1⟩
  let k : levelSphere g x v c → flatLink g x v := fun z =>
    ⟨_, ((hx.levelSphere_spec hc z.2).2.2 1 h1').1⟩
  have hfk : ∀ z, f (k z) = z := fun z => by
    obtain ⟨h2, -, h3⟩ := hx.levelSphere_spec hc z.2
    exact Subtype.ext ((((h3 1 h1').2 h1.1 h1.2).2 c hc').trans h2)
  have hkf : ∀ z, k (f z) = z := fun z => by
    obtain ⟨h2, -, h3⟩ := hx.levelSphere_spec h1 (hz1 z)
    exact Subtype.ext ((((h3 c hc').2 hc.1 hc.2).2 1 h1').trans h2)
  have hf : Continuous f := ((hx.continuousOn_vertexRay (v := v) h1).comp_continuous
    (f := fun z : flatLink g x v => (c, (z : g.space))) (by fun_prop)
      fun z => ⟨hc', hz1 z⟩).subtype_mk _
  exact ⟨Continuous.homeoOfEquivCompactToT2
    (f := (⟨f, k, hkf, hfk⟩ : flatLink g x v ≃ levelSphere g x v c)) hf⟩

end NormalSurfaces
