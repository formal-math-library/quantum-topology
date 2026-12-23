/-
The flat position of coordinates together with all vertex links.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellHomology
import Canon.Lemmas.NormalSurface.Gluing.Double
import Canon.Lemmas.NormalSurfaces.Crushing.FlatCollar
import Canon.Lemmas.NormalSurfaces.Decide.NonLinkSphere
import Canon.Lemmas.NormalSurfaces.LinkSurface

/-!
# Coordinates with the vertex links

One more triangle at every corner puts a link round every vertex inside all other discs.  The flat
surface then falls into the linking surfaces, at level one, and a surface with the coordinates
given at first.  A side choice of these extends, the links being seen from their vertices, and a
connected surface of Euler characteristic two has one.

## Main definitions and results

* `NormalSurfaces.withLinks`: the coordinates with all links.
* `NormalSurfaces.flatLink`, `NormalSurfaces.flatMain`: the two sorts of parts.
* `NormalSurfaces.IsFlatCoordinates.hasPieceCoordinates_flatMain`,
  `NormalSurfaces.IsFlatCoordinates.hasPieceCoordinates_flatLink`: their coordinates.
* `NormalSurfaces.IsCrushingSphere.exists_isSideChoice`: the sides of a crushing sphere.

This file contains lemmas and auxiliary definitions only.
-/

open Set NormalSurface TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ} {t : τ}

/-- One triangle at a corner is added to the coordinates `x`, at every corner. -/
def withLinks (x : τ × Fin 10 → ℕ) (p : τ × Fin 10) : ℕ :=
  x p + if p.2.val < 4 then 1 else 0

/-- With the links there is one more triangle at each corner. -/
theorem triangles_withLinks (t : τ) (a : Fin 4) :
    triangles (withLinks x) t a = triangles x t a + 1 := by
  show x _ + _ = x _ + 1
  rw [if_pos (by simp [a.isLt])]

/-- The links add no square and no octagon. -/
theorem withLinks_of_four_le {k : Fin 10} (hk : 4 ≤ k.val) (t : τ) :
    withLinks x (t, k) = x (t, k) := by
  simp [withLinks, Nat.not_lt.2 hk]

/-- A link leaves one arc at every corner of a face. -/
theorem arcSum_withLinks (f : τ × Fin 4) (b : Fin 4) :
    arcSum (withLinks x) f b = arcSum x f b + if f.2 = b then 0 else 1 := by
  have h : ∀ a b : Fin 4, ∑ k : Fin 10, arcNumber k a b * (if k.val < 4 then 1 else 0) =
      if a = b then 0 else 1 := by decide
  rw [show withLinks x = x + fun p => if p.2.val < 4 then 1 else 0 from rfl, arcSum_add,
    ← h f.2 b]
  rfl

/-- Coordinates with links are flat. -/
theorem IsFlatCoordinates.addLinks (hx : IsFlatCoordinates g x) :
    IsFlatCoordinates g (withLinks x) where
  matching f b := by
    rw [arcSum_withLinks, arcSum_withLinks, ← hx.matching f b, ← g.vertexMap_self f]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  compatible t k l hk hl hne := by
    rw [withLinks_of_four_le hk, withLinks_of_four_le hl]
    exact hx.compatible t k l hk hl hne
  octagon t k hk := by
    rw [withLinks_of_four_le (le_trans (by norm_num) hk)]
    exact hx.octagon t k hk

/-- A disc at level one is a link. -/
def IsLinkDisc (p : τ × Fin 10 × ℕ) : Prop := p.2.1.val < 4 ∧ p.2.2 = 0

instance (p : τ × Fin 10 × ℕ) : Decidable (IsLinkDisc p) := inferInstanceAs (Decidable (_ ∧ _))

/-- The disc of `x` which a disc that is no link is. -/
def innerPiece (p : τ × Fin 10 × ℕ) : τ × Fin 10 × ℕ :=
  (p.1, p.2.1, if p.2.1.val < 4 then p.2.2 - 1 else p.2.2)

/-- The arcs of links are first, and the others come one later. -/
theorem isPieceArc_withLinks {p : τ × Fin 10 × ℕ} {a b : Fin 4} {i : ℕ}
    (h : IsPieceArc (withLinks x) p a b i) :
    (i = 0 ↔ IsLinkDisc p) ∧ (i ≠ 0 → IsPieceArc x (innerPiece p) a b (i - 1)) := by
  obtain ⟨t, k, j⟩ := p
  obtain ⟨hj, harc, hi⟩ := h
  by_cases hkb : k.val = b.val
  · have hk : k.val < 4 := hkb ▸ b.isLt
    simp only [pieceLayer, if_pos hkb] at hi
    simp only [withLinks, if_pos hk] at hj
    subst hi
    refine ⟨⟨fun e => ⟨hk, e⟩, fun e => e.2⟩, fun hne => ⟨?_, harc, ?_⟩⟩
    · simp only [innerPiece, if_pos hk]
      omega
    · simp only [pieceLayer, innerPiece, if_pos hkb, if_pos hk]
  · have hk : 4 ≤ k.val := by
      rcases eq_or_isMiddleType_of_arcNumber harc with e | e
      exacts [absurd e hkb, e]
    have hb : b.val < 4 := b.isLt
    rw [withLinks_of_four_le hk] at hj
    simp only [pieceLayer, if_neg hkb, withLinks, Fin.val_castLE, Nat.not_lt.2 hk, hb, if_false,
        add_zero,
      if_true] at hi
    refine ⟨⟨fun e => ?_, fun e => absurd e.1 (Nat.not_lt.2 hk)⟩, fun _ => ⟨?_, harc, ?_⟩⟩
    · split_ifs at hi <;> omega
    · simp only [innerPiece, if_neg (Nat.not_lt.2 hk)]
      exact hj
    · simp only [pieceLayer, innerPiece, if_neg hkb, if_neg (Nat.not_lt.2 hk)]
      split_ifs at hi ⊢ <;> omega

/-- The sides of coordinates with links: links are seen from their vertices. -/
def linksSide (ν : τ × Fin 10 × ℕ → ZMod 2) (p : τ × Fin 10 × ℕ) : ZMod 2 :=
  if IsLinkDisc p then 0 else ν (innerPiece p)

/-- A side choice extends over the links. -/
theorem IsSideChoice.addLinks {ν : τ × Fin 10 × ℕ → ZMod 2} (hν : IsSideChoice g x ν) :
    IsSideChoice g (withLinks x) (linksSide ν) := by
  intro p q a b i hab hp hq hqa
  obtain ⟨hp0, hp1⟩ := isPieceArc_withLinks hp
  obtain ⟨hq0, hq1⟩ := isPieceArc_withLinks hqa
  rcases eq_or_ne i 0 with hi | hi
  · obtain ⟨hkp, -⟩ := hp0.1 hi
    obtain ⟨hkq, -⟩ := hq0.1 hi
    have hrev : ∀ (k : Fin 10) (a b : Fin 4), arcNumber k a b = 1 → k.val < 4 →
        layerReversal k b = 0 := by decide
    simp only [linksSide, if_pos (hp0.1 hi), if_pos (hq0.1 hi), hrev _ _ _ hp.2.1 hkp,
      hrev _ _ _ hqa.2.1 hkq]
  · simp only [linksSide, if_neg (fun h => hi (hp0.2 h)), if_neg (fun h => hi (hq0.2 h))]
    exact hν (innerPiece p) (innerPiece q) a b (i - 1) hab (hp1 hi) hq (hq1 hi)

/-- The points at level one from a corner at `v`. -/
def flatLink (g : TetrahedralGluing τ) (x : τ × Fin 10 → ℕ) (v : g.space) : Set g.space :=
  ⋃ t, toSpace g t '' {y | ∃ a, g.vertex t a = v ∧ cornerLevel (withLinks x) t a y = 1}

/-- The flat surface without its links. -/
def flatMain (g : TetrahedralGluing τ) (x : τ × Fin 10 → ℕ) : Set g.space :=
  flatSurface (withLinks x) g \ ⋃ v, flatLink g x v

variable (hx : IsFlatCoordinates g x)

include hx

/-- Level one is crossed in the same corners on glued faces. -/
theorem IsFlatCoordinates.linkLevel_glued {v : g.space} {a : Fin 4} {y : stdSimplex ℝ (Fin 4)}
    (hy : (y : Fin 4 → ℝ) a = 0) :
    (∃ b, g.vertex (g.partner (t, a)).1 b = v ∧ cornerLevel (withLinks x) (g.partner (t, a)).1 b
      (permPoint (g.vertexMap (t, a)) y) = 1) ↔
    ∃ b, g.vertex t b = v ∧ cornerLevel (withLinks x) t b y = 1 := by
  set σ := g.vertexMap (t, a)
  have hbig : ∀ (u : τ) (c : Fin 4) (z : stdSimplex ℝ (Fin 4)), (z : Fin 4 → ℝ) c = 0 →
      cornerLevel (withLinks x) u c z ≠ 1 := fun u c z hz he => by
    have h := hx.addLinks.lt_cornerLevel_of_face (t := u) hz
    rw [he, triangles_withLinks, Nat.cast_add, Nat.cast_one] at h
    linarith [(Nat.cast_nonneg (triangles x u c) : (0 : ℝ) ≤ _)]
  have hlev : ∀ b, b ≠ a → cornerLevel (withLinks x) (g.partner (t, a)).1 (σ b) (permPoint σ y) =
      cornerLevel (withLinks x) t b y := fun b hb =>
    hx.addLinks.cornerLevel_glued hb hy fun c => permPoint_apply σ y c
  constructor
  · rintro ⟨b', hv, h⟩
    obtain ⟨b, rfl⟩ := σ.surjective b'
    have hb : b ≠ a := by
      rintro rfl
      exact hbig _ _ _ (by rw [permPoint_apply, hy]) h
    exact ⟨b, (vertex_vertexMap g hb.symm).symm.trans hv, by rwa [hlev b hb] at h⟩
  · rintro ⟨b, hv, h⟩
    have hb : b ≠ a := by
      rintro rfl
      exact hbig _ _ _ hy h
    exact ⟨σ b, (vertex_vertexMap g hb.symm).trans hv, by rwa [hlev b hb]⟩

/-- A link meets a tetrahedron at level one from the corners at its vertex. -/
theorem IsFlatCoordinates.tetrahedronPart_flatLink (v : g.space) (t : τ) :
    g.tetrahedronPart t (flatLink g x v) =
      {y : stdSimplex ℝ (Fin 4) | ∃ a, g.vertex t a = v ∧ cornerLevel (withLinks x) t a y = 1} := by
  obtain ⟨S, hS⟩ := g.exists_tetrahedronPart_eq
    (fun t => {y : stdSimplex ℝ (Fin 4) | ∃ a, g.vertex t a = v ∧ cornerLevel (withLinks x)
        t a y = 1})
    fun u a y hy => hx.linkLevel_glued hy
  suffices flatLink g x v = S from this ▸ hS t
  refine Subset.antisymm ?_ fun z => ?_
  · simp only [flatLink, iUnion_subset_iff, image_subset_iff]
    exact fun u y hy => (hS u).superset hy
  · refine Quot.inductionOn z fun p hp => ?_
    exact mem_iUnion.2 ⟨p.1, p.2, (hS p.1).subset hp, rfl⟩

omit hx in
/-- The discs at level one are the discs of the flat surface that are links. -/
theorem mem_flatPiece_corner {a : Fin 4} {y : stdSimplex ℝ (Fin 4)} :
    y ∈ flatPiece (withLinks x) t ⟨a.val, by omega⟩ 0 ↔
      cornerLevel (withLinks x) t a y = 1 := by
  simp [mem_flatPiece_iff, discLevel]

/-- **A link has the link coordinates.** -/
theorem IsFlatCoordinates.hasPieceCoordinates_flatLink (v : g.space) :
    g.HasPieceCoordinates (flatLink g x v) (g.linkCoordinates v) := by
  classical
  intro t
  have hk : ∀ p : Σ k : Fin 10, Fin (g.linkCoordinates v (t, k)),
      ∃ hk : p.1.val < 4, g.vertex t ⟨p.1.val, hk⟩ = v ∧ p.2.val = 0 := by
    rintro ⟨k, j, hi⟩
    simp only [linkCoordinates] at hi
    by_cases h : k.val < 4
    · rw [dif_pos h] at hi
      by_cases hv : g.vertex t ⟨k.val, h⟩ = v
      · rw [if_pos hv] at hi
        exact ⟨h, hv, by dsimp only; omega⟩
      · rw [if_neg hv] at hi
        omega
    · rw [dif_neg h] at hi
      omega
  have hpos : ∀ a : Fin 4, 0 < withLinks x (t, (⟨a.val, by omega⟩ : Fin 7).castLE
      (by norm_num)) := fun a => by
    simp [NormalSurfaces.withLinks, a.isLt]
  refine ⟨fun p => flatPiece (withLinks x) t ⟨p.1.val, by have := (hk p).1; omega⟩ 0,
    fun p => ?_, fun p q hpq => ?_, ?_⟩
  · obtain ⟨h4, -, -⟩ := hk p
    have h := hx.addLinks.isPieceOfType_level (t := t)
      (hpos ⟨p.1.val, h4⟩) (r := 0) (by norm_num)
    beta_reduce
    convert h using 1
    · exact Fin.ext rfl
    · ext y
      simp [mem_flatPiece_iff]
  · refine hx.addLinks.disjoint_flatPiece (hpos ⟨p.1.val, (hk p).1⟩) (hpos ⟨q.1.val, (hk q).1⟩)
      fun ⟨e, _⟩ => hpq ?_
    obtain ⟨k, i⟩ := p
    obtain ⟨k', i'⟩ := q
    obtain rfl : k = k' := Fin.ext (Fin.mk.inj_iff.1 e)
    exact congrArg (Sigma.mk k) (Fin.ext ((hk ⟨k, i⟩).2.2.trans (hk ⟨k, i'⟩).2.2.symm))
  · rw [hx.tetrahedronPart_flatLink]
    ext y
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨a, hv, h⟩
      refine ⟨⟨a.castLE (by norm_num), ⟨0, by simp [linkCoordinates, hv]⟩⟩, ?_⟩
      exact mem_flatPiece_corner.2 h
    · rintro ⟨p, hp⟩
      obtain ⟨h4, hv, -⟩ := hk p
      exact ⟨⟨p.1.val, h4⟩, hv, mem_flatPiece_corner.1 hp⟩

/-- The main part meets a tetrahedron in the discs that are no links. -/
theorem IsFlatCoordinates.tetrahedronPart_flatMain (t : τ) :
    g.tetrahedronPart t (flatMain g x) =
      ⋃ (k : Fin 7) (j : ℕ) (_ : j < withLinks x (t, k.castLE (by norm_num)))
        (_ : ¬IsLinkDisc (t, k.castLE (by norm_num), j)),
        flatPiece (withLinks x) t k j := by
  ext y
  have h1 : y ∈ g.tetrahedronPart t (flatSurface (withLinks x) g) ↔
      ∃ k j, j < withLinks x (t, Fin.castLE (by norm_num) k) ∧
        y ∈ flatPiece (withLinks x) t k j := by
    rw [hx.addLinks.tetrahedronPart_flatSurface, flatBand_singleton]
    simp
  have h2 : toSpace g t y ∈ (⋃ v, flatLink g x v) ↔
      ∃ a, cornerLevel (withLinks x) t a y = 1 := by
    simp only [mem_iUnion]
    constructor
    · rintro ⟨v, h⟩
      obtain ⟨a, -, ha⟩ := (hx.tetrahedronPart_flatLink v t).subset h
      exact ⟨a, ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨g.vertex t a, (hx.tetrahedronPart_flatLink _ t).superset ⟨a, rfl, ha⟩⟩
  simp only [mem_iUnion]
  constructor
  · rintro ⟨hs, hl⟩
    obtain ⟨k, j, hj, hy⟩ := h1.1 hs
    refine ⟨k, j, hj, fun ⟨hk, h0⟩ => hl (h2.2 ⟨⟨k.val, hk⟩, ?_⟩), hy⟩
    simp only at h0
    subst h0
    exact mem_flatPiece_corner.1 hy
  · rintro ⟨k, j, hj, hlink, hy⟩
    refine ⟨h1.2 ⟨k, j, hj, hy⟩, fun h => ?_⟩
    obtain ⟨a, ha⟩ := h2.1 h
    have hpos : 0 < withLinks x
        (t, (⟨a.val, by omega⟩ : Fin 7).castLE (by norm_num)) := by
      simp [NormalSurfaces.withLinks, a.isLt]
    rw [mem_flatPiece_iff] at hy
    obtain ⟨e, e'⟩ := hx.addLinks.eq_of_near hj hpos (y := y) (by simp [hy])
      (by simp [discLevel, a.isLt, ha])
    exact hlink ⟨e ▸ a.isLt, e'⟩

/-- **The main part has the coordinates given at first.** -/
theorem IsFlatCoordinates.hasPieceCoordinates_flatMain :
    g.HasPieceCoordinates (flatMain g x) x := by
  intro t
  have hk : ∀ p : Σ k : Fin 10, Fin (x (t, k)), p.1.val < 7 := fun p => by
    by_contra h
    have h2 := p.2.isLt
    have h3 := hx.octagon t p.1 (not_lt.1 h)
    omega
  have hc : ∀ p : Σ k : Fin 10, Fin (x (t, k)),
      (⟨p.1.val, hk p⟩ : Fin 7).castLE (by norm_num) = p.1 := fun p => Fin.ext rfl
  have hlt : ∀ p : Σ k : Fin 10, Fin (x (t, k)), (p.2.val + if p.1.val < 4 then 1 else 0) <
      withLinks x (t, p.1) := fun p => by
    have := p.2.isLt
    simp only [NormalSurfaces.withLinks]
    omega
  refine ⟨fun p => flatPiece (withLinks x) t ⟨p.1.val, hk p⟩
    (p.2.val + if p.1.val < 4 then 1 else 0), fun p => ?_, fun p q hpq => ?_, ?_⟩
  · have h := hx.addLinks.isPieceOfType_level (t := t) (k := ⟨p.1.val, hk p⟩)
      (j := p.2.val + if p.1.val < 4 then 1 else 0) (by rw [hc]; exact hlt p) (r := 0)
      (by norm_num)
    rw [hc] at h
    convert h using 1
    ext y
    simp only [mem_flatPiece_iff, add_zero, mem_ofPred_eq]
  · refine hx.addLinks.disjoint_flatPiece (by rw [hc]; exact hlt p) (by rw [hc]; exact hlt q)
      fun ⟨e, e'⟩ => hpq ?_
    obtain ⟨k, i⟩ := p
    obtain ⟨k', i'⟩ := q
    obtain rfl : k = k' := Fin.ext (Fin.mk.inj_iff.1 e)
    exact congrArg (Sigma.mk k) (Fin.ext (Nat.add_right_cancel e'))
  · rw [hx.tetrahedronPart_flatMain]
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨k, j, hj, hlink, hy⟩
      simp only [IsLinkDisc, not_and, Fin.val_castLE] at hlink
      by_cases hk4 : k.val < 4
      · have := hlink hk4
        simp only [NormalSurfaces.withLinks, Fin.val_castLE, if_pos hk4] at hj
        refine ⟨⟨k.castLE (by norm_num), ⟨j - 1, by omega⟩⟩, ?_⟩
        simp only [Fin.val_castLE, if_pos hk4, Nat.sub_add_cancel (Nat.pos_of_ne_zero this)]
        exact hy
      · simp only [NormalSurfaces.withLinks, Fin.val_castLE, if_neg hk4, add_zero] at hj
        exact ⟨⟨k.castLE (by norm_num), ⟨j, hj⟩⟩, by
          simpa only [Fin.val_castLE, if_neg hk4, add_zero] using hy⟩
    · rintro ⟨p, hy⟩
      refine ⟨⟨p.1.val, hk p⟩, _, by rw [hc]; exact hlt p, fun ⟨h4, h0⟩ => ?_, hy⟩
      simp only [Fin.val_castLE] at h4 h0
      simp [h4] at h0

omit hx in
/-- A crushing sphere has flat coordinates. -/
theorem IsCrushingSphere.isFlatCoordinates {n : ℕ} {g : TetrahedralGluing (Fin n)}
    {x : Fin n × Fin 10 → ℕ} (h : IsCrushingSphere g x) : IsFlatCoordinates g x where
  matching := (g.solvesAll_matchingEquations_iff x).1 h.solves
  compatible := h.compatible
  octagon := apply_eq_zero_of_octagonCount h.octagon

omit hx in
/-- **The discs of a crushing sphere have sides.** -/
theorem IsCrushingSphere.exists_isSideChoice {n : ℕ} {g : TetrahedralGluing (Fin n)}
    {x : Fin n × Fin 10 → ℕ} (h : IsCrushingSphere g x) (hrev : g.HasNoReversedEdge) :
    ∃ ν, IsSideChoice g x ν := by
  refine (g.isConnectedCoordinates_two_nsmul_or h.connected
    (apply_eq_zero_of_octagonCount h.octagon)).resolve_left fun h2 => ?_
  have hx := (g.solvesAll_matchingEquations_iff x).1 h.solves
  have he := HasEulerCharacteristic.add g hrev hx h.euler h.euler
  rw [← two_nsmul] at he
  have hle := HasEulerCharacteristic.le_two g
    (fun f b => by rw [two_nsmul]; exact g.arcSum_add_eq_partner hx hx f b)
    (fun t k l hk hl hne => (h.compatible t k l hk hl hne).imp (fun e => by simp [e])
      fun e => by simp [e])
    (fun t k hk => by simp [apply_eq_zero_of_octagonCount h.octagon t k hk]) hrev h2 he
  norm_num at hle

end NormalSurfaces
