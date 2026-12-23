/-
The slab about the main part of a flat surface with links.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.FlatBalls

/-!
# The slab about the main part

The collar of the flat surface with links, restricted to its main part, is an open embedding onto
the main slab, which is disjoint from the parts round the vertices.  Every point of the slab about
the whole surface is in the main slab or round a vertex.

## Main definitions and results

* `NormalSurfaces.mainSlab`: the points near the discs that are no links.
* `NormalSurfaces.IsFlatCoordinates.isOpenEmbedding_mainCollar`: the collar.
* `NormalSurfaces.IsFlatCoordinates.disjoint_levelBall_mainSlab`,
  `NormalSurfaces.IsFlatCoordinates.disjoint_levelBall`: the parts are disjoint.

This file contains lemmas and auxiliary definitions only.
-/

open Set Topology NormalSurface TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ} {t : τ}

/-- The points near the discs that are no links, the difference of levels being in `R`. -/
def mainSlab (g : TetrahedralGluing τ) (x : τ × Fin 10 → ℕ) (R : Set ℝ) : Set g.space :=
  ⋃ t, toSpace g t '' {y | ∃ (k : Fin 7) (j : ℕ),
    j < withLinks x (t, k.castLE (by norm_num)) ∧ ¬IsLinkDisc (t, k.castLE (by norm_num), j) ∧
      discLevel (withLinks x) t k y - (j + 1) ∈ R}

/-- The points of a slab about the surface. -/
theorem mem_mainSlab_iff {R : Set ℝ} {z : g.space} :
    z ∈ mainSlab g x R ↔ ∃ t k j, ∃ y : stdSimplex ℝ (Fin 4),
      j < withLinks x (t, Fin.castLE (n := 7) (m := 10) (by norm_num) k) ∧
      ¬IsLinkDisc (t, Fin.castLE (n := 7) (m := 10) (by norm_num) k, j) ∧
      discLevel (withLinks x) t k y - (j + 1) ∈ R ∧ toSpace g t y = z := by
  simp only [mainSlab, mem_iUnion, mem_image, mem_ofPred_eq]
  exact ⟨fun ⟨t, y, ⟨k, j, h1, h2, h3⟩, e⟩ => ⟨t, k, j, y, h1, h2, h3, e⟩,
    fun ⟨t, k, j, y, h1, h2, h3, e⟩ => ⟨t, y, ⟨k, j, h1, h2, h3⟩, e⟩⟩

variable (hx : IsFlatCoordinates g x)

include hx

/-- The main part is the main slab of width zero. -/
theorem IsFlatCoordinates.mainSlab_singleton : mainSlab g x {0} = flatMain g x := by
  have key : ∀ (t : τ) (y : stdSimplex ℝ (Fin 4)), y ∈ g.tetrahedronPart t (flatMain g x) ↔
      ∃ (k : Fin 7) (j : ℕ), j < withLinks x (t, k.castLE (by norm_num)) ∧
        ¬IsLinkDisc (t, k.castLE (by norm_num), j) ∧
          discLevel (withLinks x) t k y = j + 1 := fun t y => by
    rw [hx.tetrahedronPart_flatMain]
    simp only [mem_iUnion, mem_flatPiece_iff, exists_prop]
  refine Subset.antisymm ?_ fun z => Quot.inductionOn z fun p hp => ?_
  · intro z hz
    obtain ⟨t, k, j, y, h1, h2, h3, rfl⟩ := mem_mainSlab_iff.1 hz
    exact (key t y).2 ⟨k, j, h1, h2, sub_eq_zero.1 h3⟩
  · obtain ⟨k, j, h1, h2, h3⟩ := (key p.1 p.2).1 hp
    exact mem_mainSlab_iff.2 ⟨p.1, k, j, p.2, h1, h2, sub_eq_zero.2 h3, rfl⟩

/-- No point at a small level from a corner is near a disc that is no link. -/
theorem IsFlatCoordinates.not_near_of_cornerLevel_le {η : ℝ} (hη : η < 1 / 2) {a : Fin 4}
    {k : Fin 7} {j : ℕ} (hj : j < withLinks x (t, k.castLE (by norm_num)))
    (hl : ¬IsLinkDisc (t, k.castLE (by norm_num), j)) {y : stdSimplex ℝ (Fin 4)}
    (ha : cornerLevel (withLinks x) t a y ≤ 1 + η) :
    ¬|discLevel (withLinks x) t k y - (j + 1)| ≤ η := by
  intro h
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hT : (1 : ℝ) ≤ triangles (withLinks x) t a := by
    rw [triangles_withLinks]
    simp
  by_cases hk : k.val < 4
  · simp only [discLevel, dif_pos hk] at h1 h2
    have hj0 : j ≠ 0 := fun e => hl ⟨hk, e⟩
    have hjT : (j : ℝ) + 1 ≤ triangles (withLinks x) t ⟨k.val, hk⟩ := by
      exact_mod_cast Nat.succ_le_of_lt hj
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.pos_of_ne_zero hj0
    rcases eq_or_ne (⟨k.val, hk⟩ : Fin 4) a with rfl | hne
    · linarith
    · linarith [hx.addLinks.cornerLevel_add_cornerLevel_ge (t := t) hne y]
  · simp only [discLevel, dif_neg hk] at h1 h2
    have hjQ : (j : ℝ) + 1 ≤ squares (withLinks x) t ⟨k.val - 4, by omega⟩ := by
      have : withLinks x (t, k.castLE (by norm_num)) =
          squares (withLinks x) t ⟨k.val - 4, by omega⟩ :=
        congrArg (withLinks x) (Prod.ext rfl (Fin.ext (show k.val = k.val - 4 + 4 by omega)))
      exact_mod_cast this ▸ Nat.succ_le_of_lt hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    by_cases hn : IsNearSide ⟨k.val - 4, by omega⟩ a
    · linarith [hx.addLinks.squareLevel_le (t := t) hn y]
    · linarith [hx.addLinks.le_squareLevel (t := t) hn y]

/-- A point at a small level from some corner is so in every tetrahedron. -/
theorem IsFlatCoordinates.exists_cornerLevel_le {η : ℝ} (hη : η < 1 / 2)
    {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)} (h : Quot.mk g.Glued p = Quot.mk g.Glued q) {a : Fin 4}
    (ha : cornerLevel (withLinks x) p.1 a p.2 ≤ 1 + η) :
    ∃ b, g.vertex q.1 b = g.vertex p.1 a ∧ cornerLevel (withLinks x) q.1 b q.2 ≤ 1 + η := by
  have key : ∀ (t : τ) (i : Fin 4) (y : stdSimplex ℝ (Fin 4)), (y : Fin 4 → ℝ) i = 0 →
      ∀ v : g.space, ((∃ b, g.vertex (g.partner (t, i)).1 b = v ∧
        cornerLevel (withLinks x) (g.partner (t, i)).1 b (permPoint (g.vertexMap (t, i)) y) ≤
          1 + η) ↔ ∃ b, g.vertex t b = v ∧ cornerLevel (withLinks x) t b y ≤ 1 + η) := by
    intro t i y hy v
    have hbig : ∀ (u : τ) (c : Fin 4) (z : stdSimplex ℝ (Fin 4)), (z : Fin 4 → ℝ) c = 0 →
        ¬cornerLevel (withLinks x) u c z ≤ 1 + η := fun u c z hz hle => by
      have h := hx.addLinks.lt_cornerLevel_of_face (t := u) hz
      rw [triangles_withLinks, Nat.cast_add, Nat.cast_one] at h
      linarith [(Nat.cast_nonneg (triangles x u c) : (0 : ℝ) ≤ _)]
    have hlev : ∀ b, b ≠ i → cornerLevel (withLinks x) (g.partner (t, i)).1
        (g.vertexMap (t, i) b) (permPoint (g.vertexMap (t, i)) y) =
          cornerLevel (withLinks x) t b y := fun b hb =>
      hx.addLinks.cornerLevel_glued hb hy fun c => permPoint_apply _ y c
    constructor
    · rintro ⟨b', hv, hle⟩
      obtain ⟨b, rfl⟩ := (g.vertexMap (t, i)).surjective b'
      have hb : b ≠ i := by
        rintro rfl
        exact hbig _ _ _ (by rw [permPoint_apply, hy]) hle
      exact ⟨b, (vertex_vertexMap g hb.symm).symm.trans hv, by rwa [hlev b hb] at hle⟩
    · rintro ⟨b, hv, hle⟩
      have hb : b ≠ i := by
        rintro rfl
        exact hbig _ _ _ hy hle
      exact ⟨g.vertexMap (t, i) b, (vertex_vertexMap g hb.symm).trans hv, by rwa [hlev b hb]⟩
  exact (congrArg (Quot.lift (fun r : Σ _ : τ, stdSimplex ℝ (Fin 4) =>
    ∃ b, g.vertex r.1 b = g.vertex p.1 a ∧ cornerLevel (withLinks x) r.1 b r.2 ≤ 1 + η)
      (fun r r' hr => by
        obtain ⟨t, y⟩ := r
        obtain ⟨u, y'⟩ := r'
        obtain ⟨i, hi, rfl, rfl⟩ := (g.glued_iff _ _).1 hr
        exact propext (key t i y hi _).symm)) h).mp ⟨a, rfl, ha⟩

/-- **The parts round the vertices miss the main slab.** -/
theorem IsFlatCoordinates.disjoint_levelBall_mainSlab {η : ℝ} (hη : η < 1 / 2) (v : g.space) :
    Disjoint (levelBall g x v (1 + η)) (mainSlab g x {r | |r| ≤ η}) := by
  refine Set.disjoint_left.2 fun z hz hz' => ?_
  simp only [levelBall, mem_iUnion, mem_image, mem_ofPred_eq] at hz
  obtain ⟨t, y, ⟨a, -, ha⟩, rfl⟩ := hz
  obtain ⟨u, k, j, y', hj, hl, hy', he⟩ := mem_mainSlab_iff.1 hz'
  obtain ⟨b, -, hb⟩ := hx.exists_cornerLevel_le hη (p := ⟨t, y⟩) (q := ⟨u, y'⟩) he.symm ha
  exact hx.not_near_of_cornerLevel_le hη hj hl hb hy'

/-- **The parts round different vertices are disjoint.** -/
theorem IsFlatCoordinates.disjoint_levelBall {η : ℝ} (hη : η < 1 / 2) {v w : g.space}
    (hvw : v ≠ w) : Disjoint (levelBall g x v (1 + η)) (levelBall g x w (1 + η)) := by
  refine Set.disjoint_left.2 fun z hz hz' => hvw ?_
  simp only [levelBall, mem_iUnion, mem_image, mem_ofPred_eq] at hz hz'
  obtain ⟨t, y, ⟨a, hav, ha⟩, rfl⟩ := hz
  obtain ⟨u, y', ⟨b, hbw, hb⟩, he⟩ := hz'
  obtain ⟨c, hc, hcl⟩ := hx.exists_cornerLevel_le hη (p := ⟨t, y⟩) (q := ⟨u, y'⟩) he.symm ha
  rw [← hav, ← hbw, ← hc]
  dsimp only at hcl
  exact congrArg _ (hx.eq_of_cornerLevel_lt (t := u) (y := y') (by linarith) (by linarith))

omit hx in
/-- The collar of the main part. -/
noncomputable def mainCollar (g : TetrahedralGluing τ) (x : τ × Fin 10 → ℕ)
    (ν : τ × Fin 10 × ℕ → ZMod 2) (η : ℝ) (q : flatMain g x × ℝ) : g.space :=
  flatCollar g (withLinks x) (linksSide ν) η (⟨q.1, q.1.2.1⟩, q.2)

/-- **The collar of the main part.**  It is an open embedding onto the main slab which keeps the
part and carries the height `r` to the offset `collarHeight η r` from it. -/
theorem IsFlatCoordinates.isOpenEmbedding_mainCollar [Finite τ]
    {ν : τ × Fin 10 × ℕ → ZMod 2} (hν : IsSideChoice g x ν) {η : ℝ} (hη : 0 < η)
    (hη' : η < 1 / 2) :
    IsOpenEmbedding (mainCollar g x ν η) ∧ range (mainCollar g x ν η) = mainSlab g x {r | |r| < η} ∧
      (∀ z, mainCollar g x ν η (z, 0) = z) ∧
        ∀ q, flatOffset g (withLinks x) (linksSide ν) (mainCollar g x ν η q) =
          collarHeight η q.2 := by
  have := g.t2Space_space
  obtain ⟨hc, hr, h0⟩ := hx.addLinks.isOpenEmbedding_flatCollar hν.addLinks hη hη'
  let ι : flatMain g x → flatSurface (withLinks x) g := fun z => ⟨z, z.2.1⟩
  have hclosed : IsClosed (⋃ v, flatLink g x v) := by
    rw [show (⋃ v, flatLink g x v) = ⋃ t, toSpace g t '' ⋃ a : Fin 4,
        {y : stdSimplex ℝ (Fin 4) | cornerLevel (withLinks x) t a y = 1} by
      ext z
      simp only [flatLink, mem_iUnion, mem_image, mem_ofPred_eq]
      exact ⟨fun ⟨_, t, y, ⟨a, _, h⟩, e⟩ => ⟨t, y, ⟨a, h⟩, e⟩,
        fun ⟨t, y, ⟨a, h⟩, e⟩ => ⟨g.vertex t a, t, y, ⟨a, rfl, h⟩, e⟩⟩]
    refine isClosed_iUnion_of_finite fun t => (IsCompact.image ?_ (continuous_quot_mk.comp
      (continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4))))).isClosed
    exact (isClosed_iUnion_of_finite fun a : Fin 4 => isClosed_eq
      (Eq.mp (by simp only [discLevel_cornerType])
        (continuous_discLevel (withLinks x) t (cornerType a))) continuous_const).isCompact
  have hι : IsOpenEmbedding ι := by
    refine ⟨IsEmbedding.of_comp (by fun_prop) continuous_subtype_val IsEmbedding.subtypeVal, ?_⟩
    rw [show range ι = (Subtype.val ⁻¹' ⋃ v, flatLink g x v)ᶜ by
      ext z
      exact ⟨fun ⟨w, hw⟩ h => w.2.2 (by rw [← hw] at h; exact h), fun h => ⟨⟨z, z.2, h⟩, rfl⟩⟩]
    exact (hclosed.preimage continuous_subtype_val).isOpen_compl
  have hoff : ∀ z : flatMain g x, ∀ r : ℝ, |r| < 1 / 2 →
      flatShift g (withLinks x) (linksSide ν) r z ∈ mainSlab g x {s | |s| = |r|} ∧
        flatOffset g (withLinks x) (linksSide ν) (flatShift g (withLinks x) (linksSide ν) r z) =
          r := by
    intro z r hr
    obtain ⟨z, hz⟩ := z
    rw [← hx.mainSlab_singleton] at hz
    obtain ⟨t, k, j, y, hj, hl, hy, rfl⟩ := mem_mainSlab_iff.1 hz
    have hnear : |discLevel (withLinks x) t k y - (j + 1)| < 1 / 2 := by
      rw [show discLevel (withLinks x) t k y - (j + 1) = 0 from hy]
      norm_num
    have hlev := hx.addLinks.discLevel_shifted (ν := linksSide ν) hj hnear hr
    show flatShift g (withLinks x) (linksSide ν) r (toSpace g t y) ∈ _ ∧
      flatOffset g (withLinks x) (linksSide ν)
        (flatShift g (withLinks x) (linksSide ν) r (toSpace g t y)) = r
    rw [hx.addLinks.flatShift_toSpace hν.addLinks hj hnear hr]
    refine ⟨mem_mainSlab_iff.2 ⟨t, k, j, _, hj, hl, ?_, rfl⟩, ?_⟩
    · show |_| = |r|
      rw [hlev, abs_signedBy]
    · rw [hx.addLinks.flatOffset_toSpace hν.addLinks hj (by rw [hlev, abs_signedBy]; exact hr),
        hlev, signedBy_self]
  have hcoe : ∀ q, mainCollar g x ν η q =
      flatShift g (withLinks x) (linksSide ν) (collarHeight η q.2) q.1 := fun q => rfl
  refine ⟨hc.comp (hι.prodMap IsOpenEmbedding.id), ?_, fun z => h0 (ι z), fun q => ?_⟩
  · refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨q, rfl⟩
      have hlt := abs_collarHeight_lt hη q.2
      obtain ⟨t, k, j, y, hj, hl, hy, e⟩ :=
        mem_mainSlab_iff.1 (hoff q.1 _ (hlt.trans hη')).1
      exact mem_mainSlab_iff.2 ⟨t, k, j, y, hj, hl,
        show |_| < η from (show |_| = _ from hy).trans_lt hlt, e⟩
    · obtain ⟨t, k, j, y, hj, hl, hy, rfl⟩ := mem_mainSlab_iff.1 hz
      have hnear : |discLevel (withLinks x) t k y - (j + 1)| < 1 / 2 :=
        (show _ < η from hy).trans hη'
      have hin : toSpace g t y ∈ flatSlab g (withLinks x) {r | |r| < η} :=
        mem_iUnion.2 ⟨t, y, ⟨k, j, hj, hy⟩, rfl⟩
      rw [← hr] at hin
      obtain ⟨⟨w, r⟩, hw⟩ := hin
      have hwmain : (w : g.space) ∈ flatMain g x := by
        have hη'' : |collarHeight η r| < 1 / 2 := (abs_collarHeight_lt hη r).trans hη'
        have hwS : (w : g.space) ∈ flatSlab g (withLinks x) {s | |s| ≤ 0} := by
          have := hx.addLinks.flatSlab_singleton.superset w.2
          simpa [flatSlab, flatBand] using this
        obtain ⟨h1, h2, h3⟩ := hx.addLinks.flatShift_spec hν.addLinks (η := 0) (by norm_num) hwS
        rw [abs_nonpos_iff.1 h1] at h2
        have hback : flatShift g (withLinks x) (linksSide ν) 0 (toSpace g t y) = w := by
          rw [← hw]
          exact ((h3 _ hη'').2.1 0 (by norm_num)).trans h2
        rw [← hback, hx.addLinks.flatShift_toSpace hν.addLinks hj hnear (by norm_num),
          ← hx.mainSlab_singleton]
        refine mem_mainSlab_iff.2 ⟨t, k, j, _, hj, hl, ?_, rfl⟩
        rw [mem_singleton_iff, hx.addLinks.discLevel_shifted hj hnear (by norm_num)]
        simp [signedBy]
      exact ⟨(⟨w, hwmain⟩, r), hw⟩
  · rw [hcoe]
    exact (hoff q.1 _ ((abs_collarHeight_lt hη q.2).trans hη')).2

end NormalSurfaces
