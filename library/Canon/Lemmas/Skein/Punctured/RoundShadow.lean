/-
The image on the punctured torus of the rounded diamond round the puncture.
-/
import Canon.Lemmas.Skein.Punctured.Diagonals
import Canon.Lemmas.Skein.Punctured.DiamondCross

/-!
# The image of the rounded diamond

The image on the punctured torus of the rounded diamond `Skein.Punctured.roundSet` is what
remains of the image of the diamond `Skein.Punctured.dia` when the parts removed by the two
smoothings at the corners `(1/2, 0)` and `(0, 1/2)` are taken away and the arcs of the two
smoothings are put in (`Skein.Punctured.proj_image_roundSet`).

The proof follows the eight half sides of the diamond: on the ray from a corner `X` in the
direction `ν`, the point at distance `r ≤ 1/2` has its image in the image of the removed part
exactly when `r` is at most the end `t` of the arc (`proj_ray_mem_image_iff`), so that the
points of a side of the diamond whose images are off both removed parts are those of the open
trimmed side (`side_trim`), and the ends of the trimmed side lie in the arcs.
-/

open Set

noncomputable section

namespace Skein.Punctured

/-! ### The plane and the lattice -/

/-- A point of an antidiagonal `x + y = 1/2` or of a diagonal `x - y = ± 1/2` is off the
lattice. -/
theorem notMem_lattice_of_diagonal {z : ℝ × ℝ}
    (h : z.1 + z.2 = 1 / 2 ∨ z.1 - z.2 = 1 / 2 ∨ z.2 - z.1 = 1 / 2) : z ∉ lattice := by
  intro hz
  obtain ⟨m, k, hm, hk⟩ := Cover.mem_lattice_iff_exists.1 hz
  rw [hm, hk] at h
  rcases h with h | h | h
  · have h2 : (2 * (m + k) : ℤ) = 1 := by
      have : (2 * ((m : ℝ) + k)) = 1 := by linarith
      exact_mod_cast this
    omega
  · have h2 : (2 * (m - k) : ℤ) = 1 := by
      have : (2 * ((m : ℝ) - k)) = 1 := by linarith
      exact_mod_cast this
    omega
  · have h2 : (2 * (k - m) : ℤ) = 1 := by
      have : (2 * ((k : ℝ) - m)) = 1 := by linarith
      exact_mod_cast this
    omega

/-! ### Rays and sides -/

/-- On a diagonal ray from `X`, off the lattice, of length `1/2`, the points whose image lies in
the image of a subset `G` of the ball of radius `1/8` about `X` which meets the ray in the segment
up to `t < 1/8` are the points of this segment: a lattice translate of a point of the ray which
lies in the ball is the point itself. -/
theorem proj_ray_mem_image_iff {X ν : ℝ × ℝ} {G : Set (ℝ × ℝ)} {t : ℝ}
    (hG : G ⊆ Metric.ball X (1 / 8)) (hGl : ∀ g ∈ G, g ∉ lattice)
    (hν₁ : |ν.1| = 1) (hν₂ : |ν.2| = 1) (hX : ∀ r : ℝ, X + r • ν ∉ lattice) (ht : t < 1 / 8)
    (ray : ∀ r : ℝ, 0 ≤ r → X + r • ν ∈ Metric.ball X (1 / 8) → (X + r • ν ∈ G ↔ r ≤ t))
    {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) :
    proj (X + r • ν) ∈ proj '' G ↔ r ≤ t := by
  have hball : ∀ s : ℝ, 0 ≤ s → s < 1 / 8 → X + s • ν ∈ Metric.ball X (1 / 8) := by
    intro s hs hs'
    rw [mem_ball_prod_iff]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      add_sub_cancel_left, abs_mul, hν₁, hν₂, mul_one, abs_of_nonneg hs]
    exact ⟨hs', hs'⟩
  constructor
  · rintro ⟨g, hg, hgr⟩
    have hgb := mem_ball_prod_iff.1 (hG hg)
    have hl := (proj_eq_proj_iff (hGl g hg) (hX r)).1 hgr
    obtain ⟨m, k, hm, hk⟩ := Cover.mem_lattice_iff_exists.1 hl
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at hm hk
    have h3 : |r * ν.1| ≤ 1 / 2 := by rw [abs_mul, hν₁, mul_one, abs_of_nonneg h0]; exact h1
    have h4 : |r * ν.2| ≤ 1 / 2 := by rw [abs_mul, hν₂, mul_one, abs_of_nonneg h0]; exact h1
    have hm0 : m = 0 := by
      suffices h : |(m : ℝ)| < 1 from Int.abs_lt_one_iff.1 (by exact_mod_cast h)
      have : (m : ℝ) = (g.1 - X.1) - r * ν.1 := by linarith
      rw [this]
      exact (abs_sub _ _).trans_lt (by linarith [hgb.1])
    have hk0 : k = 0 := by
      suffices h : |(k : ℝ)| < 1 from Int.abs_lt_one_iff.1 (by exact_mod_cast h)
      have : (k : ℝ) = (g.2 - X.2) - r * ν.2 := by linarith
      rw [this]
      exact (abs_sub _ _).trans_lt (by linarith [hgb.2])
    have hgeq : g = X + r • ν := by
      rw [hm0] at hm
      rw [hk0] at hk
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        push_cast at hm
        linarith
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        push_cast at hk
        linarith
    rw [hgeq] at hg
    exact (ray r h0 (hgeq ▸ hG (hgeq ▸ hg))).1 hg
  · intro hr
    exact ⟨_, (ray r h0 (hball r h0 (hr.trans_lt ht))).2 hr, rfl⟩

/-- A side `{A + r ν | 0 ≤ r ≤ 1/2}` of which the points with image in the image of `Ga` are
those with `r ≤ t` and the points with image in the image of `Gb` are those with `1/2 - r ≤ u`:
the points of the trimmed side have their image in `B`, which contains the images of the two
ends of the trimmed side, or off the images of `Ga` and `Gb`, and conversely the points of the
side with image off the images of `Ga` and `Gb` lie on the trimmed side. -/
theorem side_trim {A ν : ℝ × ℝ} {Ga Gb : Set (ℝ × ℝ)} {t u : ℝ} {B : Set Surface.puncturedTorus}
    (Ha : ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 → (proj (A + r • ν) ∈ proj '' Ga ↔ r ≤ t))
    (Hb : ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 → (proj (A + r • ν) ∈ proj '' Gb ↔ 1 / 2 - r ≤ u))
    (ht : 0 < t) (hu : 0 < u)
    (hta : proj (A + t • ν) ∈ B) (hub : proj (A + (1 / 2 - u) • ν) ∈ B) :
    (∀ z ∈ side A ν t (1 / 2 - u), proj z ∈ B ∨
      (z ∈ side A ν 0 (1 / 2) ∧ proj z ∉ proj '' Ga ∧ proj z ∉ proj '' Gb)) ∧
      ∀ z ∈ side A ν 0 (1 / 2), proj z ∉ proj '' Ga → proj z ∉ proj '' Gb →
        z ∈ side A ν t (1 / 2 - u) := by
  constructor
  · rintro _ ⟨r, ⟨hr1, hr2⟩, rfl⟩
    rcases hr1.eq_or_lt with h | h
    · exact Or.inl (h ▸ hta)
    rcases hr2.eq_or_lt with h' | h'
    · exact Or.inl (h' ▸ hub)
    have h0 : 0 ≤ r := by linarith
    have h1 : r ≤ 1 / 2 := by linarith
    refine Or.inr ⟨⟨r, ⟨h0, h1⟩, rfl⟩, ?_, ?_⟩
    · rw [Ha r h0 h1]
      linarith
    · rw [Hb r h0 h1]
      linarith
  · rintro _ ⟨r, ⟨h0, h1⟩, rfl⟩ ha hb
    rw [Ha r h0 h1] at ha
    rw [Hb r h0 h1] at hb
    exact ⟨r, ⟨by linarith, by linarith⟩, rfl⟩

/-- The diamond is the union of its four sides. -/
theorem dia_eq_union_side :
    dia = side (1 / 2, 0) (-1, 1) 0 (1 / 2) ∪ side (0, 1 / 2) (-1, -1) 0 (1 / 2) ∪
      side (-1 / 2, 0) (1, -1) 0 (1 / 2) ∪ side (0, -1 / 2) (1, 1) 0 (1 / 2) := by
  ext z
  simp only [dia, side, mem_ofPred_eq, mem_union, mem_image, mem_Icc]
  constructor
  · intro h
    rcases le_or_gt 0 z.1 with h1 | h1 <;> rcases le_or_gt 0 z.2 with h2 | h2
    · rw [abs_of_nonneg h1, abs_of_nonneg h2] at h
      exact Or.inl (Or.inl (Or.inl ⟨z.2, ⟨h2, by linarith⟩,
        Prod.ext (by simp; linarith) (by simp)⟩))
    · rw [abs_of_nonneg h1, abs_of_neg h2] at h
      exact Or.inr ⟨z.1, ⟨h1, by linarith⟩, Prod.ext (by simp) (by simp; linarith)⟩
    · rw [abs_of_neg h1, abs_of_nonneg h2] at h
      exact Or.inl (Or.inl (Or.inr ⟨-z.1, ⟨by linarith, by linarith⟩,
        Prod.ext (by simp) (by simp; linarith)⟩))
    · rw [abs_of_neg h1, abs_of_neg h2] at h
      exact Or.inl (Or.inr ⟨-z.2, ⟨by linarith, by linarith⟩,
        Prod.ext (by simp; linarith) (by simp)⟩)
  · rintro (((⟨r, ⟨h0, h1⟩, rfl⟩ | ⟨r, ⟨h0, h1⟩, rfl⟩) | ⟨r, ⟨h0, h1⟩, rfl⟩) |
      ⟨r, ⟨h0, h1⟩, rfl⟩)
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      ring
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      ring

/-! ### The rounded diamond -/

/-- The image of the rounded diamond is the shadow of the state whose arcs lie in the corners of
the diamond round the puncture: the image of the diamond without the parts removed at the two
corners, with the arcs of the two smoothings. -/
theorem proj_image_roundSet {G₁ G₃ Y₁ Y₂ Y₃ Y₄ : Set (ℝ × ℝ)} {t₁ t₁' t₂ t₂' t₃ t₃' t₄ t₄' : ℝ}
    (hG₁ : G₁ ⊆ Metric.ball ((1 / 2 : ℝ), (0 : ℝ)) (1 / 8))
    (hG₃ : G₃ ⊆ Metric.ball ((0 : ℝ), (1 / 2 : ℝ)) (1 / 8))
    (hY₁ : IsCornerArc (1 / 2, 0) (1, -1) (1, 1) (1 / 8) G₁ Y₁ t₁ t₁')
    (hY₂ : IsCornerArc (1 / 2, 0) (-1, 1) (-1, -1) (1 / 8) G₁ Y₂ t₂ t₂')
    (hY₃ : IsCornerArc (0, 1 / 2) (1, -1) (-1, -1) (1 / 8) G₃ Y₃ t₃ t₃')
    (hY₄ : IsCornerArc (0, 1 / 2) (-1, 1) (1, 1) (1 / 8) G₃ Y₄ t₄ t₄') :
    proj '' roundSet Y₁ Y₂ Y₃ Y₄ t₁ t₁' t₂ t₂' t₃ t₃' t₄ t₄' =
      (((proj '' dia \ proj '' G₁) ∪ proj '' (Y₁ ∪ Y₂)) \ proj '' G₃) ∪ proj '' (Y₃ ∪ Y₄) := by
  have hl₁ : ∀ g ∈ G₁, g ∉ lattice := fun g hg =>
    notMem_lattice_of_mem_ball (Or.inl (hG₁ hg))
  have hl₃ : ∀ g ∈ G₃, g ∉ lattice := fun g hg =>
    notMem_lattice_of_mem_ball (Or.inr (hG₃ hg))
  have e₁ : ∀ z : ℝ × ℝ, proj (z - (1, 0)) = proj z := fun z =>
    proj_eq_proj_of_sub_mem_lattice (by simpa using intCast_mem_lattice (-1, 0))
  have e₂ : ∀ z : ℝ × ℝ, proj (z - (0, 1)) = proj z := fun z =>
    proj_eq_proj_of_sub_mem_lattice (by simpa using intCast_mem_lattice (0, -1))
  -- the eight rays from the two corners
  have r₁ : ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 →
      (proj ((1 / 2, 0) + r • ((1 : ℝ), (-1 : ℝ))) ∈ proj '' G₁ ↔ r ≤ t₁) := fun r h0 h1 =>
    proj_ray_mem_image_iff hG₁ hl₁ (by simp) (by simp)
      (fun s => notMem_lattice_of_diagonal (Or.inl (by simp))) (hY₁.lt (by simp)) hY₁.ray h0 h1
  have r₁' : ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 →
      (proj ((1 / 2, 0) + r • ((1 : ℝ), (1 : ℝ))) ∈ proj '' G₁ ↔ r ≤ t₁') := fun r h0 h1 =>
    proj_ray_mem_image_iff hG₁ hl₁ (by simp) (by simp)
      (fun s => notMem_lattice_of_diagonal (Or.inr (Or.inl (by simp)))) (hY₁.lt' (by simp))
      hY₁.ray' h0 h1
  have r₂ : ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 →
      (proj ((1 / 2, 0) + r • ((-1 : ℝ), (1 : ℝ))) ∈ proj '' G₁ ↔ r ≤ t₂) := fun r h0 h1 =>
    proj_ray_mem_image_iff hG₁ hl₁ (by simp) (by simp)
      (fun s => notMem_lattice_of_diagonal (Or.inl (by simp))) (hY₂.lt (by simp)) hY₂.ray h0 h1
  have r₂' : ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 →
      (proj ((1 / 2, 0) + r • ((-1 : ℝ), (-1 : ℝ))) ∈ proj '' G₁ ↔ r ≤ t₂') := fun r h0 h1 =>
    proj_ray_mem_image_iff hG₁ hl₁ (by simp) (by simp)
      (fun s => notMem_lattice_of_diagonal (Or.inr (Or.inl (by simp)))) (hY₂.lt' (by simp))
      hY₂.ray' h0 h1
  have r₃ : ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 →
      (proj ((0, 1 / 2) + r • ((1 : ℝ), (-1 : ℝ))) ∈ proj '' G₃ ↔ r ≤ t₃) := fun r h0 h1 =>
    proj_ray_mem_image_iff hG₃ hl₃ (by simp) (by simp)
      (fun s => notMem_lattice_of_diagonal (Or.inl (by simp))) (hY₃.lt (by simp)) hY₃.ray h0 h1
  have r₃' : ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 →
      (proj ((0, 1 / 2) + r • ((-1 : ℝ), (-1 : ℝ))) ∈ proj '' G₃ ↔ r ≤ t₃') := fun r h0 h1 =>
    proj_ray_mem_image_iff hG₃ hl₃ (by simp) (by simp)
      (fun s => notMem_lattice_of_diagonal (Or.inr (Or.inr (by simp)))) (hY₃.lt' (by simp))
      hY₃.ray' h0 h1
  have r₄ : ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 →
      (proj ((0, 1 / 2) + r • ((-1 : ℝ), (1 : ℝ))) ∈ proj '' G₃ ↔ r ≤ t₄) := fun r h0 h1 =>
    proj_ray_mem_image_iff hG₃ hl₃ (by simp) (by simp)
      (fun s => notMem_lattice_of_diagonal (Or.inl (by simp))) (hY₄.lt (by simp)) hY₄.ray h0 h1
  have r₄' : ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 →
      (proj ((0, 1 / 2) + r • ((1 : ℝ), (1 : ℝ))) ∈ proj '' G₃ ↔ r ≤ t₄') := fun r h0 h1 =>
    proj_ray_mem_image_iff hG₃ hl₃ (by simp) (by simp)
      (fun s => notMem_lattice_of_diagonal (Or.inr (Or.inr (by simp)))) (hY₄.lt' (by simp))
      hY₄.ray' h0 h1
  -- the sides of the diamond seen from their far corners, up to the lattice
  have c₁ : ∀ r : ℝ, ((1 / 2 : ℝ), (0 : ℝ)) + r • ((-1 : ℝ), (1 : ℝ)) =
      (0, 1 / 2) + (1 / 2 - r) • ((1 : ℝ), (-1 : ℝ)) := fun r =>
    Prod.ext (by simp; ring) (by simp)
  have c₂ : ∀ r : ℝ, ((0 : ℝ), (1 / 2 : ℝ)) + r • ((-1 : ℝ), (-1 : ℝ)) =
      (1 / 2, 0) + (1 / 2 - r) • ((1 : ℝ), (1 : ℝ)) - (1, 0) := fun r =>
    Prod.ext (by simp; ring) (by simp; ring)
  have d₃ : ∀ r : ℝ, ((-1 / 2 : ℝ), (0 : ℝ)) + r • ((1 : ℝ), (-1 : ℝ)) =
      (1 / 2, 0) + r • ((1 : ℝ), (-1 : ℝ)) - (1, 0) := fun r =>
    Prod.ext (by simp; ring) (by simp)
  have c₃ : ∀ r : ℝ, ((-1 / 2 : ℝ), (0 : ℝ)) + r • ((1 : ℝ), (-1 : ℝ)) =
      (0, 1 / 2) + (1 / 2 - r) • ((-1 : ℝ), (1 : ℝ)) - (0, 1) := fun r =>
    Prod.ext (by simp; ring) (by simp; ring)
  have d₄ : ∀ r : ℝ, ((0 : ℝ), (-1 / 2 : ℝ)) + r • ((1 : ℝ), (1 : ℝ)) =
      (0, 1 / 2) + r • ((1 : ℝ), (1 : ℝ)) - (0, 1) := fun r =>
    Prod.ext (by simp) (by simp; ring)
  have c₄ : ∀ r : ℝ, ((0 : ℝ), (-1 / 2 : ℝ)) + r • ((1 : ℝ), (1 : ℝ)) =
      (1 / 2, 0) + (1 / 2 - r) • ((-1 : ℝ), (-1 : ℝ)) := fun r =>
    Prod.ext (by simp) (by simp; ring)
  -- the four sides
  have s₁ := side_trim (A := ((1 / 2 : ℝ), (0 : ℝ))) (ν := ((-1 : ℝ), (1 : ℝ))) (Ga := G₁)
    (Gb := G₃) (t := t₂) (u := t₃) (B := proj '' (Y₁ ∪ Y₂) ∪ proj '' (Y₃ ∪ Y₄)) r₂
    (fun r h0 h1 => by rw [c₁ r]; exact r₃ (1 / 2 - r) (by linarith) (by linarith))
    hY₂.pos hY₃.pos (Or.inl ⟨_, Or.inr hY₂.mem, rfl⟩)
    (Or.inr ⟨_, Or.inl hY₃.mem, by rw [c₁, sub_sub_cancel]⟩)
  have s₂ := side_trim (A := ((0 : ℝ), (1 / 2 : ℝ))) (ν := ((-1 : ℝ), (-1 : ℝ))) (Ga := G₃)
    (Gb := G₁) (t := t₃') (u := t₁') (B := proj '' (Y₁ ∪ Y₂) ∪ proj '' (Y₃ ∪ Y₄)) r₃'
    (fun r h0 h1 => by rw [c₂ r, e₁]; exact r₁' (1 / 2 - r) (by linarith) (by linarith))
    hY₃.pos' hY₁.pos' (Or.inr ⟨_, Or.inl hY₃.mem', rfl⟩)
    (Or.inl ⟨_, Or.inl hY₁.mem', by rw [c₂, sub_sub_cancel, e₁]⟩)
  have s₃ := side_trim (A := ((-1 / 2 : ℝ), (0 : ℝ))) (ν := ((1 : ℝ), (-1 : ℝ))) (Ga := G₁)
    (Gb := G₃) (t := t₁) (u := t₄) (B := proj '' (Y₁ ∪ Y₂) ∪ proj '' (Y₃ ∪ Y₄))
    (fun r h0 h1 => by rw [d₃ r, e₁]; exact r₁ r h0 h1)
    (fun r h0 h1 => by rw [c₃ r, e₂]; exact r₄ (1 / 2 - r) (by linarith) (by linarith))
    hY₁.pos hY₄.pos (Or.inl ⟨_, Or.inl hY₁.mem, by rw [d₃, e₁]⟩)
    (Or.inr ⟨_, Or.inr hY₄.mem, by rw [c₃, sub_sub_cancel, e₂]⟩)
  have s₄ := side_trim (A := ((0 : ℝ), (-1 / 2 : ℝ))) (ν := ((1 : ℝ), (1 : ℝ))) (Ga := G₃)
    (Gb := G₁) (t := t₄') (u := t₂') (B := proj '' (Y₁ ∪ Y₂) ∪ proj '' (Y₃ ∪ Y₄))
    (fun r h0 h1 => by rw [d₄ r, e₂]; exact r₄' r h0 h1)
    (fun r h0 h1 => by rw [c₄ r]; exact r₂' (1 / 2 - r) (by linarith) (by linarith))
    hY₄.pos' hY₂.pos' (Or.inr ⟨_, Or.inr hY₄.mem', by rw [d₄, e₂]⟩)
    (Or.inl ⟨_, Or.inr hY₂.mem', by rw [c₄, sub_sub_cancel]⟩)
  -- the arcs
  have hB : proj '' (Y₁ ∪ Y₂) ∪ proj '' (Y₃ ∪ Y₄) ⊆
      (((proj '' dia \ proj '' G₁) ∪ proj '' (Y₁ ∪ Y₂)) \ proj '' G₃) ∪ proj '' (Y₃ ∪ Y₄) := by
    rintro x (⟨y, hy, rfl⟩ | hx)
    · refine Or.inl ⟨Or.inr ⟨y, hy, rfl⟩, ?_⟩
      rintro ⟨g, hg, hgy⟩
      have hyb : y ∈ Metric.ball ((1 / 2 : ℝ), (0 : ℝ)) (1 / 8) :=
        hy.elim (fun h => hY₁.subset_ball h) fun h => hY₂.subset_ball h
      exact Set.disjoint_left.1 disjoint_proj_image_ball ⟨y, hyb, rfl⟩ ⟨g, hG₃ hg, hgy⟩
    · exact Or.inr hx
  have hBL : proj '' (Y₁ ∪ Y₂) ∪ proj '' (Y₃ ∪ Y₄) ⊆
      proj '' roundSet Y₁ Y₂ Y₃ Y₄ t₁ t₁' t₂ t₂' t₃ t₃' t₄ t₄' := by
    rintro x (⟨y, hy | hy, rfl⟩ | ⟨y, hy | hy, rfl⟩)
    · exact ⟨y - (1, 0), Or.inl (Or.inl (Or.inr ⟨y, hy, rfl⟩)), e₁ y⟩
    · exact ⟨y, Or.inl (Or.inl (Or.inl (Or.inr hy))), rfl⟩
    · exact ⟨y, Or.inl (Or.inr hy), rfl⟩
    · exact ⟨y - (0, 1), Or.inr ⟨y, hy, rfl⟩, e₂ y⟩
  have hD : ∀ z ∈ dia, proj z ∉ proj '' G₁ → proj z ∉ proj '' G₃ →
      proj z ∈ (((proj '' dia \ proj '' G₁) ∪ proj '' (Y₁ ∪ Y₂)) \ proj '' G₃) ∪
        proj '' (Y₃ ∪ Y₄) := fun z hz h1 h3 => Or.inl ⟨Or.inl ⟨⟨z, hz, rfl⟩, h1⟩, h3⟩
  apply Subset.antisymm
  · rintro x ⟨z, hz, rfl⟩
    rcases hz with ((((((h | h) | h) | h) | h) | h) | h) | h
    · rcases s₁.1 z h with hb | ⟨hd, ha, hb⟩
      · exact hB hb
      · exact hD z (dia_eq_union_side ▸ Or.inl (Or.inl (Or.inl hd))) ha hb
    · rcases s₂.1 z h with hb | ⟨hd, ha, hb⟩
      · exact hB hb
      · exact hD z (dia_eq_union_side ▸ Or.inl (Or.inl (Or.inr hd))) hb ha
    · rcases s₃.1 z h with hb | ⟨hd, ha, hb⟩
      · exact hB hb
      · exact hD z (dia_eq_union_side ▸ Or.inl (Or.inr hd)) ha hb
    · rcases s₄.1 z h with hb | ⟨hd, ha, hb⟩
      · exact hB hb
      · exact hD z (dia_eq_union_side ▸ Or.inr hd) hb ha
    · exact hB (Or.inl ⟨z, Or.inr h, rfl⟩)
    · obtain ⟨y, hy, rfl⟩ := h
      exact hB (Or.inl ⟨y, Or.inl hy, (e₁ y).symm⟩)
    · exact hB (Or.inr ⟨z, Or.inl h, rfl⟩)
    · obtain ⟨y, hy, rfl⟩ := h
      exact hB (Or.inr ⟨y, Or.inr hy, (e₂ y).symm⟩)
  · rintro x (⟨⟨⟨z, hz, rfl⟩, h1⟩ | hx, h3⟩ | hx)
    · rw [dia_eq_union_side] at hz
      rcases hz with ((h | h) | h) | h
      · exact ⟨z, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (s₁.2 z h h1 h3))))))), rfl⟩
      · exact ⟨z, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          (s₂.2 z h h3 h1))))))), rfl⟩
      · exact ⟨z, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (s₃.2 z h h1 h3)))))), rfl⟩
      · exact ⟨z, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (s₄.2 z h h3 h1))))), rfl⟩
    · exact hBL (Or.inl hx)
    · exact hBL (Or.inr hx)

end Skein.Punctured
