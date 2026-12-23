import Canon.Other.Proofs.Lemmas.Manifold.SurfaceCells.Plane
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# The cells of a net on a surface in Euclidean space

A surface in Euclidean space that is flat at unit scale is cut by a separated net of sites into
the cells of nearest site. Each cell near the core is a disc whose sides are the intervals shared
with adjacent cells, two of them at each of its corners.
-/

noncomputable section

open Set Filter Topology

namespace Canon.SurfaceCells

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open scoped RealInnerProductSpace

/-- The coordinates in the plane spanned by an isometric chart. -/
def plane (ι : ℂ →ₗᵢ[ℝ] V) (x : V) : ℂ := ⟨⟪ι 1, x⟫, ⟪ι Complex.I, x⟫⟩

lemma inner_map_left (ι : ℂ →ₗᵢ[ℝ] V) (u : ℂ) (x : V) : ⟪ι u, x⟫ = dot u (plane ι x) := by
  have hu : u = u.re • (1 : ℂ) + u.im • Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [hu]
  simp only [map_add, map_smul, inner_add_left, real_inner_smul_left, plane, dot]

lemma plane_map (ι : ℂ →ₗᵢ[ℝ] V) (u : ℂ) : plane ι (ι u) = u := by
  have h : ∀ a b : ℂ, ⟪ι a, ι b⟫ = dot a b := fun a b => by
    rw [ι.inner_map_map, Complex.inner, dot]; simp; ring
  apply Complex.ext <;> simp [plane, h, dot]

lemma plane_sub (ι : ℂ →ₗᵢ[ℝ] V) (x y : V) : plane ι (x - y) = plane ι x - plane ι y := by
  apply Complex.ext <;> simp [plane, inner_sub_right]

lemma plane_zero (ι : ℂ →ₗᵢ[ℝ] V) : plane ι (0 : V) = 0 := by
  apply Complex.ext <;> simp [plane]

lemma continuous_plane (ι : ℂ →ₗᵢ[ℝ] V) : Continuous (plane ι) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.inner continuous_id).prodMk (continuous_const.inner continuous_id))

lemma norm_sq_eq (ι : ℂ →ₗᵢ[ℝ] V) (x : V) :
    ‖x‖ ^ 2 = ‖plane ι x‖ ^ 2 + ‖x - ι (plane ι x)‖ ^ 2 := by
  rw [norm_sub_sq_real, ι.norm_map, real_inner_comm, inner_map_left]
  simp [dot, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

lemma norm_plane_le (ι : ℂ →ₗᵢ[ℝ] V) (x : V) : ‖plane ι x‖ ≤ ‖x‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by nlinarith [norm_sq_eq ι x, sq_nonneg ‖x - ι (plane ι x)‖])

/-- A separated net of sites, covering a surface near a compact core, with the surface a nearly
flat graph over a plane at the scale of twenty units. -/
structure SiteNet (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  /-- The surface. -/
  S : Set V
  /-- The core. -/
  K : Set V
  /-- The number of sites. -/
  n : ℕ
  /-- The sites. -/
  site : Fin n → V
  isCompact_S : IsCompact S
  site_mem : ∀ i, site i ∈ S
  sep : ∀ i j, i ≠ j → 1 ≤ ‖site i - site j‖
  cover : ∀ x ∈ S, (∃ k ∈ K, ‖x - k‖ ≤ 12) → ∃ i, ‖x - site i‖ < 1
  /-- The plane over which the surface is nearly flat round a point. -/
  frame : V → ℂ →ₗᵢ[ℝ] V
  flat : ∀ a ∈ S, (∃ k ∈ K, ‖a - k‖ ≤ 12) → ∀ x ∈ S, ∀ y ∈ S, ‖x - a‖ < 20 → ‖y - a‖ < 20 →
    ‖(x - y) - frame a (plane (frame a) (x - y))‖ ≤ 1 / 10000 * ‖x - y‖
  onto : ∀ a ∈ S, (∃ k ∈ K, ‖a - k‖ ≤ 12) → ∀ u : ℂ, ‖u‖ < 10 →
    ∃ x ∈ S, ‖x - a‖ < 20 ∧ plane (frame a) (x - a) = u

namespace SiteNet

variable (N : SiteNet V) {i j k : Fin N.n} {x y p q : V} {r s : ℝ}

/-- A point lies within `r` of the core. -/
def Near (r : ℝ) (x : V) : Prop := ∃ k ∈ N.K, ‖x - k‖ ≤ r

variable {N}

lemma Near.mono (h : N.Near r x) (hrs : r ≤ s) : N.Near s x :=
  let ⟨k, hk, h⟩ := h; ⟨k, hk, h.trans hrs⟩

lemma Near.add {d : ℝ} (h : N.Near r x) (hd : ‖y - x‖ ≤ d) : N.Near (r + d) y :=
  let ⟨k, hk, h⟩ := h
  ⟨k, hk, (norm_sub_le_norm_sub_add_norm_sub y x k).trans (by linarith)⟩

lemma near_of_mem (hx : x ∈ N.K) (hr : 0 ≤ r) : N.Near r x := ⟨x, hx, by simpa using hr⟩

variable (N)

/-- The sites whose cells are known to be discs. -/
def Deep (i : Fin N.n) : Prop := N.Near 8 (N.site i)

/-- The cell of a site. -/
def cell (i : Fin N.n) : Set V :=
  {x | x ∈ N.S ∧ ‖x - N.site i‖ ≤ 2 ∧ ∀ j, ‖x - N.site i‖ ≤ ‖x - N.site j‖}

/-- The planes at nearby points near the core have the same sense of rotation. -/
def IsCoherent : Prop :=
  ∀ a ∈ N.S, ∀ b ∈ N.S, N.Near 12 a → N.Near 12 b → ‖a - b‖ ≤ 4 →
    0 < cross (plane (N.frame b) (N.frame a 1)) (plane (N.frame b) (N.frame a Complex.I))

/-- Two cells share a side of positive length. -/
def Adj (i j : Fin N.n) : Prop :=
  i ≠ j ∧ ∃ x ∈ N.cell i ∩ N.cell j, ∃ y ∈ N.cell i ∩ N.cell j, x ≠ y

/-- A point of at least three cells. -/
def IsCorner (p : V) : Prop :=
  ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ p ∈ N.cell i ∧ p ∈ N.cell j ∧ p ∈ N.cell k

variable {N}

lemma Adj.symm (h : N.Adj i j) : N.Adj j i := by
  obtain ⟨hij, x, hx, y, hy, hxy⟩ := h
  exact ⟨hij.symm, x, ⟨hx.2, hx.1⟩, y, ⟨hy.2, hy.1⟩, hxy⟩

lemma isClosed_cell (i : Fin N.n) : IsClosed (N.cell i) := by
  have e : N.cell i = N.S ∩ ({x | ‖x - N.site i‖ ≤ 2} ∩
      ⋂ j, {x | ‖x - N.site i‖ ≤ ‖x - N.site j‖}) := by
    ext x; simp [cell]; tauto
  rw [e]
  exact N.isCompact_S.isClosed.inter ((isClosed_le (continuous_id.sub continuous_const).norm
    continuous_const).inter (isClosed_iInter fun j => isClosed_le
      (continuous_id.sub continuous_const).norm (continuous_id.sub continuous_const).norm))

lemma dist_site_lt_one (hx : x ∈ N.cell i) (hn : N.Near 12 x) : ‖x - N.site i‖ < 1 := by
  obtain ⟨j, hj⟩ := N.cover x hx.1 hn
  exact (hx.2.2 j).trans_lt hj

lemma exists_mem_cell (hx : x ∈ N.S) (hn : N.Near 12 x) : ∃ i, x ∈ N.cell i := by
  obtain ⟨i₀, hi₀⟩ := N.cover x hx hn
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_min_image (fun i => ‖x - N.site i‖) ⟨i₀, by simp⟩
  exact ⟨i, hx, (hi i₀ (by simp)).trans (by linarith), fun j => hi j (by simp)⟩

lemma Deep.near_of_mem_cell (hi : N.Deep i) (hx : x ∈ N.cell i) : N.Near 10 x :=
  (Near.add hi hx.2.1).mono (by norm_num)

lemma Deep.dist_lt_one (hi : N.Deep i) (hx : x ∈ N.cell i) : ‖x - N.site i‖ < 1 :=
  dist_site_lt_one hx ((hi.near_of_mem_cell hx).mono (by norm_num))

lemma site_near_of_mem_cell (hn : N.Near r x) (hr : r ≤ 12) (hx : x ∈ N.cell i) :
    N.Near (r + 1) (N.site i) :=
  hn.add (by rw [norm_sub_rev]; exact (dist_site_lt_one hx (hn.mono hr)).le)

lemma deep_of_mem_cell (hn : N.Near r x) (hr : r ≤ 7) (hx : x ∈ N.cell i) : N.Deep i :=
  (site_near_of_mem_cell hn (by linarith) hx).mono (by linarith)

lemma site_mem_cell (i : Fin N.n) : N.site i ∈ N.cell i :=
  ⟨N.site_mem i, by simp, fun j => by simp⟩

/-- Near a point, only cells through that point are met. -/
lemma eventually_cell_subset (x : V) : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ N.cell i → x ∈ N.cell i :=
  eventually_all.2 fun i => by
    by_cases h : x ∈ N.cell i
    · exact Eventually.of_forall fun _ _ => h
    · exact (show ∀ᶠ y in 𝓝 x, y ∉ N.cell i from (isClosed_cell i).isOpen_compl.mem_nhds h).mono
        fun y hy hyi => absurd hyi hy

section Chart

lemma Deep.near (hi : N.Deep i) : N.Near 12 (N.site i) := Near.mono hi (by norm_num)

/-- The chart at a deep site. -/
def Deep.frame (_hi : N.Deep i) : ℂ →ₗᵢ[ℝ] V := N.frame (N.site i)

/-- The point of the surface over a point of the chart at a deep site. -/
def Deep.lift (hi : N.Deep i) (u : ℂ) : V :=
  if h : ‖u‖ < 10 then (N.onto _ (N.site_mem i) hi.near u h).choose else N.site i

/-- The coordinates in the chart at a deep site. -/
def Deep.coord (hi : N.Deep i) (x : V) : ℂ := plane hi.frame (x - N.site i)

variable (hi : N.Deep i)
include hi

lemma Deep.lift_spec {u : ℂ} (h : ‖u‖ < 10) :
    hi.lift u ∈ N.S ∧ ‖hi.lift u - N.site i‖ < 20 ∧ hi.coord (hi.lift u) = u := by
  rw [Deep.lift, dif_pos h]
  exact (N.onto _ (N.site_mem i) hi.near u h).choose_spec

lemma Deep.flat (hx : x ∈ N.S) (hy : y ∈ N.S) (hxd : ‖x - N.site i‖ < 20)
    (hyd : ‖y - N.site i‖ < 20) :
    ‖(x - y) - hi.frame (plane hi.frame (x - y))‖ ≤ 1 / 10000 * ‖x - y‖ :=
  N.flat _ (N.site_mem i) hi.near x hx y hy hxd hyd

lemma Deep.norm_sub_le (hx : x ∈ N.S) (hy : y ∈ N.S) (hxd : ‖x - N.site i‖ < 20)
    (hyd : ‖y - N.site i‖ < 20) : ‖x - y‖ ≤ 1001 / 1000 * ‖hi.coord x - hi.coord y‖ := by
  rw [Deep.coord, Deep.coord, ← plane_sub, sub_sub_sub_cancel_right]
  have h := hi.flat hx hy hxd hyd
  have h2 := norm_sq_eq hi.frame (x - y)
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [norm_nonneg (x - y), norm_nonneg (plane hi.frame (x - y))]

lemma Deep.coord_site : hi.coord (N.site i) = 0 := by simp [Deep.coord, plane_zero]

lemma Deep.norm_coord_le (x : V) : ‖hi.coord x‖ ≤ ‖x - N.site i‖ := norm_plane_le _ _

lemma Deep.norm_lift_sub_le {u : ℂ} (h : ‖u‖ < 10) :
    ‖hi.lift u - N.site i‖ ≤ 1001 / 1000 * ‖u‖ := by
  obtain ⟨h1, h2, h3⟩ := hi.lift_spec h
  simpa [hi.coord_site, h3] using hi.norm_sub_le h1 (N.site_mem i) h2 (by simp)

lemma Deep.lift_coord (hx : x ∈ N.S) (hxd : ‖x - N.site i‖ < 10) :
    hi.lift (hi.coord x) = x := by
  have hu := (hi.norm_coord_le x).trans_lt hxd
  obtain ⟨h1, h2, h3⟩ := hi.lift_spec hu
  have := hi.norm_sub_le h1 hx h2 (by linarith)
  rw [h3, sub_self, norm_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

lemma Deep.continuousOn_lift : ContinuousOn hi.lift {u | ‖u‖ < 10} := by
  refine (LipschitzOnWith.of_dist_le_mul (K := 1001 / 1000) fun u hu w hw => ?_).continuousOn
  obtain ⟨h1, h2, h3⟩ := hi.lift_spec hu
  obtain ⟨k1, k2, k3⟩ := hi.lift_spec hw
  simpa [dist_eq_norm, h3, k3] using hi.norm_sub_le h1 k1 h2 k2

omit hi in
lemma sq_sub_sq (a b x : V) :
    ‖x - a‖ ^ 2 - ‖x - b‖ ^ 2 = 2 * ⟪x - a, b - a⟫ - ‖b - a‖ ^ 2 := by
  rw [show x - b = (x - a) - (b - a) by abel, norm_sub_sq_real (x - a) (b - a)]
  ring

lemma Deep.abs_inner_sub_dot_le {d : V} (hd : d ∈ N.S) (hdn : ‖d - N.site i‖ ≤ 4) (hx : x ∈ N.S)
    (hy : y ∈ N.S) (hxd : ‖x - N.site i‖ < 20) (hyd : ‖y - N.site i‖ < 20) :
    |⟪x - y, d - N.site i⟫ - dot (hi.coord d) (hi.coord x - hi.coord y)| ≤
      1 / 10000000 * ‖x - y‖ := by
  have h1 := hi.flat hx hy hxd hyd
  have h2 := hi.flat hd (N.site_mem i) (by linarith) (by simp)
  have e : ⟪x - y, d - N.site i⟫ - dot (hi.coord d) (hi.coord x - hi.coord y) =
      ⟪(x - y) - hi.frame (plane hi.frame (x - y)),
        (d - N.site i) - hi.frame (plane hi.frame (d - N.site i))⟫ := by
    simp only [Deep.coord, ← plane_sub, sub_sub_sub_cancel_right]
    generalize x - y = X, d - N.site i = D
    rw [inner_sub_left X, inner_sub_right X, inner_sub_right (hi.frame _),
      real_inner_comm (hi.frame (plane hi.frame D)) X]
    simp only [inner_map_left, plane_map, dot]
    ring
  rw [e]
  refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul h1 h2 (norm_nonneg _)
    (by positivity)).trans ?_)
  nlinarith [norm_nonneg (x - y), norm_nonneg (d - N.site i)]

omit hi in
/-- The sites close to a site. -/
abbrev Nb (i : Fin N.n) : Type := {j : Fin N.n // j ≠ i ∧ ‖N.site j - N.site i‖ ≤ 4}

/-- The constraints on the chart at a deep site. -/
def Deep.local : NearVoronoi (Nb i) where
  v j := hi.coord (N.site j.1)
  e j u := ⟪hi.lift u - N.site i, N.site j.1 - N.site i⟫ - dot (hi.coord (N.site j.1)) u -
    (‖N.site j.1 - N.site i‖ ^ 2 - ‖hi.coord (N.site j.1)‖ ^ 2) / 2
  norm_ge j := by
    have := hi.norm_sub_le (N.site_mem j.1) (N.site_mem i) (by linarith [j.2.2]) (by simp)
    rw [hi.coord_site, sub_zero] at this
    linarith [N.sep j.1 i j.2.1]
  norm_le j := by linarith [hi.norm_coord_le (N.site j.1), j.2.2]
  sep j l h := by
    have := hi.norm_sub_le (N.site_mem j.1) (N.site_mem l.1) (by linarith [j.2.2])
      (by linarith [l.2.2])
    linarith [N.sep j.1 l.1 fun e => h (Subtype.ext e)]
  err j u hu := by
    obtain ⟨h1, h2, h3⟩ := hi.lift_spec (u := u) (by linarith)
    have h := abs_le.1 (hi.abs_inner_sub_dot_le (N.site_mem j.1) j.2.2 h1 (N.site_mem i) h2
      (by simp))
    rw [h3, hi.coord_site, sub_zero] at h
    have hl := hi.norm_lift_sub_le (u := u) (by linarith)
    have hn := norm_sq_eq hi.frame (N.site j.1 - N.site i)
    have hf := pow_le_pow_left₀ (norm_nonneg _)
      (hi.flat (N.site_mem j.1) (N.site_mem i) (by linarith [j.2.2]) (by simp)) 2
    simp only [Deep.coord] at h ⊢
    exact abs_le.2 ⟨by nlinarith [norm_nonneg (N.site j.1 - N.site i), j.2.2],
      by nlinarith [norm_nonneg (N.site j.1 - N.site i)]⟩
  lip j u w hu hw := by
    obtain ⟨h1, h2, h3⟩ := hi.lift_spec (u := u) (by linarith)
    obtain ⟨k1, k2, k3⟩ := hi.lift_spec (u := w) (by linarith)
    have h := hi.abs_inner_sub_dot_le (N.site_mem j.1) j.2.2 h1 k1 h2 k2
    have hn := hi.norm_sub_le h1 k1 h2 k2
    rw [h3, k3] at h hn
    have e : ∀ a b c : V, ∀ D : ℝ, (⟪hi.lift u - a, b⟫ - dot (hi.coord (N.site j.1)) u - D) -
        (⟪hi.lift w - a, b⟫ - dot (hi.coord (N.site j.1)) w - D) =
        ⟪hi.lift u - hi.lift w, b⟫ - dot (hi.coord (N.site j.1)) (u - w) := fun a b c D => by
      rw [dot_sub, inner_sub_left, inner_sub_left, inner_sub_left]; ring
    rw [e _ _ 0 _]
    nlinarith [norm_nonneg (u - w)]
  bounded u hu h := by
    have hu10 : ‖u‖ < 10 := by linarith
    obtain ⟨h1, -, h3⟩ := hi.lift_spec hu10
    have hd := hi.norm_lift_sub_le hu10
    obtain ⟨k, hk⟩ := N.cover (hi.lift u) h1
      ((Near.add hi hd).mono (by linarith) : N.Near 12 _)
    have hle : ‖hi.lift u - N.site i‖ ≤ ‖hi.lift u - N.site k‖ := by
      rcases eq_or_ne k i with rfl | hki
      · exact le_rfl
      by_cases hk4 : ‖N.site k - N.site i‖ ≤ 4
      · have := h ⟨k, hki, hk4⟩
        have hs := sq_sub_sq (N.site i) (N.site k) (hi.lift u)
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)
      · have := norm_sub_le_norm_sub_add_norm_sub (N.site k) (hi.lift u) (N.site i)
        rw [norm_sub_rev (N.site k) (hi.lift u)] at this
        linarith
    have := hi.norm_coord_le (hi.lift u)
    rw [h3] at this
    linarith

lemma Deep.local_val (j : Nb i) {u : ℂ} :
    2 * hi.local.val j u =
      ‖hi.lift u - N.site i‖ ^ 2 - ‖hi.lift u - N.site j.1‖ ^ 2 := by
  rw [sq_sub_sq, NearVoronoi.val, Deep.local]
  ring

lemma Deep.nb_of_mem_cells (hx : x ∈ N.cell i) (hxj : x ∈ N.cell j) :
    ‖N.site j - N.site i‖ ≤ 4 := by
  have h1 := hi.dist_lt_one hx
  have h2 := norm_sub_le_norm_sub_add_norm_sub (N.site j) x (N.site i)
  rw [norm_sub_rev (N.site j) x] at h2
  linarith [hxj.2.2 i]

/-- The cell in the chart. -/
lemma Deep.coord_mem (hx : x ∈ N.cell i) :
    hi.coord x ∈ hi.local.cell ∧ hi.lift (hi.coord x) = x := by
  have h1 := hi.dist_lt_one hx
  have hl := hi.lift_coord hx.1 (by linarith)
  refine ⟨⟨(hi.norm_coord_le x).trans (by linarith), fun l => ?_⟩, hl⟩
  have := hi.local_val l (u := hi.coord x)
  rw [hl] at this
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hx.2.2 l.1) 2]

lemma Deep.lift_mem {u : ℂ} (hu : u ∈ hi.local.cell) : hi.lift u ∈ N.cell i := by
  have hlt := hi.local.norm_lt_of_mem_cell hu
  have hu10 : ‖u‖ < 10 := by linarith
  have hd := hi.norm_lift_sub_le hu10
  refine ⟨(hi.lift_spec hu10).1, by linarith, fun k => ?_⟩
  rcases eq_or_ne k i with rfl | hki
  · exact le_rfl
  by_cases hk4 : ‖N.site k - N.site i‖ ≤ 4
  · have := hi.local_val ⟨k, hki, hk4⟩ (u := u)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (by linarith [hu.2 ⟨k, hki, hk4⟩])
  · have := norm_sub_le_norm_sub_add_norm_sub (N.site k) (hi.lift u) (N.site i)
    rw [norm_sub_rev (N.site k) (hi.lift u)] at this
    linarith

lemma Deep.coord_mem_edge {l : Nb i} (hx : x ∈ N.cell i ∩ N.cell l.1) :
    hi.coord x ∈ hi.local.edge l := by
  obtain ⟨hc, hl⟩ := hi.coord_mem hx.1
  refine ⟨hc, ?_⟩
  have := hi.local_val l (u := hi.coord x)
  rw [hl, le_antisymm (hx.1.2.2 l.1) (hx.2.2.2 i), sub_self] at this
  linarith

lemma Deep.lift_mem_edge {l : Nb i} {u : ℂ} (hu : u ∈ hi.local.edge l) :
    hi.lift u ∈ N.cell i ∩ N.cell l.1 := by
  have hm := hi.lift_mem hu.1
  have := hi.local_val l (u := u)
  rw [hu.2, mul_zero] at this
  have he : ‖hi.lift u - N.site i‖ = ‖hi.lift u - N.site l.1‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  exact ⟨hm, hm.1, he ▸ hm.2.1, fun k => he ▸ hm.2.2 k⟩

lemma Deep.coord_lift_edge {l : Nb i} {u : ℂ} (hu : u ∈ hi.local.edge l) :
    hi.coord (hi.lift u) = u :=
  (hi.lift_spec (by linarith [hi.local.norm_lt_of_mem_cell hu.1])).2.2

lemma Deep.isSide_iff (l : Nb i) : hi.local.IsSide l ↔ N.Adj i l.1 := by
  constructor
  · rintro ⟨u, hu, w, hw, huw⟩
    exact ⟨l.2.1.symm, _, hi.lift_mem_edge hu, _, hi.lift_mem_edge hw, fun e => huw (by
      rw [← hi.coord_lift_edge hu, e, hi.coord_lift_edge hw])⟩
  · rintro ⟨-, x, hx, y, hy, hxy⟩
    exact ⟨_, hi.coord_mem_edge hx, _, hi.coord_mem_edge hy, fun e => hxy (by
      rw [← (hi.coord_mem hx.1).2, e, (hi.coord_mem hy.1).2])⟩

/-- A neighbour in the chart for a second cell at a point. -/
def Deep.nb (hij : j ≠ i) (hx : x ∈ N.cell i ∩ N.cell j) : Nb i :=
  ⟨j, hij, hi.nb_of_mem_cells hx.1 hx.2⟩

/-- The side shared with a cell is connected. -/
lemma Deep.isPreconnected_inter (hij : j ≠ i) : IsPreconnected (N.cell i ∩ N.cell j) := by
  rcases (N.cell i ∩ N.cell j).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h]; exact isPreconnected_empty
  have e : N.cell i ∩ N.cell j = hi.lift '' hi.local.edge (hi.nb hij hx) := by
    refine Subset.antisymm (fun y hy => ⟨_, hi.coord_mem_edge hy, (hi.coord_mem hy.1).2⟩) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hi.lift_mem_edge hu
  rw [e]
  exact (hi.local.isPreconnected_edge _).image _ (hi.continuousOn_lift.mono fun u hu =>
    show ‖u‖ < 10 by linarith [hi.local.norm_lt_of_mem_cell hu.1])

/-- A point of a shared side lies in a third cell exactly when it is an end of that side. -/
lemma Deep.isCorner_iff (h : N.Adj i j) (hx : x ∈ N.cell i ∩ N.cell j) :
    N.IsCorner x ↔ hi.local.IsStart (hi.nb h.1.symm hx) (hi.coord x) ∨
      hi.local.IsStop (hi.nb h.1.symm hx) (hi.coord x) := by
  have hside : hi.local.IsSide (hi.nb h.1.symm hx) := (hi.isSide_iff _).2 h
  constructor
  · rintro ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩
    obtain ⟨k, hki, hkj, hk⟩ : ∃ k, k ≠ i ∧ k ≠ j ∧ x ∈ N.cell k := by
      rcases eq_or_ne a i with rfl | hai
      · rcases eq_or_ne b j with rfl | hbj
        exacts [⟨c, hac.symm, hbc.symm, hc⟩, ⟨b, hab.symm, hbj, hb⟩]
      rcases eq_or_ne a j with rfl | haj
      · rcases eq_or_ne b i with rfl | hbi
        exacts [⟨c, hbc.symm, hac.symm, hc⟩, ⟨b, hbi, hab.symm, hb⟩]
      exact ⟨a, hai, haj, ha⟩
    exact hi.local.start_or_stop_of_mem_two (j := hi.nb hki ⟨hx.1, hk⟩) (hi.coord_mem_edge hx)
      (hi.coord_mem_edge (l := hi.nb hki ⟨hx.1, hk⟩) ⟨hx.1, hk⟩).2
      (fun e => hkj (congrArg Subtype.val e).symm) hside
  · intro hss
    obtain ⟨l, hlne, hl0⟩ : ∃ l, l ≠ hi.nb h.1.symm hx ∧ hi.local.val l (hi.coord x) = 0 :=
      hss.elim (fun h => h.exists_other) fun h => h.exists_other
    have hl : x ∈ N.cell l.1 := by
      have := (hi.lift_mem_edge (l := l) ⟨(hi.coord_mem hx.1).1, hl0⟩).2
      rwa [(hi.coord_mem hx.1).2] at this
    exact ⟨i, j, l.1, h.1, l.2.1.symm, fun e => hlne (Subtype.ext e.symm), hx.1, hx.2, hl⟩

/-- Each shared side has exactly two corners. -/
lemma Deep.exists_two_corners (h : N.Adj i j) : ∃ p q, p ≠ q ∧
    {x | x ∈ N.cell i ∩ N.cell j ∧ N.IsCorner x} = {p, q} := by
  obtain ⟨y, hy, -⟩ := id h.2
  set l := hi.nb h.1.symm hy
  have hside : hi.local.IsSide l := (hi.isSide_iff l).2 h
  obtain ⟨a, ha, hau⟩ := hi.local.exists_start hside
  obtain ⟨b, hb, hbu⟩ := hi.local.exists_stop hside
  refine ⟨hi.lift a, hi.lift b, fun e => ?_, Set.ext fun x => ⟨?_, ?_⟩⟩
  · have hab : a = b := by rw [← hi.coord_lift_edge ha.1, e, hi.coord_lift_edge hb.1]
    obtain ⟨w, hw, hlt⟩ := ha.2.1
    have := hb.2.2 w hw
    rw [← hab] at this
    linarith
  · rintro ⟨hx, hc⟩
    rcases (hi.isCorner_iff h hx).1 hc with hs | hs
    · left; rw [← hau _ hs, (hi.coord_mem hx.1).2]
    · right; rw [mem_singleton_iff, ← hbu _ hs, (hi.coord_mem hx.1).2]
  · rintro (rfl | rfl)
    · exact ⟨hi.lift_mem_edge ha.1, (hi.isCorner_iff h (hi.lift_mem_edge ha.1)).2
        (Or.inl (by rw [hi.coord_lift_edge ha.1]; exact ha))⟩
    · exact ⟨hi.lift_mem_edge hb.1, (hi.isCorner_iff h (hi.lift_mem_edge hb.1)).2
        (Or.inr (by rw [hi.coord_lift_edge hb.1]; exact hb))⟩

/-- A point of exactly two cells, not a corner, is on a side of positive length. -/
lemma Deep.adj_of_not_isCorner (hij : j ≠ i) (hx : x ∈ N.cell i ∩ N.cell j)
    (hc : ¬ N.IsCorner x) : N.Adj i j := by
  obtain ⟨l, hl, hxl⟩ := hi.local.exists_side_of_mem_edge
    (hi.coord_mem_edge (l := hi.nb hij hx) hx)
  have hxl' := hi.lift_mem_edge hxl
  rw [(hi.coord_mem hx.1).2] at hxl'
  obtain rfl : l.1 = j :=
    by_contra fun hne => hc ⟨i, l.1, j, l.2.1.symm, hij.symm, hne, hx.1, hxl'.2, hx.2⟩
  exact (hi.isSide_iff l).1 hl

/-- At a corner exactly two sides of a cell meet. -/
lemma Deep.exists_two_adj (hp : p ∈ N.cell i) (hc : N.IsCorner p) :
    ∃ a b, a ≠ b ∧ {j | N.Adj i j ∧ p ∈ N.cell j} = {a, b} := by
  obtain ⟨k, m, hkm, hk, hm, hpk, hpm⟩ : ∃ k m, k ≠ m ∧ k ≠ i ∧ m ≠ i ∧ p ∈ N.cell k ∧
      p ∈ N.cell m := by
    obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ := hc
    rcases eq_or_ne a i with rfl | hai
    · exact ⟨b, c, hbc, hab.symm, hac.symm, hb, hc⟩
    rcases eq_or_ne b i with rfl | hbi
    · exact ⟨a, c, hac, hai, hbc.symm, ha, hc⟩
    exact ⟨a, b, hab, hai, hbi, ha, hb⟩
  set u := hi.coord p
  have huc := (hi.coord_mem hp).1
  have hlk := (hi.coord_mem_edge (l := hi.nb hk ⟨hp, hpk⟩) ⟨hp, hpk⟩).2
  have hlm := (hi.coord_mem_edge (l := hi.nb hm ⟨hp, hpm⟩) ⟨hp, hpm⟩).2
  have hne : hi.nb hk ⟨hp, hpk⟩ ≠ hi.nb hm ⟨hp, hpm⟩ := fun e => hkm (congrArg Subtype.val e)
  obtain ⟨a, ha⟩ := hi.local.exists_isStart huc hne hlk hlm
  obtain ⟨b, hb⟩ := hi.local.exists_isStop huc hne hlk hlm
  have hmem : ∀ l, u ∈ hi.local.edge l → p ∈ N.cell l.1 := fun l hl => by
    have := (hi.lift_mem_edge hl).2
    rwa [(hi.coord_mem hp).2] at this
  have hstop : hi.local.IsSide b := by
    obtain ⟨w, hw, hlt⟩ := hb.2.1
    exact ⟨_, hb.1, w, hw, fun e => hlt.ne' (by rw [e])⟩
  refine ⟨a.1, b.1, fun e => ?_, Set.ext fun j => ⟨?_, ?_⟩⟩
  · obtain rfl : a = b := Subtype.ext e
    obtain ⟨w, hw, hlt⟩ := ha.2.1
    linarith [hb.2.2 w hw]
  · rintro ⟨hadj, hpj⟩
    rcases (hi.isCorner_iff hadj ⟨hp, hpj⟩).1 hc with h | h
    · left; exact congrArg Subtype.val (h.unique (N := hi.local) ha)
    · right; exact congrArg Subtype.val (h.unique (N := hi.local) hb)
  · rintro (rfl | rfl)
    · exact ⟨(hi.isSide_iff a).1 ha.isSide, hmem a ha.1⟩
    · exact ⟨(hi.isSide_iff b).1 hstop, hmem b hb.1⟩

/-- The corners round a cell form one chain. -/
lemma Deep.corners_subset_of_closed {P : Set V} (hp : p ∈ N.cell i) (hpc : N.IsCorner p)
    (hpP : p ∈ P) (hclosed : ∀ p ∈ P, ∀ j, N.Adj i j → p ∈ N.cell i ∩ N.cell j → N.IsCorner p →
      ∀ q ∈ N.cell i ∩ N.cell j, N.IsCorner q → q ∈ P) :
    ∀ q ∈ N.cell i, N.IsCorner q → q ∈ P := by
  let A : Set (Nb i) :=
    {l | hi.local.IsSide l ∧ ∀ q ∈ N.cell i ∩ N.cell l.1, N.IsCorner q → q ∈ P}
  obtain ⟨a, b, -, hab⟩ := hi.exists_two_adj hp hpc
  have ha : N.Adj i a ∧ p ∈ N.cell a := hab.ge (Or.inl rfl)
  have hA : ∀ l, hi.local.IsSide l → l ∈ A := by
    refine hi.local.sides_connected (fun l hl => hl.1)
      ⟨hi.nb ha.1.1.symm ⟨hp, ha.2⟩, (hi.isSide_iff _).2 ha.1,
        hclosed p hpP a ha.1 ⟨hp, ha.2⟩ hpc⟩ ?_
    intro l hl m hm ⟨u, hul, hum⟩
    refine ⟨hm, ?_⟩
    rcases eq_or_ne l m with rfl | hlm
    · exact hl.2
    have h1 := hi.lift_mem_edge hul
    have h2 := hi.lift_mem_edge hum
    have hadj := (hi.isSide_iff m).1 hm
    have hcorner : N.IsCorner (hi.lift u) := ⟨i, l.1, m.1, l.2.1.symm, m.2.1.symm,
      fun e => hlm (Subtype.ext e), h1.1, h1.2, h2.2⟩
    exact hclosed _ (hl.2 _ h1 hcorner) m.1 hadj h2 hcorner
  intro q hq hqc
  obtain ⟨a', b', -, hab'⟩ := hi.exists_two_adj hq hqc
  have ha' : N.Adj i a' ∧ q ∈ N.cell a' := hab'.ge (Or.inl rfl)
  exact (hA (hi.nb ha'.1.1.symm ⟨hq, ha'.2⟩) ((hi.isSide_iff _).2 ha'.1)).2 q ⟨hq, ha'.2⟩ hqc

/-- Every deep cell has a side, and so a corner. -/
lemma Deep.exists_corner : ∃ p ∈ N.cell i, N.IsCorner p := by
  obtain ⟨s, -, l, hl⟩ := hi.local.exists_rim_on_ray (θ := 1) norm_one
  obtain ⟨m, hm, -⟩ := hi.local.exists_side_of_mem_edge hl
  obtain ⟨p, q, -, hpq⟩ := hi.exists_two_corners ((hi.isSide_iff m).1 hm)
  have hp : p ∈ {x | x ∈ N.cell i ∩ N.cell m.1 ∧ N.IsCorner x} := hpq.ge (Or.inl rfl)
  exact ⟨p, hp.1.1, hp.2⟩

/-- A deep cell has finitely many corners. -/
lemma Deep.finite_corners : {p | p ∈ N.cell i ∧ N.IsCorner p}.Finite := by
  refine Finite.subset (s := ⋃ j, {x | N.Adj i j ∧ x ∈ N.cell i ∩ N.cell j ∧ N.IsCorner x})
    (Set.finite_iUnion fun j : Fin N.n => ?_) fun p hp => ?_
  · by_cases h : N.Adj i j
    · obtain ⟨p, q, -, hpq⟩ := hi.exists_two_corners h
      exact ((finite_singleton q).insert p).subset fun x hx => hpq ▸ hx.2
    · simp [h]
  · obtain ⟨a, b, -, hab⟩ := hi.exists_two_adj hp.1 hp.2
    have ha : N.Adj i a ∧ p ∈ N.cell a := hab.ge (Or.inl rfl)
    exact mem_iUnion.2 ⟨a, ha.1, ⟨hp.1, ha.2⟩, hp.2⟩

/-- A point of a deep cell is joined to its site inside the cell. -/
lemma Deep.joinedIn_site (hx : x ∈ N.cell i) : JoinedIn (N.cell i) (N.site i) x := by
  obtain ⟨hu, hlx⟩ := hi.coord_mem hx
  have h0 : hi.lift 0 = N.site i := by
    simpa [hi.coord_site] using hi.lift_coord (N.site_mem i) (by simp)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, t • hi.coord x ∈ hi.local.cell :=
    fun t ht => hi.local.smul_mem_cell hu ht.1 ht.2
  refine JoinedIn.ofLine (f := fun t : ℝ => hi.lift (t • hi.coord x)) ?_ (by simpa using h0)
    (by simpa using hlx) (by rintro _ ⟨t, ht, rfl⟩; exact hi.lift_mem (hseg t ht))
  exact hi.continuousOn_lift.comp (continuous_id.smul continuous_const).continuousOn
    fun t ht => show ‖t • hi.coord x‖ < 10 by
      linarith [hi.local.norm_lt_of_mem_cell (hseg t ht)]

end Chart

/-- Around each point near the core lies a simply connected piece of the surface containing all
points within five units. -/
lemma exists_simplyConnected (hx : x ∈ N.S) (hn : N.Near 12 x) :
    ∃ W ⊆ N.S, IsSimplyConnected W ∧ ∀ y ∈ N.S, ‖y - x‖ < 5 → y ∈ W := by
  have hflat := N.flat x hx hn
  have hsurj := N.onto x hx hn
  set ι := N.frame x
  have hinj : ∀ a ∈ N.S, ∀ b ∈ N.S, ‖a - x‖ < 20 → ‖b - x‖ < 20 →
      ‖a - b‖ ≤ 2 * ‖plane ι (a - x) - plane ι (b - x)‖ := by
    intro a ha b hb had hbd
    rw [← plane_sub, sub_sub_sub_cancel_right]
    nlinarith [norm_sq_eq ι (a - b), pow_le_pow_left₀ (norm_nonneg _) (hflat a ha b hb had hbd) 2,
      norm_nonneg (a - b), norm_nonneg (plane ι (a - b))]
  choose σ hσS hσd hσ using hsurj
  let B : Set ℂ := Metric.ball 0 10
  let f : B → V := fun u => σ u.1 (mem_ball_zero_iff.1 u.2)
  have hfc : Continuous f := by
    refine (LipschitzWith.of_dist_le_mul (K := 2) fun u w => ?_).continuous
    have := hinj _ (hσS u.1 (mem_ball_zero_iff.1 u.2)) _ (hσS w.1 (mem_ball_zero_iff.1 w.2))
      (hσd _ _) (hσd _ _)
    rw [hσ, hσ] at this
    simpa [f, Subtype.dist_eq, dist_eq_norm] using this
  refine ⟨range f, range_subset_iff.2 fun u => hσS _ _, ?_, fun y hy hyd => ?_⟩
  · have : SimplyConnectedSpace B :=
      have := (convex_ball (0 : ℂ) 10).contractibleSpace ⟨0, by simp⟩
      inferInstance
    have hg : ∀ u : B, plane ι (f u - x) = u.1 := fun u => hσ _ _
    have hmem : ∀ y : range f, plane ι (y.1 - x) ∈ B := by
      rintro ⟨_, u, rfl⟩
      rw [hg]; exact u.2
    let e : B ≃ₜ range f :=
      { toFun := fun u => ⟨f u, mem_range_self u⟩
        invFun := fun y => ⟨plane ι (y.1 - x), hmem y⟩
        left_inv := fun u => Subtype.ext (hg u)
        right_inv := by
          rintro ⟨_, u, rfl⟩
          exact Subtype.ext (congrArg f (Subtype.ext (hg u)))
        continuous_toFun := hfc.subtype_mk _
        continuous_invFun := ((continuous_plane ι).comp
          (continuous_subtype_val.sub continuous_const)).subtype_mk hmem }
    exact e.symm.toHomotopyEquiv.simplyConnectedSpace
  · have hu : ‖plane ι (y - x)‖ < 10 := (norm_plane_le _ _).trans_lt (by linarith)
    refine ⟨⟨_, mem_ball_zero_iff.2 hu⟩, ?_⟩
    have := hinj y hy _ (hσS _ hu) (by linarith) (hσd _ hu)
    rw [hσ, sub_self, norm_zero, mul_zero] at this
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 this)).symm

/-- The cells at a corner form one ring: no proper part of them is closed under adjacency. -/
lemma exists_adj_across (hp : N.IsCorner p) (hn : N.Near 6 p) {A : Set (Fin N.n)}
    (hA : i ∈ A) (hi : p ∈ N.cell i) (hB : j ∉ A) (hj : p ∈ N.cell j) :
    ∃ a b, a ∈ A ∧ b ∉ A ∧ p ∈ N.cell a ∧ p ∈ N.cell b ∧ N.Adj a b := by
  have hflat := N.flat p hi.1 (hn.mono (by norm_num))
  have hsurj := N.onto p hi.1 (hn.mono (by norm_num))
  set ι := N.frame p
  choose σ hσS hσd hσ using hsurj
  have hinj : ∀ a ∈ N.S, ∀ b ∈ N.S, ‖a - p‖ < 20 → ‖b - p‖ < 20 →
      ‖a - b‖ ≤ 2 * ‖plane ι (a - p) - plane ι (b - p)‖ := by
    intro a ha b hb had hbd
    rw [← plane_sub, sub_sub_sub_cancel_right]
    nlinarith [norm_sq_eq ι (a - b), pow_le_pow_left₀ (norm_nonneg _) (hflat a ha b hb had hbd) 2,
      norm_nonneg (a - b), norm_nonneg (plane ι (a - b))]
  let C : Set V := ⋃ k ∈ {k | p ∈ N.cell k}, {q | q ∈ N.cell k ∧ N.IsCorner q ∧ q ≠ p}
  have hC : IsClosed C := ((toFinite _).biUnion fun k hk =>
    ((deep_of_mem_cell (hn.mono (le_refl _)) (by norm_num) hk).finite_corners).subset
      fun q hq => ⟨hq.1, hq.2.1⟩).isClosed
  have hev : ∀ᶠ y in 𝓝 p, (∀ k, y ∈ N.cell k → p ∈ N.cell k) ∧ y ∉ C :=
    (eventually_cell_subset p).and (hC.isOpen_compl.mem_nhds fun h => by
      obtain ⟨_, _, h⟩ := mem_iUnion₂.1 h
      exact h.2.2 rfl)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set δ := min (ε / 3) 1
  have hδ : 0 < δ := lt_min (by linarith) one_pos
  let U : Set V := {y | y ∈ N.S ∧ ‖y - p‖ < 20 ∧ plane ι (y - p) ∈ Metric.ball 0 δ \ {0}}
  let f : ℂ → V := fun u => if h : ‖u‖ < 10 then σ u h else p
  have hlt : ∀ u ∈ Metric.ball (0 : ℂ) δ, ‖u‖ < 10 := fun u hu =>
    (mem_ball_zero_iff.1 hu).trans_le ((min_le_right _ _).trans (by norm_num))
  have hUim : U = f '' (Metric.ball 0 δ \ {0}) := by
    refine Subset.antisymm (fun y ⟨hy, hyd, hu⟩ => ⟨_, hu, ?_⟩) ?_
    · simp only [f, dif_pos (hlt _ hu.1)]
      have := hinj y hy _ (hσS _ (hlt _ hu.1)) hyd (hσd _ (hlt _ hu.1))
      rw [hσ, sub_self, norm_zero, mul_zero] at this
      exact (sub_eq_zero.1 (norm_le_zero_iff.1 this)).symm
    · rintro _ ⟨u, hu, rfl⟩
      simp only [f, dif_pos (hlt _ hu.1)]
      exact ⟨hσS _ _, hσd _ _, by rw [hσ]; exact hu⟩
  have hUconn : IsPreconnected U := by
    rw [hUim]
    refine IsPreconnected.image ?_ f ?_
    · have e : Metric.ball (0 : ℂ) δ \ {0} =
          (fun z : ℝ × ℂ => z.1 • z.2) '' (Ioo 0 δ ×ˢ Metric.sphere 0 1) := by
        ext u
        constructor
        · rintro ⟨hu, hu0 : u ≠ 0⟩
          refine ⟨(‖u‖, ‖u‖⁻¹ • u), ⟨⟨norm_pos_iff.2 hu0, mem_ball_zero_iff.1 hu⟩, ?_⟩, ?_⟩
          · simp [norm_ne_zero_iff.2 hu0]
          · simp only [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hu0), one_smul]
        · rintro ⟨⟨t, θ⟩, ⟨ht, hθ⟩, rfl⟩
          rw [mem_sphere_zero_iff_norm] at hθ
          have hn : ‖t • θ‖ = t := by rw [norm_smul, hθ, mul_one, Real.norm_of_nonneg ht.1.le]
          exact ⟨mem_ball_zero_iff.2 (hn.trans_lt ht.2), fun h0 : t • θ = 0 => by
            rw [h0, norm_zero] at hn; exact ht.1.ne hn⟩
      rw [e]
      exact (isPreconnected_Ioo.prod (isConnected_sphere
        (by rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num) _
          zero_le_one).isPreconnected).image _ (by fun_prop)
    · refine (LipschitzOnWith.of_dist_le_mul (K := 2) fun u hu w hw => ?_).continuousOn
      simp only [f, dif_pos (hlt _ hu.1), dif_pos (hlt _ hw.1), dist_eq_norm]
      have := hinj _ (hσS _ (hlt _ hu.1)) _ (hσS _ (hlt _ hw.1)) (hσd _ _) (hσd _ _)
      rw [hσ, hσ] at this
      exact_mod_cast this
  have hsmall : ∀ y ∈ U, ‖y - p‖ < ε ∧ ‖y - p‖ ≤ 2 := by
    rintro y ⟨hy, hyd, hu⟩
    have h := hinj y hy p hi.1 hyd (by simp)
    rw [sub_self, plane_zero, sub_zero] at h
    have hb := mem_ball_zero_iff.1 hu.1
    exact ⟨by linarith [min_le_left (ε / 3) 1], by linarith [min_le_right (ε / 3) 1]⟩
  have hcells : ∀ y ∈ U, (∀ k, y ∈ N.cell k → p ∈ N.cell k) ∧ y ∉ C := fun y hy =>
    hball (by rw [dist_eq_norm]; exact (hsmall y hy).1)
  -- every cell at the corner meets the punctured piece
  have hmeet : ∀ k, p ∈ N.cell k → (U ∩ N.cell k).Nonempty := by
    intro k hk
    have hd : N.Deep k := deep_of_mem_cell hn (by norm_num) hk
    obtain ⟨a, b, -, hab⟩ := hd.exists_two_adj hk hp
    have ha : N.Adj k a ∧ p ∈ N.cell a := hab.ge (Or.inl rfl)
    by_contra hno
    rw [not_nonempty_iff_eq_empty] at hno
    let T : Set V := N.cell k ∩ N.cell a
    have hopen : ∀ᶠ y in 𝓝 p, y ∈ N.S → y ≠ p → y ∈ U := by
      have h1 : ∀ᶠ y in 𝓝 p, ‖y - p‖ < δ :=
        (continuous_id.sub continuous_const).norm.continuousAt.eventually
          (Iio_mem_nhds (by simpa using hδ))
      filter_upwards [h1] with y hy hyS hyp
      refine ⟨hyS, hy.trans_le ((min_le_right _ _).trans (by norm_num)),
        mem_ball_zero_iff.2 ((norm_plane_le _ _).trans_lt hy), fun h0 : plane ι (y - p) = 0 => ?_⟩
      have h := hinj y hyS p hi.1 (hy.trans_le ((min_le_right _ _).trans (by norm_num))) (by simp)
      rw [h0, sub_self, plane_zero, sub_zero, norm_zero, mul_zero] at h
      exact hyp (sub_eq_zero.1 (norm_le_zero_iff.1 h))
    obtain ⟨W, hW, hWo, hpW⟩ := eventually_nhds_iff.1 hopen
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := ha.1.2
    obtain ⟨y, hy, hyp⟩ : ∃ y ∈ T, y ≠ p := by
      rcases eq_or_ne x₁ p with rfl | h
      exacts [⟨x₂, hx₂, hne.symm⟩, ⟨x₁, hx₁, h⟩]
    have hT := hd.isPreconnected_inter ha.1.1.symm
    obtain ⟨z, hz, hzW, hzp⟩ := hT W {p}ᶜ hWo isOpen_compl_singleton
      (fun z _ => (eq_or_ne z p).elim (fun e => Or.inl (e ▸ hpW)) Or.inr)
      ⟨p, ⟨hk, ha.2⟩, hpW⟩ ⟨y, hy, hyp⟩
    exact (hno ▸ (⟨hW z hzW hz.1.1 hzp, hz.1⟩ : z ∈ U ∩ N.cell k) : z ∈ (∅ : Set V)).elim
  let SA : Set V := ⋃ k ∈ A, N.cell k
  let SB : Set V := ⋃ k ∈ Aᶜ, N.cell k
  have hSA : IsClosed SA := (toFinite A).isClosed_biUnion fun k _ => isClosed_cell k
  have hSB : IsClosed SB := (toFinite Aᶜ).isClosed_biUnion fun k _ => isClosed_cell k
  have hcov : U ⊆ SA ∪ SB := by
    intro y hy
    obtain ⟨k, hk⟩ := exists_mem_cell hy.1 ((hn.add (hsmall y hy).2).mono (by norm_num))
    by_cases h : k ∈ A
    · exact Or.inl (mem_biUnion h hk)
    · exact Or.inr (mem_biUnion h hk)
  obtain ⟨yA, hyA, hyA'⟩ := hmeet i hi
  obtain ⟨yB, hyB, hyB'⟩ := hmeet j hj
  obtain ⟨y, hyU, hyA2, hyB2⟩ := isPreconnected_closed_iff.1 hUconn SA SB hSA hSB hcov
    ⟨yA, hyA, mem_biUnion hA hyA'⟩ ⟨yB, hyB, mem_biUnion hB hyB'⟩
  obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 hyA2
  obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.1 hyB2
  have hab : b ≠ a := fun e => hb (e ▸ ha)
  have hpa := (hcells y hyU).1 a hya
  have hyp : y ≠ p := by
    rintro rfl
    exact hyU.2.2.2 (by simp [plane_zero])
  exact ⟨a, b, ha, hb, hpa, (hcells y hyU).1 b hyb,
    (deep_of_mem_cell hn (by norm_num) hpa).adj_of_not_isCorner hab ⟨hya, hyb⟩
      fun hc => (hcells y hyU).2 (mem_biUnion hpa ⟨hya, hc, hyp⟩)⟩

end SiteNet

end Canon.SurfaceCells
