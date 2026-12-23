/-
Trivalent graphs in the disc near their points.
-/
import Canon.Lemmas.Skein.Spider.StarGraph.Valency
import Canon.Skein.Spider.RankTwo

/-!
# Trivalent graphs in the disc

Near each of its points a trivalent graph in the disc is a star: three arcs begin at a vertex, two
at another point of the open disc and one at a point of the rim.

## Main definitions

* `Kuperberg.vertices`: the vertices of a graph in the disc.

## Main results

* `Kuperberg.IsTrivalentDiskGraph.exists_isStar`: the arcs that begin at a point.
-/

open Set Metric Topology Skein

namespace Kuperberg

variable {G H Γ : Set ℂ} {x : ℂ}

/-- The vertices of a graph in the disc. -/
def vertices (G : Set ℂ) : Set ℂ := {x | ‖x‖ < 1 ∧ HasDiskModel G univ diskTripod x}

/-- The centre of a local model. -/
theorem HasDiskModel.mem (h : HasDiskModel G H Γ x) (h0 : (0 : ℂ) ∈ Γ) : x ∈ G := by
  obtain ⟨e, hx, hx0, -, hG⟩ := h
  obtain ⟨y, ⟨hy, hys⟩, hy0⟩ := hG.ge ⟨h0, hx0 ▸ e.map_source hx⟩
  exact e.injOn hys hx (hy0.trans hx0.symm) ▸ hy

/-- Where a set looks like finitely many rays it is a star. -/
theorem HasDiskModel.exists_isStar (h : HasDiskModel G H Γ x) {n : ℕ} [NeZero n] {δ : Fin n → ℂ}
    (hδ : Function.Injective δ) (hδ₁ : ∀ i, ‖δ i‖ = 1)
    (hΓ : ∀ w, w ∈ Γ ↔ ∃ i, ∃ t : ℝ, 0 ≤ t ∧ w = t * δ i) : ∃ γ : Fin n → ℝ → ℂ, IsStar G x γ := by
  obtain ⟨e, hx, hx0, -, hG⟩ := h
  have h0 : (0 : ℂ) ∈ e.target := hx0 ▸ e.map_source hx
  have hex : e.symm 0 = x := by rw [← hx0, e.left_inv hx]
  obtain ⟨r, hr, hrT⟩ := nhds_basis_closedBall.mem_iff.1 (e.open_target.mem_nhds h0)
  have hmem : ∀ w ∈ e.target, e.symm w ∈ G ↔ w ∈ Γ := fun w hw => by
    constructor
    · exact fun h => e.right_inv hw ▸ (hG.le ⟨_, ⟨h, e.map_target hw⟩, rfl⟩).1
    · intro h
      obtain ⟨y, hy, rfl⟩ := hG.ge ⟨h, hw⟩
      rw [e.left_inv hy.2]
      exact hy.1
  have hn : ∀ (i) {t : ℝ}, 0 ≤ t → ‖(t * δ i : ℂ)‖ = t := fun i t ht => by
    rw [norm_mul, hδ₁, mul_one, Complex.norm_real, Real.norm_of_nonneg ht]
  have ht : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → 0 ≤ r * t ∧ r * t ≤ r := fun ht =>
    ⟨mul_nonneg hr.le ht.1, mul_le_of_le_one_right hr.le ht.2⟩
  have hT : ∀ (i) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ((r * t : ℝ) * δ i : ℂ) ∈ e.target := fun i t h =>
    hrT (mem_closedBall_zero_iff.2 ((hn i (ht h).1).trans_le (ht h).2))
  have hδ₀ : ∀ i, δ i ≠ 0 := fun i => norm_ne_zero_iff.1 (by rw [hδ₁]; exact one_ne_zero)
  refine (Skein.exists_isStar (G := G) (z := x) (γ := fun i t => e.symm ((r * t : ℝ) * δ i))
    (hex ▸ (hmem 0 h0).2 ((hΓ 0).2 ⟨0, 0, le_rfl, by simp⟩)) (fun i => ⟨?_, fun s hs t ht e' => ?_,
      by simp [hex], fun t h => (hmem _ (hT i h)).2 ((hΓ _).2 ⟨i, _, (ht h).1, rfl⟩)⟩)
    (fun i j hij => ?_) ?_ Filter.univ_mem).imp fun γ hγ => hγ.1
  · exact e.continuousOn_symm.comp (by fun_prop) fun t h => hT i h
  · have := mul_right_cancel₀ (hδ₀ i) (e.symm.injOn (hT i hs) (hT i ht) e')
    exact mul_left_cancel₀ hr.ne' (Complex.ofReal_injective this)
  · rintro _ ⟨⟨s, hs, rfl⟩, t, h, e'⟩
    have e' := e.symm.injOn (hT j h) (hT i hs) e'
    have hst : r * t = r * s := by rw [← hn j (ht h).1, e', hn i (ht hs).1]
    rw [hst] at e'
    have : r * s = 0 := by
      by_contra h0
      exact hij (hδ (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0) e')).symm
    simp [this, hex]
  · refine mem_nhdsWithin.2 ⟨e.symm '' ball 0 r, e.symm.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans hrT), ⟨0, mem_ball_self hr, hex⟩, ?_⟩
    rintro _ ⟨⟨w, hw, rfl⟩, hwG⟩
    obtain ⟨i, t, ht, rfl⟩ := (hΓ w).1 ((hmem w (hrT (ball_subset_closedBall hw))).1 hwG)
    rw [mem_ball_zero_iff, hn i ht] at hw
    refine .inr (mem_iUnion.2 ⟨i, t / r, ⟨div_nonneg ht hr.le, (div_lt_one hr).2 hw⟩, ?_⟩)
    beta_reduce
    rw [mul_div_cancel₀ _ hr.ne']

/-- Two arcs begin at an inner point of an edge. -/
theorem HasDiskModel.exists_isStar_two (h : HasDiskModel G H {z | z.im = 0} x) :
    ∃ γ : Fin 2 → ℝ → ℂ, IsStar G x γ := by
  refine h.exists_isStar (δ := ![1, -1]) (fun i j h => ?_) (by simp [Fin.forall_fin_succ])
    fun w => ⟨fun h => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff] at h ⊢ <;> norm_num at h
  · rcases le_total 0 w.re with h0 | h0
    · exact ⟨0, w.re, h0, Complex.ext (by simp) (by simpa using h)⟩
    · exact ⟨1, -w.re, neg_nonneg.2 h0, Complex.ext (by simp) (by simpa using h)⟩
  · rintro ⟨i, t, -, rfl⟩
    fin_cases i <;> simp

/-- Three arcs begin at a vertex. -/
theorem exists_isStar_of_mem_vertices (hx : x ∈ vertices G) :
    ∃ γ : Fin 3 → ℝ → ℂ, IsStar G x γ := by
  refine hx.2.exists_isStar (δ := ![1, -1, Complex.I]) (fun i j h => ?_)
    (by simp [Fin.forall_fin_succ]) fun w => ⟨?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff] at h ⊢ <;> norm_num at h
  · rintro (h | ⟨h, h'⟩)
    · rcases le_total 0 w.re with h0 | h0
      · exact ⟨0, w.re, h0, Complex.ext (by simp) (by simpa using h)⟩
      · exact ⟨1, -w.re, neg_nonneg.2 h0, Complex.ext (by simp) (by simpa using h)⟩
    · exact ⟨2, w.im, h', Complex.ext (by simpa using h) (by simp)⟩
  · rintro ⟨i, t, ht, rfl⟩
    fin_cases i <;> simp [diskTripod, ht]

namespace IsTrivalentDiskGraph

/-- A graph in the disc is a star near each of its points. -/
theorem exists_isStar (hG : IsTrivalentDiskGraph G) (hx : x ∈ G) :
    ∃ (m : ℕ) (γ : Fin m → ℝ → ℂ), (x ∉ vertices G → ‖x‖ < 1 → m = 2) ∧ (‖x‖ = 1 → m = 1) ∧
      IsStar G x γ := by
  rcases hG.2 x (hG.1 hx) with ⟨U, hU, h⟩ | ⟨h1, Γ, rfl | rfl, h⟩ | ⟨h1, h⟩
  · exact absurd h (Set.nonempty_iff_ne_empty.1 ⟨x, hx, mem_of_mem_nhds hU⟩)
  · obtain ⟨γ, hγ⟩ := h.exists_isStar_two
    exact ⟨2, γ, fun _ _ => rfl, fun h => absurd h h1.ne, hγ⟩
  · obtain ⟨γ, hγ⟩ := exists_isStar_of_mem_vertices ⟨h1, h⟩
    exact ⟨3, γ, fun hv => absurd ⟨h1, h⟩ hv, fun h => absurd h h1.ne, hγ⟩
  · obtain ⟨γ, hγ⟩ := h.exists_isStar (δ := ![Complex.I]) (fun i j _ => Subsingleton.elim i j)
      (by simp) fun w => ⟨fun h => ⟨0, w.im, h.2, Complex.ext (by simpa using h.1) (by simp)⟩, by
        rintro ⟨i, t, ht, rfl⟩
        simp [ht]⟩
    exact ⟨1, γ, fun _ h => absurd h1 h.ne, fun _ => rfl, hγ⟩

/-- A graph in the disc is compact. -/
theorem isCompact (hG : IsTrivalentDiskGraph G) : IsCompact G := by
  refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isOpen_compl_iff.1
    (isOpen_iff_mem_nhds.2 fun x hx => ?_)) hG.1
  by_cases hxb : x ∈ closedBall (0 : ℂ) 1
  · rcases hG.2 x hxb with ⟨U, hU, h⟩ | ⟨-, Γ, rfl | rfl, h⟩ | ⟨-, h⟩
    · exact Filter.mem_of_superset hU fun y hy hyG => notMem_empty y (h.le ⟨hyG, hy⟩)
    all_goals exact absurd (h.mem (by simp [diskTripod])) hx
  · exact Filter.mem_of_superset (isClosed_closedBall.isOpen_compl.mem_nhds hxb)
      (compl_subset_compl.2 hG.1)

end IsTrivalentDiskGraph

end Kuperberg
