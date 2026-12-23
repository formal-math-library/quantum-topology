import Canon.Other.Proofs.Lemmas.Manifold.SurfaceCells.Words

/-!
# The sense of the sides of a coherent site net

When the planes of neighbouring points have the same sense of rotation, the counterclockwise
senses of a side seen from its two cells are opposite, so every ring runs counterclockwise and
each generator occurs in the words of the corners with both exponents.
-/

noncomputable section

open Set Filter Topology

namespace Canon.SurfaceCells

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open scoped RealInnerProductSpace

lemma plane_add (ι : ℂ →ₗᵢ[ℝ] V) (x y : V) : plane ι (x + y) = plane ι x + plane ι y := by
  apply Complex.ext <;> simp [plane, inner_add_right]

lemma plane_map_eq (ι κ : ℂ →ₗᵢ[ℝ] V) (u : ℂ) :
    plane κ (ι u) = u.re • plane κ (ι 1) + u.im • plane κ (ι Complex.I) := by
  have hu : u = u.re • (1 : ℂ) + u.im • Complex.I := by apply Complex.ext <;> simp
  have hι : ι u = u.re • ι 1 + u.im • ι Complex.I := by
    conv_lhs => rw [hu]
    rw [map_add, map_smul, map_smul]
  rw [hι]
  apply Complex.ext <;> simp [plane, inner_add_right, real_inner_smul_right]

/-- Up to the distance of two vectors from the first plane, the area they span in the second is
the area they span in the first times the Jacobian of the projection. -/
lemma abs_cross_plane_sub_le (ι κ : ℂ →ₗᵢ[ℝ] V) {x y : V} {δ : ℝ}
    (hx : ‖x - ι (plane ι x)‖ ≤ δ * ‖x‖) (hy : ‖y - ι (plane ι y)‖ ≤ δ * ‖y‖) :
    |cross (plane κ x) (plane κ y) -
      cross (plane κ (ι 1)) (plane κ (ι Complex.I)) * cross (plane ι x) (plane ι y)| ≤
      (2 * δ + δ ^ 2) * (‖x‖ * ‖y‖) := by
  set u := plane ι x
  set w := plane ι y
  set r := x - ι u with hr
  set t := y - ι w with ht
  have ex : plane κ x = plane κ (ι u) + plane κ r := by
    rw [← plane_add, hr, add_sub_cancel]
  have ey : plane κ y = plane κ (ι w) + plane κ t := by
    rw [← plane_add, ht, add_sub_cancel]
  have e : cross (plane κ x) (plane κ y) -
      cross (plane κ (ι 1)) (plane κ (ι Complex.I)) * cross u w =
      cross (plane κ (ι u)) (plane κ t) + cross (plane κ r) (plane κ (ι w)) +
        cross (plane κ r) (plane κ t) := by
    rw [ex, ey, plane_map_eq ι κ u, plane_map_eq ι κ w]
    simp only [cross, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul]
    ring
  rw [e]
  have hu : ‖plane κ (ι u)‖ ≤ ‖x‖ := by
    refine (norm_plane_le _ _).trans ?_
    rw [ι.norm_map]; exact norm_plane_le _ _
  have hw : ‖plane κ (ι w)‖ ≤ ‖y‖ := by
    refine (norm_plane_le _ _).trans ?_
    rw [ι.norm_map]; exact norm_plane_le _ _
  have hr' := (norm_plane_le κ r).trans hx
  have ht' := (norm_plane_le κ t).trans hy
  have hδ : 0 ≤ δ * ‖x‖ := (norm_nonneg _).trans hr'
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add
    ((abs_cross_le _ _).trans (mul_le_mul hu ht' (norm_nonneg _) (norm_nonneg _)))
    ((abs_cross_le _ _).trans (mul_le_mul hr' hw (norm_nonneg _) hδ)))
    ((abs_cross_le _ _).trans (mul_le_mul hr' ht' (norm_nonneg _) hδ))).trans_eq ?_)
  ring

namespace SiteNet

variable {N : SiteNet V} {a b : Fin N.n} {p q : V}

lemma Deep.norm_sub_le_abs_cross (hd : N.Deep a) (hab : b ≠ a)
    (hp : p ∈ N.cell a ∩ N.cell b) (hq : q ∈ N.cell a ∩ N.cell b) :
    3 / 4 * ‖p - q‖ ≤
      |cross (hd.coord (N.site b)) (hd.coord p) - cross (hd.coord (N.site b)) (hd.coord q)| := by
  have h1 := hd.coord_mem_edge (l := hd.nb hab hp) hp
  have h2 := hd.coord_mem_edge (l := hd.nb hab hp) hq
  have h := hd.local.norm_sub_le_cross (hd.local.norm_le_three_of_mem_cell h2.1)
    (hd.local.norm_le_three_of_mem_cell h1.1) h2.2 h1.2
  have hp1 := hd.dist_lt_one hp.1
  have hq1 := hd.dist_lt_one hq.1
  have := hd.norm_sub_le hp.1.1 hq.1.1 (by linarith) (by linarith)
  exact le_trans (by linarith [norm_nonneg (hd.coord p - hd.coord q)]) h

/-- At one end of a side, the sense is the sign of the area spanned with the side. -/
lemma sense_iff (hd : N.Deep a) (hab : N.Adj a b) (hp : p ∈ N.cell a ∩ N.cell b)
    (hpc : N.IsCorner p) (hq : q ∈ N.cell a ∩ N.cell b) (hne : q ≠ p) :
    N.Sense a b p ↔
      cross (hd.coord (N.site b)) (hd.coord q) < cross (hd.coord (N.site b)) (hd.coord p) := by
  have hne' := hd.norm_sub_le_abs_cross hab.1.symm hp hq
  have hpos : 0 < ‖p - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
  have hqe := hd.coord_mem_edge (l := hd.nb hab.1.symm hp) hq
  constructor
  · rintro ⟨_, l, rfl, hs⟩
    refine lt_of_le_of_ne (hs.2.2 _ hqe) fun e => ?_
    rw [e, sub_self, abs_zero] at hne'
    linarith
  · intro hlt
    refine ⟨hd, hd.nb hab.1.symm hp, rfl, ((hd.isCorner_iff hab hp).1 hpc).resolve_left
      fun hs => ?_⟩
    exact absurd (hs.2.2 _ hqe) (not_le.2 hlt)

/-- In a coherent net the senses of a side from its two cells are opposite. -/
theorem sense_iff_not_sense (hco : N.IsCoherent) (hda : N.Deep a) (hdb : N.Deep b)
    (hab : N.Adj a b) (hp : p ∈ N.cell a ∩ N.cell b) (hpc : N.IsCorner p) :
    N.Sense a b p ↔ ¬ N.Sense b a p := by
  obtain ⟨q, hq, hne⟩ : ∃ q ∈ N.cell a ∩ N.cell b, q ≠ p := by
    obtain ⟨-, x, hx, y, hy, hxy⟩ := id hab
    rcases eq_or_ne x p with rfl | h
    exacts [⟨y, hy, hxy.symm⟩, ⟨x, hx, h⟩]
  rw [sense_iff hda hab hp hpc hq hne, sense_iff hdb hab.symm hp.symm hpc hq.symm hne, not_lt]
  have hpos : 0 < ‖p - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
  have h4 := hda.nb_of_mem_cells hp.1 hp.2
  have hdet := hco _ (N.site_mem a) _ (N.site_mem b) hda.near hdb.near
    (by rwa [norm_sub_rev])
  have hA := hda.norm_sub_le_abs_cross hab.1.symm hp hq
  have hB := hdb.norm_sub_le_abs_cross hab.1 hp.symm hq.symm
  have e1 : ∀ {c : Fin N.n} (hc : N.Deep c) (d : V),
      cross (hc.coord d) (hc.coord p) - cross (hc.coord d) (hc.coord q) =
        cross (plane hc.frame (d - N.site c)) (plane hc.frame (p - q)) := fun hc d => by
    rw [Deep.coord, Deep.coord, Deep.coord, ← cross_sub, ← plane_sub, sub_sub_sub_cancel_right]
  have hp1 := hda.dist_lt_one hp.1
  have hq1 := hda.dist_lt_one hq.1
  have herr := abs_le.1 (abs_cross_plane_sub_le hda.frame hdb.frame
    (δ := 1 / 10000)
    (hda.flat (N.site_mem b) (N.site_mem a) (by linarith) (by simp))
    (hda.flat hp.1.1 hq.1.1 (by linarith) (by linarith)))
  have hB' : cross (plane hdb.frame (N.site a - N.site b)) (plane hdb.frame (p - q)) =
      -cross (plane hdb.frame (N.site b - N.site a)) (plane hdb.frame (p - q)) := by
    rw [plane_sub hdb.frame (N.site a), plane_sub hdb.frame (N.site b)]
    simp only [cross, Complex.sub_re, Complex.sub_im]
    ring
  rw [e1 hda] at hA
  rw [e1 hdb, hB', abs_neg] at hB
  have h1 := e1 hda (N.site b)
  have h2 := e1 hdb (N.site a)
  rw [hB'] at h2
  set A := cross (plane hda.frame (N.site b - N.site a)) (plane hda.frame (p - q))
  set B := cross (plane hdb.frame (N.site b - N.site a)) (plane hdb.frame (p - q))
  have hdet' : 0 < cross (plane hdb.frame (hda.frame 1)) (plane hdb.frame (hda.frame Complex.I)) :=
    hdet
  have hsmall : (2 * (1 / 10000) + (1 / 10000) ^ 2) * (‖N.site b - N.site a‖ * ‖p - q‖) <
      3 / 4 * ‖p - q‖ := by nlinarith
  rcases abs_cases B with ⟨e, -⟩ | ⟨e, -⟩
  · refine ⟨fun _ => by linarith, fun _ => ?_⟩
    by_contra hlt
    have := mul_nonpos_of_nonneg_of_nonpos hdet'.le (show A ≤ 0 by linarith)
    linarith
  · refine ⟨fun h => ?_, fun _ => by linarith⟩
    have := mul_pos hdet' (show 0 < A by linarith)
    linarith

variable (hco : N.IsCoherent)
include hco

/-- In a coherent net every step of a ring is counterclockwise. -/
theorem sense_ring (p : N.CoreCorner) (i : ℕ) : N.Sense (ring p i) (ring p (i + 1)) p := by
  induction i with
  | zero => exact sense_ring_zero p
  | succ i ih =>
    have hmem := fun j => (isRing p).mem_cell j
    have hd : ∀ j, N.Deep (ring p j) := fun j =>
      deep_of_mem_cell (near_core p) (by norm_num) (hmem j)
    have hnot : ¬ N.Sense (ring p (i + 1)) (ring p i) p :=
      (sense_iff_not_sense hco (hd i) (hd _) ((isRing p).adj i) ⟨hmem i, hmem _⟩ p.2.1).1 ih
    obtain ⟨x, y, hxy, hset⟩ := (hd (i + 1)).exists_two_adj (hmem _) p.2.1
    have hx : N.Adj (ring p (i + 1)) x ∧ (p : V) ∈ N.cell x := hset.ge (Or.inl rfl)
    have hy : N.Adj (ring p (i + 1)) y ∧ (p : V) ∈ N.cell y := hset.ge (Or.inr rfl)
    obtain ⟨l, hl⟩ := (hd (i + 1)).local.exists_isStop
      (i := (hd (i + 1)).nb hx.1.1.symm ⟨hmem _, hx.2⟩)
      (j := (hd (i + 1)).nb hy.1.1.symm ⟨hmem _, hy.2⟩) ((hd (i + 1)).coord_mem (hmem _)).1
      (fun e => hxy (congrArg Subtype.val e))
      ((hd (i + 1)).coord_mem_edge (l := (hd (i + 1)).nb _ _) ⟨hmem _, hx.2⟩).2
      ((hd (i + 1)).coord_mem_edge (l := (hd (i + 1)).nb _ _) ⟨hmem _, hy.2⟩).2
    have hS : N.Sense (ring p (i + 1)) l.1 p := ⟨hd _, l, rfl, hl⟩
    have hlm := ((hd (i + 1)).lift_mem_edge hl.1).2
    rw [((hd (i + 1)).coord_mem (hmem _)).2] at hlm
    have hadj : N.Adj (ring p (i + 1)) l.1 := by
      refine ((hd (i + 1)).isSide_iff l).1 ?_
      obtain ⟨w, hw, hlt⟩ := hl.2.1
      exact ⟨_, hl.1, w, hw, fun e => hlt.ne' (by rw [e])⟩
    obtain ⟨j, -, ⟨hj, hj'⟩ | ⟨hj, hj'⟩⟩ := (isRing p).exists_step _ _ (hmem _) hlm hadj
    · have : ring p (i + 1 + 1) = ring p (j + 1) := by
        rw [(isRing p).eq_iff] at hj ⊢
        rw [Nat.add_mod, ← hj, ← Nat.add_mod]
      rwa [this, hj']
    · have : ring p i = ring p j := by
        rw [(isRing p).eq_iff] at hj' ⊢
        exact Nat.ModEq.add_right_cancel' 1 hj'.symm
      exact absurd (hj ▸ hS) (this ▸ hnot)

/-- In a coherent net each generator occurs with both exponents among the words of corners,
provided the ends of its side are in the core. -/
theorem exists_mem_word (T : N.SideSet) (hK : ∀ p, N.IsCorner p → p ∈ N.K) (e : Arc T)
    (s : Bool) : ∃ p, (e, s) ∈ word T p := by
  obtain ⟨⟨a, b⟩, hlt, hab, hda, hdb, ht⟩ := e
  have key : ∀ {a b : Fin N.n}, N.Adj a b → N.Deep a → N.Deep b →
      ∃ (p : N.CoreCorner) (i : ℕ), i < ringLength p ∧ ring p i = a ∧ ring p (i + 1) = b := by
    intro a b hab hda hdb
    obtain ⟨u, hu, huu⟩ := hda.local.exists_stop
      ((hda.isSide_iff (hda.nb hab.1.symm hab.2.choose_spec.1)).2 hab)
    have hm := hda.lift_mem_edge hu.1
    have hc : N.IsCorner (hda.lift u) := (hda.isCorner_iff hab hm).2
      (Or.inr (by rw [hda.coord_lift_edge hu.1]; exact hu))
    have hsense : N.Sense a b (hda.lift u) :=
      ⟨hda, _, rfl, by rw [hda.coord_lift_edge hu.1]; exact hu⟩
    let p : N.CoreCorner := ⟨_, hc, hK _ hc⟩
    obtain ⟨i, hi, h | ⟨h, h'⟩⟩ := (isRing p).exists_step a b hm.1 hm.2 hab
    · exact ⟨p, i, hi, h⟩
    · have hr := sense_ring hco p i
      rw [h, h'] at hr
      exact absurd hr
        ((sense_iff_not_sense hco hda hdb hab hm hc).1 hsense)
  have hmem : ∀ (p : N.CoreCorner) (m i : ℕ), i < m → ∀ l ∈ letter T (ring p i) (ring p (i + 1)),
      l ∈ initialWord T p m := fun p m => by
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i hi l hl
      rw [initialWord, List.mem_append]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      exacts [Or.inl (ih i h l hl), Or.inr hl]
  cases s
  · obtain ⟨p, i, hi, h, h'⟩ := key hab.symm hdb hda
    refine ⟨p, hmem p _ i hi _ ?_⟩
    rw [h, h', letter_swap]
    unfold letter
    rw [dif_pos ⟨hlt, hab, hda, hdb, ht⟩]
    simp [FreeGroup.invRev]
  · obtain ⟨p, i, hi, h, h'⟩ := key hab hda hdb
    refine ⟨p, hmem p _ i hi _ ?_⟩
    rw [h, h']
    unfold letter
    rw [dif_pos ⟨hlt, hab, hda, hdb, ht⟩]
    simp

end SiteNet

end Canon.SurfaceCells
