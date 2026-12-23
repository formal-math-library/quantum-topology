import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EdgeCycle
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LinkDisc
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.OrderedFlag

/-!
# Tubes of a subdivided three-manifold

Where two nested faces of one side both have positive weight, the height and the progress are
disc and interval coordinates: below, the coordinates of the cycle around the edge with the
height as radius; above, the coordinates of the triangle less their least one.

## Main results

* `Canon.exists_sideTube`
-/

noncomputable section

open Set Metric Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite)
  {k : ℕ} {q : Finset E × Finset E}

omit [FiniteDimensional ℝ E] in
/-- Shares of a positive amount recover the parts. -/
theorem share_mul_add {a b : ℝ} (h : 0 < a + b) : (a + b) * (b / (a + b)) = b := by
  field_simp

theorem ne_add_one_of_three_le {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) : i ≠ i + 1 :=
  fun h ↦ by
    have := congrArg Fin.val (left_eq_add.1 h)
    rw [Fin.val_one', Fin.val_zero, Nat.one_mod_eq_one.2 (by omega)] at this
    omega

theorem sum_four {α : Type*} [DecidableEq α] {G : Type*} [AddCommMonoid G] {a b c d : α}
    (ha : a ∉ ({c, d} : Finset α)) (hb : b ∉ ({c, d} : Finset α)) (hab : a ≠ b) (hcd : c ≠ d)
    {f : α → G} : ∑ u ∈ ({a, b, c, d} : Finset α), f u = f a + f b + (f c + f d) := by
  rw [Finset.sum_insert (by simpa [hab] using ha), Finset.sum_insert hb, Finset.sum_pair hcd,
    add_assoc]

/-- Cone coordinates of the points with positive weight on an edge of a side give a tube. -/
theorem exists_tube_of_coordinates {n : ℕ} [NeZero n] (hn : 3 ≤ n) {ρ : (Fin n → ℝ) → ℝ}
    (hρ : Continuous ρ) (hhom : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ cycleCone n, ρ (t • c) = t * ρ c)
    (hpos : ∀ c ∈ cycleCone n, c ≠ 0 → 0 < ρ c) (hq : q ∈ sideEdges hK k)
    {φ : K.space → Fin n → ℝ} (hφ : Continuous φ) {inv : (Fin n → ℝ) × ℝ → E}
    (hinv : Continuous inv) (x₀ : K.space)
    (hmap : ∀ x ∈ faceStar hK q.1 ∩ faceStar hK q.2,
      φ x ∈ cycleCone n ∧ ρ (φ x) = sideHeight hK k x ∧
        inv (φ x, faceProgress hK q.1 q.2 x) = x)
    (hback : ∀ c ∈ cycleCone n, ρ c < 1 → ∀ t ∈ Ioo (0 : ℝ) 1,
      ∃ x ∈ faceStar hK q.1 ∩ faceStar hK q.2,
        (x : E) = inv (c, t) ∧ φ x = c ∧ faceProgress hK q.1 q.2 x = t) :
    ∃ Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) K.space,
      Φ.source = ball 0 1 ×ˢ Ioo 0 1 ∧ Φ.target = faceStar hK q.1 ∩ faceStar hK q.2 ∧
      ∀ p ∈ Φ.source,
        sideHeight hK k (Φ p) = ‖p.1‖ ∧ faceProgress hK q.1 q.2 (Φ p) = p.2 := by
  classical
  obtain ⟨h, hh⟩ := exists_homeomorph_cycleCone hn hρ.continuousOn hhom hpos
  set U := faceStar hK q.1 ∩ faceStar hK q.2
  let F : EuclideanSpace ℝ (Fin 2) × ℝ → K.space := fun p ↦
    if hp : inv ((h.symm p.1 : Fin n → ℝ), p.2) ∈ K.space then ⟨_, hp⟩ else x₀
  let G : K.space → EuclideanSpace ℝ (Fin 2) × ℝ := fun x ↦
    (if hx : φ x ∈ cycleCone n then h ⟨φ x, hx⟩ else 0, faceProgress hK q.1 q.2 x)
  have hU : ∀ x ∈ U, G x ∈ ball 0 1 ×ˢ Ioo (0 : ℝ) 1 ∧ F (G x) = x := fun x hx ↦ by
    obtain ⟨hc, hρx, hix⟩ := hmap x hx
    have h₁ : 0 < faceWeight hK q.1 x := hx.1
    have h₂ : 0 < faceWeight hK q.2 x := hx.2
    have hsum : 0 < ∑ s ∈ sideFaces hK k, faceWeight hK s x :=
      h₁.trans_le (Finset.single_le_sum (f := fun s ↦ faceWeight hK s x)
        (fun _ _ ↦ faceWeight_nonneg hK) ((mem_sideEdges hK).1 hq).1)
    refine ⟨⟨?_, div_pos h₂ (add_pos h₁ h₂), (div_lt_one (add_pos h₁ h₂)).2 ?_⟩, ?_⟩
    · simp only [G, dif_pos hc, mem_ball_zero_iff, hh, hρx, sideHeight_apply]
      linarith
    · linarith
    · simp only [F, G, dif_pos hc, h.symm_apply_apply, hix]
      rw [dif_pos x.2]
  have hB : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Ioo (0 : ℝ) 1,
      F p ∈ U ∧ (F p : E) = inv ((h.symm p.1 : Fin n → ℝ), p.2) ∧ G (F p) = p ∧
        sideHeight hK k (F p) = ‖p.1‖ := fun p hp ↦ by
    have hlt : ρ (h.symm p.1) < 1 := by
      rw [← hh, h.apply_symm_apply]
      exact mem_ball_zero_iff.1 hp.1
    obtain ⟨x, hxU, hx, hφx, hpx⟩ := hback _ (h.symm p.1).2 hlt p.2 hp.2
    have hFx : F p = x := by simp [F, ← hx]
    refine ⟨hFx ▸ hxU, hFx ▸ hx, ?_, ?_⟩
    · rw [hFx]
      exact Prod.ext (by simp [G, hφx]) hpx
    · rw [hFx, ← (hmap x hxU).2.1, hφx, ← hh, h.apply_symm_apply]
  refine ⟨{
    toFun := F
    invFun := G
    source := ball 0 1 ×ˢ Ioo 0 1
    target := U
    map_source' := fun p hp ↦ (hB p hp).1
    map_target' := fun x hx ↦ (hU x hx).1
    left_inv' := fun p hp ↦ (hB p hp).2.2.1
    right_inv' := fun x hx ↦ (hU x hx).2
    open_source := isOpen_ball.prod isOpen_Ioo
    open_target := (isOpen_faceStar hK _).inter (isOpen_faceStar hK _)
    continuousOn_toFun := IsInducing.subtypeVal.continuousOn_iff.2
      ((hinv.comp (((continuous_subtype_val.comp h.symm.continuous).comp continuous_fst).prodMk
        continuous_snd)).continuousOn.congr fun p hp ↦ (hB p hp).2.1)
    continuousOn_invFun := ?_ }, rfl, rfl,
    fun p hp ↦ ⟨(hB p hp).2.2.2, congrArg Prod.snd (hB p hp).2.2.1⟩⟩
  refine ContinuousOn.prodMk ?_
    ((continuousOn_faceProgress hK _ _).mono (inter_subset_left.trans subset_union_left))
  rw [continuousOn_iff_continuous_domRestrict]
  refine (h.continuous.comp ((hφ.comp continuous_subtype_val).subtype_mk
    fun x : U ↦ (hmap x x.2).1)).congr fun x ↦ ?_
  simp [(hmap x x.2).1]

/-- The weights of the two ends from the cone coordinates and the progress below. -/
def lowerTubeBase {n : ℕ} (z : (Fin n → ℝ) × ℝ) : ℝ :=
  ‖z.1‖ + (1 - (2 * ‖z.1‖ + ∑ i, z.1 i)) * z.2 / 2

/-- The point with given cone coordinates and progress below. -/
def lowerTubePoint {n : ℕ} (v w : E) (c : Fin n → E) (z : (Fin n → ℝ) × ℝ) : E :=
  (lowerTubeBase z + (1 - (2 * ‖z.1‖ + ∑ i, z.1 i)) * (1 - z.2)) • v + lowerTubeBase z • w +
    ∑ i, z.1 i • c i

section Edge

variable {n : ℕ} [NeZero n] (hn : 3 ≤ n) {v w : E} (hvw : v ≠ w) {c : Fin n → E}
  (hc : Function.Injective c) (hcvw : ∀ i, c i ≠ v ∧ c i ≠ w)
  (htop : ∀ t, t ∈ topFaces hK 3 ∧ {v, w} ⊆ t ↔ ∃ i, t = {v, w, c i, c (i + 1)})
include hn hvw hc hcvw htop

/-- Below, the coordinates of the cycle are cone coordinates with the height as radius, and with
the progress they give back the point. -/
theorem edgeCoordinates_spec (hpure : ∀ r ∈ K.faces, ∃ q ∈ topFaces hK 3, r ⊆ q)
    (hsK : {v} ∈ K.faces) (htK : {v, w} ∈ K.faces) {x : K.space}
    (hx₁ : x ∈ faceStar hK {v}) (hx₂ : x ∈ faceStar hK {v, w}) :
    (fun j ↦ bary K (c j) x) ∈ cycleCone n ∧
      (2 * ‖fun j ↦ bary K (c j) (x : E)‖ + ∑ j, bary K (c j) x) = sideHeight hK 1 x ∧
      lowerTubePoint v w c (fun j ↦ bary K (c j) x, faceProgress hK {v} {v, w} x) = x := by
  have hx₁' : 0 < faceWeight hK {v} x := hx₁
  have hx₂' : 0 < faceWeight hK {v, w} x := hx₂
  obtain ⟨p, hp, hpK, hxp, hb, hp₀, hp₁⟩ := exists_ordered_of_pos hK hpure x.2 hsK htK
    (i := 0) (j := 1) (by simp) (by simp [hvw]) hx₁ hx₂
  obtain rfl : p 0 = v := by simpa [listPrefix, show Finset.Iic (0 : Fin 4) = {0} by decide]
    using hp₀
  obtain rfl : p 1 = w := by
    have h : p 1 ∈ ({p 0, w} : Finset E) := hp₁ ▸ self_mem_listPrefix
    simpa [hp.eq_iff] using h
  obtain ⟨i, hi⟩ := (htop _).1 ⟨(mem_topFaces hK).2 ⟨hpK, by
      rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]⟩,
    show ({p 0, p 1} : Finset E) ⊆ Finset.univ.image p by simp [Finset.insert_subset_iff]⟩
  have hii : i ≠ i + 1 := ne_add_one_of_three_le hn i
  obtain ⟨hb0, hoff, hsum, hpt⟩ := bary_spec hpK hxp
  have hout : ∀ j, j ≠ i → j ≠ i + 1 → bary K (c j) x = 0 := fun j hj hj' ↦ hoff _ fun h ↦ by
    rw [hi] at h
    simp [hc.eq_iff, hj, hj', hcvw j] at h
  have h₀ : p 0 ∉ ({c i, c (i + 1)} : Finset E) := by
    simp [(hcvw i).1.symm, (hcvw (i + 1)).1.symm]
  have h₁ : p 1 ∉ ({c i, c (i + 1)} : Finset E) := by
    simp [(hcvw i).2.symm, (hcvw (i + 1)).2.symm]
  rw [hi, sum_four h₀ h₁ hvw (hc.ne hii)] at hsum
  rw [hi, sum_four h₀ h₁ hvw (hc.ne hii)] at hpt
  have hsum4 := (bary_spec hpK hxp).2.2.1
  rw [Finset.sum_image fun _ _ _ _ h ↦ hp h, Fin.sum_univ_four] at hsum4
  have hφsum : ∑ j, bary K (c j) x = bary K (p 2) x + bary K (p 3) x := by
    rw [Fintype.sum_eq_add i (i + 1) hii fun j hj ↦ hout j hj.1 hj.2]
    linarith
  have hnorm : ‖fun j ↦ bary K (c j) (x : E)‖ = bary K (p 2) x := by
    have h32 : bary K (p 3) x ≤ bary K (p 2) x := hb (show (2 : Fin 4) ≤ 3 by decide)
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (hb0 _)).2 fun j ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (hb0 _)]
      by_cases hj : j = i ∨ j = i + 1
      · have : c j ∈ Finset.univ.image p := by rw [hi]; rcases hj with rfl | rfl <;> simp
        obtain ⟨m, -, hm⟩ := Finset.mem_image.1 this
        rw [← hm]
        fin_cases m
        · exact absurd hm.symm (hcvw j).1
        · exact absurd hm.symm (hcvw j).2
        · exact le_rfl
        · exact h32
      · rw [not_or] at hj
        rw [hout j hj.1 hj.2]
        exact hb0 _
    · have : p 2 ∈ ({p 0, p 1, c i, c (i + 1)} : Finset E) :=
        hi ▸ Finset.mem_image_of_mem p (Finset.mem_univ 2)
      simp only [Finset.mem_insert, Finset.mem_singleton, hp.eq_iff, Fin.reduceEq, false_or]
        at this
      rcases this with h | h <;>
        exact h ▸ (le_abs_self _).trans
          (norm_le_pi_norm (fun j ↦ bary K (c j) (x : E)) _)
  obtain ⟨hw₁, -⟩ := faceWeight_of_ordered hK hp hpK hxp hb
  have hwv := hw₁ 0
  have hwe := hw₁ 1
  rw [hp₀] at hwv
  rw [hp₁] at hwe
  simp at hwv hwe
  have hh₁ := (sideHeight_ordered hK hp hpK hxp hb).1
  refine ⟨⟨fun j ↦ hb0 _, i, hout⟩, by simp only [hnorm, hφsum, hh₁]; ring, ?_⟩
  have hrest : 1 - (2 * bary K (p 2) x + (bary K (p 2) x + bary K (p 3) x)) =
      faceWeight hK {p 0} x + faceWeight hK {p 0, p 1} x := by linarith
  have hBw : lowerTubeBase (fun j ↦ bary K (c j) x, faceProgress hK {p 0} {p 0, p 1} x) =
      bary K (p 1) x := by
    simp only [lowerTubeBase, hnorm, hφsum, hrest, faceProgress, share_mul_add (add_pos hx₁' hx₂')]
    linarith
  simp only [lowerTubePoint, hBw]
  have hBv : bary K (p 1) x + (1 - (2 * ‖fun j ↦ bary K (c j) (x : E)‖ +
      ∑ j, bary K (c j) x)) * (1 - faceProgress hK {p 0} {p 0, p 1} x) = bary K (p 0) x := by
    simp only [hnorm, hφsum, hrest, mul_sub, mul_one, faceProgress,
      share_mul_add (add_pos hx₁' hx₂')]
    linarith
  simp only [hBv]
  rw [Fintype.sum_eq_add i (i + 1) hii fun j hj ↦ by rw [hout j hj.1 hj.2, zero_smul]]
  exact hpt

omit [FiniteDimensional ℝ E] in
/-- Below, every cone coordinate of radius less than one and every progress occur. -/
theorem edgeCoordinates_surj {a : Fin n → ℝ} (ha : a ∈ cycleCone n)
    (hlt1 : 2 * ‖a‖ + ∑ i, a i < 1) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ x ∈ faceStar hK {v} ∩ faceStar hK {v, w}, (x : E) = lowerTubePoint v w c (a, r) ∧
      (fun j ↦ bary K (c j) (x : E)) = a ∧ faceProgress hK {v} {v, w} x = r := by
  obtain ⟨ha0, i, hai⟩ := ha
  have hii : i ≠ i + 1 := ne_add_one_of_three_le hn i
  obtain ⟨hq4, -⟩ := (htop {v, w, c i, c (i + 1)}).2 ⟨i, rfl⟩
  obtain ⟨hqK, hqc⟩ := (mem_topFaces hK).1 hq4
  set ρa := 2 * ‖a‖ + ∑ i, a i
  have hρ1 : 0 < (1 - ρa) := by linarith
  set bw := lowerTubeBase (a, r) with hbw
  set bv := (lowerTubeBase (a, r) + (1 - (2 * ‖a‖ + ∑ i, a i)) * (1 - r)) with hbv
  have hmax : ∀ j, a j ≤ ‖a‖ := fun j ↦ (le_abs_self _).trans (norm_le_pi_norm a j)
  have hbw' : ‖a‖ < bw := by
    have := mul_pos hρ1 hr.1
    simp only [hbw, lowerTubeBase]
    linarith
  have hbv' : bw < bv := by
    have := mul_pos hρ1 (show (0 : ℝ) < 1 - r by linarith [hr.2])
    simp only [hbv]
    linarith
  let W : E → ℝ := fun u ↦ if u = v then bv else if u = w then bw
    else ∑ j, if c j = u then a j else 0
  have hWc : ∀ j, W (c j) = a j := fun j ↦ by
    simp [W, (hcvw j).1, (hcvw j).2, hc.eq_iff]
  have hWv : W v = bv := by simp [W]
  have hWw : W w = bw := by simp [W, hvw.symm]
  have h₀ : v ∉ ({w, c i, c (i + 1)} : Finset E) := by
    simp [hvw, (hcvw i).1.symm, (hcvw (i + 1)).1.symm]
  have h₁ : w ∉ ({c i, c (i + 1)} : Finset E) := by
    simp [(hcvw i).2.symm, (hcvw (i + 1)).2.symm]
  have hW0 : ∀ u ∈ ({v, w, c i, c (i + 1)} : Finset E), 0 ≤ W u := fun u hu ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> simp only [hWv, hWw, hWc]
    · linarith [norm_nonneg a]
    · linarith [norm_nonneg a]
    all_goals exact ha0 _
  have hasum : ∑ j, a j = a i + a (i + 1) :=
    Fintype.sum_eq_add i (i + 1) hii fun j hj ↦ hai j hj.1 hj.2
  have hW1 : ∑ u ∈ ({v, w, c i, c (i + 1)} : Finset E), W u = 1 := by
    rw [Finset.sum_insert h₀, Finset.sum_insert h₁, Finset.sum_pair (hc.ne hii), hWv, hWw, hWc,
      hWc, ← hasum]
    simp only [hbv, hbw, lowerTubeBase]
    ring
  set y := ∑ u ∈ ({v, w, c i, c (i + 1)} : Finset E), W u • u with hy
  have hyinv : y = bv • v + bw • w + ∑ j, a j • c j := by
    rw [hy, Finset.sum_insert h₀, Finset.sum_insert h₁, Finset.sum_pair (hc.ne hii), hWv, hWw,
      hWc, hWc, Fintype.sum_eq_add i (i + 1) hii fun j hj ↦ by rw [hai j hj.1 hj.2, zero_smul]]
    abel
  have hyq : y ∈ convexHull ℝ (({v, w, c i, c (i + 1)} : Finset E) : Set E) :=
    Finset.mem_convexHull'.2 ⟨W, hW0, hW1, rfl⟩
  have hbary : ∀ u ∈ ({v, w, c i, c (i + 1)} : Finset E), bary K u y = W u := fun u hu ↦ by
    rw [hy, bary_eq hqK hW0 hW1, if_pos hu]
  have hφy : ∀ j, bary K (c j) y = a j := fun j ↦ by
    rw [hy, bary_eq hqK hW0 hW1]
    split_ifs with hj
    · exact hWc j
    · refine (hai j ?_ ?_).symm <;> rintro rfl <;> simp at hj
  have hbv0 : bary K v y = bv := (hbary v (by simp)).trans hWv
  have hbw0 : bary K w y = bw := (hbary w (by simp)).trans hWw
  have hlt : ∀ u ∈ ({v} : Finset E), ∀ u' ∈ ({v, w, c i, c (i + 1)} : Finset E) \ {v},
      bary K u' y < bary K u y := fun u hu u' hu' ↦ by
    obtain rfl := Finset.mem_singleton.1 hu
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hu'
    rw [hbv0]
    obtain ⟨h | h | h | h, hne⟩ := hu' <;> subst h
    · exact absurd rfl hne
    · rwa [hbw0]
    all_goals rw [hφy]; linarith [hmax i, hmax (i + 1)]
  have hlt' : ∀ u ∈ ({v, w} : Finset E), ∀ u' ∈ ({v, w, c i, c (i + 1)} : Finset E) \ {v, w},
      bary K u' y < bary K u y := fun u hu u' hu' ↦ by
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hu hu'
    obtain ⟨h | h | h | h, hnv, hnw⟩ := hu'
    · exact absurd h hnv
    · exact absurd h hnw
    all_goals rw [h, hφy]; rcases hu with h' | h' <;> rw [h'] <;>
      linarith [hmax i, hmax (i + 1)]
  obtain ⟨p, hp, hpq, hb, hp₀, hp₁⟩ := exists_ordered_of_lt (x := y) (s := {v}) (t := {v, w})
    (i := 0) (j := 1) hqc (by simp) (by simp [Finset.insert_subset_iff]) (by simp)
    (by simp [hvw]) hlt hlt'
  obtain rfl : p 0 = v := by simpa [listPrefix, show Finset.Iic (0 : Fin 4) = {0} by decide]
    using hp₀
  obtain rfl : p 1 = w := by
    have h : p 1 ∈ ({p 0, w} : Finset E) := hp₁ ▸ self_mem_listPrefix
    simpa [hp.eq_iff] using h
  have hp2 : bary K (p 2) y = ‖a‖ := by
    have hmem : ∀ m : Fin 4, 2 ≤ m → p m = c i ∨ p m = c (i + 1) := fun m hm ↦ by
      have := hpq ▸ Finset.mem_image_of_mem p (Finset.mem_univ m)
      simpa [hp.eq_iff, (show m ≠ 0 by omega), (show m ≠ 1 by omega)] using this
    have h32 : bary K (p 3) y ≤ bary K (p 2) y := hb (show (2 : Fin 4) ≤ 3 by decide)
    have hne : p 2 ≠ p 3 := hp.ne (by decide)
    refine le_antisymm ?_ ((pi_norm_le_iff_of_nonneg ?_).2 fun j ↦ ?_)
    · rcases hmem 2 le_rfl with h | h <;> rw [h, hφy] <;> exact hmax _
    · rcases hmem 2 le_rfl with h | h <;> rw [h, hφy] <;> exact ha0 _
    · rw [Real.norm_of_nonneg (ha0 j)]
      by_cases hj : j = i ∨ j = i + 1
      · rcases hmem 2 le_rfl with h | h <;> rcases hmem 3 (by decide) with h' | h' <;>
          rw [h, h'] at h32 hne <;> rw [h] <;> simp only [hφy] at h32 ⊢ <;>
          first | exact absurd rfl hne | (rcases hj with rfl | rfl <;> linarith)
      · rw [not_or] at hj
        rw [hai j hj.1 hj.2]
        rcases hmem 2 le_rfl with h | h <;> rw [h, hφy] <;> exact ha0 _
  obtain ⟨hw₁, -⟩ := faceWeight_of_ordered hK hp (hpq ▸ hqK) (hpq ▸ hyq) hb
  have hwv := hw₁ 0
  have hwe := hw₁ 1
  rw [hp₀] at hwv
  rw [hp₁] at hwe
  simp [hbv0, hbw0, hp2] at hwv hwe
  have hwv' : faceWeight hK {p 0} y = (1 - ρa) * (1 - r) := by
    rw [hwv, hbv]; simp only [hbw]; ring
  have hwe' : faceWeight hK {p 0, p 1} y = (1 - ρa) * r := by
    rw [hwe, hbw]; simp only [lowerTubeBase]; ring
  refine ⟨⟨y, K.convexHull_subset_space hqK hyq⟩, ⟨?_, ?_⟩, hyinv, funext hφy, ?_⟩
  · change 0 < faceWeight hK {p 0} y
    rw [hwv']
    exact mul_pos hρ1 (by linarith [hr.2])
  · change 0 < faceWeight hK {p 0, p 1} y
    rw [hwe']
    exact mul_pos hρ1 hr.1
  · simp only [faceProgress, hwv', hwe', ← mul_add, sub_add_cancel, mul_one]
    exact mul_div_cancel_left₀ r hρ1.ne'

end Edge

/-- The weight of the last vertex from the cone coordinates and the progress above. -/
def upperTubeBase (z : (Fin 3 → ℝ) × ℝ) : ℝ :=
  (1 - ∑ j, z.1 j) * z.2 / 4

/-- The point with given cone coordinates and progress above. -/
def upperTubePoint (d : E) (e : Fin 3 → E) (z : (Fin 3 → ℝ) × ℝ) : E :=
  upperTubeBase z • d + ∑ j, (upperTubeBase z + (1 - ∑ j, z.1 j) * (1 - z.2) / 3 + z.1 j) • e j

/-- The coordinates of three vertices less the least of them. -/
def triangleCoordinates (e : Fin 3 → E) (x : K.space) (j : Fin 3) : ℝ :=
  bary K (e j) x - Finset.univ.inf' Finset.univ_nonempty fun j ↦ bary K (e j) x

section Triangle

variable {d : E} {e : Fin 3 → E} (he : Function.Injective e) (hds : d ∉ Finset.univ.image e)
  (htK : insert d (Finset.univ.image e) ∈ K.faces)
include he hds htK

/-- Above, the coordinates of the triangle less the least are cone coordinates with the height as
radius, and with the progress they give back the point. -/
theorem triangleCoordinates_spec (hpure : ∀ r ∈ K.faces, ∃ q ∈ topFaces hK 3, r ⊆ q)
    {x : K.space} (hx₁ : x ∈ faceStar hK (Finset.univ.image e))
    (hx₂ : x ∈ faceStar hK (insert d (Finset.univ.image e))) :
    triangleCoordinates e x ∈ cycleCone 3 ∧ ∑ j, triangleCoordinates e x j = sideHeight hK 3 x ∧
      upperTubePoint d e (triangleCoordinates e x,
        faceProgress hK (Finset.univ.image e) (insert d (Finset.univ.image e)) x) = x := by
  have hsK := K.down_closed htK (Finset.subset_insert d _) (Finset.univ_nonempty.image e)
  have hc₁ : (Finset.univ.image e).card = 3 := by simp [Finset.card_image_of_injective _ he]
  have hc₂ : (insert d (Finset.univ.image e)).card = 4 := by
    rw [Finset.card_insert_of_notMem hds, hc₁]
  have hx₁' : 0 < faceWeight hK (Finset.univ.image e) x := hx₁
  have hx₂' : 0 < faceWeight hK (insert d (Finset.univ.image e)) x := hx₂
  obtain ⟨p, hp, hpK, hxp, hb, hp₂, hp₃⟩ := exists_ordered_of_pos hK hpure x.2 hsK htK
    (i := 2) (j := 3) hc₁ hc₂ hx₁ hx₂
  have hd3 : p 3 = d := by
    have h : p 3 ∈ insert d (Finset.univ.image e) := hp₃ ▸ self_mem_listPrefix
    rw [← hp₂, Finset.mem_insert, apply_mem_listPrefix hp] at h
    exact h.resolve_right (by decide)
  have hI : Finset.Iic (2 : Fin 4) = {0, 1, 2} := by decide
  have himage : Finset.univ.image e = {p 0, p 1, p 2} := by
    rw [← hp₂, listPrefix, hI]
    simp
  have h012 : p 0 ∉ ({p 1, p 2} : Finset E) ∧ p 1 ≠ p 2 := by simp [hp.eq_iff]
  have hsum3 : ∑ j, bary K (e j) (x : E) = bary K (p 0) x + bary K (p 1) x + bary K (p 2) x := by
    rw [← Finset.sum_image (f := fun u ↦ bary K u (x : E)) fun _ _ _ _ h ↦ he h, himage,
      Finset.sum_insert h012.1, Finset.sum_pair h012.2]
    ring
  have hsum3' : ∑ j, bary K (e j) (x : E) • e j =
      bary K (p 0) x • p 0 + bary K (p 1) x • p 1 + bary K (p 2) x • p 2 := by
    rw [← Finset.sum_image (f := fun u ↦ bary K u (x : E) • u) fun _ _ _ _ h ↦ he h, himage,
      Finset.sum_insert h012.1, Finset.sum_pair h012.2, add_assoc]
  have hmem : ∀ j, ∃ m ≤ (2 : Fin 4), p m = e j := fun j ↦ by
    have := hp₂.symm ▸ Finset.mem_image_of_mem e (Finset.mem_univ j)
    obtain ⟨m, hm, hme⟩ := Finset.mem_image.1 this
    exact ⟨m, Finset.mem_Iic.1 hm, hme⟩
  obtain ⟨j₂, -, hj₂⟩ := Finset.mem_image.1
    (hp₂ ▸ self_mem_listPrefix : p 2 ∈ Finset.univ.image e)
  have hmin : (Finset.univ.inf' Finset.univ_nonempty fun j ↦ bary K (e j) (x : E)) =
      bary K (p 2) x := by
    refine le_antisymm (hj₂ ▸ Finset.inf'_le _ (Finset.mem_univ j₂))
      (Finset.le_inf' _ _ fun j _ ↦ ?_)
    obtain ⟨m, hm, hme⟩ := hmem j
    exact hme ▸ hb hm
  have hφ : ∀ j, triangleCoordinates e x j = bary K (e j) x - bary K (p 2) x := fun j ↦ by
    simp only [triangleCoordinates, hmin]
  have hφsum : ∑ j, triangleCoordinates e x j =
      bary K (p 0) x + bary K (p 1) x - 2 * bary K (p 2) x := by
    simp only [hφ, Finset.sum_sub_distrib, hsum3]
    simp
    ring
  refine ⟨⟨fun j ↦ ?_, j₂ + 1, fun j h h' ↦ ?_⟩,
    hφsum.trans (sideHeight_ordered hK hp hpK hxp hb).2.symm, ?_⟩
  · obtain ⟨m, hm, hme⟩ := hmem j
    rw [hφ, sub_nonneg, ← hme]
    exact hb hm
  · obtain rfl : j = j₂ := (by decide : ∀ j k : Fin 3, j ≠ k + 1 → j ≠ k + 1 + 1 → j = k)
      j j₂ h h'
    rw [hφ, hj₂, sub_self]
  obtain ⟨hb0, -, hsum, hpt⟩ := bary_spec hpK hxp
  rw [Finset.sum_image fun _ _ _ _ h ↦ hp h, Fin.sum_univ_four] at hsum hpt
  obtain ⟨hw₁, -⟩ := faceWeight_of_ordered hK hp hpK hxp hb
  have hws := hw₁ 2
  have hwt := hw₁ 3
  rw [hp₂] at hws
  rw [hp₃] at hwt
  simp at hws hwt
  have hrest : 1 - (bary K (p 0) x + bary K (p 1) x - 2 * bary K (p 2) x) =
      faceWeight hK (Finset.univ.image e) x +
        faceWeight hK (insert d (Finset.univ.image e)) x := by linarith
  have hBd : upperTubeBase (triangleCoordinates e x,
      faceProgress hK (Finset.univ.image e) (insert d (Finset.univ.image e)) x) =
      bary K (p 3) x := by
    simp only [upperTubeBase, hφsum, hrest, faceProgress, share_mul_add (add_pos hx₁' hx₂')]
    linarith
  have hBm : bary K (p 3) x + (1 - ∑ j, triangleCoordinates e x j) *
      (1 - faceProgress hK (Finset.univ.image e) (insert d (Finset.univ.image e)) x) / 3 =
      bary K (p 2) x := by
    simp only [hφsum, hrest, mul_sub, mul_one, faceProgress,
      share_mul_add (add_pos hx₁' hx₂')]
    linarith
  simp only [upperTubePoint, hBd]
  rw [hBm]
  simp only [hφ, add_sub_cancel]
  rw [hsum3', ← hd3, add_comm]
  exact hpt

omit [FiniteDimensional ℝ E] in
/-- Above, every cone coordinate of radius less than one and every progress occur. -/
theorem triangleCoordinates_surj {a : Fin 3 → ℝ} (ha : a ∈ cycleCone 3) (hlt1 : ∑ j, a j < 1)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ x ∈ faceStar hK (Finset.univ.image e) ∩ faceStar hK (insert d (Finset.univ.image e)),
      (x : E) = upperTubePoint d e (a, r) ∧ triangleCoordinates e x = a ∧
        faceProgress hK (Finset.univ.image e) (insert d (Finset.univ.image e)) x = r := by
  obtain ⟨ha0, i, hai⟩ := ha
  have hc₁ : (Finset.univ.image e).card = 3 := by simp [Finset.card_image_of_injective _ he]
  have hc₂ : (insert d (Finset.univ.image e)).card = 4 := by
    rw [Finset.card_insert_of_notMem hds, hc₁]
  have hρ1 : 0 < 1 - ∑ j, a j := by linarith
  set bd := upperTubeBase (a, r) with hbd
  set bm := (upperTubeBase (a, r) + (1 - ∑ j, a j) * (1 - r) / 3) with hbm
  have hbd0 : 0 ≤ bd := by
    simp only [hbd, upperTubeBase]
    exact div_nonneg (mul_nonneg hρ1.le hr.1.le) (by norm_num)
  have hbm' : bd < bm := by
    have := mul_pos hρ1 (show (0 : ℝ) < 1 - r by linarith [hr.2])
    simp only [hbm]
    linarith
  let W : E → ℝ := fun u ↦ if u = d then bd else ∑ j, if e j = u then bm + a j else 0
  have hde : ∀ j, e j ≠ d := fun j h ↦ hds (h ▸ Finset.mem_image_of_mem e (Finset.mem_univ j))
  have hWe : ∀ j, W (e j) = bm + a j := fun j ↦ by simp [W, hde j, he.eq_iff]
  have hW0 : ∀ u ∈ insert d (Finset.univ.image e), 0 ≤ W u := fun u hu ↦ by
    rcases Finset.mem_insert.1 hu with rfl | hu
    · simp [W, hbd0]
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
      rw [hWe]
      linarith [ha0 j]
  have hW1 : ∑ u ∈ insert d (Finset.univ.image e), W u = 1 := by
    rw [Finset.sum_insert hds, Finset.sum_image fun _ _ _ _ h ↦ he h]
    simp only [hWe, Finset.sum_add_distrib]
    simp [W, hbm, hbd, upperTubeBase]
    ring
  set y := ∑ u ∈ insert d (Finset.univ.image e), W u • u with hy
  have hyinv : y = bd • d + ∑ j, (bm + a j) • e j := by
    rw [hy, Finset.sum_insert hds, Finset.sum_image fun _ _ _ _ h ↦ he h]
    simp only [hWe, W, if_true]
  have hyq : y ∈ convexHull ℝ ((insert d (Finset.univ.image e) : Finset E) : Set E) :=
    Finset.mem_convexHull'.2 ⟨W, hW0, hW1, rfl⟩
  have hbe : ∀ j, bary K (e j) y = bm + a j := fun j ↦ by
    rw [hy, bary_eq htK hW0 hW1, if_pos (by simp), hWe]
  have hbd' : bary K d y = bd := by
    rw [hy, bary_eq htK hW0 hW1, if_pos (by simp)]
    simp [W]
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, a j₀ = 0 :=
    ⟨i + 2, hai _ (by fin_cases i <;> decide) (by fin_cases i <;> decide)⟩
  have hmin : (Finset.univ.inf' Finset.univ_nonempty fun j ↦ bary K (e j) y) = bm :=
    le_antisymm ((Finset.inf'_le _ (Finset.mem_univ j₀)).trans (by rw [hbe, hj₀, add_zero]))
      (Finset.le_inf' _ _ fun j _ ↦ by rw [hbe]; linarith [ha0 j])
  obtain ⟨p, hp, hpq, hb, hp₂, hp₃⟩ := exists_ordered_of_lt (x := y)
    (s := Finset.univ.image e) (t := insert d (Finset.univ.image e))
    (q := insert d (Finset.univ.image e)) (i := 2) (j := 3) hc₂
    (Finset.subset_insert _ _) subset_rfl hc₁ hc₂
    (fun u hu u' hu' ↦ by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨hu', hne⟩ := Finset.mem_sdiff.1 hu'
      rw [(Finset.mem_insert.1 hu').resolve_right hne, hbd', hbe]
      linarith [ha0 j])
    (fun u _ u' hu' ↦ absurd (Finset.mem_sdiff.1 hu').1 (Finset.mem_sdiff.1 hu').2)
  have hd3 : p 3 = d := by
    have h : p 3 ∈ insert d (Finset.univ.image e) := hp₃ ▸ self_mem_listPrefix
    rw [← hp₂, Finset.mem_insert, apply_mem_listPrefix hp] at h
    exact h.resolve_right (by decide)
  have hp2 : bary K (p 2) y = bm := by
    refine le_antisymm ?_ ?_
    · obtain ⟨m, hm, hme⟩ := Finset.mem_image.1
        (hp₂.symm ▸ Finset.mem_image_of_mem e (Finset.mem_univ j₀))
      calc bary K (p 2) y ≤ bary K (p m) y := hb (Finset.mem_Iic.1 hm)
        _ = bm := by rw [hme, hbe, hj₀, add_zero]
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.1
        (hp₂ ▸ self_mem_listPrefix : p 2 ∈ Finset.univ.image e)
      rw [← hj, hbe]
      linarith [ha0 j]
  obtain ⟨hw₁, -⟩ := faceWeight_of_ordered hK hp (hpq ▸ htK) (hpq ▸ hyq) hb
  have hws := hw₁ 2
  have hwt := hw₁ 3
  rw [hp₂] at hws
  rw [hp₃] at hwt
  simp [hd3, hp2, hbd'] at hws hwt
  have hws' : faceWeight hK (Finset.univ.image e) y = (1 - ∑ j, a j) * (1 - r) := by
    rw [hws, hbm]; simp only [hbd]; ring
  have hwt' : faceWeight hK (insert d (Finset.univ.image e)) y = (1 - ∑ j, a j) * r := by
    rw [hwt, hbd]; simp only [upperTubeBase]; ring
  refine ⟨⟨y, K.convexHull_subset_space htK hyq⟩, ⟨?_, ?_⟩, hyinv, ?_, ?_⟩
  · change 0 < faceWeight hK (Finset.univ.image e) y
    rw [hws']
    exact mul_pos hρ1 (by linarith [hr.2])
  · change 0 < faceWeight hK (insert d (Finset.univ.image e)) y
    rw [hwt']
    exact mul_pos hρ1 hr.1
  · funext j
    change bary K (e j) y - _ = a j
    rw [hmin, hbe]
    ring
  · simp only [faceProgress, hws', hwt', ← mul_add, sub_add_cancel, mul_one]
    exact mul_div_cancel_left₀ r hρ1.ne'

end Triangle

variable (hM : IsClosedTopologicalManifold 3 K.space)
include hM

omit [DecidableEq E] in
/-- In a closed triangulated three-manifold every face lies in a tetrahedron. -/
theorem exists_topFace_superset_of_closed :
    ∀ r ∈ K.faces, ∃ q ∈ topFaces hK 3, r ⊆ q := by
  classical
  exact fun _ hr ↦ exists_topFace_superset_of_manifold hK hM.isTopologicalManifoldWithBoundary hr

/-- The tube of an edge below: the coordinates of the cycle around it. -/
theorem exists_sideTube_one (hq : q ∈ sideEdges hK 1) :
    ∃ Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) K.space,
      Φ.source = ball 0 1 ×ˢ Ioo 0 1 ∧ Φ.target = faceStar hK q.1 ∩ faceStar hK q.2 ∧
      ∀ p ∈ Φ.source,
        sideHeight hK 1 (Φ p) = ‖p.1‖ ∧ faceProgress hK q.1 q.2 (Φ p) = p.2 := by
  have hpure := exists_topFace_superset_of_closed hK hM
  obtain ⟨hq₁, hq₂, hlt⟩ := (mem_sideEdges hK).1 hq
  obtain ⟨hc₁, hc₂⟩ := card_of_mem_sideEdges hK hq
  obtain ⟨hsK, -⟩ := (mem_sideFaces hK).1 hq₁
  obtain ⟨htK, -⟩ := (mem_sideFaces hK).1 hq₂
  obtain ⟨s, t⟩ := q
  simp only at *
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hc₁
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 (show (t \ {v}).card = 1 by
    rw [Finset.card_sdiff_of_subset hlt.subset, hc₂, hc₁])
  have hvw : v ≠ w := fun h ↦ by
    have := hw ▸ Finset.mem_singleton_self w
    simp [h] at this
  obtain rfl : t = {v, w} := by
    rw [← Finset.union_sdiff_of_subset hlt.subset, hw]; rfl
  obtain ⟨n, hn, _, c, hc, hcvw, htop, -⟩ := exists_edgeCycle hK hM hvw htK
  obtain ⟨x₀, hx₀⟩ := openFace_nonempty (K.nonempty_of_mem_faces hsK)
  refine exists_tube_of_coordinates hK hn (ρ := fun a ↦ 2 * ‖a‖ + ∑ i, a i) (by fun_prop) ?_ ?_
    hq (φ := fun x i ↦ bary K (c i) x) (continuous_pi fun i ↦ continuous_bary hK (c i))
    (inv := lowerTubePoint v w c) (by unfold lowerTubePoint lowerTubeBase; fun_prop)
    ⟨x₀, openFace_subset_space hsK hx₀⟩
    (fun x hx ↦ edgeCoordinates_spec hK hn hvw hc hcvw htop hpure hsK htK hx.1 hx.2)
    (fun a ha ha1 r hr ↦ edgeCoordinates_surj hK hn hvw hc hcvw htop ha ha1 hr)
  · intro r hr a _
    simp only [norm_smul, Real.norm_of_nonneg hr, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring
  · intro a ha hne
    have := norm_pos_iff.2 hne
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ ha.1 i]

/-- The tube of an edge above: the coordinates of its triangle less the least of them. -/
theorem exists_sideTube_three (hq : q ∈ sideEdges hK 3) :
    ∃ Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) K.space,
      Φ.source = ball 0 1 ×ˢ Ioo 0 1 ∧ Φ.target = faceStar hK q.1 ∩ faceStar hK q.2 ∧
      ∀ p ∈ Φ.source,
        sideHeight hK 3 (Φ p) = ‖p.1‖ ∧ faceProgress hK q.1 q.2 (Φ p) = p.2 := by
  have hpure := exists_topFace_superset_of_closed hK hM
  obtain ⟨hq₁, hq₂, hlt⟩ := (mem_sideEdges hK).1 hq
  obtain ⟨hc₁, hc₂⟩ := card_of_mem_sideEdges hK hq
  obtain ⟨hsK, -⟩ := (mem_sideFaces hK).1 hq₁
  obtain ⟨htK, -⟩ := (mem_sideFaces hK).1 hq₂
  obtain ⟨s, t⟩ := q
  simp only at *
  obtain ⟨d, hd⟩ := Finset.card_eq_one.1 (show (t \ s).card = 1 by
    rw [Finset.card_sdiff_of_subset hlt.subset, hc₂, hc₁])
  have hds : d ∉ s := (Finset.mem_sdiff.1 (hd ▸ Finset.mem_singleton_self d)).2
  obtain rfl : t = insert d s := by
    rw [← Finset.union_sdiff_of_subset hlt.subset, hd, Finset.union_comm, ← Finset.insert_eq]
  obtain ⟨e, he, rfl, -⟩ := exists_sorted hc₁ fun _ : E ↦ (0 : ℝ)
  obtain ⟨x₀, hx₀⟩ := openFace_nonempty (K.nonempty_of_mem_faces hsK)
  have hinv : Continuous (upperTubePoint d e) := by unfold upperTubePoint upperTubeBase; fun_prop
  refine exists_tube_of_coordinates (k := 3)
    (q := (Finset.univ.image e, insert d (Finset.univ.image e))) hK (n := 3) (Nat.le_refl 3)
    (ρ := fun a ↦ ∑ j, a j) (by fun_prop) ?_ ?_ hq
    (φ := fun x ↦ triangleCoordinates (K := K) e x) ?_ hinv
    ⟨x₀, openFace_subset_space hsK hx₀⟩
    (fun x hx ↦ triangleCoordinates_spec hK he hds htK hpure hx.1 hx.2)
    (fun a ha ha1 r hr ↦ triangleCoordinates_surj hK he hds htK ha ha1 hr)
  · intro r _ a _
    simp [Finset.mul_sum]
  · intro a ha hne
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    exact Finset.sum_pos' (fun j _ ↦ ha.1 j)
      ⟨j, Finset.mem_univ j, lt_of_le_of_ne' (ha.1 j) hj⟩
  · exact continuous_pi fun j ↦ (continuous_bary hK (e j)).sub
      (Continuous.finset_inf'_apply _ fun j _ ↦ continuous_bary hK (e j))

/-- On either side every edge has a tube. -/
theorem exists_sideTube (hk : k = 1 ∨ k = 3) (hq : q ∈ sideEdges hK k) :
    ∃ Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) K.space,
      Φ.source = ball 0 1 ×ˢ Ioo 0 1 ∧ Φ.target = faceStar hK q.1 ∩ faceStar hK q.2 ∧
      ∀ p ∈ Φ.source,
        sideHeight hK k (Φ p) = ‖p.1‖ ∧ faceProgress hK q.1 q.2 (Φ p) = p.2 := by
  rcases hk with rfl | rfl
  exacts [exists_sideTube_one hK hM hq, exists_sideTube_three hK hM hq]

end Canon
