/-
Straightening a cone of arcs in the unit disc.
-/
import Canon.Lemmas.MarkedSurface.GeneralPosition.Fan
import Canon.Lemmas.Jordan.ArcAccess

/-!
# Straightening a cone of arcs in the unit disc

Finitely many arcs of the closed unit disc from the centre to different points of the unit
circle, which meet one another in the centre only and the circle in their end points only, are
the images of the radii to these points under one homeomorphism of the plane which fixes the
centre and every point off the open disc.

Two of the arcs form a crosscut of the circle through the centre, and so do the two radii.  A
homeomorphism between the two crosscuts which fixes the centre and the ends, together with the
identity of the circle, is a homeomorphism between the boundary curves of the cells of the two
crosscuts; the Schoenflies theorem with a fan (`Jordan.exists_homeomorph_cell_fan`) extends it
over each cell, mapping the radii in this cell to the arcs.  A single arc is first completed by a
second arc from the centre (`Jordan.IsArc.exists_isArc_ball`).

## Main statements

* `MarkedSurface.exists_homeomorph_cone`: the straightening homeomorphism.
-/

open Set Metric

namespace MarkedSurface

/-- A radius of the unit disc lies in the open disc, except for its end point. -/
theorem segment_zero_subset {q : ℂ} (hq : ‖q‖ = 1) : segment ℝ 0 q ⊆ ball 0 1 ∪ {q} := by
  rintro z ⟨u, v, hu, hv, huv, rfl⟩
  rw [smul_zero, zero_add]
  rcases eq_or_lt_of_le (show v ≤ 1 by linarith) with rfl | hlt
  · right
    simp
  · left
    rw [mem_ball_zero_iff, norm_smul, hq, mul_one, Real.norm_of_nonneg hv]
    exact hlt

/-- Two different radii of the unit disc meet in the centre only. -/
theorem segment_zero_inter {q₁ q₂ : ℂ} (h₁ : ‖q₁‖ = 1) (h₂ : ‖q₂‖ = 1) (hne : q₁ ≠ q₂) :
    segment ℝ 0 q₁ ∩ segment ℝ 0 q₂ = {0} := by
  ext z
  constructor
  · rintro ⟨⟨u, v, hu, hv, huv, rfl⟩, ⟨u', v', hu', hv', huv', h⟩⟩
    simp only [smul_zero, zero_add] at h ⊢
    have hvv : v' = v := by
      have hn := congrArg norm h
      rwa [norm_smul, norm_smul, h₁, h₂, mul_one, mul_one, Real.norm_of_nonneg hv',
        Real.norm_of_nonneg hv] at hn
    rw [hvv] at h
    by_cases hv0 : v = 0
    · rw [hv0, zero_smul]
      rfl
    · exact absurd (smul_right_injective ℂ hv0 h).symm hne
  · rintro rfl
    exact ⟨left_mem_segment ℝ 0 q₁, left_mem_segment ℝ 0 q₂⟩

/-- Two arcs from a point `p` which meet in `p` only are mapped onto two arcs from a point `p'`
which meet in `p'` only by one homeomorphism between the unions, end points to end points. -/
theorem exists_map_union {A₁ A₂ B₁ B₂ : Set ℂ} {p x₁ x₂ p' y₁ y₂ : ℂ}
    (hA₁ : Jordan.IsArc A₁ p x₁) (hA₂ : Jordan.IsArc A₂ p x₂) (hA : A₁ ∩ A₂ = {p})
    (hB₁ : Jordan.IsArc B₁ p' y₁) (hB₂ : Jordan.IsArc B₂ p' y₂) (hB : B₁ ∩ B₂ = {p'}) :
    ∃ g : ℂ → ℂ, ContinuousOn g (A₁ ∪ A₂) ∧ InjOn g (A₁ ∪ A₂) ∧ EqOn g (fun _ => p') {p} ∧
      g '' A₁ = B₁ ∧ g '' A₂ = B₂ ∧ g x₁ = y₁ ∧ g x₂ = y₂ := by
  classical
  obtain ⟨g₁, hg₁c, hg₁inj, hg₁img, hg₁p, hg₁x⟩ := hA₁.exists_map hB₁
  obtain ⟨g₂, hg₂c, hg₂inj, hg₂img, hg₂p, hg₂x⟩ := hA₂.exists_map hB₂
  have hE₁ : EqOn (fun z => if z ∈ A₁ then g₁ z else g₂ z) g₁ A₁ := fun z hz => if_pos hz
  have hE₂ : EqOn (fun z => if z ∈ A₁ then g₁ z else g₂ z) g₂ A₂ := by
    intro z hz
    by_cases hz₁ : z ∈ A₁
    · have hzp : z ∈ ({p} : Set ℂ) := hA ▸ (⟨hz₁, hz⟩ : z ∈ A₁ ∩ A₂)
      simp only [if_pos hz₁]
      rw [mem_singleton_iff.1 hzp, hg₁p, hg₂p]
    · simp only [if_neg hz₁]
  have hcross : ∀ x ∈ A₁, ∀ y ∈ A₂, g₁ x = g₂ y → x = y := by
    intro x hx y hy hxy
    have hv : g₁ x ∈ ({p'} : Set ℂ) := hB ▸
      (⟨hg₁img ▸ mem_image_of_mem g₁ hx, hxy ▸ hg₂img ▸ mem_image_of_mem g₂ hy⟩ : g₁ x ∈ B₁ ∩ B₂)
    have hx' : x = p := hg₁inj hx hA₁.left_mem ((mem_singleton_iff.1 hv).trans hg₁p.symm)
    have hy' : y = p :=
      hg₂inj hy hA₂.left_mem ((hxy.symm.trans (mem_singleton_iff.1 hv)).trans hg₂p.symm)
    rw [hx', hy']
  refine ⟨fun z => if z ∈ A₁ then g₁ z else g₂ z,
    (hg₁c.congr hE₁).union_of_isClosed (hg₂c.congr hE₂) hA₁.isClosed hA₂.isClosed, ?_, ?_,
    by rw [hE₁.image_eq, hg₁img], by rw [hE₂.image_eq, hg₂img],
    (hE₁ hA₁.right_mem).trans hg₁x, (hE₂ hA₂.right_mem).trans hg₂x⟩
  · rintro x (hx | hx) y (hy | hy) hxy
    · rw [hE₁ hx, hE₁ hy] at hxy
      exact hg₁inj hx hy hxy
    · rw [hE₁ hx, hE₂ hy] at hxy
      exact hcross x hx y hy hxy
    · rw [hE₂ hx, hE₁ hy] at hxy
      exact (hcross y hy x hx hxy.symm).symm
    · rw [hE₂ hx, hE₂ hy] at hxy
      exact hg₂inj hx hy hxy
  · intro z hz
    rw [mem_singleton_iff.1 hz]
    exact (hE₁ hA₁.left_mem).trans hg₁p

/-- Straightening a cone of at least two arcs: see `MarkedSurface.exists_homeomorph_cone`. -/
theorem exists_homeomorph_cone_of_ne {ι : Type*} [Finite ι] {i₁ i₂ : ι} (h12 : i₁ ≠ i₂)
    (q : ι → ℂ) (hq : ∀ j, ‖q j‖ = 1) (hinj : Function.Injective q) (a : ι → Set ℂ)
    (ha : ∀ j, Jordan.IsArc (a j) 0 (q j)) (hball : ∀ j, a j ⊆ ball 0 1 ∪ {q j})
    (hd : ∀ i j, i ≠ j → a i ∩ a j = {0}) :
    ∃ H : ℂ ≃ₜ ℂ, (∀ z : ℂ, 1 ≤ ‖z‖ → H z = z) ∧ H 0 = 0 ∧
      ∀ j, H '' segment ℝ 0 (q j) = a j := by
  classical
  have := Fintype.ofFinite ι
  have hS : Jordan.IsJordanCurve (sphere (0 : ℂ) 1) := Jordan.isJordanCurve_sphere one_pos
  have hin : Jordan.inside (sphere (0 : ℂ) 1) = ball 0 1 := Jordan.inside_sphere one_pos
  have hqS : ∀ j, q j ∈ sphere (0 : ℂ) 1 := fun j => mem_sphere_zero_iff_norm.2 (hq j)
  have hq0 : ∀ j, (0 : ℂ) ≠ q j := fun j h => by
    have hj := hq j
    rw [← h, norm_zero] at hj
    exact zero_ne_one hj
  have hR : ∀ j, Jordan.IsArc (segment ℝ 0 (q j)) 0 (q j) := fun j =>
    Jordan.isArc_segment (hq0 j)
  have hRball : ∀ j, segment ℝ 0 (q j) ⊆ ball 0 1 ∪ {q j} := fun j => segment_zero_subset (hq j)
  have hRd : ∀ i j, i ≠ j → segment ℝ 0 (q i) ∩ segment ℝ 0 (q j) = {0} := fun i j hij =>
    segment_zero_inter (hq i) (hq j) (hinj.ne hij)
  obtain ⟨J₁, J₂, hJ₁, hJ₂, hun, hint⟩ := hS.exists_arcs (hqS i₁) (hqS i₂) (hinj.ne h12)
  -- two arcs of a cone form a crosscut, and the other arcs run inside the cells of the crosscut
  have hcut : ∀ b : ι → Set ℂ, (∀ j, Jordan.IsArc (b j) 0 (q j)) →
      (∀ j, b j ⊆ ball 0 1 ∪ {q j}) → (∀ i j, i ≠ j → b i ∩ b j = {0}) →
      Jordan.IsCut (sphere (0 : ℂ) 1) J₁ J₂ (b i₁ ∪ b i₂) (q i₁) (q i₂) := by
    intro b hb hbb hbd
    refine ⟨hS, hJ₁, hJ₂, hun, hint, (hb i₁).symm.union (hb i₂) (hbd i₁ i₂ h12), ?_⟩
    rw [hin]
    rintro z (hz | hz)
    · exact (hbb i₁ hz).imp id fun h => Or.inl h
    · exact (hbb i₂ hz).imp id fun h => Or.inr h
  have hside : ∀ b : ι → Set ℂ, (∀ j, Jordan.IsArc (b j) 0 (q j)) →
      (∀ j, b j ⊆ ball 0 1 ∪ {q j}) → (∀ i j, i ≠ j → b i ∩ b j = {0}) → ∀ K₁ K₂ : Set ℂ,
      Jordan.IsCut (sphere (0 : ℂ) 1) K₁ K₂ (b i₁ ∪ b i₂) (q i₁) (q i₂) → ∀ j, j ≠ i₁ → j ≠ i₂ →
      q j ∈ K₁ → b j ⊆ Jordan.inside (K₁ ∪ (b i₁ ∪ b i₂)) ∪ {0, q j} := by
    intro b hb hbb hbd K₁ K₂ hK j hj1 hj2 hjK
    refine hK.subset_inside_left (hb j) ?_ hjK (hinj.ne hj1) (hinj.ne hj2) ?_
    · rw [inter_union_distrib_left, hbd j i₁ hj1, hbd j i₂ hj2, union_self]
    · rw [hin]
      exact fun z hz => (hbb j hz).imp id fun h => Or.inr h
  have hcR := hcut (fun j => segment ℝ 0 (q j)) hR hRball hRd
  have hcA := hcut a ha hball hd
  -- the map between the two crosscuts and the maps between the boundaries of the cells
  obtain ⟨g, hgc, hginj, hg0, hg₁, hg₂, hgq₁, hgq₂⟩ :=
    exists_map_union (hR i₁) (hR i₂) (hRd i₁ i₂ h12) (ha i₁) (ha i₂) (hd i₁ i₂ h12)
  have hg0' : g 0 = 0 := hg0 rfl
  have hgimg : g '' (segment ℝ 0 (q i₁) ∪ segment ℝ 0 (q i₂)) = a i₁ ∪ a i₂ := by
    rw [image_union, hg₁, hg₂]
  obtain ⟨k₁, hk₁c, hk₁inj, hk₁img, hk₁, hk₁L⟩ := hcR.exists_map_left hcA (h₀ := id)
    continuousOn_id (injOn_id _) (image_id _) rfl rfl hgc hginj hgimg hgq₁ hgq₂
  obtain ⟨k₂, hk₂c, hk₂inj, hk₂img, hk₂, hk₂L⟩ := hcR.symm.exists_map_left hcA.symm (h₀ := id)
    continuousOn_id (injOn_id _) (image_id _) rfl rfl hgc hginj hgimg hgq₁ hgq₂
  -- one of the two cells, with the radii that end on its arc of the circle
  have key : ∀ (K₁ K₂ : Set ℂ) (k : ℂ → ℂ),
      Jordan.IsCut (sphere (0 : ℂ) 1) K₁ K₂ (segment ℝ 0 (q i₁) ∪ segment ℝ 0 (q i₂)) (q i₁)
        (q i₂) → Jordan.IsCut (sphere (0 : ℂ) 1) K₁ K₂ (a i₁ ∪ a i₂) (q i₁) (q i₂) →
      ContinuousOn k (K₁ ∪ (segment ℝ 0 (q i₁) ∪ segment ℝ 0 (q i₂))) →
      InjOn k (K₁ ∪ (segment ℝ 0 (q i₁) ∪ segment ℝ 0 (q i₂))) →
      k '' (K₁ ∪ (segment ℝ 0 (q i₁) ∪ segment ℝ 0 (q i₂))) = K₁ ∪ (a i₁ ∪ a i₂) →
      EqOn k id K₁ → k 0 = 0 →
      ∃ H : ℂ → ℂ,
        ContinuousOn H (Jordan.cell (K₁ ∪ (segment ℝ 0 (q i₁) ∪ segment ℝ 0 (q i₂)))) ∧
        InjOn H (Jordan.cell (K₁ ∪ (segment ℝ 0 (q i₁) ∪ segment ℝ 0 (q i₂)))) ∧
        H '' Jordan.cell (K₁ ∪ (segment ℝ 0 (q i₁) ∪ segment ℝ 0 (q i₂))) =
          Jordan.cell (K₁ ∪ (a i₁ ∪ a i₂)) ∧
        EqOn H k (K₁ ∪ (segment ℝ 0 (q i₁) ∪ segment ℝ 0 (q i₂))) ∧
        ∀ j, j ≠ i₁ → j ≠ i₂ → q j ∈ K₁ →
          segment ℝ 0 (q j) ⊆ Jordan.cell (K₁ ∪ (segment ℝ 0 (q i₁) ∪ segment ℝ 0 (q i₂))) ∧
            H '' segment ℝ 0 (q j) = a j := by
    intro K₁ K₂ k hKR hKA hkc hkinj hkimg hk hk0
    have hmem : ∀ j ∈ Finset.univ.filter (fun j => j ≠ i₁ ∧ j ≠ i₂ ∧ q j ∈ K₁),
        j ≠ i₁ ∧ j ≠ i₂ ∧ q j ∈ K₁ := fun j hj => (Finset.mem_filter.1 hj).2
    have h0 : (0 : ℂ) ∈ K₁ ∪ (segment ℝ 0 (q i₁) ∪ segment ℝ 0 (q i₂)) :=
      Or.inr (Or.inl (hR i₁).left_mem)
    obtain ⟨H, hHc, hHinj, hHimg, hHeq, hHa⟩ := Jordan.exists_homeomorph_cell_fan
      (Finset.univ.filter (fun j => j ≠ i₁ ∧ j ≠ i₂ ∧ q j ∈ K₁)) hKR.isJordanCurve_left
      hKA.isJordanCurve_left hkc hkinj hkimg h0 q (fun j => segment ℝ 0 (q j)) a
      (fun j hj => Or.inl (hmem j hj).2.2) (fun j _ => hR j)
      (fun j hj => hside _ hR hRball hRd K₁ K₂ hKR j (hmem j hj).1 (hmem j hj).2.1 (hmem j hj).2.2)
      (fun i _ j _ hij => hRd i j hij)
      (fun j hj => by rw [hk0, hk (hmem j hj).2.2]; exact ha j)
      (fun j hj => by
        rw [hk0, hk (hmem j hj).2.2]
        exact hside a ha hball hd K₁ K₂ hKA j (hmem j hj).1 (hmem j hj).2.1 (hmem j hj).2.2)
      (fun i _ j _ hij => by rw [hk0]; exact hd i j hij)
    refine ⟨H, hHc, hHinj, hHimg, hHeq, fun j hj1 hj2 hjK => ⟨fun z hz => ?_, hHa j ?_⟩⟩
    · rcases hside _ hR hRball hRd K₁ K₂ hKR j hj1 hj2 hjK hz with hz | hz | hz
      · exact Or.inl hz
      · exact Or.inr (hz ▸ h0)
      · exact Or.inr (Or.inl (hz ▸ hjK))
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ j, hj1, hj2, hjK⟩
  obtain ⟨H₁, hH₁c, hH₁inj, hH₁img, hH₁eq, hH₁a⟩ := key J₁ J₂ k₁ hcR hcA hk₁c hk₁inj hk₁img hk₁
    ((hk₁L (Or.inl (hR i₁).left_mem)).trans hg0')
  obtain ⟨H₂, hH₂c, hH₂inj, hH₂img, hH₂eq, hH₂a⟩ := key J₂ J₁ k₂ hcR.symm hcA.symm hk₂c hk₂inj
    hk₂img hk₂ ((hk₂L (Or.inl (hR i₁).left_mem)).trans hg0')
  -- gluing along the crosscut and extending by the identity
  have hH₁g : EqOn H₁ g (segment ℝ 0 (q i₁) ∪ segment ℝ 0 (q i₂)) := fun z hz =>
    (hH₁eq (Or.inr hz)).trans (hk₁L hz)
  have hL : EqOn H₁ H₂ (segment ℝ 0 (q i₁) ∪ segment ℝ 0 (q i₂)) := fun z hz =>
    (hH₁g hz).trans ((hH₂eq (Or.inr hz)).trans (hk₂L hz)).symm
  have hLimg : H₁ '' (segment ℝ 0 (q i₁) ∪ segment ℝ 0 (q i₂)) = a i₁ ∪ a i₂ := by
    rw [hH₁g.image_eq, hgimg]
  obtain ⟨H, hHc, hHinj, hHimg, hE₁, hE₂⟩ :=
    hcR.exists_glue hcA hH₁c hH₁inj hH₁img hH₂c hH₂inj hH₂img hL hLimg
  have hHg : EqOn H g (segment ℝ 0 (q i₁) ∪ segment ℝ 0 (q i₂)) := fun z hz =>
    (hE₁ (Or.inr (Or.inr hz))).trans (hH₁g hz)
  have hfix : ∀ z ∈ sphere (0 : ℂ) 1, H z = z := by
    intro z hz
    rw [← hun] at hz
    rcases hz with hz | hz
    · exact (hE₁ (Or.inr (Or.inl hz))).trans ((hH₁eq (Or.inl hz)).trans (hk₁ hz))
    · exact (hE₂ (Or.inr (Or.inl hz))).trans ((hH₂eq (Or.inl hz)).trans (hk₂ hz))
  obtain ⟨G, hG, hGout⟩ := hS.exists_homeomorph_of_cell hHc hHinj hHimg hfix
  have hRcell : ∀ j, segment ℝ 0 (q j) ⊆ Jordan.cell (sphere (0 : ℂ) 1) := fun j z hz => by
    rcases hRball j hz with h | h
    · exact Or.inl (hin ▸ h)
    · exact Or.inr (h ▸ hqS j)
  refine ⟨G, fun z hz => hGout z ?_, ?_, fun j => ?_⟩
  · rw [hin, mem_ball_zero_iff]
    exact not_lt.2 hz
  · rw [hG (hRcell i₁ (hR i₁).left_mem), hHg (Or.inl (hR i₁).left_mem)]
    exact hg0'
  · rw [(hG.mono (hRcell j)).image_eq]
    by_cases hj1 : j = i₁
    · rw [hj1, ← hg₁]
      exact image_congr fun z hz => hHg (Or.inl hz)
    by_cases hj2 : j = i₂
    · rw [hj2, ← hg₂]
      exact image_congr fun z hz => hHg (Or.inr hz)
    have hqj : q j ∈ J₁ ∪ J₂ := hun ▸ hqS j
    rcases hqj with hqj | hqj
    · rw [← (hH₁a j hj1 hj2 hqj).2]
      exact image_congr fun z hz => hE₁ ((hH₁a j hj1 hj2 hqj).1 hz)
    · rw [← (hH₂a j hj1 hj2 hqj).2]
      exact image_congr fun z hz => hE₂ ((hH₂a j hj1 hj2 hqj).1 hz)

/-- **Straightening a cone of arcs.**  Finitely many arcs of the closed unit disc from the centre
to different points of the circle, which meet one another in the centre only and the circle in
their end points only, are the images of the radii to these points under one homeomorphism of the
plane which fixes the centre and every point off the open disc. -/
theorem exists_homeomorph_cone {ι : Type*} [Finite ι] (q : ι → ℂ) (hq : ∀ j, ‖q j‖ = 1)
    (hinj : Function.Injective q) (a : ι → Set ℂ) (ha : ∀ j, Jordan.IsArc (a j) 0 (q j))
    (hball : ∀ j, a j ⊆ Metric.ball 0 1 ∪ {q j}) (hd : ∀ i j, i ≠ j → a i ∩ a j = {0}) :
    ∃ H : ℂ ≃ₜ ℂ, (∀ z : ℂ, 1 ≤ ‖z‖ → H z = z) ∧ H 0 = 0 ∧
      ∀ j, H '' segment ℝ 0 (q j) = a j := by
  by_cases h2 : ∃ i₁ i₂ : ι, i₁ ≠ i₂
  · obtain ⟨i₁, i₂, h12⟩ := h2
    exact exists_homeomorph_cone_of_ne h12 q hq hinj a ha hball hd
  have hsub : ∀ i j : ι, i = j := fun i j => by_contra fun h => h2 ⟨i, j, h⟩
  rcases isEmpty_or_nonempty ι with he | ⟨⟨i⟩⟩
  · exact ⟨Homeomorph.refl ℂ, fun _ _ => rfl, rfl, fun j => isEmptyElim j⟩
  -- a single arc: add a second arc to the opposite point of the circle
  have hqi : q i ≠ 0 := fun h => by
    have hi := hq i
    rw [h, norm_zero] at hi
    exact zero_ne_one hi
  have hne : -q i ≠ q i := fun h => hqi (by linear_combination (-1 / 2 : ℂ) * h)
  obtain ⟨b, hb, hbball, hab⟩ :=
    (ha i).exists_isArc_ball (hball i) (q' := -q i) (by rw [norm_neg, hq i]) hne
  obtain ⟨H, hH1, hH0, hH⟩ := exists_homeomorph_cone_of_ne (ι := Bool) (i₁ := true) (i₂ := false)
    (by decide) (fun c => cond c (q i) (-q i))
    (by rintro (_ | _) <;> simp [hq i])
    (by rintro (_ | _) (_ | _) h <;> first | rfl | exact absurd h hne | exact absurd h.symm hne)
    (fun c => cond c (a i) b)
    (by rintro (_ | _) <;> [exact hb; exact ha i])
    (by rintro (_ | _) <;> [exact hbball; exact hball i])
    (by
      rintro (_ | _) (_ | _) h
      · exact absurd rfl h
      · rw [inter_comm]; exact hab
      · exact hab
      · exact absurd rfl h)
  exact ⟨H, hH1, hH0, fun j => by rw [hsub j i]; exact hH true⟩

end MarkedSurface
