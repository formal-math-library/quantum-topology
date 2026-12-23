/-
Disjoint spanning arcs cut an annulus into rectangles.
-/
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Jordan.Ladder
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.UnitInterval

/-!
# Spanning arcs of an annulus

At least two disjoint arcs across `S¹ × [0, 1]` are carried by a homeomorphism to segments over
points of the circle: two of them cut the annulus, drawn in the plane, into two cells, and in
each cell the others become vertical by the Schoenflies theorem with crosscuts.  Hence the arcs
cut the annulus into rectangles, one after the other round the circle.

## Main results

* `Surface.exists_rectangles_of_spanning_arcs`: the rectangles between consecutive arcs.
-/

open Set Metric Topology Jordan
open scoped unitInterval Real

noncomputable section

namespace Surface

/-- A closed cell with four sides is carried to the square with the first three sides going to
left, bottom and right, and given disjoint crosscuts from the bottom to the top going upright. -/
private theorem exists_map_cell_upright {ι : Type*} (S : Finset ι) {b l r t : ℝ → ℂ}
    (hb : ContinuousOn b (Icc 0 1)) (hl : ContinuousOn l (Icc 0 1))
    (hr : ContinuousOn r (Icc 0 1)) (ht : ContinuousOn t (Icc 0 1))
    (hbi : InjOn b (Icc 0 1)) (hli : InjOn l (Icc 0 1)) (hri : InjOn r (Icc 0 1))
    (hti : InjOn t (Icc 0 1)) (h00 : b 0 = l 0) (h10 : b 1 = r 0) (h01 : t 0 = l 1)
    (h11 : t 1 = r 1) (hbt : Disjoint (b '' Icc 0 1) (t '' Icc 0 1))
    (hlr : Disjoint (l '' Icc 0 1) (r '' Icc 0 1))
    (hbl : b '' Icc 0 1 ∩ l '' Icc 0 1 = {b 0}) (hbr : b '' Icc 0 1 ∩ r '' Icc 0 1 = {b 1})
    (htl : t '' Icc 0 1 ∩ l '' Icc 0 1 = {t 0}) (htr : t '' Icc 0 1 ∩ r '' Icc 0 1 = {t 1})
    {Γ : Set ℂ} (hΓ : Γ = b '' Icc 0 1 ∪ l '' Icc 0 1 ∪ r '' Icc 0 1 ∪ t '' Icc 0 1)
    (c : ι → ℝ → ℂ) (hc : ∀ i ∈ S, ContinuousOn (c i) (Icc 0 1) ∧ InjOn (c i) (Icc 0 1))
    (hc0 : ∀ i ∈ S, c i 0 ∈ b '' Icc 0 1 \ {b 0, b 1})
    (hc1 : ∀ i ∈ S, c i 1 ∈ t '' Icc 0 1 \ {t 0, t 1})
    (hcin : ∀ i ∈ S, ∀ u ∈ Ioo (0 : ℝ) 1, c i u ∈ inside Γ)
    (hcd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (c i '' Icc 0 1) (c j '' Icc 0 1)) :
    ∃ H : ℂ → ℂ, ContinuousOn H (cell Γ) ∧ InjOn H (cell Γ) ∧ H '' cell Γ = unitSquare ∧
      (∀ x ∈ Icc (0 : ℝ) 1, H (b x) = ⟨x, 0⟩) ∧ (∀ y ∈ Icc (0 : ℝ) 1, H (l y) = ⟨0, y⟩) ∧
      (∀ y ∈ Icc (0 : ℝ) 1, H (r y) = ⟨1, y⟩) ∧
      H '' (t '' Icc 0 1) = {w | w ∈ unitSquare ∧ w.im = 1} ∧
      ∀ i ∈ S, ∀ u ∈ Icc (0 : ℝ) 1, (H (c i u)).re = (H (c i 0)).re := by
  obtain ⟨H₀, hc₀, hi₀, him₀, hb₀, hl₀, hr₀, ht₀⟩ := exists_map_unitSquare hb hl hr ht hbi hli hri
    hti h00 h10 h01 h11 hbt hlr hbl hbr htl htr hΓ
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set B := b '' Icc 0 1 with hB
  set Lf := l '' Icc 0 1 with hLf
  set Rg := r '' Icc 0 1 with hRg
  set T := t '' Icc 0 1 with hT
  have hBa : IsArc B (b 0) (b 1) := ⟨b, hb, hbi, rfl, rfl, rfl⟩
  have hLa : IsArc Lf (l 0) (l 1) := ⟨l, hl, hli, rfl, rfl, rfl⟩
  have hRa : IsArc Rg (r 0) (r 1) := ⟨r, hr, hri, rfl, rfl, rfl⟩
  have hTa : IsArc T (t 0) (t 1) := ⟨t, ht, hti, rfl, rfl, rfl⟩
  have hLB : IsArc (Lf ∪ B) (l 1) (b 1) := hLa.symm.union (h00 ▸ hBa) (by rw [inter_comm, hbl, h00])
  have hPa : IsArc (Lf ∪ B ∪ Rg) (t 0) (t 1) := by
    rw [h01, h11]
    exact hLB.union (h10.symm ▸ hRa) (by
      rw [union_inter_distrib_right, hbr, hlr.inter_eq, empty_union])
  have hPT : (Lf ∪ B ∪ Rg) ∩ T = {t 0, t 1} := by
    rw [union_inter_distrib_right, union_inter_distrib_right, inter_comm Lf T, htl,
      hbt.inter_eq, inter_comm Rg T, htr, union_empty, singleton_union]
  have hPΓ : Lf ∪ B ∪ Rg ∪ T = Γ := by
    rw [hΓ, union_comm Lf B]
  have hcellΓ : Γ ⊆ cell Γ := subset_cell Γ
  have hPc : Lf ∪ B ∪ Rg ⊆ cell Γ := (subset_union_left.trans hPΓ.subset).trans hcellΓ
  have hTc : T ⊆ cell Γ := (subset_union_right.trans hPΓ.subset).trans hcellΓ
  have hfr : H₀ '' (Lf ∪ B ∪ Rg) ∪ H₀ '' T = frontier unitSquare := by
    rw [frontier_unitSquare]
    ext w
    constructor
    · rintro (⟨_, (⟨y, hy, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨y, hy, rfl⟩, rfl⟩ | ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
      · rw [hl₀ y hy]; exact ⟨⟨le_rfl, zero_le_one, hy.1, hy.2⟩, Or.inr (Or.inl rfl)⟩
      · rw [hb₀ x hx]; exact ⟨⟨hx.1, hx.2, le_rfl, zero_le_one⟩, Or.inl rfl⟩
      · rw [hr₀ y hy]; exact ⟨⟨zero_le_one, le_rfl, hy.1, hy.2⟩, Or.inr (Or.inr (Or.inl rfl))⟩
      · rw [ht₀ x hx]; exact ⟨⟨hx.1, hx.2, zero_le_one, le_rfl⟩, Or.inr (Or.inr (Or.inr rfl))⟩
    · rintro ⟨⟨hx0, hx1, hy0, hy1⟩, h⟩
      obtain ⟨x, y⟩ := w
      rcases h with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨_, Or.inl (Or.inr ⟨x, ⟨hx0, hx1⟩, rfl⟩), hb₀ x ⟨hx0, hx1⟩⟩
      · exact Or.inl ⟨_, Or.inl (Or.inl ⟨y, ⟨hy0, hy1⟩, rfl⟩), hl₀ y ⟨hy0, hy1⟩⟩
      · exact Or.inl ⟨_, Or.inr ⟨y, ⟨hy0, hy1⟩, rfl⟩, hr₀ y ⟨hy0, hy1⟩⟩
      · exact Or.inr ⟨_, ⟨x, ⟨hx0, hx1⟩, rfl⟩, ht₀ x ⟨hx0, hx1⟩⟩
  choose! s hs hcs using fun i (hi : i ∈ S) => (hc0 i hi).1
  have hs01 : ∀ i ∈ S, s i ∈ Ioo (0 : ℝ) 1 := fun i hi =>
    ⟨(hs i hi).1.lt_of_ne fun h => (hc0 i hi).2 (Or.inl (by rw [← hcs i hi, ← h])),
      (hs i hi).2.lt_of_ne fun h => (hc0 i hi).2 (Or.inr (by rw [← hcs i hi, h]; rfl))⟩
  have hx0 : ∀ i ∈ S, H₀ (c i 0) = ⟨s i, 0⟩ := fun i hi => by rw [← hcs i hi, hb₀ _ (hs i hi)]
  obtain ⟨H, hHc, hHi, hHim, hHP, hHT, hHL⟩ := exists_homeomorph_cell_of_crosscuts_of_arc S
    hPa hTa hPT (hPa.image (hc₀.mono hPc) (hi₀.mono hPc)) (hTa.image (hc₀.mono hTc) (hi₀.mono hTc))
    (by rw [← hi₀.image_inter hPc hTc, hPT, image_pair]) (hc₀.mono hPc) (hi₀.mono hPc) rfl rfl rfl
    (fun i => c i '' Icc 0 1) (fun i => (fun u : ℝ => (⟨s i, u⟩ : ℂ)) '' Icc 0 1)
    (fun i => c i 0) (fun i => c i 1) (fun i => (⟨s i, 1⟩ : ℂ))
    (fun i hi => ⟨c i, (hc i hi).1, (hc i hi).2, rfl, rfl, rfl⟩)
    (fun i hi => by
      rintro _ ⟨u, hu, rfl⟩
      rcases hu.1.eq_or_lt with rfl | hu0
      · exact Or.inr (Or.inl rfl)
      rcases hu.2.eq_or_lt with rfl | hu1
      · exact Or.inr (Or.inr rfl)
      exact Or.inl (hPΓ.symm ▸ hcin i hi u ⟨hu0, hu1⟩))
    (fun i hi => by
      refine ⟨Or.inl (Or.inr (hc0 i hi).1), ?_⟩
      rintro (h | h)
      · exact disjoint_left.1 hbt (hc0 i hi).1 (h ▸ mem_image_of_mem t h0)
      · exact disjoint_left.1 hbt (hc0 i hi).1 (h ▸ mem_image_of_mem t h1))
    hc1 hcd
    (fun i hi => ⟨fun u => ⟨s i, u⟩,
      (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
        ).continuousOn,
      fun u _ v _ h => congrArg Complex.im h, rfl, (hx0 i hi).symm, rfl⟩)
    (fun i hi => by
      rintro _ ⟨u, hu, rfl⟩
      rw [hfr, inside_frontier_unitSquare, interior_unitSquare]
      rcases hu.1.eq_or_lt with rfl | hu0
      · exact Or.inr (Or.inl (hx0 i hi).symm)
      rcases hu.2.eq_or_lt with rfl | hu1
      · exact Or.inr (Or.inr rfl)
      exact Or.inl ⟨(hs01 i hi).1, (hs01 i hi).2, hu0, hu1⟩)
    (fun i hi => by
      refine ⟨⟨t (s i), mem_image_of_mem t (hs i hi), ht₀ _ (hs i hi)⟩, ?_⟩
      rw [ht₀ 0 h0, ht₀ 1 h1]
      rintro (h | h)
      · exact (hs01 i hi).1.ne' (congrArg Complex.re h)
      · exact (hs01 i hi).2.ne (congrArg Complex.re h))
    (fun i hi j hj hij => by
      rw [disjoint_left]
      rintro _ ⟨u, -, rfl⟩ ⟨v, -, h⟩
      refine disjoint_left.1 (hcd i hi j hj hij) (mem_image_of_mem _ h0) ⟨0, h0, ?_⟩
      rw [← hcs i hi, ← hcs j hj, show s j = s i from congrArg Complex.re h])
  rw [hPΓ] at hHc hHi hHim
  rw [hfr] at hHim
  simp only [cell, inside_union_frontier_unitSquare] at hHim
  refine ⟨H, hHc, hHi, hHim, fun x hx => ?_, fun y hy => ?_, fun y hy => ?_, ?_, ?_⟩
  · rw [hHP (Or.inl (Or.inr (mem_image_of_mem b hx))), hb₀ x hx]
  · rw [hHP (Or.inl (Or.inl (mem_image_of_mem l hy))), hl₀ y hy]
  · rw [hHP (Or.inr (mem_image_of_mem r hy)), hr₀ y hy]
  · rw [hHT]
    ext w
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [ht₀ x hx]
      exact ⟨⟨hx.1, hx.2, zero_le_one, le_rfl⟩, rfl⟩
    · rintro ⟨⟨hx0', hx1, -, -⟩, hw⟩
      exact ⟨_, mem_image_of_mem t ⟨hx0', hx1⟩,
        (ht₀ _ ⟨hx0', hx1⟩).trans (Complex.ext rfl hw.symm)⟩
  · intro i hi u hu
    have key : ∀ v ∈ Icc (0 : ℝ) 1, (H (c i v)).re = s i := fun v hv => by
      obtain ⟨w, -, hw⟩ :=
        (hHL i hi).subset (mem_image_of_mem H (mem_image_of_mem (c i) hv))
      rw [← hw]
    rw [key u hu, key 0 h0]

/-- The annulus `1 ≤ |z| ≤ 2` of the plane as the image of `S¹ × [0, 1]`. -/
private def drawn (p : Circle × I) : ℂ :=
  ((1 + (p.2 : ℝ) : ℝ) : ℂ) * p.1

private theorem norm_drawn (p : Circle × I) : ‖drawn p‖ = 1 + (p.2 : ℝ) :=
  norm_ofReal_mul_circle (by linarith [p.2.2.1]) p.1

private theorem continuous_drawn : Continuous drawn :=
  (Complex.continuous_ofReal.comp
    (continuous_const.add (continuous_subtype_val.comp continuous_snd))).mul
      (continuous_subtype_val.comp continuous_fst)

private theorem injective_drawn : Function.Injective drawn := fun p q h => by
  have hn : (p.2 : ℝ) = q.2 := by
    have := congrArg norm h
    rw [norm_drawn, norm_drawn] at this
    linarith
  refine Prod.ext (Circle.coe_injective (mul_left_cancel₀
    (Complex.ofReal_ne_zero.2 (show (1 + (p.2 : ℝ)) ≠ 0 by linarith [p.2.2.1])) ?_)) (Subtype.ext hn)
  simpa [drawn, hn] using h

private theorem exists_drawn_eq {z : ℂ} (h1 : 1 ≤ ‖z‖) (h2 : ‖z‖ ≤ 2) : ∃ p, drawn p = z := by
  obtain ⟨ζ, hζ⟩ := (range_ofReal_mul_circle (by linarith : 0 < ‖z‖)).symm.subset
    (mem_sphere_zero_iff_norm.2 rfl : z ∈ sphere (0 : ℂ) ‖z‖)
  exact ⟨(ζ, ⟨‖z‖ - 1, by linarith, by linarith⟩), by simpa [drawn] using hζ⟩

/-- Disjoint spanning arcs are made vertical by a homeomorphism of the annulus. -/
private theorem exists_homeomorph_upright {n : ℕ} (hn : 2 ≤ n) (α : Fin n → C(I, Circle × I))
    (hinj : ∀ i, Function.Injective (α i)) (hbot : ∀ i u, (α i u).2 = 0 ↔ u = 0)
    (htop : ∀ i u, (α i u).2 = 1 ↔ u = 1)
    (hd : Pairwise fun i j => Disjoint (range (α i)) (range (α j))) :
    ∃ Ψ : Circle × I ≃ₜ Circle × I, (∀ p, (Ψ p).2 = 0 ↔ p.2 = 0) ∧
      (∀ p, (Ψ p).2 = 1 ↔ p.2 = 1) ∧ ∀ i u, (Ψ (α i u)).1 = (Ψ (α i 0)).1 := by
  classical
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  let c : Fin n → ℝ → ℂ := fun i u => drawn (α i (projIcc 0 1 zero_le_one u))
  have hcv : ∀ i (u : I), c i u = drawn (α i u) := fun i u => by simp [c, projIcc_val]
  have hcc : ∀ i, Continuous (c i) := fun i =>
    continuous_drawn.comp ((α i).continuous.comp continuous_projIcc)
  have hci : ∀ i, InjOn (c i) (Icc 0 1) := fun i u hu v hv h => by
    rw [hcv i ⟨u, hu⟩, hcv i ⟨v, hv⟩] at h
    exact congrArg Subtype.val (hinj i (injective_drawn h))
  have hcd : ∀ i j, i ≠ j → Disjoint (c i '' Icc 0 1) (c j '' Icc 0 1) := fun i j hij => by
    rw [disjoint_left]
    rintro _ ⟨u, -, rfl⟩ ⟨v, -, h⟩
    exact disjoint_left.1 (hd hij) (mem_range_self _) ⟨_, injective_drawn h⟩
  have hn0 : ∀ i, ‖c i 0‖ = 1 := fun i => by
    rw [show c i 0 = drawn (α i 0) from hcv i 0, norm_drawn, (hbot i 0).2 rfl]
    simp
  have hn1 : ∀ i, ‖c i 1‖ = 2 := fun i => by
    rw [show c i 1 = drawn (α i 1) from hcv i 1, norm_drawn, (htop i 1).2 rfl]
    norm_num
  have hn01 : ∀ i, ∀ u ∈ Ioo (0 : ℝ) 1, 1 < ‖c i u‖ ∧ ‖c i u‖ < 2 := fun i u hu => by
    rw [hcv i ⟨u, Ioo_subset_Icc_self hu⟩, norm_drawn]
    have h0' : (α i ⟨u, Ioo_subset_Icc_self hu⟩).2 ≠ 0 :=
      fun h => hu.1.ne' (congrArg Subtype.val ((hbot i _).1 h))
    have h1' : (α i ⟨u, Ioo_subset_Icc_self hu⟩).2 ≠ 1 :=
      fun h => hu.2.ne (congrArg Subtype.val ((htop i _).1 h))
    have a : (0 : ℝ) < ((α i ⟨u, Ioo_subset_Icc_self hu⟩).2 : ℝ) :=
      unitInterval.pos_iff_ne_zero.2 h0'
    have b : ((α i ⟨u, Ioo_subset_Icc_self hu⟩).2 : ℝ) < 1 :=
      unitInterval.lt_one_iff_ne_one.2 h1'
    exact ⟨by linarith, by linarith⟩
  have hrange : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, 1 ≤ ‖c i u‖ ∧ ‖c i u‖ ≤ 2 := fun i u hu => by
    rw [hcv i ⟨u, hu⟩, norm_drawn]
    constructor <;> linarith [(α i ⟨u, hu⟩).2.2.1, (α i ⟨u, hu⟩).2.2.2]
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
  set L₁ := c i₀ '' Icc 0 1
  set L₂ := c i₁ '' Icc 0 1
  have hL : ∀ i, IsArc (c i '' Icc 0 1) (c i 0) (c i 1) := fun i =>
    ⟨c i, (hcc i).continuousOn, hci i, rfl, rfl, rfl⟩
  have hp : ∀ i, c i 0 ∈ sphere (0 : ℂ) 1 := fun i => mem_sphere_zero_iff_norm.2 (hn0 i)
  obtain ⟨A, B, hA, hB, hAB, hABi⟩ := (isJordanCurve_sphere one_pos).exists_arcs (hp i₀) (hp i₁)
    fun h => disjoint_left.1 (hcd i₀ i₁ hne) (hL i₀).left_mem (h ▸ (hL i₁).left_mem)
  have hside : ∀ i, c i '' Icc 0 1 ⊆
      inside (sphere (0 : ℂ) 2) ∩ outside (A ∪ B) ∪ {c i 0, c i 1} := by
    rintro i _ ⟨u, hu, rfl⟩
    rcases hu.1.eq_or_lt with rfl | hu0
    · exact Or.inr (Or.inl rfl)
    rcases hu.2.eq_or_lt with rfl | hu1
    · exact Or.inr (Or.inr rfl)
    obtain ⟨g1, g2⟩ := hn01 i u ⟨hu0, hu1⟩
    refine Or.inl ⟨?_, ?_⟩
    · rw [inside_sphere two_pos]
      exact mem_ball_zero_iff.2 g2
    · rw [hAB]
      refine compl_ball_subset_outside (isCompact_sphere 0 1) (b := ‖c i u‖) (fun z hz => ?_)
        (fun h => lt_irrefl _ (mem_ball_zero_iff.1 h))
      rw [mem_sphere_zero_iff_norm] at hz
      rw [mem_ball_zero_iff, hz]
      exact g1
  obtain ⟨A', B', hA', hB', hAB', -, hΓA, hΓB, hreg, hinter⟩ :=
    exists_annulus_decomposition (isJordanCurve_sphere two_pos) hA hB hABi
      (by
        rw [hAB, inside_sphere two_pos]
        exact fun z hz => by
          rw [mem_sphere_zero_iff_norm] at hz
          rw [mem_ball_zero_iff, hz]
          norm_num)
      (mem_sphere_zero_iff_norm.2 (hn1 i₀)) (mem_sphere_zero_iff_norm.2 (hn1 i₁))
      (hL i₀) (hL i₁) (hcd i₀ i₁ hne) (hside i₀) (hside i₁)
  set DA := inside (A' ∪ (L₁ ∪ A ∪ L₂)) ∪ (A' ∪ (L₁ ∪ A ∪ L₂))
  set DB := inside (L₁ ∪ B' ∪ L₂ ∪ B) ∪ (L₁ ∪ B' ∪ L₂ ∪ B)
  have hmem : ∀ z, z ∈ DA ∪ DB ↔ 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 := fun z => by
    rw [← hreg, hAB, inside_sphere one_pos, inside_sphere two_pos, ball_union_sphere]
    simp [and_comm]
  have hDAc : IsClosed DA := hΓA.isCompact_cell.isClosed
  have hDBc : IsClosed DB := hΓB.isCompact_cell.isClosed
  have hnA : ∀ z ∈ A ∪ B, ‖z‖ = 1 := fun z hz => mem_sphere_zero_iff_norm.1 (hAB.subset hz)
  have hnA' : ∀ z ∈ A' ∪ B', ‖z‖ = 2 := fun z hz => mem_sphere_zero_iff_norm.1 (hAB'.subset hz)
  have hend : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, (‖c i u‖ = 1 → u = 0) ∧ (‖c i u‖ = 2 → u = 1) :=
    fun i u hu => ⟨fun h => by
      by_contra hu0
      rcases hu.2.eq_or_lt with rfl | hu1
      · rw [hn1] at h
        norm_num at h
      · exact (hn01 i u ⟨hu.1.lt_of_ne (Ne.symm hu0), hu1⟩).1.ne' h,
    fun h => by
      by_contra hu1
      rcases hu.1.eq_or_lt with rfl | hu0
      · rw [hn0] at h
        norm_num at h
      · exact (hn01 i u ⟨hu0, hu.2.lt_of_ne hu1⟩).2.ne h⟩
  -- every other arc lies in one of the two cells
  have hcase : ∀ i, i ≠ i₀ → i ≠ i₁ → c i '' Icc 0 1 ⊆ DA ∨ c i '' Icc 0 1 ⊆ DB := by
    intro i h₀ h₁
    refine isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_Icc.image _ (hcc i).continuousOn) DA DB hDAc hDBc ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact (hmem _).2 (hrange i u hu)
    · rw [hinter]
      exact ((hcd i i₀ h₀).union_right (hcd i i₁ h₁)).inter_eq
  -- the map of one cell
  have key : ∀ β τ : ℝ → ℂ, ContinuousOn β (Icc 0 1) → InjOn β (Icc 0 1) →
      ContinuousOn τ (Icc 0 1) → InjOn τ (Icc 0 1) → β 0 = c i₀ 0 → β 1 = c i₁ 0 →
      τ 0 = c i₀ 1 → τ 1 = c i₁ 1 → β '' Icc 0 1 ⊆ A ∪ B → τ '' Icc 0 1 ⊆ A' ∪ B' →
      ∀ Γ : Set ℂ, Γ = β '' Icc 0 1 ∪ L₁ ∪ L₂ ∪ τ '' Icc 0 1 →
      (∀ z ∈ cell Γ, z ∈ A ∪ B → z ∈ L₁ ∪ L₂ ∪ β '' Icc 0 1) →
      (∀ z ∈ cell Γ, z ∈ A' ∪ B' → z ∈ L₁ ∪ L₂ ∪ τ '' Icc 0 1) →
      ∃ H : ℂ → ℂ, ContinuousOn H (cell Γ) ∧ InjOn H (cell Γ) ∧ H '' cell Γ = unitSquare ∧
        (∀ x ∈ Icc (0 : ℝ) 1, H (β x) = ⟨x, 0⟩) ∧
        (∀ y ∈ Icc (0 : ℝ) 1, H (c i₀ y) = ⟨0, y⟩) ∧
        (∀ y ∈ Icc (0 : ℝ) 1, H (c i₁ y) = ⟨1, y⟩) ∧
        H '' (τ '' Icc 0 1) = {w | w ∈ unitSquare ∧ w.im = 1} ∧
        ∀ i, c i '' Icc 0 1 ⊆ cell Γ → ∀ u ∈ Icc (0 : ℝ) 1,
          (H (c i u)).re = (H (c i 0)).re := by
    intro β τ hβc hβi hτc hτi e00 e10 e01 e11 hβs hτs Γ hΓ hβD hτD
    have hβτ : Disjoint (β '' Icc 0 1) (τ '' Icc 0 1) := disjoint_left.2 fun z hz hz' => by
      linarith [hnA z (hβs hz), hnA' z (hτs hz')]
    have hlow : ∀ i x, c i 0 = β x → x ∈ Icc (0 : ℝ) 1 →
        β '' Icc 0 1 ∩ c i '' Icc 0 1 = {β x} := by
      intro i x e hx
      refine Subset.antisymm ?_ (singleton_subset_iff.2
        ⟨mem_image_of_mem β hx, 0, h0, e⟩)
      rintro _ ⟨hz, u, hu, rfl⟩
      rw [mem_singleton_iff, ← e, (hend i u hu).1 (hnA _ (hβs hz))]
    have hhigh : ∀ i x, c i 1 = τ x → x ∈ Icc (0 : ℝ) 1 →
        τ '' Icc 0 1 ∩ c i '' Icc 0 1 = {τ x} := by
      intro i x e hx
      refine Subset.antisymm ?_ (singleton_subset_iff.2
        ⟨mem_image_of_mem τ hx, 1, h1, e⟩)
      rintro _ ⟨hz, u, hu, rfl⟩
      rw [mem_singleton_iff, ← e, (hend i u hu).2 (hnA' _ (hτs hz))]
    let S : Finset (Fin n) :=
      Finset.univ.filter fun i => i ≠ i₀ ∧ i ≠ i₁ ∧ c i '' Icc 0 1 ⊆ cell Γ
    have hS : ∀ i ∈ S, i ≠ i₀ ∧ i ≠ i₁ ∧ c i '' Icc 0 1 ⊆ cell Γ := fun i hi =>
      (Finset.mem_filter.1 hi).2
    have hoff : ∀ i ∈ S, ∀ z ∈ c i '' Icc 0 1, z ∉ L₁ ∪ L₂ := fun i hi z hz h =>
      h.elim (disjoint_left.1 (hcd i i₀ (hS i hi).1) hz)
        (disjoint_left.1 (hcd i i₁ (hS i hi).2.1) hz)
    obtain ⟨H, hc', hi', him, hb', hl', hr', ht', hup⟩ := exists_map_cell_upright S (b := β)
      (l := c i₀) (r := c i₁) (t := τ) hβc (hcc i₀).continuousOn (hcc i₁).continuousOn hτc hβi
      (hci i₀) (hci i₁) hτi e00 e10 e01 e11 hβτ (hcd i₀ i₁ hne) (hlow i₀ 0 e00.symm h0)
      (hlow i₁ 1 e10.symm h1) (hhigh i₀ 0 e01.symm h0) (hhigh i₁ 1 e11.symm h1) hΓ c
      (fun i _ => ⟨(hcc i).continuousOn, hci i⟩)
      (fun i hi => by
        have hz : c i 0 ∈ c i '' Icc 0 1 := mem_image_of_mem _ h0
        refine ⟨(hβD _ ((hS i hi).2.2 hz) (hAB.symm.subset (hp i))).resolve_left (hoff i hi _ hz),
          ?_⟩
        rintro (h | h)
        · exact hoff i hi _ hz (Or.inl (h ▸ e00 ▸ (hL i₀).left_mem))
        · exact hoff i hi _ hz (Or.inr (h ▸ e10 ▸ (hL i₁).left_mem)))
      (fun i hi => by
        have hz : c i 1 ∈ c i '' Icc 0 1 := mem_image_of_mem _ h1
        refine ⟨(hτD _ ((hS i hi).2.2 hz) (hAB'.symm.subset
          (mem_sphere_zero_iff_norm.2 (hn1 i)))).resolve_left (hoff i hi _ hz), ?_⟩
        rintro (h | h)
        · exact hoff i hi _ hz (Or.inl (h ▸ e01 ▸ (hL i₀).right_mem))
        · exact hoff i hi _ hz (Or.inr (h ▸ e11 ▸ (hL i₁).right_mem)))
      (fun i hi u hu => by
        have hz : c i u ∈ c i '' Icc 0 1 := mem_image_of_mem _ (Ioo_subset_Icc_self hu)
        obtain ⟨g1, g2⟩ := hn01 i u hu
        refine ((hS i hi).2.2 hz).resolve_right fun h => ?_
        rw [hΓ] at h
        rcases h with ((h | h) | h) | h
        · exact g1.ne' (hnA _ (hβs h))
        · exact hoff i hi _ hz (Or.inl h)
        · exact hoff i hi _ hz (Or.inr h)
        · exact g2.ne (hnA' _ (hτs h)))
      fun i _ j _ hij => hcd i j hij
    refine ⟨H, hc', hi', him, hb', hl', hr', ht', fun i hi u hu => ?_⟩
    by_cases h₀ : i = i₀
    · subst h₀
      rw [hl' u hu, hl' 0 h0]
    by_cases h₁ : i = i₁
    · subst h₁
      rw [hr' u hu, hr' 0 h0]
    exact hup i (Finset.mem_filter.2 ⟨Finset.mem_univ i, h₀, h₁, hi⟩) u hu
  obtain ⟨a, hac, hai, haim, ha0, ha1⟩ := hA
  obtain ⟨b, hbc, hbi, hbim, hb0, hb1⟩ := hB
  obtain ⟨a', hac', hai', haim', ha0', ha1'⟩ := hA'
  obtain ⟨b', hbc', hbi', hbim', hb0', hb1'⟩ := hB'
  have hBin : B ⊆ DB := fun z hz => Or.inr (Or.inr hz)
  have hAin : A ⊆ DA := fun z hz => Or.inr (Or.inr (Or.inl (Or.inr hz)))
  have hB'in : B' ⊆ DB := fun z hz => Or.inr (Or.inl (Or.inl (Or.inr hz)))
  have hA'in : A' ⊆ DA := fun z hz => Or.inr (Or.inl hz)
  have hLL : ∀ z, z ∈ DA → z ∈ DB → z ∈ L₁ ∪ L₂ := fun z h h' => hinter.subset ⟨h, h'⟩
  obtain ⟨HA, cA, iA, imA, bA, lA, rA, tA, uA⟩ := key a a' hac hai hac' hai' ha0 ha1 ha0' ha1'
    (haim ▸ subset_union_left) (haim' ▸ subset_union_left) (A' ∪ (L₁ ∪ A ∪ L₂))
    (by rw [haim, haim', union_comm A' (L₁ ∪ A ∪ L₂), union_comm L₁ A])
    (fun z hz h => h.elim (fun h => Or.inr (haim.symm ▸ h)) fun h => Or.inl (hLL z hz (hBin h)))
    (fun z hz h => h.elim (fun h => Or.inr (haim'.symm ▸ h)) fun h => Or.inl (hLL z hz (hB'in h)))
  obtain ⟨HB, cB, iB, imB, bB, lB, rB, tB, uB⟩ := key b b' hbc hbi hbc' hbi' hb0 hb1 hb0' hb1'
    (hbim ▸ subset_union_right) (hbim' ▸ subset_union_right) (L₁ ∪ B' ∪ L₂ ∪ B)
    (by
      rw [hbim, hbim']
      ext z
      simp only [mem_union]
      tauto)
    (fun z hz h => h.elim (fun h => Or.inl (hLL z (hAin h) hz)) fun h => Or.inr (hbim.symm ▸ h))
    (fun z hz h => h.elim (fun h => Or.inl (hLL z (hA'in h) hz))
      fun h => Or.inr (hbim'.symm ▸ h))
  simp only [cell] at cA iA imA cB iB imB uA uB
  change ContinuousOn HA DA at cA
  change InjOn HA DA at iA
  change HA '' DA = unitSquare at imA
  change ContinuousOn HB DB at cB
  change InjOn HB DB at iB
  change HB '' DB = unitSquare at imB
  have hQA : ∀ z ∈ DA, HA z ∈ unitSquare := fun z hz => imA.subset (mem_image_of_mem HA hz)
  have hQB : ∀ z ∈ DB, HB z ∈ unitSquare := fun z hz => imB.subset (mem_image_of_mem HB hz)
  have hsep : ∀ x x' : ℝ, x ∈ Icc (0 : ℝ) 1 → x' ∈ Icc (0 : ℝ) 1 →
      Circle.exp (π * x) = Circle.exp (-(π * x')) → x = 0 ∧ x' = 0 ∨ x = 1 ∧ x' = 1 := by
    intro x x' hx hx' h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have e : x + x' = 2 * m := by
      refine mul_left_cancel₀ Real.pi_ne_zero ?_
      linear_combination hm
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by linarith [hx.1, hx'.1]
    have hm1 : (m : ℝ) ≤ 1 := by linarith [hx.2, hx'.2]
    obtain rfl | rfl : m = 0 ∨ m = 1 := by
      have a : (0 : ℤ) ≤ m := by exact_mod_cast hm0
      have b : m ≤ (1 : ℤ) := by exact_mod_cast hm1
      omega
    · left; push_cast at e; exact ⟨by linarith [hx.1, hx'.1], by linarith [hx.1, hx'.1]⟩
    · right; push_cast at e; exact ⟨by linarith [hx.2, hx'.2], by linarith [hx.2, hx'.2]⟩
  have hexp : Circle.exp (π * 1) = Circle.exp (-(π * 1)) :=
    Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩
  have hinjexp : ∀ (ε : ℝ), ε = 1 ∨ ε = -1 → ∀ x x' : ℝ, x ∈ Icc (0 : ℝ) 1 → x' ∈ Icc (0 : ℝ) 1 →
      Circle.exp (ε * (π * x)) = Circle.exp (ε * (π * x')) → x = x' := by
    intro ε hε x x' hx hx' h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have e : ε * (x - x') = 2 * m := by
      refine mul_left_cancel₀ Real.pi_ne_zero ?_
      linear_combination hm
    have hlo : (-1 : ℝ) < m := by rcases hε with rfl | rfl <;> linarith [hx.1, hx.2, hx'.1, hx'.2]
    have hhi : (m : ℝ) < 1 := by rcases hε with rfl | rfl <;> linarith [hx.1, hx.2, hx'.1, hx'.2]
    obtain rfl : m = 0 := by
      have a : (-1 : ℤ) < m := by exact_mod_cast hlo
      have b : m < (1 : ℤ) := by exact_mod_cast hhi
      omega
    rcases hε with rfl | rfl <;> (push_cast at e; linarith)
  let fA : ℂ → Circle × ℝ := fun z => (Circle.exp (π * (HA z).re), (HA z).im)
  let fB : ℂ → Circle × ℝ := fun z => (Circle.exp (-(π * (HB z).re)), (HB z).im)
  have hfA : ContinuousOn fA DA := ((Circle.exp.continuous.comp (continuous_const.mul
    Complex.continuous_re)).prodMk Complex.continuous_im).comp_continuousOn cA
  have hfB : ContinuousOn fB DB := ((Circle.exp.continuous.comp (continuous_const.mul
    Complex.continuous_re).neg).prodMk Complex.continuous_im).comp_continuousOn cB
  have hiA : InjOn fA DA := fun z hz w hw h => iA hz hw (Complex.ext
    (hinjexp 1 (Or.inl rfl) _ _ ⟨(hQA z hz).1, (hQA z hz).2.1⟩ ⟨(hQA w hw).1, (hQA w hw).2.1⟩
      (by simpa using congrArg Prod.fst h)) (congrArg Prod.snd h :))
  have hiB : InjOn fB DB := fun z hz w hw h => iB hz hw (Complex.ext
    (hinjexp (-1) (Or.inr rfl) _ _ ⟨(hQB z hz).1, (hQB z hz).2.1⟩ ⟨(hQB w hw).1, (hQB w hw).2.1⟩
      (by rw [neg_one_mul, neg_one_mul]; exact congrArg Prod.fst h)) (congrArg Prod.snd h :))
  obtain ⟨k, hkc, hki, hkA, hkB⟩ := exists_glue_of_isClosed hDAc hDBc hfA hfB hiA hiB
    (by
      rw [hinter]
      rintro _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · simp [fA, fB, lA u hu, lB u hu]
      · exact Prod.ext (by simpa [fA, fB, rA u hu, rB u hu] using hexp)
          (by simp [fA, fB, rA u hu, rB u hu]))
    (by
      rintro _ ⟨⟨z, hz, rfl⟩, w, hw, h⟩
      obtain ⟨q0, q1, q2, q3⟩ := hQA z hz
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
      rcases hsep _ _ ⟨q0, q1⟩ ⟨(hQB w hw).1, (hQB w hw).2.1⟩ e1.symm with ⟨e, -⟩ | ⟨e, -⟩
      · refine ⟨z, hinter.symm.subset (Or.inl ⟨(HA z).im, ⟨q2, q3⟩, ?_⟩), rfl⟩
        exact iA (Or.inr (Or.inr (Or.inl (Or.inl ⟨_, ⟨q2, q3⟩, rfl⟩)))) hz
          (by rw [lA _ ⟨q2, q3⟩]; exact Complex.ext e.symm rfl)
      · refine ⟨z, hinter.symm.subset (Or.inr ⟨(HA z).im, ⟨q2, q3⟩, ?_⟩), rfl⟩
        exact iA (Or.inr (Or.inr (Or.inr ⟨_, ⟨q2, q3⟩, rfl⟩))) hz
          (by rw [rA _ ⟨q2, q3⟩]; exact Complex.ext e.symm rfl))
  have hd' : ∀ p, drawn p ∈ DA ∪ DB := fun p => (hmem _).2 (by
    rw [norm_drawn]
    constructor <;> linarith [p.2.2.1, p.2.2.2])
  have hk2 : ∀ p, (k (drawn p)).2 ∈ Icc (0 : ℝ) 1 := fun p => by
    rcases hd' p with h | h
    · rw [hkA h]; exact ⟨(hQA _ h).2.2.1, (hQA _ h).2.2.2⟩
    · rw [hkB h]; exact ⟨(hQB _ h).2.2.1, (hQB _ h).2.2.2⟩
  let g : Circle × I → Circle × I := fun p => ((k (drawn p)).1, ⟨(k (drawn p)).2, hk2 p⟩)
  have hgc : Continuous g := by
    have h : Continuous fun p => k (drawn p) := hkc.comp_continuous continuous_drawn hd'
    exact h.fst.prodMk (h.snd.subtype_mk _)
  have hgi : Function.Injective g := fun p q h => injective_drawn (hki (hd' p) (hd' q)
    (Prod.ext (congrArg Prod.fst h :) (congrArg (fun x => (x.2 : ℝ)) h :)))
  -- every point is hit, the lower circle by the lower circle and the upper one by the upper one
  have hhit : ∀ q : Circle × I, ∃ p, g p = q ∧ (q.2 = 0 → p.2 = 0) ∧ (q.2 = 1 → p.2 = 1) := by
    rintro ⟨ζ, h⟩
    have harg := Complex.arg_mem_Ioc (ζ : ℂ)
    have fin : ∀ z, z ∈ DA ∪ DB → k z = (ζ, (h : ℝ)) →
        (h = 0 → ‖z‖ = 1) → (h = 1 → ‖z‖ = 2) →
        ∃ p, g p = (ζ, h) ∧ (h = 0 → p.2 = 0) ∧ (h = 1 → p.2 = 1) := by
      intro z hz hkz hz0 hz1
      obtain ⟨p, rfl⟩ := exists_drawn_eq ((hmem z).1 hz).1 ((hmem z).1 hz).2
      rw [norm_drawn] at hz0 hz1
      refine ⟨p, Prod.ext (by simp [g, hkz]) (Subtype.ext (by simp [g, hkz])), fun e => ?_,
        fun e => ?_⟩
      · exact Subtype.ext (show (p.2 : ℝ) = 0 by linarith [hz0 e])
      · exact Subtype.ext (show (p.2 : ℝ) = 1 by linarith [hz1 e])
    rcases le_or_gt 0 (Complex.arg (ζ : ℂ)) with ha | ha
    · set x := Complex.arg (ζ : ℂ) / π
      have hx : x ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ha Real.pi_pos.le, (div_le_one Real.pi_pos).2 harg.2⟩
      have hexpx : Circle.exp (π * x) = ζ := by
        rw [mul_div_cancel₀ _ Real.pi_ne_zero, Circle.exp_arg]
      obtain ⟨z, hz, hzx, hz0, hz1⟩ : ∃ z ∈ DA, HA z = ⟨x, h⟩ ∧ (h = 0 → ‖z‖ = 1) ∧
          (h = 1 → ‖z‖ = 2) := by
        by_cases e0 : h = 0
        · exact ⟨a x, hAin (haim ▸ mem_image_of_mem a hx), by rw [bA x hx, e0]; rfl,
            fun _ => hnA _ (Or.inl (haim ▸ mem_image_of_mem a hx)),
            fun e => absurd (e0.symm.trans e) zero_ne_one⟩
        by_cases e1 : h = 1
        · obtain ⟨z, hz, hzx⟩ := tA.symm.subset
            (show (⟨x, 1⟩ : ℂ) ∈ {w | w ∈ unitSquare ∧ w.im = 1} from
              ⟨⟨hx.1, hx.2, zero_le_one, le_rfl⟩, rfl⟩)
          rw [haim'] at hz
          exact ⟨z, hA'in hz, by rw [hzx, e1]; rfl, fun e => absurd e e0,
            fun _ => hnA' z (Or.inl hz)⟩
        obtain ⟨z, hz, hzx⟩ := imA.symm.subset
          (show (⟨x, h⟩ : ℂ) ∈ unitSquare from ⟨hx.1, hx.2, h.2.1, h.2.2⟩)
        exact ⟨z, hz, hzx, fun e => absurd e e0, fun e => absurd e e1⟩
      exact fin z (Or.inl hz) (by rw [hkA hz]; simp [fA, hzx, hexpx]) hz0 hz1
    · set x := -Complex.arg (ζ : ℂ) / π
      have hx : x ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) Real.pi_pos.le, (div_le_one Real.pi_pos).2 (by linarith [harg.1])⟩
      have hexpx : Circle.exp (-(π * x)) = ζ := by
        rw [mul_div_cancel₀ _ Real.pi_ne_zero, neg_neg, Circle.exp_arg]
      obtain ⟨z, hz, hzx, hz0, hz1⟩ : ∃ z ∈ DB, HB z = ⟨x, h⟩ ∧ (h = 0 → ‖z‖ = 1) ∧
          (h = 1 → ‖z‖ = 2) := by
        by_cases e0 : h = 0
        · exact ⟨b x, hBin (hbim ▸ mem_image_of_mem b hx), by rw [bB x hx, e0]; rfl,
            fun _ => hnA _ (Or.inr (hbim ▸ mem_image_of_mem b hx)),
            fun e => absurd (e0.symm.trans e) zero_ne_one⟩
        by_cases e1 : h = 1
        · obtain ⟨z, hz, hzx⟩ := tB.symm.subset
            (show (⟨x, 1⟩ : ℂ) ∈ {w | w ∈ unitSquare ∧ w.im = 1} from
              ⟨⟨hx.1, hx.2, zero_le_one, le_rfl⟩, rfl⟩)
          rw [hbim'] at hz
          exact ⟨z, hB'in hz, by rw [hzx, e1]; rfl, fun e => absurd e e0,
            fun _ => hnA' z (Or.inr hz)⟩
        obtain ⟨z, hz, hzx⟩ := imB.symm.subset
          (show (⟨x, h⟩ : ℂ) ∈ unitSquare from ⟨hx.1, hx.2, h.2.1, h.2.2⟩)
        exact ⟨z, hz, hzx, fun e => absurd e e0, fun e => absurd e e1⟩
      exact fin z (Or.inr hz) (by rw [hkB hz]; simp only [fB, hzx]; rw [hexpx]) hz0 hz1
  let Ψ : Circle × I ≃ₜ Circle × I := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective g ⟨hgi, fun q => (hhit q).imp fun p h => h.1⟩) hgc
  have hlev : ∀ p, (g p).2 = 0 ↔ p.2 = 0 := fun p => by
    refine ⟨fun h => ?_, fun h => Subtype.ext ?_⟩
    · obtain ⟨p', e, h', -⟩ := hhit (g p)
      exact hgi e ▸ h' h
    · show (k (drawn p)).2 = 0
      have hz : drawn p ∈ A ∪ B := hAB.symm.subset (mem_sphere_zero_iff_norm.2 (by
        rw [norm_drawn, h]; simp))
      rcases hz with hz | hz
      · rw [hkA (hAin hz)]
        obtain ⟨x, hx, e⟩ := haim.symm.subset hz
        simp [fA, ← e, bA x hx]
      · rw [hkB (hBin hz)]
        obtain ⟨x, hx, e⟩ := hbim.symm.subset hz
        simp [fB, ← e, bB x hx]
  have hlev' : ∀ p, (g p).2 = 1 ↔ p.2 = 1 := fun p => by
    refine ⟨fun h => ?_, fun h => Subtype.ext ?_⟩
    · obtain ⟨p', e, -, h'⟩ := hhit (g p)
      exact hgi e ▸ h' h
    · show (k (drawn p)).2 = 1
      have hz : drawn p ∈ A' ∪ B' := hAB'.symm.subset (mem_sphere_zero_iff_norm.2 (by
        rw [norm_drawn, h]; norm_num))
      rcases hz with hz | hz
      · rw [hkA (hA'in hz)]
        exact (tA.subset ⟨_, haim'.symm.subset hz, rfl⟩).2
      · rw [hkB (hB'in hz)]
        exact (tB.subset ⟨_, hbim'.symm.subset hz, rfl⟩).2
  refine ⟨Ψ, hlev, hlev', fun i u => ?_⟩
  show (k (drawn (α i u))).1 = (k (drawn (α i 0))).1
  rw [← hcv i u, ← hcv i 0, Icc.coe_zero]
  have hi : c i '' Icc 0 1 ⊆ DA ∨ c i '' Icc 0 1 ⊆ DB := by
    by_cases h₀ : i = i₀
    · exact Or.inl (h₀ ▸ fun z hz => Or.inr (Or.inr (Or.inl (Or.inl hz))))
    by_cases h₁ : i = i₁
    · exact Or.inl (h₁ ▸ fun z hz => Or.inr (Or.inr (Or.inr hz)))
    exact hcase i h₀ h₁
  rcases hi with hi | hi
  · rw [hkA (hi (mem_image_of_mem _ u.2)), hkA (hi (mem_image_of_mem _ h0))]
    exact congrArg (fun r => Circle.exp (π * r)) (uA i hi u u.2)
  · rw [hkB (hi (mem_image_of_mem _ u.2)), hkB (hi (mem_image_of_mem _ h0))]
    exact congrArg (fun r => Circle.exp (-(π * r))) (uB i hi u u.2)

/-- **Disjoint spanning arcs cut an annulus into rectangles.**  At least two disjoint arcs which
run from the lower circle to the upper one can be put in an order `ord` so that each two which
follow each other are the vertical sides of a rectangle, and the rectangles fill the annulus,
meeting each other and the arcs on vertical sides only. -/
theorem exists_rectangles_of_spanning_arcs {n : ℕ} (hn : 2 ≤ n) (α : Fin n → C(I, Circle × I))
    (hinj : ∀ i, Function.Injective (α i)) (hbot : ∀ i u, (α i u).2 = 0 ↔ u = 0)
    (htop : ∀ i u, (α i u).2 = 1 ↔ u = 1)
    (hd : Pairwise fun i j => Disjoint (range (α i)) (range (α j))) :
    ∃ (ord : Fin n ≃ Fin n) (R : Fin n → C(I × I, Circle × I)),
      (∀ k, IsEmbedding (R k) ∧
        (∀ u, R k (0, u) = α (ord k) u ∧ R k (1, u) = α (ord (finRotate n k)) u) ∧
        (∀ p, (R k p).2 = 0 ↔ p.2 = 0) ∧ (∀ p, (R k p).2 = 1 ↔ p.2 = 1) ∧
        ∀ p j, R k p ∈ range (α j) → p.1 = 0 ∨ p.1 = 1) ∧
      (⋃ k, range (R k)) = univ ∧
      ∀ k l p p', R k p = R l p' →
        (k = l ∧ p = p') ∨ ((p.1 = 0 ∨ p.1 = 1) ∧ (p'.1 = 0 ∨ p'.1 = 1)) := by
  classical
  obtain ⟨Ψ, hΨ0, hΨ1, hΨv⟩ := exists_homeomorph_upright hn α hinj hbot htop hd
  let θ : Fin n → ℝ := fun i =>
    toIcoMod Real.two_pi_pos 0 (Complex.arg ((Ψ (α i 0)).1 : ℂ))
  have hθe : ∀ i, Circle.exp (θ i) = (Ψ (α i 0)).1 := fun i => by
    conv_rhs => rw [← Circle.exp_arg (Ψ (α i 0)).1]
    rw [Circle.exp_eq_exp]
    exact ⟨-toIcoDiv Real.two_pi_pos 0 (Complex.arg ((Ψ (α i 0)).1 : ℂ)), by
      simp only [θ, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]; push_cast; ring⟩
  have hθr : ∀ i, θ i ∈ Ico 0 (2 * π) := fun i => by
    simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg ((Ψ (α i 0)).1 : ℂ))
  have hθi : Function.Injective θ := fun i j h => by
    by_contra hij
    refine disjoint_left.1 (hd hij) (mem_range_self (0 : I)) ⟨0, Ψ.injective (Prod.ext ?_ ?_)⟩
    · rw [← hθe, ← hθe, h]
    · rw [(hΨ0 _).2 ((hbot j 0).2 rfl), (hΨ0 _).2 ((hbot i 0).2 rfl)]
  let ord : Fin n ≃ Fin n := Tuple.sort θ
  let a : Fin n → ℝ := fun k => θ (ord k)
  have ha : StrictMono a :=
    (Tuple.monotone_sort θ).strictMono_of_injective (hθi.comp ord.injective)
  let k₀ : Fin n := ⟨0, by omega⟩
  let b : Fin n → ℝ := fun k =>
    if h : (k : ℕ) + 1 < n then a ⟨k + 1, h⟩ else a k₀ + 2 * π
  have hk₀ : ∀ k, a k₀ ≤ a k := fun k => ha.monotone (Fin.le_def.2 (Nat.zero_le _))
  have hlt2 : ∀ k, a k < a k₀ + 2 * π := fun k => by
    show θ (ord k) < θ (ord k₀) + 2 * π
    linarith [(hθr (ord k)).2, (hθr (ord k₀)).1]
  have hab : ∀ k, a k < b k := fun k => by
    simp only [b]
    split_ifs with h
    · exact ha (Fin.lt_def.2 (Nat.lt_succ_self _))
    · exact hlt2 k
  have hb2 : ∀ k, b k ≤ a k₀ + 2 * π := fun k => by
    simp only [b]
    split_ifs with h
    · exact (hlt2 _).le
    · exact le_rfl
  have hbe : ∀ k, Circle.exp (b k) = Circle.exp (a (finRotate n k)) := fun k => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [finRotate_apply]
    simp only [b]
    split_ifs with h
    · congr 2
      exact Fin.ext (by rw [Fin.val_add_one_of_lt (Fin.lt_def.2 (by simp; omega))])
    · have e : k = Fin.last m := Fin.ext (by simp; omega)
      rw [e, Fin.last_add_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
      rfl
  have hgap : ∀ k i, a k < a i → b k ≤ a i := fun k i h => by
    have h' : (k : ℕ) < i := Fin.lt_def.1 (ha.lt_iff_lt.1 h)
    have h2 : (k : ℕ) + 1 < n := lt_of_le_of_lt h' i.2
    simp only [b, dif_pos h2]
    exact ha.monotone (Fin.le_def.2 h')
  let φ : Fin n → I → ℝ := fun k u => ((Ψ (α (ord k) u)).2 : ℝ)
  have hφc : ∀ k, Continuous (φ k) := fun k =>
    continuous_subtype_val.comp (continuous_snd.comp (Ψ.continuous.comp (α (ord k)).continuous))
  have hφ0 : ∀ k, φ k 0 = 0 := fun k => by simp [φ, (hΨ0 _).2 ((hbot _ _).2 rfl)]
  have hφ1 : ∀ k, φ k 1 = 1 := fun k => by simp [φ, (hΨ1 _).2 ((htop _ _).2 rfl)]
  have hφi : ∀ k, Function.Injective (φ k) := fun k u v h =>
    hinj (ord k) (Ψ.injective (Prod.ext ((hΨv _ u).trans (hΨv _ v).symm) (Subtype.ext h)))
  have hφm : ∀ k, StrictMono (φ k) := fun k =>
    (hφc k).strictMono_of_inj_boundedOrder (by
      show φ k 0 ≤ φ k 1
      rw [hφ0, hφ1]
      exact zero_le_one) (hφi k)
  let mix : Fin n → I × I → ℝ := fun k p =>
    (1 - (p.1 : ℝ)) * φ k p.2 + p.1 * φ (finRotate n k) p.2
  have hmix : ∀ k p, mix k p ∈ Icc (0 : ℝ) 1 := fun k p => by
    have a1 := (Ψ (α (ord k) p.2)).2.2
    have a2 := (Ψ (α (ord (finRotate n k)) p.2)).2.2
    constructor <;> simp only [mix, φ] <;>
      nlinarith [p.1.2.1, p.1.2.2, a1.1, a1.2, a2.1, a2.2]
  have hmixm : ∀ k s, StrictMono fun u => mix k (s, u) := fun k s u v h => by
    simp only [mix]
    rcases s.2.1.eq_or_lt with e | e
    · simp only [← e, sub_zero, one_mul, zero_mul, add_zero]
      exact hφm k h
    · nlinarith [hφm k h, hφm (finRotate n k) h, s.2.2]
  have hmix0 : ∀ k s, mix k (s, 0) = 0 := fun k s => by simp [mix, hφ0]
  have hmix1 : ∀ k s, mix k (s, 1) = 1 := fun k s => by simp [mix, hφ1]
  let ang : Fin n → I → ℝ := fun k s => (1 - (s : ℝ)) * a k + s * b k
  have hangm : ∀ k, StrictMono (ang k) := fun k s t h => by
    simp only [ang]
    have hst : (s : ℝ) < (t : ℝ) := h
    nlinarith [mul_pos (sub_pos.2 hst) (sub_pos.2 (hab k))]
  have hang : ∀ k s, a k ≤ ang k s ∧ ang k s ≤ b k := fun k s => by
    simp only [ang]
    constructor <;> nlinarith [hab k, s.2.1, s.2.2]
  have hang0 : ∀ k, ang k 0 = a k := fun k => by simp [ang]
  have hang1 : ∀ k, ang k 1 = b k := fun k => by simp [ang]
  have hwin : ∀ t t' : ℝ, a k₀ ≤ t → t < a k₀ + 2 * π → a k₀ ≤ t' → t' < a k₀ + 2 * π →
      Circle.exp t = Circle.exp t' → t = t' := fun t t' h1 h2 h3 h4 h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have hπ := Real.pi_pos
    have hlo : (-1 : ℝ) < m := by nlinarith
    have hhi : (m : ℝ) < 1 := by nlinarith
    obtain rfl : m = 0 := by
      have a : (-1 : ℤ) < m := by exact_mod_cast hlo
      have b : m < (1 : ℤ) := by exact_mod_cast hhi
      omega
    simpa using hm
  have hopen : ∀ k s, s ≠ 0 → s ≠ 1 → a k < ang k s ∧ ang k s < b k := fun k s h0 h1 =>
    ⟨(hang0 k).symm.trans_lt (hangm k (unitInterval.pos_iff_ne_zero.2 h0)),
      (hangm k (unitInterval.lt_one_iff_ne_one.2 h1)).trans_eq (hang1 k)⟩
  have hnv : ∀ k s i, s ≠ 0 → s ≠ 1 → Circle.exp (ang k s) ≠ Circle.exp (a i) := by
    intro k s i h0 h1 h
    obtain ⟨g1, g2⟩ := hopen k s h0 h1
    have e := hwin _ _ ((hk₀ k).trans g1.le) (g2.trans_le (hb2 k)) (hk₀ i) (hlt2 i) h
    exact (g2.trans_le (hgap k i (e ▸ g1))).ne e
  let R : Fin n → C(I × I, Circle × I) := fun k =>
    ⟨fun p => Ψ.symm (Circle.exp (ang k p.1), ⟨mix k p, hmix k p⟩), by
      refine Ψ.symm.continuous.comp
        ((Circle.exp.continuous.comp ?_).prodMk (Continuous.subtype_mk ?_ _))
      · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          continuous_const).add ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
      · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          ((hφc k).comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).mul
            ((hφc _).comp continuous_snd))⟩
  have hΨR : ∀ k p, Ψ (R k p) = (Circle.exp (ang k p.1), ⟨mix k p, hmix k p⟩) := fun k p =>
    Ψ.apply_symm_apply _
  have hkey : ∀ k l p p', R k p = R l p' →
      (k = l ∧ p = p') ∨ ((p.1 = 0 ∨ p.1 = 1) ∧ (p'.1 = 0 ∨ p'.1 = 1)) := by
    intro k l p p' h
    have e := congrArg Ψ h
    rw [hΨR, hΨR] at e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    have hend : ∀ k s, s = 0 ∨ s = 1 → ∃ i, Circle.exp (ang k s) = Circle.exp (a i) := by
      rintro k s (rfl | rfl)
      · exact ⟨k, by rw [hang0]⟩
      · exact ⟨finRotate n k, by rw [hang1, hbe]⟩
    by_cases hp : p.1 = 0 ∨ p.1 = 1
    · refine Or.inr ⟨hp, ?_⟩
      by_contra hp'
      obtain ⟨i, hi⟩ := hend k _ hp
      exact hnv l p'.1 i (fun h => hp' (Or.inl h)) (fun h => hp' (Or.inr h))
        (e1.symm.trans hi)
    · push Not at hp
      by_cases hp' : p'.1 = 0 ∨ p'.1 = 1
      · obtain ⟨i, hi⟩ := hend l _ hp'
        exact absurd (e1.trans hi) (hnv k p.1 i hp.1 hp.2)
      push Not at hp'
      obtain ⟨g1, g2⟩ := hopen k p.1 hp.1 hp.2
      obtain ⟨g1', g2'⟩ := hopen l p'.1 hp'.1 hp'.2
      have et := hwin _ _ ((hk₀ k).trans g1.le) (g2.trans_le (hb2 k)) ((hk₀ l).trans g1'.le)
        (g2'.trans_le (hb2 l)) e1
      obtain rfl : k = l := by
        rcases lt_trichotomy (a k) (a l) with h | h | h
        · linarith [hgap k l h]
        · exact ha.injective h
        · linarith [hgap l k h]
      have hs : p.1 = p'.1 := (hangm k).injective et
      refine Or.inl ⟨rfl, Prod.ext hs ((hmixm k p.1).injective ?_)⟩
      show mix k (p.1, p.2) = mix k (p.1, p'.2)
      have := congrArg Subtype.val e2
      simp only at this
      rw [show (p.1, p'.2) = p' from Prod.ext hs rfl]
      exact this
  refine ⟨ord, R, fun k => ⟨?_, fun u => ⟨?_, ?_⟩, fun p => ?_, fun p => ?_, ?_⟩, ?_, hkey⟩
  · refine (Continuous.isClosedEmbedding (R k).continuous fun p p' h => ?_).isEmbedding
    have e := congrArg Ψ h
    rw [hΨR, hΨR] at e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    have hs : p.1 = p'.1 := (hangm k).injective (by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e1
      have hπ := Real.pi_pos
      have hspan : b k - a k < 2 * π := by
        rcases (hk₀ k).eq_or_lt with h | h
        · have h2 : (k : ℕ) + 1 < n := by
            rw [← ha.injective h]
            show 0 + 1 < n
            omega
          simp only [b, dif_pos h2]
          linarith [hlt2 ⟨k + 1, h2⟩]
        · linarith [hb2 k]
      have hlo : (-1 : ℝ) < m := by nlinarith [(hang k p.1).1, (hang k p'.1).2]
      have hhi : (m : ℝ) < 1 := by nlinarith [(hang k p'.1).1, (hang k p.1).2]
      obtain rfl : m = 0 := by
        have a : (-1 : ℤ) < m := by exact_mod_cast hlo
        have b : m < (1 : ℤ) := by exact_mod_cast hhi
        omega
      simpa using hm)
    refine Prod.ext hs ((hmixm k p.1).injective ?_)
    show mix k (p.1, p.2) = mix k (p.1, p'.2)
    have := congrArg Subtype.val e2
    simp only at this
    rw [show (p.1, p'.2) = p' from Prod.ext hs rfl]
    exact this
  · refine Ψ.injective ((hΨR k _).trans (Prod.ext ?_ (Subtype.ext ?_)))
    · show Circle.exp (ang k 0) = _
      rw [hang0, hθe]
      exact (hΨv _ u).symm
    · simp [mix, φ]
  · refine Ψ.injective ((hΨR k _).trans (Prod.ext ?_ (Subtype.ext ?_)))
    · show Circle.exp (ang k 1) = _
      rw [hang1, hbe, hθe]
      exact (hΨv _ u).symm
    · simp [mix, φ]
  · rw [← hΨ0, hΨR]
    refine ⟨fun h => (hmixm k p.1).injective ?_, fun h => Subtype.ext ?_⟩
    · show mix k (p.1, p.2) = mix k (p.1, 0)
      rw [hmix0]
      exact congrArg Subtype.val h
    · show mix k (p.1, p.2) = 0
      rw [h, hmix0]
  · rw [← hΨ1, hΨR]
    refine ⟨fun h => (hmixm k p.1).injective ?_, fun h => Subtype.ext ?_⟩
    · show mix k (p.1, p.2) = mix k (p.1, 1)
      rw [hmix1]
      exact congrArg Subtype.val h
    · show mix k (p.1, p.2) = 1
      rw [h, hmix1]
  · rintro p j ⟨u, hu⟩
    by_contra hp
    push Not at hp
    have e := congrArg Ψ hu
    rw [hΨR] at e
    refine hnv k p.1 (ord.symm j) hp.1 hp.2 ?_
    have e1 : (Ψ (α j u)).1 = Circle.exp (ang k p.1) := congrArg Prod.fst e
    rw [← e1, hΨv, ← hθe]
    simp [a]
  · refine eq_univ_of_forall fun q => mem_iUnion.2 ?_
    set t := toIcoMod Real.two_pi_pos (a k₀) (Complex.arg ((Ψ q).1 : ℂ))
    have htr : t ∈ Ico (a k₀) (a k₀ + 2 * π) := toIcoMod_mem_Ico _ _ _
    have hte : Circle.exp t = (Ψ q).1 := by
      conv_rhs => rw [← Circle.exp_arg (Ψ q).1]
      rw [Circle.exp_eq_exp]
      exact ⟨-toIcoDiv Real.two_pi_pos (a k₀) (Complex.arg ((Ψ q).1 : ℂ)), by
        simp only [t, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]; push_cast; ring⟩
    obtain ⟨k, hk, hmax⟩ := (Finset.univ.filter fun i => a i ≤ t).exists_max_image a
      ⟨k₀, by simp [htr.1]⟩
    rw [Finset.mem_filter] at hk
    have htb : t < b k := by
      simp only [b]
      split_ifs with h
      · by_contra! hle
        exact (hmax ⟨k + 1, h⟩ (by simp [hle])).not_gt (ha (Fin.lt_def.2 (Nat.lt_succ_self _)))
      · exact htr.2
    let s : I := ⟨(t - a k) / (b k - a k), div_nonneg (by linarith [hk.2]) (by linarith [hab k]),
      (div_le_one (by linarith [hab k])).2 (by linarith)⟩
    have hs : ang k s = t := by
      simp only [ang, s]
      have : b k - a k ≠ 0 := by linarith [hab k]
      field_simp
      ring
    have hc : Continuous fun u : I => mix k (s, u) :=
      ((continuous_const (y := 1 - (s : ℝ))).mul (hφc k)).add
        ((continuous_const (y := (s : ℝ))).mul (hφc (finRotate n k)))
    obtain ⟨u, hu⟩ := intermediate_value_univ (0 : I) 1 hc
      (show ((Ψ q).2 : ℝ) ∈ Icc (mix k (s, 0)) (mix k (s, 1)) by
        rw [hmix0, hmix1]; exact (Ψ q).2.2)
    exact ⟨k, (s, u), Ψ.injective ((hΨR k _).trans
      (Prod.ext (by rw [hs, hte]) (Subtype.ext hu)))⟩

end Surface
