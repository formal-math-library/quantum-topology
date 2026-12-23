/-
Cells of a grid map whose staircases along the diagonals are retracts.
-/
import Canon.Lemmas.Topology.Grid.SideFunction
import Canon.Lemmas.Topology.Grid.Staircase
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.TietzeExtension

/-!
# The ends of the cells of a grid map

Let the staircases of the weights one and one be retracts of a simply connected space.  Then the
band between two consecutive ones is a retract, so each line over a corner separates it, and the
band retracts onto each of its cells by sending what is beyond a line into that line.  So each
cell retracts onto both of its ends.

## Main definitions

* `Topology.Grid.IsRegular`: local conditions at the points over the corners and in the squares.

## Main results

* `Topology.Grid.isRetractOf_univ_of_isRetractOf_staircase`
* `Topology.Grid.hasRetractingEnds_of_isRetractOf_staircase`
-/

universe u

open Set Filter Topology

namespace Topology.Grid

variable {X : Type u} [TopologicalSpace X] (τ : C(X, ℝ × ℝ))

/-- The corner of the grid with integer coordinates `z`. -/
def corner (z : ℤ × ℤ) : ℝ × ℝ :=
  ((z.1 : ℝ), (z.2 : ℝ))

/-- The squares and the corners have locally connected preimages, and near a point over a corner
the preimage of a square is connected and nonempty without those points. -/
structure IsRegular : Prop where
  locallyConnectedSpace_square : ∀ i, LocallyConnectedSpace (τ ⁻¹' square i)
  locallyConnectedSpace_corner : ∀ z, LocallyConnectedSpace (τ ⁻¹' {corner z})
  exists_nhds_sdiff : ∀ i z x, τ x = corner z → τ x ∈ square i → ∀ U ∈ 𝓝 x, ∃ W ∈ 𝓝 x, W ⊆ U ∧
    IsPreconnected ((W ∩ τ ⁻¹' square i) \ τ ⁻¹' {τ x}) ∧
      ((W ∩ τ ⁻¹' square i) \ τ ⁻¹' {τ x}).Nonempty

/-- The band: the points over squares of value at least `n` and of value at most `n`. -/
private def band (n : ℤ) : Set X :=
  upperRegion τ 1 1 n ∩ lowerRegion τ 1 1 (n + 1)

variable {τ}

/-- A point over squares of value at least `n` and of value at most `n` lies over a square of
value `n`. -/
theorem exists_mem_square_of_value_eq {n : ℤ} {x : X} (hx : x ∈ upperRegion τ 1 1 n)
    (hx' : x ∈ lowerRegion τ 1 1 (n + 1)) : ∃ i, value 1 1 i = n ∧ τ x ∈ square i := by
  obtain ⟨i, (hi : n ≤ value 1 1 i), hxi⟩ := mem_iUnion₂.1 hx
  obtain ⟨j, (hj : value 1 1 j < n + 1), hxj⟩ := mem_iUnion₂.1 hx'
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := abs_sub_le_one hxi hxj
  simp only [value, Nat.cast_one, one_mul] at hi hj ⊢
  by_cases hin : i.1 + i.2 = n
  · exact ⟨i, hin, hxi⟩
  by_cases hjn : j.1 + j.2 = n
  · exact ⟨j, hjn, hxj⟩
  -- opposite squares at a corner
  exact ⟨(j.1, i.2), by dsimp only; omega, hxj.1, hxi.2⟩

/-- The band is the preimage of the squares of one value. -/
private theorem mem_band_iff {n : ℤ} {x : X} :
    x ∈ band τ n ↔ ∃ i, value 1 1 i = n ∧ τ x ∈ square i :=
  ⟨fun h => exists_mem_square_of_value_eq h.1 h.2, fun ⟨i, hi, hxi⟩ =>
    ⟨mem_biUnion (x := i) hi.ge hxi, mem_biUnion (x := i) (by show _ < n + 1; omega) hxi⟩⟩

/-- The upper sides of a square lie in the staircase above its value. -/
theorem mem_staircase_of_mem_upperSides {i : ℤ × ℤ} {x : X} (hx : τ x ∈ upperSides i) :
    x ∈ staircase τ 1 1 (value 1 1 i + 1) := by
  refine ⟨?_, mem_biUnion (x := i) (lt_add_one (value 1 1 i)) hx.1⟩
  obtain ⟨⟨⟨p₁, p₂⟩, p₃, p₄⟩, hside | hside⟩ := hx
  · exact mem_biUnion (x := (i.1 + 1, i.2)) (show value 1 1 i + 1 ≤ _ by simp [value])
      ⟨⟨by push_cast; linarith, by push_cast; linarith⟩, p₃, p₄⟩
  · exact mem_biUnion (x := (i.1, i.2 + 1)) (show value 1 1 i + 1 ≤ _ by simp [value])
      ⟨⟨p₁, p₂⟩, by push_cast; linarith, by push_cast; linarith⟩

/-- If all staircases are retracts of the space, so is every band. -/
private theorem isRetractOf_band {n : ℤ}
    (hK : ∀ c, (staircase τ 1 1 c).IsRetractOf univ) : (band τ n).IsRetractOf univ := by
  classical
  obtain ⟨-, a, ha, haK, hafix⟩ := hK n
  obtain ⟨-, b, hb, hbK, hbfix⟩ := hK (n + 1)
  let U := upperRegion τ 1 1
  let L := lowerRegion τ 1 1
  have hUmono : U (n + 1) ⊆ U n := upperRegion_anti τ 1 1 (by omega)
  have hLmono : L n ⊆ L (n + 1) := lowerRegion_mono τ 1 1 (by omega)
  have hUL : ∀ c x, x ∈ U c ∨ x ∈ L c := fun c x =>
    (upperRegion_union_lowerRegion τ 1 1 c ▸ mem_univ x : x ∈ U c ∪ L c)
  let r : X → X := fun x => if x ∈ L n then a x else if x ∈ U (n + 1) then b x else x
  have hrL : EqOn r a (L n) := fun x hx => if_pos hx
  have hrU : EqOn r b (U (n + 1)) := fun x hx => by
    by_cases hx' : x ∈ L n
    · rw [hrL hx', hafix ⟨hUmono hx, hx'⟩, hbfix ⟨hx, hLmono hx'⟩]
    · exact (if_neg hx').trans (if_pos hx)
  have hrB : EqOn r id (band τ n) := fun x ⟨hxU, hxL⟩ => by
    by_cases hx : x ∈ L n
    · exact (hrL hx).trans (hafix ⟨hxU, hx⟩)
    by_cases hx' : x ∈ U (n + 1)
    · exact (hrU hx').trans (hbfix ⟨hx', hxL⟩)
    exact (if_neg hx).trans (if_neg hx')
  refine ⟨subset_univ _, r, ?_, fun x _ => ?_, hrB⟩
  · have hcov : (univ : Set X) = L n ∪ band τ n ∪ U (n + 1) := by
      refine (eq_univ_of_forall fun x => ?_).symm
      rcases hUL n x with hxU | hxL
      · exact (hUL (n + 1) x).elim .inr fun h => .inl (.inr ⟨hxU, h⟩)
      · exact .inl (.inl hxL)
    rw [hcov]
    exact ((((ha.mono (subset_univ _)).congr hrL).union_of_isClosed (continuousOn_id.congr hrB)
      (isClosed_lowerRegion τ 1 1 n)
      ((isClosed_upperRegion τ 1 1 n).inter (isClosed_lowerRegion τ 1 1 _)))).union_of_isClosed
      ((hb.mono (subset_univ _)).congr hrU)
      ((isClosed_lowerRegion τ 1 1 n).union
        ((isClosed_upperRegion τ 1 1 n).inter (isClosed_lowerRegion τ 1 1 _)))
      (isClosed_upperRegion τ 1 1 _)
  · by_cases hx : x ∈ L n
    · rw [hrL hx]
      exact ⟨(haK trivial).1, hLmono (haK trivial).2⟩
    by_cases hx' : x ∈ U (n + 1)
    · rw [hrU hx']
      exact ⟨hUmono (hbK trivial).1, (hbK trivial).2⟩
    have hxB : x ∈ band τ n :=
      ⟨(hUL n x).resolve_right hx, (hUL (n + 1) x).resolve_left hx'⟩
    rw [hrB hxB]
    exact hxB

/-- Two squares of one value meet in the right lower or the left upper corner of either. -/
private theorem eq_corner_of_value_eq {i j : ℤ × ℤ} (hne : j ≠ i)
    (hv : value 1 1 j = value 1 1 i) {z : ℝ × ℝ} (hi : z ∈ square i) (hj : z ∈ square j) :
    z = corner (i.1 + 1, i.2) ∧ j = (i.1 + 1, i.2 - 1) ∨
      z = corner (i.1, i.2 + 1) ∧ j = (i.1 - 1, i.2 + 1) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := abs_sub_le_one hi hj
  obtain ⟨⟨a, b⟩, c, d⟩ := hi
  obtain ⟨⟨a', b'⟩, c', d'⟩ := hj
  simp only [value, Nat.cast_one, one_mul] at hv
  have hne' : j.1 ≠ i.1 := fun h => hne (Prod.ext h (by omega))
  rcases (show j.1 = i.1 + 1 ∨ j.1 = i.1 - 1 by omega) with hj1 | hj1
  · have hj2 : j.2 = i.2 - 1 := by omega
    refine .inl ⟨?_, Prod.ext hj1 hj2⟩
    rw [hj1] at a'
    rw [hj2] at d'
    push_cast at a' d'
    exact Prod.ext (by simp only [corner]; push_cast; linarith)
      (by simp only [corner]; linarith)
  · have hj2 : j.2 = i.2 + 1 := by omega
    refine .inr ⟨?_, Prod.ext hj1 hj2⟩
    rw [hj1] at b'
    rw [hj2] at c'
    push_cast at b' c'
    exact Prod.ext (by simp only [corner]; linarith)
      (by simp only [corner]; push_cast; linarith)

/-- At a shared corner of two squares of one value a function is positive on the first and
negative on the second, zero only at the corner. -/
private theorem exists_cornerFunction {i j z : ℤ × ℤ}
    (h : z = (i.1 + 1, i.2) ∧ j = (i.1 + 1, i.2 - 1) ∨
      z = (i.1, i.2 + 1) ∧ j = (i.1 - 1, i.2 + 1)) :
    ∃ f : ℝ × ℝ → ℝ, Continuous f ∧ f (corner z) = 0 ∧
      (∀ w ∈ square i, w = corner z ∨ 0 < f w) ∧ ∀ w ∈ square j, w = corner z ∨ f w < 0 := by
  rcases h with ⟨hz, hj⟩ | ⟨hz, hj⟩ <;> subst hj
  · refine ⟨fun w => (w.2 - z.2) - (w.1 - z.1), by fun_prop, by simp [corner], ?_, ?_⟩ <;>
      rintro w ⟨⟨a, b⟩, c, d⟩ <;> subst hz <;> push_cast at *
    · rcases lt_or_ge 0 ((w.2 - i.2) - (w.1 - (i.1 + 1))) with hlt | hge
      · exact .inr hlt
      · exact .inl (Prod.ext (by simp only [corner]; push_cast; linarith)
          (by simp only [corner]; linarith))
    · rcases lt_or_ge ((w.2 - i.2) - (w.1 - (i.1 + 1))) 0 with hlt | hge
      · exact .inr hlt
      · exact .inl (Prod.ext (by simp only [corner]; push_cast; linarith)
          (by simp only [corner]; linarith))
  · refine ⟨fun w => (w.1 - z.1) - (w.2 - z.2), by fun_prop, by simp [corner], ?_, ?_⟩ <;>
      rintro w ⟨⟨a, b⟩, c, d⟩ <;> subst hz <;> push_cast at *
    · rcases lt_or_ge 0 ((w.1 - i.1) - (w.2 - (i.2 + 1))) with hlt | hge
      · exact .inr hlt
      · exact .inl (Prod.ext (by simp only [corner]; linarith)
          (by simp only [corner]; push_cast; linarith))
    · rcases lt_or_ge ((w.1 - i.1) - (w.2 - (i.2 + 1))) 0 with hlt | hge
      · exact .inr hlt
      · exact .inl (Prod.ext (by simp only [corner]; linarith)
          (by simp only [corner]; push_cast; linarith))

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [NormalSpace X]

/-- The data of one line: a function with the line as zero set in the band, positive on the rest
of the cell, negative near the line off the cell, and a retraction onto it. -/
private theorem exists_lineData (hτ : IsRegular τ)
    (hline : ∀ z x, τ x = corner z →
      TietzeExtension.{u} (connectedComponentIn (τ ⁻¹' {τ x}) x))
    {n : ℤ} (hB : (band τ n).IsRetractOf univ) {i : ℤ × ℤ} (hi : value 1 1 i = n) {x₀ w : X}
    (hx₀ : τ x₀ ∈ square i) (hw : w ∈ cell τ i x₀) {z : ℤ × ℤ} (hwz : τ w = corner z)
    (hz : z = (i.1 + 1, i.2) ∨ z = (i.1, i.2 + 1)) :
    ∃ (s : X → ℝ) (g : X → X), ContinuousOn s (band τ n) ∧ Continuous g ∧
      (∀ x, g x ∈ cell τ i x₀ ∩ τ ⁻¹' {corner z}) ∧
      (∀ y ∈ connectedComponentIn (τ ⁻¹' {τ w}) w, g y = y) ∧
      (∀ y ∈ band τ n, s y = 0 ↔ y ∈ connectedComponentIn (τ ⁻¹' {τ w}) w) ∧
      (∀ y ∈ cell τ i x₀, y ∉ connectedComponentIn (τ ⁻¹' {τ w}) w → 0 < s y) ∧
      ∀ y ∈ connectedComponentIn (τ ⁻¹' {τ w}) w,
        ∀ᶠ x in 𝓝[band τ n] y, x ∈ cell τ i x₀ ∨ s x < 0 := by
  classical
  rw [hwz]
  set ℓ := connectedComponentIn (τ ⁻¹' {corner z}) w with hℓdef
  have hwmem : w ∈ τ ⁻¹' {corner z} := hwz
  have hℓz : ℓ ⊆ τ ⁻¹' {corner z} := connectedComponentIn_subset _ _
  have hzi : corner z ∈ square i := hwz ▸ cell_subset τ i x₀ hw
  have hℓR : ℓ ⊆ cell τ i x₀ := by
    rw [← cell_eq τ hw]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hwmem) fun y hy => by
        show τ y ∈ square i
        rw [show τ y = corner z from hℓz hy]
        exact hzi
  have hRB : cell τ i x₀ ⊆ band τ n := fun y hy =>
    mem_band_iff.2 ⟨i, hi, cell_subset τ i x₀ hy⟩
  obtain ⟨j, hj⟩ : ∃ j, z = (i.1 + 1, i.2) ∧ j = (i.1 + 1, i.2 - 1) ∨
      z = (i.1, i.2 + 1) ∧ j = (i.1 - 1, i.2 + 1) :=
    hz.elim (fun h => ⟨_, .inl ⟨h, rfl⟩⟩) fun h => ⟨_, .inr ⟨h, rfl⟩⟩
  obtain ⟨f, hf, hfz, hfi, hfj⟩ := exists_cornerFunction hj
  have hpre : IsClosed (τ ⁻¹' {corner z}) := isClosed_singleton.preimage τ.continuous
  have hℓc : IsClosed ℓ := by
    rw [hℓdef, connectedComponentIn_eq_image hwmem]
    exact hpre.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  -- the closed sets to avoid
  have := hτ.locallyConnectedSpace_corner z
  have := hτ.locallyConnectedSpace_square i
  have hrest : IsClosed (τ ⁻¹' {corner z} \ ℓ) := by
    have : IsClosed ((connectedComponent (⟨w, hwmem⟩ : τ ⁻¹' {corner z}))ᶜ) :=
      isOpen_connectedComponent.isClosed_compl
    have h' := hpre.isClosedEmbedding_subtypeVal.isClosedMap _ this
    rwa [Set.image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe,
      ← connectedComponentIn_eq_image hwmem] at h'
  have hcellrest : IsClosed (τ ⁻¹' square i \ cell τ i x₀) := by
    have : IsClosed ((connectedComponent (⟨x₀, hx₀⟩ : τ ⁻¹' square i))ᶜ) :=
      isOpen_connectedComponent.isClosed_compl
    have h' := ((isClosed_square i).preimage τ.continuous).isClosedEmbedding_subtypeVal.isClosedMap
      _ this
    rwa [Set.image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe,
      ← connectedComponentIn_eq_image (F := τ ⁻¹' square i) hx₀] at h'
  have hothers : IsClosed (⋃ k : {k // value 1 1 k = n ∧ k ≠ i ∧ k ≠ j}, τ ⁻¹' square k.1) :=
    ((locallyFinite_preimage_square τ).comp_injective Subtype.val_injective).isClosed_iUnion
      fun k => (isClosed_square _).preimage τ.continuous
  let O : Set X := ((⋃ k : {k // value 1 1 k = n ∧ k ≠ i ∧ k ≠ j}, τ ⁻¹' square k.1) ∪
    (τ ⁻¹' {corner z} \ ℓ) ∪ (τ ⁻¹' square i \ cell τ i x₀))ᶜ
  have hℓO : ℓ ⊆ O := by
    rintro y hy ((hy' | hy') | hy')
    · obtain ⟨⟨k, hk, hki, hkj⟩, hyk⟩ := mem_iUnion.1 hy'
      have hyk' : corner z ∈ square k := (show τ y = corner z from hℓz hy) ▸ hyk
      rcases eq_corner_of_value_eq hki (hk.trans hi.symm) hzi hyk' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases hj with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        first
        | exact hkj (h2.trans h4.symm)
        | (rw [h3] at h1
           have h5 := congrArg Prod.fst h1
           simp only [corner] at h5
           norm_num at h5)
    · exact hy'.2 hy
    · exact hy'.2 (hℓR hy)
  -- in the neighbourhood a point of the band is in the cell or over the other square
  have hnear : ∀ y ∈ band τ n ∩ O, y ∈ cell τ i x₀ ∨ τ y ∈ square j := by
    rintro y ⟨hy, hyO⟩
    obtain ⟨k, hk, hyk⟩ := mem_band_iff.1 hy
    by_cases hki : k = i
    · subst hki
      exact .inl (by_contra fun h => hyO (.inr ⟨hyk, h⟩))
    by_cases hkj : k = j
    · exact .inr (hkj ▸ hyk)
    exact absurd (.inl (.inl (mem_iUnion.2 ⟨⟨k, hk, hki, hkj⟩, hyk⟩))) hyO
  have honly : ∀ y ∈ O, τ y = corner z → y ∈ ℓ := fun y hyO hy =>
    by_contra fun h => hyO (.inl (.inr ⟨hy, h⟩))
  obtain ⟨s, hs, hs0, hssign⟩ := hB.exists_sideFunction
    ((isClosed_upperRegion τ 1 1 n).inter (isClosed_lowerRegion τ 1 1 _))
    isPreconnected_connectedComponentIn ⟨w, mem_connectedComponentIn hwmem⟩ hℓc
    (hℓR.trans hRB) ((hothers.union hrest).union hcellrest).isOpen_compl hℓO
    (h := f ∘ τ) (hf.comp τ.continuous) fun y hy => by
      refine ⟨fun h0 => honly y hy.2 ?_, fun hy' => by
        show f (τ y) = 0
        rw [show τ y = corner z from hℓz hy', hfz]⟩
      rcases hnear y hy with hyR | hyj
      · exact (hfi _ (cell_subset τ i x₀ hyR)).resolve_right fun h => h.ne' h0
      · exact (hfj _ hyj).resolve_right fun h => h.ne h0
  have hR' : IsPreconnected (cell τ i x₀ \ ℓ) := by
    refine isPreconnected_connectedComponentIn.sdiff_of_forall_exists_nhds fun y hy U hU => ?_
    have hyz : τ y = corner z := hℓz hy.2
    obtain ⟨W, hW, hWU, hWc, hWne⟩ := hτ.exists_nhds_sdiff i z y hyz (hyz ▸ hzi) (U ∩ O)
      (inter_mem hU (((hothers.union hrest).union hcellrest).isOpen_compl.mem_nhds (hℓO hy.2)))
    have heq : (W ∩ cell τ i x₀) \ ℓ = (W ∩ τ ⁻¹' square i) \ τ ⁻¹' {τ y} := by
      rw [hyz]
      ext v
      refine ⟨fun ⟨⟨hvW, hvR⟩, hvℓ⟩ => ⟨⟨hvW, cell_subset τ i x₀ hvR⟩,
        fun hvz => hvℓ (honly v (hWU hvW).2 hvz)⟩, fun ⟨⟨hvW, hvi⟩, hvz⟩ =>
        ⟨⟨hvW, by_contra fun h => (hWU hvW).2 (.inr ⟨hvi, h⟩)⟩, fun h => hvz (hℓz h)⟩⟩
    exact ⟨W, hW, fun v hv => (hWU hv).1, heq ▸ hWc, heq ▸ hWne⟩
  -- a point of the cell with positive value
  obtain ⟨y₁, ⟨hy₁R, hy₁ℓ⟩, hy₁⟩ : ∃ y ∈ cell τ i x₀ \ ℓ, 0 < s y := by
    obtain ⟨U, hU, hUsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      (hssign w (mem_connectedComponentIn hwmem))
    obtain ⟨W, -, hWU, -, v, ⟨hvW, hvi⟩, hvz⟩ := hτ.exists_nhds_sdiff i z w hwz
      (hwz ▸ hzi) (U ∩ O) (inter_mem hU
        (((hothers.union hrest).union hcellrest).isOpen_compl.mem_nhds
          (hℓO (mem_connectedComponentIn hwmem))))
    have hvR : v ∈ cell τ i x₀ := by_contra fun h => (hWU hvW).2 (.inr ⟨hvi, h⟩)
    rw [hwz] at hvz
    refine ⟨v, ⟨hvR, fun h => hvz (hℓz h)⟩, sign_eq_one_iff.1 ?_⟩
    rw [show SignType.sign (s v) = SignType.sign (f (τ v)) from hUsub ⟨(hWU hvW).1, hRB hvR⟩]
    exact sign_pos ((hfi _ hvi).resolve_left hvz)
  have : TietzeExtension.{u} ℓ := by
    have := hline z w hwz
    rwa [hwz] at this
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hℓc (ContinuousMap.id ℓ)
  refine ⟨s, fun x => (g x : X), hs, continuous_subtype_val.comp g.continuous,
    fun x => ⟨hℓR (g x).2, hℓz (g x).2⟩, fun y hy => ?_, hs0, fun y hy hyℓ => ?_, fun y hy => ?_⟩
  · exact congrArg Subtype.val (DFunLike.congr_fun hg ⟨y, hy⟩)
  · rcases lt_trichotomy (s y) 0 with hlt | heq | hgt
    · obtain ⟨v, hv, hv0⟩ := hR'.intermediate_value (f := s) ⟨hy, hyℓ⟩ ⟨hy₁R, hy₁ℓ⟩
        (hs.mono fun v hv => hRB hv.1) (⟨hlt.le, hy₁.le⟩ : (0 : ℝ) ∈ Icc (s y) (s y₁))
      exact absurd ((hs0 v (hRB hv.1)).1 hv0) hv.2
    · exact absurd ((hs0 y (hRB hy)).1 heq) hyℓ
    · exact hgt
  · filter_upwards [hssign y hy, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (((hothers.union hrest).union hcellrest).isOpen_compl.mem_nhds (hℓO hy))] with v hv hvB hvO
    refine (hnear v ⟨hvB, hvO⟩).elim .inl fun hvj => ?_
    by_cases hvz : τ v = corner z
    · exact .inl (hℓR (honly v hvO hvz))
    · refine .inr (sign_eq_neg_one_iff.1 ?_)
      rw [hv]
      exact sign_neg ((hfj _ hvj).resolve_left hvz)

/-- The band retracts onto a cell, carrying what is outside into the corners of the cell. -/
private theorem exists_retraction_band_cell (hτ : IsRegular τ)
    (hline : ∀ z x, τ x = corner z →
      TietzeExtension.{u} (connectedComponentIn (τ ⁻¹' {τ x}) x))
    {n : ℤ} (hB : (band τ n).IsRetractOf univ) {i : ℤ × ℤ} (hi : value 1 1 i = n) {x₀ : X}
    (hx₀ : τ x₀ ∈ square i) :
    ∃ ρ : X → X, ContinuousOn ρ (band τ n) ∧ MapsTo ρ (band τ n) (cell τ i x₀) ∧
      EqOn ρ id (cell τ i x₀) ∧ ∀ y ∈ band τ n, y ∉ cell τ i x₀ →
        τ (ρ y) ∈ lowerSides i ∩ upperSides i := by
  classical
  set R := cell τ i x₀ with hR
  have hRB : R ⊆ band τ n := fun y hy => mem_band_iff.2 ⟨i, hi, cell_subset τ i x₀ hy⟩
  let IsEnd : X → Prop := fun w =>
    w ∈ R ∧ ∃ z : ℤ × ℤ, τ w = corner z ∧ (z = (i.1 + 1, i.2) ∨ z = (i.1, i.2 + 1))
  let line : X → Set X := fun w => connectedComponentIn (τ ⁻¹' {τ w}) w
  -- data depending only on the line
  have hdata : ∀ ℓ : Set X, ∃ (s : X → ℝ) (g : X → X), (∃ w, IsEnd w ∧ line w = ℓ) →
      ContinuousOn s (band τ n) ∧ Continuous g ∧
      (∀ x, g x ∈ R ∧ τ (g x) ∈ lowerSides i ∩ upperSides i) ∧
      (∀ y ∈ ℓ, g y = y) ∧ (∀ y ∈ band τ n, s y = 0 ↔ y ∈ ℓ) ∧
      (∀ y ∈ R, y ∉ ℓ → 0 < s y) ∧ ∀ y ∈ ℓ, ∀ᶠ x in 𝓝[band τ n] y, x ∈ R ∨ s x < 0 := by
    intro ℓ
    by_cases hℓ : ∃ w, IsEnd w ∧ line w = ℓ
    · obtain ⟨w, ⟨hw, z, hwz, hz⟩, rfl⟩ := hℓ
      obtain ⟨s, g, hs, hg, hgR, hgfix, h0, hpos, hneg⟩ :=
        exists_lineData hτ hline hB hi hx₀ hw hwz hz
      refine ⟨s, g, fun _ => ⟨hs, hg, fun x => ⟨(hgR x).1, ?_⟩, hgfix, h0, hpos, hneg⟩⟩
      have hsq := cell_subset τ i x₀ (hgR x).1
      rcases hz with rfl | rfl
      · exact ⟨⟨hsq, .inr (by rw [(hgR x).2]; rfl)⟩,
          ⟨hsq, .inl (by rw [(hgR x).2]; simp [corner])⟩⟩
      · exact ⟨⟨hsq, .inl (by rw [(hgR x).2]; rfl)⟩,
          ⟨hsq, .inr (by rw [(hgR x).2]; simp [corner])⟩⟩
    · exact ⟨fun _ => 0, id, fun h => absurd h hℓ⟩
  choose s g hsg using hdata
  have hBc : IsClosed (band τ n) :=
    (isClosed_upperRegion τ 1 1 n).inter (isClosed_lowerRegion τ 1 1 _)
  -- off the ends the cell is open in the band
  have hinterior : ∀ y ∈ R, ¬ IsEnd y → R ∈ 𝓝[band τ n] y := by
    intro y hy hye
    have := hτ.locallyConnectedSpace_square i
    have hcl : IsClosed (⋃ k : {k // value 1 1 k = n ∧ k ≠ i}, τ ⁻¹' square k.1) :=
      ((locallyFinite_preimage_square τ).comp_injective Subtype.val_injective).isClosed_iUnion
        fun k => (isClosed_square _).preimage τ.continuous
    have hyi := cell_subset τ i x₀ hy
    have hyout : y ∉ ⋃ k : {k // value 1 1 k = n ∧ k ≠ i}, τ ⁻¹' square k.1 := by
      intro h
      obtain ⟨⟨k, hk, hki⟩, hyk⟩ := mem_iUnion.1 h
      rcases eq_corner_of_value_eq hki (hk.trans hi.symm) hyi hyk with ⟨h1, -⟩ | ⟨h1, -⟩
      exacts [hye ⟨hy, _, h1, .inl rfl⟩, hye ⟨hy, _, h1, .inr rfl⟩]
    have hcell := cell_mem_nhdsWithin τ hyi
    rw [cell_eq τ hy] at hcell
    obtain ⟨U, hU, hUR⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hcell
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (inter_mem hU (hcl.isOpen_compl.mem_nhds hyout))] with v hvB hv
    obtain ⟨k, hk, hvk⟩ := mem_band_iff.1 hvB
    refine hUR ⟨hv.1, ?_⟩
    by_cases hki : k = i
    · exact hki ▸ hvk
    · exact absurd (mem_iUnion.2 ⟨⟨k, hk, hki⟩, hvk⟩) hv.2
  -- a point off the cell is beyond exactly one line
  have hbeyond : ∀ y ∈ band τ n, y ∉ R → ∃ w, IsEnd w ∧ s (line w) y < 0 ∧
      ∀ w', IsEnd w' → line w' ≠ line w → 0 < s (line w') y := by
    intro y hy hyR
    obtain ⟨-, r, hr, hrB, hrfix⟩ := hB
    obtain ⟨γ⟩ : Joined y x₀ := PathConnectedSpace.joined y x₀
    let c : unitInterval → X := fun t => r (γ t)
    have hc : Continuous c := (continuousOn_univ.1 hr).comp γ.continuous
    have hx₀R : x₀ ∈ R := mem_cell τ hx₀
    have hclR : IsClosed (c ⁻¹' R) := (isClosed_cell τ i x₀).preimage hc
    have hne : (c ⁻¹' R).Nonempty := ⟨1, by
      show r (γ 1) ∈ R
      rwa [γ.target, hrfix (hRB hx₀R), id]⟩
    obtain ⟨t₀, ht₀, hmin⟩ := hclR.isCompact.exists_isLeast hne
    have hc0 : c 0 = y := by
      show r (γ 0) = y
      rw [γ.source, hrfix hy, id]
    have ht₀pos : 0 < t₀ := lt_of_le_of_ne t₀.2.1 fun h => hyR (by
      rw [← hc0, show (0 : unitInterval) = t₀ from h]
      exact ht₀)
    have : (𝓝[<] t₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht₀pos⟩
    have hbefore : ∀ᶠ t in 𝓝[<] t₀, c t ∉ R :=
      Filter.mem_of_superset self_mem_nhdsWithin fun t ht h => (hmin h).not_gt ht
    have htend : Tendsto c (𝓝[<] t₀) (𝓝[band τ n] (c t₀)) :=
      tendsto_nhdsWithin_iff.2 ⟨hc.continuousWithinAt, .of_forall fun t => hrB trivial⟩
    have hend : IsEnd (c t₀) := by
      by_contra hnot
      obtain ⟨t, h1, h2⟩ := ((htend.eventually (hinterior _ ht₀ hnot)).and hbefore).exists
      exact h2 h1
    have hmem : c t₀ ∈ line (c t₀) :=
      mem_connectedComponentIn (show c t₀ ∈ τ ⁻¹' {τ (c t₀)} from rfl)
    -- along the path before the cell each side function keeps its sign
    have hsign : ∀ ℓ, (∃ w, IsEnd w ∧ line w = ℓ) → ∀ t < t₀, s ℓ (c t) ≠ 0 := by
      rintro ℓ ⟨w, hw, rfl⟩ t ht h0
      obtain ⟨-, -, hgR, hgfix, hz, -, -⟩ := hsg _ ⟨w, hw, rfl⟩
      have := (hz _ (hrB trivial)).1 h0
      refine (hmin (show c t ∈ R from ?_)).not_gt ht
      show r (γ t) ∈ R
      rw [← hgfix _ this]
      exact (hgR _).1
    have hconst : ∀ ℓ, (∃ w, IsEnd w ∧ line w = ℓ) → ∀ t < t₀,
        (0 < s ℓ (c 0) ↔ 0 < s ℓ (c t)) := by
      intro ℓ hℓ t ht
      have hcont : ContinuousOn (fun t => s ℓ (c t)) (Iio t₀) :=
        (hsg ℓ hℓ).1.comp hc.continuousOn fun t _ => hrB trivial
      have hpre : IsPreconnected (Iio t₀) := isPreconnected_Iio
      constructor <;> intro hp <;> by_contra hn <;> rw [not_lt] at hn
      · obtain ⟨v, hv, hv0⟩ := hpre.intermediate_value (show t ∈ Iio t₀ from ht)
          (show (0 : unitInterval) ∈ Iio t₀ from ht₀pos) hcont
          (⟨hn, hp.le⟩ : (0 : ℝ) ∈ Icc (s ℓ (c t)) (s ℓ (c 0)))
        exact hsign ℓ hℓ v hv hv0
      · obtain ⟨v, hv, hv0⟩ := hpre.intermediate_value
          (show (0 : unitInterval) ∈ Iio t₀ from ht₀pos) (show t ∈ Iio t₀ from ht) hcont
          (⟨hn, hp.le⟩ : (0 : ℝ) ∈ Icc (s ℓ (c 0)) (s ℓ (c t)))
        exact hsign ℓ hℓ v hv hv0
    refine ⟨c t₀, hend, ?_, fun w' hw' hne' => ?_⟩
    · obtain ⟨-, -, -, -, -, -, hneg⟩ := hsg _ ⟨_, hend, rfl⟩
      obtain ⟨t, ⟨h1, h2⟩, ht⟩ :=
        (((htend.eventually (hneg _ hmem)).and hbefore).and self_mem_nhdsWithin).exists
      have hnp : ¬ 0 < s (line (c t₀)) (c 0) := fun h =>
        (h1.resolve_left h2).not_gt ((hconst _ ⟨_, hend, rfl⟩ t ht).1 h)
      have hn0 := hsign _ ⟨_, hend, rfl⟩ 0 ht₀pos
      rw [hc0] at hnp hn0
      exact lt_of_le_of_ne (not_lt.1 hnp) hn0
    · obtain ⟨hcont, -, -, -, -, hpos, -⟩ := hsg _ ⟨w', hw', rfl⟩
      have hp : 0 < s (line w') (c t₀) := hpos _ ht₀ fun hin => hne' (by
        show connectedComponentIn (τ ⁻¹' {τ w'}) w' = connectedComponentIn (τ ⁻¹' {τ (c t₀)}) (c t₀)
        rw [connectedComponentIn_eq hin,
          show τ (c t₀) = τ w' from connectedComponentIn_subset (τ ⁻¹' {τ w'}) w' hin])
      obtain ⟨t, h1, ht⟩ := (((hcont _ (hrB trivial)).tendsto.comp htend).eventually
        (eventually_gt_nhds hp)).and self_mem_nhdsWithin |>.exists
      rw [← hc0]
      exact (hconst _ ⟨_, hw', rfl⟩ t ht).2 h1
  let ρ : X → X := fun y => if y ∈ R then y else
    if h : ∃ w, IsEnd w ∧ s (line w) y < 0 then g (line h.choose) y else y
  have hρout : ∀ y ∈ band τ n, y ∉ R → ∀ w, IsEnd w → s (line w) y < 0 →
      ρ y = g (line w) y := by
    intro y hy hyR w hw hlt
    obtain ⟨w₁, -, -, honly⟩ := hbeyond y hy hyR
    have hex : ∃ w, IsEnd w ∧ s (line w) y < 0 := ⟨w, hw, hlt⟩
    show (if _ then _ else _) = _
    rw [if_neg hyR, dif_pos hex]
    have key : ∀ w', IsEnd w' → s (line w') y < 0 → line w' = line w₁ := fun w' h1 h2 =>
      by_contra fun h3 => (honly w' h1 h3).not_gt h2
    rw [key _ hex.choose_spec.1 hex.choose_spec.2, key w hw hlt]
  have hρmaps : ∀ y ∈ band τ n, y ∉ R →
      ρ y ∈ R ∧ τ (ρ y) ∈ lowerSides i ∩ upperSides i := by
    intro y hy hyR
    obtain ⟨w, hw, hlt, -⟩ := hbeyond y hy hyR
    rw [hρout y hy hyR w hw hlt]
    exact (hsg _ ⟨w, hw, rfl⟩).2.2.1 y
  refine ⟨ρ, fun y hy => ?_, fun y hy => ?_, fun y hy => if_pos hy,
    fun y hy hyR => (hρmaps y hy hyR).2⟩
  · by_cases hyR : y ∈ R
    · by_cases hye : IsEnd y
      · obtain ⟨-, hgc, -, hgfix, -, -, hneg⟩ := hsg _ ⟨y, hye, rfl⟩
        have hmem : y ∈ line y := mem_connectedComponentIn (show y ∈ τ ⁻¹' {τ y} from rfl)
        have hρy : ρ y = y := if_pos hyR
        rw [ContinuousWithinAt, hρy]
        refine tendsto_nhds.2 fun U hU hyU => ?_
        filter_upwards [hneg y hmem, self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hyU),
          mem_nhdsWithin_of_mem_nhds ((hU.preimage hgc).mem_nhds
            (show g (line y) y ∈ U by rwa [hgfix y hmem]))] with v hv hvB hvU hgvU
        by_cases hvR : v ∈ R
        · rwa [mem_preimage, show ρ v = v from if_pos hvR]
        · rwa [mem_preimage, hρout v hvB hvR y hye (hv.resolve_left hvR)]
      · refine continuousWithinAt_id.congr_of_eventuallyEq ?_ (if_pos hyR)
        filter_upwards [hinterior y hyR hye] with v hv using if_pos hv
    · obtain ⟨w, hw, hlt, -⟩ := hbeyond y hy hyR
      obtain ⟨hscont, hgc, -⟩ := hsg _ ⟨w, hw, rfl⟩
      refine hgc.continuousWithinAt.congr_of_eventuallyEq ?_ (hρout y hy hyR w hw hlt)
      filter_upwards [(hscont y hy).eventually_lt_const hlt, self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds ((isClosed_cell τ i x₀).isOpen_compl.mem_nhds hyR)]
        with v hv hvB hvR
      exact hρout v hvB hvR w hw hv
  · by_cases hyR : y ∈ R
    · rw [show ρ y = y from if_pos hyR]
      exact hyR
    · exact (hρmaps y hy hyR).1

/-- **The space retracts onto the ends of the cells.**  If the staircases of the weights one and one
are retracts of a simply connected space and the lines over corners are absolute extensors, the
space retracts onto both ends of every cell. -/
theorem isRetractOf_univ_of_isRetractOf_staircase (hτ : IsRegular τ)
    (hline : ∀ z x, τ x = corner z →
      TietzeExtension.{u} (connectedComponentIn (τ ⁻¹' {τ x}) x))
    (hK : ∀ c, (staircase τ 1 1 c).IsRetractOf univ) {i : ℤ × ℤ} {x : X} (hx : τ x ∈ square i) :
    (cell τ i x ∩ τ ⁻¹' lowerSides i).IsRetractOf univ ∧
      (cell τ i x ∩ τ ⁻¹' upperSides i).IsRetractOf univ := by
  set n := value 1 1 i with hn
  obtain ⟨ρ, hρ, hρR, hρfix, hρout⟩ :=
    exists_retraction_band_cell hτ hline (isRetractOf_band hK) hn.symm hx
  have hRB : cell τ i x ⊆ band τ n := fun y hy =>
    mem_band_iff.2 ⟨i, hn.symm, cell_subset τ i x hy⟩
  constructor
  · obtain ⟨-, a, ha, haK, hafix⟩ := hK n
    have hKB : staircase τ 1 1 n ⊆ band τ n := fun y hy =>
      ⟨hy.1, lowerRegion_mono τ 1 1 (by omega) hy.2⟩
    refine ⟨subset_univ _, ρ ∘ a, hρ.comp ha fun y _ => hKB (haK trivial), fun y _ => ?_,
      fun y hy => ?_⟩
    · refine ⟨hρR (hKB (haK trivial)), ?_⟩
      by_cases haR : a y ∈ cell τ i x
      · show τ (ρ (a y)) ∈ lowerSides i
        rw [hρfix haR, id]
        obtain ⟨j, (hj : value 1 1 j < n), hyj⟩ := mem_iUnion₂.1 (haK (mem_univ y)).2
        exact mem_lowerSides_of_value_le one_pos one_pos (by rintro rfl; omega) hj.le
          (cell_subset τ i x haR) hyj
      · exact (hρout _ (hKB (haK trivial)) haR).1
    · have hyK : y ∈ staircase τ 1 1 n := by
        refine ⟨(hRB hy.1).1, ?_⟩
        obtain ⟨⟨⟨p₁, p₂⟩, p₃, p₄⟩, hside | hside⟩ := hy.2
        · exact mem_biUnion (x := (i.1 - 1, i.2)) (by show _ < n; simp [n, value])
            ⟨⟨by push_cast; linarith, by push_cast; linarith⟩, p₃, p₄⟩
        · exact mem_biUnion (x := (i.1, i.2 - 1)) (by show _ < n; simp [n, value])
            ⟨⟨p₁, p₂⟩, by push_cast; linarith, by push_cast; linarith⟩
      show ρ (a y) = y
      rw [hafix hyK, id, hρfix hy.1, id]
  · obtain ⟨-, a, ha, haK, hafix⟩ := hK (n + 1)
    have hKB : staircase τ 1 1 (n + 1) ⊆ band τ n := fun y hy =>
      ⟨upperRegion_anti τ 1 1 (by omega) hy.1, hy.2⟩
    refine ⟨subset_univ _, ρ ∘ a, hρ.comp ha fun y _ => hKB (haK trivial), fun y _ => ?_,
      fun y hy => ?_⟩
    · refine ⟨hρR (hKB (haK trivial)), ?_⟩
      by_cases haR : a y ∈ cell τ i x
      · show τ (ρ (a y)) ∈ upperSides i
        rw [hρfix haR, id]
        obtain ⟨j, (hj : n + 1 ≤ value 1 1 j), hyj⟩ := mem_iUnion₂.1 (haK (mem_univ y)).1
        exact mem_upperSides_of_le_value one_pos one_pos (by rintro rfl; omega) (by omega)
          (cell_subset τ i x haR) hyj
      · exact (hρout _ (hKB (haK trivial)) haR).2
    · have hyK : y ∈ staircase τ 1 1 (n + 1) := mem_staircase_of_mem_upperSides hy.2
      show ρ (a y) = y
      rw [hafix hyK, id, hρfix hy.1, id]

/-- **Cells retract onto their ends** if the staircases of the weights one and one are retracts of
a simply connected space and the lines over corners are absolute extensors. -/
theorem hasRetractingEnds_of_isRetractOf_staircase (hτ : IsRegular τ)
    (hline : ∀ z x, τ x = corner z →
      TietzeExtension.{u} (connectedComponentIn (τ ⁻¹' {τ x}) x))
    (hK : ∀ c, (staircase τ 1 1 c).IsRetractOf univ) :
    HasRetractingEnds τ := fun _ _ hx =>
  (isRetractOf_univ_of_isRetractOf_staircase hτ hline hK hx).imp
    (fun ⟨_, r, hr, hrm, hrf⟩ => ⟨inter_subset_left, r, hr.mono (subset_univ _),
      hrm.mono_left (subset_univ _), hrf⟩)
    fun ⟨_, r, hr, hrm, hrf⟩ => ⟨inter_subset_left, r, hr.mono (subset_univ _),
      hrm.mono_left (subset_univ _), hrf⟩

end Topology.Grid
