/-
The cell of a simple polygon triangulated onto a convex polygon.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.InversePieces
import Canon.Lemmas.LowDimensionalTopology.Tower.Plane.ConvexPosition
import Canon.Lemmas.LowDimensionalTopology.Tower.Plane.Ear
import Canon.Lemmas.LowDimensionalTopology.Tower.Straightened
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Radial
import Canon.Lemmas.Jordan.ConvexCell
import Canon.Lemmas.Jordan.Subdivision

/-!
# The cell of a simple polygon

Cutting along diagonals divides the cell of a simple polygon with `m` vertices into `m - 2`
triangles, and the same chords divide the hull of a polygon in convex position.  So two simple
polygons with `m` vertices have cells carried onto each other, affinely on each edge, by maps with
`(m - 2) ^ 2` affine pieces in both directions.  In particular such a cell is straightened.

## Main results

* `LowDimensionalTopology.Tower.Plane.IsSimple.exists_triangulated_map`.
* `LowDimensionalTopology.Tower.Plane.IsSimple.exists_cell_map`.
* `LowDimensionalTopology.Tower.Plane.IsSimple.isStraightened`.
-/

open Set Jordan

noncomputable section

namespace LowDimensionalTopology.Tower.Plane

/-- An affine map may be prescribed at the corners of a triangle. -/
theorem exists_affineMap_apply (B : AffineBasis (Fin 3) ℝ ℂ) (q : Fin 3 → ℂ) :
    ∃ A : ℂ →ᵃ[ℝ] ℂ, ∀ i, A (B i) = q i := by
  refine ⟨∑ i : Fin 3, (LinearMap.toSpanSingleton ℝ ℂ (q i)).toAffineMap.comp (B.coord i),
    fun j => ?_⟩
  simp only [Fin.sum_univ_three, AffineMap.coe_add, Pi.add_apply, AffineMap.coe_comp,
    LinearMap.coe_toAffineMap, Function.comp_apply, LinearMap.toSpanSingleton_apply]
  fin_cases j <;> simp [B.coord_apply]

/-- An affine map keeps the parameters of an edge. -/
theorem map_edgeAt (A : ℂ →ᵃ[ℝ] ℂ) (v : ℕ → ℂ) (a : ℕ) (s : ℝ) :
    A (edgeAt v a s) = edgeAt (A ∘ v) a s :=
  Convex.combo_affine_apply (sub_add_cancel 1 s)

/-- The edge with a number is the segment of its parameters. -/
theorem segment_eq_image_edgeAt (v : ℕ → ℂ) (a : ℕ) :
    segment ℝ (v a) (v (a + 1)) = edgeAt v a '' Icc 0 1 :=
  segment_eq_image _ _ _

/-- A periodic numbering only depends on the remainder. -/
theorem periodic_mod {X : Type*} {m : ℕ} {u : ℕ → X} (hu : ∀ j, u (j + m) = u j) (a : ℕ) :
    u (a % m) = u a :=
  Function.Periodic.map_mod_nat hu a

/-- An edge only depends on the remainder of its number. -/
theorem edgeAt_mod {m : ℕ} {u : ℕ → ℂ} (hu : ∀ j, u (j + m) = u j) (a : ℕ) (s : ℝ) :
    edgeAt u (a % m) s = edgeAt u a s := by
  rw [edgeAt, edgeAt, periodic_mod hu, ← periodic_mod hu (a % m + 1), Nat.mod_add_mod,
    periodic_mod hu]

/-- A map affine on each of `l` sets has `l` pieces on their union. -/
theorem hasPiecesOn_of_affine_on {l : ℕ} {X : Fin l → Set ℂ} {h : ℂ → ℂ}
    (hA : ∀ i, ∃ A : ℂ →ᵃ[ℝ] ℂ, EqOn h A (X i)) : HasPiecesOn l h (⋃ i, X i) := by
  choose A hA using hA
  exact ⟨A, fun x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact ⟨i, hA i hi⟩⟩

namespace IsSimple

variable {m k : ℕ} {v : ℕ → ℂ} (hv : IsSimple m v)

include hv

/-- A diagonal inside is a crosscut. -/
theorem isCut (hk : 2 ≤ k) (hkm : k + 2 ≤ m)
    (hd : openSegment ℝ (v 0) (v k) ⊆ inside (chain v 0 m)) :
    IsCut (chain v 0 m) (chain v 0 k) (chain v k m) (segment ℝ (v 0) (v k)) (v 0) (v k) where
  isJordanCurve := hv.isJordanCurve
  left := hv.isArc_chain (by omega) (by omega)
  right := by
    have h := hv.isArc_chain (show k < m by omega) (by omega)
    rw [show v m = v 0 by simpa using hv.periodic 0] at h
    exact h.symm
  union_eq := chain_union (Nat.zero_le k) (by omega)
  inter_eq := hv.chain_inter_chain (by omega) (by omega)
  arc := isArc_segment fun h => by
    have := hv.mod_eq_of_apply_eq h
    rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at this
    omega
  subset := by
    rw [← insert_endpoints_openSegment]
    rintro x (rfl | rfl | hx)
    exacts [.inr (.inl rfl), .inr (.inr rfl), .inl (hd hx)]

/-- The cell of a triangle. -/
theorem cell_of_three (h3 : m = 3) (B : AffineBasis (Fin 3) ℝ ℂ) (h₀ : B 0 = v 0)
    (h₁ : B 1 = v 1) (h₂ : B 2 = v 2) : cell (chain v 0 m) = convexHull ℝ (range B) := by
  subst h3
  have hJ : chain v 0 3 =
      segment ℝ (B 0) (B 1) ∪ segment ℝ (B 1) (B 2) ∪ segment ℝ (B 0) (B 2) := by
    rw [chain_succ (by omega), chain_succ (by omega), chain_succ le_rfl,
      show chain v 0 0 = ∅ by simp [chain], empty_union, h₀, h₁, h₂,
      show v 3 = v 0 by simpa using hv.periodic 0, segment_symm ℝ (v 2) (v 0)]
  have hH : convexHull ℝ (range B) = {x | ∀ i, 0 ≤ B.coord i x} := B.convexHull_eq_nonneg_coord
  have hsub : chain v 0 3 ⊆ convexHull ℝ (range B) := by
    rw [hJ]
    refine union_subset (union_subset ?_ ?_) ?_ <;>
      exact segment_subset_convexHull (mem_range_self _) (mem_range_self _)
  have hrim : ∀ x ∈ convexHull ℝ (range B), x ∉ interior (convexHull ℝ (range B)) →
      x ∈ chain v 0 3 := fun x hx hn => by
    rw [B.interior_convexHull, mem_ofPred_eq, not_forall] at hn
    rw [hH] at hx
    obtain ⟨i, hi⟩ := hn
    have h := le_antisymm (not_lt.1 hi) (hx i)
    rw [hJ]
    fin_cases i
    · exact .inl (.inr (mem_segment_of_coord_zero₀ B h (hx 1) (hx 2)))
    · exact .inr (mem_segment_of_coord_zero₁ B h (hx 0) (hx 2))
    · exact .inl (.inl (mem_segment_of_coord_zero₂ B h (hx 0) (hx 1)))
  have hne : (interior (convexHull ℝ (range B))).Nonempty := by
    refine ⟨Finset.univ.centroid ℝ B, ?_⟩
    rw [B.interior_convexHull]
    intro i
    rw [Finset.centroid_def, B.coord_apply_combination_of_mem (Finset.mem_univ i)
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ Finset.univ_nonempty)]
    simp [Finset.centroidWeights]
  have hcomp := (finite_range B).isCompact_convexHull ℝ
  have hin : inside (chain v 0 3) = interior (convexHull ℝ (range B)) := by
    refine hv.isJordanCurve.inside_eq_of_frontier_subset isOpen_interior
      ⟨hne, (convex_convexHull ℝ _).interior.isPreconnected⟩
      (hcomp.isBounded.subset interior_subset) (fun x hx => ?_) ?_
    · exact hrim x (hcomp.isClosed.closure_subset_iff.2 interior_subset hx.1)
        fun h => hx.2 (by rwa [interior_interior])
    · refine disjoint_left.2 fun x hx hxJ => ?_
      rw [B.interior_convexHull] at hx
      rw [hJ] at hxJ
      exact (mem_inside_triangle B hx).1 hxJ
  rw [cell, hin]
  refine Subset.antisymm (union_subset interior_subset hsub) fun x hx => ?_
  exact or_iff_not_imp_left.2 (hrim x hx)

/-- **The cell triangulated onto a convex polygon**, edges going affinely to edges. -/
theorem exists_triangulated_map {p : ℕ → ℂ} (hp : IsConvexPosition m p) :
    ∃ (T : Fin (m - 2) → AffineBasis (Fin 3) ℝ ℂ) (h : ℂ → ℂ),
      (⋃ i, convexHull ℝ (range (T i))) = cell (chain v 0 m) ∧
      (∀ i, ∃ A : ℂ →ᵃ[ℝ] ℂ, EqOn h A (convexHull ℝ (range (T i)))) ∧
      ContinuousOn h (cell (chain v 0 m)) ∧ BijOn h (cell (chain v 0 m)) (hullOf m p) ∧
      ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, h (edgeAt v a s) = edgeAt p a s := by
  induction m using Nat.strong_induction_on generalizing v p with
  | _ m ih =>
  have h3 := hv.three_le
  rcases eq_or_lt_of_le h3 with h3' | h4
  · subst h3'
    obtain ⟨B, hB₀, hB₁, hB₂⟩ := exists_affineBasis (a := v 0) (b := v 1) (c := v 2)
      (fun h => by simpa using hv.eq_or_of_mem_edge (l := 0) (a := 1) h)
      (fun h => by
        rw [show v 0 = v 3 by simpa using (hv.periodic 0).symm, segment_symm] at h
        simpa using hv.eq_or_of_mem_edge (l := 1) (a := 2) h)
      (fun h => by simpa using hv.eq_or_of_mem_edge (l := 2) (a := 0) h)
    obtain ⟨A, hA⟩ := exists_affineMap_apply B ![p 0, p 1, p 2]
    have hcell := hv.cell_of_three rfl B hB₀ hB₁ hB₂
    have hAv : ∀ l, A (v l) = p l := fun l => by
      rw [← hv.apply_mod, ← periodic_mod hp.periodic l]
      have := Nat.mod_lt l (show 0 < 3 by omega)
      interval_cases h : l % 3
      exacts [hB₀ ▸ hA 0, hB₁ ▸ hA 1, hB₂ ▸ hA 2]
    have himg : A '' convexHull ℝ (range B) = hullOf 3 p := by
      rw [A.image_convexHull, ← range_comp, hullOf]
      congr 1
      ext x
      simp only [mem_range, Function.comp_apply, hA, Fin.exists_fin_succ, mem_image, mem_Iio]
      constructor
      · rintro (rfl | rfl | rfl | ⟨i, -⟩)
        exacts [⟨0, by omega, rfl⟩, ⟨1, by omega, rfl⟩, ⟨2, by omega, rfl⟩, i.elim0]
      · rintro ⟨l, hl, rfl⟩
        interval_cases l <;> simp
    have hinj : Function.Injective A := by
      have hturn : ∀ a b c, 0 < chordSide a b c → c ∉ segment ℝ a b := by
        rintro a b c h ⟨s, t, -, -, hst, rfl⟩
        rw [chordSide_combination _ _ _ _ hst, chordSide_left, chordSide_right] at h
        simp at h
      have h0 := hp.turn_pos 0 1 2 (by omega) (by omega) (by omega)
      obtain ⟨C, hC₀, hC₁, hC₂⟩ := exists_affineBasis (a := p 0) (b := p 1) (c := p 2)
        (hturn _ _ _ (by rwa [chordSide_rotate]))
        (segment_symm ℝ (p 2) (p 0) ▸ hturn _ _ _ (by rwa [chordSide_rotate, chordSide_rotate]))
        (hturn _ _ _ h0)
      have hC : A ∘ B = C := funext fun i => by
        rw [Function.comp_apply, hA]
        fin_cases i
        exacts [hC₀.symm, hC₁.symm, hC₂.symm]
      rw [← A.linear_injective_iff]
      refine LinearMap.injective_iff_surjective.2 (A.linear_surjective_iff.2 fun y => ?_)
      refine ⟨Finset.univ.affineCombination ℝ B fun i => C.coord i y, ?_⟩
      rw [Finset.map_affineCombination _ _ _ (C.sum_coord_apply_eq_one y), hC,
        C.affineCombination_coord_eq_self]
    refine ⟨fun _ => B, A, ?_, fun _ => ⟨A, fun _ _ => rfl⟩,
      A.continuous_of_finiteDimensional.continuousOn, ?_, fun a s _ => ?_⟩
    · rw [hcell]
      exact Subset.antisymm (iUnion_subset fun _ => le_rfl)
        (subset_iUnion_of_subset ⟨0, by omega⟩ le_rfl)
    · rw [hcell, ← himg]
      exact hinj.injOn.bijOn_image
    · rw [map_edgeAt]
      simp only [edgeAt, Function.comp_apply, hAv]
  -- a diagonal from the first vertex
  obtain ⟨i, k, hk, hkm, hd⟩ := hv.exists_diagonal (show 4 ≤ m by omega)
  suffices key : ∀ w q : ℕ → ℂ, IsSimple m w → IsConvexPosition m q →
      openSegment ℝ (w 0) (w k) ⊆ inside (chain w 0 m) →
      ∃ (T : Fin (m - 2) → AffineBasis (Fin 3) ℝ ℂ) (h : ℂ → ℂ),
        (⋃ i, convexHull ℝ (range (T i))) = cell (chain w 0 m) ∧
        (∀ i, ∃ A : ℂ →ᵃ[ℝ] ℂ, EqOn h A (convexHull ℝ (range (T i)))) ∧
        ContinuousOn h (cell (chain w 0 m)) ∧ BijOn h (cell (chain w 0 m)) (hullOf m q) ∧
        ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, h (edgeAt w a s) = edgeAt q a s by
    have hc : chain (fun l => v (i + l)) 0 m = chain v 0 m := by
      rw [chain_shift]; exact hv.chain_period i
    obtain ⟨T, h, hT, hA, hcont, hbij, he⟩ := key (fun l => v (i + l)) (fun l => p (i + l))
      (hv.shift i) (hp.shift i) (by rw [hc, add_zero]; exact hd)
    have hhull : hullOf m (fun l => p (i + l)) = hullOf m p := by
      refine congrArg (convexHull ℝ) ?_
      have hmodp := periodic_mod hp.periodic
      ext x
      constructor
      · rintro ⟨l, -, rfl⟩
        exact ⟨(i + l) % m, Nat.mod_lt _ (by omega), hmodp _⟩
      · rintro ⟨l, hl, rfl⟩
        refine ⟨(l + m - i % m) % m, Nat.mod_lt _ (by omega), ?_⟩
        show p (i + (l + m - i % m) % m) = p l
        rw [← hmodp, Nat.add_mod_mod]
        have := Nat.mod_lt i (show 0 < m by omega)
        rw [show i + (l + m - i % m) = l + (i - i % m) + m by
          have := Nat.mod_le i m; omega]
        rw [Nat.add_mod_right]
        have hdvd : i - i % m = m * (i / m) := by have := Nat.mod_add_div i m; omega
        rw [hdvd, Nat.add_mul_mod_self_left, hmodp]
    refine ⟨T, h, hc ▸ hT, hA, hc ▸ hcont, hhull ▸ hc ▸ hbij, fun a s hs => ?_⟩
    -- the edge with number `a` is some edge of the shifted polygon
    obtain ⟨l, hl⟩ : ∃ l, a + i * m = i + l := ⟨a + i * m - i, by
      have : i ≤ i * m := Nat.le_mul_of_pos_right i (by omega)
      omega⟩
    have key' : ∀ (u : ℕ → ℂ), (∀ j, u (j + m) = u j) →
        edgeAt u a s = edgeAt (fun l => u (i + l)) l s := fun u hu => by
      rw [← edgeAt_mod hu, ← Nat.add_mul_mod_self_right a i m, hl, edgeAt_mod hu]
      simp only [edgeAt, add_assoc]
    rw [key' v hv.periodic, key' p hp.periodic]
    exact he l s hs
  intro v p hv hp hd
  have hcut := hv.isCut hk hkm hd
  have hv₁ := hv.cutOff hk hkm (disjoint_left.2 fun x hx hxJ => (hd hx).1 hxJ)
  have hd₂ : openSegment ℝ (v (k + 0)) (v (k + (m - k))) ⊆
      inside (chain (fun l => v (k + l)) 0 m) := by
    rw [add_zero, Nat.add_sub_cancel' (by omega), show v m = v 0 by simpa using hv.periodic 0,
      openSegment_symm, chain_shift, add_zero, hv.chain_period k]
    exact hd
  have hv₂ := (hv.shift k).cutOff (show 2 ≤ m - k by omega) (show m - k + 2 ≤ m by omega)
    (disjoint_left.2 fun x hx hxJ => (hd₂ hx).1 hxJ)
  have hc₁ : chain (Plane.cutOff v k) 0 (k + 1) = chain v 0 k ∪ segment ℝ (v 0) (v k) :=
    IsSimple.chain_cutOff
  have hc₂ : chain (Plane.cutOff (fun l => v (k + l)) (m - k)) 0 (m - k + 1) =
      chain v k m ∪ segment ℝ (v 0) (v k) := by
    rw [IsSimple.chain_cutOff, chain_shift, add_zero, Nat.add_sub_cancel' (by omega),
      show v m = v 0 by simpa using hv.periodic 0, segment_symm]
  obtain ⟨T₁, h₁, hT₁, hA₁, hcont₁, hbij₁, he₁⟩ := ih (k + 1) (by omega) hv₁ (hp.cutOff (by omega))
  obtain ⟨T₂, h₂, hT₂, hA₂, hcont₂, hbij₂, he₂⟩ := ih (m - k + 1) (by omega) hv₂
    ((hp.shift k).cutOff (show m - k < m by omega))
  rw [hc₁] at hT₁ hcont₁ hbij₁
  rw [hc₂] at hT₂ hcont₂ hbij₂
  -- both maps on the chord
  have hchord₁ : ∀ s ∈ Icc (0 : ℝ) 1,
      h₁ ((1 - s) • v k + s • v 0) = (1 - s) • p k + s • p 0 := fun s hs => by
    have := he₁ k s hs
    simpa [edgeAt, Plane.cutOff, Nat.mod_eq_of_lt] using this
  have hchord₂ : ∀ s ∈ Icc (0 : ℝ) 1,
      h₂ ((1 - s) • v 0 + s • v k) = (1 - s) • p 0 + s • p k := fun s hs => by
    have := he₂ (m - k) s hs
    simpa [edgeAt, Plane.cutOff, Nat.mod_eq_of_lt, Nat.add_sub_cancel' (show k ≤ m by omega),
      show v m = v 0 by simpa using hv.periodic 0, show p m = p 0 by simpa using hp.periodic 0]
      using this
  have hseg : ∀ x ∈ segment ℝ (v 0) (v k), h₁ x = h₂ x ∧ h₁ x ∈ segment ℝ (p 0) (p k) := by
    intro x hx
    rw [segment_eq_image] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    have e₁ : h₁ ((1 - s) • v 0 + s • v k) = (1 - s) • p 0 + s • p k := by
      have := hchord₁ (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      simp only [sub_sub_cancel] at this
      rw [add_comm, this, add_comm]
    exact ⟨e₁.trans (hchord₂ s hs).symm, e₁ ▸ ⟨1 - s, s, by linarith [hs.2], hs.1,
      sub_add_cancel 1 s, rfl⟩⟩
  have hmeet : cell (chain v 0 k ∪ segment ℝ (v 0) (v k)) ∩
      cell (chain v k m ∪ segment ℝ (v 0) (v k)) = segment ℝ (v 0) (v k) := by
    refine Subset.antisymm (fun x ⟨hx, hx'⟩ => ?_)
      (subset_inter (fun x hx => .inr (.inr hx)) (fun x hx => .inr (.inr hx)))
    rcases hx with hx | hx
    · exact absurd hx' fun h => hcut.disjoint_inside_cell.le_bot ⟨hx, h⟩
    rcases hx' with hx' | hx'
    · exact absurd (Or.inr hx : x ∈ cell (chain v 0 k ∪ segment ℝ (v 0) (v k))) fun h =>
        hcut.symm.disjoint_inside_cell.le_bot ⟨hx', h⟩
    rcases hx with hx | hx
    · rcases hx' with hx' | hx'
      · have : x ∈ ({v 0, v k} : Set ℂ) := hcut.inter_eq ▸ ⟨hx, hx'⟩
        rcases this with rfl | rfl
        exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
      · exact hx'
    · exact hx
  have hsurj : segment ℝ (p 0) (p k) ⊆ h₁ '' segment ℝ (v 0) (v k) := by
    intro y hy
    rw [segment_eq_image] at hy
    obtain ⟨s, hs, rfl⟩ := hy
    refine ⟨(1 - s) • v 0 + s • v k, segment_eq_image ℝ (v 0) (v k) ▸ ⟨s, hs, rfl⟩, ?_⟩
    have := hchord₁ (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simp only [sub_sub_cancel] at this
    rw [add_comm, this, add_comm]
  classical
  set X₁ := cell (chain v 0 k ∪ segment ℝ (v 0) (v k))
  set X₂ := cell (chain v k m ∪ segment ℝ (v 0) (v k))
  obtain ⟨h, -, hcont, hbij, hh₁, hh₂⟩ := exists_glue_pair (K := k + 1 - 2) (L := m - k + 1 - 2)
    (A := X₁) (B := X₂) (f := h₁) (g := h₂) hcut.isJordanCurve_left.isCompact_cell.isClosed
    hcut.isJordanCurve_right.isCompact_cell.isClosed
    (hT₁ ▸ hasPiecesOn_of_affine_on hA₁) (hT₂ ▸ hasPiecesOn_of_affine_on hA₂)
    hcont₁ hcont₂ hbij₁ hbij₂ (fun x hx => (hseg x (hmeet ▸ hx)).1) (by
      rw [hp.hullOf_inter hk hkm, hmeet]
      exact Subset.antisymm (image_subset_iff.2 fun x hx => (hseg x hx).2) hsurj)
  rw [hp.hullOf_union hk hkm] at hbij
  rw [hcut.cell_union] at hcont hbij
  have hcard : m - 2 = (k + 1 - 2) + (m - k + 1 - 2) := by omega
  refine ⟨fun j => Fin.append T₁ T₂ (Fin.cast hcard j), h, ?_, fun j => ?_, hcont, hbij,
    fun a s hs => ?_⟩
  · dsimp only
    rw [show cell (chain v 0 m) = (⋃ i, convexHull ℝ (range (T₁ i))) ∪
      ⋃ i, convexHull ℝ (range (T₂ i)) by rw [hT₁, hT₂, hcut.cell_union]]
    refine Subset.antisymm (iUnion_subset fun j => ?_) (union_subset ?_ ?_)
    · induction Fin.cast hcard j using Fin.addCases with
      | left i =>
        rw [Fin.append_left]
        exact subset_union_of_subset_left (subset_iUnion (fun i => convexHull ℝ (range (T₁ i))) i) _
      | right i =>
        rw [Fin.append_right]
        exact subset_union_of_subset_right
          (subset_iUnion (fun i => convexHull ℝ (range (T₂ i))) i) _
    · exact iUnion_subset fun i => subset_iUnion_of_subset (Fin.cast hcard.symm (Fin.castAdd _ i))
        (by simp)
    · exact iUnion_subset fun i => subset_iUnion_of_subset (Fin.cast hcard.symm (Fin.natAdd _ i))
        (by simp)
  · dsimp only
    induction Fin.cast hcard j using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      obtain ⟨A, hA⟩ := hA₁ i
      exact ⟨A, fun x hx => (hh₁ (hT₁ ▸ mem_iUnion.2 ⟨i, hx⟩)).trans (hA hx)⟩
    | right i =>
      rw [Fin.append_right]
      obtain ⟨A, hA⟩ := hA₂ i
      exact ⟨A, fun x hx => (hh₂ (hT₂ ▸ mem_iUnion.2 ⟨i, hx⟩)).trans (hA hx)⟩
  · -- every edge is an edge of one of the parts
    rw [← edgeAt_mod hv.periodic, ← edgeAt_mod hp.periodic]
    have ha := Nat.mod_lt a (show 0 < m by omega)
    set b := a % m
    have hmem : ∀ u : ℕ → ℂ, edgeAt u b s ∈ segment ℝ (u b) (u (b + 1)) := fun u =>
      segment_eq_image_edgeAt u b ▸ mem_image_of_mem _ hs
    rcases Nat.lt_or_ge b k with hbk | hbk
    · have e : ∀ u : ℕ → ℂ, edgeAt (Plane.cutOff u k) b s = edgeAt u b s := fun u => by
        simp [edgeAt, Plane.cutOff, Nat.mod_eq_of_lt (show b < k + 1 by omega),
          Nat.mod_eq_of_lt (show b + 1 < k + 1 by omega)]
      rw [hh₁ (.inr (.inl (mem_chain.2 ⟨b, Nat.zero_le b, hbk, hmem v⟩))), ← e v, he₁ b s hs, e p]
    · have e : ∀ u : ℕ → ℂ, edgeAt (Plane.cutOff (fun l => u (k + l)) (m - k)) (b - k) s =
          edgeAt u b s := fun u => by
        simp [edgeAt, Plane.cutOff, Nat.mod_eq_of_lt (show b - k < m - k + 1 by omega),
          Nat.mod_eq_of_lt (show b - k + 1 < m - k + 1 by omega),
          show k + (b - k) = b by omega, show k + (b - k + 1) = b + 1 by omega]
      rw [hh₂ (.inr (.inl (mem_chain.2 ⟨b, hbk, ha, hmem v⟩))), ← e v, he₂ (b - k) s hs, e p]

/-- **Two cells correspond**, affinely on each edge, with `(m - 2) ^ 2` pieces both ways. -/
theorem exists_cell_map {u : ℕ → ℂ} (hu : IsSimple m u) :
    ∃ h hi : ℂ → ℂ, InvOn hi h (cell (chain v 0 m)) (cell (chain u 0 m)) ∧
      BijOn h (cell (chain v 0 m)) (cell (chain u 0 m)) ∧
      ContinuousOn h (cell (chain v 0 m)) ∧ ContinuousOn hi (cell (chain u 0 m)) ∧
      HasPiecesOn ((m - 2) ^ 2) h (cell (chain v 0 m)) ∧
      HasPiecesOn ((m - 2) ^ 2) hi (cell (chain u 0 m)) ∧ h '' chain v 0 m = chain u 0 m ∧
      ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, h (edgeAt v a s) = edgeAt u a s := by
  obtain ⟨p, hp⟩ := exists_isConvexPosition m
  -- one half: onto the convex polygon and back
  have half : ∀ w, IsSimple m w → ∃ f fi : ℂ → ℂ, InvOn fi f (cell (chain w 0 m)) (hullOf m p) ∧
      BijOn f (cell (chain w 0 m)) (hullOf m p) ∧ ContinuousOn f (cell (chain w 0 m)) ∧
      ContinuousOn fi (hullOf m p) ∧ HasPiecesOn (m - 2) f (cell (chain w 0 m)) ∧
      HasPiecesOn (m - 2) fi (hullOf m p) ∧
      ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, f (edgeAt w a s) = edgeAt p a s := fun w hw => by
    obtain ⟨T, f, hT, hA, hc, hb, he⟩ := hw.exists_triangulated_map hp
    refine ⟨f, Function.invFunOn f (cell (chain w 0 m)), hb.invOn_invFunOn, hb, hc, ?_,
      hT ▸ hasPiecesOn_of_affine_on hA, ?_, he⟩
    · rw [← hb.image_eq]
      exact continuousOn_image_of_comp hw.isJordanCurve.isCompact_cell hc
        (continuousOn_id.congr hb.invOn_invFunOn.left)
    · have hsub : ∀ i, convexHull ℝ (range (T i)) ⊆ cell (chain w 0 m) := fun i =>
        hT ▸ subset_iUnion (fun i => convexHull ℝ (range (T i))) i
      have key : ∀ i, ∃ B : ℂ →ᵃ[ℝ] ℂ, ∀ x ∈ convexHull ℝ (range (T i)), B (f x) = x := fun i => by
        obtain ⟨A, hA⟩ := hA i
        obtain ⟨B, hB⟩ := exists_affine_leftInverse (convex_convexHull ℝ (range (T i))) A
          fun x hx y hy h => hb.injOn (hsub i hx) (hsub i hy) (by rw [hA hx, hA hy, h])
        exact ⟨B, fun x hx => by rw [hA hx]; exact hB x hx⟩
      choose B hB using key
      refine ⟨B, fun y hy => ?_⟩
      obtain ⟨x, hx, rfl⟩ := hb.surjOn hy
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hT.symm ▸ hx)
      exact ⟨i, by rw [hb.invOn_invFunOn.left hx, hB i x hi]⟩
  obtain ⟨f, fi, hf, hfb, hfc, hfic, hfp, hfip, hfe⟩ := half v hv
  obtain ⟨g, gi, hg, hgb, hgc, hgic, hgp, hgip, hge⟩ := half u hu
  have hgib : BijOn gi (hullOf m p) (cell (chain u 0 m)) := hgb.symm hg.symm
  have hfib : BijOn fi (hullOf m p) (cell (chain v 0 m)) := hfb.symm hf.symm
  have hedge : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, (gi ∘ f) (edgeAt v a s) = edgeAt u a s := by
    intro a s hs
    rw [Function.comp_apply, hfe a s hs, ← hge a s hs]
    refine hg.left (subset_cell _ (hu.chain_period a ▸ ?_))
    exact mem_chain.2 ⟨a, le_rfl, by have := hu.three_le; omega,
      segment_eq_image_edgeAt u a ▸ mem_image_of_mem _ hs⟩
  refine ⟨gi ∘ f, fi ∘ g, hf.comp hg.symm hfb.mapsTo hgb.mapsTo,
    hgib.comp hfb, hgic.comp hfc hfb.mapsTo, hfic.comp hgc hgb.mapsTo,
    (hgip.comp hfp hfb.mapsTo).mono (sq _).ge, (hfip.comp hgp hgb.mapsTo).mono (sq _).ge,
    ?_, hedge⟩
  simp only [chain, image_iUnion₂]
  refine iUnion₂_congr fun l _ => ?_
  rw [segment_eq_image_edgeAt v l, segment_eq_image_edgeAt u l, ← image_comp]
  exact image_congr (hedge l)

end IsSimple

/-- **A triangle with subdivided base** is a simple polygon with any number of vertices. -/
theorem exists_isSimple_triangle (B : AffineBasis (Fin 3) ℝ ℂ) {m : ℕ} (hm : 3 ≤ m) :
    ∃ u, IsSimple m u ∧ chain u 0 m = frontier (convexHull ℝ (range B)) ∧
      cell (chain u 0 m) = convexHull ℝ (range B) := by
  -- `m - 1` points on the side from the first to the second corner, then the third corner
  let e : ℝ := (m - 2 : ℕ)
  have he : 0 < e := Nat.cast_pos.2 (by omega)
  let u : ℕ → ℂ := fun l =>
    if l % m + 2 ≤ m then (1 - (l % m : ℕ) / e) • B 0 + ((l % m : ℕ) / e) • B 1 else B 2
  have hlow : ∀ a, a + 2 ≤ m → u a = (1 - (a : ℝ) / e) • B 0 + ((a : ℝ) / e) • B 1 := fun a ha => by
    simp [u, Nat.mod_eq_of_lt (show a < m by omega), ha]
  have htop : u (m - 1) = B 2 := by
    simp only [u, Nat.mod_eq_of_lt (show m - 1 < m by omega)]
    rw [if_neg (by omega)]
  have hm2 : u (m - 2) = B 1 := by
    rw [hlow _ (by omega)]
    simp [e, div_self he.ne']
  have hu0 : u 0 = B 0 := by simp [hlow 0 (by omega)]
  have hum : u m = B 0 := by simpa [u] using hu0
  -- the coordinates along the edges
  have hco : ∀ a < m, ∀ s : ℝ,
      if a + 3 ≤ m then B.coord 2 (edgeAt u a s) = 0 ∧ B.coord 1 (edgeAt u a s) = (a + s) / e
      else if a + 2 = m then B.coord 0 (edgeAt u a s) = 0 ∧ B.coord 2 (edgeAt u a s) = s
      else B.coord 1 (edgeAt u a s) = 0 ∧ B.coord 0 (edgeAt u a s) = s := fun a ha s => by
    split_ifs with h₁ h₂
    · simp only [edgeAt, coord_combo B _ _ _ (sub_add_cancel 1 s), hlow a (by omega),
        hlow (a + 1) (by omega), coord_combo B _ _ _ (sub_add_cancel 1 _)]
      simp [B.coord_apply]
      field_simp
      ring
    · obtain rfl : a = m - 2 := by omega
      rw [edgeAt, hm2, show m - 2 + 1 = m - 1 by omega, htop,
        coord_combo B _ _ _ (sub_add_cancel 1 s), coord_combo B _ _ _ (sub_add_cancel 1 s)]
      simp [B.coord_apply]
    · obtain rfl : a = m - 1 := by omega
      rw [edgeAt, htop, show m - 1 + 1 = m by omega, hum,
        coord_combo B _ _ _ (sub_add_cancel 1 s), coord_combo B _ _ _ (sub_add_cancel 1 s)]
      simp [B.coord_apply]
  have hu : IsSimple m u := by
    refine ⟨hm, fun j => by simp [u], fun a ha b hb s hs t ht h => ?_⟩
    have h₁ := hco a ha s
    have h₂ := hco b hb t
    rw [← h] at h₂
    have hsum := coord_sum B (edgeAt u a s)
    have hsmall : ∀ c : ℕ, c + 3 ≤ m → ∀ r < (1 : ℝ), (c + r) / e < 1 := fun c hc r hr => by
      rw [div_lt_one he]
      have : (c : ℝ) + 1 ≤ e := by
        simp only [e]
        exact_mod_cast (show c + 1 ≤ m - 2 by omega)
      linarith
    split_ifs at h₁ h₂ with p₁ p₂ q₂ q₁ q₃
    · have hab : (a : ℝ) + s = b + t := by
        have := h₁.2.symm.trans h₂.2
        rwa [div_left_inj' he.ne'] at this
      have h3 : ((a : ℤ) : ℝ) < (b : ℤ) + 1 := by push_cast; linarith [hs.1, ht.2]
      have h4 : ((b : ℤ) : ℝ) < (a : ℤ) + 1 := by push_cast; linarith [ht.1, hs.2]
      obtain rfl : a = b := by
        have h3' : (a : ℤ) < (b : ℤ) + 1 := by exact_mod_cast h3
        have h4' : (b : ℤ) < (a : ℤ) + 1 := by exact_mod_cast h4
        omega
      exact ⟨rfl, by linarith⟩
    all_goals first
      | (exfalso; linarith [hsmall a (by omega) s hs.2, hs.1, ht.1, ht.2])
      | (exfalso; linarith [hsmall b (by omega) t ht.2, hs.1, hs.2, ht.1])
      | (exfalso; linarith [hs.1, hs.2, ht.1, ht.2])
      | exact ⟨by omega, by linarith⟩
  have hcut : chain u 0 m =
      segment ℝ (B 0) (B 1) ∪ segment ℝ (B 1) (B 2) ∪ segment ℝ (B 0) (B 2) := by
    have hbase : ∀ j, 1 ≤ j → j + 2 ≤ m → chain u 0 j = segment ℝ (B 0) (u j) := by
      intro j h1 hj
      induction j, h1 using Nat.le_induction with
      | base => rw [chain_succ le_rfl, ← hu0]; simp [chain]
      | succ j h1 ih =>
        rw [chain_succ (Nat.zero_le j), ih (by omega)]
        have hmem : u j ∈ segment ℝ (B 0) (u (j + 1)) := by
          rw [hlow j (by omega), hlow (j + 1) hj, Nat.cast_add_one]
          have hj0 : (0 : ℝ) < j + 1 := by positivity
          refine ⟨1 - (j : ℝ) / (j + 1), (j : ℝ) / (j + 1), ?_, by positivity,
            sub_add_cancel _ _, ?_⟩
          · rw [sub_nonneg, div_le_one hj0]; linarith
          · match_scalars <;> field_simp
            ring
        exact (union_subset ((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hmem)
          ((convex_segment _ _).segment_subset hmem (right_mem_segment ℝ _ _))).antisymm
          (segment_subset_segment_union hmem)
    rw [← chain_union (Nat.zero_le (m - 2)) (show m - 2 ≤ m by omega),
      hbase (m - 2) (by omega) (by omega), hm2]
    have hend : chain u (m - 2) m = segment ℝ (B 1) (B 2) ∪ segment ℝ (B 2) (B 0) := by
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
      simp only [Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega] at hm2 htop ⊢
      rw [show n + 2 = n + 1 + 1 from rfl, chain_succ (by omega), chain_succ le_rfl,
        show chain u n n = ∅ by simp [chain], empty_union, hm2, htop, hum]
    rw [hend, segment_symm ℝ (B 2) (B 0), union_assoc]
  have hfr : chain u 0 m = frontier (convexHull ℝ (range B)) := by
    rw [hcut, ((finite_range B).isCompact_convexHull ℝ).isClosed.frontier_eq, B.interior_convexHull]
    refine Subset.antisymm ?_ fun x ⟨hx, hn⟩ => ?_
    · refine fun x hx => ⟨?_, fun h => (mem_inside_triangle B h).1 hx⟩
      rcases hx with (hx | hx) | hx <;>
        exact segment_subset_convexHull (mem_range_self _) (mem_range_self _) hx
    · rw [B.convexHull_eq_nonneg_coord, mem_ofPred_eq] at hx
      rw [mem_ofPred_eq, not_forall] at hn
      obtain ⟨i, hi⟩ := hn
      have h := le_antisymm (not_lt.1 hi) (hx i)
      fin_cases i
      · exact .inl (.inr (mem_segment_of_coord_zero₀ B h (hx 1) (hx 2)))
      · exact .inr (mem_segment_of_coord_zero₁ B h (hx 0) (hx 2))
      · exact .inl (.inl (mem_segment_of_coord_zero₂ B h (hx 0) (hx 1)))
  refine ⟨u, hu, hfr, ?_⟩
  rw [hfr]
  refine cell_frontier_of_convex (convex_convexHull ℝ _)
    ((finite_range B).isCompact_convexHull ℝ) ?_
  exact ⟨_, B.centroid_mem_interior_convexHull⟩

/-- **The cell of a simple polygon with `m` vertices is straightened.** -/
theorem IsSimple.isStraightened {m : ℕ} {v : ℕ → ℂ} (hv : IsSimple m v)
    (B : AffineBasis (Fin 3) ℝ ℂ) :
    IsStraightened ((m - 2) ^ 2) B (cell (chain v 0 m)) (chain v 0 m) := by
  obtain ⟨u, hu, hfr, hcell⟩ := exists_isSimple_triangle B hv.three_le
  obtain ⟨h, hi, hinv, hbij, hc, hic, hp, hip, himg, -⟩ := hv.exists_cell_map hu
  rw [hcell] at hinv hbij hic hip
  exact ⟨subset_cell _, h, hi, hinv, hbij, himg.trans hfr, hc, hic, hp, hip⟩

end LowDimensionalTopology.Tower.Plane
