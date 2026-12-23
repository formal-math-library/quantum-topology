import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.HandleCocycles
import Canon.Other.Proofs.Manifold.KirbyDiagram
import Mathlib.Analysis.Convex.Contractible

/-!
# Classes near a wedge of circles

A wedge of circles is a union of short arcs any two of which share finitely many points. Each lies
in a coordinate ball, and two open sets that meet in disjoint balls have no second homology when
neither has, so every closed two-cochain is a coboundary near the wedge.

## Main results

* `Canon.VanishesOnRelCycles.union_of_overlap`: cycles in a union whose overlap is a finite
  disjoint union of contractible sets;
* `Canon.IsCircleWedge.exists_nhds_eq_coboundaryOne`
-/

noncomputable section

open Set Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- A cycle of positive degree in a finite disjoint union of contractible open sets bounds
there. -/
theorem exists_boundary_eq_of_pairwiseDisjoint {ι : Type*} {B : ι → Set X} {n : ℕ}
    (t : Finset ι) (hc : ∀ i ∈ t, IsOpen (B i) ∧ ContractibleSpace (B i))
    (hd : (t : Set ι).PairwiseDisjoint B) {z : singularChains X (n + 1)}
    (hz : z ∈ chainsWithin (⋃ i ∈ t, B i) (n + 1)) (hz0 : singularBoundary X n z = 0) :
    ∃ w ∈ chainsWithin (⋃ i ∈ t, B i) (n + 2), singularBoundary X (n + 1) w = z := by
  classical
  induction t using Finset.induction_on generalizing z with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, chainsWithin_empty,
      AddSubgroup.mem_bot] at hz ⊢
    exact ⟨0, rfl, by rw [map_zero, hz]⟩
  | insert i t hit ih =>
    rw [Finset.set_biUnion_insert] at hz ⊢
    have hR : IsOpen (⋃ j ∈ t, B j) :=
      isOpen_biUnion fun j hj ↦ (hc j (Finset.mem_insert_of_mem hj)).1
    have hdis : Disjoint (B i) (⋃ j ∈ t, B j) := disjoint_iUnion₂_right.2 fun j hj ↦
      hd (Finset.mem_coe.2 (Finset.mem_insert_self i t))
        (Finset.mem_coe.2 (Finset.mem_insert_of_mem hj)) fun h ↦ hit (h ▸ hj)
    have hsplit : z ∈ chainsWithin (B i) (n + 1) ⊔ chainsWithin (⋃ j ∈ t, B j) (n + 1) := by
      refine chainsOf_le (fun σ hσ ↦ ?_) hz
      rcases (isPreconnected_range σ.continuous).subset_or_subset (hc i (by simp)).1 hR hdis hσ
        with h | h
      · exact AddSubgroup.mem_sup_left (toChain_mem_chainsOf h)
      · exact AddSubgroup.mem_sup_right (toChain_mem_chainsOf h)
    obtain ⟨p, hp, q, hq, rfl⟩ := AddSubgroup.mem_sup.1 hsplit
    rw [map_add] at hz0
    have hp0 : singularBoundary X n p = 0 := by
      have := mem_chainsWithin_inter (singularBoundary_mem_chainsWithin hp)
        (show singularBoundary X n p ∈ chainsWithin (⋃ j ∈ t, B j) n by
          rw [eq_neg_of_add_eq_zero_left hz0]
          exact neg_mem (singularBoundary_mem_chainsWithin hq))
      rwa [hdis.inter_eq, chainsWithin_empty, AddSubgroup.mem_bot] at this
    rw [hp0, zero_add] at hz0
    have := (hc i (Finset.mem_insert_self i t)).2
    obtain ⟨u, hu, hup⟩ := exists_boundary_eq_of_contractible hp hp0
    obtain ⟨v, hv, hvq⟩ := ih (fun j hj ↦ hc j (Finset.mem_insert_of_mem hj))
      (hd.subset (Finset.coe_subset.2 (Finset.subset_insert i t))) hq hz0
    exact ⟨u + v, add_mem (chainsWithin_mono subset_union_left hu)
      (chainsWithin_mono subset_union_right hv), by rw [map_add, hup, hvq]⟩

/-- A cochain of degree at least two that is closed and vanishes on the cycles of two open sets
vanishes on those of their union when they meet in a finite disjoint union of contractible open
sets. -/
theorem VanishesOnRelCycles.union_of_overlap {ι : Type*} {B : ι → Set X} {n : ℕ}
    {a : SingularSimplex X (n + 2) → ℝ} {U V : Set X} (hO : IsClosedOn a (U ∪ V)) (hU : IsOpen U)
    (hV : IsOpen V) (t : Finset ι) (hc : ∀ i ∈ t, IsOpen (B i) ∧ ContractibleSpace (B i))
    (hd : (t : Set ι).PairwiseDisjoint B) (hUV : U ∩ V = ⋃ i ∈ t, B i)
    (ha : VanishesOnRelCycles a ∅ U) (ha' : VanishesOnRelCycles a ∅ V) :
    VanishesOnRelCycles a ∅ (U ∪ V) := by
  refine ha.union hO hU hV subset_rfl (empty_subset U) fun p _ q hq hqUV _ ↦ ?_
  obtain ⟨r, hr, hrq⟩ := exists_boundary_eq_of_pairwiseDisjoint t hc hd (hUV ▸ hqUV)
    (singularBoundary_boundary q)
  rw [← hUV] at hr
  have h0 : singularBoundary X (n + 1) (q - r) = 0 := by rw [map_sub, hrq, sub_self]
  refine ⟨r, chainsWithin_mono inter_subset_left hr, by rw [h0]; exact zero_mem _, ?_⟩
  rw [← sub_eq_zero, ← map_sub]
  exact ha' _ (sub_mem hq (chainsWithin_mono inter_subset_right hr)) (by rw [h0]; exact zero_mem _)

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]

/-- A point has a contractible open neighbourhood in a given one. -/
theorem exists_contractible_isOpen_subset {x : W} {U : Set W} (hU : U ∈ 𝓝 x) :
    ∃ B, IsOpen B ∧ x ∈ B ∧ B ⊆ U ∧ ContractibleSpace B := by
  set φ := chartAt (EuclideanSpace ℝ (Fin 4)) x
  have hx : x ∈ φ.source := mem_chart_source _ x
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 (inter_mem (φ.open_target.mem_nhds (φ.map_source hx))
    ((φ.continuousAt_symm (φ.map_source hx)).preimage_mem_nhds
      (by rw [φ.left_inv hx]; exact hU)))
  have hbt : ball (φ x) r ⊆ φ.target := hrt.trans inter_subset_left
  have := (convex_ball (φ x) r).contractibleSpace (nonempty_ball.2 hr)
  exact ⟨φ.symm '' ball (φ x) r, φ.symm.isOpen_image_of_subset_source isOpen_ball hbt,
    ⟨φ x, mem_ball_self hr, φ.left_inv hx⟩, image_subset_iff.2 (hrt.trans inter_subset_right),
    (φ.symm.homeomorphOfImageSubsetSource hbt rfl).symm.contractibleSpace⟩

/-- If a closed two-cochain vanishes on the cycles near two compact sets that share finitely many
points, it does near their union. -/
theorem exists_nhds_vanishesOnRelCycles_union [T2Space W] {a : SingularSimplex W 2 → ℝ}
    (ha : IsClosedOn a univ) {K A U V : Set W} (hK : IsCompact K) (hA : IsCompact A)
    (hF : (K ∩ A).Finite) (hU : IsOpen U) (hV : IsOpen V) (hKU : K ⊆ U) (hAV : A ⊆ V)
    (haU : VanishesOnRelCycles a ∅ U) (haV : VanishesOnRelCycles a ∅ V) :
    ∃ N, IsOpen N ∧ K ∪ A ⊆ N ∧ VanishesOnRelCycles a ∅ N := by
  classical
  obtain ⟨P, hP, hPd⟩ := hF.t2_separation
  have hB : ∀ x, ∃ B, IsOpen B ∧ x ∈ B ∧ (x ∈ K ∩ A → B ⊆ P x ∩ (U ∩ V)) ∧
      ContractibleSpace B := fun x ↦ by
    obtain ⟨B, hB, hxB, hBs, hBc⟩ := exists_contractible_isOpen_subset (x := x)
      (U := if x ∈ K ∩ A then P x ∩ (U ∩ V) else univ) (by
        split_ifs with h
        · exact ((hP x).2.inter (hU.inter hV)).mem_nhds ⟨(hP x).1, hKU h.1, hAV h.2⟩
        · exact univ_mem)
    exact ⟨B, hB, hxB, fun h ↦ by rwa [if_pos h] at hBs, hBc⟩
  choose B hBo hxB hBs hBc using hB
  set R := ⋃ x ∈ hF.toFinset, B x with hR
  have hRo : IsOpen R := isOpen_biUnion fun x _ ↦ hBo x
  have hRs : R ⊆ U ∩ V := iUnion₂_subset fun x hx ↦
    (hBs x (hF.mem_toFinset.1 hx)).trans inter_subset_right
  obtain ⟨O, O', hO, hO', hKO, hAO, hd⟩ := SeparatedNhds.of_isCompact_isCompact (hK.diff hRo)
    (hA.diff hRo) (disjoint_left.2 fun x hx hx' ↦ hx.2 (mem_iUnion₂.2
      ⟨x, hF.mem_toFinset.2 ⟨hx.1, hx'.1⟩, hxB x⟩))
  refine ⟨(U ∩ O ∪ R) ∪ (V ∩ O' ∪ R), ((hU.inter hO).union hRo).union ((hV.inter hO').union hRo),
    union_subset_union (fun x hx ↦ ?_) fun x hx ↦ ?_, ?_⟩
  · by_cases hxR : x ∈ R
    exacts [Or.inr hxR, Or.inl ⟨hKU hx, hKO ⟨hx, hxR⟩⟩]
  · by_cases hxR : x ∈ R
    exacts [Or.inr hxR, Or.inl ⟨hAV hx, hAO ⟨hx, hxR⟩⟩]
  refine VanishesOnRelCycles.union_of_overlap (fun c _ ↦ ha c (by
      rw [chainsWithin_univ]; exact AddSubgroup.mem_top c))
    ((hU.inter hO).union hRo) ((hV.inter hO').union hRo) hF.toFinset
    (fun x _ ↦ ⟨hBo x, hBc x⟩) (fun x hx y hy hne ↦ ?_) ?_
    (haU.mono (union_subset inter_subset_left (hRs.trans inter_subset_left)))
    (haV.mono (union_subset inter_subset_left (hRs.trans inter_subset_right)))
  · rw [Finite.coe_toFinset] at hx hy
    exact (hPd hx hy hne).mono ((hBs x hx).trans inter_subset_left)
      ((hBs y hy).trans inter_subset_left)
  · ext x
    refine ⟨?_, fun h ↦ ⟨Or.inr h, Or.inr h⟩⟩
    rintro ⟨⟨-, h⟩ | h, ⟨-, h'⟩ | h'⟩
    exacts [absurd h' (disjoint_left.1 hd h), h', h, h]

/-- A short piece of an arc has a neighbourhood whose cycles bound. -/
theorem exists_nhds_vanishesOnRelCycles_image {a : SingularSimplex W 2 → ℝ}
    (ha : IsClosedOn a univ) {γ : ℝ → W} (hγ : Continuous γ) :
    ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ T : Set ℝ, T ⊆ ball s δ →
      ∃ B, IsOpen B ∧ γ '' T ⊆ B ∧ VanishesOnRelCycles a ∅ B := by
  choose B hBo hxB _ hBc using fun x : W ↦ exists_contractible_isOpen_subset (univ_mem (f := 𝓝 x))
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (fun x ↦ (hBo (γ x)).preimage hγ) fun t _ ↦ mem_iUnion.2 ⟨t, hxB (γ t)⟩
  refine ⟨δ, hδ, fun s hs T hT ↦ ?_⟩
  obtain ⟨x, hx⟩ := h s hs
  refine ⟨B (γ x), hBo _, image_subset_iff.2 (hT.trans hx), fun z hz hzb ↦ ?_⟩
  rw [chainsWithin_empty, AddSubgroup.mem_bot] at hzb
  have := hBc (γ x)
  obtain ⟨w, hw, hwz⟩ := exists_boundary_eq_of_contractible hz hzb
  rw [← hwz]
  exact ha w (by rw [chainsWithin_univ]; exact AddSubgroup.mem_top w)

/-- Near a wedge of circles every closed two-cochain is a coboundary. -/
theorem IsCircleWedge.exists_nhds_eq_coboundaryOne [T2Space W] [IsManifold (𝓡 4) ∞ W] {Γ : Set W}
    (hΓ : IsCircleWedge Γ) {α : SingularSimplex W 2 → ℝ}
    (hα : α ∈ relativeTwoCocycles (∅ : Set W)) :
    ∃ O, IsOpen O ∧ Γ ⊆ O ∧ ∃ b : SingularSimplex W 1 → ℝ,
      ∀ s : SingularSimplex W 2, range s ⊆ O → α s = coboundaryOne b s := by
  classical
  obtain ⟨k, p, γ, hγ, hper, hp, -, hinj, -, rfl⟩ := hΓ
  have ha : IsClosedOn α univ := isClosedOn_of_mem_relativeTwoCocycles hα
  choose δ hδ hpiece using fun i ↦ exists_nhds_vanishesOnRelCycles_image ha (hγ i).continuous
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℕ, 0 < N ∧ ∀ i, (1 : ℝ) / N < δ i := by
    obtain ⟨N, hN⟩ := exists_nat_gt (∑ i, (δ i)⁻¹)
    have hpos : (0 : ℝ) < N := lt_of_le_of_lt
      (Finset.sum_nonneg fun i _ ↦ (inv_pos.2 (hδ i)).le) hN
    refine ⟨N, by exact_mod_cast hpos, fun i ↦ ?_⟩
    rw [one_div, inv_lt_comm₀ hpos (hδ i)]
    exact lt_of_le_of_lt (Finset.single_le_sum (fun j _ ↦ (inv_pos.2 (hδ j)).le)
      (Finset.mem_univ i)) hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  -- the arcs
  let J : Fin k × Fin N → Set ℝ := fun a ↦ Icc (((a.2 : ℕ) : ℝ) / N) (((a.2 : ℕ) + 1 : ℝ) / N)
  let A : Fin k × Fin N → Set W := fun a ↦ γ a.1 '' J a
  have hJ : ∀ a, J a ⊆ Icc 0 1 := fun a ↦ Icc_subset_Icc (by positivity) (by
    rw [div_le_one hN']
    exact_mod_cast a.2.2)
  have hAc : ∀ a, IsCompact (A a) := fun a ↦ isCompact_Icc.image (hγ a.1).continuous
  -- two arcs share finitely many points
  have hmeet : ∀ a b, a ≠ b → (A a ∩ A b).Finite := fun a b hab ↦ by
    refine Set.Finite.subset (s := insert p (γ a.1 '' {0, 1, ((a.2 : ℕ) : ℝ) / N,
      ((a.2 : ℕ) + 1 : ℝ) / N})) (((Set.toFinite _).image _).insert p) ?_
    rintro _ ⟨⟨s, hs, rfl⟩, t, ht, hts⟩
    rcases hinj a.1 b.1 s t hts.symm with ⟨hi, n, rfl⟩ | ⟨⟨n, rfl⟩, -⟩
    · have hs' := hJ a hs
      have ht' := hJ b ht
      obtain rfl | hn := eq_or_ne n 0
      · refine Or.inr ⟨s, ?_, rfl⟩
        have hne : ((a.2 : ℕ) : ℕ) ≠ (b.2 : ℕ) := fun h ↦ hab (Prod.ext hi (Fin.ext h))
        simp only [J, Int.cast_zero, add_zero, mem_Icc] at hs ht
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · have : ((a.2 : ℕ) + 1 : ℝ) / N ≤ ((b.2 : ℕ) : ℝ) / N := by
            gcongr; exact_mod_cast h
          exact Or.inr (Or.inr (Or.inr (le_antisymm hs.2 (this.trans ht.1))))
        · have : ((b.2 : ℕ) + 1 : ℝ) / N ≤ ((a.2 : ℕ) : ℝ) / N := by
            gcongr; exact_mod_cast h
          exact Or.inr (Or.inr (Or.inl (le_antisymm (ht.2.trans this) hs.1)))
      · refine Or.inr ⟨s, ?_, rfl⟩
        rcases lt_or_gt_of_ne hn with h | h
        · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.2 h
          exact Or.inr (Or.inl (le_antisymm hs'.2 (by linarith [ht'.1])))
        · have : (1 : ℝ) ≤ n := by exact_mod_cast h
          exact Or.inl (le_antisymm (by linarith [ht'.2]) hs'.1)
    · exact Or.inl (by simpa [hp] using (hper a.1).int_mul n 0)
  have hmeet0 : ∀ a, ({p} ∩ A a).Finite := fun a ↦ (finite_singleton p).inter_of_left _
  have key : ∀ t : Finset (Fin k × Fin N), ∃ O, IsOpen O ∧ insert p (⋃ a ∈ t, A a) ⊆ O ∧
      VanishesOnRelCycles α ∅ O := fun t ↦ by
    induction t using Finset.induction_on with
    | empty =>
      obtain ⟨B, hB, hpB, -, hBc⟩ := exists_contractible_isOpen_subset (univ_mem (f := 𝓝 p))
      refine ⟨B, hB, by simpa using hpB, fun z hz hzb ↦ ?_⟩
      rw [chainsWithin_empty, AddSubgroup.mem_bot] at hzb
      obtain ⟨w, -, hwz⟩ := exists_boundary_eq_of_contractible hz hzb
      rw [← hwz]
      exact ha w (by rw [chainsWithin_univ]; exact AddSubgroup.mem_top w)
    | insert a t hat ih =>
      obtain ⟨U, hU, hKU, haU⟩ := ih
      obtain ⟨V, hV, hAV, haV⟩ := hpiece a.1 (((a.2 : ℕ) : ℝ) / N)
        (hJ a (left_mem_Icc.2 (by gcongr; linarith))) (J a) fun x hx ↦ by
          rw [mem_ball, Real.dist_eq, abs_lt]
          have h2 := hx.2
          rw [add_div] at h2
          constructor <;> linarith [hx.1, hN a.1, hδ a.1]
      have hF : (insert p (⋃ b ∈ t, A b) ∩ A a).Finite := by
        rw [insert_eq, union_inter_distrib_right, iUnion₂_inter]
        exact (hmeet0 a).union (t.finite_toSet.biUnion fun b hb ↦
          hmeet b a fun h ↦ hat (h ▸ hb))
      obtain ⟨O, hO, hsub, hvan⟩ := exists_nhds_vanishesOnRelCycles_union ha
        ((t.isCompact_biUnion fun b _ ↦ hAc b).insert p) (hAc a) hF hU hV hKU hAV haU haV
      refine ⟨O, hO, fun x hx ↦ hsub ?_, hvan⟩
      rw [Finset.set_biUnion_insert] at hx
      rcases hx with h | h | h
      exacts [Or.inl (Or.inl h), Or.inr h, Or.inl (Or.inr h)]
  obtain ⟨O, hO, hΓO, hvan⟩ := key Finset.univ
  obtain ⟨b, -, hb⟩ := hvan.exists_primitive
  refine ⟨O, hO, fun x hx ↦ hΓO ?_, b, fun s hs ↦ ?_⟩
  · rcases hx with h | h
    · exact Or.inl h
    obtain ⟨i, u, rfl⟩ := mem_iUnion.1 h
    have hu : γ i (Int.fract u) = γ i u := by
      have := (hper i).sub_int_mul_eq (x := u) ⌊u⌋
      rwa [mul_one] at this
    have h0 := Int.fract_nonneg u
    have hlt : ⌊Int.fract u * N⌋₊ < N := (Nat.floor_lt (by positivity)).2
      (mul_lt_of_lt_one_left hN' (Int.fract_lt_one u))
    refine Or.inr (mem_iUnion₂.2 ⟨(i, ⟨_, hlt⟩), Finset.mem_univ _, Int.fract u, ⟨?_, ?_⟩, hu⟩)
    · rw [div_le_iff₀ hN']
      exact Nat.floor_le (by positivity)
    · rw [le_div_iff₀ hN']
      exact (Nat.lt_floor_add_one _).le
  · rw [coboundaryOne_eq_evalChain, hb s hs]

end Canon

end
