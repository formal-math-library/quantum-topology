/-
Convex open sets minus finitely many points.
-/
import Canon.Lemmas.FundamentalGroup.OpenCover
import Canon.Lemmas.Topology.CurveAvoid
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Convex open sets minus finitely many points

In a real normed space of dimension at least three a convex open set minus finitely many of its
points is simply connected. For one point the set is the union of two star-shaped open sets, the
complements of the two closed rays from the point along a line, which meet in the complement of
the line; several points are separated by two parallel hyperplanes.

## Main results

* `isSimplyConnected_union`: a union of two open simply connected sets with path-connected
  intersection is simply connected.
* `Convex.isSimplyConnected_diff_finite`: the statement above.
-/

open Set
open scoped Topology

/-- A union of two open simply connected sets with path-connected intersection is simply
connected. -/
theorem isSimplyConnected_union {X : Type*} [TopologicalSpace X] {U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V) (hU1 : IsSimplyConnected U) (hV1 : IsSimplyConnected V)
    (hW : IsPathConnected (U ∩ V)) : IsSimplyConnected (U ∪ V) := by
  have hi : ∀ {A : Set X}, A ⊆ U ∪ V →
      (Subtype.val : ↥(U ∪ V) → X) '' (Subtype.val ⁻¹' A) = A := fun hA => by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hA]
  have hs : ∀ {A : Set X}, A ⊆ U ∪ V → IsSimplyConnected A →
      IsSimplyConnected ((Subtype.val : ↥(U ∪ V) → X) ⁻¹' A) := fun hA h => by
    rw [← Topology.IsEmbedding.subtypeVal.isSimplyConnected_image, hi hA]
    exact h
  refine SimplyConnectedSpace.of_isOpen_union (hU.preimage continuous_subtype_val)
    (hV.preimage continuous_subtype_val) (eq_univ_of_forall fun x => x.2)
    (hs subset_union_left hU1) (hs subset_union_right hV1) ?_
  rw [← preimage_inter, Topology.IsInducing.subtypeVal.isPathConnected_iff,
    hi (inter_subset_left.trans subset_union_left)]
  exact hW

namespace Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A convex open set minus the closed ray from one of its points `d` in the direction `e` is
star-shaped, hence simply connected. -/
theorem isSimplyConnected_diff_ray {W : Set E} (hc : Convex ℝ W) (hW : IsOpen W) {d e : E}
    (hd : d ∈ W) (he : e ≠ 0) :
    IsSimplyConnected (W \ ((fun r : ℝ => d + r • e) '' Ici 0)) := by
  have hnhds : (fun r : ℝ => d + r • e) ⁻¹' W ∈ 𝓝 (0 : ℝ) :=
    ((hW.preimage (by fun_prop)).mem_nhds (by simpa using hd))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  have hcW : d + (-(δ / 2)) • e ∈ W :=
    hball (by rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_neg, abs_of_pos (by linarith)]; linarith)
  have hc0 : d + (-(δ / 2)) • e ∉ (fun r : ℝ => d + r • e) '' Ici 0 := by
    rintro ⟨r, hr, hre⟩
    have : r = -(δ / 2) := smul_left_injective ℝ he (add_left_cancel hre)
    simp only [mem_Ici] at hr
    linarith
  have hstar : StarConvex ℝ (d + (-(δ / 2)) • e) (W \ ((fun r : ℝ => d + r • e) '' Ici 0)) := by
    rintro x ⟨hx, hxn⟩ a b ha hb hab
    refine ⟨hc.starConvex hcW hx ha hb hab, ?_⟩
    rintro ⟨r, hr, hre⟩
    rcases eq_or_lt_of_le hb with rfl | hb'
    · apply hc0
      rw [add_zero] at hab
      exact ⟨r, hr, by rw [hre, hab, one_smul, zero_smul, add_zero]⟩
    · refine hxn ⟨(r + a * (δ / 2)) / b, ?_, ?_⟩
      · simp only [mem_Ici] at hr ⊢
        positivity
      · obtain rfl : a = 1 - b := by linarith
        simp only at hre ⊢
        have h2 : b • x = (d + r • e) - (1 - b) • (d + (-(δ / 2)) • e) := by
          rw [hre]
          abel
        apply smul_right_injective E hb'.ne'
        simp only [h2, smul_add, smul_smul, mul_div_cancel₀ _ hb'.ne']
        module
  have : ContractibleSpace ↥(W \ ((fun r : ℝ => d + r • e) '' Ici 0)) :=
    hstar.contractibleSpace ⟨_, hcW, hc0⟩
  exact SimplyConnectedSpace.ofContractible _

variable [FiniteDimensional ℝ E]

/-- A convex open set minus one of its points is simply connected in dimension at least three. -/
theorem isSimplyConnected_diff_singleton (hE : 2 < Module.finrank ℝ E) {W : Set E}
    (hc : Convex ℝ W) (hW : IsOpen W) {d : E} (hd : d ∈ W) : IsSimplyConnected (W \ {d}) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have hclosed : ∀ e : E, e ≠ 0 → IsClosed ((fun r : ℝ => d + r • e) '' Ici 0) := fun e he =>
    ((Homeomorph.addLeft d).isClosedEmbedding.comp (isClosedEmbedding_smul_left he)).isClosedMap
      _ isClosed_Ici
  have hU := hc.isSimplyConnected_diff_ray hW hd he
  have hV := hc.isSimplyConnected_diff_ray hW hd (neg_ne_zero.2 he)
  have hline : ((fun r : ℝ => d + r • e) '' Ici 0) ∪ ((fun r : ℝ => d + r • -e) '' Ici 0) =
      ⋃ _ : Unit, range fun r : ℝ => d + r • e := by
    ext x
    simp only [mem_union, mem_image, mem_iUnion, mem_range, mem_Ici]
    constructor
    · rintro (⟨r, -, rfl⟩ | ⟨r, -, rfl⟩)
      · exact ⟨(), r, rfl⟩
      · exact ⟨(), -r, by simp⟩
    · rintro ⟨-, r, rfl⟩
      rcases le_total 0 r with h | h
      · exact Or.inl ⟨r, h, rfl⟩
      · exact Or.inr ⟨-r, by linarith, by simp⟩
  have hpc : IsPathConnected ((W \ ((fun r : ℝ => d + r • e) '' Ici 0)) ∩
      (W \ ((fun r : ℝ => d + r • -e) '' Ici 0))) := by
    rw [show ∀ A B : Set E, (W \ A) ∩ (W \ B) = W \ (A ∪ B) from fun A B => by
      ext x; simp only [mem_inter_iff, mem_sdiff, mem_union]; tauto, hline]
    exact isPathConnected_diff_curves hE (fun _ => contDiff_const.add
      (contDiff_id.smul contDiff_const)) hW hc ⟨d, hd⟩
  have hun : (W \ ((fun r : ℝ => d + r • e) '' Ici 0)) ∪
      (W \ ((fun r : ℝ => d + r • -e) '' Ici 0)) = W \ {d} := by
    rw [← sdiff_inter]
    congr 1
    ext x
    constructor
    · rintro ⟨⟨r, hr, rfl⟩, s, hs, hsr⟩
      have h : -s = r := smul_left_injective ℝ he
        (add_left_cancel (a := d) (by simpa using hsr))
      simp only [mem_Ici] at hr hs
      obtain rfl : r = 0 := by linarith
      simp
    · rintro rfl
      exact ⟨⟨0, le_refl (0 : ℝ), by simp⟩, 0, le_refl (0 : ℝ), by simp⟩
  rw [← hun]
  exact isSimplyConnected_union (hW.sdiff (hclosed e he))
    (hW.sdiff (hclosed (-e) (neg_ne_zero.2 he))) hU hV hpc

/-- A nonempty convex open set minus finitely many points is simply connected in dimension at
least three. -/
theorem isSimplyConnected_diff_finite (hE : 2 < Module.finrank ℝ E) {W : Set E}
    (hc : Convex ℝ W) (hW : IsOpen W) (hne : W.Nonempty) {D : Set E} (hD : D.Finite) :
    IsSimplyConnected (W \ D) := by
  classical
  suffices h : ∀ (N : ℕ) (W : Set E) (F : Finset E), F.card ≤ N → Convex ℝ W → IsOpen W →
      W.Nonempty → (↑F ⊆ W) → IsSimplyConnected (W \ ↑F) by
    have := h _ W (hD.subset (inter_subset_left (t := W))).toFinset le_rfl hc hW hne
      (by simp)
    simpa [sdiff_inter_self_eq_sdiff] using this
  intro N
  induction N with
  | zero =>
    intro W F hF hc hW hne _
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hF), Finset.coe_empty, sdiff_empty]
    have := hc.contractibleSpace hne
    exact SimplyConnectedSpace.ofContractible _
  | succ N ih =>
    intro W F hF hc hW hne hFW
    rcases Nat.lt_or_ge F.card 2 with hlt | hge
    · rcases Nat.lt_or_ge F.card 1 with h0 | h1
      · exact ih W F (by omega) hc hW hne hFW
      · obtain ⟨d, rfl⟩ := Finset.card_eq_one.1 (by omega : F.card = 1)
        rw [Finset.coe_singleton]
        exact hc.isSimplyConnected_diff_singleton hE hW (hFW (by simp))
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hge
    obtain ⟨f, hf⟩ := geometric_hahn_banach_point_point hab
    obtain ⟨b', hb', hmin⟩ := (F.filter fun x => f a < f x).exists_min_image f
      ⟨b, Finset.mem_filter.2 ⟨hb, hf⟩⟩
    rw [Finset.mem_filter] at hb'
    have hsplit : W \ ↑F = ((W ∩ {x | f x < f b'}) \ ↑(F.filter fun x => f x < f b')) ∪
        ((W ∩ {x | f a < f x}) \ ↑(F.filter fun x => f a < f x)) := by
      ext x
      simp only [mem_sdiff, Finset.mem_coe, mem_union, mem_inter_iff, mem_ofPred_eq,
        Finset.mem_filter, not_and]
      constructor
      · rintro ⟨hx, hxF⟩
        rcases lt_or_ge (f x) (f b') with h | h
        · exact Or.inl ⟨⟨hx, h⟩, fun hx' => absurd hx' hxF⟩
        · exact Or.inr ⟨⟨hx, hb'.2.trans_le h⟩, fun hx' => absurd hx' hxF⟩
      · rintro (⟨⟨hx, h⟩, hn⟩ | ⟨⟨hx, h⟩, hn⟩) <;> exact ⟨hx, fun hxF => hn hxF h⟩
    have hco : ∀ s : Finset E, IsClosed (↑s : Set E) := fun s => s.finite_toSet.isClosed
    rw [hsplit]
    refine isSimplyConnected_union ((hW.inter (isOpen_lt f.continuous continuous_const)).sdiff
        (hco _)) ((hW.inter (isOpen_lt continuous_const f.continuous)).sdiff (hco _)) ?_ ?_ ?_
    · refine ih _ _ ?_ (hc.inter (convex_halfSpace_lt f.toLinearMap.isLinear _))
        (hW.inter (isOpen_lt f.continuous continuous_const)) ⟨a, hFW ha, hb'.2⟩ ?_
      · have := Finset.card_lt_card ((Finset.filter_ssubset (p := fun x => f x < f b')).2
          ⟨b', hb'.1, lt_irrefl (f b')⟩)
        omega
      · exact fun x hx => ⟨hFW (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩
    · refine ih _ _ ?_ (hc.inter (convex_halfSpace_gt f.toLinearMap.isLinear _))
        (hW.inter (isOpen_lt continuous_const f.continuous)) ⟨b', hFW hb'.1, hb'.2⟩ ?_
      · have := Finset.card_lt_card ((Finset.filter_ssubset (p := fun x => f a < f x)).2
          ⟨a, ha, lt_irrefl (f a)⟩)
        omega
      · exact fun x hx => ⟨hFW (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩
    · have heq : ((W ∩ {x | f x < f b'}) \ ↑(F.filter fun x => f x < f b')) ∩
          ((W ∩ {x | f a < f x}) \ ↑(F.filter fun x => f a < f x)) =
          W ∩ {x | f a < f x ∧ f x < f b'} := by
        ext x
        simp only [mem_sdiff, Finset.mem_coe, mem_inter_iff, mem_ofPred_eq, Finset.mem_filter,
          not_and]
        constructor
        · rintro ⟨⟨⟨hx, h1⟩, -⟩, ⟨-, h2⟩, -⟩
          exact ⟨hx, h2, h1⟩
        · rintro ⟨hx, h2, h1⟩
          have : x ∉ F := fun hxF => (hmin x (Finset.mem_filter.2 ⟨hxF, h2⟩)).not_gt h1
          exact ⟨⟨⟨hx, h1⟩, fun h => absurd h this⟩, ⟨hx, h2⟩, fun h => absurd h this⟩
      rw [heq]
      refine (hc.inter ((convex_halfSpace_gt f.toLinearMap.isLinear _).inter
        (convex_halfSpace_lt f.toLinearMap.isLinear _))).isPathConnected ?_
      refine ⟨(1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b',
        hc (hFW ha) (hFW hb'.1) (by norm_num) (by norm_num) (by norm_num), ?_⟩
      simp only [mem_inter_iff, mem_ofPred_eq, ContinuousLinearMap.coe_coe, map_add, map_smul,
        smul_eq_mul]
      constructor <;> linarith [hb'.2]

end Convex
