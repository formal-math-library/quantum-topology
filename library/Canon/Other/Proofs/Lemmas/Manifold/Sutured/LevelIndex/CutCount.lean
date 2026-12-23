import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Count.FaceIndex
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.BorderedEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CutCurves

/-!
# The raw totals at a cut level

An arc of the sheets on the level adds one to the characteristics of the two sides and has two
ends on the seams, each a crossing of exactly one of the patterns; a circle adds nothing. So the
crossings, two for each curve, less four for each face do not grow under the cut. In the uncut
pattern the essential curves cross least and the trivial ones do not cross, so its index is the
same total, less two for each trivial curve and corrected by the omitted faces.

## Main results

* `Canon.Sutured.IsCutLevel.sum_crossings_le`
* `Canon.Sutured.IsCutLevel.index_eq`
-/

noncomputable section

open Set Function Topology

namespace Canon.Sutured

open CircleMaps

/-- The points of a set on `E` are shared out among the components of `E`. -/
theorem finsum_ncard_inter_components {N : Type*} [TopologicalSpace N] {E S : Set N}
    (hE : (connectedComponentIn E '' E).Finite) (hS : (E ∩ S).Finite) :
    ∑ᶠ c ∈ connectedComponentIn E '' E, ((c ∩ S).ncard : ℤ) = (E ∩ S).ncard := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ hE, ncard_eq_toFinset_card _ hS,
    Finset.card_eq_sum_card_fiberwise (f := connectedComponentIn E) (t := hE.toFinset)
      fun x hx => hE.mem_toFinset.2 (mem_image_of_mem _ (hS.mem_toFinset.1 hx).1),
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨a, -, rfl⟩ := hE.mem_toFinset.1 hc
  rw [← ncard_coe_finset]
  congr 2
  ext x
  simp only [Finset.coe_filter, Finite.mem_toFinset, mem_inter_iff, mem_ofPred_eq]
  exact ⟨fun hx => ⟨⟨connectedComponentIn_subset _ _ hx.1, hx.2⟩,
    (connectedComponentIn_eq hx.1).symm⟩, fun hx => ⟨hx.2 ▸ mem_connectedComponentIn hx.1.1,
    hx.1.2⟩⟩

namespace IsCutLevel

variable {N : Type} [TopologicalSpace N] {p : Pattern N} {q : Bool → Pattern N} {L : Set N}

/-- A point where the new sutures meet the level is an old crossing or on a seam. -/
theorem sutures_inter_subset (h : IsCutLevel p q L) (b : Bool) :
    (q b).sutures ∩ L ⊆ p.edge ∩ L ∩ p.sutures ∪ seam p q ∩ L := fun x hx => by
  have hxe := h.sutures_subset b hx.1
  by_cases hs : x ∈ (q !b).side
  · exact Or.inr ⟨⟨hxe.1, mem_sheet hxe.2 hs⟩, hx.2⟩
  · exact Or.inl ⟨⟨hxe.1, hx.2⟩, (h.sutures_iff b x hxe hs).1 hx.1⟩

/-- The crossings of the two patterns are those of the uncut one and the seam points. -/
theorem ncard_sutures_add (h : IsCutLevel p q L) :
    ((q false).sutures ∩ L).ncard + ((q true).sutures ∩ L).ncard =
      (p.edge ∩ L ∩ p.sutures).ncard + (seam p q ∩ L).ncard := by
  have hfin : (p.edge ∩ L ∩ p.sutures).Finite :=
    h.finite_sutures.subset fun x hx => ⟨hx.2, hx.1.2⟩
  have hinter : Disjoint ((q false).sutures ∩ L) ((q true).sutures ∩ L) :=
    disjoint_left.2 fun x hx hx' => by
      have hsm : x ∈ seam p q :=
        ⟨(h.sutures_subset _ hx.1).1, (h.sutures_subset _ hx.1).2, (h.sutures_subset _ hx'.1).2⟩
      exact ((h.sutures_seam x hsm).2 (h.seam_notMem_sutures x ⟨hsm, hx.2⟩)).1 hx.1 hx'.1
  rw [← ncard_union_eq hinter ((hfin.union h.finite_seam).subset (h.sutures_inter_subset _))
      ((hfin.union h.finite_seam).subset (h.sutures_inter_subset _)),
    ← ncard_union_eq (disjoint_left.2 fun x hx hx' => h.seam_notMem_sutures x hx' hx.2) hfin
      h.finite_seam]
  congr 1
  refine (union_subset (h.sutures_inter_subset _) (h.sutures_inter_subset _)).antisymm ?_
  rintro x (hx | hx)
  · have hns : x ∉ sheet q := fun hs => h.seam_notMem_sutures x ⟨⟨hx.1.1, hs⟩, hx.1.2⟩ hx.2
    have hxs : x ∈ (q false).side ∪ (q true).side := h.union_side.symm ▸ h.edge_subset hx.1.1
    rcases hxs with hb | hb
    · exact Or.inl ⟨(h.sutures_iff false x ⟨hx.1.1, hb⟩ (notMem_side_not hb hns)).2 hx.2, hx.1.2⟩
    · exact Or.inr ⟨(h.sutures_iff true x ⟨hx.1.1, hb⟩ (notMem_side_not hb hns)).2 hx.2, hx.1.2⟩
  · have hiff := (h.sutures_seam x hx.1).2 (h.seam_notMem_sutures x hx)
    by_cases hf : x ∈ (q false).sutures
    · exact Or.inl ⟨hf, hx.2⟩
    · exact Or.inr ⟨by_contra fun ht => hf (hiff.2 ht), hx.2⟩

variable [T2Space N]

/-- An arc of the sheets on the level has characteristic one and two ends on the seams, a circle
has none of either. -/
theorem hasCircleEuler_sheetCurve (h : IsCutLevel p q L) {γ : Set N}
    (hγ : γ ∈ sheetCurves q L) :
    IsCompact γ ∧ ∃ c : ℤ, HasCircleEuler γ c ∧ 2 * c = (γ ∩ p.edge).ncard := by
  obtain ⟨x, hx, rfl⟩ := hγ
  rcases h.sheet_arc_or_circle x hx with ⟨f, hfi, hf, hfe⟩ | ⟨f, hfc, hfi, hf, hfe⟩
  · rw [← hf]
    refine ⟨isCompact_range f.continuous, 0, hasCircleEuler_range_circle f.continuous hfi, ?_⟩
    rw [show range f ∩ p.edge = ∅ from
      eq_empty_iff_forall_notMem.2 fun _ ⟨⟨t, ht⟩, he⟩ => hfe t (ht ▸ he)]
    simp
  · rw [← hf]
    refine ⟨isCompact_Icc.image_of_continuousOn hfc, 1, ?_, ?_⟩
    · have : ContractibleSpace (Icc (0 : ℝ) 1) :=
        (convex_Icc 0 1).contractibleSpace (nonempty_Icc.2 zero_le_one)
      exact hasCircleEuler_image isCompact_Icc hfc hfi hasCircleEuler_of_contractibleSpace
    · rw [show f '' Icc 0 1 ∩ p.edge = {f 0, f 1} from ?_,
        ncard_pair fun e => zero_ne_one (hfi (by simp) (by simp) e)]
      · norm_num
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨t, ht, rfl⟩, he⟩
        rcases (hfe t ht).1 he with rfl | rfl <;> simp
      · rintro _ (rfl | rfl)
        exacts [⟨⟨0, by simp, rfl⟩, (hfe 0 (by simp)).2 (Or.inl rfl)⟩,
          ⟨⟨1, by simp, rfl⟩, (hfe 1 (by simp)).2 (Or.inr rfl)⟩]

/-- The characteristics of the two sides are at least that of the uncut side and one more for each
arc of the sheets, that is for two seam points. -/
theorem euler_add_le (h : IsCutLevel p q L) :
    2 * (2 * ((p.faces L).ncard : ℤ) - (p.curves L).ncard) + (seam p q ∩ L).ncard ≤
      2 * ((2 * ((q false).faces L).ncard - ((q false).curves L).ncard) +
        (2 * ((q true).faces L).ncard - ((q true).curves L).ncard)) := by
  classical
  obtain ⟨e⟩ := h.sphere
  let ψ : Sphere2 → N := fun w => (e.symm w : N)
  have hψ : IsEmbedding ψ := IsEmbedding.subtypeVal.comp e.symm.isEmbedding
  have hrange : range ψ = L := by
    show range (Subtype.val ∘ e.symm) = L
    rw [range_comp, e.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  have hL : IsClosed L := hrange ▸ (isCompact_range hψ.continuous).isClosed
  have key : ∀ X : Set N, X ⊆ L → ∀ {n : ℤ}, HasCircleEuler X n → HasCircleEuler (ψ ⁻¹' X) n :=
    fun X hX _ hn => hn.of_homeomorph (hψ.homeomorphOfSubsetRange (hrange.symm ▸ hX)).symm
  have hside : ∀ b, HasCircleEuler (ψ ⁻¹' ((q b).side ∩ L))
      (2 * ((q b).faces L).ncard - ((q b).curves L).ncard) := fun b =>
    key _ inter_subset_right ((h.bordered_side b).hasCircleEuler ⟨e⟩
      fun he => h.not_subset (he ▸ fun _ hx => h.side_subset b hx.1))
  have hp : HasCircleEuler (ψ ⁻¹' (p.side ∩ L))
      (2 * (p.faces L).ncard - (p.curves L).ncard) :=
    key _ inter_subset_right (h.bordered.hasCircleEuler ⟨e⟩
    fun he => h.not_subset (he ▸ inter_subset_left))
  -- the sheets on the level
  set S := h.sheet_components.toFinset
  choose hcpt c hc hcard using fun γ : S =>
    h.hasCircleEuler_sheetCurve (h.sheet_components.mem_toFinset.1 γ.2)
  have hsub : ∀ γ : S, (γ : Set N) ⊆ sheet q ∩ L := fun γ => by
    obtain ⟨x, -, hγ⟩ := h.sheet_components.mem_toFinset.1 γ.2
    exact hγ ▸ connectedComponentIn_subset _ _
  have hu := HasCircleEuler.iUnion (Finset.univ : Finset S) (fun γ => ψ ⁻¹' (γ : Set N))
    (fun γ _ => (hcpt γ).isClosed.preimage hψ.continuous) (fun γ _ γ' _ hne => by
      refine (disjoint_left.2 fun y hy hy' => hne ?_).preimage ψ
      obtain ⟨a, -, ha⟩ := h.sheet_components.mem_toFinset.1 γ.2
      obtain ⟨a', -, ha'⟩ := h.sheet_components.mem_toFinset.1 γ'.2
      refine Subtype.ext ?_
      rw [← ha] at hy
      rw [← ha'] at hy'
      rw [← ha, ← ha']
      exact (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hy').symm)
    c fun γ _ => key _ ((hsub γ).trans inter_subset_right) (hc γ)
  have hinter : ψ ⁻¹' ((q false).side ∩ L) ∩ ψ ⁻¹' ((q true).side ∩ L) =
      ⋃ γ ∈ (Finset.univ : Finset S), ψ ⁻¹' (γ : Set N) := by
    refine Subset.antisymm (fun y hy => ?_) (iUnion₂_subset fun γ _ y hy =>
      ⟨⟨(hsub γ hy).1.1, (hsub γ hy).2⟩, (hsub γ hy).1.2, (hsub γ hy).2⟩)
    have hy' : ψ y ∈ sheet q ∩ L := ⟨⟨hy.1.1, hy.2.1⟩, hy.1.2⟩
    let γ : S := ⟨connectedComponentIn (sheet q ∩ L) (ψ y),
      h.sheet_components.mem_toFinset.2 (mem_image_of_mem _ hy')⟩
    exact mem_biUnion (x := γ) (Finset.mem_univ γ) (mem_connectedComponentIn hy')
  obtain ⟨a, b, u, ha, hb, hu', hle, -⟩ := exists_of_union
    (((h.isClosed_side false).inter hL).preimage hψ.continuous)
    (((h.isClosed_side true).inter hL).preimage hψ.continuous) (hinter ▸ hu)
    (.inr ⟨⟨_, hside false⟩, _, hside true⟩)
  rw [← preimage_union, ← union_inter_distrib_right, h.union_side] at hu'
  -- the seam points are the ends of the arcs
  have hseam : ((seam p q ∩ L).ncard : ℤ) = 2 * ∑ γ, c γ := by
    have hset : sheet q ∩ L ∩ p.edge = seam p q ∩ L := by
      ext x
      simp only [seam, mem_inter_iff]
      tauto
    rw [← hset, ← finsum_ncard_inter_components h.sheet_components (hset ▸ h.finite_seam),
      Finset.mul_sum]
    refine (finsum_mem_eq_finite_toFinset_sum _ h.sheet_components).trans ?_
    rw [← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun γ _ => (hcard γ).symm
  rw [(hside false).eq ha, (hside true).eq hb, hp.eq hu', hseam]
  linarith

/-- The totals of all crossings, with two for each curve and less four for each face, do not
grow. -/
theorem sum_crossings_le (h : IsCutLevel p q L) :
    ∑ b, ((∑ᶠ c ∈ (q b).curves L, (((c ∩ (q b).sutures).ncard : ℤ) + 2)) -
        4 * ((q b).faces L).ncard) ≤
      (∑ᶠ c ∈ p.curves L, (((c ∩ p.sutures).ncard : ℤ) + 2)) - 4 * (p.faces L).ncard := by
  have htotal : ∀ P : Pattern N, (P.curves L).Finite → (P.edge ∩ L ∩ P.sutures).Finite →
      ∑ᶠ c ∈ P.curves L, (((c ∩ P.sutures).ncard : ℤ) + 2) =
        (P.edge ∩ L ∩ P.sutures).ncard + 2 * (P.curves L).ncard := fun P hP hS => by
    rw [Pattern.curves] at hP ⊢
    rw [finsum_mem_add_distrib hP, finsum_ncard_inter_components hP hS,
      finsum_mem_eq_finite_toFinset_sum _ hP, Finset.sum_const, ncard_eq_toFinset_card _ hP]
    simp [mul_comm]
  have hfin : (p.edge ∩ L ∩ p.sutures).Finite :=
    h.finite_sutures.subset fun x hx => ⟨hx.2, hx.1.2⟩
  have hset : ∀ b, (q b).edge ∩ L ∩ (q b).sutures = (q b).sutures ∩ L := fun b => by
    refine Subset.antisymm (fun x hx => ⟨hx.2, hx.1.2⟩) fun x hx => ⟨⟨?_, hx.2⟩, hx.1⟩
    rw [h.edge_eq b]
    exact Or.inl (h.sutures_subset b hx.1)
  rw [Fintype.sum_bool]
  simp only [htotal _ h.finite_curves_pattern.1 hfin, fun b => htotal _ (h.finite_curves b).1
    (hset b ▸ (hfin.union h.finite_seam).subset (h.sutures_inter_subset b)), hset]
  have := h.ncard_sutures_add
  linarith [h.euler_add_le]

/-- The index of the uncut pattern in its raw crossings. -/
theorem index_eq (h : IsCutLevel p q L) :
    p.index L = (∑ᶠ c ∈ p.curves L, (((c ∩ p.sutures).ncard : ℤ) + 2)) -
      4 * (p.faces L).ncard - 2 * {c | p.IsClean L c}.ncard +
      4 * (p.faces L \ p.kept L).ncard := by
  obtain ⟨hc, hF⟩ := h.finite_curves_pattern
  have hcl : {c | p.IsClean L c}.Finite := hc.subset fun _ hx => hx.1
  have hes : (p.essential L).Finite := hc.subset fun _ hx => hx.1
  have hu : p.curves L = p.essential L ∪ {c | p.IsClean L c} := by
    ext c
    simp only [Pattern.essential, Pattern.IsClean, mem_union, mem_ofPred_eq]
    tauto
  have hclean : ∑ᶠ c ∈ {c | p.IsClean L c}, (((c ∩ p.sutures).ncard : ℤ) + 2) =
      2 * {c | p.IsClean L c}.ncard := by
    rw [finsum_mem_congr rfl (g := fun _ => (2 : ℤ)) fun c hc => by
        rw [disjoint_iff_inter_eq_empty.1 (h.disjoint_sheet_of_isClean hc).2]; simp,
      finsum_mem_eq_finite_toFinset_sum _ hcl, Finset.sum_const, ncard_eq_toFinset_card _ hcl]
    simp [mul_comm]
  have hess : ∑ᶠ c ∈ p.essential L, ((p.minCrossing c : ℤ) + 2) =
      ∑ᶠ c ∈ p.essential L, (((c ∩ p.sutures).ncard : ℤ) + 2) :=
    finsum_mem_congr rfl fun c hc => by rw [h.crossing_eq c hc]
  have hk := ncard_sdiff_add_ncard_of_subset (fun F hF => hF.1 : p.kept L ⊆ p.faces L) hF
  rw [Pattern.index, hess, hu, finsum_mem_union (disjoint_left.2 fun c h1 h2 => h1.2 h2.2) hes hcl,
    hclean, ← hk]
  push_cast
  ring

end IsCutLevel

end Canon.Sutured

end
