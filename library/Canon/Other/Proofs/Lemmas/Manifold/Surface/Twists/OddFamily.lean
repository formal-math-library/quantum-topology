import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutAndCap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CutSystems
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Sides

/-!
# A parity criterion for cut systems

Disjoint circles, each sub-family of which is crossed an odd number of times by some transverse
circle, leave a connected surface connected: otherwise a part of the complement has some of the
circles on one side only, and these are crossed evenly.

## Main results

* `Canon.isCutSystem_of_odd`, `Canon.isCutSystem_of_triangular`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- Disjoint circles each non-empty sub-family of which is crossed an odd number of times by some
transverse circle are a cut system. -/
theorem isCutSystem_of_odd [ConnectedSpace F] (o : ManifoldOrientation (𝓡 2) F) {n : ℕ}
    {x : Fin n → SimpleClosedCurve (𝓡 2) F}
    (hx : Pairwise fun i j => Disjoint (x i).range (x j).range)
    (h : ∀ S : Finset (Fin n), S.Nonempty → ∃ g : SimpleClosedCurve (𝓡 2) F,
      (∀ i ∈ S, (x i).IsTransverse g) ∧ Odd ((⋃ i ∈ S, (x i).range) ∩ g.range).ncard) :
    IsCutSystem x := by
  classical
  have hint : interior (⋃ i, (x i).range) = ∅ :=
    interior_eq_empty_of_subset_curves (I := 𝓡 2) (γ := fun i => (x i).toFun)
      (s := fun _ => univ) (by simp) (fun i t _ => ((x i).contMDiff_toFun t).of_le (by simp))
      (by simp [SimpleClosedCurve.range])
  refine ⟨hx, nonempty_compl.2 fun hu => ?_, ?_⟩
  · rw [hu, interior_univ] at hint
    exact empty_ne_univ hint.symm
  intro u v hu hv hcov hxu hxv
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  set W := (⋃ i, (x i).range)ᶜ
  have hW : IsOpen W :=
    (isClosed_iUnion_of_finite fun i => (x i).isCompact_range.isClosed).isOpen_compl
  have huv : Disjoint (W ∩ u) (W ∩ v) := disjoint_left.2 fun y h₁ h₂ =>
    (eq_empty_iff_forall_notMem.1 hne) y ⟨h₁.1, h₁.2, h₂.2⟩
  have hband : ∀ i, ∃ (e : ℝ × ℝ → F) (δ : ℝ), IsAnnularBand (𝓡 2) e ∧
      (∀ t, e (t, 0) = x i t) ∧ 0 < δ ∧ e '' strip δ ⊆ W ∪ (x i).range := fun i => by
    obtain ⟨e, he, hcore⟩ := exists_annularBand o (x i)
    set O := (⋃ j ∈ ({i}ᶜ : Set (Fin n)), (x j).range)ᶜ
    have hO : IsOpen O :=
      ((toFinite _).isClosed_biUnion fun j _ => (x j).isCompact_range.isClosed).isOpen_compl
    obtain ⟨δ, hδ, -, hδO⟩ := (he.isBandOn (w := 1) one_pos).exists_image_subset hO fun t => by
      simp only [O, mem_compl_iff, mem_iUnion, hcore]
      rintro ⟨j, hj, hm⟩
      exact disjoint_left.1 (hx (Ne.symm hj)) ⟨t, rfl⟩ hm
    refine ⟨e, δ, he, hcore, hδ, fun y hy => or_iff_not_imp_right.2 fun hyi hU => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hU
    obtain ⟨q, hq, rfl⟩ := hy
    exact hδO ⟨q, hq, rfl⟩ (mem_biUnion (show j ≠ i from fun he' => hyi (he' ▸ hj)) hj)
  choose e δ he hcore hδ heW using hband
  -- the two sides of a circle
  set side : Fin n → Bool → Set F := fun i b =>
    e i '' (univ ×ˢ if b then Ioo 0 (δ i) else Ioo (-δ i) 0)
  have hsideW : ∀ i b, side i b ⊆ W := fun i b y hy => by
    obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hy
    refine (heW i ⟨q, ?_, rfl⟩).resolve_right ?_
    · show |q.2| < δ i
      cases b <;> simp only [if_true, Bool.false_eq_true, if_false, mem_Ioo] at hq <;>
        exact abs_lt.2 ⟨by linarith [hδ i], by linarith [hδ i]⟩
    · rw [show (x i).range = ((he i).parallel 0).range from congrArg range (funext (hcore i)).symm,
        (he i).mem_range_parallel_iff, (he i).bandHeight_apply]
      rintro ⟨-, h0⟩
      cases b <;> simp [h0] at hq
  have hpart : ∀ i b, side i b ⊆ W ∩ u ∨ side i b ⊆ W ∩ v := fun i b => by
    have hc : IsPreconnected (side i b) := (isPreconnected_univ.prod
      (by split_ifs <;> exact isPreconnected_Ioo)).image _
        (he i).contMDiff.continuous.continuousOn
    refine hc.subset_or_subset (hW.inter hu) (hW.inter hv) huv fun y hy => ?_
    exact (hcov (hsideW i b hy)).imp (fun h => ⟨hsideW i b hy, h⟩) fun h => ⟨hsideW i b hy, h⟩
  -- a part, with the circles which have it on both sides
  set grow : Set F → Set F := fun P =>
    P ∪ ⋃ i ∈ {i | side i true ⊆ P ∧ side i false ⊆ P}, e i '' strip (δ i)
  have hgrow : ∀ {P}, IsOpen P → IsOpen (grow P) := fun hP =>
    hP.union (isOpen_biUnion fun i _ => ((he i).isBandOn (hδ i)).isOpen_image
      (isOpen_strip _) le_rfl)
  have hmem : ∀ P y, y ∈ grow P → y ∈ P ∨
      ∃ i, y ∈ (x i).range ∧ side i true ⊆ P ∧ side i false ⊆ P := by
    intro P y hy
    rcases hy with hy | hy
    · exact .inl hy
    obtain ⟨i, ⟨hp, hn⟩, q, hq, rfl⟩ := mem_iUnion₂.1 hy
    rcases lt_trichotomy q.2 0 with h | h | h
    · exact .inl (hn ⟨q, ⟨trivial, by simpa using ⟨(abs_lt.1 hq).1, h⟩⟩, rfl⟩)
    · exact .inr ⟨i, ⟨q.1, by rw [← hcore, ← h]⟩, hp, hn⟩
    · exact .inl (hp ⟨q, ⟨trivial, by simpa using ⟨h, (abs_lt.1 hq).2⟩⟩, rfl⟩)
  have hne' : ∀ i b, (side i b).Nonempty := fun i b => by
    refine ⟨_, (0, if b then δ i / 2 else -(δ i / 2)), ⟨trivial, ?_⟩, rfl⟩
    cases b <;> simp [hδ i]
  have hnW : ∀ {y i}, y ∈ W → y ∉ (x i).range := fun hy hi => hy (mem_iUnion.2 ⟨_, hi⟩)
  have hdis : Disjoint (grow (W ∩ u)) (grow (W ∩ v)) := disjoint_left.2 fun y h₁ h₂ => by
    rcases hmem _ y h₁ with h₁ | ⟨i, hi, hp, -⟩ <;> rcases hmem _ y h₂ with h₂ | ⟨j, hj, hp', -⟩
    · exact disjoint_left.1 huv h₁ h₂
    · exact hnW h₁.1 hj
    · exact hnW h₂.1 hi
    · obtain rfl : i = j := by_contra fun hne => disjoint_left.1 (hx hne) hi hj
      obtain ⟨z, hz⟩ := hne' i true
      exact disjoint_left.1 huv (hp hz) (hp' hz)
  set S : Finset (Fin n) := Finset.univ.filter fun i =>
    ¬(side i true ⊆ W ∩ u ∧ side i false ⊆ W ∩ u) ∧ ¬(side i true ⊆ W ∩ v ∧ side i false ⊆ W ∩ v)
  have hall : ∀ y, y ∈ grow (W ∩ u) ∪ grow (W ∩ v) ∨ ∃ i ∈ S, y ∈ (x i).range := fun y => by
    by_cases hy : y ∈ W
    · exact .inl ((hcov hy).imp (fun h => .inl ⟨hy, h⟩) fun h => .inl ⟨hy, h⟩)
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 (not_not.1 hy)
    have hin : x i t ∈ e i '' strip (δ i) := ⟨(t, 0), mk_zero_mem_strip (hδ i) t, hcore i t⟩
    by_cases hiu : side i true ⊆ W ∩ u ∧ side i false ⊆ W ∩ u
    · exact .inl (.inl (.inr (mem_biUnion (show i ∈ _ from hiu) hin)))
    by_cases hiv : side i true ⊆ W ∩ v ∧ side i false ⊆ W ∩ v
    · exact .inl (.inr (.inr (mem_biUnion (show i ∈ _ from hiv) hin)))
    exact .inr ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hiu, hiv⟩, t, rfl⟩
  rcases S.eq_empty_or_nonempty with hS | hS
  · obtain ⟨y, -, hyu, hyv⟩ := isPreconnected_univ _ _ (hgrow (hW.inter hu)) (hgrow (hW.inter hv))
      (fun y _ => (hall y).resolve_right (by simp [hS]))
      (hxu.imp fun y hy => ⟨trivial, .inl hy⟩) (hxv.imp fun y hy => ⟨trivial, .inl hy⟩)
    exact disjoint_left.1 hdis hyu hyv
  obtain ⟨g, hgt, hodd⟩ := h S hS
  -- turn the bands so that their positive sides are in the first part
  have hsplit : ∀ i : S, (side i true ⊆ W ∩ u ∧ side i false ⊆ W ∩ v) ∨
      (side i true ⊆ W ∩ v ∧ side i false ⊆ W ∩ u) := fun ⟨i, hi⟩ => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hpart i true with h₁ | h₁ <;> rcases hpart i false with h₂ | h₂ <;> tauto
  set σ : S → Bool := fun i => decide (side i true ⊆ W ∩ u)
  set T := fun i : S => (fun q : ℝ × ℝ => e i (q.1, if σ i then q.2 else -q.2))
  have hT : ∀ i, IsAnnularBand (𝓡 2) (T i) := fun i => by
    cases hσ : σ i
    · simpa [T, hσ] using (he i).flip
    · simpa [T, hσ] using he i
  have hcl : (⋃ i ∈ S, (x i).range) = ⋃ i : S, (x i).range := by
    rw [iUnion_subtype]
  rw [hcl] at hodd
  refine Nat.not_even_iff_odd.2 hodd (even_ncard_inter_of_sides hT
    (fun i t => by simp [T, hcore]) (fun i => hδ i) (hgrow (hW.inter hu)) (hgrow (hW.inter hv)) hdis
    (fun i => ?_) (fun i => ?_) (disjoint_left.2 fun y hy hyS => ?_)
    (fun y ⟨_, hy⟩ => (hall y).resolve_right fun ⟨i, hi, hyi⟩ =>
      hy (mem_iUnion.2 ⟨⟨i, hi⟩, hyi⟩)) fun i => hgt i i.2)
  · rintro - ⟨q, ⟨-, hq⟩, rfl⟩
    rcases hsplit i with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact .inl (h₁ ⟨q,
        ⟨trivial, by simpa using hq⟩, by simp only [T, σ, decide_eq_true_eq, if_pos h₁]⟩)
    · have hσ : ¬side i true ⊆ W ∩ u := fun h₁' => by
        obtain ⟨z, hz⟩ := hne' i true
        exact disjoint_left.1 huv (h₁' hz) (h₁ hz)
      exact .inl (h₂ ⟨(q.1, -q.2), ⟨trivial, by simpa [neg_lt, and_comm] using hq⟩,
        by simp only [T, σ, decide_eq_true_eq, if_neg hσ]⟩)
  · rintro - ⟨q, ⟨-, hq⟩, rfl⟩
    rcases hsplit i with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact .inl (h₂ ⟨q,
        ⟨trivial, by simpa using hq⟩, by simp only [T, σ, decide_eq_true_eq, if_pos h₁]⟩)
    · have hσ : ¬side i true ⊆ W ∩ u := fun h₁' => by
        obtain ⟨z, hz⟩ := hne' i true
        exact disjoint_left.1 huv (h₁' hz) (h₁ hz)
      exact .inl (h₁ ⟨(q.1, -q.2), ⟨trivial, by simpa [neg_lt, and_comm] using hq⟩,
        by simp only [T, σ, decide_eq_true_eq, if_neg hσ]⟩)
  · obtain ⟨⟨i, hi⟩, hyi⟩ := mem_iUnion.1 hyS
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hy with hy | hy <;> rcases hmem _ y hy with hy' | ⟨j, hj, hp, hn⟩
    · exact hnW hy'.1 hyi
    · obtain rfl : j = i := by_contra fun hne => disjoint_left.1 (hx hne) hj hyi
      exact hi.1 ⟨hp, hn⟩
    · exact hnW hy'.1 hyi
    · obtain rfl : j = i := by_contra fun hne => disjoint_left.1 (hx hne) hj hyi
      exact hi.2 ⟨hp, hn⟩

/-- Disjoint circles with test circles are a cut system if, in some order, each meets its test
circle an odd number of times and that of no earlier circle oddly. -/
theorem isCutSystem_of_triangular [ConnectedSpace F] (o : ManifoldOrientation (𝓡 2) F) {n : ℕ}
    {x y : Fin n → SimpleClosedCurve (𝓡 2) F}
    (hx : Pairwise fun i j => Disjoint (x i).range (x j).range) (d : Fin n → ℕ)
    (ht : ∀ i j, d i ≤ d j → (x i).IsTransverse (y j))
    (hfin : ∀ i j, d i ≤ d j → ((x i).range ∩ (y j).range).Finite)
    (hodd : ∀ j, Odd ((x j).range ∩ (y j).range).ncard)
    (heven : ∀ i j, i ≠ j → d i ≤ d j → Even ((x i).range ∩ (y j).range).ncard) :
    IsCutSystem x := by
  classical
  refine isCutSystem_of_odd o hx fun S hS => ?_
  obtain ⟨j, hj, hmax⟩ := S.exists_max_image d hS
  refine ⟨y j, fun i hi => ht i j (hmax i hi), ?_⟩
  set t : Fin n → Set F := fun i => (x i).range ∩ (y j).range
  have hrest : ∀ T : Finset (Fin n), T ⊆ S.erase j →
      ((⋃ i ∈ T, t i).Finite ∧ Even (⋃ i ∈ T, t i).ncard) := fun T => by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hiT ih =>
      intro hsub
      obtain ⟨hne, hiS⟩ := Finset.mem_erase.1 (hsub (Finset.mem_insert_self i T))
      obtain ⟨hf, he⟩ := ih ((Finset.subset_insert i T).trans hsub)
      have hd : Disjoint (t i) (⋃ k ∈ T, t k) := disjoint_iUnion₂_right.2 fun k hk =>
        (hx (show i ≠ k from fun h => hiT (h ▸ hk))).mono inter_subset_left inter_subset_left
      rw [Finset.set_biUnion_insert]
      refine ⟨(hfin i j (hmax i hiS)).union hf, ?_⟩
      rw [ncard_union_eq hd (hfin i j (hmax i hiS)) hf]
      exact (heven i j hne (hmax i hiS)).add he
  obtain ⟨hf, he⟩ := hrest _ subset_rfl
  have hd : Disjoint (t j) (⋃ k ∈ S.erase j, t k) := disjoint_iUnion₂_right.2 fun k hk =>
    (hx (Finset.ne_of_mem_erase hk).symm).mono inter_subset_left inter_subset_left
  rw [iUnion_inter, iUnion_congr fun i => iUnion_inter _ _]
  show Odd (⋃ i ∈ S, t i).ncard
  rw [← Finset.insert_erase hj, Finset.set_biUnion_insert,
    ncard_union_eq hd (hfin j j le_rfl) hf]
  exact (hodd j).add_even he

end Canon
