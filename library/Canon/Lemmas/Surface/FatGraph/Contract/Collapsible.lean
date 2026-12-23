/-
Representatives with an invariant collapsible subgraph.
-/
import Canon.Lemmas.Surface.FatGraph.Contract.Circles
import Canon.Lemmas.Surface.FatGraph.Contract.Forest
import Canon.Lemmas.Surface.FatGraph.Contract.RemoveLoops

/-!
# Collapsing an invariant subgraph

A collapsible subgraph which a representative carries into itself, every other edge keeping a
letter outside of it, can be removed: its trees and all but one edge of each circle are
collapsed, and the monogons which are left are shrunk to punctures.

* `Surface.FatGraph.Represents.exists_collapse`: a representative on a smaller graph, with
  growth no larger.
-/

noncomputable section

open scoped Manifold
open Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
  {o : Manifold.Orientation (𝓡 2) S} {f : HomeoMod o (∅ : Set S)}

/-- A representative on a connected surface lives on a connected graph. -/
theorem Represents.exists_isWalk [PreconnectedSpace S] {g : FatMap G G} (h : Represents g f)
    (a b : G.Dart) : ∃ l, G.IsWalk a l b := by
  obtain ⟨θ, -⟩ := h
  have : PreconnectedSpace G.blowUp.Thickening :=
    ⟨by simpa [θ.symm.surjective.range_eq] using
      isPreconnected_range θ.symm.continuous⟩
  exact exists_isWalk_of_blowUp exists_isWalk_of_preconnectedSpace a b

/-- Deleting first what is carried into the deleted letters changes nothing. -/
theorem filter_flatMap_filter {α β : Type*} (φ : α → List β) (P : β → Bool) (Q : α → Bool)
    (l : List α) (h : ∀ a ∈ l, Q a = false → ∀ b ∈ φ a, P b = false) :
    (l.flatMap φ).filter P = ((l.filter Q).flatMap φ).filter P := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    cases hQ : Q a with
    | false =>
      rw [List.filter_cons_of_neg (by simp [hQ]), List.flatMap_cons, List.filter_append, ih',
        List.filter_eq_nil_iff.2 fun b hb => by simp [h a List.mem_cons_self hQ b hb],
        List.nil_append]
    | true =>
      rw [List.filter_cons_of_pos hQ, List.flatMap_cons, List.flatMap_cons, List.filter_append,
        List.filter_append, ih']

/-- **Collapsing an invariant subgraph.**  An invariant proper collapsible subgraph, such that
every other image leaves it, can be removed without raising the growth. -/
theorem Represents.exists_collapse [PreconnectedSpace S] {g : FatMap G G} (h : Represents g f)
    {A : Set G.Dart} (hA : G.IsCollapsible A) (hne : A.Nonempty) (huniv : A ≠ Set.univ)
    (hinv : g.IsInvariant A) (hoff : ∀ d ∉ A, ∃ e ∈ g.word d, e ∉ A) :
    ∃ (G' : FatGraph) (g' : FatMap G' G'), Represents g' f ∧ g'.growth ≤ g.growth ∧
      Nat.card G'.Dart < Nat.card G.Dart := by
  obtain ⟨d₀, hd₀⟩ := hne
  have hG : G.IsConnected := ⟨⟨d₀⟩, h.exists_isWalk⟩
  obtain ⟨L, hgen, hcirc, hF⟩ := hA.exists_circleEdges hG huniv
  set F : Set G.Dart := {d | d ∈ A ∧ d ∉ L ∧ G.τ d ∉ L} with hFdef
  have hFne : F ≠ Set.univ := fun e =>
    huniv (Set.eq_univ_of_forall fun d => (Set.eq_univ_iff_forall.1 e d).1)
  have hLA : ∀ c ∈ L, c ∈ A := fun c hc => by
    obtain ⟨C, hC, hc'⟩ := hgen c hc
    exact hC hc'.mem
  have hkept : ∀ d ∈ A, d ∉ F → d ∈ L ∨ G.τ d ∈ L := fun d hd hd' => by
    by_contra hcon
    push Not at hcon
    exact hd' ⟨hd, hcon⟩
  have hnotA : ∀ {d}, d ∉ A → d ∉ F := fun hd hd' => hd hd'.1
  -- the trees and all but one edge of each circle are collapsed
  obtain ⟨G', ι, q, hι, hrange, hιτ, hq, hfilter, hnext, hlift⟩ :=
    exists_nextContraction hG hF hFne
  have hzF : ∀ z, ι z ∉ F := fun z => (hrange _).2 ⟨z, rfl⟩
  have hmemq : ∀ z, ι z ∈ q.word z := fun z => by
    have := hfilter z ▸ List.mem_singleton_self (ι z)
    exact (List.mem_filter.1 this).1
  have hqA : ∀ z, ∀ y ∈ q.word z, y ≠ ι z → y ∈ A := by
    intro z y hy hyz
    by_contra hyA
    have : y ∈ [ι z] := by
      rw [← hfilter z]
      exact List.mem_filter.2 ⟨hy, by simpa using hnotA hyA⟩
    exact hyz (List.mem_singleton.1 this)
  have hnextL : ∀ z, ι z ∈ L → G'.next z = z := by
    intro z hz
    obtain ⟨C, hC, hc⟩ := hgen _ hz
    obtain ⟨j, hj, -⟩ := hnext z
    have hmem : ι (G'.next z) ∈ C := hj ▸ hc.iterate_mem (j + 1)
    rcases hkept _ (hC hmem) (hzF _) with k | k
    · obtain ⟨D, hD, hd⟩ := hgen _ k
      exact hι (hcirc _ k _ hz D C hD hC hd hc
        ⟨_, hd.mem, _, hmem, SameVertex.refl _ _⟩)
    · obtain ⟨D, hD, hd⟩ := hgen _ k
      have e := hcirc _ k _ hz D C hD hC hd hc ⟨_, hd.mem, _, hc.τ_mem hmem, SameVertex.refl _ _⟩
      rw [hj] at e
      exact absurd e (hc.τ_iterate_ne hG (fun e => huniv (Set.eq_univ_of_univ_subset (e ▸ hC)))
        (j + 1) 0)
  have himage : ∀ z, ι z ∈ A → ∀ e ∈ (g.comp q).word z, e ∈ A := by
    intro z hz e he
    rw [FatMap.comp_word] at he
    obtain ⟨y, hy, he⟩ := List.mem_flatMap.1 he
    exact hinv y (if hyz : y = ι z then hyz ▸ hz else hqA z y hy hyz) e he
  -- the images of the kept edges leave the collapsed forest
  have hkL : ∀ z, ι z ∈ L → ∃ x ∈ (g.comp q).word z, x ∉ F := by
    intro z hz
    by_contra hcon
    push Not at hcon
    have hloop : G'.SameVertex z (G'.τ z) := by
      have := sameVertex_τ_next z
      rw [hnextL z hz] at this
      exact this.symm
    have hw : G.IsWalk (q.base z) (q.word z) (q.base z) :=
      (q.isWalk z).congr_end (q.toWalkMap.sameVertex_base hloop).symm
    have hbal := hF.isBalanced (g.toWalkMap.isWalk_wordImage hw)
      fun e he => hcon e (mem_of_mem_reduce he)
    have hone := h.isBalanced_of_wordImage hw hbal (ι z)
    have hcount : ∀ y, y ∉ F → (q.word z).count y = [ι z].count y := fun y hy => by
      rw [← hfilter z, List.count_filter (by simpa using hy)]
    rw [hcount _ (hzF z), hcount _ (hιτ z ▸ hzF (G'.τ z))] at hone
    simp [(G.τ_ne (ι z)).symm] at hone
  obtain ⟨g₁, hg₁, hhom⟩ := hlift G' (g.comp q) fun z => by
    by_cases hzA : ι z ∈ A
    · rcases hkept _ hzA (hzF z) with k | k
      · exact hkL z k
      · obtain ⟨x, hx, hxF⟩ := hkL (G'.τ z) (hιτ z ▸ k)
        rw [(g.comp q).word_τ] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact ⟨y, List.mem_reverse.1 hy, fun hyF => hxF (hF.1 y hyF)⟩
    · obtain ⟨e, he, heA⟩ := hoff _ hzA
      rw [FatMap.comp_word]
      exact ⟨e, List.mem_flatMap.2 ⟨ι z, hmemq z, he⟩, hnotA heA⟩
  have hr₁ : Represents g₁ f := by
    obtain ⟨Φ, pb, P, hpw, hpb, hP, hhP⟩ := hq
    refine h.of_intertwined ⟨P, hP, hhP⟩ fun P' F₁ F₁' hP' hF₁ hF₁' => ?_
    obtain rfl := hP'.unique hP
    obtain ⟨M, hM⟩ := (g.comp q).exists_isBlowUpSpaceMap
    have hPb : q.IsBlowUpSpaceMap P' := ⟨pb, hpw, hpb, hP'⟩
    exact (hhom F₁' P' M hF₁' hPb hM).symm.trans (hPb.homotopic_comp hF₁ hM)
  -- what is left of the subgraph are monogons
  set L' : Set G'.Dart := {z | ι z ∈ L} with hL'
  have hon : ∀ z, G'.OnLoop L' z ↔ ι z ∈ A := fun z => by
    refine ⟨fun k => k.elim (hLA _) fun k => ?_, fun k => (hkept _ k (hzF z)).imp id fun k' => ?_⟩
    · have := hA.1 _ (hLA _ k)
      rwa [hιτ, G.τ_τ] at this
    · show ι (G'.τ z) ∈ L
      rwa [hιτ]
  have hcirclePath : ∀ z, ι z ∈ L → ∃ p, (∀ e ∈ p, e ∈ A) ∧ G.IsWalk (q.base z) p (ι z) := by
    intro z hz
    obtain ⟨p, r, hpr⟩ := List.append_of_mem (hmemq z)
    obtain ⟨w, hp, hw, -⟩ := isWalk_append.1 (hpr ▸ q.isWalk z)
    refine ⟨p, fun e he => ?_, hp.congr_end hw⟩
    by_cases hez : e = ι z
    · exact hez ▸ hLA _ hz
    · exact hqA z e (hpr ▸ List.mem_append_left _ he) hez
  have hstart : ∀ {z u} {p : List G.Dart}, ι z ∈ L → G.IsSpecial A u →
      (∀ e ∈ p, e ∈ A) → G.IsWalk u p (ι z) →
      ∀ C ⊆ A, G.IsCircleGenerator C (ι z) → ∃ d ∈ C, G.SameVertex u d :=
    fun hz hu hpA hp C hC hc => (hA.mem_circle hG huniv hC hc.isPeripheralCircle hu hp.reduce
      (isReduced_reduce _) (fun e he => hpA e (mem_of_mem_reduce he))
      ⟨_, hc.mem, SameVertex.refl _ _⟩).1
  have hnm : ∀ z ∈ L', z ∉ G'.marked := by
    intro z hz hzm
    obtain ⟨C, hC, hc⟩ := hgen _ hz
    obtain ⟨p, hpA, hp⟩ := hcirclePath z hz
    have hm := q.base_mem_marked z hzm
    obtain ⟨d, hd, hud⟩ := hstart hz (Or.inl hm) hpA hp C hC hc
    exact hc.2.1 d hd (hud.mem_marked.1 hm)
  have hinj : ∀ z ∈ L', ∀ w ∈ L', G'.SameVertex z w → z = w := by
    intro z hz w hw hzw
    obtain ⟨C, hC, hc⟩ := hgen _ hz
    obtain ⟨D, hD, hd⟩ := hgen _ hw
    obtain ⟨p, hpA, hp⟩ := hcirclePath z hz
    obtain ⟨r, hrA, hr⟩ := hcirclePath w hw
    have hwalk : G.IsWalk (ι z) (G.revWalk p ++ r) (ι w) :=
      hp.revWalk.append (hr.congr_start (q.toWalkMap.sameVertex_base hzw))
    obtain ⟨d, hdD, hzd⟩ := hstart hw
      (Or.inr ⟨C, hC, hc.isPeripheralCircle, _, hc.mem, SameVertex.refl _ _⟩)
      (fun e he => by
        rcases List.mem_append.1 he with he | he
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
          exact hA.1 x (hpA x (List.mem_reverse.1 hx))
        · exact hrA e he) hwalk D hD hd
    exact hι (hcirc _ hz _ hw C D hC hD hc hd ⟨_, hc.mem, d, hdD, hzd⟩)
  obtain ⟨d₁, hd₁⟩ := (Set.ne_univ_iff_exists_notMem _).1 huniv
  obtain ⟨z₁, rfl⟩ := (hrange d₁).1 (hnotA hd₁)
  have hσ : ∀ z ∈ L', G'.σ z ≠ G'.τ z := by
    intro z hz hστ
    have hτ : G'.σ (G'.τ z) = z := hnextL z hz
    have hfix : ∀ {a b}, G'.SameVertex a b → (a = z ∨ a = G'.τ z) → (b = z ∨ b = G'.τ z) := by
      intro a b hab ha
      obtain ⟨i, rfl⟩ := hab.exists_nat_pow_eq
      clear hab
      induction i with
      | zero => exact ha
      | succ i ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with e | e <;> rw [e]
        exacts [Or.inr hστ, Or.inl hτ]
    have hwalk : ∀ (l : List G'.Dart) a b, G'.IsWalk a l b → (a = z ∨ a = G'.τ z) →
        (b = z ∨ b = G'.τ z) := by
      intro l
      induction l with
      | nil => exact fun a b hw ha => hfix hw ha
      | cons x l ih =>
        intro a b hw ha
        refine ih _ b hw.2 ?_
        rcases hfix hw.1 ha with rfl | rfl
        exacts [Or.inr rfl, Or.inl (G'.τ_τ z)]
    obtain ⟨l, hl⟩ := hr₁.exists_isWalk z z₁
    refine hd₁ ((hon z₁).1 ?_)
    rcases hwalk l z z₁ hl (Or.inl rfl) with rfl | rfl
    exacts [Or.inl hz, onLoop_τ_iff.2 (Or.inl hz)]
  have hL : G'.IsMonogonSet L' := ⟨fun z hz => hnextL z hz, hnm, hinj, hσ⟩
  have hword : ∀ z, ι z ∉ A →
      ((g₁.word z).map ι).filter (fun x => x ∉ A) = (g.word (ι z)).filter fun x => x ∉ A := by
    intro z hz
    have hfz : (q.word z).filter (fun x => decide (x ∉ F)) = [ι z] := by convert hfilter z
    rw [hg₁, List.filter_filter, FatMap.comp_word]
    refine (List.filter_congr (q := fun x => decide (x ∉ A)) fun x _ => ?_).trans ?_
    · by_cases hx : x ∈ A
      · simp [hx]
      · simp [hx, hnotA hx]
    rw [filter_flatMap_filter g.word (fun x => decide (x ∉ A)) (fun x => decide (x ∉ F))
      (q.word z) fun a _ ha b hb => by
        have haF : a ∈ F := by simpa using ha
        simpa using hinv a haF.1 b hb, hfz]
    simp
  have hg : g₁.IsLoopInvariant L' := by
    refine hr₁.isLoopInvariant hL (fun b hb e he => (hon e).2 ?_) fun z hz => ?_
    · have : ι e ∈ (g₁.word b).map ι := List.mem_map_of_mem he
      rw [hg₁] at this
      exact himage b (hLA _ hb) _ (List.mem_filter.1 this).1
    · rw [hon] at hz
      obtain ⟨e, he, heA⟩ := hoff _ hz
      have : e ∈ ((g₁.word z).map ι).filter fun x => x ∉ A := by
        rw [hword z hz]
        exact List.mem_filter.2 ⟨he, decide_eq_true heA⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_filter.1 this).1
      exact ⟨x, hx, fun k => heA ((hon x).1 k)⟩
  refine ⟨_, g₁.capMap hL hg, hr₁.capMap hL hg, ?_, ?_⟩
  · refine FatMap.growth_le_of_word_filter (g := g) (ι := fun x => ι x.1)
      (hι.comp Subtype.val_injective) (fun x => decide (x ∉ A)) fun x => ?_
    have hx : ι x.1 ∉ A := fun k => x.2 ((hon _).2 k)
    rw [← hword x.1 hx]
    show ((g₁.capLetters hL x).map (ι ∘ Subtype.val)) = _
    rw [← List.map_map, (g₁.isLetterDeletion_capLetters hL).map_word, List.filter_map]
    congr 1
    refine List.filter_congr fun a _ => ?_
    refine decide_eq_decide.2 ⟨?_, fun k => ⟨⟨a, fun k' => k ((hon a).1 k')⟩, rfl⟩⟩
    rintro ⟨y, rfl⟩ k
    exact y.2 ((hon _).2 k)
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_lt_of_injective_of_notMem (fun x : (G'.capLoops hL).Dart => ι x.1)
      (hι.comp Subtype.val_injective) (b := d₀) fun ⟨x, hx⟩ =>
        x.2 ((hon _).2 (show ι x.1 ∈ A by rwa [show ι x.1 = d₀ from hx]))

end FatGraph

end Surface

end
