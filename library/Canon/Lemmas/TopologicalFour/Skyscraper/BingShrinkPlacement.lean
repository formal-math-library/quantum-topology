/-
Placements from moves of a tree of folded tori.
-/
import Canon.Lemmas.TopologicalFour.Skyscraper.BingShrinkTree
import Canon.Lemmas.TopologicalFour.Skyscraper.DesignPlacement

/-!
# Placements from moves of a tree of folded tori

The nodes of a design own the stages of doubling between two cuts: a node of stage `n` owns tori
of the levels from `g n` to `g (n + 1)`, the last ones being its cut tori.  A move of the tree of
all these tori glues, node by node, to a placement, so the shrinking of folded trees makes late
cut tori small by placements which are the identity at early stages.

* `TopologicalFour.Skyscraper.exists_homeomorph_glue_move`: a move glued over one node;
* `TopologicalFour.Skyscraper.IsFoldedTree.exists_isPlacement`: the placements, in the form
  asked by `TopologicalFour.Skyscraper.exists_isPlacement_small`.

Route: homeomorphisms supported in disjoint tori, composed.
-/

noncomputable section

open Set Function Metric

namespace TopologicalFour.Skyscraper

variable {D X : Type*} [TopologicalSpace D] [MetricSpace X] {ι : ℕ → Type*}
  {parG : ∀ k, ι (k + 1) → ι k} {τ : ∀ k, ι k → AddCircle (1 : ℝ) × D → X}

omit [TopologicalSpace D] in
/-- A move glued over a family of tori which are disjoint on each level. -/
theorem exists_homeomorph_glue_move [∀ k, Finite (ι k)] {k l : ℕ} {E : ∀ j, ι j → X ≃ₜ X}
    (hE : IsTreeMove parG τ k l E) {a b : ℕ} (hab : a ≤ b) (U : ∀ j, Set (ι j))
    (hsub : ∀ j, a ≤ j → j < b → ∀ u ∈ U (j + 1), parG j u ∈ U j ∧
      range (τ (j + 1) u) ⊆ range (τ j (parG j u)))
    (hdisj : ∀ j, a ≤ j → j ≤ b → (U j).Pairwise fun u u' =>
      Disjoint (range (τ j u)) (range (τ j u')))
    (F : X ≃ₜ X) (hF : ∀ u ∈ U a, EqOn F (E a u) (range (τ a u))) :
    ∃ F' : X ≃ₜ X, EqOn F' F (⋃ u ∈ U a, range (τ a u))ᶜ ∧
      ∀ u ∈ U b, EqOn F' (E b u) (range (τ b u)) := by
  classical
  induction b, hab using Nat.le_induction with
  | base => exact ⟨F, eqOn_refl _ _, hF⟩
  | succ j haj ih =>
    obtain ⟨F', hF'a, hF'⟩ := ih (fun i h1 h2 => hsub i h1 (by omega))
      (fun i h1 h2 => hdisj i h1 (by omega))
    have hup : ∀ i, a ≤ i → i ≤ j + 1 → ∀ u ∈ U i,
        range (τ i u) ⊆ ⋃ v ∈ U a, range (τ a v) := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact fun _ u hu => subset_biUnion_of_mem (u := fun v => range (τ a v)) hu
      | succ i hi ih' =>
        intro hij u hu
        obtain ⟨hp, hsub'⟩ := hsub i hi (by omega) u hu
        exact hsub'.trans (ih' (by omega) _ hp)
    let S : ι (j + 1) → X ≃ₜ X := fun u => (E (j + 1) u).trans (E j (parG j u)).symm
    have hS : ∀ u x, x ∉ range (τ (j + 1) u) → S u x = x := fun u x hx => by
      simp only [S, Homeomorph.trans_apply, hE.coherent j u x hx, Homeomorph.symm_apply_apply]
    have hSin : ∀ u, MapsTo (S u) (range (τ (j + 1) u)) (range (τ (j + 1) u)) := fun u x hx => by
      by_contra hn
      have := hS u _ hn
      exact hn (by rw [(S u).injective this]; exact hx)
    have := Fintype.ofFinite (ι (j + 1))
    suffices hs : ∀ s : Finset (ι (j + 1)), (∀ u ∈ s, u ∈ U (j + 1)) →
        ∃ P : X ≃ₜ X, (∀ x, (∀ u ∈ s, x ∉ range (τ (j + 1) u)) → P x = x) ∧
          ∀ u ∈ s, EqOn P (S u) (range (τ (j + 1) u)) by
      obtain ⟨P, hP1, hP2⟩ := hs (Finset.univ.filter (· ∈ U (j + 1)))
        fun u hu => (Finset.mem_filter.1 hu).2
      refine ⟨P.trans F', fun x hx => ?_, fun u hu x hx => ?_⟩
      · rw [Homeomorph.trans_apply, hP1 x fun u hu hx' =>
          hx (hup (j + 1) (by omega) le_rfl u (Finset.mem_filter.1 hu).2 hx'), hF'a hx]
      · obtain ⟨hp, hsub'⟩ := hsub j haj (by omega) u hu
        rw [Homeomorph.trans_apply, hP2 u (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩) hx,
          hF' _ hp (hsub' (hSin u hx))]
        simp [S]
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact ⟨Homeomorph.refl X, fun _ _ => rfl, by simp⟩
    | @insert c s hc ih' =>
      obtain ⟨P, hP1, hP2⟩ := ih' fun u hu => hs u (Finset.mem_insert_of_mem hu)
      have hd : ∀ u ∈ s, Disjoint (range (τ (j + 1) c)) (range (τ (j + 1) u)) := fun u hu =>
        hdisj (j + 1) (by omega) le_rfl (hs c (Finset.mem_insert_self _ _))
          (hs u (Finset.mem_insert_of_mem hu)) (ne_of_mem_of_not_mem hu hc).symm
      refine ⟨P.trans (S c), fun x hx => ?_, fun u hu x hx => ?_⟩
      · rw [Homeomorph.trans_apply, hP1 x fun u hu => hx u (Finset.mem_insert_of_mem hu),
          hS c x (hx c (Finset.mem_insert_self _ _))]
      rcases Finset.mem_insert.1 hu with rfl | hu
      · rw [Homeomorph.trans_apply, hP1 x fun v hv => disjoint_left.1 (hd v hv) hx]
      · rw [Homeomorph.trans_apply, hP2 u hu hx, hS c]
        exact disjoint_right.1 (hd u hu) (hSin u hx)

variable [CompactSpace D] [T2Space D] {μ : D → ℝ} {o : D} {w : ℕ → Bool} {η : ℕ → ℝ}
  [∀ k, Finite (ι k)] [CompactSpace X]

/-- Shrinking of the folded tree of all stages, as placements of the cut tori of a design. -/
theorem IsFoldedTree.exists_isPlacement (hT : IsFoldedTree μ o w η parG τ) (hμ : Continuous μ)
    (hμI : ∀ x, μ x ∈ Icc (0 : ℝ) 1)
    (hsq : ∀ U : Set D, IsOpen U → o ∈ U →
      ∃ s : D ≃ₜ D, (∀ x ∈ {x | μ x = 0}, s x = x) ∧ MapsTo s {x | μ x = 1} U)
    (hw : ∀ k n, ∃ i, runCount w k n i = 0) {S : ℕ → Type*}
    {par : ∀ n, S n → DesignNode S n} {tor : ∀ n, S n → Set X} (g : ℕ → ℕ)
    (hg : StrictMono g) (slot : ∀ n, S n → ι (g (n + 1)))
    (hslot : ∀ n c, range (τ (g (n + 1)) (slot n c)) = tor n c)
    (Own : ∀ n, DesignNode S n → ∀ j, Set (ι j))
    (hstart : ∀ n c s, Own (n + 1) (c, s) (g (n + 1)) = {slot n c})
    (hend : ∀ n c, slot n c ∈ Own n (par n c) (g (n + 1)))
    (hpar : ∀ n v j, g n ≤ j → j < g (n + 1) → ∀ u ∈ Own n v (j + 1), parG j u ∈ Own n v j)
    (hdisj : ∀ n v j, g n ≤ j → j ≤ g (n + 1) → (Own n v j).Pairwise fun u u' =>
      Disjoint (range (τ j u)) (range (τ j u')))
    (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, M ≤ N ∧ ∃ P : ∀ n, DesignNode S n → X ≃ₜ X, IsPlacement par tor P ∧
      (∀ m < M, ∀ v, P m v = Homeomorph.refl X) ∧
      ∀ c, diam (placedTorus par P tor N c) < ε := by
  classical
  obtain ⟨E, l, hkl, hE, hsmall⟩ :=
    hT.exists_treeMove_small hμ hμI hsq hw (g M + 1) (half_pos hε)
  have hsub : ∀ j u, range (τ (j + 1) u) ⊆ range (τ j (parG j u)) := fun j u => by
    obtain ⟨b, hb, -⟩ := hT.folded j u
    rw [hb]
    exact range_comp_subset_range _ _
  let Good : ∀ n, DesignNode S n → (X ≃ₜ X) → Prop := fun n v F =>
    (n < M → F = Homeomorph.refl X) ∧
      ∀ c, par n c = v → EqOn F (E (g (n + 1)) (slot n c)) (tor n c)
  have early : ∀ {n}, n < M → ∀ v, Good n v (Homeomorph.refl X) := fun {n} hn v =>
    ⟨fun _ => rfl, fun c _ x _ => by
      rw [hE.before (g (n + 1)) (Nat.lt_succ_of_le (hg.monotone hn)) (slot n c)]⟩
  have finish : ∀ {n}, ∀ v (F' : X ≃ₜ X), ¬n < M →
      (∀ u ∈ Own n v (g (n + 1)), EqOn F' (E (g (n + 1)) u) (range (τ (g (n + 1)) u))) →
      Good n v F' := fun {n} v F' hn h =>
    ⟨fun h' => absurd h' hn, fun c hc => hslot n c ▸ h _ (hc ▸ hend n c)⟩
  have glue := fun n (v : DesignNode S n) => exists_homeomorph_glue_move hE
    (a := g n) (hg.monotone n.le_succ) (Own n v)
    (fun j h1 h2 u hu => ⟨hpar n v j h1 h2 u hu, hsub j u⟩) (hdisj n v)
  have step : ∀ n c s (F : X ≃ₜ X), Good n (par n c) F →
      ∃ F' : X ≃ₜ X, Good (n + 1) (c, s) F' ∧ EqOn F' F (tor n c)ᶜ := by
    intro n c s F hF
    by_cases hn : n + 1 < M
    · exact ⟨Homeomorph.refl X, early hn _, by rw [hF.1 (by omega)]; exact eqOn_refl _ _⟩
    obtain ⟨F', hF'1, hF'2⟩ := glue (n + 1) (c, s) F (by
      rw [hstart n c s]
      rintro u rfl
      rw [hslot n c]
      exact hF.2 c rfl)
    refine ⟨F', finish _ _ hn hF'2, hF'1.mono ?_⟩
    rw [hstart n c s]
    simp [hslot n c]
  have root : ∀ v, ∃ F', Good 0 v F' := by
    intro v
    by_cases hM : 0 < M
    · exact ⟨_, early hM v⟩
    obtain ⟨F', -, hF'2⟩ := glue 0 v (Homeomorph.refl X) fun u _ x _ => by
      rw [hE.before (g 0) (Nat.lt_succ_of_le (hg.monotone (Nat.zero_le M))) u]
    exact ⟨F', finish v F' hM hF'2⟩
  choose F₀ hF₀ using root
  choose F₁ hF₁ hF₁' using step
  let P' : ∀ n v, { F : X ≃ₜ X // Good n v F } := fun n =>
    Nat.rec (motive := fun n => ∀ v, { F : X ≃ₜ X // Good n v F })
      (fun v => ⟨F₀ v, hF₀ v⟩)
      (fun n ih v => ⟨F₁ n v.1 v.2 _ (ih (par n v.1)).2, hF₁ n v.1 v.2 _ _⟩) n
  refine ⟨max M l, le_max_left _ _, fun n v => (P' n v).1,
    fun n c s => hF₁' n c s _ (P' n (par n c)).2, fun m hm v => (P' m v).2.1 hm, fun c => ?_⟩
  show diam ((P' _ (par (max M l) c)).1 '' tor (max M l) c) < ε
  rw [((P' _ (par (max M l) c)).2.2 c rfl).image_eq, ← hslot]
  obtain ⟨a, ha⟩ := hT.exists_image_subset hE
    (show l ≤ g (max M l + 1) from (le_max_right M l).trans ((Nat.le_succ _).trans (hg.id_le _)))
    (slot (max M l) c)
  refine (diam_mono ha (Bornology.IsBounded.all _)).trans_lt
    ((diam_le_of_forall_dist_le (half_pos hε).le ?_).trans_lt (half_lt_self hε))
  rintro - ⟨-, ⟨z, rfl⟩, rfl⟩ - ⟨-, ⟨z', rfl⟩, rfl⟩
  exact (hsmall a z z').le

end TopologicalFour.Skyscraper

end
