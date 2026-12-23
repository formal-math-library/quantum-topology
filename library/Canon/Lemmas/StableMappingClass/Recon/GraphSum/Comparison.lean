/-
Sums over stable graphs are the sums given by recursion on the edges.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.SmoothGraph
import Canon.Lemmas.StableMappingClass.Recon.GraphCut.Sum
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.CutTerm
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.GlueFacts
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.Translation

/-!
# Sums over graphs by recursion

Each of the `N + 1` edges of a graph cuts it into smaller pieces, and the term of the graph pushes
forward to the push-forward from the node of the product of the pushed terms of the pieces.  So
the weighted sums over the graphs with `N` edges satisfy the recursion of `graphCoeff`.

Route: classes of colours with a power of `ψ` above the dimension vanish, so the colours of the
pieces may be cut off as for the whole graph.

## Main results

* `StableMappingClass.Recon.graphCoeff_eq_sum`: the comparison.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli Finset

noncomputable section

namespace StableMappingClass.Recon

/-- The dimensions of the vertices of a graph are at most that of the graph. -/
theorem three_mul_genus_add_valence_le {g n : ℕ} (Γ : StableGraph g n)
    (w : Fin Γ.numVertices) : 3 * Γ.genus w + Γ.valence w ≤ 3 * g + n := by
  have h1 := Finset.sum_erase_add Finset.univ (fun v => 3 * Γ.genus v + Γ.valence v)
    (Finset.mem_univ w)
  have h2 : (Finset.univ.erase w).card * 3 ≤
      ∑ v ∈ Finset.univ.erase w, (3 * Γ.genus v + Γ.valence v) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun v _ => by
      have := Γ.two_lt_valence v
      omega
  rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin] at h2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Γ.sum_valence] at h1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  have := Γ.genus_eq
  have := Γ.numVertices_pos
  omega

/-- A cross product of weighted sums. -/
theorem pairClass_sum_smul {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y] {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (w : ι → ℂ) (w' : κ → ℂ) (a : ι → ComplexCohomology X)
    (b : κ → ComplexCohomology Y) :
    pairClass (∑ i ∈ s, w i • a i) (∑ j ∈ t, w' j • b j) =
      ∑ i ∈ s, ∑ j ∈ t, (w i * w' j) • pairClass (a i) (b j) := by
  simp only [pairClass, map_sum, map_smul, Finset.sum_mul_sum, smul_mul_smul_comm]

variable {M : ModuliIntersectionData.{1}} {r : ℕ}
  {c : ∀ g n, (Fin n → ℕ × Fin r) → ComplexCohomology (M.space g n)}

/-- Larger pieces allow more colours. -/
theorem nodeIndex_subset {g n g' n' : ℕ} (h : 3 * g' + n' ≤ 3 * g + n) :
    nodeIndex g' n' r ⊆ nodeIndex g n r :=
  Finset.product_subset_product (Finset.range_subset_range.2 (by omega)) Finset.Subset.rfl

/-- The colours with too high a power may be left out. -/
theorem colouredTerm_eq_nodeIndex
    (hvan : ∀ g m, 2 < 2 * g + m → ∀ (q : Fin m → ℕ × Fin r) a,
      3 * g + m - 2 ≤ (q a).1 → c g m q = 0) (E : ℕ × Fin r → ℕ × Fin r → ℂ) {g n : ℕ}
    (Γ : StableGraph g n) {S : Finset (ℕ × Fin r)} (hS : nodeIndex g n r ⊆ S)
    (p : Fin n → ℕ × Fin r) :
    colouredTerm c E Γ S p = colouredTerm c E Γ (nodeIndex g n r) p :=
  colouredTerm_eq_of_subset c E Γ hS p fun w q a hqa =>
    hvan _ _ (Γ.two_lt_valence w) q a (by
      have := three_mul_genus_add_valence_le Γ w
      simp only [nodeIndex, mem_product, mem_range, mem_univ, and_true, not_lt] at hqa
      omega)

variable (H : IntersectionFacts M) (G : GraphGlueFacts M) (hc : IsColouredFamily c)
  (hvan : ∀ g m, 2 < 2 * g + m → ∀ (q : Fin m → ℕ × Fin r) a,
    3 * g + m - 2 ≤ (q a).1 → c g m q = 0)
  (E : ℕ × Fin r → ℕ × Fin r → ℂ)

include H in
/-- The graph without edges. -/
theorem sum_noEdge_eq {g n : ℕ} (h : 2 < 2 * g + n) (S : Finset (ℕ × Fin r))
    (p : Fin n → ℕ × Fin r) (β : StableGraph g n → ComplexCohomology (M.space g n))
    (hβ : ∀ Γ : StableGraph g n, Γ.numEdges = 0 → IsPushforward (M.glueGraph Γ)
      (M.productIntegral Γ.genus Γ.valence) (M.integral g n) (colouredTerm c E Γ S p) (β Γ)) :
    ∑ Γ : StableGraph g n with Γ.numEdges = 0, (Γ.weight : ℂ) • β Γ = c g n p := by
  classical
  rw [Finset.sum_eq_single (smoothGraph g n h)]
  rotate_left
  · exact fun Γ hΓ hne => absurd (eq_smoothGraph h Γ (Finset.mem_filter.1 hΓ).2) hne
  · exact fun h' => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ (smoothGraph g n h),
      show (smoothGraph g n h).numEdges = 0 from rfl⟩) h'
  rw [show ((smoothGraph g n h).weight : ℂ) = 1 by simp [StableGraph.weight, smoothGraph],
    one_smul]
  let f : (smoothGraph g n h).Slot → ℕ × Fin r := Sum.elim p fun z => z.1.elim0
  have hterm : colouredTerm c E (smoothGraph g n h) S p =
      colouredClass c (smoothGraph g n h) f := by
    rw [colouredTerm, Finset.sum_eq_single f]
    · rw [show colouredWeight E (smoothGraph g n h) f = 1 from
        Finset.prod_eq_one fun z _ => Fin.elim0 (show Fin 0 from z), one_smul]
    · intro f' hf' hne
      rw [mem_colourings] at hf'
      refine absurd (funext fun z => ?_) hne
      rcases z with l | z
      · exact hf'.1 l
      · exact Fin.elim0 (show Fin 0 from z.1)
    · refine fun h' => absurd ((mem_colourings (smoothGraph g n h)).2 ⟨fun l => ?_, fun z => ?_⟩) h'
      · exact Sum.elim_inl p (fun z : Fin 0 × Bool => z.1.elim0) l
      · exact Fin.elim0 (show Fin 0 from z.1)
  let w₀ : Fin (smoothGraph g n h).numVertices := ⟨0, one_pos⟩
  have hclass : colouredClass c (smoothGraph g n h) f = ComplexCohomology.pullback
      ⟨fun x : ∀ w, M.space ((smoothGraph g n h).genus w) ((smoothGraph g n h).valence w) => x w₀,
        continuous_apply w₀⟩ (c g _ (f ∘ (smoothGraph g n h).slot w₀)) := by
    show (List.ofFn fun w : Fin 1 => _).prod = _
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_singleton]
    rfl
  have hb := hβ (smoothGraph g n h) rfl
  rw [hterm, hclass] at hb
  exact H.eq_of_isPushforward_one (ns := (smoothGraph g n h).valence) h (valence_smoothGraph h)
    (f ∘ (smoothGraph g n h).slot w₀) p (fun a => congrArg f (slot_smoothGraph h w₀ a))
    (M.glueGraph (smoothGraph g n h))
    (fun x => H.glueGraph_of_noEdge g n (smoothGraph g n h) rfl x) (fun m σ => c g m σ) hb

include H G hc hvan in
/-- **The sums over graphs with `N` edges satisfy the recursion.** -/
theorem graphCoeff_eq_sum : ∀ (N g n : ℕ), 2 < 2 * g + n → ∀ (S : Finset (ℕ × Fin r)),
    nodeIndex g n r ⊆ S → ∀ (p : Fin n → ℕ × Fin r)
    (β : StableGraph g n → ComplexCohomology (M.space g n)),
    (∀ Γ : StableGraph g n, Γ.numEdges = N → IsPushforward (M.glueGraph Γ)
      (M.productIntegral Γ.genus Γ.valence) (M.integral g n) (colouredTerm c E Γ S p) (β Γ)) →
    graphCoeff M E c N g n p = ∑ Γ : StableGraph g n with Γ.numEdges = N, (Γ.weight : ℂ) • β Γ := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro g n h S hS p β hβ
    rcases N with _ | N
    · rw [graphCoeff_zero, sum_noEdge_eq H E h S p β hβ]
    set S₀ := nodeIndex g n r
    choose bs hbs using fun (g' n' : ℕ) (L : StableGraph g' n') (q : Fin n' → ℕ × Fin r) =>
      G.exists_isPushforward g' n' L (colouredTerm c E L S₀ q)
    -- the pieces
    have hsum : ∀ g' n' (a : ℕ), a ≤ N → 2 < 2 * g' + n' → 3 * g' + n' ≤ 3 * g + n →
        ∀ q : Fin n' → ℕ × Fin r, graphCoeff M E c a g' n' q =
          ∑ L : StableGraph g' n' with L.numEdges = a, (L.weight : ℂ) • bs g' n' L q :=
      fun g' n' a ha h' hd q => ih a (by omega) g' n' h' S₀ (nodeIndex_subset hd) q _
        fun L _ => hbs g' n' L q
    let K : ∀ s : Split g n, StableGraph s.genusFst (s.legs.card + 1) →
        StableGraph s.genusSnd (s.legsᶜ.card + 1) → ComplexCohomology (M.space g n) := fun s L R =>
      if L.numEdges + R.numEdges = N then ∑ x ∈ S₀, ∑ y ∈ S₀, E x y • splitPush M s (pairClass
        (bs _ _ L (Fin.snoc (fun i => p (s.label (.inl i))) x))
        (bs _ _ R (Fin.snoc (fun i => p (s.label (.inr i))) y))) else 0
    let K' : ∀ z : {g' : Fin g // (g' : ℕ) + 1 = g}, StableGraph (z.1 : ℕ) (n + 2) →
        ComplexCohomology (M.space g n) := fun z L =>
      if L.numEdges = N then ∑ x ∈ S₀, ∑ y ∈ S₀, E x y • loopPush M z.2
        (bs _ _ L (Fin.snoc (Fin.snoc p x : Fin (n + 1) → ℕ × Fin r) y)) else 0
    have hfilter : ∀ {g' n' a : ℕ} (F : StableGraph g' n' → ComplexCohomology (M.space g n)),
        ∑ L : StableGraph g' n' with L.numEdges = a, F L =
          ∑ L : StableGraph g' n', if L.numEdges = a then F L else 0 :=
      fun F => Finset.sum_filter _ _
    -- each edge of a graph with `N + 1` edges gives the push-forward of that graph
    have hcut := Cut.sum_weight_smul_sum_edges
      (fun (Γ : StableGraph g n) (_ : Fin Γ.numEdges) => if Γ.numEdges = N + 1 then β Γ else 0)
      K K' (fun Γ e s L R d => by
        have hE := Fintype.card_of_bijective d.bijective_edge
        simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hE
        by_cases hN : L.numEdges + R.numEdges = N
        swap
        · simp only [K, if_neg hN]
          exact if_neg (by omega)
        simp only [K, if_pos hN]
        rw [if_pos (by omega)]
        obtain ⟨cut, hfst, hsnd, hpush⟩ := G.sep g n Γ e s L R d
        have hb := hβ Γ (by omega)
        rw [colouredTerm_eq_nodeIndex hvan E Γ hS p,
          colouredTerm_sepCut d cut hfst hsnd hc E] at hb
        refine IsPushforward.unique (H.eq_zero_of_integral_mul g n h) hb
          (IsPushforward.sum fun x _ => IsPushforward.sum fun y _ => IsPushforward.smul _ ?_)
        exact hpush _ _ _ _ (isEvenClass_colouredTerm E L hc _ _)
          (isEvenClass_colouredTerm E R hc _ _) (hbs _ _ L _) (hbs _ _ R _))
      (fun Γ e z L d => by
        have hE := Fintype.card_of_bijective d.bijective_edge
        simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hE
        by_cases hN : L.numEdges = N
        swap
        · simp only [K', if_neg hN]
          exact if_neg (by omega)
        simp only [K', if_pos hN]
        rw [if_pos (by omega)]
        obtain ⟨cut, hcomp, hpush⟩ := G.loop g n Γ e z L d
        have hb := hβ Γ (by omega)
        rw [colouredTerm_eq_nodeIndex hvan E Γ hS p, colouredTerm_loopCut d cut hcomp hc E] at hb
        refine IsPushforward.unique (H.eq_zero_of_integral_mul g n h) hb
          (IsPushforward.sum fun x _ => IsPushforward.sum fun y _ => IsPushforward.smul _ ?_)
        exact hpush _ _ (isEvenClass_colouredTerm E L hc _ _) (hbs _ _ L _))
    have hleft : ∑ Γ : StableGraph g n, (Γ.weight : ℂ) •
        ∑ _e : Fin Γ.numEdges, (if Γ.numEdges = N + 1 then β Γ else 0) =
        ((N : ℂ) + 1) • ∑ Γ : StableGraph g n with Γ.numEdges = N + 1, (Γ.weight : ℂ) • β Γ := by
      rw [hfilter, Finset.smul_sum]
      refine Finset.sum_congr rfl fun Γ _ => ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      split_ifs with hΓ
      · rw [hΓ, ← Nat.cast_smul_eq_nsmul ℂ, smul_comm]
        push_cast
        rfl
      · rw [smul_zero, smul_zero, smul_zero]
    have hsplit : ∀ s : Split g n, ∑ L, ∑ R, ((L.weight : ℂ) * R.weight) • K s L R =
        splitPush M s (∑ a : Fin (N + 1), ∑ x ∈ S₀, ∑ y ∈ S₀, E x y • pairClass
          (graphCoeff M E c (a : ℕ) s.genusFst (s.legs.card + 1)
            (Fin.snoc (fun i => p (s.label (.inl i))) x))
          (graphCoeff M E c (N - a) s.genusSnd (s.legsᶜ.card + 1)
            (Fin.snoc (fun i => p (s.label (.inr i))) y))) := by
      intro s
      have hdim := s.genus_eq
      have hcard := s.card_add_card_compl
      have hf := s.stable_fst
      have hs' := s.stable_snd
      simp only [hsum _ _ _ (Nat.le_of_lt_succ (Fin.isLt _)) hf (by omega),
        hsum _ _ _ (Nat.sub_le N _) hs' (by omega), pairClass_sum_smul, map_sum, map_smul,
        Finset.smul_sum, smul_smul, hfilter]
      symm
      calc _ = ∑ a : Fin (N + 1), ∑ L, ∑ R,
            (if L.numEdges = (a : ℕ) then if R.numEdges = N - a then
              ((L.weight : ℂ) * R.weight) • ∑ x ∈ S₀, ∑ y ∈ S₀, E x y • splitPush M s (pairClass
                (bs _ _ L (Fin.snoc (fun i => p (s.label (.inl i))) x))
                (bs _ _ R (Fin.snoc (fun i => p (s.label (.inr i))) y))) else 0 else 0) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
            refine Finset.sum_congr rfl fun L _ => ?_
            split_ifs with hL
            · rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
              refine Finset.sum_congr rfl fun R _ => ?_
              split_ifs with hR
              · simp only [Finset.smul_sum, smul_smul, mul_comm (E _ _)]
              · simp only [Finset.sum_const_zero]
            · simp only [Finset.sum_const_zero]
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun L _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun R _ => ?_
            simp only [K]
            split_ifs with hN
            · rw [Finset.sum_eq_single (⟨L.numEdges, by omega⟩ : Fin (N + 1))]
              · rw [if_pos rfl, if_pos (show R.numEdges = N - L.numEdges by omega),
                  Finset.smul_sum]
              · intro a _ ha
                exact if_neg fun h' => ha (Fin.ext h'.symm)
              · simp
            · refine (Finset.sum_eq_zero fun a _ => ?_).trans (smul_zero _).symm
              split_ifs with hL hR
              · exact absurd (by have := a.isLt; omega) hN
              all_goals rfl
    have hloop : ∀ z : {g' : Fin g // (g' : ℕ) + 1 = g}, ∑ L, (L.weight : ℂ) • K' z L =
        loopPush M z.2 (∑ x ∈ S₀, ∑ y ∈ S₀, E x y • graphCoeff M E c N (z.1 : ℕ) (n + 2)
          (Fin.snoc (Fin.snoc p x : Fin (n + 1) → ℕ × Fin r) y)) := by
      intro z
      have := z.2
      simp only [hsum _ _ N le_rfl (show 2 < 2 * (z.1 : ℕ) + (n + 2) by omega) (by omega),
        map_sum, map_smul, Finset.smul_sum, smul_smul, hfilter]
      symm
      rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun L _ => ?_
      simp only [K']
      split_ifs with hL
      · simp only [Finset.smul_sum, smul_smul, mul_comm (E _ _)]
      · simp only [Finset.sum_const_zero, smul_zero]
    rw [hleft] at hcut
    rw [graphCoeff, boundaryPush,
      inv_smul_eq_iff₀ (by exact_mod_cast Nat.succ_ne_zero N : ((N : ℂ) + 1) ≠ 0), smul_add, hcut]
    simp only [hsplit, hloop, pairClass]
    rfl

end StableMappingClass.Recon
