/-
The fibre integrals of a graph with one marked edge collapsing at an interior point.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricFaces.GraphIntegral

/-!
# A marked edge

Let `n ≥ 2` be even, let the edges carry a symmetric form of degree `n` and one of them, the mark,
a symmetric form of degree `m'`.  If some point has at most two edges, the integrals add up to zero
over the positions of the mark: the reflection exchanges the two marks at such a point.

## Main definitions

* `QuantisationTheory.BVBFV.markedEdgeValue`: the product with one edge marked.

## Main results

* `QuantisationTheory.BVBFV.markedEdgeValue_perm`: only the multiset of the other edges counts.
* `QuantisationTheory.BVBFV.sum_integral_markedEdgeValue_eq_zero`: **the marks add up to zero.**
* `QuantisationTheory.BVBFV.markedEdgeValue_eq_zero_of_lt`: vanishing by degree.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Module MeasureTheory
open scoped Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n j q m' : ℕ}

/-- The product of the edge `e` with the marked form and of the others with the edge form, on
base vectors and the frame. -/
def markedEdgeValue
    (μ : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin m']→L[ℝ] ℝ)
    (α : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ)
    (e : Fin (j + 2) × Fin (j + 2)) (others : List (Fin (j + 2) × Fin (j + 2)))
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) (ε : ℝ) (u : ConfigurationVector n j 1) : ℝ :=
  wedgeValue (⟨m', edgeTerm μ ε u e⟩ :: edgeList α ε u others)
    (Fin.append (fun i => ((v i, 0) : InteriorSpace n j)) fun i => (0, interiorFrame n j i))

variable {μ : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin m']→L[ℝ] ℝ}
  {δ' : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin m']→L[ℝ] ℝ}
  {α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
  {δ : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin n]→L[ℝ] ℝ}

/-- The other edges may be reordered. -/
theorem markedEdgeValue_perm (hn : Even n) (e : Fin (j + 2) × Fin (j + 2))
    {l l' : List (Fin (j + 2) × Fin (j + 2))} (h : l.Perm l')
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    markedEdgeValue μ α e l v = markedEdgeValue μ α e l' v := by
  funext ε u
  refine (wedgeValue_cons_congr (c := 1) _ (degreeSum_perm (h.map _)) (fun M w => ?_) _).trans
    (one_mul _)
  rw [one_mul]
  exact wedgeValue_edgeList_perm hn h ε u w

/-- An edge of a product and a moved point at which it is the only edge. -/
theorem move_eq_smul {w : Fin (j + 2)} {e e₁ : Fin (j + 2) × Fin (j + 2)} (he : e.1 ≠ e.2)
    (h : e = e₁ ∨ e.1 ≠ w ∧ e.2 ≠ w) (ε : ℝ) (u : ConfigurationVector n j 1) :
    ∃ c : ℝ, (if e.2 = w then interiorRelative ε u e₁.2 - interiorRelative ε u e₁.1 else 0) -
        (if e.1 = w then interiorRelative ε u e₁.2 - interiorRelative ε u e₁.1 else 0) =
      c • (interiorRelative ε u e.2 - interiorRelative ε u e.1) := by
  rcases h with rfl | ⟨h1, h2⟩
  · by_cases h1 : e.1 = w
    · refine ⟨-1, ?_⟩
      rw [if_pos h1, if_neg fun h2 => he (h1.trans h2.symm), zero_sub, neg_one_smul]
    · by_cases h2 : e.2 = w
      · exact ⟨1, by rw [if_pos h2, if_neg h1, sub_zero, one_smul]⟩
      · exact ⟨0, by simp [h1, h2]⟩
  · exact ⟨0, by simp [h1, h2]⟩

/-- **At most one edge at a point**: every marking vanishes. -/
theorem markedEdgeValue_eq_zero_of_single (hμ : IsSymmetricEdgeForm μ δ')
    (hα : IsSymmetricEdgeForm α δ) (hj : 1 ≤ j) {w : Fin (j + 2)}
    {e e₁ : Fin (j + 2) × Fin (j + 2)} {others : List (Fin (j + 2) × Fin (j + 2))}
    (he₁ : e₁.1 ≠ e₁.2)
    (h : ∀ f ∈ e :: others, f.1 ≠ f.2 ∧ (f = e₁ ∨ f.1 ≠ w ∧ f.2 ≠ w)) {ε : ℝ} (hε : ε ≠ 0)
    {u : ConfigurationVector n j 1} (hu : Injective (interiorRelative ε u))
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) : markedEdgeValue μ α e others v ε u = 0 := by
  refine wedgeValue_eq_zero_of_moving hε hj hu w
    (x := interiorRelative ε u e₁.2 - interiorRelative ε u e₁.1)
    (sub_ne_zero.2 (hu.ne he₁.symm)) (fun b hb => Or.inr ?_) v
  rcases List.mem_cons.1 hb with rfl | hb
  · obtain ⟨h1, h2⟩ := h e List.mem_cons_self
    exact ⟨m', μ, hμ.radial, e, rfl, h1, move_eq_smul h1 h2 ε u⟩
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hb
    obtain ⟨h1, h2⟩ := h f (List.mem_cons_of_mem _ hf)
    exact ⟨n, α, hα.radial, f, rfl, h1, move_eq_smul h1 h2 ε u⟩

/-- **The mark away from a point with two edges**: its integral vanishes. -/
theorem integral_markedEdgeValue_eq_zero_of_away (hn : Even n) (hμ : IsSymmetricEdgeForm μ δ')
    (hα : IsSymmetricEdgeForm α δ) (hj : 1 ≤ j) {w : Fin (j + 2)}
    {e e₁ e₂ : Fin (j + 2) × Fin (j + 2)} {others : List (Fin (j + 2) × Fin (j + 2))}
    (he : e.1 ≠ e.2 ∧ e.1 ≠ w ∧ e.2 ≠ w) (he₁ : e₁.1 ≠ e₁.2) (hv₁ : e₁.1 = w ∨ e₁.2 = w)
    (he₂ : e₂.1 ≠ e₂.2) (hv₂ : e₂.1 = w ∨ e₂.2 = w)
    (hothers : ∀ f ∈ others, f.1 ≠ f.2 ∧ f.1 ≠ w ∧ f.2 ≠ w)
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1)))
    (hint : ∀ ε : ℝ, ε * ε = 1 →
      IntegrableOn (markedEdgeValue μ α e (e₁ :: e₂ :: others) v ε) (interiorDomain ε)) :
    (∫ u in interiorDomain 1, markedEdgeValue μ α e (e₁ :: e₂ :: others) v 1 u) -
      ∫ u in interiorDomain (-1), markedEdgeValue μ α e (e₁ :: e₂ :: others) v (-1) u = 0 := by
  obtain ⟨a, ha, s, t, -, h₁⟩ := exists_edge_towards (n := n) he₁ hv₁
  obtain ⟨c, hc, s', t', -, h₂⟩ := exists_edge_towards (n := n) he₂ hv₂
  have hL : ∀ ε u, ∀ b ∈ (⟨m', edgeTerm μ ε u e⟩ :: edgeList α ε u others :
      List (HomForm (InteriorSpace n j))), ∃ (p : ℕ) (θ : EuclideanSpace ℝ (Fin (n + 1)) →
        (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin p]→L[ℝ] ℝ),
      (∀ w, w ≠ 0 → ∀ (v : Fin p → EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanSpace ℝ (Fin (n + 1))) (i : Fin p) (c : ℝ), v i = (0, c • w) → θ w v = 0) ∧
      ∃ e : Fin (j + 2) × Fin (j + 2),
        b = ⟨p, edgeTerm θ ε u e⟩ ∧ e.1 ≠ e.2 ∧ e.1 ≠ w ∧ e.2 ≠ w := fun ε u b hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨m', μ, hμ.radial, e, rfl, he⟩
    · exact exists_edgeTerm_of_mem hα hothers ε u b hb
  refine integral_exchanged_eq_zero hn hα hα hj ha hc
    (fun ε u => ⟨m', edgeTerm μ ε u e⟩ :: edgeList α ε u others) hL
    (fun ε ε' hε' u hu => ?_) v (s * s' / 2) hint fun ε hε u hu => ?_
  · rw [List.map_cons, map_comp_edgeList hα hothers hε' hu]
    exact congrArg (· :: _) (Sigma.ext rfl (heq_of_eq
      (comp_reflectionTransport_of_ne hμ hε' hu.2.1 hu.1 he.1 he.2.1 he.2.2)))
  -- move the mark behind the two edges
  have hswap : ∀ (A B : InteriorSpace n j [⋀^Fin n]→L[ℝ] ℝ)
      (C : InteriorSpace n j [⋀^Fin m']→L[ℝ] ℝ)
      (l : List (HomForm (InteriorSpace n j))) {N : ℕ} (z : Fin N → InteriorSpace n j),
      wedgeValue (⟨m', C⟩ :: ⟨n, A⟩ :: ⟨n, B⟩ :: l) z =
        wedgeValue (⟨n, A⟩ :: ⟨n, B⟩ :: ⟨m', C⟩ :: l) z := fun A B C l {N} z => by
    rw [wedgeValue_swap ⟨m', C⟩ ⟨n, A⟩, wedgeValue_cons_congr (⟨n, A⟩ : HomForm _)
      (show degreeSum (⟨m', C⟩ :: ⟨n, B⟩ :: l) = degreeSum (⟨n, B⟩ :: ⟨m', C⟩ :: l) by
        simp only [degreeSum]; omega) (c := 1) (fun M y => ?_) z]
    · show (-1) ^ (m' * n) * (1 * _) = _
      rw [(hn.mul_left m').neg_one_pow, one_mul, one_mul]
    · rw [wedgeValue_swap ⟨m', C⟩ ⟨n, B⟩]
      show (-1) ^ (m' * n) * _ = _
      rw [(hn.mul_left m').neg_one_pow]
  simp only [markedEdgeValue, edgeList, List.map_cons]
  rw [hswap, h₁ hα hu, h₂ hα hu, wedgeValue_pair_reduce hα hα (fun h => by simp [h] at hε) hj hu
      ha hc (hL ε u) s t s' t' v, wedgeValue_swap ⟨n, edgeTerm α ε u (c, w)⟩]
  show _ = _ * (_ + (-1) ^ (n * n) * _)
  rw [(hn.mul_right n).neg_one_pow]
  ring

/-- **The two marks at a point with two edges** cancel. -/
theorem integral_markedEdgeValue_add_eq_zero (hn : Even n) (hμ : IsSymmetricEdgeForm μ δ')
    (hα : IsSymmetricEdgeForm α δ) (hj : 1 ≤ j) {w : Fin (j + 2)}
    {e₁ e₂ : Fin (j + 2) × Fin (j + 2)} {others : List (Fin (j + 2) × Fin (j + 2))}
    (he₁ : e₁.1 ≠ e₁.2) (hv₁ : e₁.1 = w ∨ e₁.2 = w) (he₂ : e₂.1 ≠ e₂.2)
    (hv₂ : e₂.1 = w ∨ e₂.2 = w) (hothers : ∀ f ∈ others, f.1 ≠ f.2 ∧ f.1 ≠ w ∧ f.2 ≠ w)
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1)))
    (hint₁ : ∀ ε : ℝ, ε * ε = 1 →
      IntegrableOn (markedEdgeValue μ α e₁ (e₂ :: others) v ε) (interiorDomain ε))
    (hint₂ : ∀ ε : ℝ, ε * ε = 1 →
      IntegrableOn (markedEdgeValue μ α e₂ (e₁ :: others) v ε) (interiorDomain ε)) :
    ((∫ u in interiorDomain 1, markedEdgeValue μ α e₁ (e₂ :: others) v 1 u) -
      ∫ u in interiorDomain (-1), markedEdgeValue μ α e₁ (e₂ :: others) v (-1) u) +
    ((∫ u in interiorDomain 1, markedEdgeValue μ α e₂ (e₁ :: others) v 1 u) -
      ∫ u in interiorDomain (-1), markedEdgeValue μ α e₂ (e₁ :: others) v (-1) u) = 0 := by
  obtain ⟨a, ha, s, t, -, h₁⟩ := exists_edge_towards (n := n) he₁ hv₁
  obtain ⟨c, hc, s', t', -, h₂⟩ := exists_edge_towards (n := n) he₂ hv₂
  rw [sub_add_sub_comm, ← integral_add (hint₁ 1 (one_mul 1)) (hint₂ 1 (one_mul 1)),
    ← integral_add (hint₁ (-1) (by norm_num)) (hint₂ (-1) (by norm_num))]
  refine integral_exchanged_eq_zero hn hμ hα hj ha hc (fun ε u => edgeList α ε u others)
    (fun ε u => exists_edgeTerm_of_mem hα hothers ε u)
    (fun ε ε' hε' u hu => map_comp_edgeList hα hothers hε' hu) v (s * s')
    (f := fun ε u => markedEdgeValue μ α e₁ (e₂ :: others) v ε u +
      markedEdgeValue μ α e₂ (e₁ :: others) v ε u)
    (fun ε hε => (hint₁ ε hε).add (hint₂ ε hε)) fun ε hε u hu => ?_
  have hε0 : ε ≠ 0 := fun h => by simp [h] at hε
  simp only [markedEdgeValue, edgeList, List.map_cons]
  rw [h₁ hμ hu, h₂ hα hu, h₂ hμ hu, h₁ hα hu,
    wedgeValue_pair_reduce hμ hα hε0 hj hu ha hc (exists_edgeTerm_of_mem hα hothers ε u)
      s t s' t' v,
    wedgeValue_pair_reduce hμ hα hε0 hj hu hc ha (exists_edgeTerm_of_mem hα hothers ε u)
      s' t' s t v]
  ring

/-- **The markings of a graph with a point of at most two edges add up to zero.** -/
theorem sum_integral_markedEdgeValue_eq_zero (hn : Even n) (hμ : IsSymmetricEdgeForm μ δ')
    (hα : IsSymmetricEdgeForm α δ) (hj : 1 ≤ j) {es : List (Fin (j + 2) × Fin (j + 2))}
    (hloop : ∀ e ∈ es, e.1 ≠ e.2) {w : Fin (j + 2)}
    (hw : (es.filter fun e => e.1 = w ∨ e.2 = w).length ≤ 2)
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1)))
    (hint : ∀ e ∈ es, ∀ ε : ℝ, ε * ε = 1 →
      IntegrableOn (markedEdgeValue μ α e (es.erase e) v ε) (interiorDomain ε)) :
    (es.map fun e => (∫ u in interiorDomain 1, markedEdgeValue μ α e (es.erase e) v 1 u) -
      ∫ u in interiorDomain (-1), markedEdgeValue μ α e (es.erase e) v (-1) u).sum = 0 := by
  classical
  set I : (Fin (j + 2) × Fin (j + 2)) → List (Fin (j + 2) × Fin (j + 2)) → ℝ := fun e l =>
    (∫ u in interiorDomain 1, markedEdgeValue μ α e l v 1 u) -
      ∫ u in interiorDomain (-1), markedEdgeValue μ α e l v (-1) u with hIdef
  show (es.map fun e => I e (es.erase e)).sum = 0
  have hI : ∀ e {l l'}, l.Perm l' → I e l = I e l' := fun e l l' h => by
    simp only [hIdef, markedEdgeValue_perm hn e h]
  rcases hF : es.filter (fun e => decide (e.1 = w ∨ e.2 = w)) with _ | ⟨e₁, _ | ⟨e₂, _ | ⟨e₃, l⟩⟩⟩
  · -- no edge at `w`
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    have hav : ∀ f ∈ e :: es.erase e, f.1 ≠ f.2 ∧ (f = e ∨ f.1 ≠ w ∧ f.2 ≠ w) := fun f hf => by
      have hf' : f ∈ es := (List.perm_cons_erase he).mem_iff.2 hf
      have := List.filter_eq_nil_iff.1 hF f hf'
      simp only [decide_eq_true_eq, not_or] at this
      exact ⟨hloop f hf', Or.inr this⟩
    simp only [hIdef, setIntegral_eq_zero_of_forall_eq_zero
      (fun u (hu : u ∈ interiorDomain 1) =>
        markedEdgeValue_eq_zero_of_single hμ hα hj (hloop e he) hav one_ne_zero hu v),
      setIntegral_eq_zero_of_forall_eq_zero (fun u (hu : u ∈ interiorDomain (-1)) =>
        markedEdgeValue_eq_zero_of_single hμ hα hj (hloop e he) hav
          (neg_ne_zero.2 one_ne_zero) hu v), sub_zero]
  · -- one edge at `w`
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    have he₁ : e₁ ∈ es := (List.mem_filter.1 (hF ▸ List.mem_singleton_self e₁)).1
    have hav : ∀ f ∈ e :: es.erase e, f.1 ≠ f.2 ∧ (f = e₁ ∨ f.1 ≠ w ∧ f.2 ≠ w) := fun f hf => by
      have hf' : f ∈ es := (List.perm_cons_erase he).mem_iff.2 hf
      refine ⟨hloop f hf', or_iff_not_imp_right.2 fun h => ?_⟩
      exact List.mem_singleton.1 (hF ▸ List.mem_filter.2 ⟨hf', decide_eq_true (by tauto)⟩)
    simp only [hIdef, setIntegral_eq_zero_of_forall_eq_zero
      (fun u (hu : u ∈ interiorDomain 1) =>
        markedEdgeValue_eq_zero_of_single hμ hα hj (hloop e₁ he₁) hav one_ne_zero hu v),
      setIntegral_eq_zero_of_forall_eq_zero (fun u (hu : u ∈ interiorDomain (-1)) =>
        markedEdgeValue_eq_zero_of_single hμ hα hj (hloop e₁ he₁) hav
          (neg_ne_zero.2 one_ne_zero) hu v), sub_zero]
  · -- two edges at `w`
    obtain ⟨rest, hperm, hrest', hv₁, hv₂⟩ := exists_two_edges_at hF
    have hmem : ∀ e ∈ e₁ :: e₂ :: rest, e ∈ es := fun e he => hperm.mem_iff.2 he
    have he₁ := hloop e₁ (hmem e₁ (by simp))
    have he₂ := hloop e₂ (hmem e₂ (by simp))
    have hrest : ∀ e ∈ rest, e.1 ≠ e.2 ∧ e.1 ≠ w ∧ e.2 ≠ w := fun e he =>
      ⟨hloop e (hmem e (by simp [he])), hrest' e he⟩
    rw [(hperm.map fun e => I e (es.erase e)).sum_eq]
    have herase : ∀ e, (es.erase e).Perm ((e₁ :: e₂ :: rest).erase e) := fun e => hperm.erase e
    have h1 : I e₁ (es.erase e₁) = I e₁ (e₂ :: rest) := hI _ (by simpa using herase e₁)
    have h2 : I e₂ (es.erase e₂) = I e₂ (e₁ :: rest) := hI _ (by
      by_cases h : e₁ = e₂
      · subst h
        simpa using herase e₁
      · simpa [List.erase_cons_tail (fun hb => h (eq_of_beq hb))] using herase e₂)
    have hr : ∀ e ∈ rest, I e (es.erase e) = 0 := fun e he => by
      have hne : e₁ ≠ e ∧ e₂ ≠ e := by
        constructor <;> rintro rfl
        · rcases hv₁ with h | h
          · exact (hrest' _ he).1 h
          · exact (hrest' _ he).2 h
        · rcases hv₂ with h | h
          · exact (hrest' _ he).1 h
          · exact (hrest' _ he).2 h
      have hp : (es.erase e).Perm (e₁ :: e₂ :: rest.erase e) := by
        simpa [List.erase_cons_tail (fun hb => hne.1 (eq_of_beq hb)),
          List.erase_cons_tail (fun hb => hne.2 (eq_of_beq hb))] using herase e
      rw [hI e hp]
      refine integral_markedEdgeValue_eq_zero_of_away hn hμ hα hj (hrest e he) he₁ hv₁ he₂ hv₂
        (fun f hf => hrest f (List.mem_of_mem_erase hf)) v fun ε hε => ?_
      rw [← markedEdgeValue_perm hn e hp]
      exact hint e (hmem e (by simp [he])) ε hε
    simp only [List.map_cons, List.sum_cons, h1, h2]
    rw [List.sum_eq_zero (fun x hx => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact hr e he), add_zero]
    refine integral_markedEdgeValue_add_eq_zero hn hμ hα hj he₁ hv₁ he₂ hv₂ hrest v
      (fun ε hε => ?_) fun ε hε => ?_
    · rw [← markedEdgeValue_perm hn e₁ (show (es.erase e₁).Perm (e₂ :: rest) by
        simpa using herase e₁)]
      exact hint e₁ (hmem e₁ (by simp)) ε hε
    · rw [← markedEdgeValue_perm hn e₂ (show (es.erase e₂).Perm (e₁ :: rest) by
        by_cases h : e₁ = e₂
        · subst h
          simpa using herase e₁
        · simpa [List.erase_cons_tail (fun hb => h (eq_of_beq hb))] using herase e₂)]
      exact hint e₂ (hmem e₂ (by simp)) ε hε
  · rw [hF] at hw
    simp at hw

/-- **Vanishing by degree**: above the dimension of the base. -/
theorem markedEdgeValue_eq_zero_of_lt {e : Fin (j + 2) × Fin (j + 2)}
    {others : List (Fin (j + 2) × Fin (j + 2))}
    (h : j * (n + 1) + n + (n + 1) < m' + others.length * n)
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) (ε : ℝ) (u : ConfigurationVector n j 1) :
    markedEdgeValue μ α e others v ε u = 0 := by
  by_cases hdeg : degreeSum (⟨m', edgeTerm μ ε u e⟩ :: edgeList α ε u others) =
      q + (j * (n + 1) + 1 * n)
  swap
  · exact wedgeValue_of_degreeSum_ne hdeg _
  have hd : degreeSum (⟨m', edgeTerm μ ε u e⟩ :: edgeList α ε u others) =
      m' + others.length * n := by
    show m' + degreeSum (others.map fun e => (⟨n, edgeTerm α ε u e⟩ : HomForm _)) = _
    rw [degreeSum_map_mk]
    simp
  rw [hd] at hdeg
  unfold markedEdgeValue
  rw [← fibreContraction_apply]
  refine (fibreContraction q (interiorFrame n j)
    (⟨m', edgeTerm μ ε u e⟩ :: edgeList α ε u others)).toAlternatingMap.map_linearDependent v
      fun hli => ?_
  have := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin, finrank_euclideanSpace] at this
  omega

end QuantisationTheory.BVBFV
