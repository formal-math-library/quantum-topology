import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.LeftProduct
import Canon.Lemmas.SmallIndexSubfactors.Completeness.WeedPrefix
import Canon.Lemmas.SmallIndexSubfactors.Duality.Matching
import Canon.Lemmas.SmallIndexSubfactors.Vines.Leaf
import Mathlib.Algebra.CharP.Two

/-!
# States that contain the weed W10.6

One graph of the weed branches at the even depth `n` into `A₀`, `A₁`, closes again through
`Q₀ - A₁`, `Q₁ - A₀` to a vertex `R`, and goes on through `S` to `F₀` and `F₁`, of which only
`F₁` has a neighbour above. Modulo two the Chebyshev vectors of index `n - 2`, `n`, `n + 2` of
the base vertex add up to zero, whereas those of `R` and `F₀` together have odd entry at `F₀`.
No standard λ-lattice has such a graph, whatever its index.

## Main definitions

* `FarTopology.Subf.weedTenSixDead`: the test.

## Main results

* `FarTopology.Subf.false_of_spider`: the obstruction on one graph.
* `FarTopology.Subf.false_of_weedTenSixDead`: soundness of the test.
-/

open LambdaLattice Subfactor.Gap SmallIndexSubfactors SmallIndexSubfactors.Enumeration
  SmallIndexSubfactors.Vines

namespace FarTopology.Subf

open scoped Classical

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- The indicator of a vertex, modulo two. -/
noncomputable def vertexMod (v : L.PrincipalVertex) : L.PrincipalVertex → ZMod 2 :=
  fun x => if x = v then 1 else 0

/-- The image of a vertex under the adjacency operator modulo two: any vector that agrees with
its row. -/
theorem adjMod_delta_eq {u : L.PrincipalVertex} {f : L.PrincipalVertex → ZMod 2}
    (hf : ∀ w, w.1 = u.1 + 1 ∨ u.1 = w.1 + 1 → (L.wgraph.adj u w : ZMod 2) = f w)
    (hf0 : ∀ w, w.1 ≠ u.1 + 1 → u.1 ≠ w.1 + 1 → f w = 0) : adjMod L (vertexMod u) = f := by
  funext w
  by_cases hw : w.1 = u.1 + 1 ∨ u.1 = w.1 + 1
  · have hu : u ∈ L.levelVertices (w.1 + 1) := L.mem_levelVertices.2 (by
      rcases hw with h | h
      · exact ⟨1, by omega⟩
      · exact ⟨0, by omega⟩)
    unfold adjMod vertexMod
    rw [← hf w hw, Finset.sum_eq_single_of_mem u hu fun x _ hx => by simp [hx]]
    simp
  · rw [not_or] at hw
    unfold adjMod vertexMod
    rw [hf0 w hw.1 hw.2]
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases eq_or_ne x u with rfl | hx
    · rw [show L.wgraph.adj x w = 0 from L.adj_eq_zero_of_fst hw.1 hw.2, Nat.cast_zero, mul_zero]
    · simp [hx]

/-- The value of a combination of distinct vertices. -/
theorem sum_map_smul_vertexMod (a : L.PrincipalVertex → ZMod 2) (w : L.PrincipalVertex) :
    ∀ l : List L.PrincipalVertex, l.Nodup →
      ((l.map fun x => a x • vertexMod x).sum : L.PrincipalVertex → ZMod 2) w =
        if w ∈ l then a w else 0
  | [], _ => rfl
  | x :: l, hl => by
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, Pi.add_apply, sum_map_smul_vertexMod a w l hl.2]
    rcases eq_or_ne w x with rfl | hne
    · simp [vertexMod, hl.1]
    · simp [vertexMod, hne]

/-- The image of a vertex of depth `k + 1`, from the lists of the depths `k` and `k + 2`. -/
theorem adjMod_vertexMod {k : ℕ} {u : L.PrincipalVertex} {lo hi : List L.PrincipalVertex}
    (hlo : IsLevelList L.wgraph k lo) (hu : u.1 = k + 1)
    (hhi : IsLevelList L.wgraph (k + 2) hi) :
    adjMod L (vertexMod u) = (lo.map fun x => (L.wgraph.adj x u : ZMod 2) • vertexMod x).sum +
      (hi.map fun x => (L.wgraph.adj u x : ZMod 2) • vertexMod x).sum := by
  have hl : ∀ w : L.PrincipalVertex, w ∈ lo ↔ w.1 = k := hlo.2
  have hh : ∀ w : L.PrincipalVertex, w ∈ hi ↔ w.1 = k + 2 := hhi.2
  refine adjMod_delta_eq (fun w hw => ?_) fun w h1 h2 => ?_
  · rw [Pi.add_apply, sum_map_smul_vertexMod _ w lo hlo.1, sum_map_smul_vertexMod _ w hi hhi.1]
    rcases hw with hw | hw
    · rw [if_neg (fun h => by have := (hl w).1 h; omega), if_pos ((hh w).2 (by omega)), zero_add]
    · rw [if_pos ((hl w).2 (by omega)), if_neg (fun h => by have := (hh w).1 h; omega), add_zero,
        show L.wgraph.adj u w = L.wgraph.adj w u from L.principalGraph.adj_comm u w]
  · rw [Pi.add_apply, sum_map_smul_vertexMod _ w lo hlo.1, sum_map_smul_vertexMod _ w hi hhi.1,
      if_neg (fun h => h2 (by have := (hl w).1 h; omega)),
      if_neg (fun h => h1 (by have := (hh w).1 h; omega)), add_zero]

/-- `adjMod` commutes with scalars. -/
theorem adjMod_smul (b : ZMod 2) (f : L.PrincipalVertex → ZMod 2) :
    adjMod L (b • f) = b • adjMod L f := by
  funext w
  simp only [adjMod, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => mul_assoc _ _ _

/-- The obstruction, from the images of the vertices under the adjacency operator. -/
theorem false_of_spider_images (hst : L.IsStandard) {t : ℕ} (ht : Even t)
    {c : ℕ → L.PrincipalVertex} {A₀ A₁ Q₀ Q₁ R S F₀ : L.PrincipalVertex}
    (hb : L.wgraph.base = c 0) (dA₀ : A₀.1 = t + 2) (dA₁ : A₁.1 = t + 2) (dR : R.1 = t + 4)
    (dF₀ : F₀.1 = t + 6) (ec0 : adjMod L (vertexMod (c 0)) = vertexMod (c 1))
    (ec : ∀ k, k < t →
      adjMod L (vertexMod (c (k + 1))) = vertexMod (c k) + vertexMod (c (k + 2)))
    (ect : adjMod L (vertexMod (c (t + 1))) = vertexMod (c t) + vertexMod A₀ + vertexMod A₁)
    (eA₀ : adjMod L (vertexMod A₀) = vertexMod (c (t + 1)) + vertexMod Q₁)
    (eA₁ : adjMod L (vertexMod A₁) = vertexMod (c (t + 1)) + vertexMod Q₀)
    (eQ₀ : adjMod L (vertexMod Q₀) = vertexMod A₁ + vertexMod R)
    (eQ₁ : adjMod L (vertexMod Q₁) = vertexMod A₀ + vertexMod R)
    (eR : adjMod L (vertexMod R) = vertexMod Q₀ + vertexMod Q₁ + vertexMod S)
    (eF : adjMod L (vertexMod F₀) = vertexMod S) : False := by
  have ne : ∀ {u w : L.PrincipalVertex}, w.1 ≠ u.1 → w ≠ u := fun h e => h (e ▸ rfl)
  have two : ∀ f : L.PrincipalVertex → ZMod 2, f + f = 0 := fun f =>
    funext fun w => CharTwo.add_self_eq_zero (f w)
  have eA : adjMod L ((vertexMod A₀) + (vertexMod A₁)) = (vertexMod Q₀) + (vertexMod Q₁) := by
    rw [adjMod_add, eA₀, eA₁]
    funext w; simp only [Pi.add_apply]; grind
  have eQ : adjMod L ((vertexMod Q₀) + (vertexMod Q₁)) = (vertexMod A₀) + (vertexMod A₁) := by
    rw [adjMod_add, eQ₀, eQ₁]
    funext w; simp only [Pi.add_apply]; grind
  have ez : adjMod L ((vertexMod R) + (vertexMod F₀)) = (vertexMod Q₀) + (vertexMod Q₁) := by
    rw [adjMod_add, eR, eF, add_assoc, two, add_zero]
  -- the vectors of the base vertex
  have hX : ∀ j, j < t + 2 → chebMod L (vertexMod (c 0)) j = (vertexMod (c j)) := by
    intro j
    induction j using Nat.twoStepInduction with
    | zero => exact fun _ => rfl
    | one => exact fun _ => ec0
    | more j ih0 ih1 =>
      intro hj
      simp only [chebMod]
      rw [ih0 (by omega), ih1 (by omega), ec j (by omega), add_comm, ← add_assoc, two, zero_add]
  have hXn : chebMod L (vertexMod (c 0)) (t + 2) = (vertexMod A₀) + (vertexMod A₁) := by
    simp only [chebMod]
    rw [hX (t + 1) (by omega), hX t (by omega), ect]
    funext w; simp only [Pi.add_apply]; grind
  have hXn1 : chebMod L (vertexMod (c 0)) (t + 3) = (vertexMod Q₀) + (vertexMod Q₁) + (vertexMod
      (c (t + 1))) := by
    change adjMod L (chebMod L (vertexMod (c 0)) (t + 2)) + chebMod L (vertexMod (c 0)) (t + 1) = _
    rw [hXn, eA, hX (t + 1) (by omega)]
  have hXn2 : chebMod L (vertexMod (c 0)) (t + 4) = (vertexMod (c t)) + (vertexMod A₀) +
      (vertexMod A₁) := by
    change adjMod L (chebMod L (vertexMod (c 0)) (t + 3)) + chebMod L (vertexMod (c 0)) (t + 2) = _
    rw [hXn1, adjMod_add, eQ, ect, hXn]
    funext w; simp only [Pi.add_apply]; grind
  have hS' : ∀ f : L.PrincipalVertex → ZMod 2, ∀ w,
      ∑ j ∈ ({t, t + 2, t + 4} : Finset ℕ), chebMod L f j w =
        chebMod L f t w + chebMod L f (t + 2) w + chebMod L f (t + 4) w := fun f w => by
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton, add_assoc]
  have h0 : ∀ w, ∑ j ∈ ({t, t + 2, t + 4} : Finset ℕ), chebMod L
      (vertexMod L.wgraph.base) j w = 0 :=
    fun w => by
      rw [hS', hb, hX t (by omega), hXn, hXn2]
      simp only [Pi.add_apply]; grind
  have hev : ∀ j ∈ ({t, t + 2, t + 4} : Finset ℕ), Even j := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    exacts [ht, ht.add even_two, ht.add (by decide)]
  -- the vectors of `R` and `F₀` together
  have hZ : ∀ i, ∃ a b : ZMod 2,
      chebMod L ((vertexMod R) + (vertexMod F₀)) (2 * i) = (vertexMod R) + (vertexMod F₀) + a •
          ((vertexMod A₀) + (vertexMod A₁)) ∧
        chebMod L ((vertexMod R) + (vertexMod F₀)) (2 * i + 1) = b • ((vertexMod Q₀) +
            (vertexMod Q₁)) := by
    intro i
    induction i with
    | zero => exact ⟨0, 1, by simp [chebMod], by simp only [chebMod, one_smul]; exact ez⟩
    | succ i ih =>
      obtain ⟨a, b, h1, h2⟩ := ih
      refine ⟨a + b, 1 + (a + b) + b, ?_, ?_⟩
      · change adjMod L (chebMod L _ (2 * i + 1)) + chebMod L _ (2 * i) = _
        rw [h1, h2, adjMod_smul, eQ, add_smul]
        abel
      · change adjMod L (chebMod L _ (2 * i + 2)) + chebMod L _ (2 * i + 1) = _
        change adjMod L (adjMod L (chebMod L _ (2 * i + 1)) + chebMod L _ (2 * i)) +
          chebMod L _ (2 * i + 1) = _
        rw [h1, h2, adjMod_smul, eQ]
        simp only [adjMod_add, adjMod_smul, eA, ez, add_smul, one_smul]
        abel
  have hZF : ∀ j, Even j → chebMod L ((vertexMod R) + (vertexMod F₀)) j F₀ = 1 := by
    rintro j ⟨i, rfl⟩
    obtain ⟨a, b, h, -⟩ := hZ i
    rw [← two_mul, h]
    simp [vertexMod, ne (u := R) (w := F₀) (by omega), ne (u := A₀) (w := F₀) (by omega),
      ne (u := A₁) (w := F₀) (by omega)]
  have eR0 : ∑ j ∈ ({t, t + 2, t + 4} : Finset ℕ), chebMod L (vertexMod R) j F₀ = 0 :=
    sum_chebMod_eq_zero hst (v := R) (dR ▸ ht.add (by decide)) _ hev h0 F₀
  have eF0 : ∑ j ∈ ({t, t + 2, t + 4} : Finset ℕ), chebMod L (vertexMod F₀) j F₀ = 0 :=
    sum_chebMod_eq_zero hst (v := F₀) (dF₀ ▸ ht.add (by decide)) _ hev h0 F₀
  have hsum : ∀ j, Even j →
      chebMod L (vertexMod R) j F₀ + chebMod L (vertexMod F₀) j F₀ = 1 := fun j hj =>
    (congrFun (chebMod_add L _ _ j) F₀).symm.trans (hZF j hj)
  rw [hS'] at eR0 eF0
  have h1 := hsum t ht
  have h2 := hsum (t + 2) (ht.add even_two)
  have h3 := hsum (t + 4) (ht.add (by decide))
  exact one_ne_zero (α := ZMod 2) (by grind)

/-- **The obstruction.** A standard λ-lattice has no principal graph with a chain below the even
depth `t + 2` and the six depths of the weed W10.6 above it. -/
theorem false_of_spider (hst : L.IsStandard) {t : ℕ} (ht : Even t) {c : ℕ → L.PrincipalVertex}
    (hc : L.wgraph.IsChainOf (t + 2) c) {A₀ A₁ Q₀ Q₁ R S F₀ F₁ G : L.PrincipalVertex}
    (hA : IsLevelList L.wgraph (t + 2) [A₀, A₁]) (hQ : IsLevelList L.wgraph (t + 3) [Q₀, Q₁])
    (hR : IsLevelList L.wgraph (t + 4) [R]) (hS : IsLevelList L.wgraph (t + 5) [S])
    (hF : IsLevelList L.wgraph (t + 6) [F₀, F₁]) (hG : IsLevelList L.wgraph (t + 7) [G])
    (hcA : [A₀, A₁].map (levelRow L.wgraph [c (t + 1)]) = [[1], [1]])
    (hAQ : [Q₀, Q₁].map (levelRow L.wgraph [A₀, A₁]) = [[0, 1], [1, 0]])
    (hQR : [R].map (levelRow L.wgraph [Q₀, Q₁]) = [[1, 1]])
    (hRS : [S].map (levelRow L.wgraph [R]) = [[1]])
    (hSF : [F₀, F₁].map (levelRow L.wgraph [S]) = [[1], [1]])
    (hFG : [G].map (levelRow L.wgraph [F₀, F₁]) = [[0, 1]]) : False := by
  have hcomm : ∀ u w : L.PrincipalVertex, L.wgraph.adj u w = L.wgraph.adj w u :=
    L.principalGraph.adj_comm
  simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true]
    at hcA hAQ hQR hRS hSF hFG
  have hl : ∀ k, k < t + 2 → IsLevelList L.wgraph k [c k] := fun k hk =>
    ⟨List.nodup_singleton _, fun w => ⟨fun h => List.mem_singleton.1 h ▸ (hc.1 k hk).1,
      fun h => List.mem_singleton.2 ((hc.1 k hk).2 w h)⟩⟩
  have dep : ∀ {u : L.PrincipalVertex} {k : ℕ} {l : List L.PrincipalVertex},
      IsLevelList L.wgraph k l → u ∈ l → u.1 = k := fun h hu => (h.2 _).1 hu
  have dA₀ := dep hA (u := A₀) (by simp)
  have dA₁ := dep hA (u := A₁) (by simp)
  have dR := dep hR (u := R) (by simp)
  have dF₀ := dep hF (u := F₀) (by simp)
  have ec : ∀ k, k < t →
      adjMod L (vertexMod (c (k + 1))) = vertexMod (c k) + vertexMod (c (k + 2)) := fun k hk => by
    rw [adjMod_vertexMod (hl k (by omega)) ((hc.1 (k + 1) (by omega)).1) (hl (k + 2) (by omega))]
    simp [hc.2 k (by omega), hc.2 (k + 1) (by omega)]
  have ec0 : adjMod L (vertexMod (c 0)) = vertexMod (c 1) := by
    have h : (c 0).1 = 0 := (hc.1 0 (by omega)).1
    refine adjMod_delta_eq (fun w hw => ?_) fun w h1 h2 => ?_
    · obtain rfl := (hc.1 1 (by omega)).2 w (show w.1 = 1 by omega)
      rw [hc.2 0 (by omega)]
      simp [vertexMod]
    · simp only [vertexMod, ite_eq_right_iff]
      rintro rfl
      exact absurd (hc.1 1 (by omega)).1 (by change ¬ (c 1).1 = 1; omega)
  have ect : adjMod L (vertexMod (c (t + 1))) = vertexMod (c t) + vertexMod A₀ + vertexMod A₁ := by
    rw [adjMod_vertexMod (hl t (by omega)) ((hc.1 (t + 1) (by omega)).1) hA]
    simp [hc.2 t (by omega), hcA, add_assoc]
  have eA₀ : adjMod L (vertexMod A₀) = vertexMod (c (t + 1)) + vertexMod Q₁ := by
    rw [adjMod_vertexMod (hl (t + 1) (by omega)) dA₀ hQ]
    simp [hcA, hAQ]
  have eA₁ : adjMod L (vertexMod A₁) = vertexMod (c (t + 1)) + vertexMod Q₀ := by
    rw [adjMod_vertexMod (hl (t + 1) (by omega)) dA₁ hQ]
    simp [hcA, hAQ]
  have eQ₀ : adjMod L (vertexMod Q₀) = vertexMod A₁ + vertexMod R := by
    rw [adjMod_vertexMod hA (dep hQ (u := Q₀) (by simp)) hR]
    simp [hAQ, hQR]
  have eQ₁ : adjMod L (vertexMod Q₁) = vertexMod A₀ + vertexMod R := by
    rw [adjMod_vertexMod hA (dep hQ (u := Q₁) (by simp)) hR]
    simp [hAQ, hQR]
  have eR : adjMod L (vertexMod R) = vertexMod Q₀ + vertexMod Q₁ + vertexMod S := by
    rw [adjMod_vertexMod hQ dR hS]
    simp [hQR, hRS]
  have eF : adjMod L (vertexMod F₀) = vertexMod S := by
    rw [adjMod_vertexMod hS dF₀ hG]
    simp [hSF, hFG]
  exact false_of_spider_images hst ht ((hc.1 0
      (by omega)).2 _ rfl) dA₀ dA₁ dR dF₀ ec0 ec ect eA₀ eA₁
    eQ₀ eQ₁ eR eF

/-- The six depths of the weed W10.6, the spider second. -/
def weedTenSixTail : List LevelUnits :=
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
    .odd [([0, 1], [0, 1]), ([0, 1], [1, 0])],
    .even [Sum.inl [0, 1], Sum.inl [1, 0]] [Sum.inl [1, 1]],
    .odd [([1, 1], [1])],
    .even [Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
    .odd [([1], [0, 1])]]

/-- The test on a state with `r` chain edges. -/
def weedTenSixDead (r : ℕ) (s : List LevelUnits) : Bool :=
  Nat.ble 1 r &&
    (hasTail r weedTenSixTail s || hasTail r (weedTenSixTail.map LevelUnits.exchange) s)

/-- The spider of a truncation. -/
theorem false_of_weedTenSix {𝔅 : Type*} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
    {M : LambdaLattice 𝔅} (hst : M.IsStandard) {V : Type*} {G : WGraph V}
    {D : DepthMatching G M.wgraph} {m r : ℕ} (hr : 1 ≤ r) {c' : ℕ → M.PrincipalVertex}
    (hc : M.wgraph.IsChainOf (m + r + 1) c') {kv : ℕ → List V} {kv' : ℕ → List M.PrincipalVertex}
    (h : IsTruncationFrom D m kv kv' (chainState r ++ weedTenSixTail)) : False := by
  have he : Even (m + (r + 1)) := by
    have := h.describes r (by simp [length_chainState, weedTenSixTail])
    rw [List.getElem_append_right (by simp [length_chainState])] at this
    simp only [length_chainState, Nat.sub_self, weedTenSixTail, List.getElem_cons_zero] at this
    exact this.1
  obtain ⟨-, g₀, -, p₀⟩ := h.rows_tail (i := 0) (by simp [weedTenSixTail])
  obtain ⟨-, g₁, -, p₁⟩ := h.rows_tail (i := 1) (by simp [weedTenSixTail])
  obtain ⟨-, g₂, -, p₂⟩ := h.rows_tail (i := 2) (by simp [weedTenSixTail])
  obtain ⟨-, g₃, -, p₃⟩ := h.rows_tail (i := 3) (by simp [weedTenSixTail])
  obtain ⟨-, g₄, -, p₄⟩ := h.rows_tail (i := 4) (by simp [weedTenSixTail])
  obtain ⟨-, g₅, -, p₅⟩ := h.rows_tail (i := 5) (by simp [weedTenSixTail])
  simp only [Nat.add_zero, show r + 1 + 1 = r + 2 from rfl, show r + 2 + 1 = r + 3 from rfl,
    show r + 3 + 1 = r + 4 from rfl, show r + 4 + 1 = r + 5 from rfl,
    show r + 5 + 1 = r + 6 from rfl, weedTenSixTail, List.getElem_cons_zero,
    List.getElem_cons_succ, LevelUnits.rightRows, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, unitRows, List.cons_append, List.nil_append]
    at g₀ g₁ g₂ g₃ g₄ g₅ p₀ p₁ p₂ p₃ p₄ p₅
  obtain ⟨A₀, A₁, hA⟩ := List.length_eq_two.1
    (show (kv' (r + 1)).length = 2 by simpa using congrArg List.length p₀)
  obtain ⟨Q₀, Q₁, hQ⟩ := List.length_eq_two.1
    (show (kv' (r + 2)).length = 2 by simpa using congrArg List.length p₁)
  obtain ⟨R, hR⟩ := List.length_eq_one_iff.1
    (show (kv' (r + 3)).length = 1 by simpa using congrArg List.length p₂)
  obtain ⟨S, hS⟩ := List.length_eq_one_iff.1
    (show (kv' (r + 4)).length = 1 by simpa using congrArg List.length p₃)
  obtain ⟨F₀, F₁, hF⟩ := List.length_eq_two.1
    (show (kv' (r + 5)).length = 2 by simpa using congrArg List.length p₄)
  obtain ⟨N, hN⟩ := List.length_eq_one_iff.1
    (show (kv' (r + 6)).length = 1 by simpa using congrArg List.length p₅)
  have hb := levelList_eq_chain hc (Nat.lt_succ_self _)
    (h.isLevelList_right r (by simp [length_chainState]))
  rw [hA] at g₀ p₀ p₁
  rw [hQ] at g₁ p₁ p₂
  rw [hR] at g₂ p₂ p₃
  rw [hS] at g₃ p₃ p₄
  rw [hF] at g₄ p₄ p₅
  rw [hN] at g₅ p₅
  rw [hb] at p₀
  obtain ⟨t, ht⟩ : ∃ t, m + r = t + 1 := ⟨m + r - 1, by omega⟩
  rw [show m + (r + 1) = t + 2 by omega] at he g₀
  rw [show m + (r + 2) = t + 3 by omega] at g₁
  rw [show m + (r + 3) = t + 4 by omega] at g₂
  rw [show m + (r + 4) = t + 5 by omega] at g₃
  rw [show m + (r + 5) = t + 6 by omega] at g₄
  rw [show m + (r + 6) = t + 7 by omega] at g₅
  rw [ht] at hc p₀
  exact false_of_spider hst (by simpa [Nat.even_add] using he) hc g₀ g₁ g₂ g₃ g₄ g₅ p₀ p₁ p₂ p₃ p₄
    p₅

/-- **Soundness of the test.** -/
theorem false_of_weedTenSixDead {L : LambdaLattice 𝔄} (hst : L.IsStandard) {m r : ℕ}
    {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf (m + r + 1) c) (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c')
    {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
    {s : List LevelUnits} (h : IsTruncationFrom (depthMatching L hst) m lv lv' s)
    (hdead : weedTenSixDead r s = true) : False := by
  simp only [weedTenSixDead, Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true] at hdead
  obtain ⟨hr, hs | hs⟩ := hdead
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail hs
    exact false_of_weedTenSix (L.dual_isStandard hst) hr hc' hkv
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail_exchange hs
    exact false_of_weedTenSix hst hr hc hkv

end FarTopology.Subf
