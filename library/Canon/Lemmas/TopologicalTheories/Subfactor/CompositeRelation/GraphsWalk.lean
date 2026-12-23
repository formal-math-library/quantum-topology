import Canon.Lemmas.PrincipalGraph.Walks
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.AssociativityLattice
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.ClosedShape
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.SearchFilters

/-!
# Closed walks in a truncation of the principal graph

The walks of length `n` from the base stay within depth `n`, so the closed walks of length `2 n`
are counted on any truncation to depth at least `n`, as the sum of the squares of the numbers of
walks of length `n`. Given these numbers of closed walks, this is a test on the states of the
search.

## Main definitions

* `FarTopology.Subfactor.pieceWalk`: the numbers of walks in a truncation.
* `FarTopology.Subfactor.walkSquares`: the sum of their squares.
* `FarTopology.Subfactor.walkFilters`: the test of a state against given numbers.
* `FarTopology.Subfactor.compositeDims`: the numbers for the composites with a first coincidence
  of words.

## Main results

* `FarTopology.Subfactor.walkCount_two_mul_eq_walkSquares`: the count on a truncation.
* `FarTopology.Subfactor.soundFrom_walkFilters`: soundness of the test.
-/

namespace FarTopology.Subfactor

open _root_.Subfactor.Gap LambdaLattice SmallIndexSubfactors SmallIndexSubfactors.Enumeration

/-- The numbers of walks of length `n` from the base to the labels of the truncation `T`. -/
def pieceWalk (T : List (List (List ℕ))) : ℕ → List ℕ
  | 0 => (pieceLabels T).map fun a => if a = (0, 0) then 1 else 0
  | n + 1 =>
    let c := pieceWalk T n
    (pieceLabels T).map fun a => ((List.range (pieceLabels T).length).map fun j =>
      c.getD j 0 * pieceEntry T a ((pieceLabels T).getD j (0, 0))).sum

/-- The sum of the squares of the numbers of walks of length `n` in the truncation `T`. -/
def walkSquares (T : List (List (List ℕ))) (n : ℕ) : ℕ :=
  ((pieceWalk T n).map fun x => x * x).sum

/-- Both graphs of a state have the numbers `C` of closed walks, as far as its depths reach. -/
def walksFit (C : List ℕ) (s : List LevelUnits) : Bool :=
  (List.range (min C.length (s.length + 1))).all fun n =>
    walkSquares (s.map LevelUnits.leftRows) n == C.getD n 0 &&
      walkSquares (s.map LevelUnits.rightRows) n == C.getD n 0

/-- The filters that keep the states with the numbers `C` of closed walks. -/
def walkFilters (C : List ℕ) : StateFilters where
  paired _ _ := true
  orbitLeft _ _ := true
  orbitRight _ _ := true
  whole s := walksFit C s

/-- The box dimensions `A 0 n`, `n ≤ 12`, of the composites with a first coincidence of words at
`1`, `2` and `3`. -/
def compositeDims : List (List ℕ) :=
  [[1, 1, 4, 20, 104, 544, 2848, 14912, 78080, 408832, 2140672, 11208704, 58689536],
    [1, 1, 3, 11, 45, 199, 933, 4559, 22893, 116935, 603477, 3133439, 16327677],
    [1, 1, 3, 11, 44, 184, 792, 3488, 15680, 71872, 335616, 1594880, 7702016]]

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- Walks of length `n` from the base end within depth `n`. -/
theorem walkCount_eq_zero_of_lt_depth (hst : L.IsStandard) :
    ∀ (n : ℕ) (v : L.PrincipalVertex), n < v.1 → L.principalGraph.walkCount n v = 0 := by
  intro n
  induction n with
  | zero =>
    intro v hv
    classical
    rw [PointedGraph.walkCount_zero, if_neg]
    intro h
    have h0 : L.wgraph.depth L.principalGraph.base = 0 := (L.isGraded_wgraph hst).depth_base
    rw [← h] at h0
    exact hv.ne' h0
  | succ n ih =>
    intro v hv
    rw [PointedGraph.walkCount_succ]
    refine finsum_eq_zero_of_forall_eq_zero fun w => ?_
    by_cases hw : n < w.1
    · rw [ih w hw, zero_mul]
    · rw [show L.principalGraph.adj v w = L.wgraph.adj v w from rfl,
        adj_eq_zero_of_not_next L (by
          change ¬(v.1 = w.1 + 1 ∨ w.1 = v.1 + 1)
          omega), mul_zero]

/-- A truncation to depth `l` enumerates the vertices up to depth `l` with all their edges among
each other. -/
theorem exists_enumeration_pieceLabels (hst : L.IsStandard) {T : List (List (List ℕ))}
    (lv : ℕ → List L.PrincipalVertex) (h0 : (lv 0).length = 1)
    (hlv : ∀ i, i ≤ T.length → IsLevelList L.wgraph i (lv i))
    (hrows : ∀ i, i < T.length → T.getD i [] = (lv (i + 1)).map (levelRow L.wgraph (lv i))) :
    ∃ f : Fin (pieceLabels T).length ↪ L.PrincipalVertex,
      (∀ i, L.wgraph.depth (f i) = ((pieceLabels T)[(i : ℕ)]).1) ∧
      (∀ v : L.PrincipalVertex, v.1 ≤ T.length → ∃ i, f i = v) ∧
      ∀ i j, L.wgraph.adj (f i) (f j) =
        pieceEntry T (pieceLabels T)[(i : ℕ)] (pieceLabels T)[(j : ℕ)] := by
  have hG := L.isGraded_wgraph hst
  have hlab := fun a (ha : a ∈ pieceLabels T) => label_bounds lv h0 hrows ha
  have hdepth : ∀ a, a ∈ pieceLabels T → L.wgraph.depth (vertexAt L.wgraph lv a) = a.1 := by
    intro a ha
    obtain ⟨h1, h2⟩ := hlab a ha
    rw [vertexAt, List.getD_eq_getElem _ _ h2]
    exact ((hlv _ h1).2 _).1 (List.getElem_mem h2)
  have hinj : ∀ a ∈ pieceLabels T, ∀ b ∈ pieceLabels T,
      vertexAt L.wgraph lv a = vertexAt L.wgraph lv b → a = b := by
    intro a ha b hb hab
    have h1 : a.1 = b.1 := by rw [← hdepth a ha, ← hdepth b hb, hab]
    obtain ⟨hla, ha2⟩ := hlab a ha
    have hb2 : b.2 < (lv a.1).length := h1 ▸ (hlab b hb).2
    simp only [vertexAt, ← h1] at hab
    rw [List.getD_eq_getElem _ _ ha2, List.getD_eq_getElem _ _ hb2] at hab
    exact Prod.ext h1 ((List.Nodup.getElem_inj_iff (hlv _ hla).1).1 hab)
  refine ⟨⟨fun i => vertexAt L.wgraph lv (pieceLabels T)[(i : ℕ)], fun i j hij => Fin.ext
      ((List.Nodup.getElem_inj_iff (nodup_labelsFrom _ _)).1
        (hinj _ (List.getElem_mem _) _ (List.getElem_mem _) hij))⟩,
    fun i => hdepth _ (List.getElem_mem _), fun v hv => ?_, fun i j => ?_⟩
  · obtain ⟨p, hp, hpv⟩ := List.mem_iff_getElem.1 (((hlv _ hv).2 v).2 rfl)
    have hmem : (v.1, p) ∈ pieceLabels T := mem_labelsFrom_of_lt (Nat.zero_le _) (by
      rw [Nat.sub_zero, getD_sizes_eq lv h0 hrows hv]
      exact hp)
    obtain ⟨i, hi, hia⟩ := List.mem_iff_getElem.1 hmem
    refine ⟨⟨i, hi⟩, ?_⟩
    change vertexAt L.wgraph lv (pieceLabels T)[i] = v
    rw [hia, vertexAt, List.getD_eq_getElem _ _ hp, hpv]
  · change L.wgraph.adj (vertexAt L.wgraph lv (pieceLabels T)[(i : ℕ)])
      (vertexAt L.wgraph lv (pieceLabels T)[(j : ℕ)]) = _
    have hi : (pieceLabels T)[(i : ℕ)] ∈ pieceLabels T := List.getElem_mem _
    have hj : (pieceLabels T)[(j : ℕ)] ∈ pieceLabels T := List.getElem_mem _
    generalize (pieceLabels T)[(i : ℕ)] = a at hi ⊢
    generalize (pieceLabels T)[(j : ℕ)] = b at hj ⊢
    have hup : ∀ a ∈ pieceLabels T, ∀ b ∈ pieceLabels T, b.1 = a.1 + 1 →
        L.wgraph.adj (vertexAt L.wgraph lv a) (vertexAt L.wgraph lv b) = pieceEntry T a b := by
      intro a ha b hb hab
      obtain ⟨-, ha2⟩ := hlab a ha
      obtain ⟨hlb, hb2⟩ := hlab b hb
      have hb3 : b.2 < (lv (a.1 + 1)).length := hab ▸ hb2
      rw [pieceEntry, if_pos hab, hrows a.1 (by omega), vertexAt, vertexAt, hab,
        List.getD_eq_getElem ((lv (a.1 + 1)).map _) [] (by rw [List.length_map]; exact hb3),
        List.getElem_map, levelRow,
        List.getD_eq_getElem ((lv a.1).map _) 0 (by rw [List.length_map]; exact ha2),
        List.getElem_map, List.getD_eq_getElem _ _ hb3, List.getD_eq_getElem _ _ ha2]
    by_cases h1 : b.1 = a.1 + 1
    · exact hup a hi b hj h1
    by_cases h2 : a.1 = b.1 + 1
    · rw [hG.adj_comm, hup b hj a hi h2]
      simp only [pieceEntry, if_pos h2, if_neg h1]
    · rw [pieceEntry, if_neg h1, if_neg h2, adj_eq_zero_of_not_next L]
      rw [hdepth a hi, hdepth b hj]
      omega

/-- **Closed walks on a truncation.** For `n` up to the depth of a truncation of the principal
graph, there are `walkSquares T n` closed walks of length `2 n` at the base. -/
theorem walkCount_two_mul_eq_walkSquares (hst : L.IsStandard) {T : List (List (List ℕ))}
    (lv : ℕ → List L.PrincipalVertex) (h0 : (lv 0).length = 1)
    (hlv : ∀ i, i ≤ T.length → IsLevelList L.wgraph i (lv i))
    (hrows : ∀ i, i < T.length → T.getD i [] = (lv (i + 1)).map (levelRow L.wgraph (lv i)))
    {n : ℕ} (hn : n ≤ T.length) :
    L.principalGraph.walkCount (2 * n) L.principalGraph.base = walkSquares T n := by
  classical
  obtain ⟨f, hfd, hfs, hfa⟩ := exists_enumeration_pieceLabels hst lv h0 hlv hrows
  set G := L.principalGraph with hGdef
  -- a sum over all vertices with a factor that vanishes below depth `T.length`
  have hfin : ∀ (m : ℕ) (g : L.PrincipalVertex → ℕ), m ≤ T.length →
      ∑ᶠ w, G.walkCount m w * g w = ∑ i, G.walkCount m (f i) * g (f i) := by
    intro m g hm
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.map f), Finset.sum_map]
    intro w hw
    have hw' : G.walkCount m w ≠ 0 := fun h => hw (by simp [h])
    obtain ⟨i, rfl⟩ := hfs w (by
      by_contra hlt
      exact hw' (walkCount_eq_zero_of_lt_depth hst m w (by omega)))
    simp
  -- the numbers of walks
  have hcount : ∀ m, m ≤ T.length → ∀ i : Fin (pieceLabels T).length,
      (pieceWalk T m).getD i 0 = G.walkCount m (f i) := by
    intro m
    induction m with
    | zero =>
      intro _ i
      rw [pieceWalk, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact i.isLt),
        List.getElem_map, PointedGraph.walkCount_zero]
      refine if_congr ⟨fun h => (L.isGraded_wgraph hst).eq_base _ ?_, fun h => ?_⟩ rfl rfl
      · rw [hfd]
        exact congrArg Prod.fst h
      · have hd : ((pieceLabels T)[(i : ℕ)]).1 = 0 := by
          rw [← hfd, h]
          exact (L.isGraded_wgraph hst).depth_base
        obtain ⟨-, h2⟩ := label_bounds lv h0 hrows (List.getElem_mem (n := (i : ℕ)) i.isLt)
        rw [hd, h0] at h2
        exact Prod.ext hd (by simpa using Nat.lt_one_iff.1 h2)
    | succ m ih =>
      intro hm i
      rw [pieceWalk, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact i.isLt),
        List.getElem_map, PointedGraph.walkCount_succ, hfin m (fun w => G.adj (f i) w) (by omega)]
      change ∑ j ∈ Finset.range _, _ = _
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ih (by omega) j, List.getD_eq_getElem _ _ j.isLt]
      exact congrArg _ (hfa i j).symm
  -- walks there and back
  have hsplit : ∀ b, b ≤ T.length → ∀ a, G.walkCount (a + b) G.base =
      ∑ᶠ w, G.walkCount b w * G.walkCount a w := by
    intro b
    induction b with
    | zero =>
      intro _ a
      rw [Nat.add_zero, finsum_eq_single _ G.base fun w hw => by
        rw [PointedGraph.walkCount_zero, if_neg hw, zero_mul], PointedGraph.walkCount_zero_base,
        one_mul]
    | succ b ih =>
      intro hb a
      rw [show a + (b + 1) = a + 1 + b by omega, ih (by omega), hfin b _ (by omega),
        hfin (b + 1) _ hb]
      have hr : ∀ j, G.walkCount (b + 1) (f j) =
          ∑ i, G.walkCount b (f i) * G.adj (f j) (f i) := fun j => by
        rw [PointedGraph.walkCount_succ, hfin b _ (by omega)]
      simp only [hr, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : b < (f i).1
      · rw [walkCount_eq_zero_of_lt_depth hst b _ hi]
        simp
      rw [PointedGraph.walkCount_succ_eq_sum G a (f i) (Finset.univ.map f) fun w hw => by
        obtain ⟨j, rfl⟩ := hfs w (by
          by_contra hlt
          refine hw (adj_eq_zero_of_not_next L ?_)
          change ¬((f i).1 = w.1 + 1 ∨ w.1 = (f i).1 + 1)
          omega)
        simp]
      rw [Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [G.adj_comm (f j) (f i)]
      ring
  rw [two_mul, hsplit n hn, hfin n _ hn, walkSquares]
  have hlen : (pieceWalk T n).length = (pieceLabels T).length := by
    cases n <;> simp [pieceWalk]
  conv_rhs => rw [← List.ofFn_getElem (xs := pieceWalk T n)]
  rw [List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_bij' (fun i _ => Fin.cast hlen.symm i) (fun i _ => Fin.cast hlen i)
    (by simp) (by simp) (by simp) (by simp) fun i _ => ?_
  simp only [Function.comp_apply, Fin.val_cast]
  rw [← List.getD_eq_getElem _ 0, hcount n hn i]

/-- **Soundness of the test** at the base, for lattices with the numbers `C` of closed walks at
both bases. -/
theorem soundFrom_walkFilters (hst : L.IsStandard) {C : List ℕ}
    (hC : ∀ n, n < C.length →
      L.principalGraph.walkCount (2 * n) L.principalGraph.base = C.getD n 0)
    (hC' : ∀ n, n < C.length →
      L.dual.principalGraph.walkCount (2 * n) L.dual.principalGraph.base = C.getD n 0) :
    (walkFilters C).SoundFrom (depthMatching L hst) 0 where
  paired _ _ _ _ _ _ _ _ _ := rfl
  orbitLeft _ _ _ _ _ _ _ _ _ := rfl
  orbitRight _ _ _ _ _ _ _ _ _ := rfl
  whole lv lv' s hs := by
    simp only [walkFilters, walksFit, List.all_eq_true, List.mem_range, Bool.and_eq_true,
      beq_iff_eq]
    intro n hn
    have hrow : ∀ i (hi : i < s.length),
        s[i].leftRows = (lv (i + 1)).map (levelRow L.wgraph (lv i)) ∧
          s[i].rightRows = (lv' (i + 1)).map (levelRow L.dual.wgraph (lv' i)) :=
      fun i hi => (hs.describes i hi).rows_eq
    constructor
    · rw [← hC n (by omega)]
      refine (walkCount_two_mul_eq_walkSquares hst lv hs.length_left (fun i hi => ?_)
        (fun i hi => ?_) (by rw [List.length_map]; omega)).symm
      · simpa using hs.isLevelList_left i (by rwa [List.length_map] at hi)
      · rw [List.length_map] at hi
        rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
        exact (hrow i hi).1
    · rw [← hC' n (by omega)]
      refine (walkCount_two_mul_eq_walkSquares (L.dual_isStandard hst) lv' hs.length_right
        (fun i hi => ?_) (fun i hi => ?_) (by rw [List.length_map]; omega)).symm
      · simpa using hs.isLevelList_right i (by rwa [List.length_map] at hi)
      · rw [List.length_map] at hi
        rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
        exact (hrow i hi).2

end FarTopology.Subfactor
