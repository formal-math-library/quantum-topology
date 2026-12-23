import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Piece
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Truncation
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Closed states determine the pair of graphs

A state recorded from the base whose last depth is empty is the whole pair of graphs: the stored
labels are the vertices, the stored rows are all the edges, and the units give the involutions of
the even depths and, by position, the bijection of the odd depths. A positive eigenvector that is
`1` at the base is then the vector of weights, and its eigenvalue is that of the graph.

## Main results

* `SmallIndexSubfactors.eq_and_wt_eq_of_eigen`: a positive eigenvector of a finite graph is the
  vector of weights.
* `SmallIndexSubfactors.Enumeration.exists_equiv_pieceLabels`: the vertices of a closed graph.
* `SmallIndexSubfactors.Enumeration.IsTruncationFrom.exists_identification`: a closed state
  identifies the pair and its matching.
-/

namespace SmallIndexSubfactors

open Subfactor.Gap Finset

variable {V ι : Type*} {G : WGraph V} {d : ℝ}

/-- The eigen equation at a vertex of a finite graph, over an index type of all vertices. -/
theorem sum_nearAdj_mul_wt_eq [Fintype ι] (hG : G.IsGraded d) (f : ι ≃ V) (i : ι) :
    ∑ j, (nearAdj G (f i) (f j) : ℝ) * G.wt (f j) = d * G.wt (f i) := by
  rw [← sum_nearAdj_mul_wt_eq_of_subset hG (f i) (univ.map f.toEmbedding) fun w _ =>
    mem_map.2 ⟨f.symm w, mem_univ _, f.apply_symm_apply w⟩, sum_map]
  rfl

/-- **Uniqueness of positive weights.** A positive vector that satisfies the eigen equations of a
weighted graded graph with finitely many vertices is proportional to the weights. -/
theorem wt_mul_eq_of_eigen [Fintype ι] (hG : G.IsGraded d) (f : ι ≃ V) {x : ι → ℝ}
    (hx : ∀ i, 0 < x i)
    (heig : ∀ i, ∑ j, (nearAdj G (f i) (f j) : ℝ) * x j = d * x i) (i : ι) :
    G.wt (f i) * x (f.symm G.base) = x i := by
  classical
  obtain ⟨i₁, -, hmax⟩ := exists_max_image (univ : Finset ι) (fun j => G.wt (f j) / x j)
    ⟨f.symm G.base, mem_univ _⟩
  set c := G.wt (f i₁) / x i₁
  let z : ι → ℝ := fun j => c * x j - G.wt (f j)
  have hz : ∀ j, 0 ≤ z j := fun j => by
    have := (div_le_iff₀ (hx j)).1 (hmax j (mem_univ j))
    simp only [z]
    linarith
  have hharm : ∀ a, ∑ j, (nearAdj G (f a) (f j) : ℝ) * z j = d * z a := fun a => by
    simp only [z, mul_sub, Finset.sum_sub_distrib, sum_nearAdj_mul_wt_eq hG f a]
    rw [show ∑ j, (nearAdj G (f a) (f j) : ℝ) * (c * x j) = c * (d * x a) by
      rw [← heig a, mul_sum]; exact sum_congr rfl fun j _ => by ring]
    ring
  -- a zero of `z` spreads along the edges
  have hstep : ∀ a b, z a = 0 → nearAdj G (f a) (f b) ≠ 0 → z b = 0 := by
    intro a b ha hab
    have h := hharm a
    rw [ha, mul_zero, sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (Nat.cast_nonneg _) (hz j)] at h
    exact (mul_eq_zero.1 (h b (mem_univ b))).resolve_left (Nat.cast_ne_zero.2 hab)
  have hedge : ∀ u v, G.depth u + 1 = G.depth v → G.adj u v ≠ 0 →
      nearAdj G (f (f.symm u)) (f (f.symm v)) ≠ 0 := fun u v h h' => by
    rw [f.apply_symm_apply, f.apply_symm_apply, nearAdj_of_succ h.symm]
    exact h'
  have hdown : ∀ n v, G.depth v = n → z (f.symm v) = 0 → z (f.symm G.base) = 0 := by
    intro n
    induction n with
    | zero => intro v hv h; rwa [hG.eq_base v hv] at h
    | succ n ih =>
      intro v hv h
      obtain ⟨u, hu, huv⟩ := hG.exists_parent v (by omega)
      refine ih u (by omega) (hstep _ _ h ?_)
      rw [nearAdj_comm hG]
      exact hedge u v hu huv
  have hbase : z (f.symm G.base) = 0 := hdown _ (f i₁) rfl (by
    rw [f.symm_apply_apply]
    exact sub_eq_zero.2 (div_mul_cancel₀ _ (hx i₁).ne'))
  have hup : ∀ n v, G.depth v = n → z (f.symm v) = 0 := by
    intro n
    induction n with
    | zero => intro v hv; rw [hG.eq_base v hv]; exact hbase
    | succ n ih =>
      intro v hv
      obtain ⟨u, hu, huv⟩ := hG.exists_parent v (by omega)
      exact hstep _ _ (ih u (by omega)) (hedge u v hu huv)
  have h1 : c * x i = G.wt (f i) := sub_eq_zero.1 (by
    have := hup _ (f i) rfl
    rwa [f.symm_apply_apply] at this)
  have h2 : c * x (f.symm G.base) = 1 := by
    rw [← hG.wt_base]
    have := sub_eq_zero.1 hbase
    rwa [f.apply_symm_apply] at this
  linear_combination (-(x (f.symm G.base))) * h1 + x i * h2

/-- **A positive eigenvector fixes the eigenvalue and the weights.** A positive vector on the
vertices of a weighted graded graph with finitely many vertices that is an eigenvector for `c` and
is `1` at the base has `c` equal to the eigenvalue of the graph and is the vector of weights. -/
theorem eq_and_wt_eq_of_eigen [Fintype ι] (hG : G.IsGraded d) (f : ι ≃ V) {x : ι → ℝ} {c : ℝ}
    (hx : ∀ i, 0 < x i) (hbase : x (f.symm G.base) = 1)
    (heig : ∀ i, ∑ j, (nearAdj G (f i) (f j) : ℝ) * x j = c * x i) :
    d = c ∧ ∀ i, G.wt (f i) = x i := by
  have hpos : 0 < ∑ i, G.wt (f i) * x i := sum_pos (fun i _ => mul_pos (hG.wt_pos _) (hx i))
    ⟨f.symm G.base, mem_univ _⟩
  have hdc : d = c := by
    refine mul_right_cancel₀ hpos.ne' ?_
    calc d * ∑ i, G.wt (f i) * x i
        = ∑ i, (∑ j, (nearAdj G (f i) (f j) : ℝ) * G.wt (f j)) * x i := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ => by rw [sum_nearAdj_mul_wt_eq hG f i, mul_assoc]
      _ = ∑ j, G.wt (f j) * ∑ i, (nearAdj G (f j) (f i) : ℝ) * x i := by
          simp only [sum_mul, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
            rw [nearAdj_comm hG (f j) (f i)]
            ring
      _ = c * ∑ i, G.wt (f i) * x i := by
          rw [mul_sum]
          exact sum_congr rfl fun j _ => by rw [heig j]; ring
  refine ⟨hdc, fun i => ?_⟩
  have := wt_mul_eq_of_eigen hG f hx (fun a => hdc ▸ heig a) i
  rwa [hbase, mul_one] at this

namespace Enumeration

/-- The vertex that a label names. -/
def vertexAt (G : WGraph V) (lv : ℕ → List V) (a : ℕ × ℕ) : V :=
  (lv a.1).getD a.2 G.base

/-- The position exchanged with a given one by the involution that units record. -/
def partner {β : Type*} : List (β ⊕ β × β) → ℕ → ℕ
  | [], p => p
  | Sum.inl _ :: _, 0 => 0
  | Sum.inl _ :: l, p + 1 => partner l p + 1
  | Sum.inr _ :: _, 0 => 1
  | Sum.inr _ :: _, 1 => 0
  | Sum.inr _ :: l, p + 2 => partner l p + 2

/-- The units of orbits give the involution on the points written out. -/
theorem getElem?_partner {α β : Type*} [DecidableEq α] {τ : α → α} (hτ : ∀ v, τ (τ v) = v)
    (key : α → β) : ∀ (os : List α) (p : ℕ),
      (os.flatMap (orbitList τ))[partner (os.map (orbitUnit τ key)) p]? =
        (os.flatMap (orbitList τ))[p]?.map τ
  | [], p => by simp
  | v :: os, p => by
    by_cases hv : τ v = v
    · have h : (v :: os).flatMap (orbitList τ) = v :: os.flatMap (orbitList τ) := by
        simp [orbitList, hv]
      rw [h, List.map_cons, orbitUnit, if_pos hv]
      match p with
      | 0 => simp [partner, hv]
      | p + 1 =>
        rw [partner, List.getElem?_cons_succ, List.getElem?_cons_succ]
        exact getElem?_partner hτ key os p
    · have h : (v :: os).flatMap (orbitList τ) = v :: τ v :: os.flatMap (orbitList τ) := by
        simp [orbitList, hv]
      rw [h, List.map_cons, orbitUnit, if_neg hv]
      match p with
      | 0 => simp [partner]
      | 1 => simp [partner, hτ]
      | p + 2 =>
        rw [partner, List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
          List.getElem?_cons_succ]
        exact getElem?_partner hτ key os p

/-- The label of the image of a label under the involution that a state records at even depths. -/
def dualLabel (units : LevelUnits → List (List ℕ ⊕ List ℕ × List ℕ)) (s : List LevelUnits) :
    ℕ × ℕ → ℕ × ℕ
  | (0, p) => (0, p)
  | (n + 1, p) => (n + 1, partner ((s[n]?.map units).getD []) p)

/-- The size of a depth of a truncation. -/
theorem getD_sizes_eq {T : List (List (List ℕ))} (lv : ℕ → List V) (h0 : (lv 0).length = 1)
    (hrows : ∀ i, i < T.length → T.getD i [] = (lv (i + 1)).map (levelRow G (lv i))) {n : ℕ}
    (hn : n ≤ T.length) : (1 :: T.map List.length).getD n 0 = (lv n).length := by
  cases n with
  | zero => exact h0.symm
  | succ n =>
    rw [List.getD_cons_succ, List.getD_eq_getElem _ _ (by rw [List.length_map]; omega),
      List.getElem_map, ← List.getD_eq_getElem T [] (show n < T.length by omega),
      hrows n (by omega), List.length_map]

/-- A label lies within the depths and sizes of a truncation. -/
theorem label_bounds {T : List (List (List ℕ))} (lv : ℕ → List V) (h0 : (lv 0).length = 1)
    (hrows : ∀ i, i < T.length → T.getD i [] = (lv (i + 1)).map (levelRow G (lv i))) {a : ℕ × ℕ}
    (ha : a ∈ pieceLabels T) : a.1 ≤ T.length ∧ a.2 < (lv a.1).length := by
  obtain ⟨-, h2⟩ := mem_labelsFrom ha
  rw [Nat.sub_zero] at h2
  have hle : a.1 ≤ T.length := by
    by_contra hgt
    rw [List.getD_eq_default _ _ (by simp; omega)] at h2
    omega
  exact ⟨hle, (getD_sizes_eq lv h0 hrows hle) ▸ h2⟩

/-- **The vertices of a closed graph.** When a truncation recorded from the base holds all
depths, its labels are the vertices and its matrix is the whole graph. -/
theorem exists_equiv_pieceLabels (hG : G.IsGraded d) {T : List (List (List ℕ))}
    (lv : ℕ → List V) (h0 : (lv 0).length = 1)
    (hlv : ∀ i, i ≤ T.length → IsLevelList G i (lv i))
    (hrows : ∀ i, i < T.length → T.getD i [] = (lv (i + 1)).map (levelRow G (lv i)))
    (hfin : ∀ v, G.depth v ≤ T.length) :
    ∃ f : Fin (pieceLabels T).length ≃ V,
      (∀ i, f i = vertexAt G lv (pieceLabels T)[(i : ℕ)] ∧
        G.depth (f i) = ((pieceLabels T)[(i : ℕ)]).1) ∧
      ∀ i j, nearAdj G (f i) (f j) =
        pieceEntry T (pieceLabels T)[(i : ℕ)] (pieceLabels T)[(j : ℕ)] := by
  have hlab := fun a (ha : a ∈ pieceLabels T) => label_bounds lv h0 hrows ha
  have hdepth : ∀ a, a ∈ pieceLabels T → G.depth (vertexAt G lv a) = a.1 := fun a ha => by
    obtain ⟨h1, h2⟩ := hlab a ha
    rw [vertexAt, List.getD_eq_getElem _ _ h2]
    exact ((hlv _ h1).2 _).1 (List.getElem_mem h2)
  have hinj : ∀ a ∈ pieceLabels T, ∀ b ∈ pieceLabels T,
      vertexAt G lv a = vertexAt G lv b → a = b := by
    intro a ha b hb hab
    have h1 : a.1 = b.1 := by rw [← hdepth a ha, ← hdepth b hb, hab]
    obtain ⟨hla, ha2⟩ := hlab a ha
    have hb2 : b.2 < (lv a.1).length := h1 ▸ (hlab b hb).2
    simp only [vertexAt, ← h1] at hab
    rw [List.getD_eq_getElem _ _ ha2, List.getD_eq_getElem _ _ hb2] at hab
    exact Prod.ext h1 ((List.Nodup.getElem_inj_iff (hlv _ hla).1).1 hab)
  have hbij : Function.Bijective
      fun i : Fin (pieceLabels T).length => vertexAt G lv (pieceLabels T)[(i : ℕ)] := by
    refine ⟨fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff (nodup_labelsFrom _ _)).1
      (hinj _ (List.getElem_mem _) _ (List.getElem_mem _) hij)), fun v => ?_⟩
    obtain ⟨p, hp, hpv⟩ := List.mem_iff_getElem.1 (((hlv _ (hfin v)).2 v).2 rfl)
    have hmem : (G.depth v, p) ∈ pieceLabels T := mem_labelsFrom_of_lt (Nat.zero_le _) (by
      rw [Nat.sub_zero, getD_sizes_eq lv h0 hrows (hfin v)]
      exact hp)
    obtain ⟨i, hi, hia⟩ := List.mem_iff_getElem.1 hmem
    refine ⟨⟨i, hi⟩, ?_⟩
    simp only [hia, vertexAt, List.getD_eq_getElem _ _ hp, hpv]
  refine ⟨Equiv.ofBijective _ hbij, fun i => ⟨rfl, hdepth _ (List.getElem_mem _)⟩, fun i j => ?_⟩
  have hup : ∀ a ∈ pieceLabels T, ∀ b ∈ pieceLabels T, b.1 = a.1 + 1 →
      nearAdj G (vertexAt G lv a) (vertexAt G lv b) = pieceEntry T a b := by
    intro a ha b hb hab
    obtain ⟨hla, ha2⟩ := hlab a ha
    obtain ⟨hlb, hb2⟩ := hlab b hb
    have hb3 : b.2 < (lv (a.1 + 1)).length := hab ▸ hb2
    rw [pieceEntry, if_pos hab, hrows a.1 (by omega),
      nearAdj_of_succ (by rw [hdepth a ha, hdepth b hb, hab]), vertexAt, vertexAt, hab,
      List.getD_eq_getElem ((lv (a.1 + 1)).map _) [] (by rw [List.length_map]; exact hb3),
      List.getElem_map, levelRow,
      List.getD_eq_getElem ((lv a.1).map _) 0 (by rw [List.length_map]; exact ha2),
      List.getElem_map, List.getD_eq_getElem _ _ hb3, List.getD_eq_getElem _ _ ha2]
  simp only [Equiv.ofBijective_apply]
  have hi : (pieceLabels T)[(i : ℕ)] ∈ pieceLabels T := List.getElem_mem _
  have hj : (pieceLabels T)[(j : ℕ)] ∈ pieceLabels T := List.getElem_mem _
  generalize (pieceLabels T)[(i : ℕ)] = a at hi ⊢
  generalize (pieceLabels T)[(j : ℕ)] = b at hj ⊢
  by_cases h1 : b.1 = a.1 + 1
  · exact hup a hi b hj h1
  by_cases h2 : a.1 = b.1 + 1
  · rw [nearAdj_comm hG, hup b hj a hi h2]
    simp only [pieceEntry, if_pos h2, if_neg h1]
  · rw [nearAdj, hdepth a hi, hdepth b hj, if_neg (not_or.2 ⟨h1, h2⟩), pieceEntry, if_neg h1,
      if_neg h2]

/-- The test that the last depth is empty. -/
def endsEmpty (T : List (List (List ℕ))) : Bool :=
  (T.getLast?.map List.isEmpty).getD false

/-- A truncation from the depth `m` on whose last depth is empty holds all deeper vertices. -/
theorem depth_le_add_of_endsEmpty (hG : G.IsGraded d) {m : ℕ} {T : List (List (List ℕ))}
    (lv : ℕ → List V) (hlv : ∀ i, i ≤ T.length → IsLevelList G (m + i) (lv i))
    (hrows : ∀ i, i < T.length → T.getD i [] = (lv (i + 1)).map (levelRow G (lv i)))
    (h : endsEmpty T = true) (v : V) : G.depth v ≤ m + T.length := by
  rcases List.eq_nil_or_concat T with rfl | ⟨T₀, R, rfl⟩
  · simp [endsEmpty] at h
  simp only [List.concat_eq_append] at *
  simp only [endsEmpty, List.getLast?_concat, Option.map_some, Option.getD_some,
    List.isEmpty_iff] at h
  subst h
  have hlast : lv (T₀.length + 1) = [] := by
    have := hrows T₀.length (by simp)
    rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero, eq_comm,
      List.map_eq_nil_iff] at this
    exact this
  induction hk : G.depth v generalizing v with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨u, hu, -⟩ := hG.exists_parent v (by omega)
    have := ih u (by omega)
    simp only [List.length_append, List.length_singleton] at this ⊢
    by_contra hlt
    rcases Nat.lt_or_ge k (m + (T₀.length + 1)) with hk' | hk'
    · omega
    have hu' := ((hlv (T₀.length + 1) (by simp)).2 u).2 (by omega)
    rw [hlast] at hu'
    exact List.not_mem_nil hu'

/-- A truncation from the base whose last depth is empty holds all depths. -/
theorem depth_le_of_endsEmpty (hG : G.IsGraded d) {T : List (List (List ℕ))} (lv : ℕ → List V)
    (hlv : ∀ i, i ≤ T.length → IsLevelList G i (lv i))
    (hrows : ∀ i, i < T.length → T.getD i [] = (lv (i + 1)).map (levelRow G (lv i)))
    (h : endsEmpty T = true) (v : V) : G.depth v ≤ T.length := by
  simpa using depth_le_add_of_endsEmpty hG (m := 0) lv (by simpa using hlv) hrows h v

variable {V' : Type*} {G' : WGraph V'} {d' : ℝ} {D : DepthMatching G G'} {lv : ℕ → List V}
  {lv' : ℕ → List V'} {s : List LevelUnits}

/-- The point with a given position in a list of orbits has its image at the partner's position. -/
theorem getD_partner {W : Type*} {H : WGraph W} {n : ℕ}
    {τ : {v // H.depth v = n} → {v // H.depth v = n}} [DecidableEq {v // H.depth v = n}]
    (hτ : ∀ v, τ (τ v) = v) (key : {v // H.depth v = n} → List ℕ)
    (os : List {v // H.depth v = n}) {p : ℕ} {next : List W}
    (hnext : next = (os.flatMap (orbitList τ)).map Subtype.val) (hp : p < next.length)
    (v : {v // H.depth v = n}) (hv : v.1 = next.getD p H.base) :
    (τ v).1 = next.getD (partner (os.map (orbitUnit τ key)) p) H.base := by
  subst hnext
  rw [List.getD_eq_getElem _ _ hp, List.getElem_map] at hv
  have hget : (os.flatMap (orbitList τ))[p]? = some v := by
    rw [List.getElem?_eq_getElem (by rwa [List.length_map] at hp)]
    exact congrArg some (Subtype.ext hv.symm)
  have h2 := getElem?_partner hτ key os p
  rw [hget, Option.map_some] at h2
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, h2]
  rfl

/-- The involution of the first graph at an even depth, by position. -/
theorem IsTruncationFrom.left_vertexAt (h : IsTruncationFrom D 0 lv lv' s) {n p : ℕ}
    (hn : n ≤ s.length) (hev : Even n) (hp : p < (lv n).length) (v : {v // G.depth v = n})
    (hv : v.1 = vertexAt G lv (n, p)) :
    (D.left n v).1 = vertexAt G lv (dualLabel LevelUnits.leftUnits s (n, p)) := by
  classical
  cases n with
  | zero =>
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 h.length_left
    have hmem : (D.left 0 v).1 ∈ lv 0 :=
      ((h.isLevelList_left 0 (Nat.zero_le _)).2 _).2 (by rw [(D.left 0 v).2])
    rw [ha, List.mem_singleton] at hmem
    rw [ha, List.length_singleton, Nat.lt_one_iff] at hp
    simp [hmem, hp, vertexAt, dualLabel, ha]
  | succ n =>
    have hsn : n < s.length := by omega
    have hdesc := h.describes n hsn
    rw [Nat.zero_add] at hdesc
    cases hu : s[n] with
    | odd u =>
      rw [hu] at hdesc
      obtain ⟨hodd, -⟩ := hdesc
      exact absurd hev (Nat.not_even_iff_odd.2 hodd)
    | even l r =>
      rw [hu] at hdesc
      obtain ⟨-, os, os', hnext, hnext', hl, hr⟩ := hdesc
      simp only [vertexAt, dualLabel, List.getElem?_eq_getElem hsn, hu, Option.map_some,
        Option.getD_some, LevelUnits.leftUnits, hl]
      exact getD_partner (D.left_left (n + 1)) _ os hnext hp v hv

/-- The involution of the second graph at an even depth, by position. -/
theorem IsTruncationFrom.right_vertexAt (h : IsTruncationFrom D 0 lv lv' s) {n p : ℕ}
    (hn : n ≤ s.length) (hev : Even n) (hp : p < (lv' n).length) (v : {v // G'.depth v = n})
    (hv : v.1 = vertexAt G' lv' (n, p)) :
    (D.right n v).1 = vertexAt G' lv' (dualLabel LevelUnits.rightUnits s (n, p)) := by
  classical
  cases n with
  | zero =>
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 h.length_right
    have hmem : (D.right 0 v).1 ∈ lv' 0 :=
      ((h.isLevelList_right 0 (Nat.zero_le _)).2 _).2 (by rw [(D.right 0 v).2])
    rw [ha, List.mem_singleton] at hmem
    rw [ha, List.length_singleton, Nat.lt_one_iff] at hp
    simp [hmem, hp, vertexAt, dualLabel, ha]
  | succ n =>
    have hsn : n < s.length := by omega
    have hdesc := h.describes n hsn
    rw [Nat.zero_add] at hdesc
    cases hu : s[n] with
    | odd u =>
      rw [hu] at hdesc
      obtain ⟨hodd, -⟩ := hdesc
      exact absurd hev (Nat.not_even_iff_odd.2 hodd)
    | even l r =>
      rw [hu] at hdesc
      obtain ⟨-, os, os', hnext, hnext', hl, hr⟩ := hdesc
      simp only [vertexAt, dualLabel, List.getElem?_eq_getElem hsn, hu, Option.map_some,
        Option.getD_some, LevelUnits.rightUnits, hr]
      exact getD_partner (D.right_right (n + 1)) _ os' hnext' hp v hv

/-- The bijection at an odd depth keeps positions. -/
theorem IsTruncationFrom.across_vertexAt (h : IsTruncationFrom D 0 lv lv' s) {n p : ℕ}
    (hn : n ≤ s.length) (hodd : Odd n) (hp : p < (lv n).length) (v : {v // G.depth v = n})
    (hv : v.1 = vertexAt G lv (n, p)) :
    (D.across n hodd v).1 = vertexAt G' lv' (n, p) := by
  classical
  cases n with
  | zero => exact absurd hodd (by simp)
  | succ n =>
    have hsn : n < s.length := by omega
    have hdesc := h.describes n hsn
    rw [Nat.zero_add] at hdesc
    cases hu : s[n] with
    | even l r =>
      rw [hu] at hdesc
      exact absurd hdesc.1 (Nat.not_even_iff_odd.2 hodd)
    | odd u =>
      rw [hu] at hdesc
      obtain ⟨_, ws, hnext, hnext', -⟩ := hdesc
      have hw : p < ws.length := by rw [hnext, List.length_map] at hp; exact hp
      simp only [vertexAt] at hv ⊢
      rw [hnext, List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map] at hv
      rw [hnext', List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map,
        Subtype.ext hv]

/-- **A closed state identifies the pair.** A truncation from the base whose last depths are
empty gives bijections of the stored labels with the vertices that carry the depths, the edges,
the involutions at even depths and the bijection at odd depths. -/
theorem IsTruncationFrom.exists_identification (h : IsTruncationFrom D 0 lv lv' s)
    (hG : G.IsGraded d) (hG' : G'.IsGraded d')
    (hT : endsEmpty (s.map LevelUnits.leftRows) = true)
    (hT' : endsEmpty (s.map LevelUnits.rightRows) = true) :
    ∃ (f : Fin (pieceLabels (s.map LevelUnits.leftRows)).length ≃ V)
      (f' : Fin (pieceLabels (s.map LevelUnits.rightRows)).length ≃ V'),
      (∀ i j, nearAdj G (f i) (f j) = pieceEntry (s.map LevelUnits.leftRows)
        (pieceLabels (s.map LevelUnits.leftRows))[(i : ℕ)]
        (pieceLabels (s.map LevelUnits.leftRows))[(j : ℕ)]) ∧
      (∀ i j, nearAdj G' (f' i) (f' j) = pieceEntry (s.map LevelUnits.rightRows)
        (pieceLabels (s.map LevelUnits.rightRows))[(i : ℕ)]
        (pieceLabels (s.map LevelUnits.rightRows))[(j : ℕ)]) ∧
      (∀ i, G.depth (f i) = ((pieceLabels (s.map LevelUnits.leftRows))[(i : ℕ)]).1) ∧
      (∀ i, G'.depth (f' i) = ((pieceLabels (s.map LevelUnits.rightRows))[(i : ℕ)]).1) ∧
      (∀ (i j : Fin (pieceLabels (s.map LevelUnits.leftRows)).length) n
          (v : {v // G.depth v = n}), Even n → v.1 = f i →
        dualLabel LevelUnits.leftUnits s (pieceLabels (s.map LevelUnits.leftRows))[(i : ℕ)] =
          (pieceLabels (s.map LevelUnits.leftRows))[(j : ℕ)] → (D.left n v).1 = f j) ∧
      (∀ (i j : Fin (pieceLabels (s.map LevelUnits.rightRows)).length) n
          (v : {v // G'.depth v = n}), Even n → v.1 = f' i →
        dualLabel LevelUnits.rightUnits s (pieceLabels (s.map LevelUnits.rightRows))[(i : ℕ)] =
          (pieceLabels (s.map LevelUnits.rightRows))[(j : ℕ)] → (D.right n v).1 = f' j) ∧
      ∀ (i : Fin (pieceLabels (s.map LevelUnits.leftRows)).length)
        (j : Fin (pieceLabels (s.map LevelUnits.rightRows)).length) n (hodd : Odd n)
        (v : {v // G.depth v = n}), v.1 = f i →
        (pieceLabels (s.map LevelUnits.leftRows))[(i : ℕ)] =
          (pieceLabels (s.map LevelUnits.rightRows))[(j : ℕ)] →
            (D.across n hodd v).1 = f' j := by
  have hrow : ∀ i, i < s.length →
      (s.map LevelUnits.leftRows).getD i [] = (lv (i + 1)).map (levelRow G (lv i)) ∧
        (s.map LevelUnits.rightRows).getD i [] = (lv' (i + 1)).map (levelRow G' (lv' i)) := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getD_eq_getElem _ _
      (by rwa [List.length_map]), List.getElem_map, List.getElem_map]
    exact (h.describes i hi).rows_eq
  have hrowL := fun i (hi : i < (s.map LevelUnits.leftRows).length) =>
    (hrow i (by simpa using hi)).1
  have hrowR := fun i (hi : i < (s.map LevelUnits.rightRows).length) =>
    (hrow i (by simpa using hi)).2
  have hlv : ∀ i, i ≤ (s.map LevelUnits.leftRows).length → IsLevelList G i (lv i) :=
    fun i hi => by simpa using h.isLevelList_left i (by simpa using hi)
  have hlv' : ∀ i, i ≤ (s.map LevelUnits.rightRows).length → IsLevelList G' i (lv' i) :=
    fun i hi => by simpa using h.isLevelList_right i (by simpa using hi)
  obtain ⟨f, hf, hadj⟩ := exists_equiv_pieceLabels hG lv h.length_left hlv hrowL
    (depth_le_of_endsEmpty hG lv hlv hrowL hT)
  obtain ⟨f', hf', hadj'⟩ := exists_equiv_pieceLabels hG' lv' h.length_right hlv' hrowR
    (depth_le_of_endsEmpty hG' lv' hlv' hrowR hT')
  refine ⟨f, f', hadj, hadj', fun i => (hf i).2, fun i => (hf' i).2, ?_, ?_, ?_⟩
  · intro i j n v hev hv hij
    obtain ⟨h1, h2⟩ := hf i
    obtain ⟨hle, hlt⟩ := label_bounds lv h.length_left hrowL (List.getElem_mem i.isLt)
    rw [List.length_map] at hle
    rw [(hf j).1, ← hij]
    generalize (pieceLabels (s.map LevelUnits.leftRows))[(i : ℕ)] = a at h1 h2 hle hlt ⊢
    obtain ⟨b, c⟩ := a
    obtain rfl : n = b := by rw [← v.2, hv, h2]
    exact h.left_vertexAt hle hev hlt v (hv.trans h1)
  · intro i j n v hev hv hij
    obtain ⟨h1, h2⟩ := hf' i
    obtain ⟨hle, hlt⟩ := label_bounds lv' h.length_right hrowR (List.getElem_mem i.isLt)
    rw [List.length_map] at hle
    rw [(hf' j).1, ← hij]
    generalize (pieceLabels (s.map LevelUnits.rightRows))[(i : ℕ)] = a at h1 h2 hle hlt ⊢
    obtain ⟨b, c⟩ := a
    obtain rfl : n = b := by rw [← v.2, hv, h2]
    exact h.right_vertexAt hle hev hlt v (hv.trans h1)
  · intro i j n hodd v hv hij
    obtain ⟨h1, h2⟩ := hf i
    obtain ⟨hle, hlt⟩ := label_bounds lv h.length_left hrowL (List.getElem_mem i.isLt)
    rw [List.length_map] at hle
    rw [(hf' j).1, ← hij]
    generalize (pieceLabels (s.map LevelUnits.leftRows))[(i : ℕ)] = a at h1 h2 hle hlt ⊢
    obtain ⟨b, c⟩ := a
    obtain rfl : n = b := by rw [← v.2, hv, h2]
    exact h.across_vertexAt hle hodd hlt v (hv.trans h1)

end Enumeration

end SmallIndexSubfactors
