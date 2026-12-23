/-
The image of an edge under an encoded piecewise linear homeomorphism is its label walk.
-/
import Canon.Lemmas.Covering.TransportCochain
import Canon.Lemmas.NormalSurfaces.Conjugacy.EdgeWalk
import Canon.Lemmas.NormalSurfaces.Conjugacy.Interface
import Canon.Lemmas.NormalSurfaces.Conjugacy.StraightPath
import Mathlib.Data.List.Chain

/-!
# Edge images as walks

For encoded data of a homeomorphism `f` of the space of a list of simplices and two labels `v`, `w`
of one simplex, the walk `edgeWalk` runs along edges of the complex, and every path transport has
the same value on the image of the edge as on the walk with two short segments at its ends.

* `edgeWalk_ne_nil`, `isChain_edgeWalk`: the walk is an edge walk of the complex.
* `edgeWalk_ends`: it leads from the label of one end to that of the other.
* `segVal_map_edge`: its path transport is that of the image of the edge.
-/

open AbstractSimplicialComplex Manifold3 PLEncoding

namespace NormalSurfaces.Conjugacy

/-- The point of the label `v`. -/
def labelPoint (n v : ℕ) : Fin (n + 1) → ℝ :=
  fun i => if (i : ℕ) = v then 1 else 0

/-- The closed face of the standard simplex on the labels in `m`. -/
def faceSet (n : ℕ) (m : List ℕ) : Set (Fin (n + 1) → ℝ) :=
  closedFace (Finset.univ.filter fun i : Fin (n + 1) => (i : ℕ) ∈ m)

/-- The product of `σ` along the steps of a walk. -/
def walkVal {G : Type*} [Group G] (σ : ℕ → ℕ → G) : List ℕ → G
  | a :: b :: r => σ a b * walkVal σ (b :: r)
  | _ => 1

theorem mem_faceSet {n : ℕ} {m : List ℕ} {x : Fin (n + 1) → ℝ} : x ∈ faceSet n m ↔
    x ∈ stdSimplex ℝ (Fin (n + 1)) ∧ ∀ i : Fin (n + 1), (i : ℕ) ∉ m → x i = 0 := by
  simp [faceSet, closedFace]

theorem convex_faceSet (n : ℕ) (m : List ℕ) : Convex ℝ (faceSet n m) :=
  fun x hx y hy s t hs ht hst => mem_faceSet.2 ⟨convex_stdSimplex ℝ _ hx.1 hy.1 hs ht hst,
    fun i hi => by simp [(mem_faceSet.1 hx).2 i hi, (mem_faceSet.1 hy).2 i hi]⟩

theorem faceSet_subset {c : ℕ × List (List ℕ)} {m m' : List ℕ} (hm : m ∈ c.2) (h : m' ⊆ m) :
    faceSet c.1 m' ⊆ tetrahedraSpace c :=
  fun _ hx => mem_tetrahedraSpace.2
    ⟨m, hm, hx.1, fun i hi => (mem_faceSet.1 hx).2 i fun h' => hi (h h')⟩

theorem labelPoint_mem {n v : ℕ} {m : List ℕ} (hv : v ≤ n) (hvm : v ∈ m) :
    labelPoint n v ∈ faceSet n m := by
  refine mem_faceSet.2 ⟨⟨fun i => by simp only [labelPoint]; split_ifs <;> norm_num, ?_⟩,
    fun i hi => ?_⟩
  · rw [Finset.sum_eq_single (⟨v, by omega⟩ : Fin (n + 1))] <;>
      simp +contextual [labelPoint, Fin.ext_iff]
  · exact if_neg fun (h : (i : ℕ) = v) => hi (h ▸ hvm)

variable {n v w : ℕ}

/-- Two points of an edge with the same coordinate at one end are equal. -/
theorem eq_of_mem_pair {x y : Fin (n + 1) → ℝ} (hx : x ∈ faceSet n [v, w])
    (hy : y ∈ faceSet n [v, w]) (hw : w ≤ n)
    (h : x ⟨w, by omega⟩ = y ⟨w, by omega⟩) : x = y := by
  funext i
  by_cases hiw : i = ⟨w, by omega⟩
  · exact hiw ▸ h
  by_cases hiv : (i : ℕ) = v
  · have key : ∀ z ∈ faceSet n [v, w], z i + z ⟨w, by omega⟩ = 1 := fun z hz => by
      rw [← hz.1.2, ← Finset.sum_pair hiw]
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => (mem_faceSet.1 hz).2 j ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun e => hj.1 (Fin.ext (e.trans hiv.symm)), fun e => hj.2 (Fin.ext e)⟩
    linarith [key x hx, key y hy]
  · rw [(mem_faceSet.1 hx).2 i, (mem_faceSet.1 hy).2 i] <;>
      simp [hiv, show (i : ℕ) ≠ w from fun e => hiw (Fin.ext e)]

theorem mem_segment_of_mem_pair (hw : w ≤ n) {x y z : Fin (n + 1) → ℝ}
    (hx : x ∈ faceSet n [v, w]) (hy : y ∈ faceSet n [v, w]) (hz : z ∈ faceSet n [v, w])
    (h1 : x ⟨w, by omega⟩ ≤ y ⟨w, by omega⟩) (h2 : y ⟨w, by omega⟩ ≤ z ⟨w, by omega⟩) :
    y ∈ segment ℝ x z := by
  have hmem : y ⟨w, by omega⟩ ∈ segment ℝ (x ⟨w, by omega⟩) (z ⟨w, by omega⟩) := by
    rw [segment_eq_Icc (h1.trans h2)]
    exact ⟨h1, h2⟩
  obtain ⟨s, t, hs, ht, hst, he⟩ := hmem
  exact ⟨s, t, hs, ht, hst, eq_of_mem_pair (convex_faceSet n _ hx hz hs ht hst) hy hw
    (by simpa using he)⟩

private theorem exists_pos_weight {s : Finset ℕ} {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j)
    (hsum : ∑ j ∈ s, u j = 1) : ∃ j ∈ s, 0 < u j := by
  obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  exact ⟨j, hj, (hu j).lt_of_ne hne.symm⟩

variable {c : ℕ × List (List ℕ)} {P L : List (List ℕ)}

theorem point_mem_pair (h : IsRationalSubdivision c P L) {j : ℕ}
    (hj : j ∈ edgeCandidates P L v w) : point c.1 P j ∈ faceSet c.1 [v, w] := by
  obtain ⟨hlt, ⟨l, hl, hjl⟩, hon⟩ := mem_edgeCandidates.1 hj
  obtain ⟨m, -, hm⟩ := exists_support_face h hl hjl
  refine mem_faceSet.2 ⟨(hm j hjl).1, fun i hi => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
  rw [point_apply]
  rcases hon i (by rw [(length_of_subdivision h hlt).1]; exact i.2) with e | e | e
  · exact absurd e hi.1
  · exact absurd e hi.2
  · rw [e, Nat.cast_zero, zero_div]

theorem mem_edgeCandidates_of_mem_pair (h : IsRationalSubdivision c P L) {l : List ℕ}
    (hl : l ∈ L) {j : ℕ} (hj : j ∈ l) (hp : point c.1 P j ∈ faceSet c.1 [v, w]) :
    j ∈ edgeCandidates P L v w := by
  refine mem_edgeCandidates.2 ⟨lt_length_of_mem h hl hj, ⟨l, hl, hj⟩, fun i hi => ?_⟩
  rw [(length_of_subdivision h (lt_length_of_mem h hl hj)).1] at hi
  by_cases hvw : i = v ∨ i = w
  · exact hvw.imp id Or.inl
  · refine Or.inr (Or.inr ?_)
    have h0 := hp.2 ⟨i, hi⟩ (by simpa using hvw)
    rw [point_apply, div_eq_zero_iff, Nat.cast_eq_zero, Nat.cast_eq_zero] at h0
    exact h0.resolve_right (length_of_subdivision h (lt_length_of_mem h hl hj)).2

theorem pairwise_edgeNumbers' (h : IsRationalSubdivision c P L) (hw : w ≤ c.1) :
    (edgeNumbers P L v w).Pairwise fun i j =>
      point c.1 P i ⟨w, by omega⟩ < point c.1 P j ⟨w, by omega⟩ :=
  pairwise_edgeNumbers (fun _ hj => (length_of_subdivision h (mem_edgeCandidates.1 hj).1).2)
    fun _ hi _ hj e => eq_of_point_eq h (mem_edgeCandidates.1 hi).2.1 (mem_edgeCandidates.1 hj).2.1
      (eq_of_mem_pair (point_mem_pair h hi) (point_mem_pair h hj) hw e)

/-- In a combination of points of one simplex that lies on an edge, every point with a positive
weight lies on that edge. -/
theorem mem_edgeCandidates_of_combination (h : IsRationalSubdivision c P L) {l : List ℕ}
    (hl : l ∈ L) {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j)
    (hx : ∑ j ∈ l.toFinset, u j • point c.1 P j ∈ faceSet c.1 [v, w]) {j : ℕ}
    (hj : j ∈ l) (hpos : 0 < u j) : j ∈ edgeCandidates P L v w := by
  obtain ⟨m, -, hm⟩ := exists_support_face h hl hj
  refine mem_edgeCandidates_of_mem_pair h hl hj ⟨(hm j hj).1, fun i hi => ?_⟩
  have h0 := hx.2 i hi
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
  exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun k hk =>
    mul_nonneg (hu k) ((hm k (List.mem_toFinset.1 hk)).1.1 i)).1 h0 j
      (List.mem_toFinset.2 hj))).resolve_left hpos.ne'

/-- An end of an edge of the complex is a point of the subdivision on that edge. -/
theorem exists_point_eq_labelPoint (h : IsRationalSubdivision c P L) {m : List ℕ} (hm : m ∈ c.2)
    {a : ℕ} (ha : a ≤ c.1) (ham : a ∈ m) (hav : a = v ∨ a = w) :
    ∃ j ∈ edgeCandidates P L v w, point c.1 P j = labelPoint c.1 a := by
  obtain ⟨l, hl, u, hu, hsum, he⟩ := exists_combination_points h
    (faceSet_subset hm (List.Subset.refl m) (labelPoint_mem ha ham))
  obtain ⟨j, hj, hpos⟩ : ∃ j ∈ l.toFinset, 0 < u j :=
    exists_pos_weight hu hsum
  refine ⟨j, mem_edgeCandidates_of_combination h hl hu (he ▸ labelPoint_mem ha (by simp [hav]))
    (List.mem_toFinset.1 hj) hpos, ?_⟩
  obtain ⟨m', -, hm'⟩ := exists_support_face h hl (List.mem_toFinset.1 hj)
  have hzero : ∀ i : Fin (c.1 + 1), (i : ℕ) ≠ a → point c.1 P j i = 0 := fun i hi => by
    have h0 := congrFun he i
    simp only [labelPoint, hi, if_false, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun k hk =>
      mul_nonneg (hu k) ((hm' k (List.mem_toFinset.1 hk)).1.1 i)).1 h0 j hj)).resolve_left hpos.ne'
  have h1 : point c.1 P j ⟨a, by omega⟩ = 1 := by
    rw [← (hm' j (List.mem_toFinset.1 hj)).1.2]
    exact (Finset.sum_eq_single _ (fun i _ hi => hzero i fun e => hi (Fin.ext e))
      fun e => absurd (Finset.mem_univ _) e).symm
  funext i
  simp only [labelPoint]
  split_ifs with hi
  · exact (congrArg (point c.1 P j) (Fin.ext hi)).trans h1
  · exact hzero i hi

/-- Points that follow each other on an edge are points of one simplex. -/
theorem isChain_edgeNumbers (h : IsRationalSubdivision c P L) {m : List ℕ} (hm : m ∈ c.2)
    (hv : v ∈ m) (hwm : w ∈ m) (hw : w ≤ c.1) :
    (edgeNumbers P L v w).IsChain fun i j => ∃ l ∈ L, i ∈ l ∧ j ∈ l := by
  have hp := pairwise_edgeNumbers' (v := v) h hw
  set ps := edgeNumbers P L v w with hps
  set τ : ℕ → ℝ := fun j => point c.1 P j ⟨w, by omega⟩ with hτ
  have hmem : ∀ j ∈ ps, point c.1 P j ∈ faceSet c.1 [v, w] := fun j hj =>
    point_mem_pair h (mem_edgeNumbers.1 hj)
  rw [List.isChain_iff_getElem]
  intro r hr
  set a := ps[r] with ha
  set b := ps[r + 1] with hb
  have hab : τ a < τ b := List.pairwise_iff_getElem.1 hp r (r + 1) (by omega) hr (by omega)
  have hcases : ∀ k ∈ ps, τ k ≤ τ a ∨ τ b ≤ τ k := fun k hk => by
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hk
    rcases lt_trichotomy s r with h' | rfl | h'
    · exact Or.inl (List.pairwise_iff_getElem.1 hp s r hs (by omega) h').le
    · exact Or.inl le_rfl
    · rcases (Nat.succ_le_of_lt h').eq_or_lt with rfl | h''
      · exact Or.inr le_rfl
      · exact Or.inr (List.pairwise_iff_getElem.1 hp (r + 1) s hr hs h'').le
  have hmid : (1 / 2 : ℝ) • point c.1 P a + (1 / 2 : ℝ) • point c.1 P b ∈ faceSet c.1 [v, w] :=
    convex_faceSet _ _ (hmem a (List.getElem_mem _)) (hmem b (List.getElem_mem _)) (by norm_num)
      (by norm_num) (by norm_num)
  obtain ⟨l, hl, u, hu, hsum, he⟩ := exists_combination_points h
    (faceSet_subset hm (by simp [hv, hwm]) hmid)
  set μ : ℝ := (1 / 2) * τ a + (1 / 2) * τ b with hμ
  have hval : ∑ j ∈ l.toFinset, u j * (τ j - μ) = 0 := by
    have h0 := congrFun he ⟨w, by omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h0
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
    exact sub_eq_zero.2 h0
  have hcand : ∀ j ∈ l.toFinset, 0 < u j → j ∈ ps := fun j hj hp' => mem_edgeNumbers.2
    (mem_edgeCandidates_of_combination h hl hu (he ▸ hmid) (List.mem_toFinset.1 hj) hp')
  obtain ⟨i, hi, hi0, hiμ⟩ : ∃ i ∈ l.toFinset, 0 < u i ∧ τ i ≤ μ := by
    by_contra hno
    push Not at hno
    obtain ⟨i, hi, hi0⟩ : ∃ i ∈ l.toFinset, 0 < u i :=
      exists_pos_weight hu hsum
    exact (Finset.sum_pos' (fun j hj => (hu j).eq_or_lt.elim (fun e => by simp [← e])
      fun e => (mul_pos e (sub_pos.2 (hno j hj e))).le)
      ⟨i, hi, mul_pos hi0 (sub_pos.2 (hno i hi hi0))⟩).ne' hval
  obtain ⟨k, hk, hk0, hkμ⟩ : ∃ k ∈ l.toFinset, 0 < u k ∧ μ ≤ τ k := by
    by_contra hno
    push Not at hno
    exact (Finset.sum_neg' (fun j hj => (hu j).eq_or_lt.elim (fun e => by simp [← e])
      fun e => (mul_neg_of_pos_of_neg e (sub_neg.2 (hno j hj e))).le)
      ⟨i, hi, mul_neg_of_pos_of_neg hi0 (sub_neg.2 (hno i hi hi0))⟩).ne hval
  have hia : τ i ≤ τ a := (hcases i (hcand i hi hi0)).resolve_right fun e => by linarith
  have hbk : τ b ≤ τ k := (hcases k (hcand k hk hk0)).resolve_left fun e => by linarith
  have hin : ∀ j ∈ ps, τ i ≤ τ j → τ j ≤ τ k → j ∈ l := fun j hj h1 h2 => by
    rcases eq_or_eq_of_mem_segment h hl (List.mem_toFinset.1 hi) (List.mem_toFinset.1 hk)
      (mem_edgeCandidates.1 (mem_edgeNumbers.1 hj)).2.1 (mem_segment_of_mem_pair hw
        (hmem i (hcand i hi hi0)) (hmem j hj) (hmem k (hcand k hk hk0)) h1 h2) with rfl | rfl
    exacts [List.mem_toFinset.1 hi, List.mem_toFinset.1 hk]
  exact ⟨l, hl, hin a (List.getElem_mem _) hia (by linarith),
    hin b (List.getElem_mem _) (by linarith) hbk⟩

/-- The label of a point of a simplex belongs to every simplex that supports the point. -/
theorem supportLabel_spec (h : IsRationalSubdivision c P L) {j : ℕ} (hj : j < P.length) :
    supportLabel (P.getD j []) ≤ c.1 ∧ ∀ m : List ℕ, (∀ i : Fin (c.1 + 1), (i : ℕ) ∉ m →
      point c.1 P j i = 0) → supportLabel (P.getD j []) ∈ m := by
  obtain ⟨hlen, hsum⟩ := length_of_subdivision h hj
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ P.getD j [], x ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hsum (List.sum_eq_zero hno)
  have hlt : supportLabel (P.getD j []) < (P.getD j []).length :=
    List.findIdx_lt_length_of_exists ⟨x, hx, by simpa using hx0⟩
  refine ⟨by omega, fun m hm => by_contra fun hno => ?_⟩
  have hne : (P.getD j [])[supportLabel (P.getD j [])] ≠ 0 := by
    simpa [supportLabel] using List.findIdx_getElem (w := hlt)
  have h0 := hm ⟨supportLabel (P.getD j []), by omega⟩ hno
  rw [point_apply, div_eq_zero_iff, Nat.cast_eq_zero, Nat.cast_eq_zero] at h0
  refine hne ?_
  have := h0.resolve_right hsum
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at this

variable {e : List (List ℕ) × List (List ℕ) × List (List ℕ)}
  {f : tetrahedraSpace c ≃ₜ tetrahedraSpace c}

theorem isChain_edgeWalk (h : IsEncodingOf c e f) {m : List ℕ} (hm : m ∈ c.2) (hv : v ∈ m)
    (hwm : w ∈ m) (hw : w ≤ c.1) :
    (edgeWalk e v w).IsChain (fun a b => ∃ m ∈ c.2, a ∈ m ∧ b ∈ m) ∧
      ∀ a ∈ edgeWalk e v w, a ≤ c.1 := by
  refine ⟨List.isChain_map_of_isChain _ ?_
    (isChain_edgeNumbers (source_subdivision h) hm hv hwm hw),
    fun a ha => ?_⟩
  · rintro i j ⟨l, hl, hi, hj⟩
    obtain ⟨m', hm', hsup⟩ := exists_support_face (target_subdivision h) hl hi
    have ht := target_subdivision h
    exact ⟨m', hm', (supportLabel_spec ht (lt_length_of_mem ht hl hi)).2 m' (hsup i hi).2,
      (supportLabel_spec ht (lt_length_of_mem ht hl hj)).2 m' (hsup j hj).2⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    obtain ⟨-, ⟨l, hl, hjl⟩, -⟩ := mem_edgeCandidates.1 (mem_edgeNumbers.1 hj)
    have ht := target_subdivision h
    exact (supportLabel_spec ht (lt_length_of_mem ht hl hjl)).1

theorem edgeWalk_ne_nil (h : IsEncodingOf c e f) {m : List ℕ} (hm : m ∈ c.2) (hv : v ∈ m)
    (hvc : v ≤ c.1) : edgeWalk e v w ≠ [] := by
  obtain ⟨j, hj, -⟩ := exists_point_eq_labelPoint (w := w) (source_subdivision h) hm hvc hv
    (Or.inl rfl)
  exact List.ne_nil_of_mem (List.mem_map_of_mem (mem_edgeNumbers.2 hj))

/-- Along points that follow each other in simplices, a path transport on the image of an edge takes
the value of the label walk, up to the segments from the two end points to their labels. -/
theorem segVal_map_chain {G : Type*} [Group G]
    {hol : PathTransport (tetrahedraSpace c) G}
    (h : IsEncodingOf c e f) {m : List ℕ} (hm : m ∈ c.2) (hv : v ∈ m) (hwm : w ∈ m) :
    ∀ (l : List ℕ) (i : ℕ), (∀ j ∈ i :: l, j ∈ edgeCandidates e.1 e.2.2 v w) →
      (i :: l).IsChain (fun i j => ∃ l ∈ e.2.2, i ∈ l ∧ j ∈ l) →
      segVal (X := tetrahedraSpace c) (hol.comap (f : C(tetrahedraSpace c, tetrahedraSpace c)))
          (point c.1 e.1 i) (point c.1 e.1 ((i :: l).getLast (List.cons_ne_nil _ _))) =
        segVal hol (point c.1 e.2.1 i) (labelPoint c.1 (supportLabel (e.2.1.getD i []))) *
          walkVal (fun a b => segVal hol (labelPoint c.1 a) (labelPoint c.1 b))
            ((i :: l).map fun j => supportLabel (e.2.1.getD j [])) *
          segVal hol (labelPoint c.1 (supportLabel (e.2.1.getD
              ((i :: l).getLast (List.cons_ne_nil _ _)) [])))
            (point c.1 e.2.1 ((i :: l).getLast (List.cons_ne_nil _ _))) := by
  classical
  have hK : faceSet c.1 [v, w] ⊆ tetrahedraSpace c :=
    faceSet_subset hm (by simp [hv, hwm])
  have hedge : ∀ j, j ∈ edgeCandidates e.1 e.2.2 v w →
      point c.1 e.1 j ∈ faceSet c.1 [v, w] := fun j hj => point_mem_pair (source_subdivision h) hj
  have hlabel : ∀ l ∈ e.2.2, ∀ i ∈ l, ∀ j ∈ l, ∃ K, Convex ℝ K ∧ K ⊆ tetrahedraSpace c ∧
      point c.1 e.2.1 i ∈ K ∧ point c.1 e.2.1 j ∈ K ∧
      labelPoint c.1 (supportLabel (e.2.1.getD i [])) ∈ K ∧
      labelPoint c.1 (supportLabel (e.2.1.getD j [])) ∈ K := fun l hl i hi j hj => by
    obtain ⟨m', hm', hsup⟩ := exists_support_face (target_subdivision h) hl hi
    have hlab : ∀ k ∈ l, labelPoint c.1 (supportLabel (e.2.1.getD k [])) ∈ faceSet c.1 m' :=
      fun k hk => by
        obtain ⟨hle, hin⟩ := supportLabel_spec (target_subdivision h)
          (lt_length_of_mem (target_subdivision h) hl hk)
        exact labelPoint_mem hle (hin m' (hsup k hk).2)
    exact ⟨_, convex_faceSet c.1 m', faceSet_subset hm' (List.Subset.refl _),
      mem_faceSet.2 (hsup i hi), mem_faceSet.2 (hsup j hj), hlab i hi, hlab j hj⟩
  intro l
  induction l with
  | nil =>
    intro i hc _
    obtain ⟨-, ⟨s, hs, his⟩, -⟩ := mem_edgeCandidates.1 (hc i (by simp))
    obtain ⟨K, hKc, hKX, hq, -, hL, -⟩ := hlabel s hs i his i his
    simp only [List.getLast_singleton, List.map_cons, List.map_nil, walkVal]
    rw [segVal_self (convex_faceSet _ _) hK (hedge i (hc i (by simp))), mul_one,
      segVal_mul_symm hKc hKX hq hL]
  | cons j r ih =>
    intro i hc hchain
    obtain ⟨⟨s, hs, his, hjs⟩, hchain⟩ := List.isChain_cons_cons.1 hchain
    have hmem : ∀ k ∈ j :: r, k ∈ edgeCandidates e.1 e.2.2 v w :=
      fun k hk => hc k (List.mem_cons_of_mem _ hk)
    have ih := ih j hmem hchain
    have hlastMem : (j :: r).getLast (List.cons_ne_nil _ _) ∈ j :: r := List.getLast_mem _
    rw [List.getLast_cons_cons]
    have hKe := convex_faceSet c.1 [v, w]
    rw [← segVal_mul hKe hK (hedge i (hc i (by simp))) (hedge j (hmem j (by simp)))
      (hedge _ (hmem _ hlastMem)), ih]
    have himage : segVal (X := tetrahedraSpace c)
        (hol.comap (f : C(tetrahedraSpace c, tetrahedraSpace c)))
        (point c.1 e.1 i) (point c.1 e.1 j) =
          segVal hol (point c.1 e.2.1 i) (point c.1 e.2.1 j) := by
      let x : tetrahedraSpace c := ⟨_, hK (hedge i (hc i (by simp)))⟩
      let y : tetrahedraSpace c := ⟨_, hK (hedge j (hmem j (by simp)))⟩
      obtain ⟨γ, hγ⟩ := exists_isStraight x y
        ((hKe.segment_subset (hedge i (hc i (by simp))) (hedge j (hmem j (by simp)))).trans hK)
      have hline : ∀ t : unitInterval, (f (γ t) : Fin (c.1 + 1) → ℝ) =
          (1 - (t : ℝ)) • point c.1 e.2.1 i + (t : ℝ) • point c.1 e.2.1 j := fun t =>
        apply_segment h hs his hjs t.2.1 t.2.2 (γ t) (hγ t)
      have hx : (f x : Fin (c.1 + 1) → ℝ) = point c.1 e.2.1 i := by simpa using hline 0
      have hy : (f y : Fin (c.1 + 1) → ℝ) = point c.1 e.2.1 j := by simpa using hline 1
      rw [← hx, ← hy]
      refine (segVal_eq _ hγ).trans (segVal_eq hol (γ := γ.map f.continuous) fun t => ?_).symm
      rw [hx, hy]
      exact hline t
    obtain ⟨K, hKc, hKX, hqi, hqj, hLi, hLj⟩ := hlabel s hs i his j hjs
    rw [himage, ← segVal_mul hKc hKX hqi hLi hqj, ← segVal_mul hKc hKX hLi hLj hqj]
    simp only [List.map_cons, walkVal, mul_assoc]
    rw [← mul_assoc (segVal hol (labelPoint c.1 (supportLabel (e.2.1.getD j [])))
      (point c.1 e.2.1 j)), segVal_mul_symm hKc hKX hLj hqj, one_mul]

/-- The points on an edge start at one of its ends and stop at the other. -/
theorem exists_edgeNumbers_ends (h : IsEncodingOf c e f) {m : List ℕ} (hm : m ∈ c.2) (hv : v ∈ m)
    (hwm : w ∈ m) (hvc : v ≤ c.1) (hw : w ≤ c.1) (hvw : v ≠ w) :
    ∃ i r, edgeNumbers e.1 e.2.2 v w = i :: r ∧ point c.1 e.1 i = labelPoint c.1 v ∧
      point c.1 e.1 ((i :: r).getLast (List.cons_ne_nil _ _)) = labelPoint c.1 w := by
  have hp := pairwise_edgeNumbers' (v := v) (source_subdivision h) hw
  obtain ⟨a, ha, hav⟩ := exists_point_eq_labelPoint (v := v) (w := w) (source_subdivision h) hm
    hvc hv (.inl rfl)
  obtain ⟨b, hb, hbw⟩ := exists_point_eq_labelPoint (v := v) (w := w) (source_subdivision h) hm
    hw hwm (.inr rfl)
  rw [← mem_edgeNumbers] at ha hb
  obtain ⟨i, r, hps⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ha)
  rw [hps] at hp ha hb
  have hbound : ∀ j ∈ i :: r, 0 ≤ point c.1 e.1 j ⟨w, by omega⟩ ∧
      point c.1 e.1 j ⟨w, by omega⟩ ≤ 1 := fun j hj => by
    have hmem := point_mem_pair (source_subdivision h) (mem_edgeNumbers.1 (hps ▸ hj))
    exact ⟨hmem.1.1 _, (mem_Icc_of_mem_stdSimplex hmem.1 _).2⟩
  refine ⟨i, r, hps, ?_, ?_⟩
  · rcases List.mem_cons.1 ha with rfl | ha'
    · exact hav
    · have hlt := List.rel_of_pairwise_cons hp ha'
      rw [hav] at hlt
      simp only [labelPoint, Ne.symm hvw, if_false] at hlt
      exact absurd (hbound i (by simp)).1 hlt.not_ge
  · obtain ⟨k, hk, hkb⟩ := List.getElem_of_mem hb
    have hend : (i :: r).getLast (List.cons_ne_nil _ _) = (i :: r)[r.length] := by
      simp [List.getLast_eq_getElem]
    rcases (Nat.lt_succ_iff.1 (by simpa using hk)).lt_or_eq with hlt | rfl
    · have := List.pairwise_iff_getElem.1 hp k r.length hk (by simp) hlt
      rw [hkb, hbw, ← hend] at this
      simp only [labelPoint, if_true] at this
      exact absurd (hbound _ (List.getLast_mem _)).2 this.not_ge
    · rw [hend, hkb, hbw]

/-- The numbers on an edge from a label to itself are one number, that of the label. -/
theorem edgeNumbers_self (h : IsEncodingOf c e f) {m : List ℕ} (hm : m ∈ c.2) (hv : v ∈ m)
    (hvc : v ≤ c.1) :
    ∃ i, edgeNumbers e.1 e.2.2 v v = [i] ∧ point c.1 e.1 i = labelPoint c.1 v := by
  have hp := pairwise_edgeNumbers' (v := v) (source_subdivision h) hvc
  have hpt : ∀ j ∈ edgeNumbers e.1 e.2.2 v v, point c.1 e.1 j = labelPoint c.1 v := fun j hj => by
    have hmem := point_mem_pair (source_subdivision h) (mem_edgeNumbers.1 hj)
    refine eq_of_mem_pair hmem (labelPoint_mem hvc (by simp)) hvc ?_
    rw [show labelPoint c.1 v ⟨v, by omega⟩ = 1 by simp [labelPoint], ← hmem.1.2]
    exact (Finset.sum_eq_single _ (fun j _ hj => hmem.2 j fun hj' =>
      hj (Fin.ext (by simpa using hj'))) (by simp)).symm
  obtain ⟨a, ha, -⟩ := exists_point_eq_labelPoint (v := v) (w := v) (source_subdivision h) hm
    hvc hv (.inl rfl)
  obtain ⟨i, r, hps⟩ :=
    List.exists_cons_of_ne_nil (List.ne_nil_of_mem (mem_edgeNumbers.2 ha))
  obtain _ | ⟨j, r⟩ := r
  · exact ⟨i, hps, hpt i (by simp [hps])⟩
  · rw [hps] at hp hpt
    have := List.rel_of_pairwise_cons hp (List.mem_cons_self (a := j) (l := r))
    rw [hpt i (by simp), hpt j (by simp)] at this
    exact absurd this (lt_irrefl _)

/-- The label that the walks through the image of the corner `v` pass. -/
def imageLabel (e : List (List ℕ) × List (List ℕ) × List (List ℕ)) (v : ℕ) : ℕ :=
  (edgeWalk e v v).headD 0

theorem edgeWalk_self (h : IsEncodingOf c e f) {m : List ℕ} (hm : m ∈ c.2) (hv : v ∈ m)
    (hvc : v ≤ c.1) : edgeWalk e v v = [imageLabel e v] := by
  obtain ⟨i, hi, -⟩ := edgeNumbers_self h hm hv hvc
  simp [imageLabel, edgeWalk, hi]

/-- The walk of an edge leads from the label of one end to that of the other. -/
theorem edgeWalk_ends (h : IsEncodingOf c e f) {m : List ℕ} (hm : m ∈ c.2) (hv : v ∈ m)
    (hwm : w ∈ m) (hvc : v ≤ c.1) (hw : w ≤ c.1) :
    (edgeWalk e v w).headD 0 = imageLabel e v ∧
      (edgeWalk e v w).getLastD 0 = imageLabel e w := by
  rcases eq_or_ne v w with rfl | hvw
  · simp [edgeWalk_self h hm hv hvc]
  obtain ⟨i, r, hps, hi, hlast⟩ := exists_edgeNumbers_ends h hm hv hwm hvc hw hvw
  obtain ⟨a, hva, hav⟩ := edgeNumbers_self h hm hv hvc
  obtain ⟨b, hwb, hbw⟩ := edgeNumbers_self h hm hwm hw
  have huse : ∀ {v w : ℕ} {j}, j ∈ edgeNumbers e.1 e.2.2 v w → ∃ l ∈ e.2.2, j ∈ l := fun hj =>
    (mem_edgeCandidates.1 (mem_edgeNumbers.1 hj)).2.1
  have hia : i = a := eq_of_point_eq (source_subdivision h) (huse (v := v) (w := w) (by simp [hps]))
    (huse (v := v) (w := v) (by simp [hva])) (hi.trans hav.symm)
  have hlb : (i :: r).getLast (List.cons_ne_nil _ _) = b := eq_of_point_eq (source_subdivision h)
    (huse (v := v) (w := w) (by rw [hps]; exact List.getLast_mem _))
    (huse (v := w) (w := w) (by simp [hwb]))
    (hlast.trans hbw.symm)
  constructor
  · simp [imageLabel, edgeWalk, hps, hva, hia]
  · rw [edgeWalk, hps, List.getLastD_eq_getLast?, List.getLast?_map,
      List.getLast?_eq_some_getLast (List.cons_ne_nil i r), hlb]
    simp [imageLabel, edgeWalk, hwb]

/-- A path transport takes on the image of an edge of the complex the value of the label walk,
with the two segments that join the images of its ends to the first and the last label. -/
theorem segVal_map_edge {G : Type*} [Group G]
    {hol : PathTransport (tetrahedraSpace c) G}
    (h : IsEncodingOf c e f) {m : List ℕ} (hm : m ∈ c.2) (hv : v ∈ m) (hwm : w ∈ m)
    (hvc : v ≤ c.1) (hw : w ≤ c.1) (hvw : v ≠ w) {x y : tetrahedraSpace c}
    (hx : (x : Fin (c.1 + 1) → ℝ) = labelPoint c.1 v)
    (hy : (y : Fin (c.1 + 1) → ℝ) = labelPoint c.1 w) :
    segVal (X := tetrahedraSpace c) (hol.comap (f : C(tetrahedraSpace c, tetrahedraSpace c)))
        (labelPoint c.1 v) (labelPoint c.1 w) =
      segVal hol (f x : Fin (c.1 + 1) → ℝ) (labelPoint c.1 ((edgeWalk e v w).headD 0)) *
        walkVal (fun a b => segVal hol (labelPoint c.1 a) (labelPoint c.1 b)) (edgeWalk e v w) *
        segVal hol (labelPoint c.1 ((edgeWalk e v w).getLastD 0)) (f y) := by
  have hchain := isChain_edgeNumbers (source_subdivision h) hm hv hwm hw
  obtain ⟨i, r, hps, hav, hbw⟩ := exists_edgeNumbers_ends h hm hv hwm hvc hw hvw
  unfold edgeWalk
  rw [hps] at hchain ⊢
  have hmem : ∀ j ∈ i :: r, j ∈ edgeCandidates e.1 e.2.2 v w := fun j hj =>
    mem_edgeNumbers.1 (hps ▸ hj)
  obtain ⟨s, hs, has⟩ := (mem_edgeCandidates.1 (hmem i (by simp))).2.1
  obtain ⟨s', hs', hbs⟩ := (mem_edgeCandidates.1 (hmem _
    (List.getLast_mem (List.cons_ne_nil i r)))).2.1
  have hfx : (f x : Fin (c.1 + 1) → ℝ) = point c.1 e.2.1 i := by
    simpa using apply_segment h hs has has le_rfl zero_le_one x (by simp [hx, hav])
  have hfy : (f y : Fin (c.1 + 1) → ℝ) =
      point c.1 e.2.1 ((i :: r).getLast (List.cons_ne_nil _ _)) := by
    simpa using apply_segment h hs' hbs hbs le_rfl zero_le_one y (by simp [hy, hbw])
  rw [hfx, hfy, ← hav, ← hbw,
    segVal_map_chain h hm hv hwm r i hmem hchain]
  rw [List.getLastD_eq_getLast?, List.getLast?_map,
    List.getLast?_eq_some_getLast (List.cons_ne_nil i r)]
  rfl

end NormalSurfaces.Conjugacy
