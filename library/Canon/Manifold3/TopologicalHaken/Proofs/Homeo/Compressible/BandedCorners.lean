/-
The corners of the bands of a banded list.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscDatum

/-!
# Corners of bands

When a list of bands passes its test, the six corners of the bands are all different, each of the
two triangles of a band lies in exactly one tetrahedron of the list, and a tetrahedron has corners
of at most one of these triangles.

## Main definitions and results

* `LowDimensionalTopology.DiscDatum.corner`, `endCorner`.
* `LowDimensionalTopology.DiscDatum.corner_injective`, `exists_endMember`, `eq_of_mem_endCorner`.
* `LowDimensionalTopology.DiscDatum.mem_tetrahedraSpace_banded`, `isTetrahedronList_banded`.
-/

open Set AbstractSimplicialComplex
open LowDimensionalTopology.ListedGroup
open Manifold3 (tetrahedraSpace IsTetrahedronList)
open NormalSurfaces (tetraList sortLabels mem_tetraList)
open NormalSurfaces.Haken (isSide_iff quadSets sharesLabel_iff)

noncomputable section

namespace LowDimensionalTopology.DiscDatum

variable (P : ℕ × List (List ℕ)) (bands : List (List ℕ))

/-- The corner `j` of the band `i`. -/
def corner (i : Fin bands.length) (j : Fin 6) : Fin (P.1 + 1) :=
  ⟨min ((bands[i]).getD j 0) P.1, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The places of the two triangles of a band. -/
def endPlace (b : Bool) : Fin 3 → Fin 6 := if b then ![3, 4, 5] else ![0, 1, 2]

theorem endPlace_injective (b : Bool) : Function.Injective (endPlace b) := by
  cases b <;> decide

/-- The corners of a triangle of a band. -/
def endCorner (k : Fin bands.length × Bool) (j : Fin 3) : Fin (P.1 + 1) :=
  corner P bands k.1 (endPlace k.2 j)

variable {P bands}

/-- The two triangles of a band are listed. -/
theorem mem_endTriangles (k : Fin bands.length × Bool) :
    ∃ n : Fin (endTriangles bands).length, (n : ℕ) = 2 * (k.1 : ℕ) + (if k.2 then 1 else 0) ∧
      (endTriangles bands)[n] = List.ofFn fun j => (bands[k.1]).getD (endPlace k.2 j) 0 := by
  have hlen : ∀ L : List (List ℕ), (endTriangles L).length = 2 * L.length := fun L => by
    induction L with
    | nil => rfl
    | cons q L ih =>
      simp only [endTriangles, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil] at ih ⊢
      omega
  have key : ∀ (L : List (List ℕ)) (i : ℕ) (hi : i < L.length) (b : Bool),
      (endTriangles L)[2 * i + (if b then 1 else 0)]'(by rw [hlen]; split_ifs <;> omega) =
        List.ofFn fun j => (L[i]).getD (endPlace b j) 0 := by
    intro L
    induction L with
    | nil => intro i hi; simp at hi
    | cons q L ih =>
      intro i hi b
      cases i with
      | zero => cases b <;> simp [endTriangles, endPlace]
      | succ i =>
        simp only [List.getElem_cons_succ]
        rw [← ih i (by simpa using hi) b]
        simp only [endTriangles, List.flatMap_cons]
        rw [List.getElem_append_right (by simp; omega)]
        congr 1
        simp
        omega
  refine ⟨⟨2 * (k.1 : ℕ) + (if k.2 then 1 else 0), by
    rw [hlen]; have := k.1.isLt; split_ifs <;> omega⟩, rfl, ?_⟩
  exact key bands k.1 k.1.isLt k.2

/-- What passing the test of bands means. -/
theorem isBands_facts (hP : IsTetrahedronList P) (hB : isBands P bands = true) :
    (∀ i j, ((corner P bands i j : Fin (P.1 + 1)) : ℕ) = (bands[i]).getD j 0 ∧
      1 ≤ (bands[i]).getD j 0) ∧
    Function.Injective (fun p : Fin bands.length × Fin 6 => corner P bands p.1 p.2) := by
  simp only [isBands, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range] at hB
  obtain ⟨⟨⟨h6, hnd⟩, hside⟩, -⟩ := hB
  have hval : ∀ (i : Fin bands.length) (j : Fin 6),
      1 ≤ (bands[i]).getD j 0 ∧ (bands[i]).getD j 0 ≤ P.1 := fun i j => by
    obtain ⟨b, j', hj⟩ : ∃ b j', endPlace b j' = j :=
      (by decide : ∀ j : Fin 6, ∃ b j', endPlace b j' = j) j
    obtain ⟨n, -, hn⟩ := mem_endTriangles (bands := bands) (i, b)
    obtain ⟨u, hu, hsub⟩ := hside _ (hn ▸ List.getElem_mem n.isLt)
    obtain ⟨M, hM, hMu⟩ := exists_superset_of_mem_sideList hu
    obtain ⟨w, hw, rfl⟩ := hsub ((bands[i]).getD j 0) (List.mem_ofFn.2 ⟨j', by rw [hj]⟩)
    exact (hP M hM).2.2 _ (hMu hw)
  refine ⟨fun i j => ⟨min_eq_left (hval i j).2, (hval i j).1⟩, ?_⟩
  rintro ⟨i, j⟩ ⟨i', j'⟩ he
  have he' : (bands[i]).getD j 0 = (bands[i']).getD j' 0 := by
    rw [← min_eq_left (hval i j).2, ← min_eq_left (hval i' j').2]
    exact congrArg Fin.val he
  -- the position of a corner among all corners
  have key : ∀ (L : List (List ℕ)), (∀ q ∈ L, q.length = 6) → ∀ (a : ℕ) (ha : a < L.length)
      (b : ℕ), b < 6 → 6 * a + b < L.flatten.length ∧
        L.flatten.getD (6 * a + b) 0 = L[a].getD b 0 := by
    intro L
    induction L with
    | nil => intro _ a ha; simp at ha
    | cons q L ih =>
      intro hL a ha b hb
      have hq := hL q List.mem_cons_self
      cases a with
      | zero =>
        refine ⟨by simp only [List.flatten_cons, List.length_append]; omega, ?_⟩
        simp only [List.flatten_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
        exact List.getD_append _ _ _ _ (by omega)
      | succ a =>
        obtain ⟨h1, h2⟩ := ih (fun r hr => hL r (List.mem_cons_of_mem _ hr)) a
          (by simpa using ha) b hb
        refine ⟨by simp only [List.flatten_cons, List.length_append]; omega, ?_⟩
        simp only [List.flatten_cons, List.getElem_cons_succ]
        rw [List.getD_append_right _ _ _ _ (by omega),
          show 6 * (a + 1) + b - q.length = 6 * a + b by omega, h2]
  obtain ⟨h1, h2⟩ := key bands h6 i i.isLt j j.isLt
  obtain ⟨h1', h2'⟩ := key bands h6 i' i'.isLt j' j'.isLt
  have hpos := (hnd _ h1).symm.trans ((congrArg (bands.flatten.idxOf ·)
    (h2.trans (he'.trans h2'.symm))).trans (hnd _ h1'))
  have hj := j.isLt
  have hj' := j'.isLt
  exact Prod.ext (Fin.ext (show (i : ℕ) = i' by omega)) (Fin.ext (show (j : ℕ) = j' by omega))

/-- The corners are all different. -/
theorem corner_injective (hP : IsTetrahedronList P) (hB : isBands P bands = true) :
    Function.Injective fun p : Fin bands.length × Fin 6 => corner P bands p.1 p.2 :=
  (isBands_facts hP hB).2

/-- The banded list is one of tetrahedra. -/
theorem isTetrahedronList_banded (hP : IsTetrahedronList P) (hB : isBands P bands = true) :
    IsTetrahedronList (banded P bands) := by
  intro l hl
  rcases List.mem_append.1 hl with hl | hl
  · exact hP l hl
  · obtain ⟨q, hq, hlq⟩ := List.mem_flatMap.1 hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    obtain ⟨hval, hinj⟩ := isBands_facts hP hB
    have hv : ∀ j : Fin 6, 1 ≤ (bands[i]).getD j 0 ∧ (bands[i]).getD j 0 ≤ P.1 := fun j =>
      ⟨(hval ⟨i, hi⟩ j).2, (hval ⟨i, hi⟩ j).1 ▸ Nat.lt_succ_iff.1 (Fin.isLt _)⟩
    have hne : ∀ a b : Fin 6, a ≠ b → (bands[i]).getD a 0 ≠ (bands[i]).getD b 0 := fun a b hab h =>
      hab (congrArg Prod.snd (@hinj (⟨i, hi⟩, a) (⟨i, hi⟩, b) (Fin.ext
        (((hval ⟨i, hi⟩ a).1.trans h).trans (hval ⟨i, hi⟩ b).1.symm))))
    simp only [prism, List.mem_cons, List.not_mem_nil, or_false] at hlq
    rcases hlq with rfl | rfl | rfl <;>
      simp only [List.length_cons, List.length_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true,
        forall_eq_or_imp, forall_eq]
    · exact ⟨trivial, ⟨⟨hne 0 1 (by decide), hne 0 2 (by decide), hne 0 5 (by decide)⟩,
        ⟨hne 1 2 (by decide), hne 1 5 (by decide)⟩, hne 2 5 (by decide)⟩,
        hv 0, hv 1, hv 2, hv 5⟩
    · exact ⟨trivial, ⟨⟨hne 0 1 (by decide), hne 0 4 (by decide), hne 0 5 (by decide)⟩,
        ⟨hne 1 4 (by decide), hne 1 5 (by decide)⟩, hne 4 5 (by decide)⟩,
        hv 0, hv 1, hv 4, hv 5⟩
    · exact ⟨trivial, ⟨⟨hne 0 3 (by decide), hne 0 4 (by decide), hne 0 5 (by decide)⟩,
        ⟨hne 3 4 (by decide), hne 3 5 (by decide)⟩, hne 4 5 (by decide)⟩,
        hv 0, hv 3, hv 4, hv 5⟩

/-- A member of the list has corners of one triangle of one band at most. -/
theorem eq_of_mem_endCorner (hP : IsTetrahedronList P) (hB : isBands P bands = true)
    {M : List ℕ} (hM : M ∈ P.2) {k k' : Fin bands.length × Bool} {j j' : Fin 3}
    (h : (endCorner P bands k j : ℕ) ∈ M) (h' : (endCorner P bands k' j' : ℕ) ∈ M) : k = k' := by
  obtain ⟨hval, -⟩ := isBands_facts hP hB
  simp only [isBands, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff] at hB
  obtain ⟨n, hn, hne⟩ := mem_endTriangles (bands := bands) k
  obtain ⟨n', hn', hne'⟩ := mem_endTriangles (bands := bands) k'
  have hshare : ∀ {k : Fin bands.length × Bool} {j : Fin 3} {n : Fin (endTriangles bands).length},
      (endTriangles bands)[n] = (List.ofFn fun j => (bands[k.1]).getD (endPlace k.2 j) 0) →
      (endCorner P bands k j : ℕ) ∈ M →
        NormalSurfaces.Haken.sharesLabel M ((endTriangles bands).getD n []) = true := by
    intro k j n hne h
    refine sharesLabel_iff.2 ⟨_, h, ?_⟩
    rw [List.getD_eq_getElem _ _ n.isLt]
    exact hne ▸ List.mem_ofFn.2 ⟨j, (hval _ _).1.symm⟩
  rcases hB.2 M hM n n.isLt n' n'.isLt with he | he
  · rw [hn, hn'] at he
    refine Prod.ext (Fin.ext ?_) ?_
    · split_ifs at he <;> omega
    · cases hk : k.2 <;> cases hk' : k'.2 <;> simp [hk, hk'] at he ⊢ <;> omega
  · rcases he with he | he
    · rw [hshare hne h] at he
      cases he
    · rw [hshare hne' h'] at he
      cases he

/-- **Each triangle of a band lies in one tetrahedron of the list**, with one further corner,
which is no corner of a band's other triangle. -/
theorem exists_endMember (hP : IsTetrahedronList P) (hB : isBands P bands = true)
    (k : Fin bands.length × Bool) :
    ∃ (M : List ℕ) (w : Fin (P.1 + 1)), M ∈ P.2 ∧ (∀ j, endCorner P bands k j ≠ w) ∧
      (∀ i j, corner P bands i j ≠ w) ∧
      (Finset.univ.filter fun v : Fin (P.1 + 1) => (v : ℕ) ∈ M) =
        insert w (Finset.univ.image (endCorner P bands k)) ∧
      ∀ M' ∈ P.2, (∀ j, (endCorner P bands k j : ℕ) ∈ M') →
        (Finset.univ.filter fun v : Fin (P.1 + 1) => (v : ℕ) ∈ M') =
          Finset.univ.filter fun v : Fin (P.1 + 1) => (v : ℕ) ∈ M := by
  classical
  obtain ⟨hval, hinj⟩ := isBands_facts hP hB
  have hB' := hB
  simp only [isBands, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.any_eq_true] at hB'
  obtain ⟨n, -, hn⟩ := mem_endTriangles (bands := bands) k
  obtain ⟨u, hu, hsub⟩ := hB'.1.2 _ (hn ▸ List.getElem_mem n.isLt)
  obtain ⟨a, b, e, ⟨ha, hb, he⟩, hs, rfl⟩ := mem_sideList.1 hu
  set F : Finset (Fin (P.1 + 1)) := Finset.univ.image (endCorner P bands k) with hFdef
  have hinjk : Function.Injective (endCorner P bands k) := fun j j' h =>
    endPlace_injective k.2 (congrArg Prod.snd (@hinj (k.1, _) (k.1, _) h))
  have hF : F.card = 3 := by simp [F, Finset.card_image_of_injective _ hinjk]
  have hab : a < b := by simp only [NormalSurfaces.Haken.isSide, Bool.and_eq_true,
    decide_eq_true_eq] at hs; exact hs.1
  have hbe : b < e := by simp only [NormalSurfaces.Haken.isSide, Bool.and_eq_true,
    decide_eq_true_eq] at hs; exact hs.2.1
  have hdeg := (isSide_iff ⟨a, Nat.lt_succ_of_le ha⟩ ⟨b, Nat.lt_succ_of_le hb⟩
    ⟨e, Nat.lt_succ_of_le he⟩ hab hbe).1 hs
  have hFeq : ({⟨a, Nat.lt_succ_of_le ha⟩, ⟨b, Nat.lt_succ_of_le hb⟩, ⟨e, Nat.lt_succ_of_le he⟩} :
      Finset (Fin (P.1 + 1))) = F := by
    symm
    refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) (Finset.card_le_three.trans hF.ge)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨w, hw, hwj⟩ := hsub (endCorner P bands k j : ℕ)
      (List.mem_ofFn.2 ⟨j, (hval _ _).1.symm⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, ← hwj]
    exact hw
  rw [hFeq] at hdeg
  obtain ⟨T, hT⟩ := Finset.card_eq_one.1 hdeg
  have hmem : ∀ M ∈ P.2, (∀ j, (endCorner P bands k j : ℕ) ∈ M) →
      (Finset.univ.filter fun v : Fin (P.1 + 1) => (v : ℕ) ∈ M) = T := by
    intro M hM hj
    have hsub' : F ⊆ Finset.univ.filter fun v : Fin (P.1 + 1) => (v : ℕ) ∈ M := fun v hv => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
      simpa using hj j
    have hset : (Finset.univ.filter fun v : Fin (P.1 + 1) => (v : ℕ) ∈ sortLabels P.1 M) =
        Finset.univ.filter fun v : Fin (P.1 + 1) => (v : ℕ) ∈ M := by
      ext v
      simp [NormalSurfaces.mem_sortLabels, Nat.lt_succ_iff.1 v.isLt]
    have hcard : (Finset.univ.filter fun v : Fin (P.1 + 1) => (v : ℕ) ∈ M).card = 4 := by
      rw [← Finset.card_image_of_injective _ Fin.val_injective, ← (hP M hM).1,
        ← List.toFinset_card_of_nodup (hP M hM).2.1]
      congr 1
      ext v
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
      exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun h =>
        ⟨⟨v, Nat.lt_succ_of_le ((hP M hM).2.2 v h).2⟩, h, rfl⟩⟩
    refine Finset.mem_singleton.1 (hT ▸ Finset.mem_filter.2 ⟨?_, hsub'⟩)
    exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.mem_map.2
      ⟨_, mem_tetraList.2 ⟨M, hM, rfl⟩, hset⟩), hcard⟩
  have hTmem := (Finset.mem_filter.1 (hT.ge (Finset.mem_singleton_self T)))
  obtain ⟨hT4, hTF⟩ := hTmem
  obtain ⟨hTl, hTcard⟩ := Finset.mem_filter.1 hT4
  obtain ⟨l, hl, hlT⟩ := List.mem_map.1 (List.mem_toFinset.1 hTl)
  obtain ⟨M, hM, rfl⟩ := mem_tetraList.1 hl
  have hMT : (Finset.univ.filter fun v : Fin (P.1 + 1) => (v : ℕ) ∈ M) = T := by
    rw [← hlT]
    ext v
    simp [NormalSurfaces.mem_sortLabels, Nat.lt_succ_iff.1 v.isLt]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1
    (show (T \ F).card = 1 by rw [Finset.card_sdiff_of_subset hTF, hTcard, hF])
  have hwT : w ∈ T ∧ w ∉ F := Finset.mem_sdiff.1 (hw.ge (Finset.mem_singleton_self w))
  have hwne : ∀ j, endCorner P bands k j ≠ w := fun j h =>
    hwT.2 (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hMmem : ∀ v, v ∈ T → (v : ℕ) ∈ M := fun v hv => by
    rw [← hMT] at hv
    simpa using hv
  refine ⟨M, w, hM, hwne, fun i j h => ?_, ?_, fun M' hM' h => (hmem M' hM' h).trans hMT.symm⟩
  · obtain ⟨b', j', hj'⟩ : ∃ b j', endPlace b j' = j :=
      (by decide : ∀ j : Fin 6, ∃ b j', endPlace b j' = j) j
    have h' : endCorner P bands (i, b') j' = w := by rw [endCorner, hj', h]
    obtain rfl := eq_of_mem_endCorner hP hB hM (j := j') (j' := 0)
      (k := (i, b')) (k' := k) (h' ▸ hMmem w hwT.1)
      (hMmem _ (hTF (Finset.mem_image_of_mem _ (Finset.mem_univ 0))))
    exact hwne j' h'
  · rw [hMT, Finset.insert_eq, ← hw, Finset.sdiff_union_of_subset hTF]

/-- The space of the banded list: that of the list and the faces of the prisms. -/
theorem mem_tetrahedraSpace_banded (hP : IsTetrahedronList P) (hB : isBands P bands = true)
    {x : Fin (P.1 + 1) → ℝ} :
    x ∈ tetrahedraSpace (banded P bands) ↔ x ∈ tetrahedraSpace P ∨
      ∃ i : Fin bands.length, ∃ F ∈ [({0, 1, 2, 5} : Finset (Fin 6)), {0, 1, 4, 5}, {0, 3, 4, 5}],
        x ∈ closedFace (F.image (corner P bands i)) := by
  obtain ⟨hval, -⟩ := isBands_facts hP hB
  have hset : ∀ (i : Fin bands.length) (a b e f : Fin 6),
      (Finset.univ.filter fun v : Fin (P.1 + 1) => (v : ℕ) ∈
        [(bands[i]).getD a 0, (bands[i]).getD b 0, (bands[i]).getD e 0, (bands[i]).getD f 0]) =
      ({a, b, e, f} : Finset (Fin 6)).image (corner P bands i) := fun i a b e f => by
    ext v
    simp [Fin.ext_iff, (hval i _).1]
  show x ∈ (⋃ l ∈ P.2 ++ bands.flatMap prism,
    closedFace (Finset.univ.filter fun v : Fin (P.1 + 1) => (v : ℕ) ∈ l)) ↔ _
  have hflat : (∃ l, l ∈ bands.flatMap prism ∧
      x ∈ closedFace (Finset.univ.filter fun v : Fin (P.1 + 1) => (v : ℕ) ∈ l)) ↔
      ∃ i : Fin bands.length, ∃ F ∈ [({0, 1, 2, 5} : Finset (Fin 6)), {0, 1, 4, 5}, {0, 3, 4, 5}],
        x ∈ closedFace (F.image (corner P bands i)) := by
    constructor
    · rintro ⟨l, hl, hx⟩
      obtain ⟨q, hq, hlq⟩ := List.mem_flatMap.1 hl
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
      simp only [prism, List.mem_cons, List.not_mem_nil, or_false] at hlq
      rcases hlq with rfl | rfl | rfl
      · exact ⟨⟨i, hi⟩, _, List.mem_cons_self, hset ⟨i, hi⟩ 0 1 2 5 ▸ hx⟩
      · exact ⟨⟨i, hi⟩, _, List.mem_cons_of_mem _ List.mem_cons_self, hset ⟨i, hi⟩ 0 1 4 5 ▸ hx⟩
      · exact ⟨⟨i, hi⟩, _, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
          hset ⟨i, hi⟩ 0 3 4 5 ▸ hx⟩
    · rintro ⟨i, F, hF, hx⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl | rfl
      · exact ⟨_, List.mem_flatMap.2 ⟨_, List.getElem_mem i.isLt, List.mem_cons_self⟩,
          (hset i 0 1 2 5).symm ▸ hx⟩
      · exact ⟨_, List.mem_flatMap.2 ⟨_, List.getElem_mem i.isLt,
          List.mem_cons_of_mem _ List.mem_cons_self⟩, (hset i 0 1 4 5).symm ▸ hx⟩
      · exact ⟨_, List.mem_flatMap.2 ⟨_, List.getElem_mem i.isLt,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩,
          (hset i 0 3 4 5).symm ▸ hx⟩
  rw [mem_iUnion₂]
  simp only [exists_prop, List.mem_append, or_and_right, exists_or]
  refine or_congr ?_ hflat
  show _ ↔ x ∈ ⋃ l ∈ P.2, closedFace (Finset.univ.filter fun v : Fin (P.1 + 1) => (v : ℕ) ∈ l)
  rw [mem_iUnion₂]
  simp only [exists_prop]

end LowDimensionalTopology.DiscDatum

end
