/-
The combinatorial manifold conditions, decided on lists in polynomial time.
-/
import Canon.Lemmas.NormalSurfaces.Decide.Classes
import Canon.Lemmas.NormalSurfaces.Verifier.ListTests

/-!
# Reversed edges, spherical vertices and signs on lists

A gluing gives a closed manifold exactly when no edge is reversed and every vertex is spherical.
Both conditions are decided on the list of the gluing in polynomial time, and so is whether given
numbers are signs of the tetrahedra.

## Main definitions and results

* `NormalSurfaces.isManifoldList`, with `NormalSurfaces.isManifoldList_iff` and
  `NormalSurfaces.polyTime_isManifoldList`.
* `NormalSurfaces.polyTime_isSignList`, `NormalSurfaces.exists_isSignList_iff`: the certificate
  of signs.

This file contains lemmas and auxiliary definitions only.
-/

open Complexity NormalSurface TetrahedralGluing

namespace NormalSurfaces

/-- The number of an end pair in reverse order. -/
def reverseCode (e : ℕ) : ℕ := pairCode (e / 16) (e % 4) (e / 4 % 4)

/-- The least number in its class of end pairs of two different corners. -/
def isLeastEdgeCode (c : List ℕ) (e : ℕ) : Bool :=
  !(e / 4 % 4 == e % 4) && allBelow e fun j => !isSameClass c e j

/-- The number of oriented edges that start at the vertex of the corner numbered `i`. -/
def edgeEndsList (c : List ℕ) (i : ℕ) : ℕ :=
  sumBelow (16 * c.headI) fun e =>
    if (isLeastEdgeCode c e && isSameVertex c i (4 * (e / 16) + e / 4 % 4)) = true then 1 else 0

/-- The number of corners at the vertex of the corner numbered `i`. -/
def cornersList (c : List ℕ) (i : ℕ) : ℕ :=
  sumBelow (4 * c.headI) fun j => if isSameVertex c i j = true then 1 else 0

/-- No edge is reversed and all vertices are spherical. -/
def isManifoldList (c : List ℕ) : Bool :=
  (allBelow (16 * c.headI) fun e =>
      (e / 4 % 4 == e % 4) || !isSameClass c e (reverseCode e)) &&
    allBelow (4 * c.headI) fun i => 2 * edgeEndsList c i == cornersList c i + 4

section PolyTime

variable {α : Type} [PCode α] {c s : α → List ℕ} {i j : α → ℕ}

/-- The test for one vertex is computed in polynomial time. -/
theorem polyTime_isSameVertex (hc : PolyTime c) (hi : PolyTime i) (hj : PolyTime j)
    (hle : ∀ x, (c x).headI ≤ (c x).length) :
    PolyTime fun x => isSameVertex (c x) (i x) (j x) := by
  have hcode : ∀ {i : α → ℕ}, PolyTime i →
      PolyTime fun x => pairCode (i x / 4) (i x % 4) (i x % 4) := fun hi =>
    (((polyTime_const 16).mul (PolyTime.natDiv hi (polyTime_const 4))).add
      ((polyTime_const 4).mul (PolyTime.natMod hi (polyTime_const 4)))).add
      (PolyTime.natMod hi (polyTime_const 4))
  exact polyTime_isSameClass hc (hcode hi) (hcode hj) hle

/-- The number of an end pair in reverse order is computed in polynomial time. -/
theorem polyTime_reverseCode (hi : PolyTime i) : PolyTime fun x => reverseCode (i x) :=
  polyTime_pairCode (PolyTime.natDiv hi (polyTime_const 16))
    (PolyTime.natMod hi (polyTime_const 4))
    (PolyTime.natMod (PolyTime.natDiv hi (polyTime_const 4)) (polyTime_const 4))

/-- Four times the number of tetrahedra is computed in unary. -/
theorem polyTime_unary_numCorners (hc : PolyTime c) (hle : ∀ x, (c x).headI ≤ (c x).length) :
    PolyTime fun x => List.replicate (4 * (c x).headI) () :=
  polyTime_unary_mul 4 (polyTime_unary_headI hc hle)

/-- The manifold conditions are decided in polynomial time. -/
theorem polyTime_isManifoldList (hc : PolyTime c) (hle : ∀ x, (c x).headI ≤ (c x).length) :
    PolyTime fun x => isManifoldList (c x) := by
  have hN := polyTime_unary_numCodes hc hle
  have hM := polyTime_unary_numCorners hc hle
  -- the variables are `x, e` in the first test, and `(x, i), e` in the count of edge ends
  have hc₁ : PolyTime fun q : α × ℕ => c q.1 := hc.comp PolyTime.fst'
  have he₁ : PolyTime fun q : α × ℕ => q.2 := PolyTime.snd'
  have hc₂ : PolyTime fun q : (α × ℕ) × ℕ => c q.1.1 := hc₁.comp PolyTime.fst'
  have hi₂ : PolyTime fun q : (α × ℕ) × ℕ => q.1.2 := PolyTime.snd'.comp PolyTime.fst'
  have he₂ : PolyTime fun q : (α × ℕ) × ℕ => q.2 := PolyTime.snd'
  have four : ∀ {β : Type} [PCode β] {u : β → ℕ}, PolyTime u →
      PolyTime (fun x => u x / 4 % 4) ∧ PolyTime (fun x => u x % 4) ∧
        PolyTime (fun x => u x / 16) := fun hu =>
    ⟨PolyTime.natMod (PolyTime.natDiv hu (polyTime_const 4)) (polyTime_const 4),
      PolyTime.natMod hu (polyTime_const 4), PolyTime.natDiv hu (polyTime_const 16)⟩
  have hrev := polyTime_reverseCode he₁
  have hfirst := polyTime_allBelow
    (p := fun x e => (e / 4 % 4 == e % 4) || !isSameClass (c x) e (reverseCode e)) hN
    ((polyTime_natBeq (four he₁).1 (four he₁).2.1).bor
    (polyTime_isSameClass hc₁ he₁ hrev fun q => hle q.1).bnot)
  have hleast : PolyTime fun q : (α × ℕ) × ℕ =>
      !(q.2 / 4 % 4 == q.2 % 4) &&
        allBelow (min q.2 (16 * (c q.1.1).headI)) fun j => !isSameClass (c q.1.1) q.2 j :=
    (polyTime_natBeq (four he₂).1 (four he₂).2.1).bnot.band
      (polyTime_allBelow_not_isSameClass hc₂ he₂ fun q => hle q.1.1)
  have hends : PolyTime fun q : α × ℕ => edgeEndsList (c q.1) q.2 := by
    refine (polyTime_sumBelow
      (f := fun (x : α × ℕ) e => if ((!(e / 4 % 4 == e % 4) &&
        allBelow (min e (16 * (c x.1).headI)) fun j => !isSameClass (c x.1) e j) &&
          isSameVertex (c x.1) x.2 (4 * (e / 16) + e / 4 % 4)) = true then 1 else 0)
      (hN.comp PolyTime.fst') (PolyTime.ite
      (p := fun q : (α × ℕ) × ℕ => ((!(q.2 / 4 % 4 == q.2 % 4) &&
        allBelow (min q.2 (16 * (c q.1.1).headI)) fun j => !isSameClass (c q.1.1) q.2 j) &&
          isSameVertex (c q.1.1) q.1.2 (4 * (q.2 / 16) + q.2 / 4 % 4)) = true)
      ((hleast.band (polyTime_isSameVertex hc₂ hi₂
        (((polyTime_const 4).mul (four he₂).2.2).add (four he₂).1) fun q => hle q.1.1)).congr
          fun _ => Bool.decide_eq_true.symm) (polyTime_const 1) (polyTime_const 0))).congr
      fun q => ?_
    simp only [edgeEndsList, sumBelow_eq, isLeastEdgeCode]
    exact Finset.sum_congr rfl fun e he => by rw [min_eq_left (Finset.mem_range.1 he).le]; rfl
  have hcorners : PolyTime fun q : α × ℕ => cornersList (c q.1) q.2 :=
    polyTime_sumBelow
      (f := fun (x : α × ℕ) j => if isSameVertex (c x.1) x.2 j = true then 1 else 0)
      (hM.comp PolyTime.fst')
      (PolyTime.ite ((polyTime_isSameVertex hc₂ hi₂ he₂ fun q => hle q.1.1).congr
        fun _ => Bool.decide_eq_true.symm) (polyTime_const 1) (polyTime_const 0))
  exact hfirst.band (polyTime_allBelow hM
    (polyTime_natBeq ((polyTime_const 2).mul hends) (hcorners.add (polyTime_const 4))))

/-- Given signs of the tetrahedra are checked in polynomial time. -/
theorem polyTime_isSignList (hc : PolyTime c) (hs : PolyTime s)
    (hle : ∀ x, (c x).headI ≤ (c x).length) :
    PolyTime fun x => isSignList (c x) (s x) := by
  -- the variables are `((( x, t), a), i), j`
  have hx : PolyTime fun q : (α × ℕ) × ℕ => q.1.1 := PolyTime.fst'.comp PolyTime.fst'
  have ht : PolyTime fun q : (α × ℕ) × ℕ => q.1.2 := PolyTime.snd'.comp PolyTime.fst'
  have ha : PolyTime fun q : (α × ℕ) × ℕ => q.2 := PolyTime.snd'
  have hlift : PolyTime fun q : (((α × ℕ) × ℕ) × ℕ) × ℕ => q.1.1 :=
    PolyTime.fst'.comp PolyTime.fst'
  have himg := fun {u : (((α × ℕ) × ℕ) × ℕ) × ℕ → ℕ} (hu : PolyTime u) =>
    polyTime_imageAt ((hc.comp hx).comp hlift) (ht.comp hlift) (ha.comp hlift) hu
  have hi₄ : PolyTime fun q : (((α × ℕ) × ℕ) × ℕ) × ℕ => q.1.2 := PolyTime.snd'.comp PolyTime.fst'
  have hj₄ : PolyTime fun q : (((α × ℕ) × ℕ) × ℕ) × ℕ => q.2 := PolyTime.snd'
  have hinv : PolyTime fun q : (α × ℕ) × ℕ => inversionParity (c q.1.1) q.1.2 q.2 :=
    PolyTime.natMod (polyTime_sumBelow (polyTime_const (List.replicate 4 ()))
      (polyTime_sumBelow (polyTime_const (List.replicate 4 ()))
        (PolyTime.bif ((hi₄.natLT hj₄).band ((himg hj₄).natLT (himg hi₄)))
          (polyTime_const 1) (polyTime_const 0)))) (polyTime_const 2)
  have hsum := ((polyTime_getD_nat (d := 0) (hs.comp hx) ht).add ((polyTime_const 1).add hinv))
  have h := polyTime_natBeq
    (PolyTime.natMod (polyTime_getD_nat (d := 0) (hs.comp hx)
      (polyTime_partnerAt (hc.comp hx) ht ha)) (polyTime_const 2))
    (PolyTime.natMod hsum (polyTime_const 2))
  exact polyTime_allBelow (polyTime_unary_headI hc hle)
    (polyTime_allBelow (polyTime_const (List.replicate 4 ())) h)

end PolyTime

variable {n : ℕ} (g : TetrahedralGluing (Fin n))

/-- The least numbers in their classes count the oriented edges that start at a vertex. -/
theorem edgeEndsList_eq (p : Fin n × Fin 4) :
    edgeEndsList g.numberList (4 * p.1.val + p.2.val) =
      Nat.card (g.EdgeFrom (g.endPair (p.1, p.2, p.2))) := by
  classical
  let T := Finset.univ.filter fun e : Fin (16 * n) =>
    (isLeastEdgeCode g.numberList e.val &&
      isSameVertex g.numberList (4 * p.1.val + p.2.val) (4 * (e.val / 16) + e.val / 4 % 4)) = true
  have hcount : edgeEndsList g.numberList (4 * p.1.val + p.2.val) = T.card := by
    rw [edgeEndsList, g.headI_numberList, sumBelow_eq_univ, Finset.card_filter]
  have hv : ∀ e : Fin (16 * n),
      isSameVertex g.numberList (4 * p.1.val + p.2.val) (4 * (e.val / 16) + e.val / 4 % 4) = true ↔
        g.tail (g.endPair (codePair e)) = g.endPair (p.1, p.2, p.2) := fun e => by
    refine (isSameVertex_iff g p ((codePair e).1, (codePair e).2.1)).trans ?_
    rw [g.vertex_eq_vertex_iff p ((codePair e).1, (codePair e).2.1), g.tail_endPair]
    exact eq_comm
  have hle : ∀ e : Fin (16 * n), isLeastEdgeCode g.numberList e.val = true ↔
      ((codePair e).2.1 ≠ (codePair e).2.2 ∧
        ∀ j : Fin (16 * n), j < e → g.endPair (codePair e) ≠ g.endPair (codePair j)) := fun e => by
    simp only [isLeastEdgeCode, Bool.and_eq_true, Bool.not_eq_true', allBelow_iff,
      ← Bool.not_eq_true]
    refine and_congr ?_ ⟨fun h j hj => fun e' => h j hj ((g.isSameClass_iff e j).2 e'),
      fun h j hj e' => h ⟨j, hj.trans e.isLt⟩ hj ((g.isSameClass_iff e ⟨j, _⟩).1 e')⟩
    simp [codePair, Fin.ext_iff]
  rw [hcount, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.ofBijective (fun e => ⟨g.endPair (codePair e.1), ?_, ?_⟩) ⟨?_, ?_⟩)
  · exact (hv e.1).1 (Bool.and_eq_true_iff.1 (Finset.mem_filter.1 e.2).2).2
  · have h := ((hle e.1).1 (Bool.and_eq_true_iff.1 (Finset.mem_filter.1 e.2).2).1).1
    exact fun he => h ((g.isVertexPair_iff_of_eq he).2 rfl)
  · intro e e' h
    have h' : g.endPair (codePair e.1) = g.endPair (codePair e'.1) := congrArg Subtype.val h
    have hm := fun e : T => ((hle e.1).1 (Bool.and_eq_true_iff.1 (Finset.mem_filter.1 e.2).2).1).2
    rcases lt_trichotomy e.1 e'.1 with hlt | he | hlt
    · exact absurd h'.symm (hm e' e.1 hlt)
    · exact Subtype.ext he
    · exact absurd h' (hm e e'.1 hlt)
  · rintro ⟨v, hv₁, hv₂⟩
    obtain ⟨x, rfl⟩ := g.exists_endPair v
    let C := Finset.univ.filter fun e : Fin (16 * n) => g.endPair (codePair e) = g.endPair x
    have hC : C.Nonempty := ⟨pairIndex x, by simp [C, codePair_pairIndex]⟩
    have hmin : g.endPair (codePair (C.min' hC)) = g.endPair x :=
      (Finset.mem_filter.1 (C.min'_mem hC)).2
    refine ⟨⟨C.min' hC, Finset.mem_filter.2 ⟨Finset.mem_univ _, Bool.and_eq_true_iff.2
      ⟨(hle _).2 ⟨fun h => hv₂ ?_, fun j hj e => ?_⟩, (hv _).2 (by rw [hmin]; exact hv₁)⟩⟩⟩,
      Subtype.ext hmin⟩
    · rw [← hmin] at hv₁ ⊢
      rw [← hv₁, g.tail_endPair]
      exact congrArg g.endPair (Prod.ext rfl (Prod.ext rfl h.symm))
    · exact absurd (C.min'_le j (Finset.mem_filter.2 ⟨Finset.mem_univ _, e.symm.trans hmin⟩))
        (not_le.2 hj)

/-- The corners at a vertex are counted. -/
theorem cornersList_eq (p : Fin n × Fin 4) :
    cornersList g.numberList (4 * p.1.val + p.2.val) =
      Nat.card (g.CornerAt (g.endPair (p.1, p.2, p.2))) := by
  classical
  let e : Fin n × Fin 4 ≃ Fin (4 * n) :=
    finProdFinEquiv.trans (finCongr (mul_comm n 4))
  have he : ∀ q, (e q).val = 4 * q.1.val + q.2.val := fun q => by
    simp [e, finProdFinEquiv]
    omega
  rw [cornersList, g.headI_numberList, sumBelow_eq_univ, ← e.sum_comp,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  refine Finset.sum_congr rfl fun q _ => if_congr ?_ rfl rfl
  rw [he, isSameVertex_iff, g.vertex_eq_vertex_iff p q]
  exact eq_comm

/-- **The test decides the manifold conditions.** -/
theorem isManifoldList_iff :
    isManifoldList g.numberList = true ↔
      g.HasNoReversedEdge ∧ ∀ v, g.tail v = v → g.IsSphericalVertex v := by
  simp only [isManifoldList, Bool.and_eq_true, g.headI_numberList, allBelow_iff_forall_fin,
    beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true]
  have hrev : ∀ e : Fin (16 * n),
      reverseCode e.val =
        (pairIndex ((codePair e).1, (codePair e).2.2, (codePair e).2.1)).val := fun _ => rfl
  refine and_congr ⟨fun h t i j hij => ?_, fun h e => ?_⟩ ⟨fun h v hv => ?_, fun h i => ?_⟩
  · have := (h (pairIndex (t, i, j))).resolve_left fun e' => hij ?_
    · rw [hrev, g.isSameClass_iff, codePair_pairIndex, codePair_pairIndex] at this
      exact this
    · have hd : ((codePair (pairIndex (t, i, j))).2.1).val =
          ((codePair (pairIndex (t, i, j))).2.2).val := e'
      rw [codePair_pairIndex] at hd
      exact Fin.ext hd
  · by_cases he : (codePair e).2.1 = (codePair e).2.2
    · exact Or.inl (congrArg Fin.val he)
    · refine Or.inr ?_
      rw [hrev, g.isSameClass_iff, codePair_pairIndex]
      exact h _ _ _ he
  · obtain ⟨⟨t, i, j⟩, rfl⟩ := g.exists_endPair v
    rw [g.tail_endPair] at hv
    rw [← hv, IsSphericalVertex, ← edgeEndsList_eq g (t, i), ← cornersList_eq g (t, i)]
    exact h ⟨4 * t.val + i.val, by omega⟩
  · obtain ⟨p, hp⟩ := exists_corner_code i.isLt
    rw [← hp, edgeEndsList_eq g p, cornersList_eq g p]
    exact h _ (g.tail_endPair _)

/-- Signs exist exactly when some list of at most `n` zeros and ones passes the check. -/
theorem exists_isSignList_iff :
    (∃ s : List ℕ, s.length = n ∧ (∀ v ∈ s, v ≤ 1) ∧ isSignList g.numberList s = true) ↔
      HasSigns g := by
  rw [← hasSignsList_iff]
  simp only [hasSignsList, g.headI_numberList, List.any_eq_true, mem_boxList, and_assoc]

end NormalSurfaces
