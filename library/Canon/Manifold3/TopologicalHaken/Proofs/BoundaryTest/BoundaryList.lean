/-
The boundary of a listed complex and its cocycles, read from the lists.
-/
import Canon.Lemmas.NormalSurfaces.Decide.Classes
import Canon.Lemmas.NormalSurfaces.Decide.ListedComplex
import Canon.Manifold3.SphereRecognition.Proofs.SpanComplex
import Canon.Manifold3.TopologicalHaken.Proofs.BoundaryTest.EdgeExact
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.BoundaryCycles
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Realization

/-!
# The boundary of a listed complex

The members of a list with four labels are the tetrahedra, and a side is three labels that lie in
exactly one of them. Whether there is a side, and whether every edge cocycle mod 2 on the sides is
exact, are decided by searches through lists of zeros and ones.

## Main definitions

* `NormalSurfaces.Haken.quadSets`: the sets of four labels of a list.
* `NormalSurfaces.Haken.hasSideList`, `NormalSurfaces.Haken.hasExactSidesList`: the two tests.

## Main results

* `NormalSurfaces.Haken.hasSideList_iff`, `NormalSurfaces.Haken.hasExactSidesList_iff`.
* `NormalSurfaces.Haken.computable_hasExactSidesList`.
-/

open NormalSurface TetrahedralGluing Canon.TriangleSurface Geometry

namespace NormalSurfaces.Haken

/-- The sets of four labels up to the bound of a list. -/
def quadSets (c : ℕ × List (List ℕ)) : Finset (Finset (Fin (c.1 + 1))) :=
  ((tetraList c).map fun l =>
    Finset.univ.filter fun v : Fin (c.1 + 1) => (v : ℕ) ∈ l).toFinset.filter fun q => q.card = 4

/-- The member `i` of a list has four labels, three given ones among them. -/
def isQuadOver (ts : List (List ℕ)) (i a b d : ℕ) : Bool :=
  decide ((ts.getD i []).length = 4) && (decide ((ts.getD i []).idxOf a < (ts.getD i []).length) &&
    (decide ((ts.getD i []).idxOf b < (ts.getD i []).length) &&
      decide ((ts.getD i []).idxOf d < (ts.getD i []).length)))

/-- Three increasing labels that lie in one tetrahedron only. -/
def isSide (c : ℕ × List (List ℕ)) (a b d : ℕ) : Bool :=
  decide (a < b) && (decide (b < d) &&
    (sumBelow (tetraList c).length (fun i => bif isQuadOver (tetraList c) i a b d then 1 else 0)
      == 1))

/-- There is a side. -/
def hasSideList (c : ℕ × List (List ℕ)) : Bool :=
  anyBelow (c.1 + 1) fun a => anyBelow (c.1 + 1) fun b => anyBelow (c.1 + 1) fun d => isSide c a b d

/-- A test holds at all sides. -/
def forallSides (c : ℕ × List (List ℕ)) (p : List ℕ → Bool) : Bool :=
  allBelow (c.1 + 1) fun a => allBelow (c.1 + 1) fun b => allBelow (c.1 + 1) fun d =>
    !isSide c a b d || p [a, b, d]

/-- The edge values `s` add up mod 2 on the corners of the side `u`. -/
def isSideCocycle (N : ℕ) (s u : List ℕ) : Bool :=
  allBelow 3 fun i => allBelow 3 fun j => allBelow 3 fun k =>
    (s.getD (N * u.getD i 0 + u.getD j 0) 0 + s.getD (N * u.getD j 0 + u.getD k 0) 0) % 2 ==
      s.getD (N * u.getD i 0 + u.getD k 0) 0 % 2

/-- The edge values `s` are the sums mod 2 of the vertex values `f` on the side `u`. -/
def isSideDifference (N : ℕ) (s f u : List ℕ) : Bool :=
  allBelow 3 fun i => allBelow 3 fun j =>
    s.getD (N * u.getD i 0 + u.getD j 0) 0 % 2 ==
      (f.getD (u.getD i 0) 0 + f.getD (u.getD j 0) 0) % 2

/-- Every edge cocycle mod 2 on the sides is exact. -/
def hasExactSidesList (c : ℕ × List (List ℕ)) : Bool :=
  (boxList ((c.1 + 1) * (c.1 + 1)) 1).all fun s => !forallSides c (isSideCocycle (c.1 + 1) s) ||
    (boxList (c.1 + 1) 1).any fun f => forallSides c (isSideDifference (c.1 + 1) s f)

section Primrec

variable {α : Type*} [Primcodable α]

/-- Being a quad over three labels is primitive recursive. -/
theorem primrec_isQuadOver {ts : α → List (List ℕ)} {i a b d : α → ℕ} (hts : Primrec ts)
    (hi : Primrec i) (ha : Primrec a) (hb : Primrec b) (hd : Primrec d) :
    Primrec fun x => isQuadOver (ts x) (i x) (a x) (b x) (d x) :=
  have hl : Primrec fun x => (ts x).getD (i x) [] := (Primrec.list_getD []).comp hts hi
  have hhas : ∀ {v : α → ℕ}, Primrec v → Primrec fun x =>
      decide (((ts x).getD (i x) []).idxOf (v x) < ((ts x).getD (i x) []).length) := fun hv =>
    (Primrec.nat_lt.comp (Primrec.list_idxOf.comp hv hl) (Primrec.list_length.comp hl)).decide
  Primrec.and.comp (Primrec.eq.comp (Primrec.list_length.comp hl) (Primrec.const 4)).decide
    (Primrec.and.comp (hhas ha) (Primrec.and.comp (hhas hb) (hhas hd)))

/-- Being a side is primitive recursive. -/
theorem primrec_isSide {c : α → ℕ × List (List ℕ)} {a b d : α → ℕ} (hc : Primrec c)
    (ha : Primrec a) (hb : Primrec b) (hd : Primrec d) :
    Primrec fun x => isSide (c x) (a x) (b x) (d x) := by
  refine Primrec.and.comp (Primrec.nat_lt.comp ha hb).decide (Primrec.and.comp
    (Primrec.nat_lt.comp hb hd).decide (Primrec.beq.comp ?_ (Primrec.const 1)))
  have hts := primrec_tetraList.comp hc
  exact primrec_sumBelow (Primrec.list_length.comp hts) (Primrec.cond
    (primrec_isQuadOver (hts.comp Primrec.fst) Primrec.snd (ha.comp Primrec.fst)
      (hb.comp Primrec.fst) (hd.comp Primrec.fst)) (Primrec.const 1) (Primrec.const 0)).to₂

/-- Having a side is primitive recursive. -/
theorem primrec_hasSideList : Primrec hasSideList := by
  have hn : Primrec fun c : ℕ × List (List ℕ) => c.1 + 1 := Primrec.succ.comp Primrec.fst
  have h3 : Primrec₂ fun (q : ((ℕ × List (List ℕ)) × ℕ) × ℕ) (d : ℕ) =>
      isSide q.1.1 q.1.2 q.2 d :=
    (primrec_isSide (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst)
      Primrec.snd).to₂
  have h2 : Primrec₂ fun (q : (ℕ × List (List ℕ)) × ℕ) (b : ℕ) =>
      anyBelow (q.1.1 + 1) fun d => isSide q.1 q.2 b d :=
    (primrec_anyBelow (hn.comp (Primrec.fst.comp Primrec.fst)) h3).to₂
  exact primrec_anyBelow hn (primrec_anyBelow (hn.comp Primrec.fst) h2).to₂

/-- A test at all sides is primitive recursive. -/
theorem primrec_forallSides {c : α → ℕ × List (List ℕ)} {p : α → List ℕ → Bool} (hc : Primrec c)
    (hp : Primrec₂ p) : Primrec fun x => forallSides (c x) (p x) := by
  have hn : Primrec fun x => (c x).1 + 1 := Primrec.succ.comp (Primrec.fst.comp hc)
  have h0 : Primrec fun q : ((α × ℕ) × ℕ) × ℕ => q.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hu : Primrec fun q : ((α × ℕ) × ℕ) × ℕ => [q.1.1.2, q.1.2, q.2] :=
    Primrec.list_cons.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))
  have h3 : Primrec₂ fun (q : (α × ℕ) × ℕ) (d : ℕ) =>
      !isSide (c q.1.1) q.1.2 q.2 d || p q.1.1 [q.1.2, q.2, d] :=
    (Primrec.or.comp (Primrec.not.comp (primrec_isSide (hc.comp h0)
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst)
      Primrec.snd)) (hp.comp h0 hu)).to₂
  have h2 : Primrec₂ fun (q : α × ℕ) (b : ℕ) => allBelow ((c q.1).1 + 1) fun d =>
      !isSide (c q.1) q.2 b d || p q.1 [q.2, b, d] :=
    (primrec_allBelow (hn.comp (Primrec.fst.comp Primrec.fst)) h3).to₂
  exact primrec_allBelow hn (primrec_allBelow (hn.comp Primrec.fst) h2).to₂

/-- An edge value is primitive recursive. -/
theorem primrec_edgeValue {N i j : α → ℕ} {s u : α → List ℕ} (hN : Primrec N) (hs : Primrec s)
    (hu : Primrec u) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun x => (s x).getD (N x * (u x).getD (i x) 0 + (u x).getD (j x) 0) 0 :=
  (Primrec.list_getD 0).comp hs (Primrec.nat_add.comp
    (Primrec.nat_mul.comp hN ((Primrec.list_getD 0).comp hu hi))
    ((Primrec.list_getD 0).comp hu hj))

/-- The cocycle test at a side is primitive recursive. -/
theorem primrec_isSideCocycle {N : α → ℕ} {s u : α → List ℕ} (hN : Primrec N) (hs : Primrec s)
    (hu : Primrec u) : Primrec fun x => isSideCocycle (N x) (s x) (u x) := by
  have h0 : Primrec fun q : ((α × ℕ) × ℕ) × ℕ => q.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hi : Primrec fun q : ((α × ℕ) × ℕ) × ℕ => q.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hj : Primrec fun q : ((α × ℕ) × ℕ) × ℕ => q.1.2 := Primrec.snd.comp Primrec.fst
  have hv : ∀ {i' j' : ((α × ℕ) × ℕ) × ℕ → ℕ}, Primrec i' → Primrec j' → Primrec fun q =>
      (s q.1.1.1).getD (N q.1.1.1 * (u q.1.1.1).getD (i' q) 0 + (u q.1.1.1).getD (j' q) 0) 0 :=
    fun hi' hj' => primrec_edgeValue (hN.comp h0) (hs.comp h0) (hu.comp h0) hi' hj'
  have h3 : Primrec₂ fun (q : (α × ℕ) × ℕ) (k : ℕ) =>
      ((s q.1.1).getD (N q.1.1 * (u q.1.1).getD q.1.2 0 + (u q.1.1).getD q.2 0) 0 +
          (s q.1.1).getD (N q.1.1 * (u q.1.1).getD q.2 0 + (u q.1.1).getD k 0) 0) % 2 ==
        (s q.1.1).getD (N q.1.1 * (u q.1.1).getD q.1.2 0 + (u q.1.1).getD k 0) 0 % 2 :=
    (Primrec.beq.comp (Primrec.nat_mod.comp (Primrec.nat_add.comp (hv hi hj) (hv hj Primrec.snd))
      (Primrec.const 2)) (Primrec.nat_mod.comp (hv hi Primrec.snd) (Primrec.const 2))).to₂
  exact primrec_allBelow (Primrec.const 3)
    (primrec_allBelow (Primrec.const 3) (primrec_allBelow (Primrec.const 3) h3).to₂).to₂

/-- The difference test at a side is primitive recursive. -/
theorem primrec_isSideDifference {N : α → ℕ} {s f u : α → List ℕ} (hN : Primrec N)
    (hs : Primrec s) (hf : Primrec f) (hu : Primrec u) :
    Primrec fun x => isSideDifference (N x) (s x) (f x) (u x) := by
  have h0 : Primrec fun q : (α × ℕ) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have hi : Primrec fun q : (α × ℕ) × ℕ => q.1.2 := Primrec.snd.comp Primrec.fst
  have hget : ∀ {v : (α × ℕ) × ℕ → ℕ}, Primrec v →
      Primrec fun q => (f q.1.1).getD ((u q.1.1).getD (v q) 0) 0 := fun hv =>
    (Primrec.list_getD 0).comp (hf.comp h0) ((Primrec.list_getD 0).comp (hu.comp h0) hv)
  have h2 : Primrec₂ fun (q : α × ℕ) (j : ℕ) =>
      (s q.1).getD (N q.1 * (u q.1).getD q.2 0 + (u q.1).getD j 0) 0 % 2 ==
        ((f q.1).getD ((u q.1).getD q.2 0) 0 + (f q.1).getD ((u q.1).getD j 0) 0) % 2 :=
    (Primrec.beq.comp (Primrec.nat_mod.comp (primrec_edgeValue (hN.comp h0) (hs.comp h0)
        (hu.comp h0) hi Primrec.snd) (Primrec.const 2))
      (Primrec.nat_mod.comp (Primrec.nat_add.comp (hget hi) (hget Primrec.snd))
        (Primrec.const 2))).to₂
  exact primrec_allBelow (Primrec.const 3) (primrec_allBelow (Primrec.const 3) h2).to₂

/-- The exactness test is computable. -/
theorem computable_hasExactSidesList : Computable hasExactSidesList := by
  have hn : Primrec fun c : ℕ × List (List ℕ) => c.1 + 1 := Primrec.succ.comp Primrec.fst
  have hd : Primrec₂ fun (q : (ℕ × List (List ℕ)) × List ℕ) (f : List ℕ) =>
      forallSides q.1 (isSideDifference (q.1.1 + 1) q.2 f) :=
    (primrec_forallSides (Primrec.fst.comp Primrec.fst)
      (primrec_isSideDifference (hn.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst)
        Primrec.snd).to₂).to₂
  have hc : Primrec fun q : (ℕ × List (List ℕ)) × List ℕ =>
      forallSides q.1 (isSideCocycle (q.1.1 + 1) q.2) :=
    primrec_forallSides Primrec.fst (primrec_isSideCocycle
      (hn.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  exact (primrec_list_all (primrec_boxList.comp (Primrec.nat_mul.comp hn hn) (Primrec.const 1))
    (Primrec.or.comp (Primrec.not.comp hc)
      (primrec_list_any (primrec_boxList.comp (hn.comp Primrec.fst) (Primrec.const 1))
        hd)).to₂).to_comp

end Primrec

variable {c : ℕ × List (List ℕ)}

/-- The label set of a sorted member. -/
theorem card_filter_mem_sortLabels (k : List ℕ) :
    (Finset.univ.filter fun v : Fin (c.1 + 1) => (v : ℕ) ∈ sortLabels c.1 k).card =
      (sortLabels c.1 k).length := by
  rw [← List.toFinset_card_of_nodup (nodup_sortLabels c.1 k), ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext v
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
  exact ⟨fun ⟨_, h, e⟩ => e ▸ h,
    fun h => ⟨⟨v, Nat.lt_succ_of_le (mem_sortLabels.1 h).1⟩, h, rfl⟩⟩

/-- Sides are the sets of three labels in one set of four. -/
theorem isSide_iff (a b d : Fin (c.1 + 1)) (hab : a < b) (hbd : b < d) :
    isSide c a b d = true ↔ degree (quadSets c) {a, b, d} = 1 := by
  classical
  set ts := tetraList c with hts
  let S : List ℕ → Finset (Fin (c.1 + 1)) := fun l => Finset.univ.filter fun v => (v : ℕ) ∈ l
  have hlen : ∀ l ∈ ts, (S l).card = l.length := fun l hl => by
    obtain ⟨k, -, rfl⟩ := mem_tetraList.1 hl
    exact card_filter_mem_sortLabels k
  have hinj : ∀ l ∈ ts, ∀ l' ∈ ts, S l = S l' → l = l' := by
    intro l hl l' hl' e
    obtain ⟨k, -, rfl⟩ := mem_tetraList.1 hl
    obtain ⟨k', -, rfl⟩ := mem_tetraList.1 hl'
    refine List.filter_congr fun v hv => decide_eq_decide.2 ?_
    have hv' : v ≤ c.1 := Nat.lt_succ_iff.1 (List.mem_range.1 hv)
    have h := Finset.ext_iff.1 e ⟨v, Nat.lt_succ_of_le hv'⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, mem_sortLabels] at h
    simpa [List.idxOf_lt_length_iff, hv'] using h
  have hquad : quadSets c = (ts.toFinset.filter fun l => l.length = 4).image S := by
    ext q
    simp only [quadSets, Finset.mem_filter, List.mem_toFinset, List.mem_map, Finset.mem_image]
    exact ⟨fun ⟨⟨l, hl, e⟩, hq⟩ => ⟨l, ⟨hl, by rw [← hlen l hl, show S l = q from e, hq]⟩, e⟩,
      fun ⟨l, ⟨hl, h4⟩, e⟩ => ⟨⟨l, hl, e⟩, by rw [← e, hlen l hl, h4]⟩⟩
  have hdeg : degree (quadSets c) {a, b, d} =
      (ts.toFinset.filter fun l => l.length = 4 ∧ ({a, b, d} : Finset _) ⊆ S l).card := by
    rw [degree, hquad, Finset.filter_image, Finset.filter_filter,
      Finset.card_image_of_injOn fun l hl l' hl' e => hinj l
        (List.mem_toFinset.1 (Finset.mem_filter.1 hl).1) l'
        (List.mem_toFinset.1 (Finset.mem_filter.1 hl').1) e]
  have hsum : sumBelow ts.length (fun i => bif isQuadOver ts i a b d then 1 else 0) =
      (ts.toFinset.filter fun l => l.length = 4 ∧ ({a, b, d} : Finset _) ⊆ S l).card := by
    rw [sumBelow_eq]
    have hite : ∀ q : Bool, (bif q then (1 : ℕ) else 0) = if q then 1 else 0 := by decide
    simp only [hite]
    rw [Finset.sum_boole, Nat.cast_id]
    refine Finset.card_bij (fun i _ => ts.getD i []) (fun i hi => ?_) (fun i hi j hj e => ?_)
      fun l hl => ?_
    · obtain ⟨hi, hp⟩ := Finset.mem_filter.1 hi
      refine Finset.mem_filter.2 ⟨List.mem_toFinset.2 ?_, ?_⟩
      · rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 hi)]
        exact List.getElem_mem _
      · simpa [isQuadOver, S, Finset.insert_subset_iff, List.idxOf_lt_length_iff, and_assoc]
          using hp
    · have hi' := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
      have hj' := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
      rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at e
      exact (nodup_tetraList c).getElem_inj_iff.1 e
    · obtain ⟨hl, h4, hsub⟩ := Finset.mem_filter.1 hl
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 hl)
      refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, ?_⟩, List.getD_eq_getElem _ _ hi⟩
      simp only [isQuadOver, List.getD_eq_getElem _ _ hi, List.idxOf_lt_length_iff]
      simpa [S, Finset.insert_subset_iff, h4, and_assoc] using hsub
  simp only [isSide, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ← hts]
  exact ⟨fun h => hdeg.trans (hsum.symm.trans h.2.2),
    fun h => ⟨hab, hbd, hsum.trans (hdeg.symm.trans h)⟩⟩

/-- Boundary triangles are the sets of the sides. -/
theorem mem_boundaryTriangles_quadSets {u : Finset (Fin (c.1 + 1))} :
    u ∈ boundaryTriangles (quadSets c) ↔
      ∃ a b d : Fin (c.1 + 1), isSide c a b d = true ∧ u = {a, b, d} := by
  rw [mem_boundaryTriangles]
  constructor
  · rintro ⟨h3, hd⟩
    obtain ⟨a, b, d, rfl, hab, hbd⟩ : ∃ a b d, u = {a, b, d} ∧ a < b ∧ b < d := by
      let e := u.orderEmbOfFin h3
      refine ⟨e 0, e 1, e 2, ?_, e.strictMono (by decide), e.strictMono (by decide)⟩
      have h := u.image_orderEmbOfFin_univ h3
      conv_lhs => rw [← h]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
        Finset.mem_insert,
        Finset.mem_singleton, e, eq_comm (a := x)]
      simp
    exact ⟨a, b, d, (isSide_iff a b d hab hbd).2 hd, rfl⟩
  · rintro ⟨a, b, d, h, rfl⟩
    have hab : a < b := by
      simp only [isSide, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    have hbd : b < d := by
      simp only [isSide, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.2.1
    exact ⟨Finset.card_eq_three.2 ⟨a, b, d, hab.ne, (hab.trans hbd).ne, hbd.ne, rfl⟩,
      (isSide_iff a b d hab hbd).1 h⟩

/-- There is a side exactly when there is a boundary triangle. -/
theorem hasSideList_iff : hasSideList c = true ↔ (boundaryTriangles (quadSets c)).Nonempty := by
  simp only [hasSideList, anyBelow_iff]
  constructor
  · rintro ⟨a, ha, b, hb, d, hd, h⟩
    exact ⟨_, mem_boundaryTriangles_quadSets.2 ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨d, hd⟩, h, rfl⟩⟩
  · rintro ⟨u, hu⟩
    obtain ⟨a, b, d, h, -⟩ := mem_boundaryTriangles_quadSets.1 hu
    exact ⟨a, a.2, b, b.2, d, d.2, h⟩

/-- A test at all sides, said over the triples of labels. -/
theorem forallSides_iff {p : List ℕ → Bool} :
    forallSides c p = true ↔
      ∀ a b d : Fin (c.1 + 1), isSide c a b d = true → p [(a : ℕ), b, d] = true := by
  simp only [forallSides, allBelow_iff_forall_fin, Bool.or_eq_true, Bool.not_eq_true']
  exact ⟨fun h a b d hs => (h a b d).resolve_left (by simp [hs]), fun h a b d => by
    cases hs : isSide c a b d
    · exact Or.inl rfl
    · exact Or.inr (h a b d hs)⟩

/-- The faces of the complex of the sides lie in the sides. -/
theorem exists_side_of_mem_faces {s : Finset (Fin (c.1 + 1) → ℝ)}
    (hs : s ∈
      (spanComplex (↑(boundaryTriangles (quadSets c)) : Set (Finset (Fin (c.1 + 1))))).faces) :
    ∃ a b d : Fin (c.1 + 1), isSide c a b d = true ∧
      ∀ x ∈ s, ∃ i : Fin 3, x = Canon.unitVertex (![a, b, d] i) := by
  obtain ⟨w, ⟨-, t, ht, hwt⟩, rfl⟩ := hs
  obtain ⟨a, b, d, hside, rfl⟩ := mem_boundaryTriangles_quadSets.1 (Finset.mem_coe.1 ht)
  refine ⟨a, b, d, hside, fun x hx => ?_⟩
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hx
  have := hwt hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- **A search through lists of zeros and ones decides exactness** in a complex on unit vectors
whose simplices lie in listed triples and contain them. -/
theorem exactSearch_iff {N : ℕ} {K : SimplicialComplex ℝ (Fin N → ℝ)}
    {test : (List ℕ → Bool) → Bool} (U : List ℕ → Prop)
    (htest : ∀ p, test p = true ↔ ∀ u, U u → p u = true)
    (hlt : ∀ u, U u → ∀ i : Fin 3, u.getD i 0 < N)
    (hface : ∀ u (hu : U u), ∃ t ∈ K.faces, ∀ i : Fin 3,
      Canon.unitVertex ⟨u.getD i 0, hlt u hu i⟩ ∈ t)
    (hcover : ∀ t ∈ K.faces, ∃ u, ∃ hu : U u, ∀ x ∈ t, ∃ i : Fin 3,
      x = Canon.unitVertex ⟨u.getD i 0, hlt u hu i⟩) :
    ((boxList (N * N) 1).all fun s => !test (isSideCocycle N s) ||
      (boxList N 1).any fun f => test (isSideDifference N s f)) = true ↔ HasExactCocycles K := by
  classical
  let ι : Fin N ↪ (Fin N → ℝ) := Canon.unitVertex
  have hlt2 : ∀ a b : Fin N, N * (a : ℕ) + b < N * N := fun a b => by
    have h := Nat.mul_le_mul_left N (Nat.succ_le_of_lt a.2)
    rw [Nat.mul_succ] at h
    omega
  have hmod : ∀ x y : ℕ, x % 2 = y % 2 ↔ (x : ZMod 2) = y := fun x y =>
    (ZMod.natCast_eq_natCast_iff' x y 2).symm
  constructor
  · intro h z hz
    let s : List ℕ := List.ofFn fun k : Fin (N * N) =>
      (z (ι ⟨k / N, Nat.div_lt_of_lt_mul k.2⟩)
        (ι ⟨k % N, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => absurd k.2 (by simp [h0]))⟩)).val
    have hs : ∀ a b : Fin N, (s.getD (N * (a : ℕ) + b) 0 : ZMod 2) = z (ι a) (ι b) := fun a b => by
      have hdiv : (N * (a : ℕ) + b) / N = a := by
        rw [Nat.mul_add_div a.pos, Nat.div_eq_of_lt b.2, add_zero]
      have hrem : (N * (a : ℕ) + b) % N = b := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
      rw [List.getD_eq_getElem _ _ ((hlt2 a b).trans_eq List.length_ofFn.symm), List.getElem_ofFn]
      simp only [hdiv, hrem, Fin.eta, ZMod.natCast_val, ZMod.cast_id', id_eq]
    have hbox : s ∈ boxList (N * N) 1 := mem_boxList.2 ⟨List.length_ofFn, fun v hv => by
      obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hv
      exact Nat.le_of_lt_succ (ZMod.val_lt _)⟩
    have hco : test (isSideCocycle N s) = true := (htest _).2 fun u hu => by
      obtain ⟨t, ht, hut⟩ := hface u hu
      simp only [isSideCocycle, allBelow_iff_forall_fin, beq_iff_eq, hmod, Nat.cast_add]
      intro i j k
      have e : ∀ i j : Fin 3, (s.getD (N * u.getD i 0 + u.getD j 0) 0 : ZMod 2) =
          z (ι ⟨_, hlt u hu i⟩) (ι ⟨_, hlt u hu j⟩) := fun i j => hs ⟨_, _⟩ ⟨_, _⟩
      rw [e, e, e]
      exact hz _ ht _ (hut i) _ (hut j) _ (hut k)
    have hall := List.all_eq_true.1 h s hbox
    rw [hco, Bool.not_true, Bool.false_or, List.any_eq_true] at hall
    obtain ⟨f, -, hf⟩ := hall
    refine ⟨fun x => if hx : ∃ v, ι v = x then (f.getD (hx.choose : ℕ) 0 : ZMod 2) else 0,
      fun w hw x hx y hy => ?_⟩
    obtain ⟨u, hu, hvert⟩ := hcover w hw
    obtain ⟨i, rfl⟩ := hvert x hx
    obtain ⟨j, rfl⟩ := hvert y hy
    have hval : ∀ v, (if hx : ∃ w, ι w = ι v then (f.getD (hx.choose : ℕ) 0 : ZMod 2) else 0) =
        (f.getD (v : ℕ) 0 : ZMod 2) := fun v => by
      have hx : ∃ w, ι w = ι v := ⟨v, rfl⟩
      rw [dif_pos hx, ι.injective hx.choose_spec]
    have hd := (htest _).1 hf u hu
    simp only [isSideDifference, allBelow_iff_forall_fin, beq_iff_eq, hmod, Nat.cast_add] at hd
    show z _ _ = _
    beta_reduce
    rw [show Canon.unitVertex = ι from rfl, hval, hval, ← hs]
    exact hd i j
  · intro h
    refine List.all_eq_true.2 fun s _ => ?_
    cases hco : test (isSideCocycle N s)
    · rfl
    rw [Bool.not_true, Bool.false_or, List.any_eq_true]
    let w : (Fin N → ℝ) → (Fin N → ℝ) → ZMod 2 := fun x y =>
      Function.extend (fun p : Fin N × Fin N => (ι p.1, ι p.2))
        (fun p => (s.getD (N * (p.1 : ℕ) + p.2) 0 : ZMod 2)) 0 (x, y)
    have hw : ∀ a b : Fin N, w (ι a) (ι b) = (s.getD (N * (a : ℕ) + b) 0 : ZMod 2) := fun a b =>
      (show Function.Injective fun p : Fin N × Fin N => (ι p.1, ι p.2) from
        fun p q e => Prod.ext (ι.injective (Prod.ext_iff.1 e).1)
          (ι.injective (Prod.ext_iff.1 e).2)).extend_apply _ _ (a, b)
    have hz : Canon.IsEdgeCocycle K w := by
      intro t ht x hx y hy z hz
      obtain ⟨u, hu, hvert⟩ := hcover t ht
      obtain ⟨i, rfl⟩ := hvert x hx
      obtain ⟨j, rfl⟩ := hvert y hy
      obtain ⟨k, rfl⟩ := hvert z hz
      have hd := (htest _).1 hco u hu
      simp only [isSideCocycle, allBelow_iff_forall_fin, beq_iff_eq, hmod, Nat.cast_add] at hd
      rw [show Canon.unitVertex = ι from rfl, hw, hw, hw]
      exact hd i j k
    obtain ⟨φ, hφ⟩ := h w hz
    refine ⟨List.ofFn fun v => (φ (ι v)).val, mem_boxList.2 ⟨List.length_ofFn, fun v hv => ?_⟩,
      (htest _).2 fun u hu => ?_⟩
    · obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hv
      exact Nat.le_of_lt_succ (ZMod.val_lt _)
    have hget : ∀ v : Fin N, ((List.ofFn fun v => (φ (ι v)).val).getD (v : ℕ) 0 : ZMod 2) =
        φ (ι v) := fun v => by
      rw [List.getD_eq_getElem _ _ (v.2.trans_eq List.length_ofFn.symm), List.getElem_ofFn,
        ZMod.natCast_val, ZMod.cast_id', id_eq]
    obtain ⟨t, ht, hut⟩ := hface u hu
    simp only [isSideDifference, allBelow_iff_forall_fin, beq_iff_eq, hmod, Nat.cast_add]
    intro i j
    rw [hget ⟨_, hlt u hu i⟩, hget ⟨_, hlt u hu j⟩]
    exact (hw ⟨_, _⟩ ⟨_, _⟩).symm.trans (hφ _ ht _ (hut i) _ (hut j))

/-- **The search decides exactness on the sides.** -/
theorem hasExactSidesList_iff :
    hasExactSidesList c = true ↔
      HasExactCocycles (spanComplex
        (↑(boundaryTriangles (quadSets c)) : Set (Finset (Fin (c.1 + 1))))) := by
  classical
  have hpick : ∀ (a b d : Fin (c.1 + 1)) (i : Fin 3),
      [(a : ℕ), b, d].getD i 0 = (![a, b, d] i : ℕ) := fun a b d i => by fin_cases i <;> rfl
  refine exactSearch_iff (test := forallSides c)
    (fun u => ∃ a b d : Fin (c.1 + 1), isSide c a b d = true ∧ u = [(a : ℕ), b, d]) (fun p => ?_)
    (fun u hu i => ?_) (fun u hu => ?_) fun t ht => ?_
  · rw [forallSides_iff]
    exact ⟨fun h u ⟨a, b, d, hs, e⟩ => e ▸ h a b d hs,
      fun h a b d hs => h _ ⟨a, b, d, hs, rfl⟩⟩
  · obtain ⟨a, b, d, -, rfl⟩ := hu
    exact (hpick a b d i).trans_lt (![a, b, d] i).2
  · obtain ⟨a, b, d, hs, rfl⟩ := hu
    refine ⟨({a, b, d} : Finset _).map Canon.unitVertex, map_mem_faces_spanComplex.2 ⟨by simp, _,
      Finset.mem_coe.2 (mem_boundaryTriangles_quadSets.2 ⟨a, b, d, hs, rfl⟩), subset_rfl⟩,
      fun i => Finset.mem_map_of_mem _ ?_⟩
    fin_cases i <;> simp [Fin.ext_iff]
  · obtain ⟨a, b, d, hs, hvert⟩ := exists_side_of_mem_faces ht
    exact ⟨_, ⟨a, b, d, hs, rfl⟩, fun x hx => (hvert x hx).imp fun i h =>
      h.trans (congrArg _ (Fin.ext (hpick a b d i).symm))⟩

end NormalSurfaces.Haken
