import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.StripPieces
import Canon.Other.Proofs.Lemmas.Knot.StripComplex.Basic

/-!
# The nodes and pieces of a strip along closed polygons

Where a surface agrees near its core with one strip of a straight complex of strips along closed
polygons, the core being the polygons, it is at an even node the four triangles of a strip vertex,
at an odd node two triangles with one tip, and between neighbouring nodes one triangle, whose tip
is at the odd node.

## Main definitions

* `Canon.Flyping.stripSpace`: the points of one strip.

## Main results

* `Canon.Flyping.isStripPiece_of_stripSpace`
* `Canon.Flyping.isStripVertex_of_even`, `Canon.Flyping.isStripVertex_of_odd`
-/

noncomputable section

namespace Canon.Flyping

open Set Filter TriangleSurface PLDisc Function
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N]

/-- The points of one of the strips. -/
def stripSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Z : Finset (ι × Fin N))
    (p : ι → ℤ → E) (S : Bool → ι → ℤ → E) (c : Bool) : Set E :=
  ⋃ z : Bool × (ι × Fin N),
    convexHull ℝ (stripVertices Z p S '' (stripTriangle Z c z.1 z.2 : Set (StripVertex Z)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Z : Finset (ι × Fin N)}
  {p : ι → ℤ → E} {S : Bool → ι → ℤ → E}

omit [DecidableEq ι] in
/-- Near a point a finite union of closed sets is the union of those through it. -/
theorem eventually_mem_iUnion_iff {α X : Type*} [Finite α] [TopologicalSpace X] {A : α → Set X}
    (hA : ∀ a, IsClosed (A a)) (x : X) :
    ∀ᶠ y in 𝓝 x, (y ∈ ⋃ a, A a) ↔ ∃ a, x ∈ A a ∧ y ∈ A a := by
  filter_upwards [eventually_all.2 fun a => show ∀ᶠ y in 𝓝 x, y ∈ A a → x ∈ A a by
    by_cases h : x ∈ A a
    · exact .of_forall fun _ _ => h
    · exact ((hA a).isOpen_compl.eventually_mem h).mono fun y hy hy' => absurd hy' hy] with y hy
  simp only [mem_iUnion]
  exact ⟨fun ⟨a, ha⟩ => ⟨a, hy a ha, ha⟩, fun ⟨a, _, ha⟩ => ⟨a, ha⟩⟩

omit [Fintype ι] in
/-- A triangle of a strip with a node as a vertex is on one of the two edges there, and has a
second tip at an even node only. -/
theorem eq_or_eq_of_mem_stripTriangle (hN : Even N) {c t : Bool} {x : ι × Fin N} {i : ι} {k : ℤ}
    (h : (.inl (i, nodeOfInt N k) : StripVertex Z) ∈ stripTriangle Z c t x) :
    (x = (i, nodeOfInt N k) ∨ x = (i, nodeOfInt N (k - 1))) ∧ (t = true → Even k) := by
  obtain ⟨j, n⟩ := x
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, nodeOfInt N m = n := ⟨_, nodeOfInt_natCast n⟩
  obtain ⟨ho, he⟩ := stripEnd_nodeOfInt hN j m
  have hback : nodeOfInt N k = nodeOfInt N (m + 1) → nodeOfInt N m = nodeOfInt N (k - 1) :=
    fun h => by
      rw [← nodeOfInt_add_one] at h
      exact add_right_cancel (h.symm.trans (by rw [nodeOfInt_add_one, sub_add_cancel]))
  have htip : ∀ y, stripTip Z c y ≠ (.inl (i, nodeOfInt N k) : StripVertex Z) := fun y => by
    cases c <;> simp only [stripTip]
    · simp
    · split_ifs <;> simp
  cases t
  · simp only [stripTriangle, cond_false, Finset.mem_insert, Finset.mem_singleton, ho, he,
      Sum.inl.injEq, Prod.mk.injEq, (htip _).symm, or_false] at h
    refine ⟨?_, by simp⟩
    rcases oddNode_evenNode m with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂] at h <;>
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    exacts [.inr (by rw [hback h]), .inl (by rw [h]), .inl (by rw [h]), .inr (by rw [hback h])]
  · simp only [stripTriangle, cond_true, Finset.mem_insert, Finset.mem_singleton, ho, he,
      Sum.inl.injEq, Prod.mk.injEq, (htip _).symm, or_false] at h
    obtain ⟨rfl, h⟩ := h
    have hev : Even (evenNode m) := by
      simp only [evenNode]
      split_ifs with hm
      · exact hm
      · exact Int.even_add_one.2 hm
    refine ⟨?_, fun _ => (even_nodeOfInt hN k).1 (h ▸ (even_nodeOfInt hN _).2 hev)⟩
    rcases oddNode_evenNode m with ⟨-, e₂⟩ | ⟨-, e₂⟩ <;> rw [e₂] at h
    exacts [.inl (by rw [h]), .inr (by rw [hback h])]

variable (hN : Even N) (hp : ∀ i, Periodic (p i) (N : ℤ) ∧ ∀ c, Periodic (S c i) (N : ℤ))
  (hZ : ∀ x ∈ Z, S false x.1 (x.2 : ℕ) = S true x.1 (x.2 : ℕ))

omit [Fintype ι] [NormedSpace ℝ E] in
include hN hp hZ in
/-- The corners of a triangle of a strip. -/
theorem image_stripTriangle (c t : Bool) (i : ι) (k : ℤ) :
    stripVertices Z p S '' (stripTriangle Z c t (i, nodeOfInt N k) : Set (StripVertex Z)) =
      if t then {p i (evenNode k), p i (evenNode k) + S c i (evenNode k),
          p i (oddNode k) + S c i (oddNode k)}
      else {p i (oddNode k), p i (evenNode k), p i (oddNode k) + S c i (oddNode k)} := by
  have hnode : ∀ n, stripVertices Z p S (.inl (i, nodeOfInt N n)) = p i n := fun n =>
    apply_nodeOfInt (hp i).1 n
  have htip : ∀ n, stripVertices Z p S (stripTip Z c (i, nodeOfInt N n)) = p i n + S c i n :=
    fun n => by
      have key : ∀ b, p i ((nodeOfInt N n : Fin N) : ℕ) + S b i ((nodeOfInt N n : Fin N) : ℕ) =
          p i n + S b i n := fun b => by
        rw [apply_nodeOfInt (hp i).1, apply_nodeOfInt ((hp i).2 b)]
      cases c
      · exact key false
      · by_cases h : (i, nodeOfInt N n) ∈ Z
        · have := hZ _ h
          simp only [apply_nodeOfInt ((hp i).2 _)] at this
          simp only [stripTip, if_true, dif_pos h, stripVertices, Sum.elim_inr, Sum.elim_inl, key,
            this]
        · simp only [stripTip, if_true, dif_neg h, stripVertices, Sum.elim_inr, key]
  obtain ⟨ho, he⟩ := stripEnd_nodeOfInt hN i k
  cases t <;> simp [stripTriangle, ho, he, image_insert_eq, hnode, htip]

variable [FiniteDimensional ℝ E]
  (hΓ : IsStraightComplex (stripTriangles Z) (stripVertices Z p S))

include hΓ in
/-- A simplex through an inner point of an edge of a strip, or through a node, has its ends. -/
theorem mem_stripTriangle_of_mem_convexHull {c t t' : Bool} {x x' : ι × Fin N}
    {u v : StripVertex Z} (hu : u ∈ stripTriangle Z c t x) (hv : v ∈ stripTriangle Z c t x)
    {r r' : ℝ} (hr : 0 < r) (hr' : 0 ≤ r') (hrr : r + r' = 1)
    (hm : r • stripVertices Z p S u + r' • stripVertices Z p S v ∈
      convexHull ℝ (stripVertices Z p S '' stripTriangle Z c t' x')) :
    u ∈ stripTriangle Z c t' x' := by
  by_contra hu'
  have hmem : ∀ b y, stripTriangle Z c b y ∈ stripTriangles Z := fun b y =>
    Finset.mem_image.2 ⟨(c, b, y), Finset.mem_univ _, rfl⟩
  let w : StripVertex Z → ℝ := fun z => (if z = u then r else 0) + if z = v then r' else 0
  have hw : ∀ z, 0 ≤ w z := fun z => by
    simp only [w]; split_ifs <;> linarith
  have := hΓ.weight_eq_zero_of_mem (hmem t' x') (hmem t x) (w := w) (fun z _ => hw z)
    (by simp [w, Finset.sum_add_distrib, hu, hv, hrr])
    (by simpa [w, add_smul, Finset.sum_add_distrib, ite_smul, hu, hv] using hm) hu hu'
  simp only [w, if_pos] at this
  split_ifs at this <;> linarith

variable (c : Bool) [DecidableEq E] {T : Finset (Finset E)} {P : Set E}
  (hlocal : ∀ x ∈ P, ∀ᶠ y in 𝓝 x,
    (∃ t ∈ T, y ∈ convexHull ℝ (t : Set E)) ↔ y ∈ stripSpace Z p S c)
  (hP : ∀ y, y ∈ P ↔ ∃ i, ∃ k : ℤ, y ∈ segment ℝ (p i k) (p i (k + 1)))

include hN hp hΓ hP in
omit [DecidableEq E] in
/-- Near a point of an edge the core is the edges through it. -/
theorem eventually_mem_core_iff (i : ι) (k : ℤ) {x : E} {r r' : ℝ} (hr : 0 < r) (hr' : 0 ≤ r')
    (hrr : r + r' = 1) (hx : x = r • p i k + r' • p i (k + 1)) :
    ∀ᶠ y in 𝓝 x, y ∈ P ↔ y ∈ segment ℝ (p i k) (p i (k + 1)) ∨
      r' = 0 ∧ y ∈ segment ℝ (p i (k - 1)) (p i k) := by
  have hnode : ∀ j n, stripVertices Z p S (.inl (j, nodeOfInt N n)) = p j n := fun j n =>
    apply_nodeOfInt (hp j).1 n
  have hsegFin : ∀ y, y ∈ P ↔ y ∈ ⋃ z : ι × Fin N,
      segment ℝ (p z.1 (z.2 : ℕ)) (p z.1 ((z.2 : ℕ) + 1)) := fun y => by
    rw [hP, mem_iUnion]
    refine ⟨fun ⟨j, n, h⟩ => ⟨(j, nodeOfInt N n), ?_⟩, fun ⟨z, h⟩ => ⟨z.1, _, h⟩⟩
    have e₁ : p j ((nodeOfInt N n : Fin N) : ℕ) = p j n := apply_nodeOfInt (hp j).1 n
    have e₂ : p j (((nodeOfInt N n : Fin N) : ℕ) + 1) = p j (n + 1) :=
      apply_nodeOfInt (f := fun m => p j (m + 1))
        (fun m => by simpa only [add_right_comm] using (hp j).1 (m + 1)) n
    simpa only [e₁, e₂] using h
  filter_upwards [eventually_mem_iUnion_iff (fun z : ι × Fin N => show
    IsClosed (segment ℝ (p z.1 (z.2 : ℕ)) (p z.1 ((z.2 : ℕ) + 1))) by
      rw [← convexHull_pair]; exact (toFinite _).isClosed_convexHull ℝ) x] with y hy
  refine ⟨fun hyP => ?_, ?_⟩
  swap
  · rintro (h | ⟨-, h⟩)
    · exact (hP y).2 ⟨i, k, h⟩
    · exact (hP y).2 ⟨i, k - 1, by simpa using h⟩
  obtain ⟨⟨j, n⟩, hxs, hys⟩ := hy.1 ((hsegFin y).1 hyP)
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, nodeOfInt N m = n := ⟨_, nodeOfInt_natCast n⟩
  have e₁ : p j ((nodeOfInt N m : Fin N) : ℕ) = p j m := apply_nodeOfInt (hp j).1 m
  have e₂ : p j (((nodeOfInt N m : Fin N) : ℕ) + 1) = p j (m + 1) :=
    apply_nodeOfInt (f := fun l => p j (l + 1))
      (fun l => by simpa only [add_right_comm] using (hp j).1 (l + 1)) m
  simp only [e₁, e₂] at hxs hys
  have hin : ∀ j n, (.inl (j, nodeOfInt N n) : StripVertex Z) ∈
        stripTriangle Z false false (j, nodeOfInt N n) ∧
      (.inl (j, nodeOfInt N (n + 1)) : StripVertex Z) ∈
        stripTriangle Z false false (j, nodeOfInt N n) := fun j n => by
    rcases oddNode_evenNode n with ⟨a, b⟩ | ⟨a, b⟩ <;>
      simp [stripTriangle, stripEnd_nodeOfInt hN, a, b]
  have hsub : segment ℝ (p j m) (p j (m + 1)) ⊆ convexHull ℝ
      (stripVertices Z p S '' stripTriangle Z false false (j, nodeOfInt N m)) := by
    rw [← convexHull_pair, ← hnode, ← hnode]
    exact convexHull_mono (insert_subset_iff.2 ⟨mem_image_of_mem _ (hin j m).1,
      singleton_subset_iff.2 (mem_image_of_mem _ (hin j m).2)⟩)
  have hk := mem_stripTriangle_of_mem_convexHull hΓ (hin i k).1 (hin i k).2 hr hr' hrr
    (t' := false) (x' := (j, nodeOfInt N m)) (by rw [hnode, hnode, ← hx]; exact hsub hxs)
  -- the edge is the edge after or before the node
  obtain ⟨hjm, -⟩ := eq_or_eq_of_mem_stripTriangle hN hk
  have hshift : ∀ {n}, nodeOfInt N m = nodeOfInt N n →
      p j m = p j n ∧ p j (m + 1) = p j (n + 1) := fun {n} h => by
    constructor
    · rw [← hnode, h, hnode]
    · rw [← hnode, ← nodeOfInt_add_one, h, nodeOfInt_add_one, hnode]
  simp only [Prod.mk.injEq] at hjm
  rcases hjm with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · obtain ⟨a, b⟩ := hshift h
    exact .inl (by rwa [a, b] at hys)
  rcases hr'.eq_or_lt with h0 | hpos
  · obtain ⟨a, b⟩ := hshift h
    rw [a, b, sub_add_cancel] at hys
    exact .inr ⟨h0.symm, hys⟩
  have hk1 := mem_stripTriangle_of_mem_convexHull hΓ (hin j k).2 (hin j k).1 hpos hr.le
    (by linarith) (t' := false) (x' := (j, nodeOfInt N m))
    (by rw [hnode, hnode, add_comm, ← hx]; exact hsub hxs)
  obtain ⟨hjm', -⟩ := eq_or_eq_of_mem_stripTriangle hN hk1
  simp only [Prod.mk.injEq, true_and, add_sub_cancel_right] at hjm'
  rcases hjm' with h' | h'
  · obtain ⟨a, b⟩ := hshift h'
    obtain ⟨c₁, c₂⟩ := hshift h
    rw [sub_add_cancel] at c₂
    rw [a, c₂, segment_symm] at hys
    exact .inl hys
  · obtain ⟨a, b⟩ := hshift h'
    exact .inl (by rwa [a, b] at hys)

include hN hp hZ hΓ hlocal hP in
/-- **A piece.** -/
theorem isStripPiece_of_stripSpace (i : ι) (k : ℤ) (h₀ : p i k ∈ vertices T)
    (h₁ : p i (k + 1) ∈ vertices T) :
    IsStripPiece T P (p i (oddNode k)) (p i (evenNode k))
      (p i (oddNode k) + S c i (oddNode k)) := by
  have hnode : ∀ j n, stripVertices Z p S (.inl (j, nodeOfInt N n)) = p j n := fun j n =>
    apply_nodeOfInt (hp j).1 n
  have hends : segment ℝ (p i (oddNode k)) (p i (evenNode k)) =
        segment ℝ (p i k) (p i (k + 1)) ∧
      openSegment ℝ (p i (oddNode k)) (p i (evenNode k)) =
        openSegment ℝ (p i k) (p i (k + 1)) := by
    rcases oddNode_evenNode k with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
    exacts [⟨segment_symm ℝ _ _, openSegment_symm ℝ _ _⟩, ⟨rfl, rfl⟩]
  have hsub : segment ℝ (p i k) (p i (k + 1)) ⊆ P := fun y hy => (hP y).2 ⟨i, k, hy⟩
  refine ⟨?_, ?_, hends.1 ▸ hsub, fun m hm => ?_, fun m hm => ?_⟩
  · rcases oddNode_evenNode k with ⟨a, -⟩ | ⟨a, -⟩ <;> rwa [a]
  · rcases oddNode_evenNode k with ⟨-, b⟩ | ⟨-, b⟩ <;> rwa [b]
  · rw [hends.2] at hm
    obtain ⟨r, r', hr, hr', hrr, rfl⟩ := hm
    have hclosed : ∀ z : Bool × (ι × Fin N), IsClosed
        (convexHull ℝ (stripVertices Z p S '' (stripTriangle Z c z.1 z.2 : Set (StripVertex Z)))) :=
      fun z => ((toFinite _).image _).isClosed_convexHull ℝ
    filter_upwards [hlocal _ (hsub ⟨r, r', hr.le, hr'.le, hrr, rfl⟩),
      eventually_mem_iUnion_iff hclosed (r • p i k + r' • p i (k + 1))] with y hy hy'
    rw [hy, stripSpace, hy']
    obtain ⟨hin₁, hin₂⟩ : (.inl (i, nodeOfInt N k) : StripVertex Z) ∈
          stripTriangle Z c false (i, nodeOfInt N k) ∧
        (.inl (i, nodeOfInt N (k + 1)) : StripVertex Z) ∈
          stripTriangle Z c false (i, nodeOfInt N k) := by
      rcases oddNode_evenNode k with ⟨a, b⟩ | ⟨a, b⟩ <;>
        simp [stripTriangle, stripEnd_nodeOfInt hN, a, b]
    have himg := image_stripTriangle hN hp hZ c false i k
    simp only [Bool.false_eq_true, if_false] at himg
    constructor
    · rintro ⟨⟨t, x⟩, hxt, hyt⟩
      have hk := mem_stripTriangle_of_mem_convexHull hΓ hin₁ hin₂ hr hr'.le hrr
        (t' := t) (x' := x) (by rw [hnode, hnode]; exact hxt)
      have hk1 := mem_stripTriangle_of_mem_convexHull hΓ hin₂ hin₁ hr' hr.le (by linarith)
        (t' := t) (x' := x) (by rw [hnode, hnode, add_comm]; exact hxt)
      obtain ⟨hx, ht⟩ := eq_or_eq_of_mem_stripTriangle hN hk
      obtain ⟨hx', ht'⟩ := eq_or_eq_of_mem_stripTriangle hN hk1
      obtain rfl : t = false := by
        cases t
        · rfl
        · exact absurd (ht' rfl) (by simpa [Int.even_add_one] using ht rfl)
      rw [add_sub_cancel_right] at hx'
      rcases hx' with rfl | rfl
      · rcases hx with hx | hx <;> simp only [Prod.mk.injEq, true_and] at hx
        · rwa [hx, himg] at hyt
        · -- two nodes only
          rw [image_stripTriangle hN hp hZ c false i (k + 1)] at hyt
          simp only [Bool.false_eq_true, if_false] at hyt
          have hc : ∀ n n', nodeOfInt N n = nodeOfInt N n' →
              p i n = p i n' ∧ S c i n = S c i n' := fun n n' h =>
            ⟨by rw [← apply_nodeOfInt (N := N) (hp i).1 n, h, apply_nodeOfInt (hp i).1],
              by rw [← apply_nodeOfInt (N := N) ((hp i).2 c) n, h, apply_nodeOfInt ((hp i).2 c)]⟩
          have h2 : nodeOfInt N (k + 1 + 1) = nodeOfInt N k := by
            rw [← nodeOfInt_add_one, hx, nodeOfInt_add_one, sub_add_cancel]
          obtain ⟨a₁, a₂⟩ := hc _ _ h2
          rcases Int.even_or_odd k with hk' | hk'
          · simp only [oddNode, evenNode, hk', Int.even_add_one, not_true, if_false, if_true,
              a₁] at hyt ⊢
            exact hyt
          · have hk'' : ¬ Even k := Int.not_even_iff_odd.2 hk'
            simp only [oddNode, evenNode, hk'', Int.even_add_one, not_false_iff, if_false,
              if_true, a₁, a₂] at hyt ⊢
            exact hyt
      · rwa [himg] at hyt
    · intro hyt
      rw [← himg] at hyt
      refine ⟨(false, (i, nodeOfInt N k)), ?_, hyt⟩
      rw [← hnode i k, ← hnode i (k + 1)]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (mem_image_of_mem _ hin₁))
        (subset_convexHull ℝ _ (mem_image_of_mem _ hin₂)) hr.le hr'.le hrr
  · rw [hends.2] at hm
    obtain ⟨r, r', hr, hr', hrr, rfl⟩ := hm
    rw [hends.1]
    refine (eventually_mem_core_iff hN hp hΓ hP i k hr hr'.le hrr rfl).mono fun y hy => ?_
    simpa [hr'.ne'] using hy

variable {K : Geometry.SimplicialComplex ℝ E} (hT : IsEmbedded T id) (hK : K.faces.Finite)
  (hKf : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧ ∃ t ∈ T, s ⊆ t)
  (hfull : ∀ r ∈ K.faces, (openFace r ∩ P).Nonempty → convexHull ℝ (r : Set E) ⊆ P)
  (hfullv : ∀ r ∈ K.faces, (r : Set E) ⊆ P → convexHull ℝ (r : Set E) ⊆ P)

include hN hp hΓ hlocal hP hT hK hKf hfull hfullv in
/-- A node is a strip vertex of the triangles at it. -/
theorem isStripVertex_of_node (i : ι) (k : ℤ) (hv : p i k ∈ vertices T) {a b b' : E}
    (hcases : ∀ y, (y ∈ convexHull ℝ ({p i k, p i (k - 1), a} : Set E) ∨
      y ∈ convexHull ℝ ({p i k, a, b} : Set E) ∨ y ∈ convexHull ℝ ({p i k, b, b'} : Set E) ∨
      y ∈ convexHull ℝ ({p i k, p i (k + 1), b'} : Set E)) ↔
      ∃ t : Bool, (t = true → Even k) ∧ ∃ n, (n = k ∨ n = k - 1) ∧
        y ∈ convexHull ℝ (stripVertices Z p S '' stripTriangle Z c t (i, nodeOfInt N n))) :
    IsStripVertex K P (p i k) (p i (k - 1)) (p i (k + 1)) a b b' := by
  have hnode : ∀ j n, stripVertices Z p S (.inl (j, nodeOfInt N n)) = p j n := fun j n =>
    apply_nodeOfInt (hp j).1 n
  have hxP : p i k ∈ P := (hP _).2 ⟨i, k, left_mem_segment ℝ _ _⟩
  obtain ⟨s, hs, hxs⟩ := mem_vertices.1 hv
  have hxK : ({p i k} : Finset E) ∈ K.faces :=
    (hKf _).2 ⟨Finset.singleton_nonempty _, s, hs, Finset.singleton_subset_iff.2 hxs⟩
  refine ⟨hK, hxK, fun r hr _ => ?_, ?_, ?_, hfull, hfullv⟩
  · obtain ⟨-, u, hu, hru⟩ := (hKf r).1 hr
    exact (Finset.card_le_card hru).trans (hT.card_eq u hu).le
  · have hclosed : ∀ z : Bool × (ι × Fin N), IsClosed
        (convexHull ℝ (stripVertices Z p S '' (stripTriangle Z c z.1 z.2 : Set (StripVertex Z)))) :=
      fun z => ((toFinite _).image _).isClosed_convexHull ℝ
    filter_upwards [hlocal _ hxP, eventually_mem_iUnion_iff hclosed (p i k)] with y hy hy'
    have hKT : y ∈ K.space ↔ ∃ t ∈ T, y ∈ convexHull ℝ (t : Set E) := by
      rw [Geometry.SimplicialComplex.mem_space_iff]
      exact ⟨fun ⟨f, hf, hyf⟩ => have ⟨_, t, ht, hft⟩ := (hKf f).1 hf
          ⟨t, ht, convexHull_mono (Finset.coe_subset.2 hft) hyf⟩,
        fun ⟨t, ht, hyt⟩ => ⟨t, (hKf t).2 ⟨Finset.card_pos.1 (by
          rw [hT.card_eq t ht]; norm_num), t, ht, subset_rfl⟩, hyt⟩⟩
    rw [hKT, hy, stripSpace, hy', hcases]
    have hin : (.inl (i, nodeOfInt N k) : StripVertex Z) ∈
        stripTriangle Z c false (i, nodeOfInt N k) := by
      rcases oddNode_evenNode k with ⟨a, b⟩ | ⟨a, b⟩ <;>
        simp [stripTriangle, stripEnd_nodeOfInt hN, a, b]
    constructor
    · rintro ⟨⟨t, x⟩, hxt, hyt⟩
      have hk := mem_stripTriangle_of_mem_convexHull hΓ hin hin one_pos le_rfl (add_zero 1)
        (t' := t) (x' := x) (by simpa [hnode] using hxt)
      obtain ⟨hx, ht⟩ := eq_or_eq_of_mem_stripTriangle hN hk
      rcases hx with rfl | rfl
      exacts [⟨t, ht, k, .inl rfl, hyt⟩, ⟨t, ht, k - 1, .inr rfl, hyt⟩]
    · rintro ⟨t, ht, n, hn, hyt⟩
      refine ⟨(t, (i, nodeOfInt N n)), subset_convexHull ℝ _
        ⟨.inl (i, nodeOfInt N k), ?_, hnode i k⟩, hyt⟩
      rcases Bool.eq_false_or_eq_true t with rfl | rfl
      · have hk := ht rfl
        rcases hn with rfl | rfl
        · simp [stripTriangle, stripEnd_nodeOfInt hN, evenNode, hk]
        · have hodd : ¬ Even (k - 1) := Int.not_even_iff_odd.2 (hk.sub_odd odd_one)
          simp [stripTriangle, stripEnd_nodeOfInt hN, evenNode, hodd]
      · rcases hn with rfl | rfl
        · exact hin
        · rcases oddNode_evenNode (k - 1) with ⟨a, b⟩ | ⟨a, b⟩ <;>
            simp [stripTriangle, stripEnd_nodeOfInt hN, a, b]
  · refine (eventually_mem_core_iff hN hp hΓ hP i k one_pos le_rfl (add_zero 1)
      (x := p i k) (by simp)).mono fun y hy => ?_
    rw [hy, segment_symm ℝ (p i k) (p i (k - 1))]
    tauto

include hN hp hZ hΓ hlocal hP hT hK hKf hfull hfullv in
/-- **An even node**: four triangles. -/
theorem isStripVertex_of_even (i : ι) (k : ℤ) (hk : Even k) (hv : p i k ∈ vertices T) :
    IsStripVertex K P (p i k) (p i (k - 1)) (p i (k + 1)) (p i (k - 1) + S c i (k - 1))
      (p i k + S c i k) (p i (k + 1) + S c i (k + 1)) := by
  refine isStripVertex_of_node hN hp hΓ c hlocal hP hT hK hKf hfull hfullv i k hv fun y => ?_
  have hodd : ¬ Even (k - 1) := by simpa [Int.even_sub_one] using hk
  simp only [Bool.exists_bool, Bool.false_eq_true, false_imp_iff, true_and, forall_const, hk,
    exists_eq_or_imp, exists_eq_left, image_stripTriangle hN hp hZ, if_false, if_true, oddNode,
    evenNode, hodd, sub_add_cancel]
  rw [insert_comm (p i (k + 1)) (p i k), insert_comm (p i (k - 1)) (p i k),
    pair_comm (p i (k - 1) + S c i (k - 1)) (p i k + S c i k)]
  tauto

include hN hp hZ hΓ hlocal hP hT hK hKf hfull hfullv in
/-- **An odd node**: two triangles with one tip. -/
theorem isStripVertex_of_odd (i : ι) (k : ℤ) (hk : ¬ Even k) (hv : p i k ∈ vertices T) :
    IsStripVertex K P (p i k) (p i (k - 1)) (p i (k + 1)) (p i k + S c i k) (p i k + S c i k)
      (p i k + S c i k) := by
  refine isStripVertex_of_node hN hp hΓ c hlocal hP hT hK hKf hfull hfullv i k hv fun y => ?_
  have hev : Even (k - 1) := by simpa [Int.even_sub_one] using hk
  simp only [Bool.exists_bool, Bool.false_eq_true, false_imp_iff, true_and, forall_const, hk,
    exists_eq_or_imp, exists_eq_left, image_stripTriangle hN hp hZ, if_false, if_true, oddNode,
    evenNode, hev, sub_add_cancel, false_and, or_false]
  have hdeg : convexHull ℝ ({p i k, p i k + S c i k, p i k + S c i k} : Set E) ⊆
      convexHull ℝ ({p i k, p i (k + 1), p i k + S c i k} : Set E) :=
    convexHull_mono (by simp [insert_subset_iff])
  constructor
  · rintro (h | h | h | h)
    exacts [.inr h, .inl (hdeg h), .inl (hdeg h), .inl h]
  · rintro (h | h)
    exacts [.inr (.inr (.inr h)), .inl h]

end Canon.Flyping
