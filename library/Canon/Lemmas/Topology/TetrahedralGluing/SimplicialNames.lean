/-
The vertices of a subdivided gluing as names.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.ClosedPatch
import Canon.Lemmas.Topology.TetrahedralGluing.EdgesConnected
import Canon.Lemmas.Topology.TetrahedralGluing.SimplicialGluing

/-!
# Subdivisions of coloured gluings are simplicial

A gluing all whose vertex maps are the identity has coloured vertices.  In its barycentric
subdivision a vertex knows its label, the labels of the cell it stands for and, for a tetrahedron
or a face, the cell.  So the tetrahedra have four different vertices and are known by them, a
triangle of vertices belongs to exactly two tetrahedra, and the link of every edge is connected.
-/

open Equiv Finset

namespace TetrahedralGluing

/-- The labels of the cell that the label `i` of a flag stands for. -/
def cellLabels (p : Perm (Fin 4)) (i : Fin 4) : Finset (Fin 4) :=
  (univ.filter (· ≤ i)).image p

/-- Relabelling a flag relabels its cells. -/
theorem cellLabels_mul (p q : Perm (Fin 4)) (i : Fin 4) :
    cellLabels (p * q) i = (cellLabels q i).image ⇑p := by
  simp only [cellLabels, image_image]
  rfl

/-- Exchanging two consecutive labels keeps the other cells. -/
theorem cellLabels_swap (p : Perm (Fin 4)) (a i : Fin 4) (ha : a ≠ 3) (hi : a ≠ i) :
    cellLabels (p * swap a (a + 1)) i = cellLabels p i := by
  have key : ∀ a i : Fin 4, a ≠ 3 → a ≠ i →
      cellLabels (swap a (a + 1)) i = cellLabels 1 i := by
    decide +kernel
  rw [cellLabels_mul, key a i ha hi, ← cellLabels_mul, mul_one]

/-- Flags with one cell are equal up to a permutation keeping it. -/
theorem cellLabels_inv_mul {p q : Perm (Fin 4)} {i : Fin 4}
    (h : cellLabels p i = cellLabels q i) : cellLabels (p⁻¹ * q) i = cellLabels 1 i := by
  rw [cellLabels_mul, ← h, ← cellLabels_mul, inv_mul_cancel]

/-- A flag is known by the labels of its cells. -/
theorem eq_of_cellLabels (p q : Perm (Fin 4))
    (h : ∀ i, i ≠ 3 → cellLabels p i = cellLabels q i) : p = q := by
  have key : ∀ r : Perm (Fin 4), (∀ i, i ≠ 3 → cellLabels r i = cellLabels 1 i) → r = 1 := by
    decide +kernel
  exact inv_mul_eq_one.1 (key (p⁻¹ * q) fun i hi => cellLabels_inv_mul (h i hi))

/-- A flag is known by all cells but one up to one exchange of labels. -/
theorem eq_or_eq_of_cellLabels (a : Fin 4) (p q : Perm (Fin 4)) (ha : a ≠ 3)
    (h : ∀ i, i ≠ a → cellLabels p i = cellLabels q i) :
    q = p ∨ q = p * swap a (a + 1) := by
  -- up to `p`, only `p = 1` is to be checked
  have key : ∀ (a : Fin 4) (r : Perm (Fin 4)), a ≠ 3 →
      (∀ i, i ≠ a → cellLabels r i = cellLabels 1 i) → r = 1 ∨ r = swap a (a + 1) := by
    decide +kernel
  refine (key a (p⁻¹ * q) ha fun i hi => cellLabels_inv_mul (h i hi)).imp
    (fun e => (inv_mul_eq_one.1 e).symm) fun e => ?_
  rw [← e, mul_inv_cancel_left]

/-- Short words in exchanges of consecutive labels. -/
def swapWords : List (List (Fin 4)) :=
  [[], [0], [1], [2], [0, 1], [1, 0], [0, 1, 0], [1, 2], [2, 1], [1, 2, 1], [0, 2]]

/-- The permutation of a word in exchanges. -/
def swapProduct (w : List (Fin 4)) : Perm (Fin 4) :=
  (w.map fun a => swap a (a + 1)).prod

/-- Permutations keeping two cells are words in exchanges avoiding them. -/
theorem exists_swapWord {i j : Fin 4} {d : Perm (Fin 4)} (hij : i ≠ j) (hj : 2 ≤ j)
    (hdi : cellLabels d i = cellLabels 1 i) (hdj : cellLabels d j = cellLabels 1 j) :
    ∃ w ∈ swapWords, (∀ a ∈ w, a ≠ i ∧ a ≠ j ∧ a ≠ 3) ∧ swapProduct w = d := by
  have key : ∀ (i j : Fin 4) (d : Perm (Fin 4)),
      (i ≠ j ∧ 2 ≤ j ∧ cellLabels d i = cellLabels 1 i ∧ cellLabels d j = cellLabels 1 j) →
      (swapWords.any fun w => w.all (fun a => a != i && a != j && a != 3) &&
        decide (swapProduct w = d)) = true := by
    decide +kernel
  simpa [List.any_eq_true, and_assoc] using key i j d ⟨hij, hj, hdi, hdj⟩

variable {σ : Type} (L : TetrahedralGluing σ)

/-- Crossing a face of a coloured gluing keeps the order of the labels. -/
theorem flagStep_three (hL : ∀ f, L.vertexMap f = 1) (x : σ × Perm (Fin 4)) :
    L.flagStep 3 x = ((L.partner (x.1, x.2 3)).1, x.2) := by
  simp [flagStep, hL]

/-- What is constant along the steps is constant on classes. -/
theorem flag_invariant {Z : Type*} (F : (σ × Perm (Fin 4)) × Fin 4 × Fin 4 → Z)
    (hF : ∀ x a i j, a ≠ i → a ≠ j → F (L.flagStep a x, i, j) = F (x, i, j))
    {u v : (σ × Perm (Fin 4)) × Fin 4 × Fin 4}
    (h : (subdivision L).endPair u = (subdivision L).endPair v) : F u = F v :=
  congrArg (Quot.lift F fun u v ⟨a, hi, hj, he⟩ => by
    subst he
    exact (hF u.1 a u.2.1 u.2.2 hi hj).symm) h

/-- A corner class has one label. -/
theorem label_eq {u v : (σ × Perm (Fin 4)) × Fin 4 × Fin 4}
    (h : (subdivision L).endPair u = (subdivision L).endPair v) : u.2 = v.2 :=
  L.flag_invariant (fun u => u.2) (fun _ _ _ _ _ _ => rfl) h

variable (hL : ∀ f, L.vertexMap f = 1)
include hL

/-- The cells of a corner class. -/
theorem cellLabels_eq {x y : σ × Perm (Fin 4)} {i j : Fin 4}
    (h : (subdivision L).cornerClass (x, i) = (subdivision L).cornerClass (y, j)) :
    i = j ∧ cellLabels x.2 i = cellLabels y.2 i := by
  obtain rfl : i = j := congrArg Prod.fst (L.label_eq h)
  refine ⟨rfl, L.flag_invariant (fun u => cellLabels u.1.2 u.2.1) (fun x a i j hai _ => ?_) h⟩
  by_cases ha : a = 3
  · subst ha
    simp [L.flagStep_three hL]
  · simp only [flagStep, ha, if_false]
    exact cellLabels_swap x.2 a i ha hai

omit hL in
/-- The class of the centre of a tetrahedron knows it. -/
theorem fst_eq_of_centre {x y : σ × Perm (Fin 4)}
    (h : (subdivision L).cornerClass (x, 3) = (subdivision L).cornerClass (y, 3)) : x.1 = y.1 := by
  have := L.flag_invariant (fun u => if u.2.1 = 3 then some u.1.1 else none)
    (fun x a i j hai _ => ?_) h
  · simpa using this
  · by_cases hi : i = 3
    · simp [flagStep, show a ≠ 3 from hi ▸ hai, hi]
    · simp [hi]

/-- The class of the centre of a face knows it. -/
theorem face_eq_of_centre {x y : σ × Perm (Fin 4)}
    (h : (subdivision L).cornerClass (x, 2) = (subdivision L).cornerClass (y, 2)) :
    x.1 = y.1 ∨ y.1 = (L.partner (x.1, x.2 3)).1 := by
  have := L.flag_invariant (fun u => if u.2.1 = 2 then
      some s((u.1.1, u.1.2 3), L.partner (u.1.1, u.1.2 3)) else none)
    (fun x a i j hai _ => ?_) h
  · simp only [if_true, Option.some.injEq, Sym2.eq_iff] at this
    rcases this with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact .inl (congrArg Prod.fst h1 :)
    · exact .inr (congrArg Prod.fst h2).symm
  · by_cases hi : i = 2
    · subst hi
      simp only [if_true, Option.some.injEq]
      have key : ∀ a : Fin 4, a ≠ 3 → a ≠ 2 → a ≠ 3 ∧ a + 1 ≠ 3 := by decide
      by_cases ha : a = 3
      · subst ha
        have hf : ((L.partner (x.1, x.2 3)).1, x.2 3) = L.partner (x.1, x.2 3) :=
          Prod.ext rfl (by simpa [hL] using L.vertexMap_self (x.1, x.2 3))
        simp only [L.flagStep_three hL]
        rw [hf, L.partner_partner, Sym2.eq_swap]
      · obtain ⟨h1, h2⟩ := key a ha hai
        simp [flagStep, ha, swap_apply_of_ne_of_ne (Ne.symm h1) (Ne.symm h2)]
    · simp [hi]

/-- A tetrahedron of the subdivision is known by its vertices. -/
theorem flag_eq_of_cornerClass {x y : σ × Perm (Fin 4)}
    (h : ∀ i, (subdivision L).cornerClass (x, i) = (subdivision L).cornerClass (y, i)) : x = y :=
  Prod.ext (L.fst_eq_of_centre (h 3))
    (eq_of_cellLabels _ _ fun i _ => (L.cellLabels_eq hL (h i)).2)

/-- Tetrahedra of the subdivision with three common vertices are one or are neighbours. -/
theorem flag_eq_or_eq_flagStep {x y : σ × Perm (Fin 4)} {a : Fin 4}
    (h : ∀ i, i ≠ a → (subdivision L).cornerClass (x, i) = (subdivision L).cornerClass (y, i)) :
    y = x ∨ y = L.flagStep a x := by
  by_cases ha : a = 3
  · subst ha
    have hp := eq_of_cellLabels x.2 y.2 fun i hi => (L.cellLabels_eq hL (h i hi)).2
    rw [L.flagStep_three hL]
    rcases L.face_eq_of_centre hL (h 2 (by decide)) with ht | ht
    · exact .inl (Prod.ext ht.symm hp.symm)
    · exact .inr (Prod.ext ht hp.symm)
  · have ht := L.fst_eq_of_centre (h 3 (Ne.symm ha))
    simp only [flagStep, ha, if_false]
    rcases eq_or_eq_of_cellLabels a x.2 y.2 ha fun i hi => (L.cellLabels_eq hL (h i hi)).2 with
      e | e
    exacts [.inl (Prod.ext ht.symm e), .inr (Prod.ext ht.symm e)]

/-- Two corners of a subdivided coloured gluing at two vertices have one edge. -/
theorem endPair_eq_of_cornerClass {x y : σ × Perm (Fin 4)} {i j : Fin 4} (hij : i ≠ j)
    (hi : (subdivision L).cornerClass (x, i) = (subdivision L).cornerClass (y, i))
    (hj : (subdivision L).cornerClass (x, j) = (subdivision L).cornerClass (y, j)) :
    (subdivision L).endPair (x, i, j) = (subdivision L).endPair (y, i, j) := by
  have step : ∀ x a i j, a ≠ i → a ≠ j →
      (subdivision L).endPair (L.flagStep a x, i, j) = (subdivision L).endPair (x, i, j) :=
    fun x a i j h h' => (subdivision L).endPair_map h h'
  have big : ∀ {i j : Fin 4} {x y : σ × Perm (Fin 4)}, i ≠ j → 2 ≤ j →
      (subdivision L).cornerClass (x, i) = (subdivision L).cornerClass (y, i) →
      (subdivision L).cornerClass (x, j) = (subdivision L).cornerClass (y, j) → x.1 = y.1 →
      (subdivision L).endPair (x, i, j) = (subdivision L).endPair (y, i, j) := by
    intro i j x y hij hj2 hi hj ht
    obtain ⟨w, -, hw, he⟩ := exists_swapWord hij hj2
      (cellLabels_inv_mul (L.cellLabels_eq hL hi).2) (cellLabels_inv_mul (L.cellLabels_eq hL hj).2)
    have key : ∀ (w : List (Fin 4)), (∀ a ∈ w, a ≠ i ∧ a ≠ j ∧ a ≠ 3) → ∀ p : Perm (Fin 4),
        (subdivision L).endPair ((x.1, p * swapProduct w), i, j) =
          (subdivision L).endPair ((x.1, p), i, j) := by
      intro w
      induction w with
      | nil => simp [swapProduct]
      | cons a w ih =>
        intro hw p
        obtain ⟨hai, haj, ha3⟩ := hw a (List.mem_cons_self ..)
        have := ih (fun b hb => hw b (List.mem_cons_of_mem a hb)) (p * swap a (a + 1))
        simp only [swapProduct, List.map_cons, List.prod_cons, ← mul_assoc] at this ⊢
        rw [this, ← step (x.1, p) a i j hai haj]
        simp [flagStep, ha3]
    have := key w hw x.2
    rw [he, mul_inv_cancel_left, ht] at this
    rw [← Prod.mk.eta (p := x), ← Prod.mk.eta (p := y), ht, ← this]
  -- the larger of the two labels decides
  wlog hlt : i < j generalizing i j
  · exact congrArg (subdivision L).reverse
      (this hij.symm hj hi (lt_of_le_of_ne (not_lt.1 hlt) hij.symm))
  obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · obtain rfl : i = 0 := by omega
    have := L.flag_invariant (fun u => if u.2.1 = 1 then
        some s((subdivision L).endPair (u.1, 0, 1),
          (subdivision L).endPair ((u.1.1, u.1.2 * swap 0 1), 0, 1)) else none)
      (fun x a p q hap _ => ?_) hj
    · simp only [if_true, Option.some.injEq, Sym2.eq_iff] at this
      rcases this with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact h1
      · have htail : (subdivision L).cornerClass (x, 0) =
            (subdivision L).cornerClass ((y.1, y.2 * swap 0 1), 0) :=
          congrArg (subdivision L).tail h1
        have h0 := (L.cellLabels_eq hL htail).2
        rw [(L.cellLabels_eq hL hi).2] at h0
        simp only [cellLabels] at h0
        rw [show (univ.filter (· ≤ (0 : Fin 4))) = {0} by decide] at h0
        simp at h0
    · by_cases hp : p = 1
      · subst hp
        simp only [if_true, Option.some.injEq]
        obtain rfl | rfl | rfl : a = 0 ∨ a = 2 ∨ a = 3 := by omega
        · simp [flagStep, mul_assoc, Sym2.eq_swap]
        · rw [step x 2 0 1 (by decide) (by decide),
            ← step (x.1, x.2 * swap 0 1) 2 0 1 (by decide) (by decide)]
          simp [flagStep, mul_assoc,
            show swap (2 : Fin 4) 3 * swap 0 1 = swap 0 1 * swap 2 3 by decide]
        · rw [step x 3 0 1 (by decide) (by decide),
            ← step (x.1, x.2 * swap 0 1) 3 0 1 (by decide) (by decide)]
          simp [L.flagStep_three hL, swap_apply_of_ne_of_ne]
      · simp [hp]
  · rcases L.face_eq_of_centre hL hj with ht | ht
    · exact big hij le_rfl hi hj ht
    · have hx := step x 3 i 2 (by omega) (by decide)
      rw [← hx]
      have hcl : ∀ k : Fin 4, k ≠ 3 → (subdivision L).cornerClass (L.flagStep 3 x, k) =
          (subdivision L).cornerClass (x, k) := fun k hk => step x 3 k k hk.symm hk.symm
      exact big hij le_rfl ((hcl i (by omega)).trans hi) ((hcl 2 (by decide)).trans hj)
        (by rw [L.flagStep_three hL]; exact ht.symm)
  · exact big hij (by decide) hi hj (L.fst_eq_of_centre hj)

omit hL in
/-- The names of the corners. -/
theorem cornerVertex_eq_iff {x y : σ × Perm (Fin 4)} {i j : Fin 4} :
    (subdivision L).cornerVertex (x, i) = (subdivision L).cornerVertex (y, j) ↔
      (subdivision L).cornerClass (x, i) = (subdivision L).cornerClass (y, j) :=
  Subtype.ext_iff

variable [DecidableEq (subdivision L).Vertices]

omit hL in
/-- The vertices of a tetrahedron as the image of its corners. -/
theorem facet_eq (x : σ × Perm (Fin 4)) :
    (subdivision L).facet x = univ.image fun i => (subdivision L).cornerVertex (x, i) := by
  ext v
  simp [facet]

/-- The corners name the tetrahedra of the subdivision. -/
theorem isNaming_closedPatch :
    (closedPatch (subdivision L)).IsNaming (fun x i => (subdivision L).cornerVertex (x, i))
      fun b : Empty => b.elim := by
  let H := subdivision L
  let v : σ × Perm (Fin 4) → Fin 4 → H.Vertices := fun x i => H.cornerVertex (x, i)
  let w : Empty → Fin 4 → H.Vertices := fun b => b.elim
  have hkeep : ∀ x c, c ≠ portLabel x → Patch.slotName v w ((closedPatch H).partner x)
      ((closedPatch H).map x c) = Patch.slotName v w x c := by
    rintro (⟨x, a⟩ | b) c hc
    · exact L.cornerVertex_eq_iff.2 (H.endPair_map (t := x) (a := a) (Ne.symm hc) (Ne.symm hc))
    · exact b.elim
  have hinj : ∀ x, Function.Injective (v x) := fun x i j h =>
    (L.cellLabels_eq hL (L.cornerVertex_eq_iff.1 h)).1
  have htri : ∀ x a y b, Patch.slotTriangle v w (.inl (y, b)) =
      Patch.slotTriangle v w (.inl (x, a)) →
      b = a ∧ ∀ i, i ≠ a → H.cornerClass (x, i) = H.cornerClass (y, i) := by
    intro x a y b h
    have key : ∀ i, i ≠ a → i ≠ b ∧ H.cornerClass (x, i) = H.cornerClass (y, i) := fun i hi => by
      have hm : v x i ∈ Patch.slotTriangle v w (.inl (y, b)) := by
        rw [h]
        exact mem_image_of_mem _ (mem_erase.2 ⟨hi, mem_univ i⟩)
      obtain ⟨c, hc, he⟩ := mem_image.1 hm
      obtain rfl : c = i := (L.cellLabels_eq hL (L.cornerVertex_eq_iff.1 he)).1
      exact ⟨(mem_erase.1 hc).1, (L.cornerVertex_eq_iff.1 he).symm⟩
    refine ⟨?_, fun i hi => (key i hi).2⟩
    by_contra hba
    exact (key b hba).1 rfl
  have hnext : ∀ x a y b, Patch.slotTriangle v w (.inl (y, b)) =
      Patch.slotTriangle v w (.inl (x, a)) → (y, b) = (x, a) ∨ (y, b) = H.partner (x, a) := by
    intro x a y b h
    obtain ⟨rfl, hc⟩ := htri x a y b h
    rcases L.flag_eq_or_eq_flagStep hL hc with rfl | rfl
    exacts [.inl rfl, .inr rfl]
  refine ⟨⟨hinj, fun b => b.elim, fun x y h => ?_, fun x => ?_, fun x y z hy hz ty tz => ?_,
    fun b => b.elim⟩, hkeep⟩
  · refine L.flag_eq_of_cornerClass hL fun i => ?_
    obtain ⟨c, -, he⟩ := mem_image.1 (h ▸ mem_image_of_mem (v x) (mem_univ i))
    obtain rfl : c = i := (L.cellLabels_eq hL (L.cornerVertex_eq_iff.1 he)).1
    exact (L.cornerVertex_eq_iff.1 he).symm
  · refine ⟨(closedPatch H).partner x, (closedPatch H).partner_ne x, ?_⟩
    rcases x with ⟨x, a⟩ | b
    · refine image_congr fun c hc => ?_
      exact hkeep (.inl (x, a)) c (mem_erase.1 hc).1
    · exact b.elim
  · rcases x with ⟨x, a⟩ | b <;> [skip; exact b.elim]
    rcases y with ⟨y, b⟩ | b <;> [skip; exact b.elim]
    rcases z with ⟨z, c⟩ | c <;> [skip; exact c.elim]
    rcases hnext x a y b ty with e | e
    · exact absurd (congrArg Sum.inl e) hy
    rcases hnext x a z c tz with e' | e'
    · exact absurd (congrArg Sum.inl e') hz
    rw [e, e']

variable [Fintype σ]

/-- The subdivision realises the region of its tetrahedra. -/
theorem realises_closedPatch :
    (closedPatch (subdivision L)).Realises (fun x i => (subdivision L).cornerVertex (x, i))
      (univ.image (subdivision L).facet) fun b : Empty => b.elim := by
  have h := L.isNaming_closedPatch hL
  have heq : univ.image (subdivision L).facet =
      univ.image fun x => univ.image fun i => (subdivision L).cornerVertex (x, i) :=
    image_congr fun x _ => L.facet_eq x
  rw [heq]
  exact ⟨h.isRegion, h, fun s => by simp⟩

/-- The edges of the subdivision have connected links. -/
theorem edgesConnected_subdivision : EdgesConnected (univ.image (subdivision L).facet) := by
  intro u v huv p hp s hs s' hs' hus hvs hus' hvs'
  let H := subdivision L
  simp only [mem_image, mem_univ, true_and] at hs hs'
  obtain ⟨x, rfl⟩ := hs
  obtain ⟨y, rfl⟩ := hs'
  rw [L.facet_eq] at hus hvs hus' hvs'
  simp only [mem_image, mem_univ, true_and] at hus hvs hus' hvs'
  obtain ⟨i, rfl⟩ := hus
  obtain ⟨j, rfl⟩ := hvs
  obtain ⟨i', hi⟩ := hus'
  obtain ⟨j', hj⟩ := hvs'
  obtain rfl : i' = i := (L.cellLabels_eq hL (L.cornerVertex_eq_iff.1 hi)).1
  obtain rfl : j' = j := (L.cellLabels_eq hL (L.cornerVertex_eq_iff.1 hj)).1
  have hij : i' ≠ j' := fun e => huv (by rw [e])
  have he := L.endPair_eq_of_cornerClass hL hij (L.cornerVertex_eq_iff.1 hi).symm
    (L.cornerVertex_eq_iff.1 hj).symm
  have hmem : ∀ x k, H.cornerVertex (x, k) ∈ H.facet x := fun x k => by simp [facet]
  have step : ∀ a b, H.PairGlued a b → a.2 = (i', j') →
      H.cornerVertex (a.1, i') = H.cornerVertex (x, i') →
      H.cornerVertex (a.1, j') = H.cornerVertex (x, j') → b.2 = (i', j') ∧
      H.cornerVertex (b.1, i') = H.cornerVertex (x, i') ∧
      H.cornerVertex (b.1, j') = H.cornerVertex (x, j') ∧ (p (H.facet a.1) ↔ p (H.facet b.1)) := by
    rintro ⟨z, k, l⟩ b ⟨c, hck, hcl, rfl⟩ hkl hzi hzj
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkl
    have hcls : ∀ d, d ≠ c →
        H.cornerVertex ((H.partner (z, c)).1, d) = H.cornerVertex (z, d) := fun d hd =>
      L.cornerVertex_eq_iff.2 (H.endPair_map (Ne.symm hd) (Ne.symm hd))
    obtain ⟨d, hd⟩ : ∃ d : Fin 4, d ≠ c ∧ d ≠ k ∧ d ≠ l :=
      (by decide : ∀ c k l : Fin 4, ∃ d, d ≠ c ∧ d ≠ k ∧ d ≠ l) c k l
    have hsh : ∀ {a b}, a = H.facet z → b = H.facet (H.partner (z, c)).1 →
        SharesAround (H.cornerVertex (x, k)) (H.cornerVertex (x, l)) a b := by
      rintro a b rfl rfl
      exact ⟨H.cornerVertex (z, d),
        fun e => hd.2.1 ((L.cellLabels_eq hL (L.cornerVertex_eq_iff.1 (e.trans hzi.symm))).1),
        fun e => hd.2.2 ((L.cellLabels_eq hL (L.cornerVertex_eq_iff.1 (e.trans hzj.symm))).1),
        hmem _ d, hcls d hd.1 ▸ hmem _ d⟩
    refine ⟨rfl, (hcls k hck.symm).trans hzi, (hcls l hcl.symm).trans hzj, ?_⟩
    have m1 : H.cornerVertex (x, k) ∈ H.facet z := hzi ▸ hmem z k
    have m2 : H.cornerVertex (x, l) ∈ H.facet z := hzj ▸ hmem z l
    have m3 : H.cornerVertex (x, k) ∈ H.facet (H.partner (z, c)).1 :=
      hzi ▸ hcls k hck.symm ▸ hmem _ k
    have m4 : H.cornerVertex (x, l) ∈ H.facet (H.partner (z, c)).1 :=
      hzj ▸ hcls l hcl.symm ▸ hmem _ l
    obtain ⟨u, h1, h2, h3, h4⟩ := hsh rfl rfl
    exact ⟨hp _ (mem_image_of_mem _ (mem_univ _)) _ (mem_image_of_mem _ (mem_univ _)) m1 m2 m3 m4
        ⟨u, h1, h2, h3, h4⟩,
      hp _ (mem_image_of_mem _ (mem_univ _)) _ (mem_image_of_mem _ (mem_univ _)) m3 m4 m1 m2
        ⟨u, h1, h2, h4, h3⟩⟩
  let Q : (σ × Perm (Fin 4)) × Fin 4 × Fin 4 → Prop := fun a => a.2 = (i', j') ∧
    H.cornerVertex (a.1, i') = H.cornerVertex (x, i') ∧
    H.cornerVertex (a.1, j') = H.cornerVertex (x, j') ∧ p (H.facet a.1)
  have hQ : ∀ a b, H.PairGlued a b → Q a = Q b := by
    intro a b hab
    refine propext ⟨fun ⟨h1, h2, h3, h4⟩ => ?_, fun ⟨h1, h2, h3, h4⟩ => ?_⟩
    · obtain ⟨g1, g2, g3, g4⟩ := step a b hab h1 h2 h3
      exact ⟨g1, g2, g3, g4.1 h4⟩
    · obtain ⟨c, hc, hc', rfl⟩ := hab
      have hba : H.PairGlued ((H.partner (a.1, c)).1, H.vertexMap (a.1, c) a.2.1,
          H.vertexMap (a.1, c) a.2.2) a :=
        ⟨c, hc, hc', by
          have := congrArg Prod.fst (H.partner_partner (a.1, c))
          exact Prod.ext this rfl⟩
      obtain ⟨g1, g2, g3, g4⟩ := step _ a hba h1 h2 h3
      exact ⟨g1, g2, g3, g4.1 h4⟩
  intro hpx
  exact ((congrArg (Quot.lift Q hQ) he).mp ⟨rfl, rfl, rfl, hpx⟩).2.2.2

end TetrahedralGluing
