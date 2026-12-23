/-
The cap product on vertex lists and the value of a cross product on a shuffle product.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Product.Shuffle
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Fin

/-!
# The value of a cross product of cocycles on a shuffle product

For a function `α` on lists of vertices, `capList p α` takes a list of pairs to the value of `α`
on the first coordinates of its first `p + 1` entries times the list of the second coordinates of
the rest, from the entry `p` on.  Applied to the shuffle product with a fixed list it gives a
natural map of chains of lists, which is homotopic to a multiple of the identity by coning at the
first vertices.  This computes the cross product of two classes on the shuffle product of two
cycles.

A function of degree `p` on the lists in `Fin (m + 1)` is a cocycle on a cycle,
`IsListCocycle`, when it is killed by the coboundary and by restriction along the alternating
sum of the faces: this is what the values of a cocycle on the simplices of a cycle, summed with
their coefficients, satisfy.

## Main results

* `listBoundary_capList`: the Leibniz rule;
* `linearCombination_cap_shuffle`: the value on a shuffle product.
-/

noncomputable section

namespace StableMappingClass.Moduli.VertexList

open Finsupp

variable {R : Type*} [CommRing R] {A B A' B' : Type*}

variable (R) in
/-- The front value times the back list. -/
def capList : ℕ → (List A → R) → List (A × B) → (List B →₀ R)
  | _, _, [] => 0
  | 0, α, x :: l => single ((x :: l).map Prod.snd) (α [x.1])
  | p + 1, α, x :: l => capList p (fun t => α (x.1 :: t)) l

variable (R) in
/-- The cap product, linear in the chain. -/
def capChain (p : ℕ) (α : List A → R) : (List (A × B) →₀ ℤ) →ₗ[ℤ] (List B →₀ R) :=
  linearCombination ℤ (capList R p α)

variable (R) in
/-- The coboundary of a function on lists. -/
def listCoboundary (α : List A → R) (t : List A) : R :=
  linearCombination R α (boundaryOfList R t)

/-- The cap product of one list. -/
theorem capChain_single (p : ℕ) (α : List A → R) (l : List (A × B)) (r : ℤ) :
    capChain R p α (single l r) = r • capList R p α l :=
  linearCombination_single ℤ r l

/-- The cap product with a list which is too short vanishes. -/
theorem capList_of_length_le {p : ℕ} {α : List A → R} {l : List (A × B)} (h : l.length ≤ p) :
    capList R p α l = 0 := by
  induction p generalizing α l with
  | zero => rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h), capList]
  | succ p ih =>
    cases l with
    | nil => rw [capList]
    | cons x l => rw [capList, ih (by simpa using h)]

/-- The cap product with a list which is long enough. -/
theorem capList_of_lt {p : ℕ} {α : List A → R} {l : List (A × B)} (h : p < l.length) :
    capList R p α l =
      single ((l.drop p).map Prod.snd) (α ((l.take (p + 1)).map Prod.fst)) := by
  induction p generalizing α l with
  | zero =>
    cases l with
    | nil => simp at h
    | cons x l => simp [capList]
  | succ p ih =>
    cases l with
    | nil => simp at h
    | cons x l =>
      rw [capList, ih (by simpa using h), List.drop_succ_cons, List.take_succ_cons, List.map_cons]

/-- The cap product is additive and homogeneous in the function. -/
theorem capList_sum {ι : Type*} (s : Finset ι) (c : ι → R) (α : ι → List A → R) (p : ℕ)
    (l : List (A × B)) :
    capList R p (fun t => ∑ i ∈ s, c i • α i t) l = ∑ i ∈ s, c i • capList R p (α i) l := by
  rcases Nat.lt_or_ge p l.length with h | h
  · simp only [capList_of_lt h, smul_single, single_finsetSum, smul_eq_mul]
  · simp only [capList_of_length_le h, smul_zero, Finset.sum_const_zero]

/-- Naturality of the cap product in the two factors. -/
theorem capList_map (f : A' → A) (g : B' → B) (p : ℕ) (α : List A → R) (l : List (A' × B')) :
    capList R p α (l.map (Prod.map f g)) =
      mapList R g (capList R p (fun t => α (t.map f)) l) := by
  induction p generalizing α l with
  | zero =>
    cases l with
    | nil => simp [capList]
    | cons x l => simp [capList, mapList_single, List.map_map, Function.comp_def]
  | succ p ih =>
    cases l with
    | nil => simp [capList]
    | cons x l => rw [List.map_cons, capList, capList, ih]; rfl

/-- Naturality of the cap product of chains. -/
theorem capChain_mapList (f : A' → A) (g : B' → B) (p : ℕ) (α : List A → R)
    (x : List (A' × B') →₀ ℤ) :
    capChain R p α (mapList ℤ (Prod.map f g) x) =
      mapList R g (capChain R p (fun t => α (t.map f)) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single l r => rw [mapList_single, capChain_single, capChain_single, capList_map, map_zsmul]

/-- The boundary of the image of a list, with coefficients in a ring. -/
theorem linearCombination_single_map_boundary (f : A → B) (l : List A) :
    linearCombination ℤ (fun t : List A => single (t.map f) (1 : R)) (boundaryOfList ℤ l) =
      boundaryOfList R (l.map f) := by
  induction l with
  | nil => simp [boundaryOfList]
  | cons a l ih =>
    have h : ∀ z : List A →₀ ℤ,
        linearCombination ℤ (fun t : List A => single (t.map f) (1 : R)) (consChain ℤ a z) =
          consChain R (f a)
            (linearCombination ℤ (fun t : List A => single (t.map f) (1 : R)) z) := fun z => by
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | single t r =>
        rw [consChain_single, linearCombination_single, linearCombination_single, map_zsmul,
          consChain_single, List.map_cons]
    rw [boundaryOfList, List.map_cons, boundaryOfList, map_sub, linearCombination_single,
      one_smul, h, ih]

/-- **The Leibniz rule for the cap product.** -/
theorem listBoundary_capList (p : ℕ) (α : List A → R) (l : List (A × B))
    (hl : p + 2 ≤ l.length) :
    listBoundary R (capList R p α l) = (-1 : R) ^ p •
      (capChain R p α (boundaryOfList ℤ l) - capList R (p + 1) (listCoboundary R α) l) := by
  induction p generalizing α l with
  | zero =>
    match l, hl with
    | x :: y :: l, _ =>
      have h : ∀ z : List (A × B) →₀ ℤ, capChain R 0 α (consChain ℤ x z) =
          α [x.1] • consChain R x.2
            (linearCombination ℤ (fun t : List (A × B) => single (t.map Prod.snd) (1 : R)) z) :=
        fun z => by
        induction z using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb => simp only [map_add, smul_add, ha, hb]
        | single t r =>
          rw [consChain_single, capChain_single, linearCombination_single, map_zsmul,
            consChain_single, capList, List.map_cons, smul_comm, smul_single_one]
      have hδ : listCoboundary R α [x.1, y.1] = α [y.1] - α [x.1] := by
        simp [listCoboundary, boundaryOfList, consChain_single]
      rw [capList, listBoundary_single, pow_zero, one_smul, boundaryOfList, map_sub,
        capChain_single, one_smul, h, linearCombination_single_map_boundary, capList, capList,
        capList, hδ, List.map_cons, boundaryOfList, smul_sub, smul_single_one, single_sub]
      simp only [List.map_cons]
      abel
  | succ p ih =>
    match l, hl with
    | x :: l, hl =>
      have hlen : p + 2 ≤ l.length := by simpa using hl
      have h : ∀ z : List (A × B) →₀ ℤ, capChain R (p + 1) α (consChain ℤ x z) =
          capChain R p (fun t => α (x.1 :: t)) z := fun z => by
        induction z using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | single t r => rw [consChain_single, capChain_single, capChain_single, capList]
      have hδ : (fun t => listCoboundary R α (x.1 :: t)) =
          fun t => α t - listCoboundary R (fun t => α (x.1 :: t)) t := by
        funext t
        rw [listCoboundary, boundaryOfList, map_sub, linearCombination_single, one_smul]
        congr 1
        rw [consChain, lmapDomain_apply, linearCombination_mapDomain]
        rfl
      have hsub : capList R (p + 1)
            (fun t => α t - listCoboundary R (fun t => α (x.1 :: t)) t) l =
          capList R (p + 1) α l -
            capList R (p + 1) (listCoboundary R fun t => α (x.1 :: t)) l := by
        rw [capList_of_lt (show p + 1 < l.length by omega),
          capList_of_lt (show p + 1 < l.length by omega),
          capList_of_lt (show p + 1 < l.length by omega), single_sub]
      rw [capList, ih _ l hlen, boundaryOfList, map_sub, capChain_single, one_smul, h,
        capList, hδ, hsub, pow_succ, mul_neg, mul_one, neg_smul, smul_sub, smul_sub, smul_sub,
        smul_sub]
      abel

/-! ### The homotopy -/

variable (R) in
/-- The homotopy by coning at the first vertex, on lists of the given length. -/
def coneHomotopy (F : (List B →₀ R) →ₗ[R] (List B →₀ R)) (s : R) :
    ℕ → List B → (List B →₀ R)
  | 0, _ => 0
  | _ + 1, [] => 0
  | k + 1, b :: b' => consChain R b (F (single (b :: b') 1) -
      s • linearCombination R (coneHomotopy F s k) (boundaryOfList R (b :: b')))

/-- The lists in the boundary of a list are one shorter. -/
theorem length_of_mem_support_boundaryOfList {l t : List B}
    (ht : t ∈ (boundaryOfList R l).support) : t.length + 1 = l.length := by
  classical
  rw [boundaryOfList_eq_sum] at ht
  obtain ⟨i, hi, hti⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum ht)
  obtain rfl := Finset.mem_singleton.1 (support_single_subset (support_smul hti))
  rw [List.length_eraseIdx_add_one (Finset.mem_range.1 hi)]

/-- **The homotopy formula.**  An endomorphism commuting with the boundary up to the scalar `s`
and killing the empty list is null-homotopic by coning. -/
theorem listBoundary_coneHomotopy (F : (List B →₀ R) →ₗ[R] (List B →₀ R)) (s : R)
    (hnil : F (single [] 1) = 0)
    (hF : ∀ l, l ≠ [] → listBoundary R (F (single l 1)) = s • F (boundaryOfList R l)) (k : ℕ)
    (l : List B) (hl : l.length = k) :
    listBoundary R (coneHomotopy R F s k l) =
      F (single l 1) - s • linearCombination R (coneHomotopy R F s (k - 1))
        (boundaryOfList R l) := by
  induction k generalizing l with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero hl]
    simp [coneHomotopy, boundaryOfList, hnil]
  | succ k ih =>
    match l, hl with
    | b :: b', hl =>
      have hface : linearCombination R (fun t => listBoundary R (coneHomotopy R F s k t))
          (boundaryOfList R (b :: b')) = F (boundaryOfList R (b :: b')) := by
        rw [linearCombination_apply]
        have e : ∀ t ∈ (boundaryOfList R (b :: b')).support,
            listBoundary R (coneHomotopy R F s k t) = F (single t 1) -
              s • linearCombination R (coneHomotopy R F s (k - 1)) (boundaryOfList R t) :=
          fun t ht => ih t (by have := length_of_mem_support_boundaryOfList ht; omega)
        rw [Finsupp.sum, Finset.sum_congr rfl fun t ht => by rw [e t ht]]
        have h2 : ∑ t ∈ (boundaryOfList R (b :: b')).support,
            boundaryOfList R (b :: b') t • boundaryOfList R t = 0 := by
          have := listBoundary_listBoundary (R := R) (single (b :: b') 1)
          rw [listBoundary_single, one_smul] at this
          exact this
        simp only [smul_sub, Finset.sum_sub_distrib, smul_comm _ s, ← Finset.smul_sum,
          ← map_smul, ← map_sum, h2, map_zero, smul_zero, sub_zero, smul_single_one]
        exact congrArg F (Finsupp.sum_single _)
      have hbd : listBoundary R (F (single (b :: b') 1) -
          s • linearCombination R (coneHomotopy R F s k) (boundaryOfList R (b :: b'))) = 0 := by
        rw [map_sub, map_smul, hF _ (List.cons_ne_nil b b'), apply_linearCombination,
          Function.comp_def, hface, sub_self]
      rw [coneHomotopy, listBoundary_consChain, hbd, map_zero, sub_zero, Nat.add_sub_cancel]

/-- The homotopy is natural. -/
theorem coneHomotopy_map (f : B' → B) {F : (List B →₀ R) →ₗ[R] (List B →₀ R)}
    {F' : (List B' →₀ R) →ₗ[R] (List B' →₀ R)}
    (hFF' : ∀ x, F (mapList R f x) = mapList R f (F' x)) (s : R) (k : ℕ) (l : List B') :
    coneHomotopy R F s k (l.map f) = mapList R f (coneHomotopy R F' s k l) := by
  induction k generalizing l with
  | zero => simp [coneHomotopy]
  | succ k ih =>
    match l with
    | [] => simp [coneHomotopy]
    | b :: b' =>
      have h : ∀ x : List B' →₀ R, linearCombination R (coneHomotopy R F s k) (mapList R f x) =
          mapList R f (linearCombination R (coneHomotopy R F' s k) x) := fun x => by
        induction x using Finsupp.induction_linear with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | single t r =>
          rw [mapList_single, linearCombination_single, linearCombination_single, map_smul, ih]
      have h1 : boundaryOfList R (f b :: b'.map f) =
          mapList R f (boundaryOfList R (b :: b')) := by
        have := listBoundary_mapList (R := R) f (single (b :: b') 1)
        rwa [mapList_single, listBoundary_single, listBoundary_single, one_smul, one_smul] at this
      rw [List.map_cons, coneHomotopy, coneHomotopy, mapList_consChain]
      congr 1
      rw [map_sub, map_smul, ← hFF', mapList_single, List.map_cons, h1, h]

/-! ### Cocycles on cycles -/

variable (R) in
/-- A function of degree `p` on the lists in `Fin (m + 1)` which is a cocycle on a cycle. -/
structure IsListCocycle (p m : ℕ) (α : List (Fin (m + 1)) → R) : Prop where
  /-- Its coboundary vanishes. -/
  coboundary_eq_zero : ∀ t, listCoboundary R α t = 0
  /-- It is killed by the alternating sum of the faces. -/
  face_eq_zero : ∀ t : List (Fin m),
    ∑ i : Fin (m + 1), (-1 : R) ^ (i : ℕ) * α (t.map i.succAbove) = 0

/-- Omitting a vertex of the list of all vertices gives the face. -/
theorem finRange_eraseIdx (m : ℕ) (i : Fin (m + 1)) :
    (List.finRange (m + 1)).eraseIdx i = (List.finRange m).map i.succAbove := by
  refine List.ext_getElem (by simp [List.length_eraseIdx]) fun j h₁ h₂ => ?_
  rw [List.getElem_eraseIdx]
  have hj : j < m := by simpa using h₂
  ext
  split_ifs with hji
  · rw [List.getElem_map, List.getElem_finRange, List.getElem_finRange,
      Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using hji)]
    simp
  · rw [List.getElem_map, List.getElem_finRange, List.getElem_finRange,
      Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using not_lt.1 hji)]
    simp

/-- The boundary of the list of all vertices is the alternating sum of the faces. -/
theorem boundaryOfList_finRange (m : ℕ) :
    boundaryOfList R (List.finRange (m + 1)) =
      ∑ i : Fin (m + 1), (-1 : R) ^ (i : ℕ) • single ((List.finRange m).map i.succAbove) 1 := by
  rw [boundaryOfList_eq_sum, List.length_finRange, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [finRange_eraseIdx]

/-- The lists in a shuffle product have the length of the sum less one. -/
theorem length_of_mem_support_shuffle {a : List A} {b : List B} {t : List (A × B)}
    (ht : t ∈ (shuffle a b).support) : t.length + 1 = a.length + b.length := by
  classical
  suffices h : ∀ n, ∀ (a : List A) (b : List B), a.length + b.length = n →
      ∀ t ∈ (shuffle a b).support, t.length + 1 = a.length + b.length from h _ a b rfl t ht
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hab t ht
    match a, b with
    | [], b => simp at ht
    | x :: a', [] => simp at ht
    | x :: a', y :: b' =>
      rw [shuffle, consChain, lmapDomain_apply] at ht
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (mapDomain_support ht)
      simp only [List.length_cons] at hab ⊢
      rcases Finset.mem_union.1 (support_add hu) with h | h
      · rcases Finset.mem_union.1 (support_add h) with h | h
        · rcases a' with _ | _ <;> rcases b' with _ | _ <;> simp [pointTerm] at h ⊢
          simp [h]
        · have := ih (a'.length + (y :: b').length) (by simp; omega) a' (y :: b') rfl u h
          simp at this
          omega
      · have := ih ((x :: a').length + b'.length) (by simp; omega) (x :: a') b' rfl u
          (support_smul h)
        simp at this
        omega

variable (R) in
/-- The natural map: cap the shuffle product with the list of all vertices. -/
def capShuffle (p m : ℕ) (α : List (Fin (m + 1)) → R) :
    (List B →₀ R) →ₗ[R] (List B →₀ R) :=
  linearCombination R fun b => capChain R p α (shuffle (List.finRange (m + 1)) b)

/-- The natural map of one list. -/
theorem capShuffle_single (p m : ℕ) (α : List (Fin (m + 1)) → R) (b : List B) :
    capShuffle R p m α (single b 1) = capChain R p α (shuffle (List.finRange (m + 1)) b) := by
  rw [capShuffle, linearCombination_single, one_smul]

/-- It is natural. -/
theorem capShuffle_mapList (p m : ℕ) (α : List (Fin (m + 1)) → R) (f : B' → B)
    (x : List B' →₀ R) :
    capShuffle R p m α (mapList R f x) = mapList R f (capShuffle R p m α x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single b r =>
    rw [← smul_single_one, map_smul, map_smul, map_smul, map_smul, mapList_single,
      capShuffle_single, capShuffle_single]
    congr 1
    have h := capChain_mapList (id : Fin (m + 1) → Fin (m + 1)) f p α
      (shuffle (List.finRange (m + 1)) b)
    rw [mapList_shuffle, List.map_id] at h
    simpa using h

/-- Its value at the empty list. -/
theorem capShuffle_nil (p m : ℕ) (α : List (Fin (m + 1)) → R) :
    capShuffle R p m α (single ([] : List B) 1) = 0 := by
  rw [capShuffle_single, shuffle_nil_right, map_zero]

/-- It commutes with the boundary up to a sign. -/
theorem listBoundary_capShuffle {p m : ℕ} {α : List (Fin (m + 1)) → R}
    (hα : IsListCocycle R p m α) {b : List B} (hlen : p + 2 ≤ m + b.length) :
    listBoundary R (capShuffle R p m α (single b 1)) =
      (-1 : R) ^ (p + m) • capShuffle R p m α (boundaryOfList R b) := by
  classical
  have h0 : ∀ t : List (Fin (m + 1) × B),
      capList R (p + 1) (listCoboundary R α) t = 0 := fun t => by
    rcases Nat.lt_or_ge (p + 1) t.length with h | h
    · rw [capList_of_lt h, hα.coboundary_eq_zero, single_zero]
    · exact capList_of_length_le h
  have h1 : listBoundary R (capShuffle R p m α (single b 1)) = (-1 : R) ^ p •
      capChain R p α (listBoundary ℤ (shuffle (List.finRange (m + 1)) b)) := by
    rw [capShuffle_single, capChain, linearCombination_apply, Finsupp.sum, map_sum]
    have e : ∀ t ∈ (shuffle (List.finRange (m + 1)) b).support,
        listBoundary R (capList R p α t) = (-1 : R) ^ p • capChain R p α (boundaryOfList ℤ t) :=
      fun t ht => by
      have := length_of_mem_support_shuffle ht
      rw [List.length_finRange] at this
      rw [listBoundary_capList p α t (by omega), h0, sub_zero]
    rw [Finset.sum_congr rfl fun t ht => by rw [map_zsmul, e t ht, smul_comm], ← Finset.smul_sum,
      ← capChain, listBoundary, linearCombination_apply, Finsupp.sum, map_sum]
    simp only [map_zsmul]
  have hface : capChain R p α (linearCombination ℤ (fun l => shuffle l b)
      (boundaryOfList ℤ (List.finRange (m + 1)))) = 0 := by
    rw [boundaryOfList_finRange, map_sum, map_sum]
    simp only [map_zsmul, linearCombination_single, one_smul]
    have e : ∀ i : Fin (m + 1), capChain R p α (shuffle ((List.finRange m).map i.succAbove) b) =
        capChain R p (fun t => α (t.map i.succAbove)) (shuffle (List.finRange m) b) := fun i => by
      have h := capChain_mapList i.succAbove (id : B → B) p α (shuffle (List.finRange m) b)
      rw [mapList_shuffle, List.map_id] at h
      rw [h]
      generalize capChain R p (fun t => α (t.map i.succAbove)) (shuffle (List.finRange m) b) = y
      simp [mapList, List.map_id_fun]
    simp only [e]
    simp only [capChain, linearCombination_apply, Finsupp.sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    simp only [smul_comm ((-1 : ℤ) ^ (_ : ℕ)), ← Finset.smul_sum]
    have h2 := (capList_sum Finset.univ (fun i : Fin (m + 1) => (-1 : R) ^ (i : ℕ))
      (fun i u => α (u.map i.succAbove)) p t).symm
    have h3 : (fun u : List (Fin m) => ∑ i : Fin (m + 1),
        (-1 : R) ^ (i : ℕ) • α (u.map i.succAbove)) = fun _ => 0 := funext fun u => by
      simpa only [smul_eq_mul] using hα.face_eq_zero u
    rw [h3] at h2
    have h4 : capList R p (fun _ : List (Fin m) => (0 : R)) t = 0 := by
      rcases Nat.lt_or_ge p t.length with h | h
      · rw [capList_of_lt h, single_zero]
      · exact capList_of_length_le h
    rw [show ∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) • capList R p (fun u => α (u.map i.succAbove)) t
        = 0 from (Finset.sum_congr rfl fun i _ => by
          rw [← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]).trans
          (h2.trans h4), smul_zero]
  have hpoint : capChain R p α (pointTerm (List.finRange (m + 1)) b) = 0 := by
    rcases List.finRange (m + 1) with _ | ⟨u, _ | ⟨v, a⟩⟩ <;> rcases b with _ | ⟨y, _ | ⟨w, b⟩⟩ <;>
      simp [pointTerm, capChain_single, capList_of_length_le]
  rw [h1, listBoundary_shuffle, map_add, map_add, hface, hpoint, zero_add, zero_add, map_zsmul,
    List.length_finRange, ← Int.cast_smul_eq_zsmul R, smul_smul, capShuffle]
  congr 1
  · push_cast
    rw [← pow_add, show p + (m + 1 + 1) = p + m + 2 from rfl, pow_add, neg_one_sq, mul_one]
  · rw [boundaryOfList_eq_sum, boundaryOfList_eq_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_zsmul, map_smul, linearCombination_single, linearCombination_single,
      one_smul, one_smul, ← Int.cast_smul_eq_zsmul R]
    simp

/-- The value of a list cocycle on a homotopy vanishes. -/
theorem linearCombination_eq_zero_of_homotopy {q n : ℕ} {β : List (Fin (n + 1)) → R}
    (hβ : IsListCocycle R q n β)
    (F : ∀ k, (List (Fin k) →₀ R) →ₗ[R] (List (Fin k) →₀ R)) (s : R)
    (hnil : F (n + 1) (single [] 1) = 0)
    (hF : ∀ l, l ≠ [] → listBoundary R (F (n + 1) (single l 1)) =
      s • F (n + 1) (boundaryOfList R l))
    (hnat : ∀ (f : Fin n → Fin (n + 1)) x,
      F (n + 1) (mapList R f x) = mapList R f (F n x)) :
    linearCombination R β (F (n + 1) (single (List.finRange (n + 1)) 1)) = 0 := by
  have h := listBoundary_coneHomotopy (F (n + 1)) s hnil hF (n + 1) _ List.length_finRange
  rw [eq_sub_iff_add_eq] at h
  rw [← h, map_add, map_smul, Nat.add_sub_cancel]
  have h1 : ∀ x, linearCombination R β (listBoundary R x) = 0 := fun x => by
    rw [listBoundary, apply_linearCombination]
    have : linearCombination R β ∘ boundaryOfList R = fun _ => 0 := funext hβ.coboundary_eq_zero
    rw [this]
    simp [linearCombination_apply]
  rw [h1, zero_add]
  have h2 : linearCombination R β (linearCombination R (coneHomotopy R (F (n + 1)) s n)
      (boundaryOfList R (List.finRange (n + 1)))) = 0 := by
    rw [boundaryOfList_finRange, map_sum, map_sum]
    simp only [map_smul, linearCombination_single, one_smul]
    simp only [coneHomotopy_map _ (hnat _), mapList, lmapDomain_apply, linearCombination_mapDomain]
    simp only [linearCombination_apply, Finsupp.sum, Function.comp_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    simp only [mul_left_comm _ ((coneHomotopy R (F n) s n (List.finRange n)) t), ← Finset.mul_sum]
    rw [hβ.face_eq_zero t, mul_zero]
  rw [h2, smul_zero]

variable (R) in
/-- The projection which forgets the empty list. -/
def eraseNil : (List B →₀ R) →ₗ[R] (List B →₀ R) :=
  linearCombination R fun l => if l.isEmpty then 0 else single l 1

/-- It kills the empty list. -/
theorem eraseNil_nil : eraseNil R (single ([] : List B) 1) = 0 := by
  simp [eraseNil]

/-- It fixes the other lists. -/
theorem eraseNil_single {l : List B} (hl : l ≠ []) : eraseNil R (single l 1) = single l 1 := by
  simp [eraseNil, List.isEmpty_iff, hl]

/-- It is natural. -/
theorem eraseNil_mapList (f : B' → B) (x : List B' →₀ R) :
    eraseNil R (mapList R f x) = mapList R f (eraseNil R x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single l r => cases l <;> simp [eraseNil, mapList_single]

/-- **The cross product on a shuffle product.**  For list cocycles of degrees `p ≤ m` and `q`, the
value of the cross product on the shuffle product of the lists of all vertices is the product of
the values if `p = m`, and zero otherwise. -/
theorem linearCombination_cap_shuffle {p m q n : ℕ} (hp : p ≤ m)
    {α : List (Fin (m + 1)) → R} (hα : IsListCocycle R p m α)
    {β : List (Fin (n + 1)) → R} (hβ : IsListCocycle R q n β) :
    linearCombination R β (capChain R p α (shuffle (List.finRange (m + 1))
        (List.finRange (n + 1)))) =
      if p = m then α (List.finRange (m + 1)) * β (List.finRange (n + 1)) else 0 := by
  split_ifs with hpm
  · subst hpm
    set c := α (List.finRange (p + 1))
    have hpoint : ∀ {D : Type} (y : D),
        capShuffle R p p α (single [y] 1) = single [y] c := fun y => by
      rw [capShuffle_single]
      have hne : List.finRange (p + 1) = 0 :: (List.finRange p).map Fin.succ := List.finRange_succ
      rw [hne, shuffle_singleton_right, capChain_single, one_smul, capList_of_lt (by simp), ← hne]
      congr 1
      · rw [← List.map_drop, List.map_map, show (Prod.snd ∘ fun x : Fin (p + 1) => (x, y)) =
          fun _ => y from rfl, List.map_const']
        simp
      · rw [← List.map_take, List.map_map, show (Prod.fst ∘ fun x : Fin (p + 1) => (x, y)) = id
          from rfl, List.map_id, List.take_of_length_le (by simp)]
    -- the multiple of the identity, killing the empty list
    have h := linearCombination_eq_zero_of_homotopy hβ
      (fun k => capShuffle R p p α - c • eraseNil R) 1 ?_ ?_ ?_
    · rw [LinearMap.sub_apply, LinearMap.smul_apply, eraseNil_single (by simp), map_sub, map_smul,
        capShuffle_single, linearCombination_single, one_smul, smul_eq_mul, sub_eq_zero] at h
      exact h
    · rw [LinearMap.sub_apply, LinearMap.smul_apply, eraseNil_nil, capShuffle_nil, smul_zero,
        sub_zero]
    · intro l hl
      rcases l with _ | ⟨y, _ | ⟨y', l⟩⟩
      · exact absurd rfl hl
      · simp [hpoint, boundaryOfList, capShuffle_nil, eraseNil_nil, eraseNil_single]
      · simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, one_smul,
          eraseNil_single (List.cons_ne_nil _ _), listBoundary_single]
        rw [listBoundary_capShuffle hα (by simp), ← two_mul, pow_mul, neg_one_sq, one_pow,
          one_smul]
        congr 2
        rw [boundaryOfList_eq_sum, map_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [map_smul, eraseNil_single]
        have := Finset.mem_range.1 hi
        intro h0
        have h1 := congrArg List.length h0
        rw [List.length_eraseIdx_of_lt this] at h1
        simp at h1
    · intro f x
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul,
        capShuffle_mapList, eraseNil_mapList]
  · have h := linearCombination_eq_zero_of_homotopy hβ (fun k => capShuffle R p m α)
      ((-1 : R) ^ (p + m)) (capShuffle_nil p m α)
      (fun l hl => listBoundary_capShuffle hα (by
        have := List.length_pos_iff.2 hl
        omega))
      (fun f x => capShuffle_mapList p m α f x)
    rwa [capShuffle_single] at h

end StableMappingClass.Moduli.VertexList
