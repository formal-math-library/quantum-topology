import Canon.Lemmas.WFoam.Structure.Glue

/-!
# Products of trees and wheels span the algebra of arrow diagrams

Every diagram with `d` arrows is a combination of products of at most `d` connected classes.
This is clear when each strand carries at most one end. Otherwise the top end of a strand is
moved to a new strand; in a product one factor at most has a leg there, this factor goes to the
top modulo shorter products, and gluing the new strand back keeps it connected.

## Main results

* `WFoamB.StrandWords.products`: the span of the products of a bounded number of connected
  classes.
* `WFoamB.StrandWords.prod_sub_prod_mem_products`: modulo shorter products the order of the
  factors does not matter.
* `WFoamB.StrandWords.degreePart_le_products`: products of connected classes span each degree.
-/

namespace WFoamB

namespace StrandWords

variable {n : ℕ} {K : Type*} [Field K]

/-- A factor of a product: its numbers of legs on the strands, its degree and its value. -/
abbrev Factor (K : Type*) [Field K] (n : ℕ) : Type _ := (Fin n → ℕ) × ℕ × ArrowAlgebra K n

/-- The product of the values of a list of factors. -/
noncomputable def factorProd (l : List (Factor K n)) : ArrowAlgebra K n :=
  (l.map fun f => f.2.2).prod

theorem factorProd_nil : factorProd ([] : List (Factor K n)) = 1 := rfl

theorem factorProd_cons (f : Factor K n) (l : List (Factor K n)) :
    factorProd (f :: l) = f.2.2 * factorProd l := List.prod_cons

theorem factorProd_append (l l' : List (Factor K n)) :
    factorProd (l ++ l') = factorProd l * factorProd l' := by
  unfold factorProd
  rw [List.map_append, List.prod_append]

/-- The factors are connected, their legs on the strands of `R` sum to `μ`, their degrees
to `d`. -/
def IsFactors (R : Finset (Fin n)) (μ : Fin n → ℕ) (d : ℕ) (l : List (Factor K n)) : Prop :=
  (∀ f ∈ l, f.2.2 ∈ connected K R f.1 f.2.1) ∧ (∀ i ∈ R, (l.map fun f => f.1 i).sum = μ i) ∧
    (l.map fun f => f.2.1).sum = d

variable {R : Finset (Fin n)} {μ μ' : Fin n → ℕ} {d e r s : ℕ}

theorem IsFactors.perm {l l' : List (Factor K n)} (h : IsFactors R μ d l) (hp : l.Perm l') :
    IsFactors R μ d l' :=
  ⟨fun f hf => h.1 f (hp.mem_iff.2 hf),
    fun i hi => (hp.map _).sum_eq.symm.trans (h.2.1 i hi),
    (hp.map _).sum_eq.symm.trans h.2.2⟩

theorem IsFactors.append {l l' : List (Factor K n)} (h : IsFactors R μ d l)
    (h' : IsFactors R μ' e l') {ν : Fin n → ℕ} (hν : ∀ i ∈ R, μ i + μ' i = ν i) :
    IsFactors R ν (d + e) (l ++ l') :=
  ⟨fun f hf => (List.mem_append.1 hf).elim (h.1 f) (h'.1 f),
    fun i hi => by rw [List.map_append, List.sum_append, h.2.1 i hi, h'.2.1 i hi, hν i hi],
    by rw [List.map_append, List.sum_append, h.2.2, h'.2.2]⟩

variable (K) in
/-- The span of the products of at most `r` connected classes with `d` arrows in all and with
`μ i` legs in all on every strand `i` of `R`. -/
noncomputable def products (R : Finset (Fin n)) (μ : Fin n → ℕ) (d r : ℕ) :
    Submodule K (ArrowAlgebra K n) :=
  Submodule.span K {y | ∃ l : List (Factor K n),
    IsFactors R μ d l ∧ l.length ≤ r ∧ y = factorProd l}

theorem factorProd_mem_products {l : List (Factor K n)} (h : IsFactors R μ d l)
    (hl : l.length ≤ r) : factorProd l ∈ products K R μ d r :=
  Submodule.subset_span ⟨l, h, hl, rfl⟩

theorem products_mono (h : r ≤ s) : products K R μ d r ≤ products K R μ d s :=
  Submodule.span_mono fun _ ⟨l, hl, hr, e⟩ => ⟨l, hl, hr.trans h, e⟩

theorem products_congr (h : ∀ i ∈ R, μ i = μ' i) : products K R μ d r ≤ products K R μ' d r :=
  Submodule.span_mono fun _ ⟨l, hl, hr, e⟩ =>
    ⟨l, ⟨hl.1, fun i hi => (hl.2.1 i hi).trans (h i hi), hl.2.2⟩, hr, e⟩

theorem connected_le_products : connected K R μ d ≤ products K R μ d 1 := fun y hy => by
  simpa [factorProd_cons, factorProd_nil] using
    factorProd_mem_products (l := [(μ, d, y)]) (r := 1) ⟨by simpa using hy, by simp, by simp⟩
      le_rfl

theorem one_mem_products : (1 : ArrowAlgebra K n) ∈ products K R (fun _ => 0) 0 r :=
  factorProd_mem_products (l := []) ⟨by simp, by simp, rfl⟩ (Nat.zero_le r)

theorem mul_mem_products {y z : ArrowAlgebra K n} (hy : y ∈ products K R μ d r)
    (hz : z ∈ products K R μ' e s) {ν : Fin n → ℕ} (hν : ∀ i ∈ R, μ i + μ' i = ν i) :
    y * z ∈ products K R ν (d + e) (r + s) := by
  have h : products K R μ d r * products K R μ' e s ≤ products K R ν (d + e) (r + s) := by
    unfold products
    rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨l, hl, hr, rfl⟩, _, ⟨l', hl', hs, rfl⟩, rfl⟩
    exact ⟨l ++ l', hl.append hl' hν, by rw [List.length_append]; omega,
      (factorProd_append l l').symm⟩
  exact h (Submodule.mul_mem_mul hy hz)

variable [CharZero K]

/-- Modulo products with fewer factors the order of the factors does not matter. -/
theorem prod_sub_prod_mem_products {l l' : List (Factor K n)} (hp : l.Perm l')
    (h : IsFactors R μ d l) (hμ : ∀ i ∈ R, μ i ≤ 1) (hl : l.length ≤ r + 1) :
    factorProd l - factorProd l' ∈ products K R μ d r := by
  induction hp generalizing μ d r with
  | nil => simp
  | @cons f t t' hp ih =>
    rw [List.length_cons] at hl
    obtain _ | r := r
    · obtain rfl : t = [] := List.length_eq_zero_iff.1 (by omega)
      rw [List.nil_perm.1 hp, sub_self]
      exact Submodule.zero_mem _
    · have hsum : ∀ i ∈ R, f.1 i + (t.map fun g => g.1 i).sum = μ i := fun i hi => by
        simpa using h.2.1 i hi
      have ht : IsFactors R (fun i => (t.map fun g => g.1 i).sum) (t.map fun g => g.2.1).sum t :=
        ⟨fun g hg => h.1 g (List.mem_cons_of_mem _ hg), fun _ _ => rfl, rfl⟩
      have hd : f.2.1 + (t.map fun g => g.2.1).sum = d := by simpa using h.2.2
      have := mul_mem_products (connected_le_products (h.1 f (List.mem_cons_self ..)))
        (ih ht (fun i hi => by have := hμ i hi; have := hsum i hi; omega)
          (r := r) (by omega)) hsum
      rw [hd, mul_sub, ← factorProd_cons, ← factorProd_cons, add_comm 1 r] at this
      exact this
  | swap f g t =>
    have hsum : ∀ i ∈ R, g.1 i + (f.1 i + (t.map fun k => k.1 i).sum) = μ i := fun i hi => by
      simpa using h.2.1 i hi
    have hbr : g.2.2 * f.2.2 - f.2.2 * g.2.2 ∈
        connected K R (fun i => g.1 i + f.1 i) (g.2.1 + f.2.1) :=
      mul_sub_mul_mem_connected (fun i hi => ⟨rfl, by
          have := hμ i hi; have := hsum i hi; omega⟩)
        (h.1 g (List.mem_cons_self ..)) (h.1 f (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hl' : IsFactors R μ d
        (((fun i => g.1 i + f.1 i), g.2.1 + f.2.1, g.2.2 * f.2.2 - f.2.2 * g.2.2) :: t) := by
      refine ⟨?_, fun i hi => ?_, ?_⟩
      · simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨hbr, fun k hk => h.1 k (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk))⟩
      · simpa [add_assoc] using hsum i hi
      · simpa [add_assoc] using h.2.2
    have := factorProd_mem_products (r := r) hl' (by simp only [List.length_cons] at hl ⊢; omega)
    simpa [factorProd_cons, sub_mul, mul_assoc] using this
  | trans hp₁ hp₂ ih₁ ih₂ =>
    have := Submodule.add_mem _ (ih₁ h hμ hl) (ih₂ (h.perm hp₁) hμ (hp₁.length_eq ▸ hl))
    rwa [sub_add_sub_cancel] at this

/-! ### Gluing a product -/

omit [CharZero K] in
theorem exists_factors_placeHom (p : Fin n) {R : Finset (Fin (n + 1))} {R' : Finset (Fin n)}
    (hlast : Fin.last n ∈ R) (hR : ∀ i ∈ R', i.castSucc ∈ R) {m : List (Factor K (n + 1))}
    (hm : ∀ g ∈ m, g.2.2 ∈ connected K R g.1 g.2.1 ∧ g.1 (Fin.last n) = 0) :
    ∃ m' : List (Factor K n), m'.length = m.length ∧
      IsFactors R' (fun i => (m.map fun g => g.1 i.castSucc).sum) (m.map fun g => g.2.1).sum m' ∧
      ArrowAlgebra.placeHom K Fin.castSucc (Fin.castSucc_injective n) (factorProd m') =
        factorProd m := by
  induction m with
  | nil => exact ⟨[], rfl, ⟨by simp, fun _ _ => rfl, rfl⟩, map_one _⟩
  | cons g m ih =>
    obtain ⟨m', hlen, hfac, heq⟩ := ih fun k hk => hm k (List.mem_cons_of_mem _ hk)
    obtain ⟨hg, hg0⟩ := hm g (List.mem_cons_self ..)
    obtain ⟨z, hz, hzg⟩ := exists_placeHom_eq_of_mem_connected (R' := R')
      (μ' := fun i => g.1 i.castSucc) p hlast hg0 (fun i hi => ⟨hR i hi, rfl⟩) hg
    refine ⟨((fun i => g.1 i.castSucc), g.2.1, z) :: m', by simp [hlen], ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hz, hfac.1⟩
    · intro i hi
      simp [hfac.2.1 i hi]
    · simp [hfac.2.2]
    · rw [factorProd_cons, factorProd_cons, map_mul, hzg, heq]

/-- Gluing a strand with one leg in all sends products to products. -/
theorem reword_glue_mem_products {p : Fin n} {R : Finset (Fin (n + 1))} {R' : Finset (Fin n)}
    {μ : Fin (n + 1) → ℕ} {μ' : Fin n → ℕ} (hlast : Fin.last n ∈ R) (hl : μ (Fin.last n) = 1)
    (hμ : ∀ i ∈ R, μ i ≤ 1)
    (hR : ∀ i ∈ R', i ≠ p ∧ i.castSucc ∈ R ∧ μ i.castSucc = μ' i)
    {y : ArrowAlgebra K (n + 1)} (hy : y ∈ products K R μ d r) :
    ArrowAlgebra.reword K (glue p) (isRewiring_glue p) y ∈ products K R' μ' d r := by
  induction r generalizing y with
  | zero =>
    induction hy using Submodule.span_induction with
    | zero => simp
    | add y y' _ _ h h' => rw [map_add]; exact Submodule.add_mem _ h h'
    | smul c y _ h => rw [map_smul]; exact Submodule.smul_mem _ c h
    | mem y hy =>
      obtain ⟨l, hfac, hlen, rfl⟩ := hy
      obtain rfl : l = [] := List.length_eq_zero_iff.1 (by omega)
      exact absurd (hfac.2.1 _ hlast) (by simp [hl])
  | succ r ih =>
    induction hy using Submodule.span_induction with
    | zero => simp
    | add y y' _ _ h h' => rw [map_add]; exact Submodule.add_mem _ h h'
    | smul c y _ h => rw [map_smul]; exact Submodule.smul_mem _ c h
    | mem y hy =>
      obtain ⟨l, hfac, hlen, rfl⟩ := hy
      obtain ⟨f, hf, hf1⟩ : ∃ f ∈ l, 1 ≤ f.1 (Fin.last n) := by
        by_contra! h
        have h0 : (l.map fun f => f.1 (Fin.last n)).sum = 0 := List.sum_eq_zero_iff.2 fun x hx => by
          obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
          exact Nat.lt_one_iff.1 (h f hf)
        rw [hfac.2.1 _ hlast, hl] at h0
        omega
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hf
      have hp : (l₁ ++ f :: l₂).Perm ((l₁ ++ l₂) ++ [f]) := by
        rw [List.append_assoc]
        exact (List.perm_append_comm (l₁ := [f]) (l₂ := l₂)).append_left l₁
      have hdiff := products_mono (Nat.le_succ r)
        (ih (prod_sub_prod_mem_products hp hfac hμ hlen))
      have hfac' := hfac.perm hp
      have hsum : ∀ i ∈ R, ((l₁ ++ l₂).map fun g => g.1 i).sum + f.1 i = μ i := fun i hi => by
        have := hfac'.2.1 i hi
        rwa [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at this
      have hm : ∀ g ∈ l₁ ++ l₂, g.2.2 ∈ connected K R g.1 g.2.1 ∧ g.1 (Fin.last n) = 0 :=
        fun g hg => ⟨hfac'.1 g (List.mem_append_left _ hg), by
          have h1 := List.le_sum_of_mem
            (List.mem_map_of_mem (f := fun g : Factor K (n + 1) => g.1 (Fin.last n)) hg)
          have h2 := hsum _ hlast
          omega⟩
      obtain ⟨m', hlen', hm', heq⟩ :=
        exists_factors_placeHom (R' := R') p hlast (fun i hi => (hR i hi).2.1) hm
      have hflast : f.1 (Fin.last n) = 1 := by have := hsum _ hlast; omega
      have hglue := reword_glue_mem_connected (p := p) (R' := R')
        (μ' := fun i => f.1 i.castSucc) hlast hflast
        (fun i hi => ⟨(hR i hi).1, (hR i hi).2.1, rfl⟩)
        (hfac'.1 f (List.mem_append_right _ (List.mem_singleton_self f)))
      have hd : ((l₁ ++ l₂).map fun g => g.2.1).sum + f.2.1 = d := by
        have := hfac'.2.2
        rwa [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at this
      have hmem := factorProd_mem_products (R := R') (μ := μ') (r := r + 1)
        (hm'.append (l' := [((fun i => f.1 i.castSucc), f.2.1,
            ArrowAlgebra.reword K (glue p) (isRewiring_glue p) f.2.2)])
          ⟨by simpa using hglue, fun _ _ => rfl, rfl⟩
          (fun i hi => by simpa [(hR i hi).2.2] using hsum _ (hR i hi).2.1))
        (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
            rw [hlen', List.length_append]; omega)
      rw [List.map_singleton, List.sum_singleton, hd] at hmem
      have e : ArrowAlgebra.reword K (glue p) (isRewiring_glue p)
          (factorProd ((l₁ ++ l₂) ++ [f])) = factorProd (m' ++ [((fun i => f.1 i.castSucc), f.2.1,
            ArrowAlgebra.reword K (glue p) (isRewiring_glue p) f.2.2)]) := by
        rw [factorProd_append (l₁ ++ l₂), factorProd_append m', factorProd_cons, factorProd_cons,
          factorProd_nil, mul_one, factorProd_nil, mul_one, ← heq, reword_glue_placeHom_mul]
      rw [← e] at hmem
      have := Submodule.add_mem _ hdiff hmem
      rwa [← map_add, sub_add_cancel] at this

/-! ### Diagrams -/

omit [CharZero K] in
theorem wordClass_one : wordClass K (1 : Words n) = 1 := by
  have h : (1 : Words n) = fun i => FreeMonoid.ofList ((1 : StrandDiagram n).1 i) := rfl
  rw [h, wordClass_diagram]
  exact map_one (ArrowAlgebra.mk K n)

omit [CharZero K] in
theorem length_point (i r : Fin n) (x : Letter) :
    (toLists (point i x) r).length = if r = i then 1 else 0 := by
  unfold toLists point
  by_cases h : r = i
  · subst h
    rw [Pi.mulSingle_eq_same, if_pos rfl]
    rfl
  · rw [Pi.mulSingle_eq_of_ne h, if_neg h]
    rfl

omit [CharZero K] in
theorem mem_toLists_of_mem_letters {w : Words n} {x : Letter} (h : x ∈ letters w) :
    ∃ i, x ∈ toLists w i := by
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 h
  exact ⟨i, hi⟩

omit [CharZero K] in
theorem arrow_mem_connected (a : ℕ) (i j : Fin n) :
    wordClass K (point i (Sum.inl a) * point j (Sum.inr a)) ∈
      connected K R
        (fun r => (toLists (point i (Sum.inl a) * point j (Sum.inr a)) r).length) 1 := by
  have hl : ∀ r ∈ R, (({a} : Finset ℕ).val.map (fun _ : ℕ => i) + {j}).count r =
      (toLists (point i (Sum.inl a) * point j (Sum.inr a)) r).length := fun r _ => by
    change _ = ((toLists (point i (Sum.inl a)) r) ++ toLists (point j (Sum.inr a)) r).length
    rw [List.length_append, length_point, length_point, Finset.singleton_val,
      Multiset.map_singleton, Multiset.count_add, Multiset.count_singleton,
      Multiset.count_singleton]
  have h := cls_tree_mem_connected (fun _ => i) j (LieOn.gen (K := K) a) hl
    (List.Perm.refl ({a} : Finset ℕ).toList)
  rw [Finset.toList_singleton, tailProd_cons, tailProd_nil, mul_one, Finset.card_singleton,
    heads_gen] at h
  unfold tail head at h
  rwa [MonoidAlgebra.single_mul_single, mul_one, cls_single, one_smul] at h

omit [CharZero K] in
theorem wordClass_mem_products_of_length_le_one (w : Words n) (S : Finset ℕ)
    (hw : (letters w : Multiset Letter) = endsOf S) (h1 : ∀ i, (toLists w i).length ≤ 1) :
    wordClass K w ∈ products K R (fun i => (toLists w i).length) S.card S.card := by
  induction hk : S.card generalizing w S with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 hk
    have h0 : letters w = [] := by simpa [endsOf] using hw
    obtain rfl : w = 1 := funext fun i =>
      FreeMonoid.toList.injective (List.flatMap_eq_nil_iff.1 h0 i (List.mem_finRange i))
    rw [wordClass_one]
    exact one_mem_products
  | succ k ih =>
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
    have hmem : ∀ x : Letter, Sum.elim id id x = a → x ∈ letters w := fun x hx => by
      rw [← Multiset.mem_coe, hw, mem_endsOf, hx]
      exact ha
    have hsingle : ∀ x : Letter, x ∈ letters w → ∃ i, w i = FreeMonoid.of x := fun x hx => by
      obtain ⟨i, hi⟩ := mem_toLists_of_mem_letters hx
      refine ⟨i, FreeMonoid.toList.injective ?_⟩
      have := h1 i
      change toLists w i = [x]
      rcases hw' : toLists w i with _ | ⟨y, _ | ⟨z, t⟩⟩ <;> simp_all
    obtain ⟨i, hi⟩ := hsingle _ (hmem (Sum.inl a) rfl)
    obtain ⟨j, hj⟩ := hsingle _ (hmem (Sum.inr a) rfl)
    have hij : i ≠ j := by
      rintro rfl
      exact absurd (FreeMonoid.of_injective (hi.symm.trans hj)) Sum.inl_ne_inr
    set w' : Words n := fun r => if r = i ∨ r = j then 1 else w r with hw'
    set f := point i (Sum.inl a) * point j (Sum.inr a) with hfdef
    have hsplit : f * w' = w := funext fun r => by
      rw [Pi.mul_apply, hfdef, Pi.mul_apply]
      unfold point
      by_cases hri : r = i
      · subst hri
        simp [hw', Pi.mulSingle_eq_of_ne hij, hi]
      · by_cases hrj : r = j
        · subst hrj
          simp [hw', Pi.mulSingle_eq_of_ne hri, hj]
        · simp [hw', hri, hrj]
    have hf : (letters f : Multiset Letter) = endsOf {a} := by
      rw [Multiset.coe_eq_coe.2 (letters_mul_perm _ _), letters_point, letters_point]
      rfl
    have hw'S : (letters w' : Multiset Letter) = endsOf (S.erase a) := by
      have h := Multiset.coe_eq_coe.2 (letters_mul_perm f w')
      rw [hsplit, hw, ← Multiset.coe_add, hf] at h
      refine add_left_cancel (a := endsOf {a}) (h.symm.trans ?_)
      have e : S.val = ({a} : Multiset ℕ) + (S.erase a).val := by
        rw [Finset.erase_val, Multiset.singleton_add, Multiset.cons_erase ha]
      unfold endsOf
      rw [e, Multiset.map_add, Multiset.map_add, Finset.singleton_val]
      abel
    have hcard : (S.erase a).card = k := by rw [Finset.card_erase_of_mem ha]; omega
    have ih' := ih w' (S.erase a) hw'S (fun r => by
      unfold toLists
      rw [hw']
      by_cases hr : r = i ∨ r = j
      · simp [if_pos hr]
      · simp only [if_neg hr]; exact h1 r) hcard
    rw [← hsplit, wordClass_mul K (complete_of_letters_eq hf) (complete_of_letters_eq hw'S)
      (fun b hb hb' => by
        rw [← Multiset.mem_coe, hf, mem_endsOf, Finset.mem_singleton] at hb
        rw [← Multiset.mem_coe, hw'S, mem_endsOf] at hb'
        exact Finset.ne_of_mem_erase hb' hb), add_comm k 1]
    exact mul_mem_products (connected_le_products (arrow_mem_connected a i j)) ih'
      fun r _ => (List.length_append (as := toLists f r) (bs := toLists w' r)).symm

/-- The class of a tuple of words is a combination of products of connected classes, with the
legs on every strand carrying at most one end. -/
theorem wordClass_mem_products (w : Words n) (S : Finset ℕ)
    (hw : (letters w : Multiset Letter) = endsOf S) (R : Finset (Fin n))
    (hR : ∀ i ∈ R, (toLists w i).length ≤ 1) :
    wordClass K w ∈ products K R (fun i => (toLists w i).length) S.card S.card := by
  induction hk : (∑ i, ((toLists w i).length - 1)) using Nat.strong_induction_on
    generalizing n with
  | _ k ih =>
    by_cases hall : ∀ i, (toLists w i).length ≤ 1
    · exact wordClass_mem_products_of_length_le_one w S hw hall
    obtain ⟨p, hp⟩ := not_forall.1 hall
    have hne : toLists w p ≠ [] := fun e => hp (by simp [e])
    let w' : Words (n + 1) := Fin.lastCases (FreeMonoid.of ((toLists w p).getLast hne))
      fun i => if i = p then FreeMonoid.ofList (toLists w p).dropLast else w i
    have hcast : ∀ i, toLists w' i.castSucc =
        if i = p then (toLists w p).dropLast else toLists w i := fun i => by
      simp only [toLists, w', Fin.lastCases_castSucc]
      split_ifs <;> rfl
    have hlastw : toLists w' (Fin.last n) = [(toLists w p).getLast hne] := by
      simp only [toLists, w', Fin.lastCases_last]
      rfl
    have heq : rewordWords (glue p) w' = w := funext fun i => by
      apply FreeMonoid.toList.injective
      change (glue p i).flatMap (toLists w') = toLists w i
      unfold glue
      split_ifs with h
      · subst h
        simp [hcast, hlastw, List.dropLast_concat_getLast]
      · simp [hcast, h]
    have hw'S : (letters w' : Multiset Letter) = endsOf S := by
      rw [← hw, ← heq]
      exact (Multiset.coe_eq_coe.2 (letters_rewordWords (isRewiring_glue p) w')).symm
    have hlen : ∀ i, i ≠ p → (toLists w' i.castSucc).length = (toLists w i).length := fun i h => by
      rw [hcast, if_neg h]
    have hk' : ∑ i, ((toLists w' i).length - 1) < k := by
      rw [Fin.sum_univ_castSucc, hlastw, ← hk]
      simp only [List.length_singleton, Nat.sub_self, add_zero]
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨p, Finset.mem_univ p, ?_⟩
      · rw [hcast]
        split_ifs with h
        · subst h
          rw [List.length_dropLast]
          omega
        · exact le_rfl
      · rw [hcast, if_pos rfl, List.length_dropLast]
        omega
    set R₁ : Finset (Fin (n + 1)) := insert (Fin.last n) (R.map Fin.castSuccEmb) with hR₁
    have hpR : ∀ i ∈ R, i ≠ p := fun i hi e => hp (e ▸ hR i hi)
    have hR₁' : ∀ i ∈ R₁, (toLists w' i).length ≤ 1 := fun i hi => by
      rw [hR₁, Finset.mem_insert, Finset.mem_map] at hi
      rcases hi with rfl | ⟨j, hj, rfl⟩
      · simp [hlastw]
      · rw [Fin.coe_castSuccEmb, hlen j (hpR j hj)]
        exact hR j hj
    have h := reword_glue_mem_products (p := p) (R' := R)
      (μ' := fun i => (toLists w i).length) (Finset.mem_insert_self _ _)
      (by simp [hlastw]) hR₁'
      (fun i hi => ⟨hpR i hi, Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hi),
        hlen i (hpR i hi)⟩)
      (ih _ hk' w' hw'S R₁ hR₁' rfl)
    rwa [reword_wordClass, heq] at h

theorem letters_diagram (D : StrandDiagram n) :
    (letters fun i => FreeMonoid.ofList (D.1 i) : Multiset Letter) =
      endsOf (Finset.range D.degree) := by
  have h : (endsOf (Finset.range D.degree)).Nodup :=
    Multiset.nodup_add.2 ⟨(Finset.range D.degree).nodup.map Sum.inl_injective,
      (Finset.range D.degree).nodup.map Sum.inr_injective, by simp [Multiset.disjoint_left]⟩
  refine (Multiset.Nodup.ext (Multiset.coe_nodup.2 D.2.nodup) h).2 fun x => ?_
  rw [Multiset.mem_coe, mem_endsOf, Finset.mem_range]
  exact D.2.mem_ends x

variable (K) in
/-- Products of at most `d` connected classes span the diagrams with `d` arrows. -/
theorem degreePart_le_products (d : ℕ) :
    ArrowAlgebra.degreePart K n d ≤ products K (∅ : Finset (Fin n)) 0 d d := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨D, rfl, rfl⟩
  have h := wordClass_mem_products (K := K) _ _ (letters_diagram D) ∅ (by simp)
  rw [wordClass_diagram, Finset.card_range] at h
  exact products_congr (fun i hi => absurd hi (Finset.notMem_empty i)) h

end StrandWords

end WFoamB
