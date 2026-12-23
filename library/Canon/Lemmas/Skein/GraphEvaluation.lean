/-
The evaluation of the relative graphs at the trivial representation, used by the tests of the
relative skein algebra `A_n(X, x₀)`: a state sum over the colourings of the edges by `n` colours,
with the sign of the permutation read at every inner vertex.  It is multiplicative for stacking
and satisfies the two skein relations, so it is an algebra map from `A_n(X, x₀)` to the matrices
of size `n`.
-/
import Canon.Lemmas.Skein.Stacking
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

universe u v

open unitInterval

noncomputable section

namespace Skein

open SikoraGraph CellMap

section Sums

variable {R : Type v} [CommRing R] {K : Type*} [Fintype K]

/-- A sum over the functions on a disjoint sum of a function of the restriction to the first
summand. -/
theorem sum_comp_inl {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (F : (A → K) → R) :
    ∑ c : A ⊕ B → K, F (c ∘ Sum.inl) =
      (Fintype.card K : R) ^ Fintype.card B * ∑ c : A → K, F c := by
  calc ∑ c : A ⊕ B → K, F (c ∘ Sum.inl) = ∑ p : (A → K) × (B → K), F p.1 :=
        (Equiv.sumArrowEquivProdArrow A B K).sum_comp fun p ↦ F p.1
    _ = ∑ x : A → K, ∑ _y : B → K, F x := Fintype.sum_prod_type _
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul,
          Nat.cast_pow]
        rw [Finset.mul_sum]

/-- The indicator of a proposition: `1` if it holds and `0` otherwise. -/
def boole (R : Type v) [CommRing R] (p : Prop) : R :=
  open scoped Classical in if p then 1 else 0

/-- The indicator `boole R p` of a proposition that holds is `1`. -/
theorem boole_of_true {p : Prop} (h : p) : boole R p = 1 := if_pos h

/-- The indicator `boole R p` of a proposition that fails is `0`. -/
theorem boole_of_false {p : Prop} (h : ¬ p) : boole R p = 0 := if_neg h

/-- Equivalent propositions have the same indicator `boole R`. -/
theorem boole_congr {p q : Prop} (h : p ↔ q) : boole R p = boole R q := by
  rw [propext h]

/-- A sum over the functions on `S` of a function of the composition with a surjection `q` onto
`S` is the sum over the functions that are constant on the fibres of `q`. -/
theorem sum_comp_surjective {A S : Type*} [Fintype A] [Fintype S] [DecidableEq A]
    [DecidableEq S] {q : A → S}
    (hq : Function.Surjective q) (H : (A → K) → R) :
    ∑ c : S → K, H (c ∘ q) = ∑ c : A → K, boole R (∀ x y, q x = q y → c x = c y) * H c := by
  classical
  have h : ∀ c : A → K, boole R (∀ x y, q x = q y → c x = c y) * H c =
      if ∀ x y, q x = q y → c x = c y then H c else 0 := by
    intro c
    by_cases hc : ∀ x y, q x = q y → c x = c y
    · rw [boole_of_true hc, one_mul, if_pos hc]
    · rw [boole_of_false hc, zero_mul, if_neg hc]
  simp only [h]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun c _ ↦ c ∘ q) ?_ ?_ ?_ ?_
  · intro c _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x y h ↦ congrArg c h⟩
  · intro c₁ _ c₂ _ h
    exact hq.injective_comp_right h
  · intro c hc
    refine ⟨fun s ↦ c (Function.surjInv hq s), Finset.mem_univ _, funext fun x ↦ ?_⟩
    exact (Finset.mem_filter.1 hc).2 _ _ (Function.surjInv_eq hq (q x))
  · intro c _
    rfl

/-- The function `F` with its values on the set `S` replaced by `1`. -/
def offAt {V : Type*} (S : Set V) (F : V → R) (v : V) : R :=
  open scoped Classical in if v ∈ S then 1 else F v

/-- The function `offAt S F` takes the value `1` at every point of `S`. -/
theorem offAt_of_mem {V : Type*} (S : Set V) (F : V → R) {v : V} (h : v ∈ S) :
    offAt S F v = 1 := if_pos h

/-- The function `offAt S F` agrees with `F` outside `S`. -/
theorem offAt_of_notMem {V : Type*} (S : Set V) (F : V → R) {v : V} (h : v ∉ S) :
    offAt S F v = F v := if_neg h

/-- A product over the complement of a set is the product of the function with its values on the
set replaced by `1`. -/
theorem finprod_subtype_eq_finprod_offAt {V : Type*} [Finite V] (S : Set V) (F : V → R) :
    ∏ᶠ v : {u // u ∉ S}, F v.1 = ∏ᶠ v : V, offAt S F v := by
  classical
  have := Fintype.ofFinite V
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
    ← Finset.prod_subtype (Finset.univ.filter (· ∉ S)) (by simp) F, Finset.prod_filter]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  by_cases hv : v ∈ S
  · rw [if_neg (not_not.2 hv), offAt_of_mem S F hv]
  · rw [if_pos hv, offAt_of_notMem S F hv]

/-- A product over a finite type, with the factors at two points `s ≠ t` taken out. -/
theorem prod_eq_mul_mul_prod_offAt {V : Type*} [Finite V] {s t : V} (hst : s ≠ t) (F G : V → R)
    (h : ∀ v, v ≠ s → v ≠ t → F v = G v) :
    ∏ᶠ v, F v = F s * F t * ∏ᶠ v, offAt {s, t} G v := by
  classical
  have := Fintype.ofFinite V
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  have hF : ∀ v, F v = (if v = s then F s else 1) * (if v = t then F t else 1) *
      offAt {s, t} G v := by
    intro v
    by_cases hs : v = s
    · subst hs
      rw [if_pos rfl, if_neg hst, offAt_of_mem {v, t} G (Or.inl rfl), mul_one, mul_one]
    · by_cases ht : v = t
      · subst ht
        rw [if_neg hs, if_pos rfl, offAt_of_mem {s, v} G (Or.inr rfl), one_mul, mul_one]
      · rw [if_neg hs, if_neg ht, offAt_of_notMem {s, t} G (fun hm ↦ hm.elim hs ht), one_mul,
          one_mul, h v hs ht]
  rw [Finset.prod_congr rfl fun v _ ↦ hF v, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_ite_eq', Finset.prod_ite_eq', if_pos (Finset.mem_univ _),
    if_pos (Finset.mem_univ _)]

/-- A product over a disjoint sum of two finite types. -/
theorem finprod_sum_elim {A B : Type*} [Finite A] [Finite B] (F₁ : A → R) (F₂ : B → R) :
    ∏ᶠ v : A ⊕ B, Sum.elim F₁ F₂ v = (∏ᶠ a, F₁ a) * ∏ᶠ b, F₂ b := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
    Fintype.prod_sum_type]
  rfl

/-- The sum over `k` of the product of the indicators of `x = k` and of `y = k` is the indicator
of `x = y`. -/
theorem sum_boole_mul_boole (x y : K) :
    ∑ k : K, boole R (x = k) * boole R (y = k) = boole R (x = y) := by
  classical
  rw [Finset.sum_eq_single x]
  · rw [boole_of_true rfl, one_mul]
    exact boole_congr ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
  · intro k _ hk
    rw [boole_of_false fun h ↦ hk h.symm, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ x) h

/-- A product of indicators is the indicator of the conjunction. -/
theorem prod_boole {ι : Type*} [Fintype ι] (p : ι → Prop) :
    ∏ i, boole R (p i) = boole R (∀ i, p i) := by
  by_cases h : ∀ i, p i
  · rw [boole_of_true h]
    exact Finset.prod_eq_one fun i _ ↦ boole_of_true (h i)
  · rw [boole_of_false h]
    obtain ⟨i, hi⟩ := not_forall.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (boole_of_false hi)

/-- The product of the signs of two colourings of `n` numbered edges by `n` colours is the signed
number of the permutations that match the second colouring with the first. -/
theorem det_boole_mul_det_boole {n : ℕ} (g g' : Fin n → Fin n) :
    Matrix.det (Matrix.of fun k j : Fin n ↦ boole R (g k = j)) *
        Matrix.det (Matrix.of fun k j : Fin n ↦ boole R (g' k = j)) =
      ∑ τ : Equiv.Perm (Fin n), (Equiv.Perm.sign τ : ℤ) • boole R (∀ i, g' i = g (τ i)) := by
  rw [← Matrix.det_transpose (Matrix.of fun k j : Fin n ↦ boole R (g' k = j)), ← Matrix.det_mul,
    Matrix.det_apply]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Units.smul_def]
  refine congrArg _ ?_
  have hentry : ∀ i, ((Matrix.of fun k j : Fin n ↦ boole R (g k = j)) *
      (Matrix.of fun k j : Fin n ↦ boole R (g' k = j)).transpose) (τ i) i =
      boole R (g' i = g (τ i)) := by
    intro i
    rw [Matrix.mul_apply]
    exact (sum_boole_mul_boole (g (τ i)) (g' i)).trans (boole_congr ⟨Eq.symm, Eq.symm⟩)
  rw [Finset.prod_congr rfl fun i _ ↦ hentry i]
  exact prod_boole _

end Sums

namespace SikoraGraph

variable {n : ℕ}

/-- The colours around a vertex `v` of a graph whose edges are coloured by `c`: the set of the
triples of a number, a side (`false` for a beginning, `true` for an end) and a colour, one for
every beginning or end of an edge at `v`, with its number at `v` and the colour of the edge. -/
def colourAt (D : SikoraGraph) (c : D.E → Fin n) (v : D.V) : Set (ℕ × Bool × Fin n) :=
  (fun h : D.E × Bool ↦ (D.incidenceIndex h, h.2, c h.1)) '' {h | D.vertexOf h = v}

/-- The colours around a vertex of a regluing are the colours around the corresponding vertex of
the graph that was reglued. -/
theorem colourAt_of_regluing {G D : SikoraGraph} {del : Set G.V} {J : G.E → G.E → Prop}
    (vert : D.V ≃ {u // u ∉ del}) (strand : G.E → D.E ⊕ D.L) (param : G.E → I → I)
    (loop : G.L → D.L) (hparam : ∀ e, StrictMono (param e))
    (hcover : ∀ a s, (∃ e t, strand e = a ∧ param e t = s) ∨ ∃ l, a = .inr (loop l))
    (hJ : ∀ e e', J e e' → strand e = strand e' ∧
      (param e 1 = param e' 0 ∨ (strand e).isRight ∧ param e 1 = 1 ∧ param e' 0 = 0))
    (hsrc : ∀ e, G.src e ∉ del → ∃ a, strand e = .inl a ∧ param e 0 = 0 ∧
      (vert (D.src a)).1 = G.src e ∧ D.incidenceIndex (a, false) = G.incidenceIndex (e, false))
    (htgt : ∀ e, G.tgt e ∉ del → ∃ a, strand e = .inl a ∧ param e 1 = 1 ∧
      (vert (D.tgt a)).1 = G.tgt e ∧ D.incidenceIndex (a, true) = G.incidenceIndex (e, true))
    (H1 : ∀ e, G.src e ∈ del → ∃ e', J e' e) (H2 : ∀ e, G.tgt e ∈ del → ∃ e', J e e')
    (c : D.E ⊕ D.L → Fin n) (u : D.V) :
    D.colourAt (c ∘ Sum.inl) u = G.colourAt (c ∘ strand) (vert u).1 := by
  ext x
  constructor
  · rintro ⟨⟨a, b⟩, hu, rfl⟩
    cases b with
    | false =>
      rcases hcover (.inl a) 0 with ⟨e, t, he, ht⟩ | ⟨l, hl⟩
      · have ht0 : param e 0 = 0 :=
          (congrArg (param e) (eq_zero_of_strictMono (hparam e) ht)).symm.trans ht
        have hdel : G.src e ∉ del := by
          intro hd
          obtain ⟨e', he'⟩ := H1 e hd
          obtain ⟨hs, h | ⟨hr, -, -⟩⟩ := hJ e' e he'
          · exact zero_ne_one (eq_zero_of_strictMono (hparam e') (h.trans ht0)).symm
          · rw [hs, he] at hr
            exact absurd hr Bool.false_ne_true
        obtain ⟨a', ha', -, hv, hi⟩ := hsrc e hdel
        obtain rfl : a' = a := Sum.inl_injective (ha'.symm.trans he)
        exact ⟨(e, false), hv.symm.trans (congrArg (fun w ↦ (vert w).1) hu),
          Prod.ext hi.symm (Prod.ext rfl (congrArg c he))⟩
      · exact absurd hl Sum.inl_ne_inr
    | true =>
      rcases hcover (.inl a) 1 with ⟨e, t, he, ht⟩ | ⟨l, hl⟩
      · have ht1 : param e 1 = 1 :=
          (congrArg (param e) (eq_one_of_strictMono (hparam e) ht)).symm.trans ht
        have hdel : G.tgt e ∉ del := by
          intro hd
          obtain ⟨e', he'⟩ := H2 e hd
          obtain ⟨hs, h | ⟨hr, -, -⟩⟩ := hJ e e' he'
          · exact zero_ne_one (eq_one_of_strictMono (hparam e') (h.symm.trans ht1))
          · rw [he] at hr
            exact absurd hr Bool.false_ne_true
        obtain ⟨a', ha', -, hv, hi⟩ := htgt e hdel
        obtain rfl : a' = a := Sum.inl_injective (ha'.symm.trans he)
        exact ⟨(e, true), hv.symm.trans (congrArg (fun w ↦ (vert w).1) hu),
          Prod.ext hi.symm (Prod.ext rfl (congrArg c he))⟩
      · exact absurd hl Sum.inl_ne_inr
  · rintro ⟨⟨e, b⟩, hu, rfl⟩
    have hdel : G.vertexOf (e, b) ∉ del := by
      rw [show G.vertexOf (e, b) = (vert u).1 from hu]
      exact (vert u).2
    cases b with
    | false =>
      obtain ⟨a, ha, -, hv, hi⟩ := hsrc e hdel
      exact ⟨(a, false), vert.injective (Subtype.ext (hv.trans hu)),
        Prod.ext hi (Prod.ext rfl (congrArg c ha.symm))⟩
    | true =>
      obtain ⟨a, ha, -, hv, hi⟩ := htgt e hdel
      exact ⟨(a, true), vert.injective (Subtype.ext (hv.trans hu)),
        Prod.ext hi (Prod.ext rfl (congrArg c ha.symm))⟩

variable {R : Type v} [CommRing R]

/-- The sum over the colourings of a regluing of a product of functions of the colours around the
vertices is the sum over the colourings of the graph that was reglued which give the same colour
to the edges that are joined; the loops count for a factor `n` each. -/
theorem sum_colourAt_of_regluing {G D : SikoraGraph} {del : Set G.V} {J : G.E → G.E → Prop}
    (vert : D.V ≃ {u // u ∉ del}) (strand : G.E → D.E ⊕ D.L) (param : G.E → I → I)
    (loop : G.L → D.L) (hparam : ∀ e, StrictMono (param e)) (hloop : Function.Injective loop)
    (hsl : ∀ e l, strand e ≠ .inr (loop l))
    (hcover : ∀ a s, (∃ e t, strand e = a ∧ param e t = s) ∨ ∃ l, a = .inr (loop l))
    (heqv : ∀ e e', strand e = strand e' → Relation.EqvGen J e e')
    (hJ : ∀ e e', J e e' → strand e = strand e' ∧
      (param e 1 = param e' 0 ∨ (strand e).isRight ∧ param e 1 = 1 ∧ param e' 0 = 0))
    (hsrc : ∀ e, G.src e ∉ del → ∃ a, strand e = .inl a ∧ param e 0 = 0 ∧
      (vert (D.src a)).1 = G.src e ∧ D.incidenceIndex (a, false) = G.incidenceIndex (e, false))
    (htgt : ∀ e, G.tgt e ∉ del → ∃ a, strand e = .inl a ∧ param e 1 = 1 ∧
      (vert (D.tgt a)).1 = G.tgt e ∧ D.incidenceIndex (a, true) = G.incidenceIndex (e, true))
    (H1 : ∀ e, G.src e ∈ del → ∃ e', J e' e) (H2 : ∀ e, G.tgt e ∈ del → ∃ e', J e e')
    (ω : Set (ℕ × Bool × Fin n) → R) :
    (n : R) ^ Nat.card D.L * ∑ᶠ c : D.E → Fin n, ∏ᶠ v : D.V, ω (D.colourAt c v) =
      (n : R) ^ Nat.card G.L * ∑ᶠ c : G.E → Fin n,
        boole R (∀ e e', J e e' → c e = c e') *
          ∏ᶠ v : {u // u ∉ del}, ω (G.colourAt c v.1) := by
  classical
  have := Fintype.ofFinite D.E
  have := Fintype.ofFinite D.L
  have := Fintype.ofFinite D.V
  have := Fintype.ofFinite G.E
  have := Fintype.ofFinite G.L
  have : Fintype {u // u ∉ del} := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  simp only [finprod_eq_prod_of_fintype]
  let q : G.E ⊕ G.L → D.E ⊕ D.L := Sum.elim strand (Sum.inr ∘ loop)
  have hqs : Function.Surjective q := by
    intro a
    rcases hcover a 0 with ⟨e, t, he, -⟩ | ⟨l, hl⟩
    · exact ⟨.inl e, he⟩
    · exact ⟨.inr l, hl.symm⟩
  have hfac : ∀ c : G.E ⊕ G.L → Fin n, (∀ x y, q x = q y → c x = c y) ↔
      ∀ e e', J e e' → (c ∘ Sum.inl) e = (c ∘ Sum.inl) e' := by
    intro c
    constructor
    · intro h e e' hJ'
      exact h (.inl e) (.inl e') (hJ e e' hJ').1
    · intro h x y hxy
      have key : ∀ e e', Relation.EqvGen J e e' → c (.inl e) = c (.inl e') := by
        intro e e' h'
        induction h' with
        | rel a b hab => exact h a b hab
        | refl a => rfl
        | symm a b _ ih => exact ih.symm
        | trans a b d _ _ ih1 ih2 => exact ih1.trans ih2
      rcases x with e | l <;> rcases y with e' | l'
      · exact key e e' (heqv e e' hxy)
      · exact absurd hxy (hsl e l')
      · exact absurd hxy.symm (hsl e' l)
      · exact congrArg (c ∘ Sum.inr) (hloop (Sum.inr_injective hxy))
  have h1 := sum_comp_inl (B := D.L) fun c : D.E → Fin n ↦ ∏ v : D.V, ω (D.colourAt c v)
  have h2 := sum_comp_inl (B := G.L) fun c : G.E → Fin n ↦
    boole R (∀ e e', J e e' → c e = c e') * ∏ v : {u // u ∉ del}, ω (G.colourAt c v.1)
  rw [Fintype.card_fin] at h1 h2
  rw [← h1, ← h2]
  have h3 := sum_comp_surjective hqs fun c : G.E ⊕ G.L → Fin n ↦
    ∏ u : {u // u ∉ del}, ω (G.colourAt (c ∘ Sum.inl) u.1)
  refine Eq.trans (Finset.sum_congr rfl fun c _ ↦ ?_) (h3.trans (Finset.sum_congr rfl fun c _ ↦ ?_))
  · exact Fintype.prod_equiv vert _ _ fun v ↦ congrArg ω
      (colourAt_of_regluing vert strand param loop hparam hcover hJ hsrc htgt H1 H2 c v)
  · rw [boole_congr (hfac c)]

/-- An isomorphism of graphs carries the vertex at the beginning or at the end of an edge to the
vertex at the beginning or at the end of its image. -/
theorem Iso.vertexOf_comm {D D' : SikoraGraph} (φ : Iso D D') (e : D.E) (b : Bool) :
    D'.vertexOf (φ.E e, b) = φ.V (D.vertexOf (e, b)) := by
  cases b
  · exact φ.src_comm e
  · exact φ.tgt_comm e

/-- The colours around a vertex of a graph are the colours around its image under an isomorphism
of graphs, for the colouring carried along. -/
theorem colourAt_iso {D D' : SikoraGraph} (φ : Iso D D') (c : D'.E → Fin n) (v : D.V) :
    D'.colourAt c (φ.V v) = D.colourAt (c ∘ φ.E) v := by
  ext x
  constructor
  · rintro ⟨⟨e', b⟩, hu, rfl⟩
    have he : φ.E (φ.E.symm e') = e' := φ.E.apply_symm_apply e'
    have hi : D.incidenceIndex (φ.E.symm e', b) = D'.incidenceIndex (e', b) :=
      (φ.index_comm (φ.E.symm e', b)).symm.trans (congrArg (fun a ↦ D'.incidenceIndex (a, b)) he)
    refine ⟨(φ.E.symm e', b), φ.V.injective ?_, Prod.ext hi (Prod.ext rfl (congrArg c he))⟩
    rw [← φ.vertexOf_comm, he]
    exact hu
  · rintro ⟨⟨e, b⟩, hu, rfl⟩
    exact ⟨(φ.E e, b), (φ.vertexOf_comm e b).trans (congrArg φ.V hu),
      Prod.ext (φ.index_comm (e, b)) rfl⟩

/-- The colours around a vertex of the first graph of a disjoint sum. -/
theorem colourAt_sum_inl (D D' : SikoraGraph) (c : D.E ⊕ D'.E → Fin n) (v : D.V) :
    (D.sum D').colourAt c (.inl v) = D.colourAt (c ∘ Sum.inl) v := by
  ext x
  constructor
  · rintro ⟨⟨e | e, b⟩, hu, rfl⟩
    · refine ⟨(e, b), ?_, rfl⟩
      cases b <;> exact Sum.inl_injective hu
    · cases b <;> exact absurd hu Sum.inr_ne_inl
  · rintro ⟨⟨e, b⟩, hu, rfl⟩
    refine ⟨(.inl e, b), ?_, rfl⟩
    cases b <;> exact congrArg Sum.inl hu

/-- The colours around a vertex of the second graph of a disjoint sum. -/
theorem colourAt_sum_inr (D D' : SikoraGraph) (c : D.E ⊕ D'.E → Fin n) (v : D'.V) :
    (D.sum D').colourAt c (.inr v) = D'.colourAt (c ∘ Sum.inr) v := by
  ext x
  constructor
  · rintro ⟨⟨e | e, b⟩, hu, rfl⟩
    · cases b <;> exact absurd hu Sum.inl_ne_inr
    · refine ⟨(e, b), ?_, rfl⟩
      cases b <;> exact Sum.inr_injective hu
  · rintro ⟨⟨e, b⟩, hu, rfl⟩
    refine ⟨(.inr e, b), ?_, rfl⟩
    cases b <;> exact congrArg Sum.inr hu

/-- The edges at a vertex at which all edges begin (`b = false`) or all edges end (`b = true`)
are numbered by `1, …, k`, and the colours around the vertex are the colours of these edges with
their numbers. -/
theorem exists_numbering {D : SikoraGraph} {k : ℕ} {v : D.V} (b : Bool)
    (hcard : Set.ncard {e | D.vertexOf (e, b) = v} = k) (hpure : ∀ e, D.vertexOf (e, !b) ≠ v) :
    ∃ num : Fin k → D.E, (∀ i, D.vertexOf (num i, b) = v ∧
        D.incidenceIndex (num i, b) = i + 1) ∧ (∀ e, D.vertexOf (e, b) = v → ∃ i, e = num i) ∧
      ∀ c : D.E → Fin n,
        D.colourAt c v = Set.range fun i : Fin k ↦ ((i : ℕ) + 1, b, c (num i)) := by
  have hside : ∀ h : D.E × Bool, D.vertexOf h = v → h.2 = b := by
    rintro ⟨e, b'⟩ h
    by_contra hb
    have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
    subst hb'
    exact hpure e h
  have hbij := D.incidenceIndex_bijOn v
  have hcard' : Set.ncard {h : D.E × Bool | (bif h.2 then D.tgt h.1 else D.src h.1) = v} = k := by
    have h' : {h : D.E × Bool | (bif h.2 then D.tgt h.1 else D.src h.1) = v} =
        (fun e ↦ (e, b)) '' {e | D.vertexOf (e, b) = v} := by
      ext ⟨e, b'⟩
      constructor
      · intro h
        obtain rfl : b' = b := hside _ h
        exact ⟨e, h, rfl⟩
      · rintro ⟨e', he', h⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact he'
    rw [h', Set.ncard_image_of_injective _ fun e e' h ↦ (Prod.mk.inj h).1]
    exact hcard
  rw [hcard'] at hbij
  have hex : ∀ i : Fin k, ∃ e, D.vertexOf (e, b) = v ∧ D.incidenceIndex (e, b) = i + 1 := by
    intro i
    obtain ⟨⟨e, b'⟩, hh, hi⟩ := hbij.surjOn (show (i : ℕ) + 1 ∈ Set.Icc 1 k from
      ⟨Nat.le_add_left 1 i, i.isLt⟩)
    obtain rfl : b' = b := hside _ hh
    exact ⟨e, hh, hi⟩
  choose num hnum using hex
  have hsurj : ∀ e, D.vertexOf (e, b) = v → ∃ i, e = num i := by
    intro e hh
    have hk : D.incidenceIndex (e, b) ∈ Set.Icc 1 k := hbij.mapsTo hh
    have h1 : 1 ≤ D.incidenceIndex (e, b) := hk.1
    have h2 : D.incidenceIndex (e, b) ≤ k := hk.2
    have hlt : D.incidenceIndex (e, b) - 1 < k := by omega
    have hi : D.incidenceIndex (num ⟨_, hlt⟩, b) = D.incidenceIndex (e, b) := by
      rw [(hnum ⟨_, hlt⟩).2]
      exact Nat.sub_add_cancel h1
    exact ⟨⟨_, hlt⟩, (Prod.mk.inj (hbij.injOn
      (show (num ⟨_, hlt⟩, b) ∈ {h : D.E × Bool | (bif h.2 then D.tgt h.1 else D.src h.1) = v}
        from (hnum ⟨_, hlt⟩).1) hh hi)).1.symm⟩
  refine ⟨num, hnum, hsurj, fun c ↦ ?_⟩
  ext x
  constructor
  · rintro ⟨⟨e, b'⟩, hh, rfl⟩
    obtain rfl : b' = b := hside _ hh
    obtain ⟨i, rfl⟩ := hsurj e hh
    exact ⟨i, Prod.ext (hnum i).2.symm rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨(num i, b), (hnum i).1, Prod.ext (hnum i).2 rfl⟩

/-- If the colours around a vertex are those of a single beginning (`b = false`) or of a single
end (`b = true`) of an edge, then exactly one edge begins or ends at the vertex, and no edge ends
or begins there. -/
theorem ncard_eq_one_of_colourAt {D : SikoraGraph} {c : D.E → Fin n} {v : D.V} {b : Bool}
    {j : Fin n} (h : D.colourAt c v = {(1, b, j)}) :
    Set.ncard {e | D.vertexOf (e, b) = v} = 1 ∧ ∀ e, D.vertexOf (e, !b) ≠ v := by
  have hall : ∀ h' : D.E × Bool, D.vertexOf h' = v → D.incidenceIndex h' = 1 ∧ h'.2 = b := by
    intro h' hh'
    have hm : (D.incidenceIndex h', h'.2, c h'.1) ∈ D.colourAt c v := ⟨h', hh', rfl⟩
    rw [h] at hm
    have hm' := Prod.mk.inj (Set.mem_singleton_iff.1 hm)
    exact ⟨hm'.1, (Prod.mk.inj hm'.2).1⟩
  have hne : (D.colourAt c v).Nonempty := h ▸ Set.singleton_nonempty _
  obtain ⟨_, ⟨e₀, b₀⟩, he₀, -⟩ := hne
  obtain rfl : b₀ = b := (hall _ he₀).2
  refine ⟨?_, fun e he ↦ ?_⟩
  · have hS : {e | D.vertexOf (e, b₀) = v} = {e₀} := by
      ext e
      constructor
      · intro he
        exact (Prod.mk.inj ((D.incidenceIndex_bijOn v).injOn
          (show (e, b₀) ∈ {h : D.E × Bool | (bif h.2 then D.tgt h.1 else D.src h.1) = v} from he)
          he₀ ((hall _ he).1.trans (hall _ he₀).1.symm))).1
      · rintro rfl
        exact he₀
    rw [hS, Set.ncard_singleton]
  · have hb := (hall _ he).2
    cases b₀ <;> simp at hb

/-- The sum over the colourings of a regluing, for a cell map `C` and the vertices `del` removed:
the sum over the colourings of the graph of `C` that give the same colour to the edges that are
joined, the removed vertices having the weight `1`. -/
theorem sum_colourAt_of_isRegluing {Y : Type u} [TopologicalSpace Y] {C : CellMap Y}
    {del : Set C.1.V} {J : C.1.E → C.1.E → Prop} {D : SikoraGraph} {m : C(D.Realization, Y)}
    (h : C.IsRegluing del J D m) (H1 : ∀ e, C.1.src e ∈ del → ∃ e', J e' e)
    (H2 : ∀ e, C.1.tgt e ∈ del → ∃ e', J e e') (ω : Set (ℕ × Bool × Fin n) → R) :
    (n : R) ^ Nat.card D.L * ∑ᶠ c : D.E → Fin n, ∏ᶠ v : D.V, ω (D.colourAt c v) =
      (n : R) ^ Nat.card C.1.L * ∑ᶠ c : C.1.E → Fin n,
        boole R (∀ e e', J e e' → c e = c e') *
          ∏ᶠ v : C.1.V, offAt del (fun v ↦ ω (C.1.colourAt c v)) v := by
  obtain ⟨vert, strand, param, loop, hparam, hloop, hsl, hcover, -, heqv, hJ, hsrc, htgt, -, -,
    -⟩ := h
  rw [sum_colourAt_of_regluing vert strand param loop (fun e ↦ (hparam e).1) hloop hsl hcover heqv
    hJ hsrc htgt H1 H2 ω]
  congr 1
  exact finsum_congr fun c ↦ congrArg _
    (finprod_subtype_eq_finprod_offAt del fun v ↦ ω (C.1.colourAt c v))

end SikoraGraph

section StateSum

variable (R : Type v) [CommRing R] {n : ℕ}

/-- The weight of a vertex which is an `n`-valent source or sink, for the colours `P` around it:
the sign of the permutation that sends the number of an edge at the vertex to its colour, and `0`
if the colours of the edges are not pairwise different. -/
def innerWeight (P : Set (ℕ × Bool × Fin n)) : R :=
  Matrix.det (Matrix.of fun k j : Fin n ↦ boole R (∃ s, ((k : ℕ) + 1, s, j) ∈ P))

open scoped Classical in
/-- The weight of a vertex of a relative graph, for the colours `P` around it: at the 1-valent
source the indicator that its edge has the colour `a`, at the 1-valent sink the indicator that
its edge has the colour `b`, and the weight `innerWeight` at every other vertex. -/
def vertexWeight (a b : Fin n) (P : Set (ℕ × Bool × Fin n)) : R :=
  if ∃ j, P = {(1, false, j)} then boole R (P = {(1, false, a)})
  else if ∃ j, P = {(1, true, j)} then boole R (P = {(1, true, b)})
  else innerWeight R P

/-- For the colours `{(1, false, j)}` around a 1-valent source, the vertex weight is the indicator
of `j = a`. -/
theorem vertexWeight_source (a b j : Fin n) :
    vertexWeight R a b {(1, false, j)} = boole R (j = a) := by
  classical
  rw [vertexWeight, if_pos ⟨j, rfl⟩]
  refine boole_congr ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  exact (Prod.mk.inj (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 h)).2).2

/-- For the colours `{(1, true, j)}` around a 1-valent sink, the vertex weight is the indicator of
`j = b`. -/
theorem vertexWeight_sink (a b j : Fin n) :
    vertexWeight R a b {(1, true, j)} = boole R (j = b) := by
  classical
  rw [vertexWeight, if_neg, if_pos ⟨j, rfl⟩]
  · refine boole_congr ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    exact (Prod.mk.inj (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 h)).2).2
  · rintro ⟨j', h⟩
    exact Bool.false_ne_true
      (Prod.mk.inj (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 h)).2).1.symm

/-- For colours `P` that are neither of the form `{(1, false, j)}` nor of the form `{(1, true, j)}`,
the vertex weight is `innerWeight R P`. -/
theorem vertexWeight_inner (a b : Fin n) {P : Set (ℕ × Bool × Fin n)}
    (h1 : ¬ ∃ j, P = {(1, false, j)}) (h2 : ¬ ∃ j, P = {(1, true, j)}) :
    vertexWeight R a b P = innerWeight R P := by
  classical
  rw [vertexWeight, if_neg h1, if_neg h2]

/-- The tensor evaluation of a graph with trivial holonomy, with the colours `a` and `b` at the
1-valent source and sink: the sum over the colourings of the edges by `n` colours of the product
of the weights of the vertices, times `n` for every loop. -/
def stateSum (D : SikoraGraph) (a b : Fin n) : R :=
  (n : R) ^ Nat.card D.L * ∑ᶠ c : D.E → Fin n, ∏ᶠ v : D.V, vertexWeight R a b (D.colourAt c v)

/-- Isomorphic graphs have the same tensor evaluation. -/
theorem stateSum_iso {D D' : SikoraGraph} (φ : Iso D D') (a b : Fin n) :
    stateSum R D a b = stateSum R D' a b := by
  classical
  have := Fintype.ofFinite D.E
  have := Fintype.ofFinite D.V
  have := Fintype.ofFinite D'.E
  have := Fintype.ofFinite D'.V
  unfold stateSum
  rw [Nat.card_congr φ.L, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp only [finprod_eq_prod_of_fintype]
  congr 1
  refine (Fintype.sum_equiv (Equiv.arrowCongr φ.E (Equiv.refl (Fin n))).symm _ _ fun c ↦ ?_).symm
  refine (Fintype.prod_equiv φ.V _ _ fun v ↦ ?_).symm
  exact congrArg _ (colourAt_iso φ c v).symm

/-- The weight of a vertex at which `n ≠ 1` edges begin, or `n ≠ 1` edges end, the edge numbered
`k + 1` having the colour `g k`: the sign of `g`, or `0` if `g` is not a permutation. -/
theorem vertexWeight_range (a b : Fin n) (hn : n ≠ 1) (s₀ : Bool) (g : Fin n → Fin n) :
    vertexWeight R a b (Set.range fun i : Fin n ↦ ((i : ℕ) + 1, s₀, g i)) =
      Matrix.det (Matrix.of fun k j : Fin n ↦ boole R (g k = j)) := by
  have hnot : ∀ (s : Bool) (j : Fin n),
      Set.range (fun i : Fin n ↦ ((i : ℕ) + 1, s₀, g i)) ≠ {(1, s, j)} := by
    intro s j h
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · have h0 : n = 0 := by omega
      subst h0
      exact j.elim0
    · have h1 : (((⟨1, h2⟩ : Fin n) : ℕ) + 1, s₀, g ⟨1, h2⟩) ∈
          Set.range (fun i : Fin n ↦ ((i : ℕ) + 1, s₀, g i)) := ⟨⟨1, h2⟩, rfl⟩
      rw [h] at h1
      have h' : (1 : ℕ) + 1 = 1 := (Prod.mk.inj (Set.mem_singleton_iff.1 h1)).1
      exact absurd h' (by decide)
  rw [vertexWeight_inner R a b (fun ⟨j, h⟩ ↦ hnot false j h) (fun ⟨j, h⟩ ↦ hnot true j h),
    innerWeight]
  refine congrArg Matrix.det (congrArg Matrix.of (funext fun k ↦ funext fun j ↦ ?_))
  refine boole_congr ⟨?_, fun h ↦ ⟨s₀, k, congrArg (fun x ↦ ((k : ℕ) + 1, s₀, x)) h⟩⟩
  rintro ⟨s, i, hi⟩
  have h1 : (i : ℕ) + 1 = k + 1 := (Prod.mk.inj hi).1
  have h3 : g i = j := (Prod.mk.inj (Prod.mk.inj hi).2).2
  rw [← Fin.ext (Nat.succ_injective h1)]
  exact h3

end StateSum

namespace RelGraphRep

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {n : ℕ} (R : Type v) [CommRing R]
  (f : RelGraphRep X x₀ n)

/-- The colours around the source of a relative graph: the colour of its first edge. -/
theorem colourAt_s (c : f.graph.E → Fin n) :
    f.graph.colourAt c f.s = {(1, false, c f.firstEdge)} := by
  obtain ⟨num, hnum, -, hcol⟩ := exists_numbering (n := n) (D := f.graph) (v := f.s) false
    f.isGnPrime.source.1 f.isGnPrime.source.2
  have h0 : num 0 = f.firstEdge := eq_firstEdge (hnum 0).1
  rw [hcol c, ← h0]
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  · rintro rfl
    exact ⟨0, rfl⟩

/-- The colours around the sink of a relative graph: the colour of its last edge. -/
theorem colourAt_t (c : f.graph.E → Fin n) :
    f.graph.colourAt c f.t = {(1, true, c f.lastEdge)} := by
  obtain ⟨num, hnum, -, hcol⟩ := exists_numbering (n := n) (D := f.graph) (v := f.t) true
    f.isGnPrime.sink.1 f.isGnPrime.sink.2
  have h0 : num 0 = f.lastEdge := eq_lastEdge (hnum 0).1
  rw [hcol c, ← h0]
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  · rintro rfl
    exact ⟨0, rfl⟩

/-- For a colouring `c` of a relative graph, the weight of the source is the indicator that the
first edge has the colour `a`. -/
theorem vertexWeight_s (a b : Fin n) (c : f.graph.E → Fin n) :
    vertexWeight R a b (f.graph.colourAt c f.s) = boole R (c f.firstEdge = a) := by
  rw [f.colourAt_s c]
  exact vertexWeight_source R a b _

/-- For a colouring `c` of a relative graph, the weight of the sink is the indicator that the last
edge has the colour `b`. -/
theorem vertexWeight_t (a b : Fin n) (c : f.graph.E → Fin n) :
    vertexWeight R a b (f.graph.colourAt c f.t) = boole R (c f.lastEdge = b) := by
  rw [f.colourAt_t c]
  exact vertexWeight_sink R a b _

/-- The weight of a vertex of a relative graph other than its source and its sink does not depend
on the colours at the source and at the sink. -/
theorem vertexWeight_of_ne (a b : Fin n) (c : f.graph.E → Fin n) {v : f.graph.V} (hs : v ≠ f.s)
    (ht : v ≠ f.t) :
    vertexWeight R a b (f.graph.colourAt c v) = innerWeight R (f.graph.colourAt c v) :=
  vertexWeight_inner R a b
    (fun ⟨_, h⟩ ↦ hs (f.isGnPrime.source_unique v (ncard_eq_one_of_colourAt h)))
    (fun ⟨_, h⟩ ↦ ht (f.isGnPrime.sink_unique v (ncard_eq_one_of_colourAt h)))

/-- The product of the weights of the vertices of a relative graph other than its source and its
sink, for a colouring of the edges. -/
def innerProd (c : f.graph.E → Fin n) : R :=
  ∏ᶠ v : f.graph.V, offAt {f.s, f.t} (fun v ↦ innerWeight R (f.graph.colourAt c v)) v

/-- For a colouring `c` of a relative graph, the product of the weights of all vertices is the
indicator of `c f.firstEdge = a` times the indicator of `c f.lastEdge = b` times `f.innerProd R c`.
-/
theorem finprod_vertexWeight (a b : Fin n) (c : f.graph.E → Fin n) :
    ∏ᶠ v, vertexWeight R a b (f.graph.colourAt c v) =
      boole R (c f.firstEdge = a) * boole R (c f.lastEdge = b) * f.innerProd R c := by
  refine (prod_eq_mul_mul_prod_offAt f.s_ne_t _
    (fun v ↦ innerWeight R (f.graph.colourAt c v))
    fun v hs ht ↦ f.vertexWeight_of_ne R a b c hs ht).trans ?_
  rw [f.vertexWeight_s R a b c, f.vertexWeight_t R a b c]
  rfl

/-- For a colouring `c` of a relative graph, the product of the weights of the vertices other than
the sink is the indicator of `c f.firstEdge = a` times `f.innerProd R c`. -/
theorem finprod_offAt_t (a b : Fin n) (c : f.graph.E → Fin n) :
    ∏ᶠ v, offAt {f.t} (fun v ↦ vertexWeight R a b (f.graph.colourAt c v)) v =
      boole R (c f.firstEdge = a) * f.innerProd R c := by
  refine (prod_eq_mul_mul_prod_offAt f.s_ne_t _
    (fun v ↦ innerWeight R (f.graph.colourAt c v))
    fun v hs ht ↦ (offAt_of_notMem {f.t} _ ht).trans (f.vertexWeight_of_ne R a b c hs ht)).trans ?_
  rw [offAt_of_notMem {f.t} _ f.s_ne_t, offAt_of_mem {f.t} _ rfl, f.vertexWeight_s R a b c,
    mul_one]
  rfl

/-- For a colouring `c` of a relative graph, the product of the weights of the vertices other than
the source is the indicator of `c f.lastEdge = b` times `f.innerProd R c`. -/
theorem finprod_offAt_s (a b : Fin n) (c : f.graph.E → Fin n) :
    ∏ᶠ v, offAt {f.s} (fun v ↦ vertexWeight R a b (f.graph.colourAt c v)) v =
      boole R (c f.lastEdge = b) * f.innerProd R c := by
  refine (prod_eq_mul_mul_prod_offAt f.s_ne_t _
    (fun v ↦ innerWeight R (f.graph.colourAt c v))
    fun v hs ht ↦ (offAt_of_notMem {f.s} _ hs).trans (f.vertexWeight_of_ne R a b c hs ht)).trans ?_
  rw [offAt_of_mem {f.s} _ rfl, offAt_of_notMem {f.s} _ f.s_ne_t.symm, f.vertexWeight_t R a b c,
    one_mul]
  rfl

/-- The tensor evaluation of a relative graph: the sum over the colourings with the colour `a` on
the first edge and the colour `b` on the last edge of the product of the weights of the inner
vertices, times `n` for every loop. -/
theorem stateSum_eq (a b : Fin n) :
    stateSum R f.graph a b = (n : R) ^ Nat.card f.graph.L * ∑ᶠ c : f.graph.E → Fin n,
      boole R (c f.firstEdge = a) * boole R (c f.lastEdge = b) * f.innerProd R c := by
  unfold stateSum
  exact congrArg _ (finsum_congr fun c ↦ f.finprod_vertexWeight R a b c)

variable {f} in
/-- **The tensor evaluation is multiplicative for the stacking product**: the evaluation of a
stacking product of `f` below `g` is the matrix product of the evaluations of `f` and `g`. -/
theorem stateSum_of_isStackingOf {g h : RelGraphRep X x₀ n} (hst : IsStackingOf f g h)
    (a b : Fin n) :
    stateSum R h.graph a b = ∑ k, stateSum R f.graph a k * stateSum R g.graph k b := by
  classical
  have H1 : ∀ e : f.graph.E ⊕ g.graph.E, Sum.map f.graph.src g.graph.src e ∈
      ({.inl f.t, .inr g.s} : Set (f.graph.V ⊕ g.graph.V)) →
      ∃ e', Sum.map f.graph.tgt g.graph.tgt e' = .inl f.t ∧
        Sum.map f.graph.src g.graph.src e = .inr g.s := by
    rintro (e | e) (he | he)
    · exact absurd (Sum.inl_injective he) (f.isGnPrime.sink.2 e)
    · exact absurd he Sum.inl_ne_inr
    · exact absurd he Sum.inr_ne_inl
    · exact ⟨.inl f.lastEdge, congrArg Sum.inl f.tgt_lastEdge, he⟩
  have H2 : ∀ e : f.graph.E ⊕ g.graph.E, Sum.map f.graph.tgt g.graph.tgt e ∈
      ({.inl f.t, .inr g.s} : Set (f.graph.V ⊕ g.graph.V)) →
      ∃ e', Sum.map f.graph.tgt g.graph.tgt e = .inl f.t ∧
        Sum.map f.graph.src g.graph.src e' = .inr g.s := by
    rintro (e | e) (he | he)
    · exact ⟨.inr g.firstEdge, he, congrArg Sum.inr g.src_firstEdge⟩
    · exact absurd he Sum.inl_ne_inr
    · exact absurd he Sum.inr_ne_inl
    · exact absurd (Sum.inr_injective he) (g.isGnPrime.source.2 e)
  have hreg : stateSum R h.graph a b =
      (n : R) ^ Nat.card (f.graph.L ⊕ g.graph.L) * ∑ᶠ c : f.graph.E ⊕ g.graph.E → Fin n,
        boole R (∀ e e', Sum.map f.graph.tgt g.graph.tgt e = .inl f.t ∧
          Sum.map f.graph.src g.graph.src e' = .inr g.s → c e = c e') *
        ∏ᶠ v : f.graph.V ⊕ g.graph.V, offAt {.inl f.t, .inr g.s}
          (fun v ↦ vertexWeight R a b ((f.graph.sum g.graph).colourAt c v)) v :=
    sum_colourAt_of_isRegluing hst H1 H2 (vertexWeight R a b)
  have hJ : ∀ c : f.graph.E ⊕ g.graph.E → Fin n,
      (∀ e e', Sum.map f.graph.tgt g.graph.tgt e = .inl f.t ∧
        Sum.map f.graph.src g.graph.src e' = .inr g.s → c e = c e') ↔
      c (.inl f.lastEdge) = c (.inr g.firstEdge) := by
    intro c
    constructor
    · intro h
      exact h _ _ ⟨congrArg Sum.inl f.tgt_lastEdge, congrArg Sum.inr g.src_firstEdge⟩
    · rintro h (e | e) (e' | e') ⟨h1, h2⟩
      · exact absurd h2 Sum.inl_ne_inr
      · rw [eq_lastEdge (Sum.inl_injective h1), eq_firstEdge (Sum.inr_injective h2)]
        exact h
      · exact absurd h1 Sum.inr_ne_inl
      · exact absurd h1 Sum.inr_ne_inl
  have hprod : ∀ c : f.graph.E ⊕ g.graph.E → Fin n,
      ∏ᶠ v : f.graph.V ⊕ g.graph.V, offAt {.inl f.t, .inr g.s}
        (fun v ↦ vertexWeight R a b ((f.graph.sum g.graph).colourAt c v)) v =
      boole R ((c ∘ Sum.inl) f.firstEdge = a) * f.innerProd R (c ∘ Sum.inl) *
        (boole R ((c ∘ Sum.inr) g.lastEdge = b) * g.innerProd R (c ∘ Sum.inr)) := by
    intro c
    have hpt : ∀ v : f.graph.V ⊕ g.graph.V, offAt {.inl f.t, .inr g.s}
        (fun v ↦ vertexWeight R a b ((f.graph.sum g.graph).colourAt c v)) v =
        Sum.elim
          (fun v ↦ offAt {f.t} (fun v ↦ vertexWeight R a b (f.graph.colourAt (c ∘ Sum.inl) v)) v)
          (fun v ↦ offAt {g.s} (fun v ↦ vertexWeight R a b (g.graph.colourAt (c ∘ Sum.inr) v)) v)
          v := by
      rintro (v | v)
      · change _ = offAt {f.t} (fun v ↦ vertexWeight R a b (f.graph.colourAt (c ∘ Sum.inl) v)) v
        by_cases hv : v = f.t
        · exact (offAt_of_mem ({Sum.inl f.t, Sum.inr g.s} : Set (f.graph.V ⊕ g.graph.V)) _
            (Or.inl (congrArg Sum.inl hv))).trans (offAt_of_mem {f.t} _ hv).symm
        · exact (offAt_of_notMem ({Sum.inl f.t, Sum.inr g.s} : Set (f.graph.V ⊕ g.graph.V)) _
            fun hm ↦ hm.elim (fun h ↦ hv (Sum.inl_injective h)) Sum.inl_ne_inr).trans
              ((congrArg (vertexWeight R a b) (colourAt_sum_inl f.graph g.graph c v)).trans
                (offAt_of_notMem {f.t}
                  (fun v ↦ vertexWeight R a b (f.graph.colourAt (c ∘ Sum.inl) v)) hv).symm)
      · change _ = offAt {g.s} (fun v ↦ vertexWeight R a b (g.graph.colourAt (c ∘ Sum.inr) v)) v
        by_cases hv : v = g.s
        · exact (offAt_of_mem ({Sum.inl f.t, Sum.inr g.s} : Set (f.graph.V ⊕ g.graph.V)) _
            (Or.inr (congrArg Sum.inr hv))).trans (offAt_of_mem {g.s} _ hv).symm
        · exact (offAt_of_notMem ({Sum.inl f.t, Sum.inr g.s} : Set (f.graph.V ⊕ g.graph.V)) _
            fun hm ↦ hm.elim Sum.inr_ne_inl fun h ↦ hv (Sum.inr_injective h)).trans
              ((congrArg (vertexWeight R a b) (colourAt_sum_inr f.graph g.graph c v)).trans
                (offAt_of_notMem {g.s}
                  (fun v ↦ vertexWeight R a b (g.graph.colourAt (c ∘ Sum.inr) v)) hv).symm)
    exact (finprod_congr hpt).trans ((finprod_sum_elim _ _).trans
      (congrArg₂ (· * ·) (f.finprod_offAt_t R a b _) (g.finprod_offAt_s R a b _)))
  have halg : ∀ (x y : Fin n) (p q u w : R),
      boole R (x = y) * (p * u * (q * w)) =
        ∑ k, p * boole R (x = k) * u * (boole R (y = k) * q * w) := by
    intro x y p q u w
    rw [← sum_boole_mul_boole (R := R) x y, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hterm : ∀ c : f.graph.E ⊕ g.graph.E → Fin n,
      boole R (∀ e e', Sum.map f.graph.tgt g.graph.tgt e = .inl f.t ∧
          Sum.map f.graph.src g.graph.src e' = .inr g.s → c e = c e') *
        ∏ᶠ v : f.graph.V ⊕ g.graph.V, offAt {.inl f.t, .inr g.s}
          (fun v ↦ vertexWeight R a b ((f.graph.sum g.graph).colourAt c v)) v =
      ∑ k, boole R ((c ∘ Sum.inl) f.firstEdge = a) * boole R ((c ∘ Sum.inl) f.lastEdge = k) *
          f.innerProd R (c ∘ Sum.inl) *
        (boole R ((c ∘ Sum.inr) g.firstEdge = k) * boole R ((c ∘ Sum.inr) g.lastEdge = b) *
          g.innerProd R (c ∘ Sum.inr)) :=
    fun c ↦ (congrArg₂ (· * ·) (boole_congr (hJ c)) (hprod c)).trans (halg _ _ _ _ _ _)
  have step1 : stateSum R h.graph a b =
      (n : R) ^ Nat.card (f.graph.L ⊕ g.graph.L) * ∑ᶠ c : f.graph.E ⊕ g.graph.E → Fin n,
        ∑ k, boole R ((c ∘ Sum.inl) f.firstEdge = a) * boole R ((c ∘ Sum.inl) f.lastEdge = k) *
            f.innerProd R (c ∘ Sum.inl) *
          (boole R ((c ∘ Sum.inr) g.firstEdge = k) * boole R ((c ∘ Sum.inr) g.lastEdge = b) *
            g.innerProd R (c ∘ Sum.inr)) :=
    hreg.trans (congrArg _ (finsum_congr hterm))
  have := Fintype.ofFinite f.graph.E
  have := Fintype.ofFinite g.graph.E
  rw [step1, finsum_eq_sum_of_fintype, Nat.card_sum, pow_add]
  have hsplit := (Equiv.sumArrowEquivProdArrow f.graph.E g.graph.E (Fin n)).sum_comp
    fun p : (f.graph.E → Fin n) × (g.graph.E → Fin n) ↦
      ∑ k, boole R (p.1 f.firstEdge = a) * boole R (p.1 f.lastEdge = k) * f.innerProd R p.1 *
        (boole R (p.2 g.firstEdge = k) * boole R (p.2 g.lastEdge = b) * g.innerProd R p.2)
  refine (congrArg _ (hsplit.trans (Fintype.sum_prod_type _))).trans ?_
  have hk : ∀ k, stateSum R f.graph a k * stateSum R g.graph k b =
      (n : R) ^ Nat.card f.graph.L * (n : R) ^ Nat.card g.graph.L *
        ∑ c₁ : f.graph.E → Fin n, ∑ c₂ : g.graph.E → Fin n,
          boole R (c₁ f.firstEdge = a) * boole R (c₁ f.lastEdge = k) * f.innerProd R c₁ *
            (boole R (c₂ g.firstEdge = k) * boole R (c₂ g.lastEdge = b) * g.innerProd R c₂) := by
    intro k
    rw [f.stateSum_eq R a k, g.stateSum_eq R k b, finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_fintype,
      ← Finset.sum_mul_sum]
    ring
  rw [Finset.sum_congr rfl fun k _ ↦ hk k, ← Finset.mul_sum]
  refine congrArg _ ?_
  exact (Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_comm).trans Finset.sum_comm

end RelGraphRep

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {n : ℕ} (R : Type v) [CommRing R]

/-- **The tensor evaluation satisfies the skein relations**: the evaluation of the base of a
family of skein related relative graphs is the signed sum of the evaluations of the graphs of
the family. -/
theorem stateSum_of_relSkeinFamily (F : RelSkeinFamily X x₀ n) (a b : Fin n) :
    stateSum R F.base.graph a b =
      ∑ τ : Equiv.Perm (Fin n), (Equiv.Perm.sign τ : ℤ) • stateSum R (F.term τ).graph a b := by
  classical
  have hn : n ≠ 1 := by
    rintro rfl
    have h := F.map_eq
    rw [F.base.isGnPrime.source_unique _ F.isSource, F.base.isGnPrime.sink_unique _ F.isSink,
      F.base.map_s, F.base.map_t] at h
    exact zero_ne_one (congrArg Prod.snd h)
  obtain ⟨out, hout, hout', hcolw⟩ := exists_numbering (n := n) false F.isSource.1 F.isSource.2
  obtain ⟨inn, hinn, hinn', hcolv⟩ := exists_numbering (n := n) true F.isSink.1 F.isSink.2
  have hJ : ∀ (τ : Equiv.Perm (Fin n)) (c : F.base.graph.E → Fin n),
      (∀ e e', (ofMap F.base.graph F.base.map).couponJoins n τ F.w F.v e e' → c e = c e') ↔
        ∀ i, c (inn i) = c (out (τ i)) := by
    intro τ c
    constructor
    · intro h i
      exact h _ _ ⟨(hinn i).1, (hout (τ i)).1, i, (hinn i).2, (hout (τ i)).2⟩
    · rintro h e e' ⟨h1, h2, i, h3, h4⟩
      obtain ⟨i₁, rfl⟩ := hinn' e h1
      obtain ⟨i₂, rfl⟩ := hout' e' h2
      have e1 : i₁ = i := Fin.ext (Nat.succ_injective ((hinn i₁).2.symm.trans h3))
      have e2 : i₂ = τ i := Fin.ext (Nat.succ_injective ((hout i₂).2.symm.trans h4))
      rw [e1, e2]
      exact h i
  have hterm : ∀ τ : Equiv.Perm (Fin n), stateSum R (F.term τ).graph a b =
      (n : R) ^ Nat.card F.base.graph.L * ∑ᶠ c : F.base.graph.E → Fin n,
        boole R (∀ i, c (inn i) = c (out (τ i))) *
          ∏ᶠ u : F.base.graph.V, offAt {F.w, F.v}
            (fun u ↦ vertexWeight R a b (F.base.graph.colourAt c u)) u := by
    intro τ
    have H1 : ∀ e, F.base.graph.src e ∈ ({F.w, F.v} : Set F.base.graph.V) →
        ∃ e', (ofMap F.base.graph F.base.map).couponJoins n τ F.w F.v e' e := by
      rintro e (he | he)
      · obtain ⟨i, rfl⟩ := hout' e he
        refine ⟨inn (τ.symm i), (hinn _).1, he, τ.symm i, (hinn _).2, ?_⟩
        rw [τ.apply_symm_apply]
        exact (hout i).2
      · exact absurd he (F.isSink.2 e)
    have H2 : ∀ e, F.base.graph.tgt e ∈ ({F.w, F.v} : Set F.base.graph.V) →
        ∃ e', (ofMap F.base.graph F.base.map).couponJoins n τ F.w F.v e e' := by
      rintro e (he | he)
      · exact absurd he (F.isSource.2 e)
      · obtain ⟨i, rfl⟩ := hinn' e he
        exact ⟨out (τ i), he, (hout _).1, i, (hinn i).2, (hout _).2⟩
    refine (sum_colourAt_of_isRegluing (F.isRegluing τ) H1 H2 (vertexWeight R a b)).trans ?_
    exact congrArg _ (finsum_congr fun c ↦ congrArg (· * _) (boole_congr (hJ τ c)))
  have hbase : ∀ c : F.base.graph.E → Fin n,
      ∏ᶠ u, vertexWeight R a b (F.base.graph.colourAt c u) =
        ∑ τ : Equiv.Perm (Fin n), (Equiv.Perm.sign τ : ℤ) •
          (boole R (∀ i, c (inn i) = c (out (τ i))) *
            ∏ᶠ u : F.base.graph.V, offAt {F.w, F.v}
              (fun u ↦ vertexWeight R a b (F.base.graph.colourAt c u)) u) := by
    intro c
    rw [prod_eq_mul_mul_prod_offAt F.ne _ _ fun _ _ _ ↦ rfl, hcolw c, hcolv c,
      vertexWeight_range R a b hn false fun i ↦ c (out i),
      vertexWeight_range R a b hn true fun i ↦ c (inn i), det_boole_mul_det_boole,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun τ _ ↦ smul_mul_assoc _ _ _
  have := Fintype.ofFinite F.base.graph.E
  unfold stateSum at hterm ⊢
  rw [finsum_congr hbase, finsum_eq_sum_of_fintype, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [hterm τ, finsum_eq_sum_of_fintype, ← Finset.smul_sum, mul_smul_comm]

namespace RelGraphRep

/-- The tensor evaluation of a relative graph with one edge and no vertex other than its source
and its sink: `n` to the number of loops on the diagonal. -/
theorem stateSum_of_forall_eq (f : RelGraphRep X x₀ n) (hV : ∀ v, v = f.s ∨ v = f.t)
    (hE : ∀ e, e = f.firstEdge) (a b : Fin n) :
    stateSum R f.graph a b = (n : R) ^ Nat.card f.graph.L * boole R (a = b) := by
  classical
  have := Fintype.ofFinite f.graph.E
  rw [f.stateSum_eq R a b, finsum_eq_sum_of_fintype]
  refine congrArg _ ?_
  let e : (f.graph.E → Fin n) ≃ Fin n :=
    ⟨fun c ↦ c f.firstEdge, fun k _ ↦ k, fun c ↦ funext fun x ↦ by rw [hE x], fun k ↦ rfl⟩
  refine ((Finset.sum_congr rfl fun c _ ↦ ?_).trans
    (e.sum_comp fun k ↦ boole R (a = k) * boole R (b = k))).trans (sum_boole_mul_boole a b)
  have hI : f.innerProd R c = 1 :=
    finprod_eq_one_of_forall_eq_one fun v ↦ offAt_of_mem {f.s, f.t} _ (hV v)
  rw [hI, mul_one, hE f.lastEdge]
  exact congrArg₂ (· * ·) (boole_congr eq_comm) (boole_congr eq_comm)

end RelGraphRep

/-- The tensor evaluation of a class of relative graphs with trivial holonomy, as a matrix: the
entry `(a, b)` is the signed number of the colourings of the edges by `n` colours with the colour
`a` on the first edge and the colour `b` on the last edge, times `n` for every loop. -/
def RelGraphIn.stateMatrix (c : RelGraphIn X x₀ n) : Matrix (Fin n) (Fin n) R :=
  Quot.lift (fun f : RelGraphRep X x₀ n ↦
      (Matrix.of fun a b ↦ stateSum R f.graph a b : Matrix (Fin n) (Fin n) R))
    (fun _ _ ⟨φ, _⟩ ↦ congrArg Matrix.of (funext fun a ↦ funext fun b ↦ stateSum_iso R φ a b)) c

/-- If `h` is a stacking product of `f` and `g`, the state matrix of the class of `h` is the product
of the state matrices of the classes of `f` and `g`. -/
theorem RelGraphIn.stateMatrix_of_isStackingOf {f g h : RelGraphRep X x₀ n}
    (hst : IsStackingOf f g h) :
    RelGraphIn.stateMatrix R (Quot.mk _ h) =
      RelGraphIn.stateMatrix R (Quot.mk _ f) * RelGraphIn.stateMatrix R (Quot.mk _ g) := by
  ext a b
  rw [Matrix.mul_apply]
  exact RelGraphRep.stateSum_of_isStackingOf R hst a b

/-- The state matrix of the base of a relative skein family `F` is the sum over the permutations `τ`
of the sign of `τ` times the state matrix of `F.term τ`. -/
theorem RelGraphIn.stateMatrix_of_relSkeinFamily (F : RelSkeinFamily X x₀ n) :
    RelGraphIn.stateMatrix R (Quot.mk _ F.base) = ∑ τ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign τ : ℤ) • RelGraphIn.stateMatrix R (Quot.mk _ (F.term τ)) := by
  ext a b
  rw [Matrix.sum_apply]
  exact stateSum_of_relSkeinFamily R F a b

/-- The state matrix of a relative graph whose only vertices are its source and its sink and whose
only edge is its first edge is `n ^ Nat.card f.graph.L` times the identity matrix. -/
theorem RelGraphIn.stateMatrix_of_forall_eq (f : RelGraphRep X x₀ n) (hV : ∀ v, v = f.s ∨ v = f.t)
    (hE : ∀ e, e = f.firstEdge) :
    RelGraphIn.stateMatrix R (Quot.mk _ f) =
      (n : R) ^ Nat.card f.graph.L • (1 : Matrix (Fin n) (Fin n) R) := by
  ext a b
  refine (f.stateSum_of_forall_eq R hV hE a b).trans ?_
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hab : a = b
  · rw [boole_of_true hab, if_pos hab]
  · rw [boole_of_false hab, if_neg hab]

/-- The tensor evaluation of the single edge along a loop is the identity matrix. -/
theorem RelGraphIn.stateMatrix_edgeGraph (γ : FundamentalGroup.Concat X x₀) :
    RelGraphIn.stateMatrix R (edgeGraph n γ) = 1 := by
  refine (RelGraphIn.stateMatrix_of_forall_eq R _
    (fun v ↦ by cases v; exacts [Or.inl rfl, Or.inr rfl]) fun _ ↦ rfl).trans ?_
  change (n : R) ^ Nat.card Empty • (1 : Matrix (Fin n) (Fin n) R) = 1
  rw [Nat.card_of_isEmpty, pow_zero, one_smul]

/-- The tensor evaluation of the single edge with a loop is `n` times the identity matrix. -/
theorem RelGraphIn.stateMatrix_edgeLoopGraph (γ : FundamentalGroup.Concat X x₀) :
    RelGraphIn.stateMatrix R (edgeLoopGraph n γ) = (n : Matrix (Fin n) (Fin n) R) := by
  refine (RelGraphIn.stateMatrix_of_forall_eq R _
    (fun v ↦ by cases v; exacts [Or.inl rfl, Or.inr rfl]) fun _ ↦ rfl).trans ?_
  change (n : R) ^ Nat.card Unit • (1 : Matrix (Fin n) (Fin n) R) = _
  rw [Nat.card_unique, pow_one, Nat.cast_smul_eq_nsmul, nsmul_one]

/-- The tensor evaluation with trivial holonomy as an algebra map from the relative graph algebra
to the matrices of size `n`. -/
def stateHom (R : Type v) [CommRing R] (n : ℕ) (x₀ : X) :
    RelGraphAlgebra X R n x₀ →ₐ[R] Matrix (Fin n) (Fin n) R :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun c : RelGraphIn X x₀ n ↦ c.stateMatrix R, by
    have hι : ∀ c : RelGraphIn X x₀ n,
        FreeAlgebra.lift R (fun c : RelGraphIn X x₀ n ↦ c.stateMatrix R) (FreeAlgebra.ι R c) =
          c.stateMatrix R := fun c ↦ FreeAlgebra.lift_ι_apply _ _
    rintro p q (⟨f, g, h, hst, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact (hι _).trans ((RelGraphIn.stateMatrix_of_isStackingOf R hst).trans
        ((congrArg₂ (· * ·) (hι _) (hι _)).symm.trans (map_mul (FreeAlgebra.lift R _) _ _).symm))
    · exact (hι _).trans ((RelGraphIn.stateMatrix_edgeGraph R 1).trans
        (map_one (FreeAlgebra.lift R _)).symm)⟩

/-- The algebra map `stateHom R n x₀` sends the generator of a class `c` of relative graphs to the
state matrix of `c`. -/
theorem stateHom_of (R : Type v) [CommRing R] (n : ℕ) (x₀ : X) (c : RelGraphIn X x₀ n) :
    stateHom R n x₀ (RelGraphAlgebra.of X R n x₀ c) = c.stateMatrix R := by
  rw [stateHom, RelGraphAlgebra.of, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- The tensor evaluation with trivial holonomy as an algebra map from the relative skein algebra
to the matrices of size `n`: the class of a relative graph goes to the matrix whose entry `(a, b)`
is the signed number of the colourings of the edges by `n` colours with the colour `a` on the
first edge and the colour `b` on the last edge, times `n` for every loop. -/
def stateEval (R : Type v) [CommRing R] (n : ℕ) (x₀ : X) :
    RelGraphSkeinAlgebra X R n x₀ →ₐ[R] Matrix (Fin n) (Fin n) R :=
  RingQuot.liftAlgHom R ⟨stateHom R n x₀, by
    rintro p q (⟨F, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact (stateHom_of R n x₀ _).trans ((RelGraphIn.stateMatrix_of_relSkeinFamily R F).trans
        ((Finset.sum_congr rfl fun τ _ ↦ ((map_zsmul (stateHom R n x₀) _ _).trans
          (congrArg _ (stateHom_of R n x₀ _))).symm).trans (map_sum (stateHom R n x₀) _ _).symm))
    · exact (stateHom_of R n x₀ _).trans ((RelGraphIn.stateMatrix_edgeLoopGraph R 1).trans
        (map_natCast (stateHom R n x₀) n).symm)⟩

/-- The algebra map `stateEval R n x₀` sends the generator of a class `c` of relative graphs to the
state matrix of `c`. -/
theorem stateEval_of (R : Type v) [CommRing R] (n : ℕ) (x₀ : X) (c : RelGraphIn X x₀ n) :
    stateEval R n x₀ (RelGraphSkeinAlgebra.of X R n x₀ c) = c.stateMatrix R := by
  rw [stateEval, RelGraphSkeinAlgebra.of, RingQuot.liftAlgHom_mkAlgHom_apply, stateHom_of]

end Skein

end
