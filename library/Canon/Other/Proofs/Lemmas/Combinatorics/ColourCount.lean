import Canon.Other.Proofs.Lemmas.Combinatorics.EdgeContraction
import Canon.Other.Proofs.Lemmas.LinearAlgebra.RankOneFinite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Logic.Relation

/-!
# Counting the colourings of a graph by multiplicities

A system of colours has characters in an algebra, a duality and, for each finite family of colours,
the number of times the trivial colour occurs in it. A colouring of the edges of a finite graph then
has a number of states, the product over the vertices. The total grows polynomially in the level,
contracting an edge that is no loop only rescales the level, and it is monotone in the first Betti
number, so connected graphs of no larger Betti number have no faster growing counts.

## Main definitions

* `Canon.ColourCount`: the system of colours.
* `Canon.ColourCount.stateCount`: the number of states of a graph at a level.

## Main statements

* `Canon.ColourCount.exists_frequently_stateCount_le`
-/

noncomputable section

open Finset Relation Canon.EdgeContraction

namespace Canon

universe u v w

/-- Colours with levels, a duality, characters in an algebra over a commutative ring of
characteristic zero, a functional on it and the numbers this functional takes on products of
characters. -/
structure ColourCount (Λ : Type u) (B : Type v) [CommRing B] [CharZero B] (A : Type w) [CommRing A]
    [Algebra B A] where
  /-- The character of a colour. -/
  char : Λ → A
  /-- The dual colour. -/
  dual : Λ → Λ
  /-- The colours of a level. -/
  colours : ℕ → Finset Λ
  /-- The trivial colour. -/
  trivialColour : Λ
  /-- The multiplicity of the trivial colour. -/
  mult : A →ₗ[B] B
  /-- The number of occurrences of the trivial colour in a family. -/
  count : Multiset Λ → ℕ
  /-- The dimension. -/
  dim : A →ₐ[B] B
  /-- The dimension of a colour. -/
  size : Λ → ℕ
  colours_mono : Monotone colours
  trivial_mem : ∀ N, trivialColour ∈ colours N
  char_trivial : char trivialColour = 1
  dual_mem : ∀ {N a}, a ∈ colours N → dual a ∈ colours N
  dual_dual : ∀ {N a}, a ∈ colours N → dual (dual a) = a
  dual_trivial : dual trivialColour = trivialColour
  mult_char_mul : ∀ {N a b}, a ∈ colours N → b ∈ colours N →
    open Classical in mult (char a * char b) = if b = dual a then 1 else 0
  count_eq : ∀ {N} (s : Multiset Λ), (∀ a ∈ s, a ∈ colours N) →
    (count s : B) = mult (s.map char).prod
  mul_mem_span : ∀ {N M a b}, a ∈ colours N → b ∈ colours M →
    char a * char b ∈ Submodule.span B (char '' (colours (N + M) : Set Λ))
  dim_char : ∀ {N a}, a ∈ colours N → dim (char a) = (size a : B)
  exists_polynomial_bound : ∃ c p : ℕ, ∀ N, (colours N).card ≤ (c * (N + 1)) ^ p ∧
    ∀ a ∈ colours N, 1 ≤ size a ∧ size a ≤ (c * (N + 1)) ^ p

namespace ColourCount

variable {Λ : Type u} {B : Type v} [CommRing B] [CharZero B] {A : Type w} [CommRing A] [Algebra B A]
  (S : ColourCount Λ B A) {N M : ℕ}

/-- The trivial colour occurs once in the empty family. -/
theorem count_zero : S.count 0 = 1 := by
  classical
  have h := S.count_eq (N := 0) 0 (by simp)
  have h' := S.mult_char_mul (S.trivial_mem 0) (S.trivial_mem 0)
  rw [S.char_trivial, mul_one, if_pos S.dual_trivial.symm] at h'
  simp only [Multiset.map_zero, Multiset.prod_zero, h'] at h
  exact_mod_cast h

/-- A product of colours of level `N` lies in the span of the colours of level `card * N`. -/
theorem prod_mem_span (s : Multiset Λ) (hs : ∀ a ∈ s, a ∈ S.colours N) :
    (s.map S.char).prod ∈ Submodule.span B (S.char '' (S.colours
      (Multiset.card s * N) : Set Λ)) := by
  induction s using Multiset.induction_on with
  | empty => exact Submodule.subset_span ⟨_, S.trivial_mem _, by simp [S.char_trivial]⟩
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have hp := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Nat.succ_mul]
    refine (Submodule.span_le.2 ?_ : Submodule.span B _ ≤
      (Submodule.span B (S.char '' (S.colours (Multiset.card s * N + N) : Set Λ))).comap
        (LinearMap.mulLeft B (S.char a))) hp
    rintro _ ⟨b, hb, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply, mul_comm (S.char a)]
    exact S.mul_mem_span hb ha

/-- A product is the combination of the colours with the numbers of times their duals pair
with it. -/
theorem prod_eq_sum (t : Multiset Λ) (ht : ∀ a ∈ t, a ∈ S.colours N)
    (hM : Multiset.card t * N ≤ M) (hN : N ≤ M) :
    (t.map S.char).prod = ∑ c ∈ S.colours M, (S.count (S.dual c ::ₘ t) : B) • S.char c := by
  classical
  obtain ⟨y, hy⟩ := (Submodule.mem_span_image_finset_iff_exists_fun B).1
    (Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 (S.colours_mono hM)))
      (S.prod_mem_span t ht))
  rw [← hy, ← Finset.sum_coe_sort (S.colours M)]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  have hmem : ∀ a ∈ S.dual c.1 ::ₘ t, a ∈ S.colours M := fun a ha => by
    rcases Multiset.mem_cons.1 ha with rfl | ha
    exacts [S.dual_mem c.2, S.colours_mono hN (ht a ha)]
  rw [S.count_eq _ hmem, Multiset.map_cons, Multiset.prod_cons, ← hy, Finset.mul_sum, map_sum,
    Finset.sum_eq_single c]
  · rw [mul_smul_comm, map_smul, S.mult_char_mul (S.dual_mem c.2) c.2,
      if_pos (S.dual_dual c.2).symm, smul_eq_mul, mul_one]
  · intro c' _ hne
    rw [mul_smul_comm, map_smul, S.mult_char_mul (S.dual_mem c.2) c'.2, if_neg, smul_zero]
    exact fun h => hne (Subtype.ext (h.trans (S.dual_dual c.2)))
  · exact fun h => absurd (Finset.mem_univ c) h

/-- Gluing two families along one colour. -/
theorem sum_count_mul_eq (s t : Multiset Λ) (hs : ∀ a ∈ s, a ∈ S.colours M)
    (ht : ∀ a ∈ t, a ∈ S.colours N) (hM : Multiset.card t * N ≤ M) (hN : N ≤ M) :
    ∑ a ∈ S.colours M, S.count (S.dual a ::ₘ s) * S.count (a ::ₘ t) = S.count (s + t) := by
  classical
  refine Nat.cast_injective (R := B) ?_
  push_cast
  rw [S.count_eq (N := M) (s + t) fun a ha => (Multiset.mem_add.1 ha).elim (hs a)
      fun h => S.colours_mono hN (ht a h), Multiset.map_add, Multiset.prod_add,
    S.prod_eq_sum t ht hM hN, Finset.mul_sum, map_sum]
  refine Finset.sum_nbij' S.dual S.dual (fun a ha => S.dual_mem ha) (fun a ha => S.dual_mem ha)
    (fun a ha => S.dual_dual ha) (fun a ha => S.dual_dual ha) fun a ha => ?_
  rw [S.dual_dual ha, mul_smul_comm, map_smul, smul_eq_mul, mul_comm (S.count (a ::ₘ t) : B),
    S.count_eq (N := M) (S.dual a ::ₘ s) fun b hb => by
      rcases Multiset.mem_cons.1 hb with rfl | hb
      exacts [S.dual_mem ha, hs b hb], Multiset.map_cons, Multiset.prod_cons,
    mul_comm (s.map S.char).prod]

/-- Gluing along some of the colours gives at most the whole. -/
theorem sum_count_mul_le (s t : Multiset Λ) (hs : ∀ a ∈ s, a ∈ S.colours N)
    (ht : ∀ a ∈ t, a ∈ S.colours N) :
    ∑ a ∈ S.colours N, S.count (S.dual a ::ₘ s) * S.count (a ::ₘ t) ≤ S.count (s + t) := by
  have hM : N ≤ Multiset.card t * N + N := Nat.le_add_left _ _
  rw [← S.sum_count_mul_eq s t (fun a ha => S.colours_mono hM (hs a ha)) ht
    (Nat.le_add_right _ _) hM]
  exact Finset.sum_le_sum_of_subset (S.colours_mono hM)

/-- The number of occurrences of the trivial colour is at most the product of the dimensions. -/
theorem count_le_prod_size (s : Multiset Λ) (hs : ∀ a ∈ s, a ∈ S.colours N) :
    S.count s ≤ (s.map S.size).prod := by
  classical
  have hM : N ≤ Multiset.card s * N + N := Nat.le_add_left _ _
  have e := congrArg S.dim (S.prod_eq_sum s hs (Nat.le_add_right _ _) hM)
  rw [map_multiset_prod, Multiset.map_map, map_sum] at e
  have e' : (((s.map S.size).prod : ℕ) : B) = ((∑ c ∈ S.colours (Multiset.card s * N + N),
      S.count (S.dual c ::ₘ s) * S.size c : ℕ) : B) := by
    rw [Nat.cast_multiset_prod, Multiset.map_map, Nat.cast_sum]
    refine Eq.trans ?_ (e.trans (Finset.sum_congr rfl fun c hc => ?_))
    · exact congrArg Multiset.prod (Multiset.map_congr rfl fun a ha => (S.dim_char (hs a ha)).symm)
    · rw [map_smul, S.dim_char hc, smul_eq_mul, Nat.cast_mul]
  have h0 : S.count s ≤ S.count (S.dual S.trivialColour ::ₘ s) * S.size S.trivialColour := by
    have h1 : S.size S.trivialColour = 1 := Nat.cast_injective (R := B) (by
      rw [← S.dim_char (S.trivial_mem 0), S.char_trivial, map_one, Nat.cast_one])
    rw [h1, mul_one]
    refine le_of_eq (Nat.cast_injective (R := B) ?_)
    rw [S.dual_trivial, S.count_eq (N := N) s hs, S.count_eq (N := N) (S.trivialColour ::ₘ s)
      (fun a ha => by
      rcases Multiset.mem_cons.1 ha with rfl | ha
      exacts [S.trivial_mem N, hs a ha]), Multiset.map_cons, Multiset.prod_cons, S.char_trivial,
      one_mul]
  exact h0.trans ((Finset.single_le_sum (f := fun c => S.count (S.dual c ::ₘ s) * S.size c)
    (fun _ _ => Nat.zero_le _) (S.trivial_mem _)).trans_eq (Nat.cast_injective e').symm)

section Graph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The colours at a vertex, the second end of an edge carrying its colour and the first its
dual. -/
def vertexColours (endPoint : E × Bool → V) (c : E → Λ) (v : V) : Multiset Λ :=
  (univ.filter fun x : E × Bool => endPoint x = v).val.map
    fun x => bif x.2 then c x.1 else S.dual (c x.1)

/-- The number of states of a graph at a level. -/
def stateCount (endPoint : E × Bool → V) (N : ℕ) : ℕ :=
  ∑ c : E → S.colours N, ∏ v, S.count (S.vertexColours endPoint (fun e => c e) v)

omit [Fintype V] [DecidableEq E] in
theorem mem_colours_of_mem_vertexColours (endPoint : E × Bool → V) (c : E → S.colours N) (v : V)
    {a : Λ} (ha : a ∈ S.vertexColours endPoint (fun e => c e) v) : a ∈ S.colours N := by
  simp only [vertexColours, Multiset.mem_map] at ha
  obtain ⟨⟨e, _ | _⟩, -, rfl⟩ := ha
  exacts [S.dual_mem (c e).2, (c e).2]

omit [Fintype V] [DecidableEq E] in
theorem card_vertexColours_le (endPoint : E × Bool → V) (c : E → Λ) (v : V) :
    Multiset.card (S.vertexColours endPoint c v) ≤ 2 * Fintype.card E := by
  classical
  rw [vertexColours, Multiset.card_map, ← Finset.card_def]
  refine (Finset.card_le_univ _).trans ?_
  simp [Fintype.card_prod, mul_comm]

/-- Every graph has at least the trivial state. -/
theorem one_le_stateCount (endPoint : E × Bool → V) (N : ℕ) : 1 ≤ S.stateCount endPoint N := by
  classical
  refine le_trans ?_ (single_le_sum (fun c _ => Nat.zero_le _)
    (mem_univ fun _ => (⟨S.trivialColour, S.trivial_mem N⟩ : S.colours N)))
  refine Finset.one_le_prod' fun v _ => le_of_eq (Nat.cast_injective (R := B) ?_)
  rw [S.count_eq (N := N) _ fun a ha => S.mem_colours_of_mem_vertexColours _ _ v ha]
  have h := S.count_eq (N := N) 0 (by simp)
  rw [S.count_zero, Multiset.map_zero, Multiset.prod_zero] at h
  rw [h, vertexColours, Multiset.map_map]
  refine congrArg S.mult (Multiset.prod_eq_one fun x hx => ?_).symm
  obtain ⟨⟨e, _ | _⟩, -, rfl⟩ := Multiset.mem_map.1 hx <;> simp [S.dual_trivial, S.char_trivial]

/-- The number of states is monotone in the level. -/
theorem stateCount_mono (endPoint : E × Bool → V) (h : N ≤ M) :
    S.stateCount endPoint N ≤ S.stateCount endPoint M := by
  classical
  let f : (E → S.colours N) → (E → S.colours M) := fun c e => ⟨c e, S.colours_mono h (c e).2⟩
  have hf : Function.Injective f := fun c c' h => funext fun e =>
    Subtype.ext (congrArg Subtype.val (congrFun h e) :)
  calc S.stateCount endPoint N = ∑ c ∈ univ.map ⟨f, hf⟩,
        ∏ v, S.count (S.vertexColours endPoint (fun e => c e) v) := by
        rw [sum_map]; rfl
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

/-- The number of states grows at most polynomially in the level. -/
theorem exists_stateCount_le_pow (endPoint : E × Bool → V) :
    ∃ c p : ℕ, ∀ N, S.stateCount endPoint N ≤ c * (N + 1) ^ p := by
  classical
  obtain ⟨c, p, hcp⟩ := S.exists_polynomial_bound
  refine ⟨c ^ (3 * Fintype.card E * p), 3 * Fintype.card E * p, fun N => ?_⟩
  have hterm : ∀ f : E → S.colours N,
      ∏ v, S.count (S.vertexColours endPoint (fun e => f e) v) ≤
        (c * (N + 1)) ^ (2 * Fintype.card E * p) := fun f =>
    calc ∏ v, S.count (S.vertexColours endPoint (fun e => f e) v)
        ≤ ∏ v, ((S.vertexColours endPoint (fun e => f e) v).map S.size).prod :=
          prod_le_prod (fun _ _ => Nat.zero_le _) fun v _ => S.count_le_prod_size _
            fun a ha => S.mem_colours_of_mem_vertexColours _ _ v ha
      _ = ∏ x : E × Bool, S.size (bif x.2 then (f x.1 : Λ) else S.dual (f x.1)) := by
          simp only [vertexColours, Multiset.map_map]
          rw [← Finset.prod_fiberwise univ endPoint]
          rfl
      _ ≤ ∏ _x : E × Bool, (c * (N + 1)) ^ p :=
          prod_le_prod (fun _ _ => Nat.zero_le _) fun x _ => by
            rcases x with ⟨e, _ | _⟩
            exacts [((hcp N).2 _ (S.dual_mem (f e).2)).2, ((hcp N).2 _ (f e).2).2]
      _ = (c * (N + 1)) ^ (2 * Fintype.card E * p) := by
          simp [Fintype.card_prod, ← pow_mul, mul_comm]
  refine (sum_le_sum fun f _ => hterm f).trans ?_
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_coe, smul_eq_mul, ← mul_pow]
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hcp N).1 _)).trans (le_of_eq ?_)
  ring

/-- The number of states does not depend on the names of vertices and edges. -/
theorem stateCount_congr {V' E' : Type} [Fintype V'] [Fintype E'] [DecidableEq V']
    [DecidableEq E'] (σ : V ≃ V') (τ : E ≃ E')
    (endPoint : E × Bool → V) (endPoint' : E' × Bool → V')
    (h : ∀ e s, endPoint' (τ e, s) = σ (endPoint (e, s))) (N : ℕ) :
    S.stateCount endPoint' N = S.stateCount endPoint N := by
  classical
  refine (Fintype.sum_equiv (τ.arrowCongr (Equiv.refl _)) _ _ fun c => ?_).symm
  refine Fintype.prod_equiv σ _ _ fun v => congrArg S.count ?_
  simp only [vertexColours]
  rw [show (univ.filter fun x : E' × Bool => endPoint' x = σ v) =
    (univ.filter fun x : E × Bool => endPoint x = v).map
      (τ.prodCongr (Equiv.refl _)).toEmbedding from ?_, Finset.map_val, Multiset.map_map]
  · exact Multiset.map_congr rfl fun x _ => by simp [Equiv.arrowCongr]
  · ext ⟨e, s⟩
    simp only [mem_filter, mem_univ, true_and, mem_map_equiv]
    obtain ⟨e, rfl⟩ := τ.surjective e
    simp [h]

section Contract

variable (endPoint : E × Bool → V) (e₀ : E)

variable {endPoint e₀}

omit [Fintype V] in
/-- The colours at a vertex, with the contracted edge taken apart. -/
theorem vertexColours_eq_add_rest (c : E → Λ) (v : V) :
    S.vertexColours endPoint c v =
      (if endPoint (e₀, false) = v then {S.dual (c e₀)} else 0) +
      (if endPoint (e₀, true) = v then {c e₀} else 0) +
      S.vertexColours (fun x : {e // e ≠ e₀} × Bool => endPoint (x.1, x.2)) (fun e => c e) v := by
  simp only [vertexColours]
  rw [← Finset.sum_multiset_singleton (univ.filter fun x : E × Bool => endPoint x = v),
    ← Finset.sum_multiset_singleton
      (univ.filter fun x : {e // e ≠ e₀} × Bool => endPoint (x.1, x.2) = v)]
  simp only [← Multiset.coe_mapAddMonoidHom, map_sum, Finset.sum_filter]
  simp only [Multiset.coe_mapAddMonoidHom, apply_ite (Multiset.map _), Multiset.map_singleton,
    Multiset.map_zero]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_eq_add_sum_subtype_ne _ e₀,
    Fintype.sum_bool]
  simp only [cond_true, cond_false]
  rw [add_comm (if endPoint (e₀, true) = v then _ else _)]

omit [Fintype V] in
/-- The colours at the merged vertex are those of the two old ones. -/
theorem vertexColours_contract (hne : endPoint (e₀, false) ≠ endPoint (e₀, true))
    (c : {e // e ≠ e₀} → Λ) (v : {v // v ≠ endPoint (e₀, true)}) :
    S.vertexColours (contract endPoint e₀ hne) c v =
      (if (v : V) = endPoint (e₀, false) then
        S.vertexColours (fun x : {e // e ≠ e₀} × Bool => endPoint (x.1, x.2)) c
          (endPoint (e₀, true)) else 0) +
      S.vertexColours (fun x : {e // e ≠ e₀} × Bool => endPoint (x.1, x.2)) c v := by
  simp only [vertexColours]
  have hv : (v : V) ≠ endPoint (e₀, true) := v.2
  split_ifs with h
  · rw [← Multiset.map_add]
    refine congrArg (Multiset.map _) ?_
    rw [← Finset.disjUnion_val (h := Finset.disjoint_filter.2 fun x _ h₁ h₂ =>
      hv (h₂.symm.trans h₁))]
    refine congrArg Finset.val (Finset.ext fun x => ?_)
    simp only [mem_filter, mem_univ, true_and, mem_disjUnion]
    by_cases hx : endPoint (x.1, x.2) = endPoint (e₀, true)
    · simp [contract, hx, Subtype.ext_iff, h]
    · simp [contract, hx, Subtype.ext_iff]
  · rw [zero_add]
    refine congrArg (Multiset.map _) (congrArg Finset.val (Finset.filter_congr fun x _ => ?_))
    by_cases hx : endPoint (x.1, x.2) = endPoint (e₀, true)
    · simp [contract, hx, Subtype.ext_iff, Ne.symm h, hv.symm]
    · simp [contract, hx, Subtype.ext_iff]

/-- A sum over colourings splits along one edge. -/
theorem stateCount_eq_sum_sum (hne : endPoint (e₀, false) ≠ endPoint (e₀, true)) (N : ℕ) :
    S.stateCount endPoint N = ∑ c : {e // e ≠ e₀} → S.colours N,
      (∑ a ∈ S.colours N,
        S.count (S.dual a ::ₘ S.vertexColours (fun x : {e // e ≠ e₀} × Bool =>
          endPoint (x.1, x.2)) (fun e => c e) (endPoint (e₀, false))) *
        S.count (a ::ₘ S.vertexColours (fun x : {e // e ≠ e₀} × Bool =>
          endPoint (x.1, x.2)) (fun e => c e) (endPoint (e₀, true)))) *
      ∏ v ∈ univ \ {endPoint (e₀, false), endPoint (e₀, true)},
        S.count (S.vertexColours (fun x : {e // e ≠ e₀} × Bool => endPoint (x.1, x.2))
          (fun e => c e) v) := by
  rw [stateCount, ← (Equiv.funSplitAt e₀ (S.colours N)).symm.sum_comp, Fintype.sum_prod_type,
    sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_mul, ← Finset.sum_coe_sort (S.colours N)]
  refine sum_congr rfl fun a _ => ?_
  rw [← prod_sdiff (subset_univ {endPoint (e₀, false), endPoint (e₀, true)}), prod_pair hne,
    mul_comm]
  simp only [S.vertexColours_eq_add_rest (endPoint := endPoint) (e₀ := e₀)]
  have hr : (fun e : {e // e ≠ e₀} =>
      (((Equiv.funSplitAt e₀ (S.colours N)).symm (a, c) e : S.colours N) : Λ)) =
      fun e => (c e : Λ) := funext fun e => by simp [Equiv.funSplitAt_symm_apply, e.2]
  rw [hr]
  refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun v hv => ?_)
  · simp [hne, hne.symm, Equiv.funSplitAt_symm_apply]
  · simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hv
    simp [Ne.symm hv.1, Ne.symm hv.2]

/-- The term of a colouring of the contracted graph. -/
theorem prod_count_contract (hne : endPoint (e₀, false) ≠ endPoint (e₀, true))
    (c : {e // e ≠ e₀} → Λ) :
    ∏ v, S.count (S.vertexColours (contract endPoint e₀ hne) c v) =
      S.count (S.vertexColours (fun x : {e // e ≠ e₀} × Bool => endPoint (x.1, x.2)) c
          (endPoint (e₀, false)) +
        S.vertexColours (fun x : {e // e ≠ e₀} × Bool => endPoint (x.1, x.2)) c
          (endPoint (e₀, true))) *
      ∏ v ∈ univ \ {endPoint (e₀, false), endPoint (e₀, true)},
        S.count (S.vertexColours (fun x : {e // e ≠ e₀} × Bool => endPoint (x.1, x.2)) c v) := by
  simp only [S.vertexColours_contract]
  rw [← prod_subtype (univ.erase (endPoint (e₀, true))) (fun v => by simp) (fun v => S.count
      ((if v = endPoint (e₀, false) then
          S.vertexColours (fun x : {e // e ≠ e₀} × Bool => endPoint (x.1, x.2)) c
            (endPoint (e₀, true))
        else 0) + S.vertexColours (fun x : {e // e ≠ e₀} × Bool => endPoint (x.1, x.2)) c v)),
    ← mul_prod_erase _ _ (mem_erase.2 ⟨hne, mem_univ _⟩), if_pos rfl, add_comm]
  refine congrArg₂ (· * ·) rfl (prod_congr ?_ fun v hv => ?_)
  · ext v; simp [and_comm]
  · simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hv
    rw [if_neg hv.1, zero_add]

/-- Contraction does not lower the number of states. -/
theorem stateCount_le_contract (hne : endPoint (e₀, false) ≠ endPoint (e₀, true)) (N : ℕ) :
    S.stateCount endPoint N ≤ S.stateCount (contract endPoint e₀ hne) N := by
  classical
  rw [S.stateCount_eq_sum_sum hne, stateCount]
  refine sum_le_sum fun c _ => ?_
  rw [S.prod_count_contract hne]
  exact Nat.mul_le_mul_right _ (S.sum_count_mul_le _ _
    (fun a ha => S.mem_colours_of_mem_vertexColours _ _ _ ha)
    (fun a ha => S.mem_colours_of_mem_vertexColours _ _ _ ha))

/-- The states of the contracted graph are counted at a proportional level before contraction. -/
theorem stateCount_contract_le (hne : endPoint (e₀, false) ≠ endPoint (e₀, true)) (N : ℕ) :
    S.stateCount (contract endPoint e₀ hne) N ≤
      S.stateCount endPoint ((2 * Fintype.card E + 1) * N) := by
  classical
  set M := (2 * Fintype.card E + 1) * N
  have hM : N ≤ M := Nat.le_mul_of_pos_left _ (by omega)
  rw [S.stateCount_eq_sum_sum hne]
  let f : ({e // e ≠ e₀} → S.colours N) → ({e // e ≠ e₀} → S.colours M) :=
    fun c e => ⟨c e, S.colours_mono hM (c e).2⟩
  have hf : Function.Injective f := fun c c' h => funext fun e =>
    Subtype.ext (congrArg Subtype.val (congrFun h e) :)
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset (subset_univ (univ.map ⟨f, hf⟩)))
  rw [sum_map, stateCount]
  refine sum_congr rfl fun c _ => ?_
  rw [S.prod_count_contract hne]
  simp only [Function.Embedding.coeFn_mk, f]
  rw [S.sum_count_mul_eq _ _
    (fun a ha => S.colours_mono hM (S.mem_colours_of_mem_vertexColours _ c _ ha))
    (fun a ha => S.mem_colours_of_mem_vertexColours _ c _ ha) ?_ hM]
  calc _ ≤ 2 * Fintype.card {e // e ≠ e₀} * N :=
        Nat.mul_le_mul_right _ (S.card_vertexColours_le _ _ _)
    _ ≤ M := Nat.mul_le_mul_right _ (by have := Fintype.card_subtype_le (· ≠ e₀); omega)

end Contract

/-- The number of states of the graph with one vertex and `g` loops. -/
def roseCount (g N : ℕ) : ℕ :=
  S.stateCount (fun _ : Fin g × Bool => ()) N

/-- More loops give more states. -/
theorem roseCount_mono {g g' : ℕ} (h : g ≤ g') (N : ℕ) :
    S.roseCount g N ≤ S.roseCount g' N := by
  classical
  induction g', h using Nat.le_induction with
  | base => exact le_rfl
  | succ g' _ ih =>
    refine ih.trans ?_
    let o : S.colours N := ⟨S.trivialColour, S.trivial_mem N⟩
    let emb : (Fin g' → S.colours N) ↪ (Fin (g' + 1) → S.colours N) :=
      ⟨Fin.cons (α := fun _ => S.colours N) o,
        Fin.cons_right_injective (α := fun _ => S.colours N) o⟩
    have hemb : ∀ c, emb c = Fin.cons (α := fun _ => S.colours N) o c := fun _ => rfl
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset (subset_univ (univ.map emb)))
    rw [sum_map, roseCount, stateCount]
    simp only [hemb]
    refine sum_congr rfl fun c _ => prod_congr rfl fun v _ => Nat.cast_injective (R := B) ?_
    rw [S.count_eq (N := N) _ fun a ha => S.mem_colours_of_mem_vertexColours _ _ _ ha,
      S.count_eq (N := N) _ fun a ha => S.mem_colours_of_mem_vertexColours _ _ _ ha]
    refine congrArg S.mult ?_
    simp only [vertexColours, Multiset.map_map, filter_true, ← Finset.prod_eq_multiset_prod]
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type, Fin.prod_univ_succ]
    simp [o, S.dual_trivial, S.char_trivial]

end Graph

/-- A connected graph has as many states as a rose of its Betti number, up to a rescaling of
the level. -/
theorem exists_stateCount_rose : ∀ (n : ℕ) {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (endPoint : E × Bool → V), Fintype.card V = n + 1 →
    (∀ v v', ReflTransGen (EdgeStep endPoint) v v') →
    n ≤ Fintype.card E ∧ ∃ K, 1 ≤ K ∧ ∀ N,
      S.stateCount endPoint N ≤ S.roseCount (Fintype.card E - n) N ∧
        S.roseCount (Fintype.card E - n) N ≤ S.stateCount endPoint (K * N)
  | 0, V, E, _, _, _, _, endPoint, hV, _ => by
    obtain ⟨v₀, hv₀⟩ := Fintype.card_eq_one_iff.1 hV
    have hu : Unique V := ⟨⟨v₀⟩, hv₀⟩
    refine ⟨Nat.zero_le _, 1, le_rfl, fun N => ?_⟩
    have : S.roseCount (Fintype.card E) N = S.stateCount endPoint N :=
      S.stateCount_congr (Equiv.ofUnique V Unit) (Fintype.equivFin E) endPoint
        (fun _ : Fin (Fintype.card E) × Bool => ()) (fun _ _ => rfl) N
    simp [this]
  | n + 1, V, E, _, _, _, _, endPoint, hV, hc => by
    classical
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (α := V) (by omega)
    obtain ⟨e₀, hne⟩ : ∃ e₀, endPoint (e₀, false) ≠ endPoint (e₀, true) := by
      by_contra! h
      refine hab ?_
      have := hc a b
      clear hab
      induction this with
      | refl => rfl
      | tail _ hbc ih =>
        obtain ⟨e, s, rfl, rfl⟩ := hbc
        rw [ih]
        cases s <;> simp [h e]
    have hV' : Fintype.card {v // v ≠ endPoint (e₀, true)} = n + 1 := by
      simp [Fintype.card_subtype_compl, hV]
    have hE' : Fintype.card {e // e ≠ e₀} = Fintype.card E - 1 := by
      simp [Fintype.card_subtype_compl]
    have hE : 1 ≤ Fintype.card E := Fintype.card_pos_iff.2 ⟨e₀⟩
    obtain ⟨hn, K, hK, h⟩ := exists_stateCount_rose n (contract endPoint e₀ hne) hV'
      (reflTransGen_contract hne hc)
    rw [hE'] at hn h
    rw [show Fintype.card E - 1 - n = Fintype.card E - (n + 1) by omega] at h
    refine ⟨by omega, (2 * Fintype.card E + 1) * K,
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), fun N =>
      ⟨(S.stateCount_le_contract hne N).trans (h N).1, (h N).2.trans ?_⟩⟩
    rw [mul_assoc]
    exact S.stateCount_contract_le hne (K * N)

/-- For connected graphs of which the first has no smaller Betti number, the states of the second
at level `k (m + 1)` are at most a fixed multiple of those of the first at level `m`, for
infinitely many `m`. -/
theorem exists_frequently_stateCount_le {V E V' E' : Type} [Fintype V] [Fintype E] [Fintype V']
    [Fintype E'] [DecidableEq V] [DecidableEq E] [DecidableEq V'] [DecidableEq E']
    [Nonempty V] [Nonempty V'] (endPoint : E × Bool → V)
    (endPoint' : E' × Bool → V') (hc : ∀ v v', ReflTransGen (EdgeStep endPoint) v v')
    (hc' : ∀ v v', ReflTransGen (EdgeStep endPoint') v v')
    (hg : (Fintype.card E' : ℤ) - Fintype.card V' ≤ (Fintype.card E : ℤ) - Fintype.card V)
    (k : ℕ) :
    ∃ C : ℕ, ∀ n, ∃ m ≥ n,
      S.stateCount endPoint' (k * (m + 1)) ≤ C * S.stateCount endPoint m := by
  have hV := Fintype.card_pos (α := V)
  have hV' := Fintype.card_pos (α := V')
  obtain ⟨hn, K, hK, h⟩ :=
    S.exists_stateCount_rose (Fintype.card V - 1) endPoint (by omega) hc
  obtain ⟨hn', K', -, h'⟩ :=
    S.exists_stateCount_rose (Fintype.card V' - 1) endPoint' (by omega) hc'
  obtain ⟨c, p, hb⟩ := S.exists_stateCount_le_pow endPoint
  obtain ⟨C, hC⟩ := exists_frequently_le_mul_of_polynomial_bound
    (D := fun m => S.stateCount endPoint m) (fun m => S.one_le_stateCount endPoint m) hb
    (k := K * (2 * k + 1)) (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
  refine ⟨C, fun n => ?_⟩
  obtain ⟨m, hm, hle⟩ := hC (max n 1)
  refine ⟨m, (le_max_left _ _).trans hm, ((h' _).1).trans ((S.roseCount_mono (by omega) _).trans
    ((h _).2.trans ((S.stateCount_mono endPoint ?_).trans hle)))⟩
  have : 1 ≤ m := (le_max_right _ _).trans hm
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (by nlinarith)

end ColourCount

end Canon

end
