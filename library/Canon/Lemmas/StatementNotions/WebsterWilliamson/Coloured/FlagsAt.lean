import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.Grading
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.SymmetricClasses

/-!
# Flags in the strands of one edge

If the strands of one edge of a web are split into strands of colour one, then the cohomology
becomes a sum of copies: the monomials with bounded exponents in the classes of these strands are a
basis over the cohomology of the web.

## Main definitions

* `WebsterWilliamson.Web.flagsAt W s`: the strands of some edges are split.
* `WebsterWilliamson.QuotientStack.FlagTheory.edgeMap`: the map from the sum of copies.

## Main results

* `WebsterWilliamson.QuotientStack.FlagTheory.bijective_edgeMap`.
-/

open CategoryTheory MvPolynomial Soergel

noncomputable section

universe w

namespace WebsterWilliamson

variable {N : ℕ}

namespace Web

variable (W : Web N)

open scoped Classical in
/-- The web in which the strands of some edges are split into strands of colour one. -/
abbrev flagsAt (s : Set W.Edge) : Web N where
  Vertex := W.Vertex
  Edge := W.Edge
  left := W.left
  right := W.right
  vertex := W.vertex
  edge x := if x ∈ s then id else W.edge x
  vertex_eq_of_left a i j h := by
    split_ifs at h
    exacts [congrArg _ h, W.vertex_eq_of_left a i j h]
  vertex_eq_of_right a i j h := by
    split_ifs at h
    exacts [congrArg _ h, W.vertex_eq_of_right a i j h]

variable {W} in
theorem flagsAt_edge_of_mem {s : Set W.Edge} {x : W.Edge} (hx : x ∈ s) :
    (W.flagsAt s).edge x = id := if_pos hx

variable {W} in
theorem flagsAt_edge_of_notMem {s : Set W.Edge} {x : W.Edge} (hx : x ∉ s) :
    (W.flagsAt s).edge x = W.edge x := if_neg hx

/-- The map from the web in which the strands of some edges are split. -/
def fromFlagsAt (s : Set W.Edge) : (W.flagsAt s).Hom W where
  vertex := id
  edge := id
  left_vertex _ := rfl
  right_vertex _ := rfl
  vertex_eq _ _ _ := id
  edge_eq x i j h := by
    by_cases hx : x ∈ s
    · exact congrArg _ ((congrFun (flagsAt_edge_of_mem hx) i).symm.trans
        (h.trans (congrFun (flagsAt_edge_of_mem hx) j)))
    · exact (congrFun (flagsAt_edge_of_notMem hx) i).symm.trans
        (h.trans (congrFun (flagsAt_edge_of_notMem hx) j))

theorem isSmooth_fromFlagsAt (s : Set W.Edge) (k : Type) [CommRing k] :
    ((W.fromFlagsAt s).map k).IsSmooth :=
  (W.fromFlagsAt s).isSmooth_map k Function.injective_id fun _ _ _ ↦ id

section Exponents

variable [Fintype W.Edge] (x₀ : W.Edge)

instance (s : Set W.Edge) : Fintype (W.flagsAt s).Edge := inferInstanceAs (Fintype W.Edge)

instance (s : Set W.Edge) [Finite W.Vertex] : Finite (W.flagsAt s).Vertex :=
  inferInstanceAs (Finite W.Vertex)

omit [Fintype W.Edge] in
variable {W} in
theorem earlier_eq (x : W.Edge) (i : Fin N) : W.earlier (x, i) = earlierCount (W.edge x) i := by
  simp only [earlier, earlierCount]
  congr!

open scoped Classical in
/-- Exponents that are given on one edge and on the others. -/
def combine (e : W.Edge × Fin N → ℕ) (e' : Fin N → ℕ) (t : W.Edge × Fin N) : ℕ :=
  if t.1 = x₀ then e' t.2 else e t

omit [Fintype W.Edge] in
theorem combine_self (e : W.Edge × Fin N → ℕ) (e' : Fin N → ℕ) (i : Fin N) :
    W.combine x₀ e e' (x₀, i) = e' i := if_pos rfl

omit [Fintype W.Edge] in
variable {W x₀} in
theorem combine_of_ne (e : W.Edge × Fin N → ℕ) (e' : Fin N → ℕ) {t : W.Edge × Fin N}
    (ht : t.1 ≠ x₀) : W.combine x₀ e e' t = e t := if_neg ht

omit [Fintype W.Edge] in
theorem combine_combine (e : W.Edge × Fin N → ℕ) (e' e'' : Fin N → ℕ) :
    W.combine x₀ (W.combine x₀ e e') e'' = W.combine x₀ e e'' := by
  funext t
  by_cases ht : t.1 = x₀ <;> simp [combine, ht]

omit [Fintype W.Edge] in
theorem combine_eq_self (e : W.Edge × Fin N → ℕ) : W.combine x₀ e (fun i ↦ e (x₀, i)) = e := by
  funext ⟨x, i⟩
  obtain rfl | hx := eq_or_ne x x₀
  exacts [W.combine_self _ _ _ _, combine_of_ne _ _ hx]

omit [Fintype W.Edge] in
theorem earlier_flagsAt : (W.flagsAt {x₀}).earlier = W.combine x₀ W.earlier 0 := by
  funext ⟨(x : W.Edge), i⟩
  refine ((W.flagsAt {x₀}).earlier_eq x i).trans ?_
  obtain rfl | hx := eq_or_ne x x₀
  · rw [combine_self, flagsAt_edge_of_mem (Set.mem_singleton x)]
    simpa [earlierCount] using fun _ h ↦ ne_of_lt h
  · rw [combine_of_ne _ _ hx, flagsAt_edge_of_notMem (s := {x₀}) hx, earlier_eq]

variable {W x₀} in
theorem apply_eq_zero_of_mem_exponents {e : W.Edge × Fin N → ℕ}
    (he : e ∈ (W.flagsAt {x₀}).exponents) (i : Fin N) : e (x₀, i) = 0 := by
  rw [mem_exponents, earlier_flagsAt] at he
  exact Nat.eq_zero_of_le_zero ((he (x₀, i)).trans_eq (W.combine_self _ _ _ _))

theorem sum_exponents_flagsAt {M : Type*} [AddCommMonoid M] (f : (W.Edge × Fin N → ℕ) → M) :
    ∑ e ∈ W.exponents, f e = ∑ e ∈ (W.flagsAt {x₀}).exponents,
      ∑ e' ∈ blockExponents (W.edge x₀), f (W.combine x₀ e e') := by
  have h (e : W.Edge × Fin N → ℕ) (e' : Fin N → ℕ) :
      e ∈ (W.flagsAt {x₀}).exponents ∧ e' ∈ blockExponents (W.edge x₀) ↔
        (∀ i, e (x₀, i) = 0) ∧ W.combine x₀ e e' ∈ W.exponents := by
    rw [mem_exponents, mem_exponents, mem_blockExponents, earlier_flagsAt]
    constructor
    · refine fun h ↦ ⟨fun i ↦ Nat.eq_zero_of_le_zero ?_, fun ⟨x, i⟩ ↦ ?_⟩
      · exact (h.1 (x₀, i)).trans_eq (W.combine_self _ _ _ _)
      · obtain rfl | hx := eq_or_ne x x₀
        · rw [combine_self, earlier_eq]
          exact h.2 i
        · rw [combine_of_ne _ _ hx]
          exact (h.1 (x, i)).trans_eq (combine_of_ne _ _ hx)
    · refine fun h ↦ ⟨fun ⟨x, i⟩ ↦ ?_, fun i ↦ ?_⟩
      · by_cases hx : x = x₀
        · exact (hx ▸ h.1 i).trans_le (Nat.zero_le _)
        · rw [combine_of_ne _ _ hx]
          exact (combine_of_ne _ _ hx).symm.trans_le (h.2 (x, i))
      · rw [← earlier_eq]
        exact (W.combine_self _ _ _ _).symm.trans_le (h.2 (x₀, i))
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun e ↦ (W.combine x₀ e 0, fun i ↦ e (x₀, i)))
    (fun q ↦ W.combine x₀ q.1 q.2) (fun e he ↦ ?_) (fun q hq ↦ ?_) (fun e _ ↦ ?_) (fun q hq ↦ ?_)
    fun e _ ↦ ?_
  · exact Finset.mem_product.2 ((h _ _).2 ⟨fun i ↦ W.combine_self _ _ _ _, by
      rwa [combine_combine, combine_eq_self]⟩)
  · exact ((h _ _).1 (Finset.mem_product.1 hq)).2
  · dsimp only
    rw [combine_combine, combine_eq_self]
  · refine Prod.ext ?_ (funext fun i ↦ W.combine_self _ _ _ _)
    dsimp only
    rw [combine_combine]
    refine (congrArg (W.combine x₀ q.1) (funext fun i ↦ ?_)).trans (W.combine_eq_self x₀ q.1)
    exact (((h _ _).1 (Finset.mem_product.1 hq)).1 i).symm
  · dsimp only
    rw [combine_combine, combine_eq_self]

theorem prod_X_pow_combine {R : Type} [CommRing R] {e : W.Edge × Fin N → ℕ}
    (he : ∀ i, e (x₀, i) = 0) (e' : Fin N → ℕ) :
    (∏ t, X t ^ W.combine x₀ e e' t : MvPolynomial (W.Edge × Fin N) R) =
      (∏ t, X t ^ e t) * rename (Prod.mk x₀) (monomialOf e') := by
  classical
  have h : rename (Prod.mk x₀) (monomialOf e') =
      (∏ t, X t ^ W.combine x₀ 0 e' t : MvPolynomial (W.Edge × Fin N) R) := by
    rw [Fintype.prod_prod_type, Finset.prod_eq_single_of_mem x₀ (Finset.mem_univ _), monomialOf,
      map_prod]
    · simp [combine_self]
    · exact fun x _ hx ↦ Finset.prod_eq_one fun i _ ↦ by simp [combine_of_ne _ _ (t := (x, i)) hx]
  rw [h, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ⟨x, i⟩ _ ↦ ?_
  rw [← pow_add]
  by_cases hx : x = x₀
  · subst hx
    rw [combine_self, combine_self, he, zero_add]
  · rw [combine_of_ne _ _ hx, combine_of_ne _ _ hx, Pi.zero_apply, add_zero]

end Exponents

/-- The characters of the strands of an edge, after they are split. -/
def edgeCharacter (k : Type) [CommRing k] (x₀ : W.Edge) (i : Fin N) :
    QuotientStack.Character ((W.flagsAt {x₀}).stack k) :=
  (W.flagsAt {x₀}).strandCharacter k x₀ i fun j h ↦ by
    rwa [flagsAt_edge_of_mem (Set.mem_singleton x₀)] at h

end Web

namespace QuotientStack.FlagTheory

variable {k R : Type} [CommRing k] [CommRing R] (T : FlagTheory.{w} k R) (W : Web N) (x₀ : W.Edge)

/-- The combination of the monomials in the classes of the strands of an edge. -/
def edgeSum (y : (Fin N → ℕ) → T.H (W.stack k)) : T.H ((W.flagsAt {x₀}).stack k) :=
  ∑ e ∈ blockExponents (W.edge x₀), T.eval (W.edgeCharacter k x₀) (monomialOf e)
    (T.pull (W.isSmooth_fromFlagsAt _ k) (y e))

theorem flagSum_eq_flagSum_edgeSum [Fintype W.Edge]
    (y : (W.Edge × Fin N → ℕ) → T.H (W.stack k)) :
    T.flagSum W.isFlag_fromFlags y = T.flagSum (W.flagsAt {x₀}).isFlag_fromFlags fun e ↦
      T.edgeSum W x₀ fun e' ↦ y (W.combine x₀ e e') := by
  refine (W.sum_exponents_flagsAt x₀ _).trans (Finset.sum_congr rfl fun e he ↦ ?_)
  dsimp only [edgeSum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun e' _ ↦ ?_
  rw [W.prod_X_pow_combine x₀ (Web.apply_eq_zero_of_mem_exponents he), map_mul,
    Module.End.mul_apply]
  refine congrArg (T.eval W.isFlag_fromFlags.coordinate _) (.trans ?_ (T.pull_eval
    (W.flagsAt {x₀}).isFlag_fromFlags.isSmooth (χ := (W.flagsAt {x₀}).isFlag_fromFlags.coordinate)
      (σ := Prod.mk x₀) (fun _ _ _ _ _ ↦ rfl) _ _).symm)
  exact congrArg (T.eval W.isFlag_fromFlags.coordinate _) (T.pull_pull_of_eq
    (W.isSmooth_fromFlagsAt {x₀} k) (W.flagsAt {x₀}).isFlag_fromFlags.isSmooth
      W.isFlag_fromFlags.isSmooth (Web.Hom.map_comp ..) _).symm

/-- The monomials with bounded exponents in the classes of the strands of an edge generate the
cohomology after these strands are split. -/
theorem surjective_edgeSum [Finite W.Vertex] [Fintype W.Edge] :
    Function.Surjective (T.edgeSum W x₀) := by
  classical
  intro z
  let V := W.flagsAt {x₀}
  obtain ⟨y, hy⟩ := T.surjective_flagSum W.isFlag_fromFlags (T.pull V.isFlag_fromFlags.isSmooth z)
  refine ⟨fun e ↦ y (W.combine x₀ 0 e), ?_⟩
  have h := T.eq_zero_of_flagSum V.isFlag_fromFlags
    (y := (fun e ↦ T.edgeSum W x₀ fun e' ↦ y (W.combine x₀ e e')) - Pi.single 0 z) (by
      rw [flagSum_sub, flagSum_single, ← flagSum_eq_flagSum_edgeSum]
      exact sub_eq_zero.2 hy) V.zero_mem_exponents
  rwa [Pi.sub_apply, Pi.single_eq_same, sub_eq_zero] at h

/-- The monomials with bounded exponents in the classes of the strands of an edge are
independent. -/
theorem eq_zero_of_edgeSum [Finite W.Vertex] [Fintype W.Edge] {y : (Fin N → ℕ) → T.H (W.stack k)}
    (hy : T.edgeSum W x₀ y = 0) {e : Fin N → ℕ} (he : e ∈ blockExponents (W.edge x₀)) :
    y e = 0 := by
  classical
  let Y (e : W.Edge × Fin N → ℕ) : T.H (W.stack k) :=
    if W.combine x₀ e 0 = 0 then y fun i ↦ e (x₀, i) else 0
  have hY (e : W.Edge × Fin N → ℕ) (e' : Fin N → ℕ) :
      Y (W.combine x₀ e e') = if W.combine x₀ e 0 = 0 then y e' else 0 := by
    simp only [Y, Web.combine_combine, Web.combine_self]
  have h := T.eq_zero_of_flagSum W.isFlag_fromFlags (y := Y) (e := W.combine x₀ 0 e) ?_ ?_
  · have h₀ : W.combine x₀ 0 0 = 0 := W.combine_eq_self x₀ 0
    rwa [hY, if_pos h₀] at h
  · rw [T.flagSum_eq_flagSum_edgeSum W x₀]
    have h₀ : (fun e ↦ T.edgeSum W x₀ fun e' ↦ Y (W.combine x₀ e e')) = 0 := by
      funext e
      simp only [hY]
      split_ifs
      · exact hy
      · simp [edgeSum]
    rw [h₀]
    exact Finset.sum_eq_zero fun e _ ↦ (congrArg _ (map_zero _)).trans (map_zero _)
  · refine W.mem_exponents.2 fun ⟨x, i⟩ ↦ ?_
    by_cases hx : x = x₀
    · subst hx
      rw [Web.combine_self, Web.earlier_eq]
      exact mem_blockExponents.1 he i
    · rw [Web.combine_of_ne _ _ hx]
      exact Nat.zero_le _

/-- The combination of monomials in the classes of the strands of an edge. -/
def edgeMap (E : Finset (Fin N → ℕ)) :
    (E → T.H (W.stack k)) →ₗ[R] T.H ((W.flagsAt {x₀}).stack k) :=
  ∑ e : E, T.eval (W.edgeCharacter k x₀) (monomialOf e.1) ∘ₗ
    T.pull (W.isSmooth_fromFlagsAt _ k) ∘ₗ LinearMap.proj e

theorem edgeMap_apply (E : Finset (Fin N → ℕ)) (y : E → T.H (W.stack k)) :
    T.edgeMap W x₀ E y = ∑ e : E, T.eval (W.edgeCharacter k x₀) (monomialOf e.1)
      (T.pull (W.isSmooth_fromFlagsAt _ k) (y e)) :=
  LinearMap.sum_apply ..

/-- Maps that commute with the inverse images and with the classes of the strands commute with the
sums of copies. -/
theorem map_edgeMap {W W' : Web N} {x₀ : W.Edge} {x₁ : W'.Edge}
    {f : T.H ((W.flagsAt {x₀}).stack k) →ₗ[R] T.H ((W'.flagsAt {x₁}).stack k)}
    {g : T.H (W.stack k) →ₗ[R] T.H (W'.stack k)}
    (h₁ : ∀ y, f (T.pull (W.isSmooth_fromFlagsAt _ k) y) =
      T.pull (W'.isSmooth_fromFlagsAt _ k) (g y))
    (h₂ : ∀ i x, f (T.mul (W.edgeCharacter k x₀ i) x) = T.mul (W'.edgeCharacter k x₁ i) (f x))
    (E : Finset (Fin N → ℕ)) (y : E → T.H (W.stack k)) :
    f (T.edgeMap W x₀ E y) = T.edgeMap W' x₁ E fun e ↦ g (y e) := by
  have h₃ (p : MvPolynomial (Fin N) R) (x) :
      f (T.eval (W.edgeCharacter k x₀) p x) = T.eval (W'.edgeCharacter k x₁) p (f x) := by
    induction p using MvPolynomial.induction_on generalizing x with
    | C r => simp [← MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    | mul_X p i hp => simp only [map_mul, eval_X, Module.End.mul_apply, hp, h₂]
  simp only [edgeMap_apply, map_sum, h₃, h₁]

variable {W x₀} [Finite W.Vertex] [Finite W.Edge] {E : Finset (Fin N → ℕ)}
  (hE : E = blockExponents (W.edge x₀))

include hE

/-- The monomials with bounded exponents in the classes of the strands of an edge are a basis of the
cohomology after these strands are split. -/
theorem bijective_edgeMap : Function.Bijective (T.edgeMap W x₀ E) := by
  classical
  have := Fintype.ofFinite W.Edge
  have h (y : (Fin N → ℕ) → T.H (W.stack k)) :
      T.edgeMap W x₀ E (fun e ↦ y e) = T.edgeSum W x₀ y := by
    rw [edgeMap_apply, edgeSum, ← hE]
    exact Finset.sum_coe_sort E fun e ↦ T.eval (W.edgeCharacter k x₀) (monomialOf e)
      (T.pull (W.isSmooth_fromFlagsAt _ k) (y e))
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy ↦ funext fun e ↦ ?_, fun z ↦ ?_⟩
  · have h := T.eq_zero_of_edgeSum W x₀ (y := fun e ↦ if h : _ then y ⟨e, h⟩ else 0)
      ((h _).symm.trans ?_) (hE.le e.2)
    · rwa [dif_pos e.2] at h
    · exact (congrArg _ (funext fun e ↦ dif_pos e.2)).trans hy
  · obtain ⟨y, rfl⟩ := T.surjective_edgeSum W x₀ z
    exact ⟨_, h y⟩

variable {T} in
/-- The degrees of the classes in a sum of copies. -/
theorem Grading.edgeMap_mem_iff (G : T.Grading) {p : ℤ} {y : E → T.H (W.stack k)} :
    T.edgeMap W x₀ E y ∈ G.piece _ p ↔ ∀ e, y e ∈ G.piece _ (p - 2 * ∑ i, (e.1 i : ℤ)) := by
  have h (e : E) (q : ℤ) (z : T.H (W.stack k)) (hz : z ∈ G.piece _ q) :
      (T.eval (W.edgeCharacter k x₀) (monomialOf e.1) ∘ₗ T.pull (W.isSmooth_fromFlagsAt _ k)) z ∈
        G.piece _ (q + 2 * ∑ i, (e.1 i : ℤ)) :=
    G.eval_monomial_mem _ _ (G.pull_mem _ hz)
  constructor
  · intro hy
    suffices key : (fun e ↦ G.proj _ (p - 2 * ∑ i, (e.1 i : ℤ)) (y e)) = y from
      fun e ↦ congrFun key e ▸ G.proj_mem _ _
    refine (T.bijective_edgeMap hE).1 (.trans ?_ (Grading.proj_of_mem hy))
    rw [edgeMap_apply, edgeMap_apply, map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ (G.proj_add_apply (h e) _ (y e)).symm.trans ?_
    rw [sub_add_cancel]
    rfl
  · intro hy
    rw [edgeMap_apply]
    refine sum_mem fun e _ ↦ ?_
    simpa using h e _ _ (hy e)

end QuotientStack.FlagTheory

end WebsterWilliamson
