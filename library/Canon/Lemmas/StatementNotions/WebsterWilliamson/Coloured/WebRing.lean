import Canon.Lemmas.Soergel.BlockBimodule.SplitFrom
import Canon.Lemmas.Soergel.Singular.Hochschild.Generators
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebStack
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Pi.Interval

/-!
# The ring of a web

Every edge of a web has a variable for every index. The ring of the web consists of the polynomials
that are symmetric in the variables of every strand, modulo the relations of the vertices: a
polynomial that is symmetric in the blocks of a vertex has the same value at the variables of the
edges on both sides.

## Main definitions

* `WebsterWilliamson.Web.symmetricPolynomials`: the symmetric polynomials.
* `WebsterWilliamson.Web.relations`: the ideal of the relations.

## Main results

* `WebsterWilliamson.Web.exists_eq_sum`, `WebsterWilliamson.Web.eq_zero_of_sum_eq_zero`: the
  polynomials are free over the symmetric ones.
-/

open MvPolynomial Soergel

noncomputable section

namespace WebsterWilliamson.Web

variable {N : ℕ} (W : Web N) (R : Type) [CommRing R]

open scoped Classical in
/-- The polynomials in the variables of the edges that are symmetric in those of every strand. -/
def symmetricPolynomials : Subalgebra R (MvPolynomial (W.Edge × Fin N) R) where
  carrier := {p | ∀ x i j, W.edge x i = W.edge x j → rename (Equiv.swap (x, i) (x, j)) p = p}
  mul_mem' hp hq x i j h := by rw [map_mul, hp x i j h, hq x i j h]
  add_mem' hp hq x i j h := by rw [map_add, hp x i j h, hq x i j h]
  algebraMap_mem' r _ _ _ _ := AlgHom.commutes _ r

/-- The relations of a web: polynomials that are symmetric in the blocks of a vertex have the same
value at the variables of the edges on both sides. -/
def relations : Ideal (MvPolynomial (W.Edge × Fin N) R) :=
  .span {p | ∃ a, ∃ f ∈ blockInvariants R (W.vertex a),
    rename (Prod.mk (W.left a)) f - rename (Prod.mk (W.right a)) f = p}

section Hom

variable {W} {W' : Web N} (f : W'.Hom W)

/-- The variables of the target of a map of webs are variables of the source. -/
def Hom.onVariables (s : W.Edge × Fin N) : W'.Edge × Fin N := (f.edge s.1, s.2)

variable {R} in
theorem Hom.rename_mem_relations {p : MvPolynomial (W.Edge × Fin N) R} (hp : p ∈ W.relations R) :
    rename f.onVariables p ∈ W'.relations R := by
  refine (Ideal.span_le (I := (W'.relations R).comap (rename f.onVariables))).2 ?_ hp
  rintro _ ⟨a, g, hg, rfl⟩
  refine Ideal.subset_span ⟨f.vertex a, g, blockInvariants_mono (f.vertex_eq a) hg, ?_⟩
  rw [map_sub, rename_rename, rename_rename, f.left_vertex, f.right_vertex]
  rfl

end Hom

/-- The number of the indices before a given one in its strand. -/
def earlier (s : W.Edge × Fin N) : ℕ :=
  (Finset.univ.filter fun j ↦ j < s.2 ∧ W.edge s.1 j = W.edge s.1 s.2).card

section Free

variable [Fintype W.Edge]

open scoped Classical in
/-- The exponents of the monomials of a basis over the symmetric polynomials. -/
def exponents : Finset (W.Edge × Fin N → ℕ) := Finset.Iic W.earlier

theorem mem_exponents {e : W.Edge × Fin N → ℕ} : e ∈ W.exponents ↔ e ≤ W.earlier := by
  classical exact Finset.mem_Iic

theorem zero_mem_exponents : 0 ∈ W.exponents := W.mem_exponents.2 fun _ ↦ Nat.zero_le _

/-- The variables of a web in an order. -/
def variableEquiv : W.Edge × Fin N ≃ Fin (Fintype.card W.Edge * N) :=
  ((Fintype.equivFin _).prodCongr (.refl _)).trans finProdFinEquiv

theorem variableEquiv_lt_iff {x : W.Edge} {i j : Fin N} :
    W.variableEquiv (x, i) < W.variableEquiv (x, j) ↔ i < j := by
  rw [← Fin.val_fin_lt, ← Fin.val_fin_lt]
  exact Nat.add_lt_add_iff_right

/-- The strands as colours of the variables. -/
def variableColour (a : Fin (Fintype.card W.Edge * N)) : Fin (Fintype.card W.Edge * N) :=
  let s := W.variableEquiv.symm a
  W.variableEquiv (s.1, W.edge s.1 s.2)

theorem variableColour_eq_iff {s t : W.Edge × Fin N} :
    W.variableColour (W.variableEquiv s) = W.variableColour (W.variableEquiv t) ↔
      s.1 = t.1 ∧ W.edge s.1 s.2 = W.edge t.1 t.2 := by
  simp [variableColour]

theorem earlierCount_variableEquiv (s : W.Edge × Fin N) :
    earlierCount W.variableColour (W.variableEquiv s) = W.earlier s := by
  classical
  refine Finset.card_nbij' (fun a ↦ (W.variableEquiv.symm a).2) (fun j ↦ W.variableEquiv (s.1, j))
    (fun a ha ↦ ?_) (fun j hj ↦ ?_) (fun a ha ↦ ?_) fun j _ ↦ by simp
  · obtain ⟨⟨x, i⟩, rfl⟩ := W.variableEquiv.surjective a
    obtain ⟨y, j⟩ := s
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      variableColour_eq_iff] at ha
    obtain ⟨h, rfl, h'⟩ := ha
    simpa [h'] using W.variableEquiv_lt_iff.1 h
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj ⊢
    exact ⟨W.variableEquiv_lt_iff.2 hj.1, W.variableColour_eq_iff.2 ⟨rfl, hj.2⟩⟩
  · obtain ⟨⟨x, i⟩, rfl⟩ := W.variableEquiv.surjective a
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      variableColour_eq_iff] at ha
    simp [ha.2.1]

variable {R}

theorem rename_mem_blockInvariants {p : MvPolynomial (W.Edge × Fin N) R} :
    rename W.variableEquiv p ∈ blockInvariants R W.variableColour ↔
      p ∈ W.symmetricPolynomials R := by
  classical
  have key (s t : W.Edge × Fin N) : rename (Equiv.swap (W.variableEquiv s) (W.variableEquiv t))
      (rename W.variableEquiv p) = rename W.variableEquiv (rename (Equiv.swap s t) p) := by
    rw [rename_rename, rename_rename, W.variableEquiv.injective.swap_comp]
  refine ⟨fun h x i j hij ↦ rename_injective _ W.variableEquiv.injective ?_, fun h a b hab ↦ ?_⟩
  · convert (key (x, i) (x, j)).symm.trans (h _ _ (W.variableColour_eq_iff.2 ⟨rfl, hij⟩))
  · obtain ⟨⟨x, i⟩, rfl⟩ := W.variableEquiv.surjective a
    obtain ⟨⟨y, j⟩, rfl⟩ := W.variableEquiv.surjective b
    obtain ⟨rfl, hij⟩ := W.variableColour_eq_iff.1 hab
    rw [key]
    congr 1
    convert h x i j hij

theorem comp_mem_exponents {e : Fin (Fintype.card W.Edge * N) → ℕ} :
    e ∘ W.variableEquiv ∈ W.exponents ↔ e ∈ blockExponents W.variableColour := by
  rw [mem_exponents, mem_blockExponents, W.variableEquiv.surjective.forall]
  simp only [earlierCount_variableEquiv]
  rfl

theorem sum_blockExponents {M : Type*} [AddCommMonoid M]
    (f : (Fin (Fintype.card W.Edge * N) → ℕ) → M) :
    ∑ e ∈ blockExponents W.variableColour, f e =
      ∑ e ∈ W.exponents, f (e ∘ W.variableEquiv.symm) := by
  refine Finset.sum_nbij' (· ∘ W.variableEquiv) (· ∘ W.variableEquiv.symm)
    (fun e he ↦ W.comp_mem_exponents.2 he) (fun e he ↦ W.comp_mem_exponents.1 ?_) ?_ ?_ ?_
  all_goals simp_all [Function.comp_assoc]

theorem rename_prod (e : W.Edge × Fin N → ℕ) :
    rename W.variableEquiv (∏ s, X s ^ e s : MvPolynomial (W.Edge × Fin N) R) =
      monomialOf (e ∘ W.variableEquiv.symm) := by
  rw [map_prod]
  exact Fintype.prod_equiv W.variableEquiv _ _ fun s ↦ by simp

variable [IsDomain R]

/-- Every polynomial is a combination of monomials with bounded exponents, with symmetric
coefficients. -/
theorem exists_eq_sum (p : MvPolynomial (W.Edge × Fin N) R) :
    ∃ f : (W.Edge × Fin N → ℕ) → MvPolynomial (W.Edge × Fin N) R,
      (∀ e, f e ∈ W.symmetricPolynomials R) ∧
        p = ∑ e ∈ W.exponents, f e * ∏ s, X s ^ e s := by
  classical
  let c := W.variableColour
  let A := Algebra.adjoin R (Set.range (Singular.blockVar R c fun a ↦ (Finset.univ.filter
    fun b ↦ c b = a).card))
  have h := exists_sum_boxExponents_of_mem_adjoin c (fun _ ↦ rfl) 0 (Nat.zero_le _)
    (rename W.variableEquiv p) (Algebra.adjoin_mono Set.subset_union_right (by
      simp [Set.ofPred_true, MvPolynomial.adjoin_range_X]))
  obtain ⟨a, ha, hp⟩ : ∃ a : (Fin (Fintype.card W.Edge * N) → ℕ) → MvPolynomial _ R,
      (∀ e, a e ∈ A) ∧ rename W.variableEquiv p = ∑ e ∈ blockExponents c, a e * monomialOf e := by
    generalize rename W.variableEquiv p = q at h
    induction h using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨t, ht, e, he, rfl⟩ := hg
      refine ⟨Pi.single e t, fun e' ↦ ?_, ?_⟩
      · obtain rfl | he' := eq_or_ne e' e
        · rwa [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne he']
          exact zero_mem _
      · rw [Finset.sum_eq_single_of_mem e (by simpa [blockExponents] using he) fun e' _ he' ↦ by
          rw [Pi.single_eq_of_ne he', zero_mul], Pi.single_eq_same]
    | zero => exact ⟨0, fun _ ↦ zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, fun e ↦ add_mem (ha e) (hb e), by simp [add_mul, Finset.sum_add_distrib]⟩
    | smul r x _ hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨r • a, fun e ↦ Subalgebra.smul_mem _ (ha e) r, by simp [Finset.smul_sum]⟩
  refine ⟨fun e ↦ rename W.variableEquiv.symm (a (e ∘ W.variableEquiv.symm)), fun e ↦ ?_,
    rename_injective _ W.variableEquiv.injective ?_⟩
  · refine W.rename_mem_blockInvariants.1 ?_
    rw [rename_rename, Equiv.self_comp_symm, rename_id_apply]
    exact Algebra.adjoin_le (Set.range_subset_iff.2 (blockVar_mem_blockInvariants c)) (ha _)
  · rw [hp, sum_blockExponents, map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [map_mul, rename_prod, rename_rename, Equiv.self_comp_symm, rename_id_apply]

/-- The symmetric coefficients are unique. -/
theorem eq_zero_of_sum_eq_zero {f : (W.Edge × Fin N → ℕ) → MvPolynomial (W.Edge × Fin N) R}
    (hf : ∀ e ∈ W.exponents, f e ∈ W.symmetricPolynomials R)
    (h : ∑ e ∈ W.exponents, f e * ∏ s, X s ^ e s = 0) :
    ∀ e ∈ W.exponents, f e = 0 := by
  have key := eq_zero_of_sum_mul_monomialOf_eq_zero W.variableColour
    (fun e ↦ rename W.variableEquiv (f (e ∘ W.variableEquiv)))
    (fun e he ↦ W.rename_mem_blockInvariants.2 (hf _ (W.comp_mem_exponents.2 he))) ?_
  · refine fun e he ↦ rename_injective _ W.variableEquiv.injective ?_
    have := key (e ∘ W.variableEquiv.symm)
      (W.comp_mem_exponents.1 (by simpa [Function.comp_assoc] using he))
    simpa [Function.comp_assoc] using this
  · rw [sum_blockExponents, ← map_zero (rename W.variableEquiv), ← h, map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [map_mul, rename_prod, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

/-- A symmetric polynomial is the coefficient of the first monomial. -/
theorem apply_zero_eq_sum {f : (W.Edge × Fin N → ℕ) → MvPolynomial (W.Edge × Fin N) R}
    (hf : ∀ e, f e ∈ W.symmetricPolynomials R)
    (h : ∑ e ∈ W.exponents, f e * ∏ s, X s ^ e s ∈ W.symmetricPolynomials R) :
    f 0 = ∑ e ∈ W.exponents, f e * ∏ s, X s ^ e s := by
  classical
  set p := ∑ e ∈ W.exponents, f e * ∏ s, X s ^ e s with hp
  have key := W.eq_zero_of_sum_eq_zero (f := f - Pi.single 0 p)
    (fun e _ ↦ sub_mem (hf e) (by
      obtain rfl | he := eq_or_ne e 0
      · rwa [Pi.single_eq_same]
      · exact (Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial _ R) he p).symm ▸ zero_mem _)) (by
    simp_rw [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [← hp, Finset.sum_eq_single_of_mem 0 W.zero_mem_exponents fun e _ he ↦ by
      rw [Pi.single_eq_of_ne he, zero_mul]]
    simp) 0 W.zero_mem_exponents
  rwa [Pi.sub_apply, Pi.single_eq_same, sub_eq_zero] at key

end Free

end WebsterWilliamson.Web
