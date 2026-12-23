/-
Facts on the Chekhov–Fock algebra of an ideal triangulation inside the algebra of its faces.
-/
import Canon.Skein.ChekhovFock.Subalgebra
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# The Chekhov–Fock algebra inside the algebra of the faces cut apart

Facts on `Surface.IdealTriangulation.chekhovFockSubalgebra`, the Chekhov–Fock algebra of an
ideal triangulation `T` as a subalgebra of the Chekhov–Fock algebra of the faces of `T` cut
apart, and on the elements `Surface.IdealTriangulation.splitGen` that generate it:

* the relations of the ambient algebra: the generators of the sides of one face satisfy the
  relations of the triangle algebra, those of different faces commute, and these relations
  present it;
* the value of the element of an edge: the product of the two generators when the edge is a side
  of two faces, the Weyl ordered product when it is two sides of one face, the generator when it
  is a side only once;
* the elements of the edges satisfy the relations of the Chekhov–Fock algebra of `T`, and the
  subalgebra they generate with their inverses is the image of the embedding
  `Surface.IdealTriangulation.splitHom` of `Skein.ChekhovFock R q T.side`;
* a monomial of the ambient algebra lies in the subalgebra exactly when its exponent is the same
  at the sides lying on the same edge.
-/

namespace Surface.IdealTriangulation

open Skein

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F]
  {R : Type*} [CommRing R] (T : IdealTriangulation S F E) (q : Rˣ)

/-! ### The algebra of the faces cut apart -/

section Ambient

variable [DecidableEq F]

/-- The edge form of the faces cut apart at two consecutive sides of one face. -/
theorem edgeForm_split_succ (f : F) (k : Fin 3) :
    Surface.edgeForm (fun (f : F) (k : Fin 3) => (f, k)) (Pi.single (f, k + 1) 1)
      (Pi.single (f, k) 1) = 1 := by
  rw [Surface.edgeForm_apply, Finset.sum_eq_single f]
  · simp only [Pi.single_apply, Prod.mk.injEq, true_and]
    fin_cases k <;> simp [Fin.sum_univ_three]
  · intro g _ hg
    simp [hg]
  · intro h
    exact absurd (Finset.mem_univ f) h

/-- The edge form of the faces cut apart at sides of different faces. -/
theorem edgeForm_split_of_ne {f g : F} (hfg : f ≠ g) (k l : Fin 3) :
    Surface.edgeForm (fun (f : F) (k : Fin 3) => (f, k)) (Pi.single (f, k) 1)
      (Pi.single (g, l) 1) = 0 := by
  rw [Surface.edgeForm_apply]
  refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun j _ => ?_
  simp only [Pi.single_apply, Prod.mk.injEq]
  by_cases hh : h = f
  · subst hh
    simp [hfg]
  · simp [hh]

/-- In the algebra of the faces cut apart the generators of the sides of one face satisfy the
relations of the triangle algebra: `X (f, k + 1) * X (f, k) = q ^ 2 • (X (f, k) * X (f, k + 1))`
for the sides `k`, `k + 1` in the counterclockwise order. -/
theorem split_gen_mul_gen (f : F) (k : Fin 3) :
    (ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, k + 1) :
        ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) *
        ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, k) =
      ((q ^ 2 : Rˣ) : R) •
        ((ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, k) :
            ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) *
          ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, k + 1)) := by
  rw [ChekhovFock.gen_mul_gen, edgeForm_split_succ, mul_one]
  rfl

/-- In the algebra of the faces cut apart the generators of sides of different faces commute. -/
theorem split_gen_commute {f g : F} (hfg : f ≠ g) (k l : Fin 3) :
    (ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, k) :
        ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) *
        ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (g, l) =
      (ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (g, l) :
          ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) *
        ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, k) := by
  rw [ChekhovFock.gen_mul_gen, edgeForm_split_of_ne hfg, mul_zero, zpow_zero, Units.val_one,
    one_smul]

/-- The algebra of the faces cut apart is presented by the generators of the sides of the faces,
their inverses, the relations of the triangle algebra between the generators of one face and the
commutation of the generators of different faces, that is, it is the tensor product of the
triangle algebras of the faces: units `u (f, k)` of an algebra `B` with these relations are the
images of the generators under exactly one algebra map to `B`. -/
theorem existsUnique_algHom_split_gen {B : Type*} [Ring B] [Algebra R B] (u : F × Fin 3 → Bˣ)
    (htri : ∀ f k, (u (f, k + 1) : B) * u (f, k) =
      ((q ^ 2 : Rˣ) : R) • ((u (f, k) : B) * u (f, k + 1)))
    (hcomm : ∀ f g, f ≠ g → ∀ k l, (u (f, k) : B) * u (g, l) = u (g, l) * u (f, k)) :
    ∃! φ : ChekhovFock R q (fun (f : F) (k : Fin 3) => (f, k)) →ₐ[R] B,
      ∀ p, φ (ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) p) = u p := by
  refine ChekhovFock.existsUnique_algHom_gen q _ u ?_
  rintro ⟨f, a⟩ ⟨g, b⟩
  by_cases hfg : f = g
  · subst hfg
    have hab : ∀ a b : Fin 3, a = b ∨ a = b + 1 ∨ b = a + 1 := by decide
    rcases hab a b with rfl | rfl | rfl
    · rw [Surface.edgeForm_self, mul_zero, zpow_zero, Units.val_one, one_smul]
    · rw [edgeForm_split_succ, mul_one]
      exact htri f b
    · have h : (q ^ (2 * (-1 : ℤ))) * q ^ 2 = 1 := by
        rw [← zpow_natCast q 2, ← zpow_add]
        exact zpow_zero q
      rw [Surface.edgeForm_antisymm, edgeForm_split_succ, htri f a, smul_smul,
        ← Units.val_mul (q ^ (2 * (-1 : ℤ))) (q ^ 2), h, Units.val_one, one_smul]
  · rw [edgeForm_split_of_ne hfg, mul_zero, zpow_zero, Units.val_one, one_smul]
    exact hcomm f g hfg a b

end Ambient

/-! ### The elements of the edges -/

/-- Reading a weight on the edges at the sides of the faces: the side `(f, k)` gets the value of
the weight at the edge `T.side f k`. -/
def sideWeight : (E → ℤ) →+ (F × Fin 3 → ℤ) where
  toFun k p := k (T.side p.1 p.2)
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Fintype F] in
/-- The weight read at the side `(f, k)` is the value of the weight at the edge `T.side f k`. -/
theorem sideWeight_apply (k : E → ℤ) (p : F × Fin 3) :
    T.sideWeight k p = k (T.side p.1 p.2) :=
  rfl

omit [Fintype F] in
/-- Different weights on the edges are different on the sides, every edge being a side. -/
theorem sideWeight_injective : Function.Injective T.sideWeight := by
  intro a b hab
  funext e
  obtain ⟨f, k, rfl⟩ := T.side_surjective e
  exact congrFun hab (f, k)

/-- The edge form of the faces cut apart, on weights read from the edges, is the edge form of
the triangulation. -/
theorem edgeForm_sideWeight (a b : E → ℤ) :
    Surface.edgeForm (fun (f : F) (k : Fin 3) => (f, k)) (T.sideWeight a) (T.sideWeight b) =
      Surface.edgeForm T.side a b :=
  rfl

omit [Fintype F] in
/-- A weight on the sides is read from a weight on the edges exactly when it takes the same
value at the sides lying on the same edge. -/
theorem mem_mrange_sideWeight_iff {l : F × Fin 3 → ℤ} :
    l ∈ AddMonoidHom.mrange T.sideWeight ↔
      ∀ p p' : F × Fin 3, T.side p.1 p.2 = T.side p'.1 p'.2 → l p = l p' := by
  constructor
  · rintro ⟨k, rfl⟩ p p' h
    rw [sideWeight_apply, sideWeight_apply, h]
  · intro h
    choose f k hfk using T.side_surjective
    refine ⟨fun e => l (f e, k e), ?_⟩
    funext p
    exact h _ _ (hfk _)

section

variable [DecidableEq E]

omit [Fintype F] in
/-- The weight on the sides that is `n` at the sides lying on the edge `i` and `0` at the other
sides is the weight `n` at `i` read at the sides. -/
theorem sideWeight_single (i : E) (n : ℤ) :
    T.sideWeight (Pi.single i n) = fun p => if T.side p.1 p.2 = i then n else 0 := by
  funext p
  rw [sideWeight_apply, Pi.single_apply]

/-- The element of an edge is the monomial whose exponent is `1` at the sides lying on it. -/
theorem coe_splitGen (i : E) :
    (T.splitGen q i : ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) =
      ChekhovFock.monomial q (fun (f : F) (k : Fin 3) => (f, k))
        fun p => if T.side p.1 p.2 = i then 1 else 0 :=
  rfl

/-- The inverse of the element of an edge is the monomial whose exponent is `-1` at the sides
lying on it. -/
theorem coe_splitGen_inv (i : E) :
    (((T.splitGen q i)⁻¹ : (ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k))ˣ) :
        ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) =
      ChekhovFock.monomial q (fun (f : F) (k : Fin 3) => (f, k))
        fun p => if T.side p.1 p.2 = i then -1 else 0 := by
  rw [Units.inv_eq_of_mul_eq_one_right]
  rw [coe_splitGen, ChekhovFock.monomial_mul_monomial, ← sideWeight_single, ← sideWeight_single,
    edgeForm_sideWeight, ← map_add, ← Pi.single_add, add_neg_cancel, Pi.single_zero, map_zero,
    ChekhovFock.monomial_zero]
  have h : (Pi.single i (-1) : E → ℤ) = -Pi.single i 1 := by
    rw [← Pi.single_neg]
  rw [h, map_neg, Surface.edgeForm_self, neg_zero, zpow_zero, Units.val_one, one_smul]

variable [DecidableEq F]

/-- An edge that is a side of two different faces gets the product of the generators of these
two sides, which commute: the element `A ⊗ B` of the tensor product of the triangle algebras. -/
theorem coe_splitGen_of_ne {f g : F} (hfg : f ≠ g) {a b : Fin 3} {i : E} (hf : T.side f a = i)
    (hg : T.side g b = i) :
    (T.splitGen q i : ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) =
      (ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, a) :
          ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) *
        ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (g, b) := by
  have hw : (fun p : F × Fin 3 => if T.side p.1 p.2 = i then (1 : ℤ) else 0) =
      Pi.single (f, a) 1 + Pi.single (g, b) 1 := by
    funext p
    have hne : (f, a) ≠ (g, b) := fun h => hfg (congrArg Prod.fst h)
    rw [Pi.add_apply, Pi.single_apply, Pi.single_apply]
    by_cases hp : T.side p.1 p.2 = i
    · rw [if_pos hp]
      rcases T.side_le_two p (f, a) (g, b) (hp.trans hf.symm) (hf.trans hg.symm) with h | h | h
      · rw [if_pos h, if_neg (h ▸ hne), add_zero]
      · exact absurd h hne
      · rw [if_pos h, if_neg (h ▸ hne.symm), zero_add]
    · rw [if_neg hp, if_neg, if_neg, add_zero]
      · rintro rfl
        exact hp hg
      · rintro rfl
        exact hp hf
  rw [coe_splitGen, hw, ChekhovFock.monomial_single_add_single, edgeForm_split_of_ne hfg, mul_zero,
    neg_zero, zpow_zero, Units.val_one, one_smul, zpow_one, zpow_one]

/-- An edge that is two sides `k`, `k + 1` of one face gets the Weyl ordered product of their
generators `B = X (f, k)` and `A = X (f, k + 1)`: the element `q⁻¹ • (A * B)`.  The side
`k + 1` comes before the side `k` counterclockwise around their common vertex `k + 1`. -/
theorem coe_splitGen_of_succ {f : F} {k : Fin 3} {i : E} (h0 : T.side f k = i)
    (h1 : T.side f (k + 1) = i) :
    (T.splitGen q i : ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) =
      ((q⁻¹ : Rˣ) : R) •
        ((ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, k + 1) :
            ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) *
          ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, k)) := by
  have hw : (fun p : F × Fin 3 => if T.side p.1 p.2 = i then (1 : ℤ) else 0) =
      Pi.single (f, k + 1) 1 + Pi.single (f, k) 1 := by
    funext p
    have hk : ∀ j : Fin 3, j + 1 ≠ j := by decide
    have hne : (f, k + 1) ≠ (f, k) := fun h => hk k (congrArg Prod.snd h)
    rw [Pi.add_apply, Pi.single_apply, Pi.single_apply]
    by_cases hp : T.side p.1 p.2 = i
    · rw [if_pos hp]
      rcases T.side_le_two p (f, k + 1) (f, k) (hp.trans h1.symm) (h1.trans h0.symm) with h | h | h
      · rw [if_pos h, if_neg (h ▸ hne), add_zero]
      · exact absurd h hne
      · rw [if_pos h, if_neg (h ▸ hne.symm), zero_add]
    · rw [if_neg hp, if_neg, if_neg, add_zero]
      · rintro rfl
        exact hp h0
      · rintro rfl
        exact hp h1
  rw [coe_splitGen, hw, ChekhovFock.monomial_single_add_single, edgeForm_split_succ, mul_one,
    mul_one, zpow_neg, zpow_one, zpow_one, zpow_one]

/-- The same element with the two generators in the other order: `q • (B * A)`. -/
theorem coe_splitGen_of_succ' {f : F} {k : Fin 3} {i : E} (h0 : T.side f k = i)
    (h1 : T.side f (k + 1) = i) :
    (T.splitGen q i : ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) =
      (q : R) •
        ((ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, k) :
            ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) *
          ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, k + 1)) := by
  rw [coe_splitGen_of_succ T q h0 h1, split_gen_mul_gen, smul_smul, ← Units.val_mul]
  congr 2
  rw [pow_two, inv_mul_cancel_left]

/-- An edge that is a side only once, a boundary edge, gets the generator of that side. -/
theorem coe_splitGen_of_unique {f : F} {a : Fin 3} {i : E} (hf : T.side f a = i)
    (h : ∀ p : F × Fin 3, T.side p.1 p.2 = i → p = (f, a)) :
    (T.splitGen q i : ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) =
      ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) (f, a) := by
  have hw : (fun p : F × Fin 3 => if T.side p.1 p.2 = i then (1 : ℤ) else 0) =
      Pi.single (f, a) 1 := by
    funext p
    rw [Pi.single_apply]
    by_cases hp : T.side p.1 p.2 = i
    · rw [if_pos hp, if_pos (h p hp)]
    · rw [if_neg hp, if_neg]
      rintro rfl
      exact hp hf
  rw [coe_splitGen, hw, ChekhovFock.coe_gen]

end

/-! ### The subalgebra -/

/-- The embedding of the Chekhov–Fock algebra of the triangulation `T` in the algebra of its
faces cut apart: the algebra map sending the monomial of a weight on the edges to the monomial
of that weight read at the sides. -/
noncomputable def splitHom :
    ChekhovFock R q T.side →ₐ[R] ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k) :=
  QuantumTorus.map T.sideWeight T.edgeForm_sideWeight

/-- The embedding `splitHom` sends the monomial of a weight on the edges to the monomial of that
weight read at the sides of the faces. -/
theorem splitHom_monomial (k : E → ℤ) :
    T.splitHom q (ChekhovFock.monomial q T.side k) =
      ChekhovFock.monomial q (fun (f : F) (k : Fin 3) => (f, k)) (T.sideWeight k) := by
  rw [ChekhovFock.monomial_eq_e, ChekhovFock.monomial_eq_e]
  exact QuantumTorus.map_e T.sideWeight T.edgeForm_sideWeight k

/-- The embedding is injective. -/
theorem splitHom_injective : Function.Injective (T.splitHom (R := R) q) :=
  QuantumTorus.map_injective T.sideWeight T.edgeForm_sideWeight T.sideWeight_injective

/-- The image of the embedding is spanned by the monomials whose exponents are read from the
edges. -/
theorem range_splitHom :
    (T.splitHom (R := R) q).range =
      QuantumTorus.latticeSubalgebra q (Surface.edgeForm fun (f : F) (k : Fin 3) => (f, k))
        (AddMonoidHom.mrange T.sideWeight) :=
  QuantumTorus.range_map T.sideWeight T.edgeForm_sideWeight

section

variable [DecidableEq E]

/-- The embedding sends the generator of an edge to the element of that edge. -/
theorem splitHom_gen (i : E) :
    T.splitHom q (ChekhovFock.gen q T.side i) = T.splitGen q i := by
  rw [ChekhovFock.coe_gen, splitHom_monomial, sideWeight_single, coe_splitGen]

/-- The embedding sends the inverse of the generator of an edge to the inverse of the element
of that edge. -/
theorem splitHom_gen_inv (i : E) :
    T.splitHom q (((ChekhovFock.gen q T.side i)⁻¹ : (ChekhovFock R q T.side)ˣ) :
        ChekhovFock R q T.side) =
      ((T.splitGen q i)⁻¹ : (ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k))ˣ) := by
  rw [ChekhovFock.coe_gen_inv, splitHom_monomial, sideWeight_single, coe_splitGen_inv]

/-- The elements of the edges satisfy the relations of the Chekhov–Fock algebra of the
triangulation: `X i * X j = q ^ (2 * σ i j) • (X j * X i)`, with `σ i j` the value of the edge
form of `T` on the basis weights of the two edges. -/
theorem splitGen_mul_splitGen (i j : E) :
    (T.splitGen q i : ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) * T.splitGen q j =
      ((q ^ (2 * Surface.edgeForm T.side (Pi.single i 1) (Pi.single j 1)) : Rˣ) : R) •
        ((T.splitGen q j : ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) *
          T.splitGen q i) := by
  rw [← splitHom_gen, ← splitHom_gen, ← map_mul, ChekhovFock.gen_mul_gen, map_smul, map_mul]

/-- The Chekhov–Fock algebra of the triangulation inside the algebra of the faces cut apart is
the image of the embedding `splitHom`. -/
theorem chekhovFockSubalgebra_eq_range :
    T.chekhovFockSubalgebra (R := R) q = (T.splitHom q).range := by
  have hfin : Finite E := T.finite_edges
  rw [← Algebra.map_top, ← ChekhovFock.adjoin_gen q T.side, AlgHom.map_adjoin, Set.image_union,
    ← Set.range_comp, ← Set.range_comp, chekhovFockSubalgebra]
  congr 3
  · funext i
    exact (splitHom_gen T q i).symm
  · funext i
    exact (splitHom_gen_inv T q i).symm

/-- The Chekhov–Fock algebra of the triangulation inside the algebra of the faces cut apart is
spanned by the monomials whose exponents are read from the edges. -/
theorem chekhovFockSubalgebra_eq_latticeSubalgebra :
    T.chekhovFockSubalgebra (R := R) q =
      QuantumTorus.latticeSubalgebra q (Surface.edgeForm fun (f : F) (k : Fin 3) => (f, k))
        (AddMonoidHom.mrange T.sideWeight) := by
  rw [chekhovFockSubalgebra_eq_range, range_splitHom]

/-- The Chekhov–Fock algebra of the triangulation, as the quantum torus of its edge form, is
isomorphic to its Chekhov–Fock algebra inside the algebra of the faces cut apart, by an
isomorphism sending the generator of every edge to the element of that edge. -/
theorem exists_algEquiv_chekhovFockSubalgebra :
    ∃ φ : ChekhovFock R q T.side ≃ₐ[R] T.chekhovFockSubalgebra (R := R) q,
      ∀ i, (φ (ChekhovFock.gen q T.side i) : ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) =
        T.splitGen q i := by
  rw [chekhovFockSubalgebra_eq_range]
  exact ⟨AlgEquiv.ofInjective (T.splitHom q) (T.splitHom_injective q), fun i => splitHom_gen T q i⟩

/-- Over a nontrivial ring a monomial of the algebra of the faces cut apart lies in the
Chekhov–Fock algebra of the triangulation exactly when its exponent is the same at the sides
lying on the same edge. -/
theorem monomial_mem_chekhovFockSubalgebra_iff [Nontrivial R] {l : F × Fin 3 → ℤ} :
    ChekhovFock.monomial q (fun (f : F) (k : Fin 3) => (f, k)) l ∈
        T.chekhovFockSubalgebra (R := R) q ↔
      ∀ p p' : F × Fin 3, T.side p.1 p.2 = T.side p'.1 p'.2 → l p = l p' := by
  rw [chekhovFockSubalgebra_eq_latticeSubalgebra, ChekhovFock.monomial_eq_e,
    QuantumTorus.e_mem_latticeSubalgebra_iff, mem_mrange_sideWeight_iff]

/-- Over a nontrivial ring the generator of a side of a face lies in the Chekhov–Fock algebra of
the triangulation only when no other side lies on its edge. -/
theorem gen_mem_chekhovFockSubalgebra_iff [Nontrivial R] [DecidableEq F] {p : F × Fin 3} :
    (ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) p :
        ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) ∈ T.chekhovFockSubalgebra (R := R) q ↔
      ∀ p' : F × Fin 3, T.side p'.1 p'.2 = T.side p.1 p.2 → p' = p := by
  rw [ChekhovFock.coe_gen, monomial_mem_chekhovFockSubalgebra_iff]
  constructor
  · intro h p' hp'
    by_contra hne
    have h1 := h p' p hp'
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1
    exact zero_ne_one h1
  · intro h p1 p2 h12
    by_cases h1 : T.side p1.1 p1.2 = T.side p.1 p.2
    · rw [h p1 h1, h p2 (h12.symm.trans h1)]
    · rw [Pi.single_eq_of_ne, Pi.single_eq_of_ne]
      · rintro rfl
        exact h1 h12
      · rintro rfl
        exact h1 rfl

/-- Over a nontrivial ring the Chekhov–Fock algebra of the triangulation is the whole algebra of
the faces cut apart exactly when no two sides lie on the same edge. -/
theorem chekhovFockSubalgebra_eq_top_iff [Nontrivial R] [DecidableEq F] :
    T.chekhovFockSubalgebra (R := R) q = ⊤ ↔
      Function.Injective fun p : F × Fin 3 => T.side p.1 p.2 := by
  constructor
  · intro h p p' hpp'
    have hp : (ChekhovFock.gen q (fun (f : F) (k : Fin 3) => (f, k)) p' :
        ChekhovFock R q fun (f : F) (k : Fin 3) => (f, k)) ∈
          T.chekhovFockSubalgebra (R := R) q := by
      rw [h]
      exact Algebra.mem_top
    exact (T.gen_mem_chekhovFockSubalgebra_iff q).mp hp p hpp'
  · intro h
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span R
        (Set.range (ChekhovFock.monomial (R := R) q fun (f : F) (k : Fin 3) => (f, k))) := by
      rw [ChekhovFock.span_monomial]
      trivial
    rw [← Subalgebra.mem_toSubmodule]
    refine Submodule.span_le.mpr ?_ hx
    rintro _ ⟨l, rfl⟩
    exact (T.monomial_mem_chekhovFockSubalgebra_iff q).mpr fun p p' hpp' => by rw [h hpp']

end

end Surface.IdealTriangulation
