/-
Twisted cochains of degree one and crossed homomorphisms of the fundamental group.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Linking.LoopCocycle
import Canon.Lemmas.TopologicalTheories.Rank.Model.RootModule
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Twisted cochains of degree one modulo a polynomial

Let the coefficient system of a path connected space be the degree of its fundamental group, and
let the Alexander module of that group be cyclic on a loop with annihilator `p²`,
`p = t + t⁻¹ - 1`, in the form that crossed homomorphisms see it. Then twisted cochains of degree
one with coboundary divisible by a polynomial `r` prime to `1 - t` are, modulo `r`, known from
their value on that loop.

## Main results

* `FarTopology.Rank.Linking.exists_dvd_sub_coboundary`: a cochain zero on the loop is exact.
* `FarTopology.Rank.Linking.dvd_rootElement_sq_mul`: the value on the loop is killed by `p²`.
* `FarTopology.Rank.Linking.exists_cochain_value_one`: the value one occurs modulo `p²`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex
open TopManifold TopManifold.IsEquivariantL2Signature
open MonoidAlgebra Multiplicative LaurentPolynomial
open TopologicalFour.InfiniteRank

noncomputable section

namespace FarTopology.Rank.Linking

/-- The group algebra of the infinite cyclic group. -/
abbrev LaurentAlgebra : Type := MonoidAlgebra ℂ (Multiplicative ℤ)

/-- The monomial of a degree. -/
abbrev monomial (g : Multiplicative ℤ) : LaurentAlgebra := MonoidAlgebra.single g 1

/-- The element `t - 1 + t⁻¹` is prime to `1 - t`. -/
theorem isCoprime_one_sub_rootElement : IsCoprime (1 - monomial (ofAdd 1)) rootElement := by
  refine ⟨-(monomial (ofAdd (-1)) * (1 - monomial (ofAdd 1))), 1, ?_⟩
  have h : monomial (ofAdd (-1)) * monomial (ofAdd 1) = 1 := by
    rw [monomial, monomial, single_mul_single, ← ofAdd_add]
    simp [one_def]
  rw [rootElement]
  linear_combination (-(monomial (ofAdd 1)) + 2) * h

/-- The action of the integral Laurent polynomials on a module over the group algebra. -/
@[reducible] def laurentModule (A : Type) [AddCommGroup A] [Module LaurentAlgebra A] :
    Module ℤ[T;T⁻¹] A :=
  Module.compHom A laurentMap

/-- The form in which crossed homomorphisms see a group whose complex Alexander module is cyclic
on `η` with annihilator `p²`: in a module over the group algebra where `1 - t` acts bijectively,
the value at `η` is killed by `p²`, every such value occurs, and a crossed homomorphism that is
zero at `η` is principal. -/
def IsAlexanderPair {P : Type*} [Group P] (deg : P →* Multiplicative ℤ) (η : P) : Prop :=
  deg η = 1 ∧
    ∀ (A : Type) [AddCommGroup A] [Module LaurentAlgebra A],
      letI := laurentModule A
      Function.Bijective (fun y : A => (1 - T 1 : ℤ[T;T⁻¹]) • y) →
      (∀ φ : P →* Model.Values A, (∀ g, (φ g).right = deg g) →
        Model.rootPoly ^ 2 • (φ η).left.toAdd = 0) ∧
      (∀ u : A, Model.rootPoly ^ 2 • u = 0 →
        ∃ φ : P →* Model.Values A, (∀ g, (φ g).right = deg g) ∧ (φ η).left.toAdd = u) ∧
      ∀ φ : P →* Model.Values A, (∀ g, (φ g).right = deg g) → (φ η).left.toAdd = 0 →
        ∃ c : A, ∀ g, (φ g).left.toAdd = c - (T (deg g).toAdd : ℤ[T;T⁻¹]) • c

variable {X : Type} [TopologicalSpace X] {a : singularCochain X (Multiplicative ℤ) 1}

/-- The coboundary of a cochain of degree one on a triangle. -/
theorem equivariantCoboundary_one (v : singularCochain X LaurentAlgebra 1)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) :
    equivariantCoboundary a v σ =
      monomial (a ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ)) *
          v ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) -
        v ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ) +
          v ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ) := by
  have h01 : SimplexCategory.mkOfLe (0 : Fin 3) 1 (by decide) = SimplexCategory.δ 2 :=
    SimplexCategory.Hom.ext _ _ (by ext k; fin_cases k <;> rfl)
  simp [equivariantCoboundary, Fin.sum_univ_two, edgeValue, h01, sub_eq_add_neg, add_assoc]
  exact Or.inl rfl

/-- The coboundary of a cochain of degree zero on an edge. -/
theorem equivariantCoboundary_zero (c : singularCochain X LaurentAlgebra 0)
    (e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
    equivariantCoboundary a c e =
      monomial (a e) * c ((TopCat.toSSet.obj (TopCat.of X)).δ 0 e) -
        c ((TopCat.toSSet.obj (TopCat.of X)).δ 1 e) := by
  have h01 : SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide) = 𝟙 ⦋1⦌ :=
    SimplexCategory.Hom.ext _ _ (by ext k; fin_cases k <;> rfl)
  simp [equivariantCoboundary, edgeValue, h01, sub_eq_add_neg]

section Quotient

variable (r : LaurentAlgebra)

/-- The Laurent polynomials modulo `r`. -/
abbrev Modulo : Type := LaurentAlgebra ⧸ Ideal.span {r}

/-- The action of the integral Laurent polynomials modulo `r`. -/
@[reducible] def moduloModule : Module ℤ[T;T⁻¹] (Modulo r) :=
  laurentModule (Modulo r)

/-- The class modulo `r`. -/
abbrev modulo : LaurentAlgebra →+* Modulo r := Ideal.Quotient.mk (Ideal.span {r})

variable {r}

/-- The class is zero exactly for the multiples of `r`. -/
theorem modulo_eq_zero_iff {y : LaurentAlgebra} : modulo r y = 0 ↔ r ∣ y := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- The action of a polynomial on a class. -/
theorem smul_modulo (q : ℤ[T;T⁻¹]) (y : LaurentAlgebra) :
    letI := moduloModule r; q • modulo r y = modulo r (laurentMap q * y) :=
  ((Ideal.Quotient.mk (Ideal.span {r})).map_mul _ _).symm

/-- Where `r` is prime to `1 - t`, that element acts bijectively. -/
theorem bijective_one_sub_smul (hr : IsCoprime (1 - monomial (ofAdd 1)) r) :
    letI := moduloModule r
    Function.Bijective (fun y : Modulo r => (1 - T 1 : ℤ[T;T⁻¹]) • y) := by
  obtain ⟨s, t, h⟩ := hr
  have hs : modulo r (laurentMap (1 - T 1)) * modulo r s = 1 := by
    rw [map_sub, map_one, laurentMap_T, ← map_mul, ← sub_eq_zero, ← map_one (modulo r), ← map_sub,
      modulo_eq_zero_iff]
    exact ⟨-t, by linear_combination h⟩
  exact Function.bijective_iff_has_inverse.2 ⟨fun y => modulo r s * y,
    fun y => by
      show modulo r s * (modulo r (laurentMap (1 - T 1)) * y) = y
      rw [← mul_assoc, mul_comm (modulo r s), hs, one_mul],
    fun y => by
      show modulo r (laurentMap (1 - T 1)) * (modulo r s * y) = y
      rw [← mul_assoc, hs, one_mul]⟩

/-- The cocycle in the semidirect product of a cochain modulo `r`. -/
def crossedCochain (r : LaurentAlgebra) (a : singularCochain X (Multiplicative ℤ) 1)
    (v : singularCochain X LaurentAlgebra 1) :
    letI := moduloModule r; singularCochain X (Model.Values (Modulo r)) 1 :=
  letI := moduloModule r
  fun e => ⟨ofAdd (modulo r (v e)), a e⟩

/-- It is a cocycle when the coboundary is divisible by `r`. -/
theorem isGroupCocycle_crossedCochain (ha : IsGroupCocycle a)
    {v : singularCochain X LaurentAlgebra 1} (hv : ∀ σ, r ∣ equivariantCoboundary a v σ) :
    letI := moduloModule r; IsGroupCocycle (crossedCochain r a v) := by
  let := moduloModule r
  refine Rho.isGroupCocycle_of_isCocycle fun σ =>
    SemidirectProduct.ext ?_ (isCocycle_of_isGroupCocycle ha σ)
  refine toAdd.injective ?_
  simp only [crossedCochain, SemidirectProduct.mul_left, Alexander.tAut_apply, toAdd_mul,
    toAdd_ofAdd, smul_modulo, laurentMap_T, ofAdd_toAdd]
  rw [← map_add, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  convert hv σ using 1
  rw [equivariantCoboundary_one]
  abel

/-- The class of the loop in the homomorphism of the crossed cochain. -/
theorem cocycleHom_crossedCochain_left (ha : IsGroupCocycle a)
    {v : singularCochain X LaurentAlgebra 1} (hv : ∀ σ, r ∣ equivariantCoboundary a v σ) {x : X}
    (γ : Path x x) (hγ : a (ofPath γ) = 1) :
    letI := moduloModule r
    (cocycleHom (isGroupCocycle_crossedCochain ha hv) x
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).left.toAdd =
        -modulo r (v (ofPath γ)) := by
  let := moduloModule r
  rw [cocycleHom_mk, SemidirectProduct.inv_left]
  simp [crossedCochain, hγ]

end Quotient

variable [PathConnectedSpace X] (ha : IsGroupCocycle a) {x : X} {γ : Path x x}
  (hP : IsAlexanderPair (cocycleHom ha x)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
include hP

omit [PathConnectedSpace X] in
/-- The loop has degree zero. -/
theorem loop_degree : a (ofPath γ) = 1 := inv_eq_one.1 ((cocycleHom_mk ha x γ).symm.trans hP.1)

omit [PathConnectedSpace X] in
/-- **The value on the loop is killed by `p²`.** -/
theorem dvd_rootElement_sq_mul {r : LaurentAlgebra} (hr : IsCoprime (1 - monomial (ofAdd 1)) r)
    {v : singularCochain X LaurentAlgebra 1} (hv : ∀ σ, r ∣ equivariantCoboundary a v σ) :
    r ∣ rootElement * rootElement * v (ofPath γ) := by
  let := moduloModule r
  have h := (hP.2 (Modulo r) (bijective_one_sub_smul hr)).1
    (cocycleHom (isGroupCocycle_crossedCochain ha hv) x) fun g => by
      obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
      rfl
  rw [cocycleHom_crossedCochain_left ha hv γ (loop_degree ha hP), smul_neg, neg_eq_zero,
    smul_modulo, map_pow, laurentMap_rootPoly, modulo_eq_zero_iff, pow_two] at h
  exact h

/-- **A cochain that is zero on the loop is exact modulo `r`.** -/
theorem exists_dvd_sub_coboundary {r : LaurentAlgebra}
    (hr : IsCoprime (1 - monomial (ofAdd 1)) r) {v : singularCochain X LaurentAlgebra 1}
    (hv : ∀ σ, r ∣ equivariantCoboundary a v σ) (hvγ : r ∣ v (ofPath γ)) :
    ∃ c : singularCochain X LaurentAlgebra 0, ∀ e, r ∣ v e - equivariantCoboundary a c e := by
  let := moduloModule r
  set F := crossedCochain r a v
  have hF : IsGroupCocycle F := isGroupCocycle_crossedCochain ha hv
  have hright : ∀ g, (cocycleHom hF x g).right = cocycleHom ha x g := fun g => by
    obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
    rfl
  obtain ⟨m, hm⟩ := (hP.2 (Modulo r) (bijective_one_sub_smul hr)).2.2 _ hright (by
    rw [cocycleHom_crossedCochain_left ha hv γ (loop_degree ha hP), modulo_eq_zero_iff.2 hvγ,
      neg_zero])
  set F₀ : singularCochain X (Model.Values (Modulo r)) 1 := fun e =>
    ⟨ofAdd (m - (T (a e).toAdd : ℤ[T;T⁻¹]) • m), a e⟩ with hF₀
  have hF₀c : IsGroupCocycle F₀ := Rho.isGroupCocycle_of_isCocycle fun σ =>
    SemidirectProduct.ext (toAdd.injective (by
      simp only [F₀, SemidirectProduct.mul_left, Alexander.tAut_apply, toAdd_mul, toAdd_ofAdd]
      rw [← isCocycle_of_isGroupCocycle ha σ, toAdd_mul, smul_sub, smul_smul, ← T_add]
      abel)) (isCocycle_of_isGroupCocycle ha σ)
  obtain ⟨g, hgx, hg⟩ := exists_gauge_of_eq_on_loops hF₀c hF x fun δ => by
    have h := hm (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ))
    rw [cocycleHom_mk, cocycleHom_mk, SemidirectProduct.inv_left] at h
    refine inv_injective (SemidirectProduct.ext (toAdd.injective ?_) rfl)
    rw [SemidirectProduct.inv_left, SemidirectProduct.inv_left, h]
    simp only [F₀, Alexander.tAut_apply, toAdd_ofAdd, toAdd_inv, smul_neg, smul_sub, smul_smul,
      ← T_add, neg_add_cancel, T_zero, one_smul]
    abel
  have hgr : ∀ y, (g y).right = 1 := fun y => by
    have h := congrArg SemidirectProduct.right (hg (ofPath (PathConnectedSpace.somePath x y)))
    simp only [toMap_ofPath, SemidirectProduct.mul_right, SemidirectProduct.inv_right] at h
    simpa [F, F₀, crossedCochain, hgx] using h
  have hlift : ∀ y, ∃ l, modulo r l = (g y).left.toAdd - m := fun y =>
    Ideal.Quotient.mk_surjective _
  choose l hl using hlift
  refine ⟨fun τ => l (toMap τ (stdSimplex.vertex 0)), fun e => ?_⟩
  rw [equivariantCoboundary_zero, ← modulo_eq_zero_iff, map_sub, map_sub, sub_eq_zero]
  have hv0 : toMap ((TopCat.toSSet.obj (TopCat.of X)).δ 0 e) (stdSimplex.vertex 0) =
      toMap e (stdSimplex.vertex 1) := by
    rw [δ_eq_reindex, Knot.CassonGordon.toMap_reindex_vertex]; rfl
  have hv1 : toMap ((TopCat.toSSet.obj (TopCat.of X)).δ 1 e) (stdSimplex.vertex 0) =
      toMap e (stdSimplex.vertex 0) := by
    rw [δ_eq_reindex, Knot.CassonGordon.toMap_reindex_vertex]; rfl
  have h := congrArg (fun w : Model.Values (Modulo r) => w.left.toAdd) (hg e)
  simp only [F, F₀, crossedCochain, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    SemidirectProduct.inv_left, SemidirectProduct.inv_right, hgr, inv_one, one_mul,
    Alexander.tAut_apply, toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_one, T_zero, one_smul] at h
  rw [hv0, hv1, ← ofAdd_toAdd (a e), monomial, ← laurentMap_T, ← smul_modulo, hl, hl, h, smul_sub]
  abel

omit hP in
/-- **The value one occurs modulo `p²`.** -/
theorem exists_cochain_value_one (hP : IsAlexanderPair (cocycleHom ha x)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) :
    ∃ v : singularCochain X LaurentAlgebra 1,
      (∀ σ, rootElement * rootElement ∣ equivariantCoboundary a v σ) ∧
        rootElement * rootElement ∣ v (ofPath γ) - 1 := by
  set r := rootElement * rootElement
  let := moduloModule r
  have hr : IsCoprime (1 - monomial (ofAdd 1)) r :=
    isCoprime_one_sub_rootElement.mul_right isCoprime_one_sub_rootElement
  obtain ⟨φ, hφ, hφη⟩ := (hP.2 (Modulo r) (bijective_one_sub_smul hr)).2.1 (-modulo r 1) (by
    rw [smul_neg, smul_modulo, map_pow, laurentMap_rootPoly, mul_one, modulo_eq_zero_iff.2,
      neg_zero]
    rw [pow_two])
  obtain ⟨F, hF, hFa, hFφ⟩ := exists_lift_inducesHom ha SemidirectProduct.rightHom
    SemidirectProduct.inr (fun _ => rfl) x φ (MonoidHom.ext hφ)
  have hlift : ∀ e, ∃ l, modulo r l = (F e).left.toAdd := fun e =>
    Ideal.Quotient.mk_surjective _
  choose v hv using hlift
  refine ⟨v, fun σ => ?_, ?_⟩
  · have hright : ∀ e, (F e).right = a e := hFa
    have h := congrArg (fun w : Model.Values (Modulo r) => w.left.toAdd)
      (isCocycle_of_isGroupCocycle hF σ)
    simp only [SemidirectProduct.mul_left, Alexander.tAut_apply, toAdd_mul, toAdd_ofAdd, hright,
      ← hv, smul_modulo, laurentMap_T, ofAdd_toAdd] at h
    rw [← map_add, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
    rw [equivariantCoboundary_one]
    convert h using 1
    abel
  · have h := hFφ γ
    rw [Rho.pathSimplex_eq_ofPath] at h
    have h' := congrArg (fun w : Model.Values (Modulo r) => w.left.toAdd) h
    simp only [SemidirectProduct.inv_left, Alexander.tAut_apply, toAdd_ofAdd, toAdd_inv] at h'
    rw [← hv, show FundamentalGroup.fromPath ⟦γ⟧ =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) from rfl, hφη, hφ, hP.1] at h'
    simp only [toAdd_one, neg_neg, neg_zero, T_zero, one_smul] at h'
    rwa [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h'

end FarTopology.Rank.Linking
