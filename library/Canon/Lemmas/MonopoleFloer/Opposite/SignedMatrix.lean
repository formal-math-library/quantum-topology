/-
Matrices which correspond to each other up to signs have isomorphic homology.
-/
import Canon.Lemmas.MonopoleFloer.Opposite.Homology

/-!
# Homology and signs

A complex with two kinds of generators, whose differential goes from each kind to the other, may get
the opposite sign on the generators of one kind.  This does not change the homology.

## Main results

* `MonopoleFloer.nonempty_homology_equiv_of_comm`: maps with isomorphic homology.
* `MonopoleFloer.nonempty_matrixHomology_equiv_of_signs`: matrices which agree up to signs.
* `MonopoleFloer.checkMatrix_eq_neg_smul_hatMatrix`: the matrices of the two complexes for the flow
  run backwards.
-/

noncomputable section

namespace MonopoleFloer

variable {R : Type*} [CommRing R]

/-- Maps which differ by isomorphisms have isomorphic homology, if the isomorphism on the left is
one on the right, too. -/
theorem nonempty_homology_equiv_of_comm {M M' : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] {f : M →ₗ[R] M} {f' : M' →ₗ[R] M'} (e : M ≃ₗ[R] M')
    (g g' : M' ≃ₗ[R] M') (h : ∀ x, e (f x) = g (f' (e x))) (h' : ∀ x, g (f' x) = f' (g' x)) :
    Nonempty ((↥(LinearMap.ker f) ⧸ (LinearMap.range f).submoduleOf (LinearMap.ker f)) ≃ₗ[R]
      (↥(LinearMap.ker f') ⧸ (LinearMap.range f').submoduleOf (LinearMap.ker f'))) := by
  have hker : (LinearMap.ker f).map e.toLinearMap = LinearMap.ker f' := by
    ext x
    obtain ⟨x, rfl⟩ := e.surjective x
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearMap.mem_ker,
      LinearMap.mem_ker, ← map_eq_zero_iff _ e.injective, h, map_eq_zero_iff _ g.injective]
  refine ⟨Submodule.Quotient.equiv _ _
    ((e.submoduleMap _).trans (LinearEquiv.ofEq _ _ hker)) ?_⟩
  ext ⟨x, hx⟩
  rw [Submodule.mem_map_equiv]
  simp only [Submodule.submoduleOf, Submodule.mem_comap, LinearMap.mem_range]
  refine ⟨fun ⟨y, hy⟩ => ⟨g' (e y), ?_⟩, fun ⟨y, hy⟩ => ⟨e.symm (g'.symm y), e.injective ?_⟩⟩
  · rw [← h', ← h, hy]
    exact e.apply_symm_apply x
  · rw [h, h', LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hy]
    exact (e.apply_symm_apply x).symm

/-- **Matrices which agree up to signs** have isomorphic homology, if their entries join generators
of different kinds. -/
theorem nonempty_matrixHomology_equiv_of_signs {G G' : Type*} {k : G → G → R} {k' : G' → G' → R}
    (φ : G ≃ G') (ε p : G → ℤˣ) (h : ∀ x y, k' (φ x) (φ y) = -((ε x * ε y * p x) • k x y))
    (hp : ∀ x y, p x • k x y = -(p y • k x y)) :
    Nonempty (matrixHomology k ≃ₗ[R] matrixHomology k') := by
  let c : ℤˣ →* Rˣ := Units.map (Int.castRingHom R)
  have hc (u : ℤˣ) (r : R) : (c u : R) * r = u • r := by
    rw [Units.smul_def, zsmul_eq_mul]
    rfl
  let b := Finsupp.basisSingleOne (R := R) (ι := G)
  let b' := Finsupp.basisSingleOne (R := R) (ι := G')
  let e := b.equiv (b'.unitsSMul fun y => c (ε (φ.symm y))) φ
  let g := b'.equiv (b'.unitsSMul fun y => c (p (φ.symm y))) (Equiv.refl _)
  have he (x : G) (r : R) : e (Finsupp.single x r) = Finsupp.single (φ x) (ε x • r) := by
    have h1 : Finsupp.single x r = r • b x := by simp [b]
    rw [h1, map_smul, Module.Basis.equiv_apply, Module.Basis.unitsSMul_apply, φ.symm_apply_apply,
      smul_comm]
    refine (congrArg (c (ε x) • ·) (Finsupp.smul_single_one (φ x) r)).trans
      ((Finsupp.smul_single (c (ε x)) (φ x) r).trans (congrArg _ (hc (ε x) r)))
  have hg (x : G) (r : R) : g (Finsupp.single (φ x) r) = Finsupp.single (φ x) (p x • r) := by
    have h1 : Finsupp.single (φ x) r = r • b' (φ x) := by simp [b']
    rw [h1, map_smul, Module.Basis.equiv_apply, Module.Basis.unitsSMul_apply, Equiv.refl_apply,
      φ.symm_apply_apply, smul_comm]
    refine (congrArg (c (p x) • ·) (Finsupp.smul_single_one (φ x) r)).trans
      ((Finsupp.smul_single (c (p x)) (φ x) r).trans (congrArg _ (hc (p x) r)))
  have hk (x : G) : matrixEndomorphism k (Finsupp.single x 1) = ∑ᶠ y, Finsupp.single y (k x y) := by
    rw [matrixEndomorphism, Finsupp.linearCombination_single, one_smul]
  have hk' (x : G) : matrixEndomorphism k' (Finsupp.single (φ x) 1) =
      ∑ᶠ y, Finsupp.single (φ y) (k' (φ x) (φ y)) := by
    rw [matrixEndomorphism, Finsupp.linearCombination_single, one_smul]
    exact (finsum_comp_equiv φ).symm
  refine nonempty_homology_equiv_of_comm e g (g.trans (.neg R)) (fun v => ?_) fun v => ?_
  · refine LinearMap.congr_fun (f := e.toLinearMap ∘ₗ matrixEndomorphism k)
      (g := g.toLinearMap ∘ₗ matrixEndomorphism k' ∘ₗ e.toLinearMap)
      (Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_) v
    let A : (G' →₀ R) ≃+ (G' →₀ R) := DistribMulAction.toAddEquiv _ (ε x)
    have h1 : matrixEndomorphism k' (e (Finsupp.single x 1)) =
        A (matrixEndomorphism k' (Finsupp.single (φ x) 1)) := by
      rw [he, ← Finsupp.smul_single]
      exact LinearMap.map_smul_of_tower _ _ _
    show e (matrixEndomorphism k (Finsupp.single x 1)) =
      g (matrixEndomorphism k' (e (Finsupp.single x 1)))
    rw [h1, hk, hk']
    refine (e.toAddEquiv.map_finsum _).trans (((A.trans g.toAddEquiv).map_finsum _).trans
      (finsum_congr fun y => ?_)).symm
    show g (ε x • Finsupp.single (φ y) (k' (φ x) (φ y))) = e (Finsupp.single y (k x y))
    have h2 : p y • p x • k x y = -k x y := by
      rw [hp, smul_neg, smul_smul, Int.units_mul_self, one_smul]
    have h3 : p y * ε x * (ε x * ε y * p x) = ε x * ε x * (ε y * (p y * p x)) := by ac_rfl
    rw [Finsupp.smul_single, hg, he, h, smul_neg, smul_neg, smul_smul, smul_smul, h3,
      Int.units_mul_self, one_mul, mul_smul, mul_smul, h2, smul_neg, neg_neg]
  · refine LinearMap.congr_fun (f := g.toLinearMap ∘ₗ matrixEndomorphism k')
      (g := matrixEndomorphism k' ∘ₗ (g.trans (.neg R)).toLinearMap)
      (Finsupp.lhom_ext' fun z => LinearMap.ext_ring ?_) v
    obtain ⟨x, rfl⟩ := φ.surjective z
    let A : (G' →₀ R) ≃+ (G' →₀ R) := (DistribMulAction.toAddEquiv _ (p x)).trans (.neg _)
    have h1 : matrixEndomorphism k' (-g (Finsupp.single (φ x) 1)) =
        A (matrixEndomorphism k' (Finsupp.single (φ x) 1)) := by
      rw [hg, map_neg, ← Finsupp.smul_single]
      exact congrArg Neg.neg (LinearMap.map_smul_of_tower _ _ _)
    show g (matrixEndomorphism k' (Finsupp.single (φ x) 1)) =
      matrixEndomorphism k' (-g (Finsupp.single (φ x) 1))
    rw [h1, hk']
    refine (g.toAddEquiv.map_finsum _).trans (Eq.trans (finsum_congr fun y => ?_)
      (A.map_finsum _).symm)
    show g (Finsupp.single (φ y) (k' (φ x) (φ y))) = -(p x • Finsupp.single (φ y) (k' (φ x) (φ y)))
    rw [hg, Finsupp.smul_single, ← Finsupp.single_neg, h, smul_neg, smul_neg, smul_comm,
      smul_comm (p x), hp, smul_neg, neg_neg]

section Matrices

variable {A A' : Type*} {O S U : Set A} {O' S' U' : Set A'} {n nb : A → A → R}
  {n' nb' : A' → A' → R} (φ : A ≃ A') (hO : ∀ a, φ a ∈ O' ↔ a ∈ O) (hS : ∀ a, φ a ∈ S' ↔ a ∈ U)
  (hU : ∀ a, φ a ∈ U' ↔ a ∈ S) (hOS : Disjoint O S) (hOU : Disjoint O U) (hSU : Disjoint S U)
  {ε p : A → ℤˣ}
  (h₁ : ∀ a b, a ∉ S → b ∉ U → n' (φ b) (φ a) = -((ε a * ε b * p b) • n a b) ∧
    p a • n a b = -(p b • n a b))
  (h₂ : ∀ a ∈ U, ∀ b ∈ U, nb' (φ b) (φ a) = (ε a * ε b * p b) • nb a b ∧
    p a • nb a b = -(p b • nb a b))
  (h₃ : ∀ a ∈ S, ∀ b ∈ U, nb' (φ b) (φ a) = (ε a * ε b) • nb a b ∧ p a • nb a b = p b • nb a b)

private theorem smul_finsum_units {ι : Sort*} (u : ℤˣ) (f : ι → R) :
    u • ∑ᶠ i, f i = ∑ᶠ i, u • f i :=
  (DistribMulAction.toAddEquiv R u).map_finsum f

include hO hS hU hOS hOU hSU h₁ h₂ h₃

/-- The “to” matrix of the flow run backwards is the transpose of the “from” matrix, up to signs. -/
theorem checkMatrix_eq_neg_smul_hatMatrix {x y : ↥(O ∪ U)} {x' y' : ↥(O' ∪ S')} (hx : φ x = x')
    (hy : φ y = y') : checkMatrix O' S' U' n' nb' y' x' =
      -((ε x * ε y * p y) • hatMatrix O S U n nb x y) ∧
        p x • hatMatrix O S U n nb x y = -(p y • hatMatrix O S U n nb x y) := by
  classical
  have hxS : (x : A) ∉ S := fun h => x.2.elim (hOS.notMem_of_mem_left · h)
    (hSU.notMem_of_mem_left h)
  rw [checkMatrix, hatMatrix, ← hx, ← hy]
  by_cases hyO : (y : A) ∈ O
  · rw [if_pos hyO, if_pos ((hO _).2 hyO)]
    exact h₁ _ _ hxS (hOU.notMem_of_mem_left hyO)
  · have hyU : (y : A) ∈ U := y.2.resolve_left hyO
    rw [if_neg hyO, if_neg ((hO _).not.2 hyO)]
    obtain ⟨u, hu⟩ : ∃ u, u = ε x * ε y * p y := ⟨_, rfl⟩
    have h₄ : ∑ᶠ c ∈ U', nb' (φ y) c * n' c (φ x) = -(u • ∑ᶠ c ∈ S, n x c * nb c y) := by
      rw [← finsum_comp_equiv φ, smul_finsum_units, ← finsum_neg_distrib]
      refine finsum_congr fun c => ?_
      rw [smul_finsum_units, ← finsum_neg_distrib]
      refine finsum_congr_Prop (propext (hU c)) fun hc => ?_
      obtain ⟨h₅, h₆⟩ := h₃ c hc y hyU
      have h₇ : ε c * ε y * (ε x * ε c * p c) = ε c * ε c * (ε x * ε y * p c) := by ac_rfl
      rw [h₅, (h₁ x c hxS (hSU.notMem_of_mem_left hc)).1, mul_neg, smul_mul_smul_comm, h₇,
        Int.units_mul_self, one_mul, mul_smul, ← smul_mul_assoc (p c), h₆, smul_mul_assoc,
        ← mul_smul, hu, mul_comm (nb c y)]
    have h₈ : p x • ∑ᶠ c ∈ S, n x c * nb c y = -(p y • ∑ᶠ c ∈ S, n x c * nb c y) := by
      rw [smul_finsum_units, smul_finsum_units, ← finsum_neg_distrib]
      refine finsum_congr fun c => ?_
      rw [smul_finsum_units, smul_finsum_units, ← finsum_neg_distrib]
      refine finsum_congr fun hc => ?_
      rw [← smul_mul_assoc, (h₁ x c hxS (hSU.notMem_of_mem_left hc)).2, neg_mul, smul_mul_assoc,
        ← mul_smul_comm, (h₃ c hc y hyU).2, mul_smul_comm]
    rw [h₄, ← hu]
    by_cases hxU : (x : A) ∈ U
    · rw [if_pos ((hS _).2 hxU), if_pos hxU, (h₂ x hxU y hyU).1, ← hu, smul_sub, smul_sub, smul_sub,
        h₈, smul_neg, smul_neg, smul_neg, (h₂ x hxU y hyU).2]
      exact ⟨by abel, by abel⟩
    · rw [if_neg ((hS _).not.2 hxU), if_neg hxU, neg_zero, zero_sub, zero_sub, smul_neg, smul_neg,
        smul_neg, h₈]
      exact ⟨rfl, rfl⟩

end Matrices

end MonopoleFloer
