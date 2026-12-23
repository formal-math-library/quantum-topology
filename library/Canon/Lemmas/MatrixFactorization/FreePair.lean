import Canon.MatrixFactorization.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Finsupp.SumProd

/-!
# Graded factorizations as pairs of free graded modules

A graded factorization of a potential `w` consists of two free graded modules `M⁰`, `M¹` over
`R = ℚ[x_i : i ∈ ι]` and maps `d⁰ : M⁰ → M¹`, `d¹ : M¹ → M⁰` of degree `n + 1` with
`d¹ d⁰ = w` and `d⁰ d¹ = w`; its homomorphisms are the pairs of maps `M⁰ → N⁰`, `M¹ → N¹` of
degree `0` that commute with the differentials.

`MatrixFactorization.GradedFactorization` records the module `M⁰ ⊕ M¹` with a homogeneous basis.
The main result says that this is the same category.

## Main results

* `MatrixFactorization.FactorizationPair.sumFunctor_isEquivalence`: the category of
  pairs of free graded modules with their maps is equivalent to that of `GradedFactorization`.
-/

open CategoryTheory

namespace MatrixFactorization

variable {ι : Type} {wt : ι → ℤ}

section Basis

variable {M G : Type} [AddCommGroup M] [Module (MvPolynomial ι ℚ) M]

/-- The elements of degree `k` of a module with a basis `b` whose elements have the degrees
`db`: the coefficient of `b g` is homogeneous of degree `k - db g`. -/
def basisPart (wt : ι → ℤ) (b : Module.Basis G (MvPolynomial ι ℚ) M) (db : G → ℤ) (k : ℤ) :
    AddSubgroup M where
  carrier := {m | ∀ g, HasDegree (b.repr m g) (k - db g) wt}
  add_mem' hx hy g := by simpa using (hx g).add (hy g)
  zero_mem' g := by simpa using HasDegree.zero _
  neg_mem' hx g := by simpa using (hx g).neg

/-- A homogeneous coefficient times a basis element is homogeneous. -/
theorem smul_basis_mem_basisPart (b : Module.Basis G (MvPolynomial ι ℚ) M) (db : G → ℤ) {j : ℤ}
    {p : MvPolynomial ι ℚ} (hp : HasDegree p j wt) (g : G) :
    p • b g ∈ basisPart wt b db (j + db g) := by
  classical
  intro h
  rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_apply]
  split_ifs with e
  · subst e
    simpa using hp
  · exact HasDegree.zero _

/-- A module with a basis whose elements carry degrees is the direct sum of its parts of the
various degrees. -/
theorem isInternal_basisPart (b : Module.Basis G (MvPolynomial ι ℚ) M) (db : G → ℤ) :
    DirectSum.IsInternal (basisPart wt b db) := by
  classical
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    refine DFinsupp.ext fun k => Subtype.ext ?_
    refine b.repr.injective (Finsupp.ext fun g => ?_)
    have h := congrArg (fun m => MvPolynomial.weightedHomogeneousComponent wt (k - db g)
      (b.repr m g)) hx
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum] at h
    simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, map_zero, Finsupp.coe_zero,
      Pi.zero_apply] at h
    rw [Finset.sum_eq_single k] at h
    · simpa [MvPolynomial.IsWeightedHomogeneous.weightedHomogeneousComponent_same ((x k).2 g)]
        using h
    · intro l _ hl
      exact MvPolynomial.IsWeightedHomogeneous.weightedHomogeneousComponent_ne _ ((x l).2 g)
        (fun e => hl (by linarith))
    · intro hk
      have : x k = 0 := by simpa using hk
      simp [this]
  · intro m
    have hmem : ∀ (p : MvPolynomial ι ℚ) (g : G),
        p • b g ∈ (DirectSum.coeAddMonoidHom (basisPart wt b db)).range := by
      intro p g
      induction p using MvPolynomial.induction_on' with
      | monomial u a =>
        exact ⟨DirectSum.of (fun k => basisPart wt b db k) _ ⟨_, smul_basis_mem_basisPart b db
          (MvPolynomial.isWeightedHomogeneous_monomial wt u a rfl) g⟩,
          DirectSum.coeAddMonoidHom_of _ _ _⟩
      | add p q hp hq => rw [add_smul]; exact add_mem hp hq
    have h : m ∈ (DirectSum.coeAddMonoidHom (basisPart wt b db)).range := by
      rw [← b.linearCombination_repr m, Finsupp.linearCombination_apply]
      exact sum_mem fun g _ => hmem _ g
    exact h

/-- The elements of parity `ε` of a module with a basis `b` whose elements have the parities `pb`:
the combinations of the basis elements of this parity. -/
def parityPart (b : Module.Basis G (MvPolynomial ι ℚ) M) (pb : G → ZMod 2) (ε : ZMod 2) :
    AddSubgroup M where
  carrier := {m | ∀ g, pb g ≠ ε → b.repr m g = 0}
  add_mem' hx hy g hg := by simp [hx g hg, hy g hg]
  zero_mem' g _ := by simp
  neg_mem' hx g hg := by simp [hx g hg]

/-- A linear map shifts parity by `ε` and degree by `k` if it does so on all homogeneous elements:
the condition does not depend on the bases. -/
theorem isGradedMap_iff {N H : Type} [AddCommGroup N] [Module (MvPolynomial ι ℚ) N]
    {b : Module.Basis G (MvPolynomial ι ℚ) M} {pb : G → ZMod 2} {db : G → ℤ}
    {c : Module.Basis H (MvPolynomial ι ℚ) N} {pc : H → ZMod 2} {dc : H → ℤ}
    {f : M →ₗ[MvPolynomial ι ℚ] N} {ε : ZMod 2} {k : ℤ} :
    IsGradedMap b pb db c pc dc f ε k wt ↔
      (∀ i, ∀ m ∈ parityPart b pb i, f m ∈ parityPart c pc (i + ε)) ∧
        ∀ j, ∀ m ∈ basisPart wt b db j, f m ∈ basisPart wt c dc (j + k) := by
  classical
  constructor
  · intro hf
    have key : ∀ m h, c.repr (f m) h = (b.repr m).sum fun g p => p * c.repr (f (b g)) h := by
      intro m h
      conv_lhs => rw [← b.linearCombination_repr m, Finsupp.linearCombination_apply]
      rw [map_finsuppSum, map_finsuppSum, Finsupp.sum_apply]
      simp
    constructor
    · intro i m hm h hh
      rw [key]
      refine Finset.sum_eq_zero fun g _ => ?_
      dsimp only
      by_cases hg : pb g = i
      · rw [(hf g h).1 (by rwa [hg]), mul_zero]
      · rw [hm g hg, zero_mul]
    · intro j m hm h
      rw [key]
      refine HasDegree.finsupp_sum _ _ _ fun g _ => ?_
      have h' := (hm g).mul (hf g h).2
      convert h' using 1
      ring
  · rintro ⟨h1, h2⟩ g h
    refine ⟨fun hh => h1 (pb g) (b g) (fun g' hg' => ?_) h hh, h2 (db g) (b g) ?_ h⟩
    · rw [Module.Basis.repr_self, Finsupp.single_apply, if_neg]
      rintro rfl
      exact hg' rfl
    · simpa using smul_basis_mem_basisPart b db (HasDegree.one (wt := wt)) g

/-- Two decompositions of a group into direct sums agree as soon as the parts of the first lie in
those of the second. -/
theorem mem_of_isInternal_of_le {A : Type} [AddCommGroup A] {S T : ℤ → AddSubgroup A}
    (hS : DirectSum.IsInternal S) (hT : DirectSum.IsInternal T) (h : ∀ k, S k ≤ T k) {k : ℤ}
    {m : A} (hm : m ∈ T k) : m ∈ S k := by
  classical
  obtain ⟨x, rfl⟩ := hS.2 m
  have key : (DFinsupp.mapRange (fun k (y : S k) => (⟨y.1, h k y.2⟩ : T k)) (fun _ => rfl) x :
      DirectSum ℤ fun k => T k) = DirectSum.of (fun k => T k) k ⟨_, hm⟩ := by
    apply hT.1
    rw [DirectSum.coeAddMonoidHom_of]
    change _ = DirectSum.coeAddMonoidHom S x
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DirectSum.coeAddMonoidHom_eq_dfinsuppSum,
      DFinsupp.sum_mapRange_index (fun _ => rfl)]
  have h2 := congrArg (fun y => ((y k : T k) : A)) key
  simp only [DFinsupp.mapRange_apply, DirectSum.of_eq_same] at h2
  rw [← h2]
  exact (x k).2

end Basis

/-- A free graded module over the polynomial ring `R = ℚ[x_i : i ∈ ι]`, graded by
`deg x_i = wt i`: a module `M = ⨁ M_k` with `R_j M_k ⊆ M_{j + k}` that has a basis of homogeneous
elements. -/
structure FreeGradedModule (ι : Type) (wt : ι → ℤ) where
  /-- the module `M` -/
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module (MvPolynomial ι ℚ) carrier]
  /-- the elements of degree `k` -/
  part : ℤ → AddSubgroup carrier
  isInternal : DirectSum.IsInternal part
  smul_mem : ∀ {j k : ℤ} {p : MvPolynomial ι ℚ} {m : carrier}, HasDegree p j wt → m ∈ part k →
    p • m ∈ part (j + k)
  exists_basis : ∃ (G : Type) (b : Module.Basis G (MvPolynomial ι ℚ) carrier),
    ∀ g, ∃ k, b g ∈ part k

namespace FreeGradedModule

instance (M : FreeGradedModule ι wt) : AddCommGroup M.carrier := M.addCommGroup

instance (M : FreeGradedModule ι wt) : Module (MvPolynomial ι ℚ) M.carrier := M.module

/-- The elements of degree `k` are the combinations of the elements of a homogeneous basis with
homogeneous coefficients that make up the degree `k`. -/
theorem mem_part_iff (M : FreeGradedModule ι wt) {G : Type}
    {b : Module.Basis G (MvPolynomial ι ℚ) M.carrier} {db : G → ℤ}
    (hb : ∀ g, b g ∈ M.part (db g)) {k : ℤ} {m : M.carrier} :
    m ∈ M.part k ↔ ∀ g, HasDegree (b.repr m g) (k - db g) wt := by
  have hle : ∀ k, basisPart wt b db k ≤ M.part k := by
    intro k m hm
    rw [← b.linearCombination_repr m, Finsupp.linearCombination_apply]
    refine sum_mem fun g _ => ?_
    have h := M.smul_mem (hm g) (hb g)
    rwa [sub_add_cancel] at h
  exact ⟨fun h => mem_of_isInternal_of_le (isInternal_basisPart b db) M.isInternal hle h,
    fun h => hle k h⟩

/-- The free graded module with a given basis of elements of given degrees. -/
def ofBasis {M G : Type} [AddCommGroup M] [Module (MvPolynomial ι ℚ) M] (wt : ι → ℤ)
    (b : Module.Basis G (MvPolynomial ι ℚ) M) (db : G → ℤ) : FreeGradedModule ι wt where
  carrier := M
  part := basisPart wt b db
  isInternal := isInternal_basisPart b db
  smul_mem := by
    intro j k p m hp hm g
    have h := hp.mul (hm g)
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    rwa [← add_sub_assoc] at h
  exists_basis := ⟨G, b, fun g => ⟨0 + db g, by
    simpa using smul_basis_mem_basisPart b db HasDegree.one g⟩⟩

/-- The index set of a homogeneous basis of a free graded module. -/
def Gen (M : FreeGradedModule ι wt) : Type := M.exists_basis.choose

/-- A homogeneous basis of a free graded module. -/
noncomputable def basis (M : FreeGradedModule ι wt) :
    Module.Basis M.Gen (MvPolynomial ι ℚ) M.carrier :=
  M.exists_basis.choose_spec.choose

/-- The degrees of the elements of a homogeneous basis of a free graded module. -/
noncomputable def deg (M : FreeGradedModule ι wt) (g : M.Gen) : ℤ :=
  (M.exists_basis.choose_spec.choose_spec g).choose

/-- The basis elements lie in the parts of their degrees. -/
theorem basis_mem (M : FreeGradedModule ι wt) (g : M.Gen) : M.basis g ∈ M.part (M.deg g) :=
  (M.exists_basis.choose_spec.choose_spec g).choose_spec

end FreeGradedModule

/-- A graded factorization `M⁰ → M¹ → M⁰` of `w`: free graded modules `M⁰` and `M¹` and linear
maps `d⁰ : M⁰ → M¹`, `d¹ : M¹ → M⁰` of degree `n + 1` whose two composites are the multiplication
by `w`. -/
structure FactorizationPair (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ) (wt : ι → ℤ) where
  /-- the module `M⁰` -/
  M₀ : FreeGradedModule ι wt
  /-- the module `M¹` -/
  M₁ : FreeGradedModule ι wt
  /-- the map `d⁰` -/
  d₀ : M₀.carrier →ₗ[MvPolynomial ι ℚ] M₁.carrier
  /-- the map `d¹` -/
  d₁ : M₁.carrier →ₗ[MvPolynomial ι ℚ] M₀.carrier
  d₀_mem : ∀ {k : ℤ} {m : M₀.carrier}, m ∈ M₀.part k → d₀ m ∈ M₁.part (k + (n + 1))
  d₁_mem : ∀ {k : ℤ} {m : M₁.carrier}, m ∈ M₁.part k → d₁ m ∈ M₀.part (k + (n + 1))
  d₁_d₀ : ∀ m, d₁ (d₀ m) = w • m
  d₀_d₁ : ∀ m, d₀ (d₁ m) = w • m

namespace FactorizationPair

variable {n : ℕ} {w : MvPolynomial ι ℚ}

/-- A homomorphism of graded factorizations: linear maps `f⁰ : M⁰ → N⁰` and `f¹ : M¹ → N¹` of
degree `0` that commute with the differentials. -/
@[ext]
structure Hom (P Q : FactorizationPair ι n w wt) where
  /-- the map `f⁰` -/
  f₀ : P.M₀.carrier →ₗ[MvPolynomial ι ℚ] Q.M₀.carrier
  /-- the map `f¹` -/
  f₁ : P.M₁.carrier →ₗ[MvPolynomial ι ℚ] Q.M₁.carrier
  f₀_mem : ∀ {k : ℤ} {m : P.M₀.carrier}, m ∈ P.M₀.part k → f₀ m ∈ Q.M₀.part k
  f₁_mem : ∀ {k : ℤ} {m : P.M₁.carrier}, m ∈ P.M₁.part k → f₁ m ∈ Q.M₁.part k
  comm₀ : ∀ m, f₁ (P.d₀ m) = Q.d₀ (f₀ m)
  comm₁ : ∀ m, f₀ (P.d₁ m) = Q.d₁ (f₁ m)

noncomputable instance : Category (FactorizationPair ι n w wt) where
  Hom := Hom
  id P := ⟨LinearMap.id, LinearMap.id, fun h => h, fun h => h, fun _ => rfl, fun _ => rfl⟩
  comp f g := ⟨g.f₀ ∘ₗ f.f₀, g.f₁ ∘ₗ f.f₁, fun h => g.f₀_mem (f.f₀_mem h),
    fun h => g.f₁_mem (f.f₁_mem h), fun m => by
      simp only [LinearMap.comp_apply, f.comm₀, g.comm₀], fun m => by
      simp only [LinearMap.comp_apply, f.comm₁, g.comm₁]⟩

/-- The basis of `M⁰ ⊕ M¹` made of homogeneous bases of `M⁰` and `M¹`. -/
noncomputable abbrev sumBasis (P : FactorizationPair ι n w wt) :
    Module.Basis (P.M₀.Gen ⊕ P.M₁.Gen) (MvPolynomial ι ℚ) (P.M₀.carrier × P.M₁.carrier) :=
  P.M₀.basis.prod P.M₁.basis

/-- The parity of the basis elements of `M⁰ ⊕ M¹`. -/
abbrev sumParity (P : FactorizationPair ι n w wt) : P.M₀.Gen ⊕ P.M₁.Gen → ZMod 2 :=
  Sum.elim (fun _ => 0) fun _ => 1

/-- The degrees of the basis elements of `M⁰ ⊕ M¹`. -/
noncomputable abbrev sumDeg (P : FactorizationPair ι n w wt) : P.M₀.Gen ⊕ P.M₁.Gen → ℤ :=
  Sum.elim P.M₀.deg P.M₁.deg

/-- An element of `M⁰ ⊕ M¹` has degree `k` when both components have. -/
theorem mem_basisPart (P : FactorizationPair ι n w wt) {k : ℤ}
    {m : P.M₀.carrier × P.M₁.carrier} :
    m ∈ basisPart wt P.sumBasis P.sumDeg k ↔ m.1 ∈ P.M₀.part k ∧ m.2 ∈ P.M₁.part k := by
  rw [P.M₀.mem_part_iff P.M₀.basis_mem, P.M₁.mem_part_iff P.M₁.basis_mem]
  refine ⟨fun h => ⟨fun g => ?_, fun g => ?_⟩, fun h => ?_⟩
  · simpa using h (Sum.inl g)
  · simpa using h (Sum.inr g)
  · rintro (g | g)
    · simpa using h.1 g
    · simpa using h.2 g

/-- The even elements of `M⁰ ⊕ M¹` are those of `M⁰`. -/
theorem mem_parityPart_zero (P : FactorizationPair ι n w wt)
    {m : P.M₀.carrier × P.M₁.carrier} : m ∈ parityPart P.sumBasis P.sumParity 0 ↔ m.2 = 0 := by
  refine ⟨fun h => P.M₁.basis.repr.injective (Finsupp.ext fun g => ?_), fun h => ?_⟩
  · simpa using h (Sum.inr g) (show (1 : ZMod 2) ≠ 0 by decide)
  · rintro (g | g) hg
    · simp at hg
    · simp [h]

/-- The odd elements of `M⁰ ⊕ M¹` are those of `M¹`. -/
theorem mem_parityPart_one (P : FactorizationPair ι n w wt)
    {m : P.M₀.carrier × P.M₁.carrier} : m ∈ parityPart P.sumBasis P.sumParity 1 ↔ m.1 = 0 := by
  refine ⟨fun h => P.M₀.basis.repr.injective (Finsupp.ext fun g => ?_), fun h => ?_⟩
  · simpa using h (Sum.inl g) (show (0 : ZMod 2) ≠ 1 by decide)
  · rintro (g | g) hg
    · simp [h]
    · simp at hg

/-- The graded factorization `M⁰ ⊕ M¹`, with the differential `d⁰ + d¹` and a homogeneous
basis. -/
noncomputable def sum (P : FactorizationPair ι n w wt) : GradedFactorization ι n w wt where
  carrier := P.M₀.carrier × P.M₁.carrier
  Gen := P.M₀.Gen ⊕ P.M₁.Gen
  basis := P.sumBasis
  parity := P.sumParity
  deg := P.sumDeg
  d := (P.d₁ ∘ₗ LinearMap.snd _ _ _).prod (P.d₀ ∘ₗ LinearMap.fst _ _ _)
  d_graded := by
    rw [isGradedMap_iff]
    refine ⟨fun i m hm => ?_, fun j m hm => ?_⟩
    · obtain rfl | rfl := (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i
      · rw [zero_add, mem_parityPart_one]
        rw [mem_parityPart_zero] at hm
        simp [hm]
      · rw [show (1 + 1 : ZMod 2) = 0 from rfl, mem_parityPart_zero]
        rw [mem_parityPart_one] at hm
        simp [hm]
    · rw [mem_basisPart] at hm ⊢
      exact ⟨P.d₁_mem hm.2, P.d₀_mem hm.1⟩
  d_sq m := Prod.ext (P.d₁_d₀ m.1) (P.d₀_d₁ m.2)

/-- The maps `M⁰ ⊕ M¹ → N⁰ ⊕ N¹` that preserve parity and degree are the sums of maps `M⁰ → N⁰`
and `M¹ → N¹` of degree `0`. -/
theorem isGradedMap_iff_exists_prodMap (P Q : FactorizationPair ι n w wt)
    {f : (P.M₀.carrier × P.M₁.carrier) →ₗ[MvPolynomial ι ℚ] (Q.M₀.carrier × Q.M₁.carrier)} :
    IsGradedMap P.sumBasis P.sumParity P.sumDeg Q.sumBasis Q.sumParity Q.sumDeg f 0 0 wt ↔
      ∃ (f₀ : P.M₀.carrier →ₗ[MvPolynomial ι ℚ] Q.M₀.carrier)
        (f₁ : P.M₁.carrier →ₗ[MvPolynomial ι ℚ] Q.M₁.carrier),
        (∀ k, ∀ x ∈ P.M₀.part k, f₀ x ∈ Q.M₀.part k) ∧
          (∀ k, ∀ y ∈ P.M₁.part k, f₁ y ∈ Q.M₁.part k) ∧ f = f₀.prodMap f₁ := by
  rw [isGradedMap_iff]
  simp only [add_zero]
  constructor
  · rintro ⟨h1, h2⟩
    have h0 (x : P.M₀.carrier) : (f (x, 0)).2 = 0 :=
      (mem_parityPart_zero Q).1 (h1 0 _ ((mem_parityPart_zero P).2 rfl))
    have h0' (y : P.M₁.carrier) : (f (0, y)).1 = 0 :=
      (mem_parityPart_one Q).1 (h1 1 _ ((mem_parityPart_one P).2 rfl))
    refine ⟨LinearMap.fst _ _ _ ∘ₗ f ∘ₗ LinearMap.inl _ _ _,
      LinearMap.snd _ _ _ ∘ₗ f ∘ₗ LinearMap.inr _ _ _, fun k x hx => ?_, fun k y hy => ?_,
      LinearMap.ext fun m => ?_⟩
    · exact ((mem_basisPart Q).1 (h2 k (x, 0) ((mem_basisPart P).2 ⟨hx, zero_mem _⟩))).1
    · exact ((mem_basisPart Q).1 (h2 k (0, y) ((mem_basisPart P).2 ⟨zero_mem _, hy⟩))).2
    · obtain ⟨x, y⟩ := m
      have h : f (x, y) = f (x, 0) + f (0, y) := by rw [← map_add]; simp
      refine Prod.ext ?_ ?_
      · simp [h, h0']
      · simp [h, h0]
  · rintro ⟨f₀, f₁, h₀, h₁, rfl⟩
    refine ⟨fun i m hm => ?_, fun j m hm => ?_⟩
    · obtain rfl | rfl := (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i
      · rw [mem_parityPart_zero] at hm ⊢
        simp [hm]
      · rw [mem_parityPart_one] at hm ⊢
        simp [hm]
    · rw [mem_basisPart] at hm ⊢
      exact ⟨h₀ _ _ hm.1, h₁ _ _ hm.2⟩

/-- The functor `(M⁰, M¹) ↦ M⁰ ⊕ M¹` from pairs of free graded modules with their differentials to
graded factorizations. -/
noncomputable def sumFunctor : FactorizationPair ι n w wt ⥤ GradedFactorization ι n w wt where
  obj := sum
  map {P Q} f := ⟨f.f₀.prodMap f.f₁, (isGradedMap_iff_exists_prodMap P Q).2
    ⟨f.f₀, f.f₁, fun _ _ h => f.f₀_mem h, fun _ _ h => f.f₁_mem h, rfl⟩,
    LinearMap.ext fun m => Prod.ext (f.comm₁ m.2) (f.comm₀ m.1)⟩

instance : (sumFunctor (ι := ι) (n := n) (w := w) (wt := wt)).Faithful where
  map_injective {P Q f g} h := by
    have h' (m : P.M₀.carrier × P.M₁.carrier) : (f.f₀ m.1, f.f₁ m.2) = (g.f₀ m.1, g.f₁ m.2) :=
      LinearMap.congr_fun (congrArg Subtype.val h) m
    exact Hom.ext (LinearMap.ext fun x => congrArg Prod.fst (h' (x, 0)))
      (LinearMap.ext fun y => congrArg Prod.snd (h' (0, y)))

instance : (sumFunctor (ι := ι) (n := n) (w := w) (wt := wt)).Full where
  map_surjective {P Q} f := by
    obtain ⟨f₀, f₁, h₀, h₁, h⟩ := (isGradedMap_iff_exists_prodMap P Q).1 f.2.1
    have hd (m : P.M₀.carrier × P.M₁.carrier) :
        (f₀ (P.d₁ m.2), f₁ (P.d₀ m.1)) = (Q.d₁ (f₁ m.2), Q.d₀ (f₀ m.1)) := by
      have h' := LinearMap.congr_fun f.2.2 m
      rw [h] at h'
      exact h'
    exact ⟨⟨f₀, f₁, fun hm => h₀ _ _ hm, fun hm => h₁ _ _ hm,
      fun m => congrArg Prod.snd (hd (m, 0)), fun m => congrArg Prod.fst (hd (0, m))⟩,
      Subtype.ext h.symm⟩

/-- A graded factorization whose module is identified with `M⁰ ⊕ M¹`, compatibly with parities,
degrees and differentials, is isomorphic to the sum of the pair `M⁰ → M¹ → M⁰`. -/
theorem nonempty_iso_sum (P : FactorizationPair ι n w wt) (M : GradedFactorization ι n w wt)
    (e : M.carrier ≃ₗ[MvPolynomial ι ℚ] P.M₀.carrier × P.M₁.carrier)
    (hdeg : ∀ {k : ℤ} {m : M.carrier}, m ∈ basisPart wt M.basis M.deg k ↔
      (e m).1 ∈ P.M₀.part k ∧ (e m).2 ∈ P.M₁.part k)
    (h₀ : ∀ {m : M.carrier}, m ∈ parityPart M.basis M.parity 0 ↔ (e m).2 = 0)
    (h₁ : ∀ {m : M.carrier}, m ∈ parityPart M.basis M.parity 1 ↔ (e m).1 = 0)
    (hd : ∀ m, e (M.d m) = (P.d₁ (e m).2, P.d₀ (e m).1)) : Nonempty (P.sum ≅ M) := by
  have hto : IsGradedMap M.basis M.parity M.deg P.sumBasis P.sumParity P.sumDeg e.toLinearMap
      0 0 wt := by
    rw [isGradedMap_iff]
    simp only [add_zero]
    refine ⟨fun i m hm => ?_, fun j m hm => P.mem_basisPart.2 (hdeg.1 hm)⟩
    obtain rfl | rfl := (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i
    · exact P.mem_parityPart_zero.2 (h₀.1 hm)
    · exact P.mem_parityPart_one.2 (h₁.1 hm)
  have hfrom : IsGradedMap P.sumBasis P.sumParity P.sumDeg M.basis M.parity M.deg
      e.symm.toLinearMap 0 0 wt := by
    rw [isGradedMap_iff]
    simp only [add_zero]
    refine ⟨fun i m hm => ?_, fun j m hm => hdeg.2 ?_⟩
    · obtain rfl | rfl := (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i
      · exact h₀.2 (by simpa using P.mem_parityPart_zero.1 hm)
      · exact h₁.2 (by simpa using P.mem_parityPart_one.1 hm)
    · simpa using P.mem_basisPart.1 hm
  have hd' (m : P.M₀.carrier × P.M₁.carrier) :
      e.symm (P.d₁ m.2, P.d₀ m.1) = M.d (e.symm m) := by
    rw [e.symm_apply_eq, hd, e.apply_symm_apply]
  exact ⟨⟨⟨e.symm.toLinearMap, hfrom, LinearMap.ext fun m => hd' m⟩,
    ⟨e.toLinearMap, hto, LinearMap.ext fun m => hd m⟩,
    Subtype.ext (LinearMap.ext fun m => e.apply_symm_apply m),
    Subtype.ext (LinearMap.ext fun m => e.symm_apply_apply m)⟩⟩

end FactorizationPair

namespace GradedFactorization

variable {n : ℕ} {w : MvPolynomial ι ℚ} (M : GradedFactorization ι n w wt)

/-- The module `M⁰` on the even basis elements of a graded factorization. -/
noncomputable def even : FreeGradedModule ι wt :=
  .ofBasis wt (Finsupp.basisSingleOne (ι := {g // M.parity g = 0})) fun g => M.deg g

/-- The module `M¹` on the odd basis elements of a graded factorization. -/
noncomputable def odd : FreeGradedModule ι wt :=
  .ofBasis wt (Finsupp.basisSingleOne (ι := {g // ¬ M.parity g = 0})) fun g => M.deg g

/-- The module of a graded factorization is the sum of its even and its odd part. -/
noncomputable def splitting :
    M.carrier ≃ₗ[MvPolynomial ι ℚ] M.even.carrier × M.odd.carrier :=
  M.basis.repr ≪≫ₗ Finsupp.domLCongr (Equiv.sumCompl fun g => M.parity g = 0).symm ≪≫ₗ
    Finsupp.sumFinsuppLEquivProdFinsupp (MvPolynomial ι ℚ)

/-- An element has degree `k` when its even and its odd part have. -/
theorem mem_basisPart_iff {k : ℤ} {m : M.carrier} :
    m ∈ basisPart wt M.basis M.deg k ↔
      (M.splitting m).1 ∈ M.even.part k ∧ (M.splitting m).2 ∈ M.odd.part k := by
  refine ⟨fun h => ⟨fun g => h g.1, fun g => h g.1⟩, fun h g => ?_⟩
  by_cases hg : M.parity g = 0
  · exact h.1 ⟨g, hg⟩
  · exact h.2 ⟨g, hg⟩

/-- The elements of parity `0` are those without odd part. -/
theorem mem_parityPart_zero_iff {m : M.carrier} :
    m ∈ parityPart M.basis M.parity 0 ↔ (M.splitting m).2 = 0 := by
  refine ⟨fun h => Finsupp.ext fun g => h g.1 g.2, fun h g hg => ?_⟩
  exact DFunLike.congr_fun (F := {g // ¬ M.parity g = 0} →₀ MvPolynomial ι ℚ) h ⟨g, hg⟩

/-- The elements of parity `1` are those without even part. -/
theorem mem_parityPart_one_iff {m : M.carrier} :
    m ∈ parityPart M.basis M.parity 1 ↔ (M.splitting m).1 = 0 := by
  refine ⟨fun h => Finsupp.ext fun g => h g.1 ?_, fun h g hg => ?_⟩
  · rw [g.2]
    decide
  · have hg' : M.parity g = 0 :=
      ((by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) (M.parity g)).resolve_right hg
    exact DFunLike.congr_fun (F := {g // M.parity g = 0} →₀ MvPolynomial ι ℚ) h ⟨g, hg'⟩

/-- The differential of a graded factorization sends even elements to odd ones and odd elements to
even ones, and raises the degree by `n + 1`. -/
theorem splitting_d :
    (∀ x, (M.splitting (M.d (M.splitting.symm (x, 0)))).1 = 0) ∧
      (∀ y, (M.splitting (M.d (M.splitting.symm (0, y)))).2 = 0) ∧
        (∀ k, ∀ x ∈ M.even.part k,
          (M.splitting (M.d (M.splitting.symm (x, 0)))).2 ∈ M.odd.part (k + (n + 1))) ∧
            ∀ k, ∀ y ∈ M.odd.part k,
              (M.splitting (M.d (M.splitting.symm (0, y)))).1 ∈ M.even.part (k + (n + 1)) := by
  obtain ⟨h1, h2⟩ := isGradedMap_iff.1 M.d_graded
  refine ⟨fun x => ?_, fun y => ?_, fun k x hx => ?_, fun k y hy => ?_⟩
  · exact M.mem_parityPart_one_iff.1 (h1 0 _ (M.mem_parityPart_zero_iff.2 (by simp)))
  · exact M.mem_parityPart_zero_iff.1 (h1 1 _ (M.mem_parityPart_one_iff.2 (by simp)))
  · exact (M.mem_basisPart_iff.1 (h2 k _ (M.mem_basisPart_iff.2 (by simpa using hx)))).2
  · exact (M.mem_basisPart_iff.1 (h2 k _ (M.mem_basisPart_iff.2 (by simpa using hy)))).1

/-- The pair `M⁰ → M¹ → M⁰` of a graded factorization. -/
noncomputable def toPair : FactorizationPair ι n w wt where
  M₀ := M.even
  M₁ := M.odd
  d₀ := LinearMap.snd _ _ _ ∘ₗ M.splitting.toLinearMap ∘ₗ M.d ∘ₗ M.splitting.symm.toLinearMap ∘ₗ
    LinearMap.inl _ _ _
  d₁ := LinearMap.fst _ _ _ ∘ₗ M.splitting.toLinearMap ∘ₗ M.d ∘ₗ M.splitting.symm.toLinearMap ∘ₗ
    LinearMap.inr _ _ _
  d₀_mem := M.splitting_d.2.2.1 _ _
  d₁_mem := M.splitting_d.2.2.2 _ _
  d₁_d₀ x := by
    have h : (0, (M.splitting (M.d (M.splitting.symm (x, 0)))).2)
        = M.splitting (M.d (M.splitting.symm (x, 0))) :=
      Prod.ext (M.splitting_d.1 x).symm rfl
    simp [h, M.d_sq]
  d₀_d₁ y := by
    have h : ((M.splitting (M.d (M.splitting.symm (0, y)))).1, 0)
        = M.splitting (M.d (M.splitting.symm (0, y))) :=
      Prod.ext rfl (M.splitting_d.2.1 y).symm
    simp [h, M.d_sq]

/-- A graded factorization is isomorphic to the sum `M⁰ ⊕ M¹` of its pair. -/
theorem nonempty_iso_sum_toPair : Nonempty (M.toPair.sum ≅ M) := by
  refine M.toPair.nonempty_iso_sum M M.splitting M.mem_basisPart_iff M.mem_parityPart_zero_iff
    M.mem_parityPart_one_iff fun m => ?_
  obtain ⟨x, rfl⟩ := M.splitting.symm.surjective m
  have hx : x = (x.1, 0) + (0, x.2) := by simp
  refine Prod.ext ?_ ?_
  · change (M.splitting (M.d (M.splitting.symm x))).1
      = (M.splitting (M.d (M.splitting.symm (0, (M.splitting (M.splitting.symm x)).2)))).1
    rw [LinearEquiv.apply_symm_apply]
    conv_lhs => rw [hx, map_add, map_add, map_add, Prod.fst_add, M.splitting_d.1, zero_add]
  · change (M.splitting (M.d (M.splitting.symm x))).2
      = (M.splitting (M.d (M.splitting.symm ((M.splitting (M.splitting.symm x)).1, 0)))).2
    rw [LinearEquiv.apply_symm_apply]
    conv_lhs => rw [hx, map_add, map_add, map_add, Prod.snd_add, M.splitting_d.2.1, add_zero]

end GradedFactorization

/-- The category of graded factorizations is equivalent to that of pairs of free graded modules
`M⁰`, `M¹` with differentials `M⁰ → M¹ → M⁰` of degree `n + 1` whose composites are the
multiplication by `w`. -/
theorem FactorizationPair.sumFunctor_isEquivalence {n : ℕ} {w : MvPolynomial ι ℚ} :
    (FactorizationPair.sumFunctor :
      FactorizationPair ι n w wt ⥤ GradedFactorization ι n w wt).IsEquivalence where
  essSurj := ⟨fun M => ⟨M.toPair, M.nonempty_iso_sum_toPair⟩⟩

end MatrixFactorization
