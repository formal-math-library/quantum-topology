import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.AdicImages
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.ClosingClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.LowWeights

/-!
# The classes of Koszul cycles in one degree

On the quotient stack of an open web, the Koszul cycles of the differences of Chern classes have
classes in the extension groups of the sheaf of the cycles of the cube of zeros. These classes are
the part of one weight.

## Main definitions

* `WebsterWilliamson.QuotientStack.zeroClasses`: the Koszul cycles with their classes.

## Main results

* `WebsterWilliamson.QuotientStack.exists_mem_zeroClasses`: every cycle has a class.
* `WebsterWilliamson.QuotientStack.exists_cycle_mem_zeroClasses`: every class of this weight comes
  from a cycle.
* `WebsterWilliamson.QuotientStack.zero_mem_zeroClasses_iff`: the cycles with the class zero are the
  boundaries.
-/

universe w

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson
open StatementNotions.WebsterWilliamson.Edge
open scoped DirectSum TensorProduct

noncomputable section

namespace WebsterWilliamson

section Scalars

variable (K : Type) [Field K] (q : ℕ) (b : ℤ) (n : ℕ)

/-- The scalars by which the Frobenius automorphism acts on the extensions by a Tate twist. -/
def closingScalar (a : ℤ) : K := degreeScalar K q (a - 2 * (b + n))

variable {K q b n}

theorem injective_closingScalar [CharZero K] (hq : 1 < q) :
    Function.Injective (closingScalar K q b n) :=
  (degreeScalar_injective hq).comp fun _ _ h ↦ sub_left_injective h

theorem closingScalar_eq {b₀ : ℤ} {l ε : ℕ} (hl : 2 * b = 2 * b₀ + l + ε) :
    closingScalar K q b n (l + (2 * n + ε) : ℕ) = degreeScalar K q (-2 * b₀) := by
  rw [closingScalar]
  congr 1
  push_cast
  linarith

theorem closingScalar_eq_of_isWeilNumber [CharZero K] (hq : 1 < q) {a v : ℤ}
    (h : IsWeilNumber q v (closingScalar K q b n a)) :
    closingScalar K q b n a = degreeScalar K q v :=
  congrArg _ ((isWeilNumber_degreeScalar_iff hq).1 h).2.symm

end Scalars

namespace QuotientStack

open Charts

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {S U : QuotientStack k} {N : ℕ} {b₀ b : ℤ}
  {ε l : ℕ} (hl : 2 * b = 2 * b₀ + l + ε) (K : Type) [Field K] [CharZero K] [Algebra ℤ_[ℓ] K]

omit [IsAlgClosed F] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] in
theorem exactAt_zeroCube (θ : Fin N → Character S) (p : ℤ) (hp : 0 < p) :
    (cubeComplex.obj (zeroCube F ℓ θ)).ExactAt p :=
  exactAt_zeroParts _ _ hp

section Zeros

variable (χ χ' : Fin N → Character S) (n : ℕ)

/-- The Thom isomorphism on the part of one weight of the cohomology of an open web. -/
def weightThom (B : Finset (Fin N)) : (c.unitTheory b₀ K).H S →ₗ[K] K ⊗[ℤ_[ℓ]] Ext
    (C := Sheaf (etaleTopology (lineSum fun s ↦ χ s / χ' s) F) (ModuleCat.{0} ℤ_[ℓ]))
    ((zeroCube F ℓ fun s ↦ χ s / χ' s).obj B) (constantSheaf F ℓ ∅ (b + n)) (l + (2 * n + ε)) :=
  (thomSum c _ hl n B).baseChange K ∘ₗ Submodule.subtype (eigenvaluePart _ _)

/-- The Koszul cycles and their classes in one degree. -/
def zeroClasses : Submodule K ((Finset (Fin N) → (c.unitTheory b₀ K).H S) × (K ⊗[ℤ_[ℓ]] Ext
      (C := Sheaf (etaleTopology (lineSum fun s ↦ χ s / χ' s) F) (ModuleCat.{0} ℤ_[ℓ]))
      (cubeCycles (zeroCube F ℓ fun s ↦ χ s / χ' s)) (constantSheaf F ℓ ∅ (b + n)) (2 * n + ε))) :=
  chainClasses (exactAt_zeroCube _) (zeroCubeEnd F ℓ _) rfl (weightThom c hl K χ χ' n)
    (degreeScalar K (Nat.card k) (-2 * b₀))

variable {χ χ' n}

theorem extRestrict_weightThom {B : Finset (Fin N)} {s : Fin N} (hs : s ∉ B)
    (y : (c.unitTheory b₀ K).H S) : extRestrict ℤ_[ℓ] K ((zeroCube F ℓ fun s ↦ χ s / χ' s).map
      (homOfLE (Finset.subset_insert s B))) _ _ (weightThom c hl K χ χ' n (insert s B) y) =
        weightThom c hl K χ χ' n B
          (((c.unitTheory b₀ K).mul (χ s) - (c.unitTheory b₀ K).mul (χ' s)) y) := by
  have h₁ : (Ext.mk₀ ((zeroCube F ℓ fun s ↦ χ s / χ' s).map
      (homOfLE (Finset.subset_insert s B)))).precompOfLinear ℤ_[ℓ] _ (zero_add _) ∘ₗ
        thomSum c (fun s ↦ χ s / χ' s) hl n (insert s B) =
      thomSum c (fun s ↦ χ s / χ' s) hl n B ∘ₗ (c.mulSum (χ s) - c.mulSum (χ' s)) := by
    rw [← c.mulSum_div]
    exact LinearMap.ext (map_comp_thomSum c hl n hs)
  have h₂ := congr(($h₁).baseChange K y.1)
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp, LinearMap.baseChange_sub] at h₂
  exact h₂

omit hl in
/-- The cohomology of an open web has one weight, if each degree has its twist. -/
theorem mem_weightPart (hS : S.IsOverOpenWeb) (x : K ⊗[ℤ_[ℓ]] ⨁ n, Piece F ℓ S b₀ 0 n) :
    x ∈ eigenvaluePart (((c.frobenius b₀ (Nat.zero_le 1)).baseChange K).app S)
      {α | IsWeilNumber (Nat.card k) (-2 * b₀) α} := by
  let f : Module.End ℤ_[ℓ] (⨁ n, Piece F ℓ S b₀ 0 n) := DirectSum.lmap fun n ↦ frobeniusPiece
  have h₁ : f = (twistUnit k ℓ b₀ : ℤ_[ℓ]) • LinearMap.id := LinearMap.ext fun x ↦
    DFinsupp.ext fun n ↦ frobeniusPiece_eq_smul c hS (x n)
  have h₂ : f.baseChange K x = (Nat.card k : K) ^ (-b₀) • x := by
    rw [h₁, LinearMap.baseChange_smul, LinearMap.baseChange_id, ← algebraMap_twistUnit (ℓ := ℓ),
      algebraMap_smul]
    rfl
  have h₃ : x ∈ eigenvaluePart (f.baseChange K) {α | IsWeilNumber (Nat.card k) (-2 * b₀) α} :=
    Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem ((isWeilNumber_zpow_iff K).2 rfl)
      (Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2 h₂)))
  exact h₃

variable (χ χ') in
/-- The differences of the products with the characters. -/
abbrev closingOperator (s : Fin N) : Module.End K ((c.unitTheory b₀ K).H S) :=
  (c.unitTheory b₀ K).mul (χ s) - (c.unitTheory b₀ K).mul (χ' s)

omit hl in
theorem closingOperator_mem (s : Fin N) (p : ℤ) (y : (c.unitTheory b₀ K).H S)
    (hy : y ∈ (c.unitGrading b₀ K).piece S p) :
    closingOperator c K χ χ' s y ∈ (c.unitGrading b₀ K).piece S (p + 2) :=
  sub_mem ((c.unitGrading b₀ K).mul_mem _ hy) ((c.unitGrading b₀ K).mul_mem _ hy)

theorem eq_zero_of_weightThom_eq_zero {B : Finset (Fin N)} {y : (c.unitTheory b₀ K).H S}
    (hy : y ∈ (c.unitGrading b₀ K).piece S (l + ε + 2 * n - 2 * B.card))
    (h : weightThom c hl K χ χ' n B y = 0) : y = 0 :=
  Subtype.ext (eq_zero_of_thomSum_eq_zero c hl n hy h)

theorem exists_weightThom_eq (hS : S.IsOverOpenWeb) (B : Finset (Fin N)) (v) :
    ∃ y ∈ (c.unitGrading b₀ K).piece S (l + ε + 2 * n - 2 * B.card),
      weightThom c hl K χ χ' n B y = v := by
  obtain ⟨x, hx, rfl⟩ := exists_thomSum_eq c hl n B v
  exact ⟨⟨x, mem_weightPart c K hS x⟩, hx, rfl⟩

variable (χ χ' n) in
theorem zeroClasses_eq : zeroClasses c hl K χ χ' n = chainClasses (exactAt_zeroCube _)
    (zeroCubeEnd F ℓ _) rfl (weightThom c hl K χ χ' n)
      (closingScalar K (Nat.card k) b n (l + (2 * n + ε) : ℕ)) := by
  rw [closingScalar_eq hl]
  rfl

/-- Only the class zero belongs to zero. -/
theorem eq_zero_of_mem_zeroClasses (hS : S.IsOverOpenWeb) {z}
    (hz : (0, z) ∈ zeroClasses c hl K χ χ' n) : z = 0 := by
  have := isTorsionFree_padicInt K ℓ
  rw [zeroClasses_eq] at hz
  exact eq_zero_of_mem_chainClasses _ _ _ (injective_closingScalar Finite.one_lt_card)
    (fun _ _ x ↦ extRestrict_zeroCubeEnd c hS x) hz

/-- Every Koszul cycle has a class. -/
theorem exists_mem_zeroClasses (hS : S.IsOverOpenWeb) {x : Finset (Fin N) → (c.unitTheory b₀ K).H S}
    (hx : koszulMap (closingOperator c K χ χ') x = 0) :
    ∃ z, (x, z) ∈ zeroClasses c hl K χ χ' n := by
  have := isTorsionFree_padicInt K ℓ
  rw [zeroClasses_eq]
  exact exists_mem_chainClasses _ _ _ (fun _ _ ↦ extRestrict_weightThom c hl K)
    (injective_closingScalar Finite.one_lt_card) (fun _ _ x ↦ extRestrict_zeroCubeEnd c hS x) hx

omit hl in
include c in
/-- There is only one eigenvalue of a given weight. -/
theorem eigenvaluePart_extOperator (hS : S.IsOverOpenWeb) :
    eigenvaluePart (extOperator (cubeComplex.obj (zeroCube F ℓ fun s ↦ χ s / χ' s)) ℤ_[ℓ] K
      (cubeComplex.map (zeroCubeEnd F ℓ _)) (constantSheaf F ℓ ∅ (b + n)) (2 * n + ε))
        {α | IsWeilNumber (Nat.card k) (-2 * b₀) α} =
      (extOperator (cubeComplex.obj (zeroCube F ℓ fun s ↦ χ s / χ' s)) ℤ_[ℓ] K
        (cubeComplex.map (zeroCubeEnd F ℓ _)) (constantSheaf F ℓ ∅ (b + n))
          (2 * n + ε)).maxGenEigenspace (degreeScalar K (Nat.card k) (-2 * b₀)) := by
  have := isTorsionFree_padicInt K ℓ
  have h₁ : IsWeilNumber (Nat.card k) (-2 * b₀) (degreeScalar K (Nat.card k) (-2 * b₀)) :=
    (isWeilNumber_degreeScalar_iff Finite.one_lt_card).2 ⟨⟨-b₀, by ring⟩, rfl⟩
  exact eigenvaluePart_eq h₁ fun α hα hα' ↦ maxGenEigenspace_cubeOperator_eq_bot
    (exactAt_zeroCube _) _ (injective_closingScalar (n := n) Finite.one_lt_card)
    (fun _ _ x ↦ extRestrict_zeroCubeEnd c hS x)
    fun j h ↦ hα' (h.trans (closingScalar_eq_of_isWeilNumber Finite.one_lt_card (h ▸ hα)))

omit hl in
include c in
/-- The weights are even, and they are at least those of the lowest degree. -/
theorem eigenvaluePart_extOperator_eq_bot (hS : S.IsOverOpenWeb) {v : ℤ}
    (hv : Even v → v < ε - 2 * b) :
    eigenvaluePart (extOperator (cubeComplex.obj (zeroCube F ℓ fun s ↦ χ s / χ' s)) ℤ_[ℓ] K
      (cubeComplex.map (zeroCubeEnd F ℓ _)) (constantSheaf F ℓ ∅ (b + n)) (2 * n + ε))
        {α | IsWeilNumber (Nat.card k) v α} = ⊥ := by
  have := isTorsionFree_padicInt K ℓ
  refine iSup₂_eq_bot.2 fun α hα ↦ maxGenEigenspace_cubeOperator_eq_bot (exactAt_zeroCube _) _
    (injective_closingScalar (n := n) Finite.one_lt_card)
      (fun _ _ x ↦ extRestrict_zeroCubeEnd c hS x) ?_
  rintro j rfl
  obtain ⟨h₁, rfl⟩ := (isWeilNumber_degreeScalar_iff Finite.one_lt_card).1 hα
  have := hv h₁
  push_cast at this
  omega

/-- Every element of the eigenspace is the class of a Koszul cycle. -/
theorem exists_cycle_mem_zeroClasses (hS : S.IsOverOpenWeb) {z}
    (hz : z ∈ (extOperator (cubeComplex.obj (zeroCube F ℓ fun s ↦ χ s / χ' s)) ℤ_[ℓ] K
      (cubeComplex.map (zeroCubeEnd F ℓ _)) (constantSheaf F ℓ ∅ (b + n))
        (2 * n + ε)).maxGenEigenspace (degreeScalar K (Nat.card k) (-2 * b₀))) :
    ∃ x ∈ koszulCycles (closingOperator c K χ χ') ((c.unitGrading b₀ K).piece S) l (l + ε + 2 * n),
      (x, z) ∈ zeroClasses c hl K χ χ' n := by
  have := isTorsionFree_padicInt K ℓ
  rw [← closingScalar_eq hl (n := n)] at hz
  rw [zeroClasses_eq]
  exact exists_mem_koszulCycles _ _ _ (fun _ _ ↦ extRestrict_weightThom c hl K)
    (injective_closingScalar Finite.one_lt_card) (fun _ _ x ↦ extRestrict_zeroCubeEnd c hS x)
    (fun _ _ ↦ eq_zero_of_weightThom_eq_zero c hl K) (exists_weightThom_eq c hl K hS)
    (closingOperator_mem c K) hz

/-- The class of a Koszul cycle is zero if and only if it is a boundary. -/
theorem zero_mem_zeroClasses_iff (hS : S.IsOverOpenWeb)
    {x : Finset (Fin N) → (c.unitTheory b₀ K).H S} (hx : x ∈ koszulCycles
      (closingOperator c K χ χ') ((c.unitGrading b₀ K).piece S) l (l + ε + 2 * n)) :
    (x, 0) ∈ zeroClasses c hl K χ χ' n ↔ x ∈ (koszulChains ((c.unitGrading b₀ K).piece S) (l + 1)
      (l + ε + 2 * n)).map (koszulMap (closingOperator c K χ χ')) := by
  have := isTorsionFree_padicInt K ℓ
  rw [zeroClasses_eq]
  exact zero_mem_chainClasses_iff _ _ _ (fun _ _ ↦ extRestrict_weightThom c hl K)
    (injective_closingScalar Finite.one_lt_card) (fun _ _ x ↦ extRestrict_zeroCubeEnd c hS x)
    (fun _ _ ↦ eq_zero_of_weightThom_eq_zero c hl K) (exists_weightThom_eq c hl K hS)
    (closingOperator_mem c K) hx

/-- Chains of other degrees have the class zero. -/
theorem zero_mem_zeroClasses_of_ne {p : ℤ} (hp : l + ε + 2 * n ≠ p)
    {x : Finset (Fin N) → (c.unitTheory b₀ K).H S}
    (hx : x ∈ koszulChains ((c.unitGrading b₀ K).piece S) l p) :
    (x, 0) ∈ zeroClasses c hl K χ χ' n := by
  refine zero_mem_chainClasses _ _ _ _ fun B hB ↦ thomSum_eq_zero c hl n (p := p - 2 * l) (by omega)
    ((mem_koszulChains.1 hx B).1 (congrArg Nat.cast hB))

end Zeros

end QuotientStack

end WebsterWilliamson
