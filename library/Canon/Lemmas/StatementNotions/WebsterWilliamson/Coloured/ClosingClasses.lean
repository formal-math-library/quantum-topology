import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.ChainClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.ClosingScalars
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WeightComponents

/-!
# The Thom isomorphisms of the cohomology of an open web

The Thom isomorphisms take the cohomology of a quotient stack, in all degrees, to the extension
groups of one degree for the sheaves on the common zeros of coordinates.

## Main definitions

* `WebsterWilliamson.QuotientStack.thomSum`: the Thom isomorphism on the degree where it is not
  zero.

## Main results

* `WebsterWilliamson.QuotientStack.map_comp_thomSum`: the edges of the cube are products with the
  Chern classes.
* `WebsterWilliamson.QuotientStack.exists_thomSum_eq`: all extensions have classes.
-/

universe w

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson
open StatementNotions.WebsterWilliamson.Edge
open scoped DirectSum TensorProduct

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {S : QuotientStack k} {N : ℕ} (θ : Fin N → Character S)
  {b₀ b : ℤ} {ε l : ℕ} (hl : 2 * b = 2 * b₀ + l + ε) (n : ℕ)

/-- The Thom isomorphism for the zeros of some coordinates, on the cohomology in an even degree. -/
def thomPiece (I : Finset (Fin N)) {m : ℕ} (h : b₀ + m + I.card = b + n) :
    Piece F ℓ S b₀ 0 m →ₗ[ℤ_[ℓ]]
      Ext (C := Sheaf (etaleTopology (lineSum θ) F) (ModuleCat.{0} ℤ_[ℓ]))
        ((zeroCube F ℓ θ).obj I) (constantSheaf F ℓ ∅ (b + n)) (l + (2 * n + ε)) :=
  cubeThom c θ I (by omega) (by omega)

/-- The Thom isomorphism for the zeros of some coordinates, on the cohomology in all degrees. -/
def thomSum (I : Finset (Fin N)) : (⨁ m, Piece F ℓ S b₀ 0 m) →ₗ[ℤ_[ℓ]]
    Ext (C := Sheaf (etaleTopology (lineSum θ) F) (ModuleCat.{0} ℤ_[ℓ])) ((zeroCube F ℓ θ).obj I)
      (constantSheaf F ℓ ∅ (b + n)) (l + (2 * n + ε)) :=
  DirectSum.toModule ℤ_[ℓ] ℕ _ fun m ↦
    if h : b₀ + m + I.card = b + n then thomPiece c θ hl n I h else 0

variable {θ} {I : Finset (Fin N)}

theorem bijective_thomPiece {m : ℕ} (h : b₀ + m + I.card = b + n) :
    Function.Bijective (thomPiece c θ hl n I h) :=
  bijective_cubeThom c _ _

theorem thomSum_lof {m : ℕ} (h : b₀ + m + I.card = b + n) (x : Piece F ℓ S b₀ 0 m) :
    thomSum c θ hl n I (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b₀ 0) m x) =
      thomPiece c θ hl n I h x := by
  refine (DirectSum.toModule_lof ..).trans ?_
  rw [dif_pos h]

theorem thomSum_lof_of_ne {m : ℕ} (h : b₀ + m + I.card ≠ b + n) (x : Piece F ℓ S b₀ 0 m) :
    thomSum c θ hl n I (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b₀ 0) m x) = 0 := by
  refine (DirectSum.toModule_lof ..).trans ?_
  rw [dif_neg h]
  rfl

theorem map_comp_thomPiece {s : Fin N} (hs : s ∉ I) {m : ℕ}
    (h : b₀ + m + (insert s I).card = b + n) (h' : b₀ + (m + 1 : ℕ) + I.card = b + n)
    (x : Piece F ℓ S b₀ 0 m) :
    (Ext.mk₀ ((zeroCube F ℓ θ).map (homOfLE (Finset.subset_insert s I)))).comp
      (thomPiece c θ hl n (insert s I) h x) (zero_add _) =
        thomPiece c θ hl n I h' (c.mulPiece (θ s) m x) :=
  zeroCube_map_comp_cubeThom c hs _ _ (by push_cast; ring) (by ring) _ _ x

/-- The restriction to the zeros of one coordinate less is the product with the Chern class. -/
theorem map_comp_thomSum {s : Fin N} (hs : s ∉ I) (y : ⨁ m, Piece F ℓ S b₀ 0 m) :
    (Ext.mk₀ ((zeroCube F ℓ θ).map (homOfLE (Finset.subset_insert s I)))).comp
      (thomSum c θ hl n (insert s I) y) (zero_add _) = thomSum c θ hl n I (c.mulSum (θ s) y) := by
  induction y using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, Ext.comp_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, Ext.comp_add, hx, hy]
  | of m x =>
    have hI : (insert s I).card = I.card + 1 := Finset.card_insert_of_notMem hs
    change (Ext.mk₀ ((zeroCube F ℓ θ).map (homOfLE (Finset.subset_insert s I)))).comp
      (thomSum c θ hl n (insert s I) (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b₀ 0) m x)) (zero_add _) =
        thomSum c θ hl n I (c.mulSum (θ s) (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b₀ 0) m x))
    rw [c.mulSum_lof]
    by_cases h : b₀ + m + I.card + 1 = b + n
    · rw [thomSum_lof c hl n (by omega), thomSum_lof c hl n (by push_cast; omega)]
      exact map_comp_thomPiece c hl n hs _ _ x
    · rw [thomSum_lof_of_ne c hl n (by omega), thomSum_lof_of_ne c hl n (by push_cast; omega),
        Ext.comp_zero]

/-- The Thom isomorphism respects products with Chern classes. -/
theorem thomSum_mulSum (ξ : Character S) (hb : b + n + 1 = b + (n + 1 : ℕ))
    (hn : l + (2 * n + ε) + 2 = l + (2 * (n + 1) + ε)) (y : ⨁ m, Piece F ℓ S b₀ 0 m) :
    thomSum c θ hl (n + 1) I (c.mulSum ξ y) =
      (thomSum c θ hl n I y).comp (c.chern (ξ.pullback (lineSum.projection θ)) hb) hn := by
  induction y using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, Ext.zero_comp]
  | add x y hx hy => rw [map_add, map_add, map_add, Ext.add_comp, hx, hy]
  | of m x =>
    change thomSum c θ hl (n + 1) I (c.mulSum ξ (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b₀ 0) m x)) =
      (thomSum c θ hl n I (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b₀ 0) m x)).comp _ hn
    rw [c.mulSum_lof]
    by_cases h : b₀ + m + I.card = b + n
    · rw [thomSum_lof c hl (n + 1) (by push_cast; omega), thomSum_lof c hl n h]
      exact cubeThom_comp_chern c ξ _ _ (by push_cast; ring) (by ring) _ _ hb hn x
    · rw [thomSum_lof_of_ne c hl (n + 1) (by push_cast; omega), thomSum_lof_of_ne c hl n h,
        Ext.zero_comp]

theorem thomSum_zero_mulSum (hI : I.card = l) (hε : ε ≤ 1) (ξ : Character S)
    (y : ⨁ m, Piece F ℓ S b₀ 0 m) : thomSum c θ hl 0 I (c.mulSum ξ y) = 0 := by
  induction y using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | of m x =>
    change thomSum c θ hl 0 I (c.mulSum ξ (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b₀ 0) m x)) = 0
    rw [c.mulSum_lof, thomSum_lof_of_ne c hl 0 (by push_cast; omega)]

section Degree

variable {K : Type} [Field K] [Algebra ℤ_[ℓ] K] (I)

theorem exists_thomSum_eq (v : K ⊗[ℤ_[ℓ]] Ext ((zeroCube F ℓ θ).obj I) (constantSheaf F ℓ ∅ (b + n))
      (l + (2 * n + ε))) :
    ∃ x ∈ (DirectSum.degreePart ℤ_[ℓ] (Piece F ℓ S b₀ 0) (fun m ↦ 2 * m + 0)
      (l + ε + 2 * n - 2 * I.card)).baseChange K, (thomSum c θ hl n I).baseChange K x = v := by
  by_cases h : b₀ + (I.card : ℤ) ≤ b + n
  · obtain ⟨m, hm⟩ := Int.le.dest h
    have hm' : b₀ + m + I.card = b + n := by omega
    obtain ⟨x, rfl⟩ := (bijective_baseChange (K := K) (bijective_thomPiece c hl n hm')).2 v
    refine ⟨(DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b₀ 0) m).baseChange K x,
      DirectSum.baseChange_lof_mem _ (by omega) x, ?_⟩
    have h : thomSum c θ hl n I ∘ₗ DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b₀ 0) m =
      thomPiece c θ hl n I hm' := LinearMap.ext (thomSum_lof c hl n hm')
    rw [← h, LinearMap.baseChange_comp]
    rfl
  · have : Subsingleton (Ext ((zeroCube F ℓ θ).obj I) (constantSheaf F ℓ ∅ (b + n))
      (l + (2 * n + ε))) := subsingleton_of_forall_eq 0 (cube_eq_zero_of_lt c (by omega))
    exact ⟨0, zero_mem _, Subsingleton.elim _ _⟩

variable {I} in
theorem thomSum_eq_zero {p : ℤ} (hp : l + ε + 2 * n - 2 * I.card ≠ p)
    {x : K ⊗[ℤ_[ℓ]] ⨁ m, Piece F ℓ S b₀ 0 m} (hx : x ∈ (DirectSum.degreePart ℤ_[ℓ]
      (Piece F ℓ S b₀ 0) (fun m ↦ 2 * m + 0) p).baseChange K) :
    (thomSum c θ hl n I).baseChange K x = 0 := by
  obtain ⟨m, hm, x, rfl⟩ | rfl := DirectSum.exists_baseChange_lof_eq (fun m m' _ ↦ by omega) hx
  · have h : thomSum c θ hl n I ∘ₗ DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b₀ 0) m = 0 :=
      LinearMap.ext (thomSum_lof_of_ne c hl n (by omega))
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h, LinearMap.baseChange_zero]
    rfl
  · rw [map_zero]

variable {I} in
theorem eq_zero_of_thomSum_eq_zero {x : K ⊗[ℤ_[ℓ]] ⨁ m, Piece F ℓ S b₀ 0 m}
    (hx : x ∈ (DirectSum.degreePart ℤ_[ℓ] (Piece F ℓ S b₀ 0) (fun m ↦ 2 * m + 0)
      (l + ε + 2 * n - 2 * I.card)).baseChange K) (h₀ : (thomSum c θ hl n I).baseChange K x = 0) :
    x = 0 := by
  obtain ⟨m, hm, x, rfl⟩ | rfl := DirectSum.exists_baseChange_lof_eq (fun m m' _ ↦ by omega) hx
  · have hm' : b₀ + m + I.card = b + n := by omega
    have h : thomSum c θ hl n I ∘ₗ DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b₀ 0) m =
      thomPiece c θ hl n I hm' := LinearMap.ext (thomSum_lof c hl n hm')
    have h₁ : (thomPiece c θ hl n I hm').baseChange K x = 0 := by
      rw [← h, LinearMap.baseChange_comp]
      exact h₀
    rw [(map_eq_zero_iff _ (bijective_baseChange (K := K) (bijective_thomPiece c hl n hm')).1).1 h₁,
      map_zero]
  · rfl

end Degree

end WebsterWilliamson.QuotientStack
