import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.ClosingMaps

/-!
# The cohomology where characters agree is Koszul homology

Let a quotient stack be an affine bundle over the one of an open web, and let two families of
characters be given. On the part where they agree, the cohomology with the weight `p` in the degree
`p - l` is the Koszul homology, in the degree `l`, of the differences of the Chern classes. Here
each degree can have a twist, which changes the weights.

## Main definitions

* `WebsterWilliamson.QuotientStack.closingClasses`: the Koszul cycles and their classes.
* `WebsterWilliamson.QuotientStack.ChernClasses.koszulClasses`: they respect inverse images and
  products.

## Main results

* `WebsterWilliamson.QuotientStack.isKoszulHomology_closingClasses`
-/

universe w

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson
open StatementNotions.WebsterWilliamson.Edge
open scoped DirectSum TensorProduct

noncomputable section

namespace WebsterWilliamson

namespace QuotientStack

open Charts

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {S U : QuotientStack k} {N : ℕ} {b₀ b : ℤ} {ε l : ℕ}
  (hl : 2 * b = 2 * b₀ + l + ε) {K : Type} [Field K] [CharZero K] [Algebra ℤ_[ℓ] K]
  {φ : Map U S} {χ χ' : Fin N → Character S} (h : φ.IsClosing χ χ') {n : ℕ}

section Instance

variable (hε : ε ≤ 1)

variable (K φ χ χ') in
/-- The Koszul cycles and their classes, where the characters agree. -/
def closingClasses : Submodule K ((Finset (Fin N) → (c.unitTheory b₀ K).H S) ×
    (c.weightTheory b hε K (-2 * b₀)).H U) :=
  ⨅ (h : φ.IsClosing χ χ') (n : ℕ), (h.pieceClasses c hl K n).comap
    (LinearMap.id.prodMap (weightComponent c hε K U n))

theorem closingClasses_eq : closingClasses c hl K φ χ χ' hε =
    ⨅ n, (h.pieceClasses c hl K n).comap (LinearMap.id.prodMap (weightComponent c hε K U n)) :=
  iInf_pos h

include h in
theorem isKoszulHomology_closingClasses (hS : S.IsOverOpenWeb) {a : ℤ} (ha : a = l + ε) :
    IsKoszulHomology (closingOperator c K χ χ') ((c.unitGrading b₀ K).piece S)
      ((c.weightGrading b hε K (-2 * b₀) a).piece U) l (closingClasses c hl K φ χ χ' hε) := by
  subst ha
  rw [closingClasses_eq c hl h]
  refine isKoszulHomology_iInf (g := fun n ↦ l + ε + 2 * n) (E := weightPiece F ℓ b ε K (-2 * b₀) U)
    (fun m n h ↦ by simpa using h) (fun y ↦ eq_zero_of_weightComponent c hε)
    (fun n y ↦ weightComponent_mem c hε y n) (fun n z ↦ exists_weightComponent_eq c hε)
    (fun p y ↦ by simp only [add_comm, mem_weightGrading_iff]) (fun n z hz ↦ ?_)
    (fun n x hx ↦ ?_) (fun n z hz ↦ ?_) (fun n x hx ↦ ?_) (fun n p hp x hx ↦ ?_)
    fun p hp x hx ↦ ?_
  · obtain ⟨y, hy, rfl⟩ := (h.mem_pieceClasses c hl).1 hz
    rw [eq_zero_of_mem_zeroClasses c hl K hS hy, map_zero]
  · obtain ⟨y, hy⟩ := exists_mem_zeroClasses c hl K hS (n := n) hx.2
    exact ⟨_, (h.mem_weightPiece_iff c hS).2 ((mem_chainClasses _ _ _ _).1 hy).1,
      (h.mem_pieceClasses c hl).2 ⟨y, hy, rfl⟩⟩
  · obtain ⟨y, rfl⟩ := (bijective_baseChange (K := K) (h.bijective_classMap b ε n)).2 z
    obtain ⟨x, hx, hxy⟩ :=
      exists_cycle_mem_zeroClasses c hl K hS ((h.mem_weightPiece_iff c hS).1 hz)
    exact ⟨x, hx, (h.mem_pieceClasses c hl).2 ⟨y, hxy, rfl⟩⟩
  · refine (h.mem_pieceClasses c hl).trans (.trans ⟨fun ⟨y, hy, hy'⟩ ↦ ?_, fun h' ↦
      ⟨0, h', map_zero _⟩⟩ (zero_mem_zeroClasses_iff c hl K hS hx))
    rwa [(map_eq_zero_iff _ (bijective_baseChange (K := K) (h.bijective_classMap b ε n)).1).1 hy']
      at hy
  · exact (h.mem_pieceClasses c hl).2
      ⟨0, zero_mem_zeroClasses_of_ne c hl K hp hx, map_zero _⟩
  · refine funext fun B ↦ ?_
    have hx := mem_koszulChains.1 hx B
    by_cases hB : (B.card : ℤ) = l
    · refine eq_zero_of_weightComponent c _ fun n ↦ (mem_weightGrading_iff c _).1 (hx.1 hB) n
        fun hn ↦ ?_
      have hn' := hp (n + b - b₀ - ε).toNat
      omega
    · exact hx.2 hB

section Pull

variable {S' U' : QuotientStack k} {φ' : Map U' S'} {ξ ξ' : Fin N → Character S'}
  (h' : φ'.IsClosing ξ ξ') {ψ : Map S S'} (hψ : ψ.IsSmooth) {ω : Map U U'} (hω : ω.IsSmooth)
  (hc : φ'.comp ω = ψ.comp φ)

include h h' hc in
/-- Inverse images respect the classes of the Koszul cycles. -/
theorem pull_mem_closingClasses (hχ : ∀ s (A : Type) [CommRing A] [Algebra k A] (g : S.Group A),
      (ξ s).value A (ψ.onGroup A g) = (χ s).value A g)
    (hχ' : ∀ s (A : Type) [CommRing A] [Algebra k A] (g : S.Group A),
      (ξ' s).value A (ψ.onGroup A g) = (χ' s).value A g)
    {x : Finset (Fin N) → (c.unitTheory b₀ K).H S'}
    {y : (c.weightTheory b hε K (-2 * b₀)).H U'} (hxy : (x, y) ∈ closingClasses c hl K φ' ξ ξ' hε) :
    (((c.unitTheory b₀ K).pull hψ).compLeft _ x, (c.weightTheory b hε K (-2 * b₀)).pull hω y) ∈
      closingClasses c hl K φ χ χ' hε := by
  have hξ := Map.IsClosing.pullback_div hχ hχ'
  have hΞ : (lineSum.map ψ hξ).IsSmooth := lineSum.isSmooth_map ψ hξ hψ
  rw [closingClasses_eq c hl h', Submodule.mem_iInf] at hxy
  rw [closingClasses_eq c hl h, Submodule.mem_iInf]
  intro n
  obtain ⟨z, hz, hz'⟩ := (h'.mem_pieceClasses c hl).1 (hxy n)
  refine (h.mem_pieceClasses c hl).2 ⟨_, pull_mem_zeroClasses c hl K hψ hΞ hz, ?_⟩
  refine .trans ?_ (weightComponent_pull c hε hω n y).symm
  refine .trans ?_ (congrArg _ hz')
  rw [extPull_mk₀]
  exact baseChange_apply_apply (classMap_extMap hψ h h' hω hc hΞ) z

end Pull

include h in
/-- Products with classes of characters respect the classes of the Koszul cycles. -/
theorem mul_mem_closingClasses {η : Character S} {η' : Character U} (hη : ∀ (A : Type) [CommRing A]
      [Algebra k A] (g : U.Group A), η.value A (φ.onGroup A g) = η'.value A g)
    {x : Finset (Fin N) → (c.unitTheory b₀ K).H S}
    {y : (c.weightTheory b hε K (-2 * b₀)).H U} (hxy : (x, y) ∈ closingClasses c hl K φ χ χ' hε) :
    (((c.unitTheory b₀ K).mul η).compLeft _ x, (c.weightTheory b hε K (-2 * b₀)).mul η' y) ∈
      closingClasses c hl K φ χ χ' hε := by
  rw [closingClasses_eq c hl h, Submodule.mem_iInf] at hxy ⊢
  rintro (_ | n)
  · refine (h.mem_pieceClasses c hl).2 ⟨0, zero_mem_chainClasses _ _ _ _ fun B hB ↦ ?_, ?_⟩
    · have h₁ : thomSum c (fun s ↦ χ s / χ' s) hl 0 B ∘ₗ c.mulSum η = 0 :=
        LinearMap.ext (thomSum_zero_mulSum c hl hB hε η)
      have h₂ := congr(($h₁).baseChange K (x B).1)
      rwa [LinearMap.baseChange_comp, LinearMap.baseChange_zero] at h₂
    · exact (map_zero _).trans (weightComponent_mul_zero c hε η' y).symm
  · have hb : b + n + 1 = b + (n + 1 : ℕ) := by push_cast; ring
    have hn : 2 * n + ε + 2 = 2 * (n + 1) + ε := by ring
    obtain ⟨z, hz, hz'⟩ := (h.mem_pieceClasses c hl).1 (hxy n)
    refine (h.mem_pieceClasses c hl).2 ⟨_, mul_mem_zeroClasses c hl K η hb hn hz, ?_⟩
    refine .trans ?_ (weightComponent_mul_succ c hε η' n y).symm
    refine .trans ?_ (congrArg _ hz')
    exact baseChange_apply_apply (classMap_comp_chern c h hη hb hn) z

variable (N) in
/-- The classes of the Koszul cycles in the part of one weight. -/
def ChernClasses.koszulClasses {a : ℤ} (ha : a = l + ε) :
    FlagTheory.KoszulClasses (c.unitGrading b₀ K) (c.weightGrading b hε K (-2 * b₀) a) N l where
  classes φ χ χ' := closingClasses c hl K φ χ χ' hε
  isKoszulHomology h hS := isKoszulHomology_closingClasses c hl h hε hS ha
  pull_mem h _ h' _ _ hψ _ hω hc hχ hχ' _ _ hxy :=
    pull_mem_closingClasses c hl h hε h' hψ hω hc hχ hχ' hxy
  mul_mem h _ _ _ hη _ _ hxy := mul_mem_closingClasses c hl h hε hη hxy

end Instance

end QuotientStack

end WebsterWilliamson
