import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.ClosingKoszul
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.ClosingPush

/-!
# Direct images on the part where characters agree, in all degrees

Direct images for the common zeros of coordinates respect the Koszul cycles and their classes on the
part where two families of characters agree.

## Main results

* `WebsterWilliamson.QuotientStack.push_mem_closingClasses`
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
  (c : ChernClasses.{w} k F ℓ) {S : QuotientStack k} {b : ℤ} {ε m : ℕ} {P : OpenPart S}
  (D : P.Coordinates m)

theorem gysinSum_apply {n p : ℕ} (hp : n + m = p) (y : ⨁ n, Piece F ℓ (Weil.openSubstack P) b ε n) :
    c.gysinSum D b ε y p = c.gysinPiece D b ε hp (y n) := by
  induction y using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, hx, hy, map_add]
  | of r x =>
    refine (congrArg (· p) (c.gysinSum_lof D b ε rfl x)).trans ?_
    obtain rfl | hr := eq_or_ne r n
    · subst hp
      exact (DirectSum.lof_apply ..).trans (congrArg _ (DirectSum.lof_apply ℤ_[ℓ] r x).symm)
    · exact (DirectSum.of_eq_of_ne _ _ _ (by lia)).trans ((congrArg (c.gysinPiece D b ε hp)
        (DirectSum.of_eq_of_ne _ _ _ hr.symm)).trans (map_zero _)).symm

theorem gysinSum_apply_of_lt {p : ℕ} (hp : p < m)
    (y : ⨁ n, Piece F ℓ (Weil.openSubstack P) b ε n) : c.gysinSum D b ε y p = 0 := by
  induction y using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, hx, hy, add_zero]
  | of r x =>
    exact (congrArg (· p) (c.gysinSum_lof D b ε rfl x)).trans (DirectSum.of_eq_of_ne _ _ _ (by lia))

section Component

variable (hε : ε ≤ 1) {K : Type} [Field K] [CharZero K] [Algebra ℤ_[ℓ] K] {v : ℤ}

theorem weightComponent_weightPush {n p : ℕ} (hp : n + m = p)
    (y : (c.weightTheory b hε K v).H (Weil.openSubstack P)) :
    weightComponent c hε K S p (weightPush c b hε D K v y) =
      (c.gysinPiece D b ε hp).baseChange K (weightComponent c hε K (Weil.openSubstack P) n y) :=
  baseChange_apply_apply (f := DirectSum.component ℤ_[ℓ] ℕ (Piece F ℓ (Weil.openSubstack P) b ε) n)
    (g := DirectSum.component ℤ_[ℓ] ℕ (Piece F ℓ S b ε) p) (gysinSum_apply c D hp) y.1

theorem weightComponent_weightPush_of_lt {p : ℕ} (hp : p < m)
    (y : (c.weightTheory b hε K v).H (Weil.openSubstack P)) :
    weightComponent c hε K S p (weightPush c b hε D K v y) = 0 := by
  have h₁ : DirectSum.component ℤ_[ℓ] ℕ (Piece F ℓ S b ε) p ∘ₗ c.gysinSum D b ε = 0 :=
    LinearMap.ext (gysinSum_apply_of_lt c D hp)
  have h₂ := congr(($h₁).baseChange K y.1)
  rwa [LinearMap.baseChange_comp, LinearMap.baseChange_zero] at h₂

end Component

attribute [local instance] Abelian.hasFiniteBiproducts

variable {K : Type} [Field K] [CharZero K] [Algebra ℤ_[ℓ] K] (hε : ε ≤ 1) {l : ℕ} {b₀ : ℤ}
  (hl : 2 * b = 2 * b₀ + l + ε) {N : ℕ} {U : QuotientStack k} {φ : Map U S}
  {χ χ' : Fin N → Character S} (h : φ.IsClosing χ χ') {O : OpenPart U}
  {φ₀ : Map (Weil.openSubstack O) (Weil.openSubstack P)}
  {χ₀ χ₀' : Fin N → Character (Weil.openSubstack P)} (h₀ : φ₀.IsClosing χ₀ χ₀')
  (hc : P.inclusion.comp φ₀ = φ.comp O.inclusion) (D' : O.Coordinates m)
  {β : Map D'.base D.base} (hβ : β.IsSmooth) {hw : ∀ i, (D.weight i).pullback β = D'.weight i}
  (hD : (lineSum.map β hw).comp D'.map = D.map.comp φ)

include hε in
theorem thomSum_gysinSum_of_lt {θ : Fin N → Character S} {B : Finset (Fin N)} (hB : B.card = l)
    {p : ℕ} (hp : p < m) (y : ⨁ r, Piece F ℓ (Weil.openSubstack P) b₀ 0 r) :
    thomSum c θ hl p B (c.gysinSum D b₀ 0 y) = 0 := by
  induction y using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | of r x =>
    refine (congrArg (thomSum c θ hl p B) (c.gysinSum_lof D b₀ 0 rfl x)).trans ?_
    exact thomSum_lof_of_ne c hl p (by push_cast; omega) _

include h h₀ hc hβ hD in
/-- Direct images respect the classes of the Koszul cycles. -/
theorem push_mem_closingClasses (hθ : ∀ s, (χ s / χ' s).pullback P.inclusion = χ₀ s / χ₀' s)
    (hs : Function.Surjective (pullSum F ℓ P.isSmooth_inclusion b₀ 0))
    {x : Finset (Fin N) → (c.unitTheory b₀ K).H (Weil.openSubstack P)}
    {y : (c.weightTheory b hε K (-2 * b₀)).H (Weil.openSubstack O)}
    (hxy : (x, y) ∈ closingClasses c hl K φ₀ χ₀ χ₀' hε) :
    ((weightPush c b₀ (Nat.zero_le 1) D K (-2 * b₀)).compLeft _ x,
      weightPush c b hε D' K (-2 * b₀) y) ∈ closingClasses c hl K φ χ χ' hε := by
  have hΨ : (lineSum.map P.inclusion hθ).IsSmooth := lineSum.isSmooth_map _ hθ P.isSmooth_inclusion
  rw [closingClasses_eq c hl h₀, Submodule.mem_iInf] at hxy
  rw [closingClasses_eq c hl h, Submodule.mem_iInf]
  intro p
  obtain hp | hp := lt_or_ge p m
  · refine (h.mem_pieceClasses c hl).2 ⟨0, zero_mem_chainClasses _ _ _ _ fun B hB ↦ ?_, ?_⟩
    · have h₁ : thomSum c (fun s ↦ χ s / χ' s) hl p B ∘ₗ c.gysinSum D b₀ 0 = 0 :=
        LinearMap.ext (thomSum_gysinSum_of_lt c D hε hl hB hp)
      have h₂ := congr(($h₁).baseChange K (x B).1)
      rwa [LinearMap.baseChange_comp, LinearMap.baseChange_zero] at h₂
    · exact (map_zero _).trans (weightComponent_weightPush_of_lt c D' hε hp y).symm
  · obtain ⟨n, hp⟩ := Nat.exists_eq_add_of_le' hp
    have hb : b + n + m = b + p := by rw [hp]; push_cast; ring
    have hn : 2 * n + ε + 2 * m = 2 * p + ε := by rw [hp]; ring
    obtain ⟨z, hz, hz'⟩ := (h₀.mem_pieceClasses c hl).1 (hxy n)
    refine (h.mem_pieceClasses c hl).2 ⟨_, push_mem_zeroClasses c hl D K hΨ hs hp.symm hb hn hz, ?_⟩
    refine .trans ?_ (weightComponent_weightPush c D' hε hp.symm y).symm
    refine .trans ?_ (congrArg _ hz')
    exact baseChange_apply_apply (classMap_image h h₀ hc hΨ c D D' hβ hD hp.symm hb hn) z

end WebsterWilliamson.QuotientStack
