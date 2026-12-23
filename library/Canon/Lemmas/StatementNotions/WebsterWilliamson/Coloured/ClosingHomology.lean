import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.ClosingCycles
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.ClosingPieces
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.KoszulClasses

/-!
# The classes of Koszul cycles where characters agree

The classes of the Koszul cycles restrict to the part of a quotient stack where two families of
characters agree. Koszul homology in all degrees is determined by the single degrees.

## Main definitions

* `WebsterWilliamson.QuotientStack.Map.IsClosing.pieceClasses`: the classes in one degree.

## Main results

* `WebsterWilliamson.isKoszulHomology_iInf`: Koszul homology from its parts in single degrees.
-/

universe w

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson
open StatementNotions.WebsterWilliamson.Edge
open scoped DirectSum TensorProduct

noncomputable section

namespace WebsterWilliamson

section Pieces

variable {R : Type*} [CommRing R] {N : ℕ} {Y X : Type*} [AddCommGroup Y] [Module R Y]
  [AddCommGroup X] [Module R X] {θ : Fin N → Module.End R Y} {P : ℤ → Submodule R Y}
  {Q : ℤ → Submodule R X} {l : ℤ} {Z : ℕ → Type*} [∀ n, AddCommGroup (Z n)] [∀ n, Module R (Z n)]
  {π : ∀ n, X →ₗ[R] Z n} {g : ℕ → ℤ} {E : ∀ n, Submodule R (Z n)}
  {D : ∀ n, Submodule R ((Finset (Fin N) → Y) × Z n)}

/-- A module is Koszul homology if its components in single degrees are. -/
theorem isKoszulHomology_iInf (hg : Function.Injective g) (hinj : ∀ y, (∀ n, π n y = 0) → y = 0)
    (hπ : ∀ n y, π n y ∈ E n) (hE : ∀ n, ∀ z ∈ E n, ∃ y, π n y = z ∧ ∀ m ≠ n, π m y = 0)
    (hQ : ∀ p y, y ∈ Q p ↔ ∀ n, g n ≠ p → π n y = 0) (h₀ : ∀ n z, (0, z) ∈ D n → z = 0)
    (h₁ : ∀ n, ∀ x ∈ koszulCycles θ P l (g n), ∃ z ∈ E n, (x, z) ∈ D n)
    (h₂ : ∀ n, ∀ z ∈ E n, ∃ x ∈ koszulCycles θ P l (g n), (x, z) ∈ D n)
    (h₃ : ∀ n, ∀ x ∈ koszulCycles θ P l (g n),
      (x, 0) ∈ D n ↔ x ∈ (koszulChains P (l + 1) (g n)).map (koszulMap θ))
    (h₄ : ∀ n p, g n ≠ p → ∀ x ∈ koszulChains P l p, (x, 0) ∈ D n)
    (h₅ : ∀ p, (∀ n, g n ≠ p) → ∀ x ∈ koszulChains (N := N) P l p, x = 0) :
    IsKoszulHomology θ P Q l (⨅ n, (D n).comap (LinearMap.id.prodMap (π n))) := by
  have hD {x : Finset (Fin N) → Y} {y : X} :
      (x, y) ∈ ⨅ n, (D n).comap (LinearMap.id.prodMap (π n)) ↔ ∀ n, (x, π n y) ∈ D n := by
    simp
  have key {n : ℕ} {x : Finset (Fin N) → Y} (hx : x ∈ koszulChains P l (g n)) {y : X}
      (hy : ∀ m ≠ n, π m y = 0) (h : (x, π n y) ∈ D n) (m : ℕ) : (x, π m y) ∈ D m := by
    obtain rfl | hm := eq_or_ne m n
    · exact h
    · exact hy m hm ▸ h₄ m _ (hg.ne hm) x hx
  refine ⟨fun y h ↦ hinj y fun n ↦ h₀ n _ (hD.1 h n), fun p x hx ↦ ?_, fun p y hy ↦ ?_,
    fun p x hx ↦ ?_⟩
  · by_cases hp : ∃ n, g n = p
    · obtain ⟨n, rfl⟩ := hp
      obtain ⟨z, hz, hxz⟩ := h₁ n x hx
      obtain ⟨y, rfl, hy⟩ := hE n z hz
      exact ⟨y, (hQ _ _).2 fun m hm ↦ hy m fun h ↦ hm (h ▸ rfl), hD.2 (key hx.1 hy hxz)⟩
    · exact ⟨0, zero_mem _, h₅ p (not_exists.1 hp) x hx.1 ▸ zero_mem _⟩
  · by_cases hp : ∃ n, g n = p
    · obtain ⟨n, rfl⟩ := hp
      obtain ⟨x, hx, hxy⟩ := h₂ n _ (hπ n y)
      exact ⟨x, hx, hD.2 (key hx.1 (fun m hm ↦ (hQ _ _).1 hy m (hg.ne hm)) hxy)⟩
    · have hy := hinj y fun n ↦ (hQ p y).1 hy n fun h ↦ hp ⟨n, h⟩
      exact ⟨0, zero_mem _, hy ▸ zero_mem _⟩
  · by_cases hp : ∃ n, g n = p
    · obtain ⟨n, rfl⟩ := hp
      refine Iff.trans ?_ (h₃ n x hx)
      refine hD.trans ⟨fun h ↦ map_zero (π n) ▸ h n, fun h ↦ key hx.1 (fun m _ ↦ map_zero _) ?_⟩
      rwa [map_zero]
    · rw [h₅ p (not_exists.1 hp) x hx.1]
      exact iff_of_true (zero_mem _) (zero_mem _)

end Pieces

namespace QuotientStack

open Charts

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {S U : QuotientStack k} {N : ℕ} {b₀ b : ℤ} {ε l : ℕ}
  (hl : 2 * b = 2 * b₀ + l + ε) (K : Type) [Field K] [CharZero K] [Algebra ℤ_[ℓ] K]
  {φ : Map U S} {χ χ' : Fin N → Character S} (h : φ.IsClosing χ χ') (n : ℕ)

/-- The Koszul cycles and their classes in one degree, where the characters agree. -/
def Map.IsClosing.pieceClasses :
    Submodule K ((Finset (Fin N) → (c.unitTheory b₀ K).H S) × (K ⊗[ℤ_[ℓ]] Piece F ℓ U b ε n)) :=
  (zeroClasses c hl K χ χ' n).map (LinearMap.id.prodMap ((h.classMap F ℓ b ε n).baseChange K))

variable {K n}

theorem Map.IsClosing.mem_pieceClasses {x} {z} : (x, z) ∈ h.pieceClasses c hl K n ↔
    ∃ y, (x, y) ∈ zeroClasses c hl K χ χ' n ∧ (h.classMap F ℓ b ε n).baseChange K y = z := by
  refine ⟨fun ⟨y, hy, hyz⟩ ↦ ⟨y.2, ?_, congrArg Prod.snd hyz⟩, fun ⟨y, hy, hyz⟩ ↦ ⟨(x, y), hy, ?_⟩⟩
  · have h₁ : y.1 = x := congrArg Prod.fst hyz
    exact h₁ ▸ hy
  · exact Prod.ext rfl hyz

theorem Map.IsClosing.mem_weightPiece_iff_mem_eigenvaluePart {v : ℤ} {y : K ⊗[ℤ_[ℓ]] Ext
      (C := Sheaf (etaleTopology (lineSum fun s ↦ χ s / χ' s) F) (ModuleCat.{0} ℤ_[ℓ]))
      (cubeCycles (zeroCube F ℓ fun s ↦ χ s / χ' s)) (constantSheaf F ℓ ∅ (b + n)) (2 * n + ε)} :
    (h.classMap F ℓ b ε n).baseChange K y ∈ weightPiece F ℓ b ε K v U n ↔
      y ∈ eigenvaluePart (extOperator (cubeComplex.obj (zeroCube F ℓ fun s ↦ χ s / χ' s)) ℤ_[ℓ] K
        (cubeComplex.map (zeroCubeEnd F ℓ _)) (constantSheaf F ℓ ∅ (b + n)) (2 * n + ε))
          {α | IsWeilNumber (Nat.card k) v α} := by
  have h₁ (y) : (h.classMap F ℓ b ε n).baseChange K (extOperator _ ℤ_[ℓ] K
      (cubeComplex.map (zeroCubeEnd F ℓ _)) _ _ y) =
        frobeniusPiece.baseChange K ((h.classMap F ℓ b ε n).baseChange K y) :=
    baseChange_apply_apply h.classMap_comp y
  exact ⟨mem_eigenvaluePart_of_apply_mem (bijective_baseChange (h.bijective_classMap b ε n)) h₁,
    apply_mem_eigenvaluePart h₁⟩

include c in
theorem Map.IsClosing.mem_weightPiece_iff (hS : S.IsOverOpenWeb) {y : K ⊗[ℤ_[ℓ]] Ext
      (C := Sheaf (etaleTopology (lineSum fun s ↦ χ s / χ' s) F) (ModuleCat.{0} ℤ_[ℓ]))
      (cubeCycles (zeroCube F ℓ fun s ↦ χ s / χ' s)) (constantSheaf F ℓ ∅ (b + n)) (2 * n + ε)} :
    (h.classMap F ℓ b ε n).baseChange K y ∈ weightPiece F ℓ b ε K (-2 * b₀) U n ↔
      y ∈ (extOperator (cubeComplex.obj (zeroCube F ℓ fun s ↦ χ s / χ' s)) ℤ_[ℓ] K
        (cubeComplex.map (zeroCubeEnd F ℓ _)) (constantSheaf F ℓ ∅ (b + n))
          (2 * n + ε)).maxGenEigenspace (degreeScalar K (Nat.card k) (-2 * b₀)) := by
  rw [← eigenvaluePart_extOperator c K hS, h.mem_weightPiece_iff_mem_eigenvaluePart]

include h in
/-- The weights of the cohomology are even, and they are at least those of the lowest degree. -/
theorem Map.IsClosing.subsingleton_weightTheory (hS : S.IsOverOpenWeb) (hε : ε ≤ 1) {v : ℤ}
    (hv : Even v → v < ε - 2 * b) : Subsingleton ((c.weightTheory b hε K v).H U) := by
  refine subsingleton_of_forall_eq 0 fun y ↦ eq_zero_of_weightComponent c hε fun n ↦ ?_
  obtain ⟨z, hz⟩ := (bijective_baseChange (K := K) (h.bijective_classMap b ε n)).2
    (weightComponent c hε K U n y)
  have hy := weightComponent_mem c hε y n
  rw [← hz, h.mem_weightPiece_iff_mem_eigenvaluePart, eigenvaluePart_extOperator_eq_bot c K hS hv]
    at hy
  rw [← hz, (Submodule.mem_bot K).1 hy, map_zero]

end QuotientStack

end WebsterWilliamson
