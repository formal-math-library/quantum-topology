/-
The invariant of a group at a level is that of its category of tilting modules.
-/
import Canon.Lemmas.Braid.ClosureInertia
import Canon.Lemmas.Checks.Proofs.WRT.LevelModularity
import Canon.Lemmas.Checks.ReshetikhinTuraev.Normalisation
import Canon.Lemmas.HandleCalculus.Dichromatic.Dimensions
import Canon.Lemmas.QuantumInvariant.LevelRankOne
import Canon.Lemmas.QuantumInvariant.Proofs.LevelCategory.ColourSum
import Canon.Lemmas.QuantumInvariant.Proofs.LevelCategory.Modular
import Canon.ReshetikhinTuraev.Refined

/-!
# The invariant at a level and the category at a level

Witten, Reshetikhin and Turaev define the invariant of a closed oriented 3-manifold for a compact
simple group `G` at a level `k` by a category: the tilting modules with characters of `G` of the
quantum group at a root of unity, modulo negligible morphisms.  This category has to be modular,
and the invariant of surgery on a framed link `L` is `F (L; Ω) / (F (U₊; Ω) ^ σ₊ F (U₋; Ω) ^ σ₋)`.
The definition `WRT.Lie.IsLevelValue` computes the numbers `F` with rational functions instead.
The two agree for every simple Lie algebra, every level and every group.

## Main results

* `WRT.Lie.IsLevelValue.linkValue_eq_kirbySum`: the numbers `F (L; Ω)` agree.
* `WRT.Lie.IsLevelValue.linkValue_kink_ne_zero`: the denominators are not zero.
* `WRT.Lie.isLevelValue_iff_isStabilisedValue`: the invariants agree.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits QuantumGroup QuantumInvariant TensorCat
open ReshetikhinTuraev.braidClosureValue
open scoped Manifold ContDiff

universe v u

namespace WRT.Lie

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : ℕ}
  {L : AddSubgroup (I → ℤ)} {𝒞 : Type u} [Category.{v} 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
  [MonoidalCategory 𝒞] [BraidedCategory 𝒞] [RightRigidCategory 𝒞] {θ : 𝟭 𝒞 ≅ 𝟭 𝒞}

section Module

variable {N : ℕ} {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)} {col : Fin N → I → ℤ} {w₀ : List I}

/-- **The invariants of framed links agree.**  The value of a closed braid in the Kirby colour of a
level, computed with rational functions, is its value in the category at this level. -/
theorem IsLevelValue.linkValue_eq_kirbySum (h : Published3.IsLevelCategory C k L θ)
    (hmod : IsLevelValue.IsModule C k ρ col w₀) [Fintype (SimpleClass 𝒞)]
    [HasBiproduct fun a : SimpleClass 𝒞 => a.out] {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    IsLevelValue.linkValue C k L ρ col (braiding C ratParam ρ ρ w₀) w =
      kirbySum ℂ θ (fun a : SimpleClass 𝒞 => a.out) w := by
  obtain ⟨e, -, he⟩ := h.exists_equiv_simpleClass
  obtain ⟨hdim, hval⟩ := he hmod
  rw [IsLevelValue.linkValue_eq_sum hmod e, kirbySum]
  simp only [hdim, hval]

/-- The formula divides by the values of the two unknots framed `±1`.  They are not zero when the
category of the group at the level is modular. -/
theorem IsLevelValue.linkValue_kink_ne_zero (h : Published3.IsLevelCategory C k L θ)
    (hθ : TensorCat.IsModular ℂ θ) (hmod : IsLevelValue.IsModule C k ρ col w₀) (b : Bool) :
    IsLevelValue.linkValue C k L ρ col (braiding C ratParam ρ ρ w₀)
      ([(0, b)] : List (Fin (2 - 1) × Bool)) ≠ 0 := by
  have hF := hθ.1.1
  have := SimpleClass.finite_of_isFiniteAbelian ℂ 𝒞
  have := IsLocallyFinite.hasFiniteBiproducts ℂ 𝒞
  let _ : Fintype (SimpleClass 𝒞) := Fintype.ofFinite _
  obtain ⟨h₁, h₂⟩ := Checks.ReshetikhinTuraev.kirbySum_kinks hθ
  have h₀ := HandleCalculus.premodularDim_ne_zero ℂ hθ.1
  rw [← hθ.gaussSum_mul_gaussSum ℂ, ← h₁, ← h₂] at h₀
  rw [IsLevelValue.linkValue_eq_kirbySum h hmod]
  cases b
  exacts [right_ne_zero_of_mul h₀, left_ne_zero_of_mul h₀]

/-- The surgery formula of a level is the one of the category at this level. -/
theorem IsLevelValue.formula_eq_stabilisedEvaluation (h : Published3.IsLevelCategory C k L θ)
    (hθ : TensorCat.IsModular ℂ θ) (hmod : IsLevelValue.IsModule C k ρ col w₀)
    [Fintype (SimpleClass 𝒞)] [HasBiproduct fun a : SimpleClass 𝒞 => a.out] {n m : ℕ}
    {w : List (Fin (n - 1) × Bool)}
    {K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → ReshetikhinTuraev.Component w} (hw : Braid.IsFramedClosure w K e) :
    IsLevelValue.formula C k L ρ col (braiding C ratParam ρ ρ w₀) w =
      ReshetikhinTuraev.stabilisedEvaluation ℂ θ K
        (kirbySum ℂ θ (fun a : SimpleClass 𝒞 => a.out) w) := by
  obtain ⟨h₁, h₂⟩ := Checks.ReshetikhinTuraev.kirbySum_kinks hθ
  rw [IsLevelValue.formula, ReshetikhinTuraev.stabilisedEvaluation, ← h₁, ← h₂,
    ← hw.posInertia_linkingMatrix, ← hw.negInertia_linkingMatrix]
  simp only [← IsLevelValue.linkValue_eq_kirbySum h hmod]

end Module

/-- **The invariant at a level is that of the category at this level.**  Let `𝒞` with the twist `θ`
be the category of the group with character lattice `L` at the level `k`: the tilting modules with
weights in `L` of the quantum group at the root of unity, modulo negligible morphisms.  The number
`z` is the invariant of `(M, o)` if and only if `𝒞` is modular and `z` is the value of the surgery
formula in `𝒞`. -/
theorem isLevelValue_iff_isStabilisedValue (h : Published3.IsLevelCategory C k L θ) (hk : 0 < k)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (z : ℂ) :
    IsLevelValue C k L M o z ↔
      TensorCat.IsModular ℂ θ ∧ ReshetikhinTuraev.IsStabilisedValue ℂ θ o z := by
  have hF := h.isPremodular.1
  have := SimpleClass.finite_of_isFiniteAbelian ℂ 𝒞
  have := IsLocallyFinite.hasFiniteBiproducts ℂ 𝒞
  constructor
  · rintro ⟨hC, -, -, N, ρ, col, w₀, n, w, hmod, hL, ⟨m, K, e, hw, hs⟩, rfl⟩
    let _ : Fintype (SimpleClass 𝒞) := Fintype.ofFinite _
    have hθ : TensorCat.IsModular ℂ θ := (IsLevelValue.isModular_iff h hmod).1
      (hL.elim (fun hL => hL ▸ Checks.LevelModularity.isModular hC hmod) id)
    exact ⟨hθ, m, K, _, hs, ⟨n, w, e, fun _ => (), hw, fun _ => rfl, inferInstance, inferInstance,
      Finset.sum_congr rfl fun _ _ => (if_pos fun _ => rfl).symm⟩,
      IsLevelValue.formula_eq_stabilisedEvaluation h hθ hmod hw⟩
  · rintro ⟨hθ, m, K, F, hs, ⟨n, w, e, d, hw, -, _, _, rfl⟩, rfl⟩
    obtain ⟨N, ρ, col, w₀, hmod⟩ := exists_isModule_of_isSimple h.1 k
    refine ⟨h.1, hk, fun i => ?_, N, ρ, col, w₀, n, w, hmod,
      Or.inr ((IsLevelValue.isModular_iff h hmod).2 hθ), ⟨m, K, e, hw, hs⟩, ?_⟩
    · rw [CartanDatum.toWeight_single]
      exact h.2.1 i
    · rw [IsLevelValue.formula_eq_stabilisedEvaluation h hθ hmod hw]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ => if_pos fun _ => rfl)

end WRT.Lie

end
