/-
The signature of the closed manifold cannot vanish.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Assembly.Depth
import Canon.Lemmas.TopologicalTheories.Rank.AssembledForm
import Canon.Lemmas.TopologicalTheories.Rho.Closed.Symmetry
import Canon.Lemmas.TopologicalTheories.Rho.Pairing

/-!
# The closed manifold has no surviving copy

In a closed manifold whose twisted and ordinary signatures agree let the classes of the copies of
base knots, with an isotropic half of the rest, span the forms.  The twisted signature is then the
signed sum of the numbers of the copies whose meridian survives, and the ordinary one is zero; so
the copies of a knot that all have one sign all die.

## Main definitions

* `FarTopology.Rank.HasClasses z n k m s μ`: the classes of the copies and of the isotropic half.

## Main results

* `FarTopology.Rank.loopIn_of_hasClasses`: a copy of such a knot dies.
-/

open CategoryTheory AlgebraicTopology GroupRing TopologicalFour TopologicalFour.LTwo
open TopologicalFour.InfiniteRank TopManifold TopManifold.IsEquivariantL2Signature
open TopManifold.IsRhoInvariant

noncomputable section

namespace FarTopology.Rank

variable {Y : Type} [TopologicalSpace Y]

/-- Over every system of solvable length `n + 1` the pairing of the closed manifold has rank at
most `2 N + 2 k` and contains, for each copy `x`, two classes with the form
`s x • baseForm (m x) g`, where `g` is trivial exactly when the system kills the meridian `μ x`,
and `k` independent isotropic classes orthogonal to them. -/
def HasClasses (z : singularChain Y 4) (n k : ℕ) {N : ℕ} (m : Fin N → ℕ) (s : Fin N → ℤ)
    (μ : Fin N → C(Circle, Y)) : Prop :=
  ∀ (Γ : Type) [Group Γ], Group.IsPolyTorsionFreeAbelian Γ → derivedSeries Γ (n + 1) = ⊥ →
    ∀ (y : Y) (φ : FundamentalGroup Y y →* Γ),
    rationalDerivedSeries (FundamentalGroup Y y) (n + 1) ≤ φ.ker →
    ∀ a : singularCochain Y Γ 1, IsGroupCocycle a → InducesHom a y φ →
      (∀ x : Fin (2 * N + 2 * k + 1) → equivariantCocycles a (∅ : Set Y),
        ¬RowsIndependent (Rho.cocyclePairing a z ∅) x) ∧
      ∃ (g : Fin N → Γ) (C : Fin N → Fin 2 → equivariantCocycles a (∅ : Set Y))
        (L : Fin k → equivariantCocycles a (∅ : Set Y)),
        (∀ x i j, Rho.cocyclePairing a z ∅ (C x i) (C x j) = s x • baseForm (m x) (g x) i j) ∧
        (∀ x x' i j, x ≠ x' → Rho.cocyclePairing a z ∅ (C x i) (C x' j) = 0) ∧
        RowsIndependent (Rho.cocyclePairing a z ∅) L ∧
        (∀ i j, Rho.cocyclePairing a z ∅ (L i) (L j) = 0) ∧
        (∀ i x j, Rho.cocyclePairing a z ∅ (L i) (C x j) = 0) ∧
        ∀ (x : Fin N) (δ : Path y (μ x 1)),
          g x = 1 ↔
            φ ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ).symm (loopClass (μ x))) = 1

/-- **A copy dies.**  If the copies of the knot `i` all have one sign, the meridian of none of them
stays outside the rational derived term of index `n + 1`. -/
theorem loopIn_of_hasClasses [PathConnectedSpace Y] {z : singularChain Y 4}
    (hz : singularChainBoundary Y 4 z = 0)
    (hclosed : ∀ (Γ : Type) [Group Γ], Group.IsPolyTorsionFreeAbelian Γ →
      ∀ a : singularCochain Y Γ 1, IsGroupCocycle a →
      ∃ σ, HasPairingSignature (Rho.cocyclePairing a z ∅) σ ∧
        HasPairingSignature (Rho.cocyclePairing (fun _ => (1 : Γ)) z ∅) σ)
    (hcocycle : ∀ {Γ : Type} [Group Γ] (y : Y) (φ : FundamentalGroup Y y →* Γ),
      ∃ a : singularCochain Y Γ 1, IsGroupCocycle a ∧ InducesHom a y φ)
    {n k N : ℕ} (j : Fin N → ℕ) {s : Fin N → ℤ} {μ : Fin N → C(Circle, Y)}
    (hclasses : HasClasses z n k (fun x => basePrime (j x)) s μ)
    (hs : ∀ x, s x = 1 ∨ s x = -1) (x₀ : Fin N) (hsame : ∀ x, j x = j x₀ → s x = s x₀) :
    LoopIn (n + 1) (μ x₀) := by
  classical
  by_contra hout
  set y : Y := μ x₀ 1
  set Γ := FundamentalGroup Y y ⧸ rationalDerivedSeries (FundamentalGroup Y y) (n + 1)
  have hΓ : Group.IsPolyTorsionFreeAbelian Γ :=
    isPolyTorsionFreeAbelian_quotient_rationalDerivedSeries (n + 1)
  obtain ⟨a, ha, hφ⟩ := hcocycle y (QuotientGroup.mk' _ : _ →* Γ)
  obtain ⟨σ, hσ, hσ₁⟩ := hclosed Γ hΓ a ha
  have := uniqueProds_of_isPolyTorsionFreeAbelian hΓ
  have hzS : singularChainBoundary Y 4 z ∈ singularChainsIn Y (∅ : Set Y) 3 := by
    rw [hz]
    exact zero_mem _
  have hone : ∀ x, 1 ≤ basePrime (j x) := fun x => (prime_basePrime (j x)).one_le
  have key : ∀ (φ : FundamentalGroup Y y →* Γ)
      (_ : rationalDerivedSeries (FundamentalGroup Y y) (n + 1) ≤ φ.ker)
      (b : singularCochain Y Γ 1), IsGroupCocycle b → InducesHom b y φ →
      HasPairingSignature (Rho.cocyclePairing b z ∅) σ →
      ∃ g : Fin N → Γ,
        (∀ (x : Fin N) (δ : Path y (μ x 1)), g x = 1 ↔
          φ ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ).symm (loopClass (μ x))) = 1) ∧
        σ = ∑ x, (s x : ℝ) * if g x = 1 then 0 else baseNumber (basePrime (j x)) := by
    intro φ hker b hb hbφ hbσ
    obtain ⟨hrank, g, C, L, hC, hCC, hL, hiso, horth, hg⟩ :=
      hclasses Γ hΓ (derivedSeries_quotient_rationalDerivedSeries (n + 1)) y φ hker b hb hbφ
    have hB : ∀ u v, Rho.cocyclePairing b z ∅ u v =
        adjointElement (Rho.cocyclePairing b z ∅ v u) := fun u v =>
      Rho.equivariantPairing_symm hb hzS u.2 v.2
    exact ⟨g, hg, hbσ.unique (hasFolnerSets_of_isPolyTorsionFreeAbelian hΓ) hB
      (hasPairingSignature_of_copies hΓ hB _ hone s hs g hrank C hC hCC L hL hiso horth)⟩
  have hzero : σ = 0 := by
    obtain ⟨g, hg, hσg⟩ := key 1 (by rw [MonoidHom.ker_one]; exact le_top) (fun _ => 1)
      (fun _ => one_mul _) (fun _ => inv_one.symm) hσ₁
    rw [hσg]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [if_pos ((hg x (PathConnectedSpace.somePath _ _)).2 rfl), mul_zero]
  obtain ⟨g, hg, hσg⟩ := key (QuotientGroup.mk' _) (QuotientGroup.ker_mk' _).ge a ha hφ hσ
  have hg₀ : g x₀ ≠ 1 := fun h => hout <| by
    have h1 := (hg x₀ (Path.refl _)).1 h
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
    have h2 := (fundamentalGroupMulEquivOfPath_mem_iff (Path.refl y) (n + 1) _).2 h1
    rwa [MulEquiv.apply_symm_apply] at h2
  rcases hs x₀ with h | h
  · exact sum_baseNumber_ne_zero j s g (j x₀) (fun x hx => by rw [hsame x hx, h]; exact one_pos)
      rfl hg₀ (hσg.symm.trans hzero)
  · refine sum_baseNumber_ne_zero j (fun x => -s x) g (j x₀)
      (fun x hx => by rw [hsame x hx, h]; decide) rfl hg₀ ?_
    simp only [Int.cast_neg, neg_mul, Finset.sum_neg_distrib, neg_eq_zero]
    exact hσg.symm.trans hzero

end FarTopology.Rank

end
