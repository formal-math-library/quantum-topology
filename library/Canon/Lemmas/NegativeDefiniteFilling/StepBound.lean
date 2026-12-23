/-
One knot through its triangle: an onto component whose shift is boundedly below the bottoms.
-/
import Canon.Lemmas.NegativeDefiniteFilling.StepOnto
import Canon.Lemmas.NegativeDefiniteFilling.TowerBound

/-!
# One knot, with a bound

In the triangle of a knot that raises the order of the first homology the map back from the third
group has finite rank.  So from every structure of the source some member of any decomposition of
the map into maps of towers is onto on `HF^∞`, and its shift falls short of the difference of the
bottoms by at most twice the dimension of the third group over a divisible part.

## Main results

* `FloerAnalysis.GradedTower.exists_member_bottom_le_from`: the member and its bound.
-/

open scoped Polynomial LaurentPolynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology Module Function

noncomputable section

namespace FloerAnalysis.GradedTower

open IndexAdditivity FlavourLevels

variable {K : Type*} [Field K] {S S' : Type*} [Fintype S] [Fintype S'] [DecidableEq S]
  {G : S → Type*} [∀ a, Finite (G a)] {c : ∀ a, G a → G a → ℤ → K} {M : ∀ a, G a → ℤ}
  {G' : S' → Type*} [∀ b, Finite (G' b)] {c' : ∀ b, G' b → G' b → ℤ → K} {M' : ∀ b, G' b → ℤ}
  [∀ a, Module K (levelHomology (c a) Flavour.plus.levels)]
  [∀ a, IsScalarTower K K[X] (levelHomology (c a) Flavour.plus.levels)]
  [∀ b, Module K (levelHomology (c' b) Flavour.plus.levels)]
  [∀ b, IsScalarTower K K[X] (levelHomology (c' b) Flavour.plus.levels)]
  {C : Type*} [AddCommGroup C] [Module K C] {w : Module.End K C}

/-- **An onto member with a bound.**  When the target has as many structures as the source and the
index of the third group together, from every structure `a` of the source some member `γ` of the
entries is onto on `HF^∞` with `d' ≤ d + t γ + 2 N`, in absolute degrees, where `N` is the
dimension of the third group over a divisible part `D`. -/
theorem exists_member_bottom_le_from
    {f : (∀ a, levelHomology (c a) Flavour.plus.levels) →ₗ[K]
      ∀ b, levelHomology (c' b) Flavour.plus.levels}
    {g : (∀ b, levelHomology (c' b) Flavour.plus.levels) →ₗ[K] C}
    {h : C →ₗ[K] ∀ a, levelHomology (c a) Flavour.plus.levels}
    (H : ∀ a, IsGradedBy (c a) (M a)) (H' : ∀ b, IsGradedBy (c' b) (M' b))
    (e : ∀ a, levelHomology (c a) Flavour.infinity.levels ≃ₗ[K[X]] K[T;T⁻¹])
    (e' : ∀ b, levelHomology (c' b) Flavour.infinity.levels ≃ₗ[K[X]] K[T;T⁻¹])
    {φ : ∀ a b, G a → G' b → ℤ → K}
    (hchain : ∀ a b (v : G a × Flavour.plus.levels →₀ K),
      levelDifferential (c' b) Flavour.plus.levels (levelMap (φ a b) Flavour.plus.levels v) =
        levelMap (φ a b) Flavour.plus.levels (levelDifferential (c a) Flavour.plus.levels v))
    (hentry : ∀ a b v hv hv', f (Pi.single a (cycleClass ((H a).commute Flavour.plus) v hv)) b =
      cycleClass ((H' b).commute Flavour.plus) (levelMap (φ a b) Flavour.plus.levels v) hv')
    (hf : f ∘ₗ piMap (fun a => plusVariable (c a)) = piMap (fun b => plusVariable (c' b)) ∘ₗ f)
    (hg : g ∘ₗ piMap (fun b => plusVariable (c' b)) = w ∘ₗ g)
    (hh : h ∘ₗ w = piMap (fun a => plusVariable (c a)) ∘ₗ h)
    (hfg : Exact f g) (hgh : Exact g h) (hhf : Exact h f) (hw : HasFiniteIndex w)
    (hsum : (Fintype.card S' : ℤ) = Fintype.card S + w.index)
    (D : Submodule K C) [FiniteDimensional K (C ⧸ D)] (hD : ∀ x ∈ D, ∃ y ∈ D, w y = x)
    {Γ : S → S' → Type*} {ψ : ∀ a b, Γ a b → G a → G' b → ℤ → K} {t : ∀ a b, Γ a b → ℤ}
    (hψ : ∀ a b γ, IsTowerMap (c a) (c' b) (M a) (M' b) (t a b γ) (ψ a b γ))
    (hfin : ∀ a b x y n, (Function.support fun γ => ψ a b γ x y n).Finite)
    (hψφ : ∀ a b x y n, ∑ᶠ γ, ψ a b γ x y n = φ a b x y n)
    {off d : S → ℚ} {off' d' : S' → ℚ}
    (hd : ∀ a, IsLevelTowerBottom (c a) (M a) (off a) (d a))
    (hd' : ∀ b, IsLevelTowerBottom (c' b) (M' b) (off' b) (d' b)) (a : S) :
    ∃ b γ, d' b ≤ d a + (t a b γ + off' b - off a) + 2 * finrank K (C ⧸ D) ∧
      ∀ v', levelDifferential (c' b) Flavour.infinity.levels v' = 0 →
        ∃ v, levelDifferential (c a) Flavour.infinity.levels v = 0 ∧
          levelMap (ψ a b γ) Flavour.infinity.levels v - v' ∈
            LinearMap.range (levelDifferential (c' b) Flavour.infinity.levels) := by
  classical
  have hA := fun a => hasFiniteIndex_and_index_plusVariable (H a) (e a)
  have hB := fun b => hasFiniteIndex_and_index_plusVariable (H' b) (e' b)
  obtain ⟨hu', heu⟩ := hasFiniteIndex_and_index_piMap fun a => (hA a).1
  obtain ⟨hv', hev⟩ := hasFiniteIndex_and_index_piMap fun b => (hB b).1
  have hnil : ∀ x, ∃ n : ℕ, (piMap (fun a => plusVariable (c a)) ^ n) x = 0 := fun x => by
    choose n hn using fun i => exists_pow_plusVariable_eq_zero (c := c i) (x i)
    refine ⟨Finset.univ.sup n, funext fun i => ?_⟩
    rw [piMap_pow_apply, Pi.zero_apply, ← Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ i)),
      pow_add, Module.End.mul_apply, hn, map_zero]
  have hrange := TriangleRank.finiteDimensional_range hu' hv' hw hnil hf hg hh hfg hgh hhf
    (by simp [heu, hev, (hA _).2, (hB _).2, hsum])
  let u := f ∘ₗ LinearMap.single K (fun a => levelHomology (c a) Flavour.plus.levels) a
  let i : LinearMap.ker u →ₗ[K] LinearMap.range h :=
    LinearMap.codRestrict _ (LinearMap.single K _ a ∘ₗ (LinearMap.ker u).subtype)
      fun x => (hhf _).1 x.2
  have hi : Injective i := fun x y hxy =>
    Subtype.ext (Pi.single_injective a (congrArg Subtype.val hxy))
  have : FiniteDimensional K (LinearMap.ker u) := FiniteDimensional.of_injective i hi
  obtain ⟨k, g₀, hg₀, hi₀, hne, hk⟩ := exists_notMem_ker (H a) (e a) (hd a) u
    ((LinearMap.finrank_le_finrank_of_injective hi).trans
      (finrank_range_le_quotient hh hnil D hD))
  obtain ⟨l, hl, hπ⟩ := exists_mem_infinityPiece (H a) hg₀ hi₀
  obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece ((H a).commute Flavour.infinity) hl
  obtain rfl := (mapsToPlus_iff (H a) v hv g₀).1 hπ
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hne
  obtain ⟨γ, hle, honto⟩ := exists_member_bottom_le (hψ a b) (hfin a b) (hψφ a b) (H a) (H' b)
    (e' b) (hd' b) hv hs fun hr => hb <| by
      refine (hentry a b _ _ ?_).trans ((cycleClass_eq_zero _).2 hr)
      rw [hchain, ← projection_differential (H a), hv, map_zero, map_zero]
  exact ⟨b, γ, by linarith, honto⟩

end FloerAnalysis.GradedTower

end
