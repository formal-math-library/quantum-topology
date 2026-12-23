/-
The differentials of the wound family for two basepoints as a stepped pair.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.SignedPairCounts
import Canon.Lemmas.RefinedNotions.OpenBookClass.LeadingCycle
import Canon.Lemmas.RefinedNotions.OpenBookClass.WoundSteps

/-!
# The complex of the wound family

Let the generators of a complex be generators of the wound family over generators of the cores, on
the falling and on the returning longitude, with degrees that a class of discs changes by its index,
less twice its multiplicity before the last turn, and by `s` times its step.  Then the differentials
for the basepoints before and after the last turn of the returning longitude are a stepped pair: the
first one lowers the degrees by one or by `1 + s`, and the second one has its short arrows.

## Main definitions

* `RefinedNotions.IsTurnFamily`: such generators.
* `RefinedNotions.IsStepDegree`: such degrees.

## Main results

* `RefinedNotions.IsTurnFamily.isStepped`: the two differentials.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Degeneration
open FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame Finsupp
open FloerAnalysis.DiscLevels (weightCount Counted)

noncomputable section

namespace RefinedNotions

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {n : ℕ}
  {X : Type*} {π : X → Gen F.lower (F.wound (bumpShift n))} {σ : X → Fin d → Circle} {k : X → ℕ}
  {b : X → Bool} {deg : X → ℤ} {s : ℤ}

/-- The generators `π x` lie over the generators `σ x` of the cores after `k x` turns, on the
returning longitude where `b x` is true, and those over one generator at most after no turn. -/
structure IsTurnFamily (π : X → Gen F.lower (F.wound (bumpShift n))) (σ : X → Fin d → Circle)
    (k : X → ℕ) (b : X → Bool) : Prop where
  /-- They are different. -/
  injective : Injective π
  /-- They lie over generators of the cores. -/
  isCrossingTuple : ∀ x, IsCrossingTuple (range ∘ F.lower) F.core (σ x)
  /-- There are few turns. -/
  lt : ∀ x, k x + 1 < n
  /-- After no turn there is one of them. -/
  eq_of_zero : ∀ x x', k x = 0 → k x' = 0 → σ x = σ x'
  /-- The generators. -/
  apply_eq : ∀ x, (π x).1 = SymmetricProductSpace.mk fun j =>
    F.wound (bumpShift n) j (turnTuple F n (σ x) (k x) (b x) j)

/-- Classes of discs change the degrees `deg` by their index, less twice their multiplicity before
the last turn of the returning longitude, and by `s` times their step. -/
def IsStepDegree (π : X → Gen F.lower (F.wound (bumpShift n))) (b : X → Bool) (s : ℤ)
    (deg : X → ℤ) : Prop :=
  ∀ (x x' : X) (φ : Cls F.lower (F.wound (bumpShift n)) (π x) (π x')) (μ : ℤ) (g : S → ℤ) (N : ℤ),
    IsMaslovIndex (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) φ μ →
      IsDomain (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) φ g →
        g (F.bumpPoint n (n - 2)) - g (F.bumpPoint n (n - 1)) = N + (b x).toNat - (b x').toNat →
          deg x - deg x' = μ - 2 * g (F.bumpPoint n 1) + s * N

variable {E : Gen F.lower (F.wound (bumpShift n)) → Gen F.lower (F.wound (bumpShift n)) → Type*}
  {f : ∀ x y, E x y → Cls F.lower (F.wound (bumpShift n)) x y}
  {R : Type*} [CommRing R] {w : ∀ x y, E x y → R}

/-- The classes have index one and no negative multiplicities. -/
def AreDiscClasses (f : ∀ x y, E x y → Cls F.lower (F.wound (bumpShift n)) x y) : Prop :=
  ∀ x y (t : E x y), IsMaslovIndex (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) (f x y t) 1 ∧
    ∀ p ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)), ∀ m,
      IsClassMultiplicity (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) p (f x y t) m → 0 ≤ m

variable (hn : 3 ≤ n) (hX : IsTurnFamily π σ k b)
  (hdeg : IsStepDegree π b s deg) (hf : AreDiscClasses f)
include hn hX hdeg hf

/-- **The step of a disc.** -/
theorem IsTurnFamily.exists_step_of_disc {x x' : X} (t : E (π x) (π x')) :
    ∃ g₀ g₁ N : ℤ, (∀ m, IsClassMultiplicity (range ∘ F.lower) (range ∘ F.wound (bumpShift n))
        (F.bumpPoint n 0) (f _ _ t) m ↔ m = g₀) ∧
      (∀ m, IsClassMultiplicity (range ∘ F.lower) (range ∘ F.wound (bumpShift n))
        (F.bumpPoint n 1) (f _ _ t) m ↔ m = g₁) ∧ deg x - deg x' = 1 - 2 * g₁ + s * N ∧
      (g₁ = 0 → N = 0 ∨ N = 1 ∧ b x = false ∧ b x' = true) ∧
      (¬(b x = true ∧ k x = 0) → ¬(b x' = true ∧ k x' = 0) →
        (N = 0 → g₁ = g₀) ∧ (g₀ = 0 → N = 0)) ∧
      (g₀ = 0 → k x = 0 → k x' = 0 ∧ (b x = true → b x' = true)) := by
  obtain ⟨hμ, hpos⟩ := hf _ _ t
  obtain ⟨g, hg⟩ := exists_isDomain (f _ _ t)
  have hoff : ∀ j < n, F.bumpPoint n j ∈
      offCurves (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) := fun j hj h =>
    F.bumpPoint_notMem hj (Or.inl h)
  obtain ⟨N, h1, h2, h3, h4⟩ := exists_step hn (hX.isCrossingTuple x) (hX.isCrossingTuple x')
    (hX.lt x) (hX.lt x') (isEdgeDomain_of_isDomain (hX.apply_eq x) (hX.apply_eq x') hg
      fun p hp => hpos p hp _ ((hg p hp _).2 rfl))
  exact ⟨_, _, N, fun m => hg _ (hoff 0 (by omega)) m, fun m => hg _ (hoff 1 (by omega)) m,
    hdeg x x' _ 1 g N hμ hg h1, h2, h3, fun h h' => ⟨(h4 h h').1, (h4 h h').2.1⟩⟩

/-- **The arrows before the last turn** lower the degree by one, or by `1 + s` from the falling to
the returning longitude. -/
theorem IsTurnFamily.degree_of_weightCount_ne_zero {x x' : X}
    (h : weightCount f w (F.bumpPoint n 1) (π x) (π x') 0 ≠ 0) :
    deg x' = deg x - 1 ∨ deg x' = deg x - 1 - s ∧ b x = false ∧ b x' = true := by
  obtain ⟨t, ht⟩ := DiscLevels.nonempty_of_weightCount_ne_zero h
  obtain ⟨g₀, g₁, N, -, h1, hd, hN, -⟩ := hX.exists_step_of_disc hn hdeg hf t
  obtain rfl := (h1 0).1 ht
  rcases hN rfl with rfl | ⟨rfl, hb⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, hb⟩

/-- **The short arrows for the two basepoints** are the same, except at the last turn. -/
theorem IsTurnFamily.weightCount_eq {x x' : X} (hx : ¬(b x = true ∧ k x = 0))
    (hx' : ¬(b x' = true ∧ k x' = 0)) (hs : s ≠ 0) (hd : deg x' = deg x - 1) :
    weightCount f w (F.bumpPoint n 0) (π x) (π x') 0 =
      weightCount f w (F.bumpPoint n 1) (π x) (π x') 0 := by
  have h : ∀ t : E (π x) (π x'), IsClassMultiplicity (range ∘ F.lower)
      (range ∘ F.wound (bumpShift n)) (F.bumpPoint n 0) (f _ _ t) 0 ↔
        IsClassMultiplicity (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) (F.bumpPoint n 1)
          (f _ _ t) 0 := fun t => by
    obtain ⟨g₀, g₁, N, h0, h1, hd', -, hN, -⟩ := hX.exists_step_of_disc hn hdeg hf t
    obtain ⟨e₁, e₂⟩ := hN hx hx'
    rw [h0, h1]
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [e₁ (e₂ e.symm), ← e]
    · have : s * N = 0 := by omega
      rw [← e₁ ((mul_eq_zero.1 this).resolve_left hs), ← e]
  exact finsum_comp_equiv (Equiv.subtypeEquivRight h) (f := fun a => w _ _ a.1)

/-- After the last turn there are no other arrows between the other generators. -/
theorem IsTurnFamily.weightCount_eq_zero {x x' : X} (hx : ¬(b x = true ∧ k x = 0))
    (hx' : ¬(b x' = true ∧ k x' = 0)) (hd : deg x' ≠ deg x - 1) :
    weightCount f w (F.bumpPoint n 0) (π x) (π x') 0 = 0 := by
  by_contra h
  obtain ⟨t, ht⟩ := DiscLevels.nonempty_of_weightCount_ne_zero h
  obtain ⟨g₀, g₁, N, h0, h1, hd', -, hN, -⟩ := hX.exists_step_of_disc hn hdeg hf t
  obtain ⟨e₁, e₂⟩ := hN hx hx'
  have e := (h0 0).1 ht
  have e₃ := e₁ (e₂ e.symm)
  rw [e₂ e.symm, e₃, ← e] at hd'
  omega

/-- After the last turn the first generator leads to the last one only, and that one to none. -/
theorem IsTurnFamily.weightCount_eq_zero_of_turns (hs : Even s) {x x' : X} (hx : k x = 0)
    (hxx : k x' = 0 → b x' = true → b x = true) :
    weightCount f w (F.bumpPoint n 0) (π x) (π x') 0 = 0 := by
  by_contra h
  obtain ⟨t, ht⟩ := DiscLevels.nonempty_of_weightCount_ne_zero h
  obtain ⟨g₀, g₁, N, h0, h1, hd', -, -, hN⟩ := hX.exists_step_of_disc hn hdeg hf t
  obtain ⟨hk, hb⟩ := hN ((h0 0).1 ht).symm hx
  have e : x = x' := hX.injective (Subtype.ext (by
    rw [hX.apply_eq, hX.apply_eq, hX.eq_of_zero x x' hx hk, hx, hk,
      show b x = b x' from Bool.eq_iff_iff.2 ⟨hb, hxx hk⟩]))
  rw [e, sub_self] at hd'
  obtain ⟨r, rfl⟩ := hs
  have : (1 : ℤ) = 2 * (g₁ - r * N) := by linear_combination -hd'
  omega

/-- **The two differentials** are a stepped pair. -/
theorem IsTurnFamily.isStepped (hs : 0 < s) (hs' : Even s) {A B : (X →₀ R) →ₗ[R] (X →₀ R)}
    (hA : ∀ x x', A (single x 1) x' = weightCount f w (F.bumpPoint n 1) (π x) (π x') 0)
    (hB : ∀ x x', B (single x 1) x' = weightCount f w (F.bumpPoint n 0) (π x) (π x') 0)
    (hsq : ∀ v, A (A v) = 0) (hex : ∀ v, B v = 0 → ∃ c, B c = v) {p q : X}
    (hp : k p = 0 ∧ b p = false) (hq : k q = 0 ∧ b q = true)
    (hu : IsUnit (B (single p 1) q)) (hd : deg q = deg p + 1) : IsStepped A B deg s p q := by
  have hne : ∀ x ≠ q, ¬(b x = true ∧ k x = 0) := fun x hx ⟨h, h'⟩ =>
    hx (hX.injective (Subtype.ext (by
      rw [hX.apply_eq, hX.apply_eq, hX.eq_of_zero x q h' hq.1, h', hq.1, h, hq.2])))
  refine ⟨hsq, hex, fun x x' h => ?_, fun x hx x' hx' h => ?_, fun x hx x' hx' h => ?_, ?_, ?_, hd⟩
  · rw [hA] at h
    exact (hX.degree_of_weightCount_ne_zero hn hdeg hf h).imp_right And.left
  · rw [hA, hB, hX.weightCount_eq hn hdeg hf (hne x hx) (hne x' hx') hs.ne' h]
  · rw [hB, hX.weightCount_eq_zero hn hdeg hf (hne x hx) (hne x' hx') h]
  · exact Finsupp.ext fun x => by
      rw [hB, hX.weightCount_eq_zero_of_turns hn hdeg hf hs' hq.1 fun _ _ => hq.2,
        Finsupp.zero_apply]
  · refine ⟨hu.unit, Finsupp.ext fun x => ?_⟩
    rcases eq_or_ne x q with rfl | hx
    · rw [single_eq_same, IsUnit.unit_spec]
    · rw [hB, single_eq_of_ne hx, hX.weightCount_eq_zero_of_turns hn hdeg hf hs' hp.1
        fun h h' => (hne x hx ⟨h', h⟩).elim]

end RefinedNotions

end
