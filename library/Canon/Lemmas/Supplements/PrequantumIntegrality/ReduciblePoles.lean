/-
Horizontal lifts of the spirals of twisted representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.VarietyCurve
import Canon.Lemmas.FurtherTheory.Faithful.Relator.Moduli
import Canon.Lemmas.Supplements.PrequantumIntegrality.Pole
import Canon.Lemmas.Supplements.PrequantumIntegrality.TwistedArea

/-!
# Spirals of twisted representations

The twists of a handle by `exp(X / s)` make a spiral for `s → 0`.  It is a smooth curve of
representations when the values on the handle are smooth and commute with `X` for `s ≤ 0`.  So it
has a horizontal lift to every line bundle over the moduli space whose parallel transport is defined
along smooth curves of representations, reducible ones included.

## Main definition

* `Supplements.PrequantumIntegrality.HasHorizontalLifts`: smooth curves of representations have
  horizontal lifts.

## Main results

* `Supplements.PrequantumIntegrality.contDiff_twisted_inv`: the spirals are smooth.
* `Supplements.PrequantumIntegrality.hasConvergentLift_of_tuple`: their lifts.
-/

open Filter FurtherTheory.Faithful FlatConnection Matrix QuantumRep.SUn Set Topology
open FurtherNotions.PrequantumIntegrality
open scoped ContDiff Manifold Matrix.Norms.L2Operator

noncomputable section

namespace Supplements.PrequantumIntegrality

variable {g n : ℕ} {d : ZMod n}

section Smooth

variable {p : ℝ → Tuple g n} {X : suAlgebra n} {a : Fin n → ℝ}
  (hX : X.1 = diagonal fun j => (a j : ℂ) * Complex.I)
include hX

/-- The entries of a conjugate by a diagonal one-parameter group. -/
theorem conj_suExp_apply (r : ℝ) (M : specialUnitaryGroup (Fin n) ℂ) (i j : Fin n) :
    (suExp (r • X) * M * (suExp (r • X))⁻¹).1 i j =
      Complex.exp ((r * (a i - a j) : ℝ) * Complex.I) * M.1 i j := by
  have h1 : ∀ r : ℝ, (suExp (r • X)).1 =
      diagonal fun j => Complex.exp ((r * a j : ℝ) * Complex.I) := fun r => by
    rw [coe_suExp, Submodule.coe_smul, hX, ← diagonal_smul, JonesRep.exp_diagonal_complex]
    congr 1
    funext j
    simp [mul_assoc]
  rw [show (suExp (r • X))⁻¹ = suExp (-r • X) from
    (suExp_neg _).symm.trans (congrArg suExp (_root_.neg_smul r X).symm)]
  show ((suExp (r • X)).1 * M.1 * (suExp (-r • X)).1) i j = _
  rw [h1, h1, mul_diagonal, diagonal_mul, mul_right_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **The spirals of twisted representations are smooth.** -/
theorem contDiff_twisted_inv {c : Fin g → ℝ} {x : Fin g × Fin 2}
    (hp : ContDiff ℝ ∞ fun s => (p s x).1)
    (h0 : c x.1 = 0 ∨ ∀ s ≤ 0, Commute X.1 (p s x).1) (i j : Fin n) :
    ContDiff ℝ ∞ fun s => (twisted p c X (s, s⁻¹) x).1 i j := by
  have h1 : ContDiff ℝ ∞ fun s => (p s x).1 i j :=
    (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.comp hp
  simp only [twisted, conj_suExp_apply hX]
  rcases eq_or_ne (c x.1 * (a i - a j)) 0 with h2 | h2
  · have h3 : ∀ s : ℝ, c x.1 * s⁻¹ * (a i - a j) = 0 := fun s => by
      rw [mul_right_comm, h2, zero_mul]
    simpa only [h3, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] using h1
  · have h3 : ∀ s ≤ 0, (p s x).1 i j = 0 := fun s hs => by
      have h4 := congrFun (congrFun ((h0.resolve_left (left_ne_zero_of_mul h2)) s hs).eq i) j
      rw [hX, diagonal_mul, mul_diagonal, mul_comm, ← sub_eq_zero, ← mul_sub, ← sub_mul,
        ← Complex.ofReal_sub] at h4
      exact (mul_eq_zero.1 h4).resolve_right (mul_ne_zero (Complex.ofReal_ne_zero.2
        (right_ne_zero_of_mul h2)) Complex.I_ne_zero)
    convert contDiff_exp_inv_mul h1 h3 (c x.1 * (a i - a j)) 0 using 3 with s
    rw [pow_zero, Complex.ofReal_one, mul_one, mul_right_comm]

end Smooth

variable {F P Y : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P]
  [ChartedSpace F P] [IsManifold 𝓘(ℝ, F) ∞ P] [TopologicalSpace Y] {π : P → irreducibleModuli g n d}
  {θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ} {ι : P → Y}

variable (π θ ι) in
/-- Every smooth curve of representations, reducible ones included, has a continuous lift to `Y`
that is a horizontal curve of `P` over the irreducible locus. -/
def HasHorizontalLifts : Prop :=
  ∀ γ : ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d), IsSmoothCurve γ →
    ∃ c : ℝ → Y, Continuous c ∧ ∀ t, Quotient.mk'' (γ t) ∈ irreducibleModuli g n d →
      ∃ q : ℝ → P, ∀ᶠ s in 𝓝 t, ι (q s) = c s ∧ IsHorizontalAt 𝓘(ℝ, F) θ q s ∧
        (π (q s)).1 = Quotient.mk'' (γ s)

/-- **The lifts of a family of tuples** to the circle bundle converge, also at reducible tuples. -/
theorem hasConvergentLift_of_tuple (hι : Function.Injective ι) (hL : HasHorizontalLifts π θ ι)
    {R : ℝ → Tuple g n} (hR : ∀ x i j, ContDiff ℝ ∞ fun s => (R s x).1 i j)
    (hr : ∀ s, FreeGroup.lift (R s) (FreeGroup.mk (surfaceWord g)) = (specialUnitaryCentre n d).1)
    {Γ : ℝ → irreducibleModuli g n d} (hΓ : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ (k : _)
      (ρ : IrreducibleRep g n d), conjTuple k (tuple ρ) = R s ∧ ρ.toModuli = Γ s) :
    HasConvergentLift π θ ι Γ := by
  have h1 : ∀ s, ∃ ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d),
      (fun x => ρ.1 (some x)) = R s := fun s => range_generators.symm.subset (hr s)
  choose γ hγ using h1
  obtain ⟨c, hc, hq⟩ := hL γ fun x i j => by
    have h2 : ∀ s, (γ s).1 (some x) = R s x := fun s => congrFun (hγ s) x
    simpa only [h2] using hR x i j
  have hγΓ : ∀ s ∈ Ioo (0 : ℝ) 1, Quotient.mk'' (γ s) = (Γ s).1 := fun s hs => by
    obtain ⟨k, ρ, h2, h3⟩ := hΓ s hs
    rw [← h3]
    refine Quotient.sound ⟨ConjAct.toConjAct k, isEmbedding_generators.injective ?_⟩
    exact h2.trans (hγ s).symm
  choose q hq using fun s (hs : s ∈ Ioo (0 : ℝ) 1) => hq s ((hγΓ s hs).symm ▸ (Γ s).2)
  have h0 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  let Q : ℝ → P := fun s => if hs : s ∈ Ioo (0 : ℝ) 1 then q s hs s else q _ h0 0
  have hQ : ∀ s ∈ Ioo (0 : ℝ) 1, ι (Q s) = c s := fun s hs => by
    rw [show Q s = _ from dif_pos hs]
    exact (hq s hs).self_of_nhds.1
  refine ⟨Q, c 0, fun s hs => ?_, (hc.tendsto 0).mono_left nhdsWithin_le_nhds |>.congr' ?_⟩
  · have h2 : Q =ᶠ[𝓝 s] q s hs := by
      filter_upwards [hq s hs, isOpen_Ioo.mem_nhds hs] with t ht hts
      exact hι ((hQ t hts).trans ht.1.symm)
    obtain ⟨-, h3, h4⟩ := (hq s hs).self_of_nhds
    refine ⟨⟨h3.1.congr_of_eventuallyEq h2, ?_⟩, ?_⟩
    · exact (form_mfderiv_congr (θ := θ) (J := 𝓘(ℝ)) h2 (1 : ℝ)).trans h3.2
    · exact Subtype.ext ((congrArg (fun p => (π p).1) h2.self_of_nhds).trans (h4.trans (hγΓ s hs)))
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs using (hQ s hs).symm

end Supplements.PrequantumIntegrality
