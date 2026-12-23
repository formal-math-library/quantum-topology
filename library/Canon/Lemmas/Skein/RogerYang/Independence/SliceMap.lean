/-
The skein algebra at `-1` as functions on a family of representations with parabolic punctures.
-/
import Canon.Lemmas.CharacterVariety.InvariantNullstellensatz
import Canon.Lemmas.Skein.RogerYang.Independence.SliceValues

/-!
# Functions on a dense family of the relative representations

Let `ρ` be a family of representations of the fundamental group of a punctured surface with
trace `-2` around the punctures, with traces of closed curves equal up to a constant sign to
given values, and such that a function vanishing on the family vanishes on all representations
with trace `-2` around the punctures.  Evaluating the skein algebra at `-1` on the family gives
the products of the values on multicurves, up to sign, the value `2` on the loops around the
punctures, and a kernel inside the radical of the ideal of these relations.

## Main results

* `Skein.RogerYang.exists_sliceMap`: the map, its values and its kernel.
-/

open scoped Manifold ContDiff
open CharacterVariety Matrix Set Function

noncomputable section

namespace Skein.RogerYang

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] [ConnectedSpace F]

/-- The left ideal of the relations setting the given classes equal to `2`. -/
def puncturesTwo (o : Manifold.Orientation (𝓡∂ 2) F) {V : Type*}
    (P : V → SkeinModule (thickenedOrientation o) ℂ (-1)) :
    Ideal (SkeinModule (thickenedOrientation o) ℂ (-1)) :=
  Ideal.span (range fun v => P v - 2)

/-- **The map to functions on the family.** -/
theorem exists_sliceMap (o : Manifold.Orientation (𝓡∂ 2) F) {g p : ℕ}
    (hS : Surface.IsOfType F g 0 p) (x₀ : F) {V X : Type*}
    (P : V → SkeinModule (thickenedOrientation o) ℂ (-1)) (γV : V → C(Circle, F))
    (hinj : ∀ v, Injective (γV v))
    (hsm : ∀ v, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t : ℝ => γV v (Circle.exp t))
    (himm : ∀ v t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => γV v (Circle.exp t)) t ≠ 0)
    (hP : ∀ v, P v = curveClass o ℂ (-1) (range (γV v)))
    (ρ : X → FundamentalGroup F x₀ →* SpecialLinearGroup (Fin 2) ℂ) (len : C(Circle, F) → X → ℂ)
    (hlen : ∀ (c : C(Circle, F)) (w : FundamentalGroup F x₀), FundamentalGroup.RepresentsLoop w c →
      ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
        ∀ x, (ρ x w : Matrix (Fin 2) (Fin 2) ℂ).trace = σ * len c x)
    (hpar : ∀ x v (w : FundamentalGroup F x₀), FundamentalGroup.RepresentsLoop w (γV v) →
      (ρ x w : Matrix (Fin 2) (Fin 2) ℂ).trace = -2)
    (hdense : ∀ f : invariantRing (FundamentalGroup F x₀), (∀ x, evalAlgHom (ρ x) f = 0) →
      ∀ r : FundamentalGroup F x₀ →* SpecialLinearGroup (Fin 2) ℂ,
        (∀ v w, FundamentalGroup.RepresentsLoop w (γV v) →
          (r w : Matrix (Fin 2) (Fin 2) ℂ).trace = -2) → evalAlgHom r f = 0) :
    ∃ Φ : SkeinModule (thickenedOrientation o) ℂ (-1) →ₐ[ℂ] (X → ℂ),
      (∀ v, Φ (P v) = 2) ∧ (∀ a, Φ a = 0 → ∃ m, a ^ m ∈ puncturesTwo o P) ∧
      ∀ (n : ℕ) (γ : Fin n → C(Circle, F)), (∀ i, Injective (γ i)) →
        (∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t : ℝ => γ i (Circle.exp t)) →
        (∀ i t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => γ i (Circle.exp t)) t ≠ 0) →
        Pairwise (Disjoint on fun i => range (γ i)) →
        ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
          ∀ x, Φ (curveClass o ℂ (-1) (⋃ i, range (γ i))) x = σ * ∏ i, len (γ i) x := by
  have : PathConnectedSpace F := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 2) F
  obtain ⟨ψ, hψ⟩ := exists_algEquiv_invariantRing o hS x₀
  let Φ : SkeinModule (thickenedOrientation o) ℂ (-1) →ₐ[ℂ] (X → ℂ) :=
    AlgHom.pi fun x => (evalAlgHom (ρ x)).comp ψ.toAlgHom
  have hΦ : ∀ a x, Φ a x = evalAlgHom (ρ x) (ψ a) := fun _ _ => rfl
  -- the loops around the punctures
  choose wV hwV using fun v => FundamentalGroup.exists_representsLoop x₀ (γV v)
  have hPv : ∀ v r, evalAlgHom r (ψ (P v)) = -(r (wV v) : Matrix (Fin 2) (Fin 2) ℂ).trace :=
    fun v r => by
      have := hψ 1 (fun _ => γV v) (fun _ => hinj v) (fun _ => hsm v) (fun _ => himm v)
        (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => wV v) (fun _ => hwV v) r
      rw [Set.iUnion_const, Fin.prod_univ_one, ← hP] at this
      exact this
  refine ⟨Φ, fun v => funext fun x => ?_, fun a ha => ?_, fun n γ h₁ h₂ h₃ h₄ => ?_⟩
  · rw [hΦ, hPv, hpar x v _ (hwV v), neg_neg]
    rfl
  · -- the Nullstellensatz
    have hfg := (hS.fundamentalGroup_fg_and_isReduced x₀).1
    have hrad : ψ a ∈ (Ideal.span (range fun v => ψ (P v - 2))).radical := by
      refine mem_radical_span_of_forall_evalAlgHom_eq_zero hfg _ fun r hr => ?_
      refine hdense _ (fun x => by rw [← hΦ, ha]; rfl) r fun v w hw => ?_
      have h2 := hr v
      have hw' := hψ 1 (fun _ => γV v) (fun _ => hinj v) (fun _ => hsm v) (fun _ => himm v)
        (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => w) (fun _ => hw) r
      rw [Set.iUnion_const, Fin.prod_univ_one, ← hP] at hw'
      rw [map_sub, map_sub, hw', map_ofNat, map_ofNat] at h2
      linear_combination -h2
    obtain ⟨m, hm⟩ := hrad
    refine ⟨m, ?_⟩
    have key : ∀ y ∈ Ideal.span (range fun v => ψ (P v - 2)), ψ.symm y ∈ puncturesTwo o P := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨v, rfl⟩ := hy
        rw [ψ.symm_apply_apply]
        exact Ideal.subset_span ⟨v, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
      | smul c y _ hy => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hy
    simpa using key _ hm
  · choose w hw using fun i => FundamentalGroup.exists_representsLoop x₀ (γ i)
    choose σ hσ hσv using fun i => hlen (γ i) (w i) (hw i)
    refine ⟨∏ i, -σ i, mul_self_eq_one_iff.1 ?_, fun x => ?_⟩
    · rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => by rw [neg_mul_neg, mul_self_eq_one_iff]; exact hσ i
    · rw [hΦ, hψ n γ h₁ h₂ h₃ h₄ w hw, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [hσv i x, neg_mul]

end Skein.RogerYang
