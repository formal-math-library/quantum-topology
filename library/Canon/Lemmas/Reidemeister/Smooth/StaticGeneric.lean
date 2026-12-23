/-
Almost every polynomial perturbation puts a fixed family of plane curves in general position.
-/
import Canon.Lemmas.Reidemeister.Smooth.MultiJet

/-!
# General position of a fixed family of curves after a generic perturbation

The parametric multijet transversality theorem `Reidemeister.Smooth.ae_genericJetsOn` is stated
for families of curves that move in time.  A family that does not move is a family in which no
event can be nondegenerate, because the derivative of every system of equations vanishes in the
direction of the time.  Hence, for almost every coefficient vector, the perturbed curves have no
cusp, no tangency and no triple point at the parameter points at which the perturbation is
switched on.

## Main definitions and results

* `Reidemeister.Smooth.staticPert`: the perturbed plane curves.
* `Reidemeister.Smooth.not_injective_fderiv_of_const_fst`: a function on `ℝ × V` which does not
  depend on the first variable has no injective derivative.
* `Reidemeister.Smooth.ae_regular_staticPert`: almost every perturbation is immersed, has only
  transversal double points and has no triple points, at the good parameter points.
-/

open scoped ContDiff
open MeasureTheory Diagram

noncomputable section

namespace Reidemeister.Smooth

variable {ι : Type*}

/-- The plane curves `σ i` perturbed by the polynomial field with coefficients `b`, evaluated
along the space curves `G i` and damped by the functions `θ i`. -/
def staticPert (S D : ℕ) (θ : ι → ℝ → ℝ) (G : ι → ℝ → EuclideanSpace ℝ (Fin 3))
    (σ : ι → ℝ → EuclideanSpace ℝ (Fin 2)) (b : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))
    (i : ι) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  σ i t + θ i t • pertField S D b (G i t)

/-- A function of a time and of a point of a normed space which does not depend on the time has
no injective derivative. -/
theorem not_injective_fderiv_of_const_fst {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ × V → Y}
    (hf : ∀ u u' τ, f (u, τ) = f (u', τ)) (x : ℝ × V) :
    ¬ Function.Injective (fderiv ℝ f x) := by
  intro hinj
  have h0 : fderiv ℝ f x ((1 : ℝ), (0 : V)) = 0 := by
    by_cases hd : DifferentiableAt ℝ f x
    · have h1 : HasDerivAt (fun t : ℝ => x + t • ((1 : ℝ), (0 : V))) ((1 : ℝ), (0 : V)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((1 : ℝ), (0 : V))).const_add x
      have h2 : HasDerivAt (fun t : ℝ => f (x + t • ((1 : ℝ), (0 : V))))
          (fderiv ℝ f x ((1 : ℝ), (0 : V))) 0 := by
        have h3 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • ((1 : ℝ), (0 : V))) := by
          simpa using hd.hasFDerivAt
        exact h3.comp_hasDerivAt 0 h1
      have h4 : (fun t : ℝ => f (x + t • ((1 : ℝ), (0 : V)))) = fun _ => f x := by
        funext t
        have : x + t • ((1 : ℝ), (0 : V)) = (x.1 + t, x.2) := by
          ext <;> simp
        rw [this]
        exact hf _ _ _
      rw [h4] at h2
      exact h2.unique (hasDerivAt_const 0 (f x))
    · rw [fderiv_zero_of_not_differentiableAt hd]
      rfl
  have h1 : ((1 : ℝ), (0 : V)) = 0 := hinj (h0.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.fst h1)

/-- **Almost every perturbation of a fixed family of curves is in general position at the good
points.**  Let `G i` be smooth space curves, `σ i` smooth plane curves and `θ i` smooth damping
functions.  For almost every coefficient vector `b` the perturbed plane curves
`staticPert S D θ G σ b` have the following properties at the parameter points at which the
damping function and the velocity of the space curve do not vanish: the velocity of the perturbed
curve is not zero; at a double point formed by two such parameter points with different points
of the space curves the two velocities are linearly independent; and three such parameter points
with pairwise different points of the space curves do not have the same image. -/
theorem ae_regular_staticPert [Finite ι] {S D : ℕ} (hS : 42 < S) (hD : 23 ≤ D)
    {θ : ι → ℝ → ℝ} {G : ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    {σ : ι → ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (hG : ∀ i, ContDiff ℝ ∞ (G i)) (hσ : ∀ i, ContDiff ℝ ∞ (σ i))
    (μ : Measure (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))) [μ.IsAddHaarMeasure] :
    ∀ᵐ b ∂μ,
      (∀ i t, θ i t ≠ 0 → deriv (G i) t ≠ 0 → deriv (staticPert S D θ G σ b i) t ≠ 0) ∧
      (∀ i j s t, θ i s ≠ 0 → θ j t ≠ 0 → deriv (G i) s ≠ 0 → deriv (G j) t ≠ 0 →
        G i s ≠ G j t → staticPert S D θ G σ b i s = staticPert S D θ G σ b j t →
        planeDet (deriv (staticPert S D θ G σ b i) s)
          (deriv (staticPert S D θ G σ b j) t) ≠ 0) ∧
      ∀ i j k s t u, θ i s ≠ 0 → θ j t ≠ 0 → θ k u ≠ 0 → deriv (G i) s ≠ 0 →
        deriv (G j) t ≠ 0 → deriv (G k) u ≠ 0 → G i s ≠ G j t → G j t ≠ G k u →
        G i s ≠ G k u → staticPert S D θ G σ b i s = staticPert S D θ G σ b j t →
        staticPert S D θ G σ b j t ≠ staticPert S D θ G σ b k u := by
  have hθ' : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => (fun (_ : ℝ) => θ) q.1 i q.2 := fun i =>
    (hθ i).comp contDiff_snd
  have hG' : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => (fun (_ : ℝ) => G) q.1 i q.2 := fun i =>
    (hG i).comp contDiff_snd
  have hσ' : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => (fun (_ : ℝ) => σ) q.1 i q.2 := fun i =>
    (hσ i).comp contDiff_snd
  filter_upwards [ae_genericJetsOn (θ := fun _ => θ) (F := fun _ => G) (c := fun _ => σ) hS hD
    hθ' hG' hσ' μ] with b hb
  -- the family does not depend on the time
  have hconst : ∀ (k : ℕ) (κ : Fin k → ι) (u u' : ℝ) (τ : Fin k → ℝ),
      jets (pertCurve S D (fun _ => θ) (fun _ => G) (fun _ => σ) b) κ (u, τ) =
        jets (pertCurve S D (fun _ => θ) (fun _ => G) (fun _ => σ) b) κ (u', τ) :=
    fun k κ u u' τ => rfl
  have hjet : ∀ (k : ℕ) (κ : Fin k → ι) (u : ℝ) (τ : Fin k → ℝ) (l : Fin k) (m : Fin 4),
      jets (pertCurve S D (fun _ => θ) (fun _ => G) (fun _ => σ) b) κ (u, τ) l m =
        iteratedDeriv m (staticPert S D θ G σ b (κ l)) (τ l) := fun k κ u τ l m => rfl
  -- the velocity
  have h1 : ∀ i t, θ i t ≠ 0 → deriv (G i) t ≠ 0 →
      deriv (staticPert S D θ G σ b i) t ≠ 0 := by
    intro i t hθt hGt h0
    have hgood : GoodPts (fun _ => θ) (fun _ => G) (fun _ : Fin 1 => i)
        ((0 : ℝ), fun _ : Fin 1 => t) :=
      ⟨fun _ => hθt, fun _ => hGt, fun l l' hll => absurd (Subsingleton.elim l l') hll⟩
    refine not_injective_fderiv_of_const_fst (f := fun x : ℝ × (Fin 1 → ℝ) =>
      cuspSys (jets (pertCurve S D (fun _ => θ) (fun _ => G) (fun _ => σ) b)
        (fun _ : Fin 1 => i) x)) (fun u u' τ => by rw [hconst 1 _ u u' τ]) _
      (hb.cusp _ _ hgood ?_)
    change jets (pertCurve S D (fun _ => θ) (fun _ => G) (fun _ => σ) b)
      (fun _ : Fin 1 => i) ((0 : ℝ), fun _ : Fin 1 => t) 0 1 = 0
    rw [hjet]
    simpa [iteratedDeriv_one] using h0
  refine ⟨h1, ?_, ?_⟩
  · intro i j s t hθs hθt hGs hGt hne heq hdet
    have hgood : GoodPts (fun _ => θ) (fun _ => G) (![i, j] : Fin 2 → ι)
        ((0 : ℝ), (![s, t] : Fin 2 → ℝ)) := by
      refine ⟨fun l => ?_, fun l => ?_, fun l l' hll => ?_⟩
      · fin_cases l
        · exact hθs
        · exact hθt
      · fin_cases l
        · exact hGs
        · exact hGt
      · fin_cases l <;> fin_cases l'
        · exact absurd rfl hll
        · exact hne
        · exact fun h => hne h.symm
        · exact absurd rfl hll
    refine not_injective_fderiv_of_const_fst (f := fun x : ℝ × (Fin 2 → ℝ) =>
      detSystem doubleSys tanA tanB
        (jets (pertCurve S D (fun _ => θ) (fun _ => G) (fun _ => σ) b) (![i, j] : Fin 2 → ι) x))
      (fun u u' τ => by rw [hconst 2 _ u u' τ]) _ (hb.tangency _ _ hgood ?_ ?_)
    · intro r
      left
      change jets (pertCurve S D (fun _ => θ) (fun _ => G) (fun _ => σ) b)
        (![i, j] : Fin 2 → ι) ((0 : ℝ), (![s, t] : Fin 2 → ℝ)) 0 1 ≠ 0
      rw [hjet]
      simpa [iteratedDeriv_one] using h1 i s hθs hGs
    · refine Prod.ext ?_ (funext fun r => ?_)
      · change jets (pertCurve S D (fun _ => θ) (fun _ => G) (fun _ => σ) b)
            (![i, j] : Fin 2 → ι) ((0 : ℝ), (![s, t] : Fin 2 → ℝ)) 0 0 -
          jets (pertCurve S D (fun _ => θ) (fun _ => G) (fun _ => σ) b)
            (![i, j] : Fin 2 → ι) ((0 : ℝ), (![s, t] : Fin 2 → ℝ)) 1 0 = 0
        rw [hjet, hjet]
        simpa [iteratedDeriv_zero, sub_eq_zero] using heq
      · change planeDet
          (jets (pertCurve S D (fun _ => θ) (fun _ => G) (fun _ => σ) b)
            (![i, j] : Fin 2 → ι) ((0 : ℝ), (![s, t] : Fin 2 → ℝ)) 0 1)
          (jets (pertCurve S D (fun _ => θ) (fun _ => G) (fun _ => σ) b)
            (![i, j] : Fin 2 → ι) ((0 : ℝ), (![s, t] : Fin 2 → ℝ)) 1 1) = 0
        rw [hjet, hjet]
        simpa [iteratedDeriv_one] using hdet
  · intro i j k s t u hθs hθt hθu hGs hGt hGu hij hjk hik heq heq'
    have hgood : GoodPts (fun _ => θ) (fun _ => G) (![i, j, k] : Fin 3 → ι)
        ((0 : ℝ), (![s, t, u] : Fin 3 → ℝ)) := by
      refine ⟨fun l => ?_, fun l => ?_, fun l l' hll => ?_⟩
      · fin_cases l
        · exact hθs
        · exact hθt
        · exact hθu
      · fin_cases l
        · exact hGs
        · exact hGt
        · exact hGu
      · fin_cases l <;> fin_cases l'
        · exact absurd rfl hll
        · exact hij
        · exact hik
        · exact fun h => hij h.symm
        · exact absurd rfl hll
        · exact hjk
        · exact fun h => hik h.symm
        · exact fun h => hjk h.symm
        · exact absurd rfl hll
    refine not_injective_fderiv_of_const_fst (f := fun x : ℝ × (Fin 3 → ℝ) =>
      tripleSys
        (jets (pertCurve S D (fun _ => θ) (fun _ => G) (fun _ => σ) b)
          (![i, j, k] : Fin 3 → ι) x))
      (fun u u' τ => by rw [hconst 3 _ u u' τ]) _ (hb.triple _ _ hgood ?_)
    refine Prod.ext ?_ ?_
    · change jets (pertCurve S D (fun _ => θ) (fun _ => G) (fun _ => σ) b)
          (![i, j, k] : Fin 3 → ι) ((0 : ℝ), (![s, t, u] : Fin 3 → ℝ)) 0 0 -
        jets (pertCurve S D (fun _ => θ) (fun _ => G) (fun _ => σ) b)
          (![i, j, k] : Fin 3 → ι) ((0 : ℝ), (![s, t, u] : Fin 3 → ℝ)) 1 0 = 0
      rw [hjet, hjet]
      simpa [iteratedDeriv_zero, sub_eq_zero] using heq
    · change jets (pertCurve S D (fun _ => θ) (fun _ => G) (fun _ => σ) b)
          (![i, j, k] : Fin 3 → ι) ((0 : ℝ), (![s, t, u] : Fin 3 → ℝ)) 1 0 -
        jets (pertCurve S D (fun _ => θ) (fun _ => G) (fun _ => σ) b)
          (![i, j, k] : Fin 3 → ι) ((0 : ℝ), (![s, t, u] : Fin 3 → ℝ)) 2 0 = 0
      rw [hjet, hjet]
      simpa [iteratedDeriv_zero, sub_eq_zero] using heq'

end Reidemeister.Smooth
