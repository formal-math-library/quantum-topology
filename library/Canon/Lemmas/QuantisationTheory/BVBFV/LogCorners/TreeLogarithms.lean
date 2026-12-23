/-
Sums of products of logarithms with smooth functions.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogStates
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Functions smooth up to logarithms

Let finitely many functions `ℓ` be given on parameters, in the applications the logarithms of the
relative scales of a tree of clusters.  A function is smooth up to them on a set `s` when on a
smaller set `s₀`, where the scales are positive, it is a finite sum of products of powers of them
with functions smooth on `s`.  Such functions form a module closed under bilinear maps, so under
products and wedges, and contain the monomials in the logarithms of the scales of clusters when
the logarithm of each scale does.

## Main definitions

* `QuantisationTheory.BVBFV.IsLogSmoothOn`: these functions.

## Main results

* `QuantisationTheory.BVBFV.IsLogSmoothOn.add`, `QuantisationTheory.BVBFV.IsLogSmoothOn.bilinear`:
  the closure properties.
* `QuantisationTheory.BVBFV.IsLogSmoothOn.comp`: change of parameters.
* `QuantisationTheory.BVBFV.isLogSmoothOn_logarithmicMonomial`: monomials in the scales.
-/

open Set
open scoped ContDiff
open FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']
  {W'' : Type*} [NormedAddCommGroup W''] [NormedSpace ℝ W'']
  {κ : Type*} [Fintype κ]

/-- On `s₀` the function is a finite sum of products of powers of the functions `ℓ` with functions
smooth on `s`. -/
def IsLogSmoothOn (ℓ : κ → X → ℝ) (s s₀ : Set X) (F : X → W) : Prop :=
  ∃ (J : ℕ) (p : Fin J → κ → ℕ) (G : Fin J → X → W), (∀ j, ContDiffOn ℝ ∞ (G j) s) ∧
    ∀ x ∈ s₀, F x = ∑ j, (∏ a, ℓ a x ^ p j a) • G j x

variable {ℓ : κ → X → ℝ} {s s₀ : Set X}

/-- Smooth functions are smooth up to logarithms. -/
theorem isLogSmoothOn_of_contDiffOn {F : X → W} (hF : ContDiffOn ℝ ∞ F s) :
    IsLogSmoothOn ℓ s s₀ F :=
  ⟨1, fun _ _ => 0, fun _ => F, fun _ => hF, fun _ _ => by simp⟩

/-- A function equal on `s₀` to one smooth up to logarithms is so. -/
theorem IsLogSmoothOn.congr {F F' : X → W} (hF : IsLogSmoothOn ℓ s s₀ F)
    (h : ∀ x ∈ s₀, F' x = F x) : IsLogSmoothOn ℓ s s₀ F' := by
  obtain ⟨J, p, G, hG, he⟩ := hF
  exact ⟨J, p, G, hG, fun x hx => (h x hx).trans (he x hx)⟩

/-- Smaller sets. -/
theorem IsLogSmoothOn.mono {F : X → W} (hF : IsLogSmoothOn ℓ s s₀ F) {t t₀ : Set X} (ht : t ⊆ s)
    (ht₀ : t₀ ⊆ s₀) : IsLogSmoothOn ℓ t t₀ F := by
  obtain ⟨J, p, G, hG, he⟩ := hF
  exact ⟨J, p, G, fun j => (hG j).mono ht, fun x hx => he x (ht₀ hx)⟩

/-- Sums. -/
theorem IsLogSmoothOn.add {F F' : X → W} (hF : IsLogSmoothOn ℓ s s₀ F)
    (hF' : IsLogSmoothOn ℓ s s₀ F') : IsLogSmoothOn ℓ s s₀ fun x => F x + F' x := by
  obtain ⟨J, p, G, hG, he⟩ := hF
  obtain ⟨K, p', G', hG', he'⟩ := hF'
  refine ⟨J + K, Fin.addCases p p', Fin.addCases G G', fun j => ?_, fun x hx => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [hG, hG']
  · simp [Fin.sum_univ_add, he x hx, he' x hx]

/-- Finite sums. -/
theorem IsLogSmoothOn.finsetSum {α : Type*} (t : Finset α) {F : α → X → W}
    (hF : ∀ i ∈ t, IsLogSmoothOn ℓ s s₀ (F i)) :
    IsLogSmoothOn ℓ s s₀ fun x => ∑ i ∈ t, F i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isLogSmoothOn_of_contDiffOn (contDiffOn_const (c := (0 : W)))
  | insert a t ha ih =>
    simpa [Finset.sum_insert ha] using (hF a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-- A continuous bilinear map of functions smooth up to logarithms, as wedges are. -/
theorem IsLogSmoothOn.bilinear (B : W →L[ℝ] W' →L[ℝ] W'') {F : X → W} {F' : X → W'}
    (hF : IsLogSmoothOn ℓ s s₀ F) (hF' : IsLogSmoothOn ℓ s s₀ F') :
    IsLogSmoothOn ℓ s s₀ fun x => B (F x) (F' x) := by
  obtain ⟨J, p, G, hG, he⟩ := hF
  obtain ⟨K, p', G', hG', he'⟩ := hF'
  let e := (finProdFinEquiv (m := J) (n := K)).symm
  refine ⟨J * K, fun i a => p (e i).1 a + p' (e i).2 a, fun i x => B (G (e i).1 x) (G' (e i).2 x),
    fun i => (B.contDiff.comp_contDiffOn (hG _)).clm_apply (hG' _), fun x hx => ?_⟩
  dsimp only
  rw [he x hx, he' x hx]
  simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp [e, pow_add, Finset.prod_mul_distrib, smul_smul, mul_comm]

/-- Multiples by scalar functions smooth up to logarithms. -/
theorem IsLogSmoothOn.smul {f : X → ℝ} {F : X → W} (hf : IsLogSmoothOn ℓ s s₀ f)
    (hF : IsLogSmoothOn ℓ s s₀ F) : IsLogSmoothOn ℓ s s₀ fun x => f x • F x :=
  hf.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hF

/-- Powers. -/
theorem IsLogSmoothOn.pow {f : X → ℝ} (hf : IsLogSmoothOn ℓ s s₀ f) (k : ℕ) :
    IsLogSmoothOn ℓ s s₀ fun x => f x ^ k := by
  induction k with
  | zero => simpa using isLogSmoothOn_of_contDiffOn (contDiffOn_const (c := (1 : ℝ)))
  | succ k ih => simpa [pow_succ, smul_eq_mul] using ih.smul hf

/-- Finite products. -/
theorem IsLogSmoothOn.finsetProd {α : Type*} (t : Finset α) {f : α → X → ℝ}
    (hf : ∀ i ∈ t, IsLogSmoothOn ℓ s s₀ (f i)) :
    IsLogSmoothOn ℓ s s₀ fun x => ∏ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isLogSmoothOn_of_contDiffOn (contDiffOn_const (c := (1 : ℝ)))
  | insert a t ha ih =>
    simpa [Finset.prod_insert ha, smul_eq_mul] using (hf a (Finset.mem_insert_self a t)).smul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Each of the functions `ℓ`. -/
theorem isLogSmoothOn_apply (a : κ) : IsLogSmoothOn ℓ s s₀ (ℓ a) := by
  classical
  refine ⟨1, fun _ => Pi.single a 1, fun _ _ => 1, fun _ => contDiffOn_const, fun x _ => ?_⟩
  simp only [Fin.sum_univ_one, smul_eq_mul, mul_one]
  rw [Finset.prod_eq_single a (fun b _ hb => by simp [Pi.single_eq_of_ne hb])
    (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same, pow_one]

/-- A sum of some of the functions `ℓ` and a smooth function, as the logarithm of a scale is. -/
theorem isLogSmoothOn_sum_add (t : Finset κ) {g : X → ℝ} (hg : ContDiffOn ℝ ∞ g s) :
    IsLogSmoothOn ℓ s s₀ fun x => ∑ a ∈ t, ℓ a x + g x :=
  (IsLogSmoothOn.finsetSum t fun a _ => isLogSmoothOn_apply a).add (isLogSmoothOn_of_contDiffOn hg)

/-- **Change of parameters.** If the functions `ℓ` pulled back along a smooth `φ` are smooth up to
the functions `ℓ'`, so is the pull-back of a function smooth up to `ℓ`. -/
theorem IsLogSmoothOn.comp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {κ' : Type*} [Fintype κ'] {ℓ' : κ' → Y → ℝ} {t t₀ : Set Y} {φ : Y → X} {F : X → W}
    (hF : IsLogSmoothOn ℓ s s₀ F) (hφ : ContDiffOn ℝ ∞ φ t) (ht : MapsTo φ t s)
    (ht₀ : MapsTo φ t₀ s₀) (hℓ : ∀ a, IsLogSmoothOn ℓ' t t₀ fun y => ℓ a (φ y)) :
    IsLogSmoothOn ℓ' t t₀ fun y => F (φ y) := by
  obtain ⟨J, p, G, hG, he⟩ := hF
  exact (IsLogSmoothOn.finsetSum Finset.univ fun j _ =>
    (IsLogSmoothOn.finsetProd Finset.univ fun a _ => (hℓ a).pow (p j a)).smul
      (isLogSmoothOn_of_contDiffOn ((hG j).comp hφ ht))).congr fun y hy => he _ (ht₀ hy)

/-- **Monomials in the scales of clusters** are smooth up to logarithms when the logarithm of each
scale is. -/
theorem isLogSmoothOn_logarithmicMonomial {D m : ℕ} {x : X → Fin m → EuclideanSpace ℝ (Fin D)}
    (h : ∀ S : Finset (Fin m), 2 ≤ S.card →
      IsLogSmoothOn ℓ s s₀ fun c => Real.log (clusterScale (x c) S))
    (p : Finset (Fin m) → ℕ) : IsLogSmoothOn ℓ s s₀ fun c => logarithmicMonomial (x c) p :=
  IsLogSmoothOn.finsetProd _ fun S hS => (h S (Finset.mem_filter.1 hS).2).pow (p S)

end QuantisationTheory.BVBFV

end
