import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.BraidValue
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Horizontal
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.NilpotentExp
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.Series
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.MergeFamily

/-!
# Operators that realise series of chord diagrams

An element of an algebra realises a series of chord diagrams up to the order `m` at a family of
elements for the pairs of strands when a combination of words in the pairs has that value at the
family and agrees with the series up to that order. This passes to products, to families merged
along clusters of strands and to embedded strands; exponentials and the KZ associator of a family
realise the exponentials of chords and the KZ associator.

## Main definitions

* `Canon.FiniteType.ChordSeries.Realizes`: the relation.

## Main results

* `Canon.FiniteType.ChordSeries.Realizes.onClusters`: merging along clusters.
* `Canon.FiniteType.ChordSeries.Realizes.expHalfChord`: exponentials.
* `Canon.FiniteType.ChordSeries.Realizes.kzAssociator_clusters`: the associator on three clusters.
-/

noncomputable section

open Finset

namespace Canon.FiniteType.ChordSeries

open GradedCompletion (degreeGE mem_degreeGE mul_mem_degreeGE)
open IsInfinitesimalBraidFamily (merge merge_of_ne merge_mem)
open NilpotentODE (IsNilpotentSpace phi)

variable {N M k m : ℕ} {B : Type*} [Ring B] [Algebra ℂ B]

/-- An ordered pair of different strands. -/
abbrev StrandPair (N : ℕ) : Type := {p : Fin N × Fin N // p.1 ≠ p.2}

/-- A combination of words of pairs of strands as a series of chord diagrams. -/
def chordLift : FreeAlgebra ℂ (StrandPair N) →ₐ[ℂ] ChordSeries ℂ N :=
  FreeAlgebra.lift ℂ fun p => singleChord p.1.1 p.1.2

/-- The value of a combination of words at a family. -/
def familyLift (T : Fin N → Fin N → B) : FreeAlgebra ℂ (StrandPair N) →ₐ[ℂ] B :=
  FreeAlgebra.lift ℂ fun p => T p.1.1 p.1.2

/-- `Y` is the value at `T` of a combination of words that agrees with `y` up to the order `m`. -/
def Realizes (m : ℕ) (T : Fin N → Fin N → B) (Y : B) (y : ChordSeries ℂ N) : Prop :=
  ∃ h, familyLift T h = Y ∧ y - chordLift h ∈ degreeGE (m + 1)

/-- Everything has degree at least zero. -/
theorem mem_degreeGE_zero (x : ChordSeries ℂ N) : x ∈ degreeGE 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

/-- A map that acts on each order keeps the lowest order. -/
theorem map_mem_degreeGE {F : ChordSeries ℂ N →ₐ[ℂ] ChordSeries ℂ M}
    (φ : ∀ n, FramedChordSpace ℂ (Skeleton.strands N) n →ₗ[ℂ]
      FramedChordSpace ℂ (Skeleton.strands M) n)
    (hF : ∀ x n, component ℂ M n (F x) = φ n (component ℂ N n x)) {x : ChordSeries ℂ N}
    (hx : x ∈ degreeGE k) : F x ∈ degreeGE k := fun n hn => by
  have h : component ℂ N n x = 0 := by
    rw [component, LinearMap.comp_apply, hx n hn, map_zero]
  rw [← lof_component, hF, h, map_zero, map_zero]

/-- Strands placed along an embedding carry a chord to the chord of the images. -/
theorem extendStrands_singleChord_eq (ι : Fin N ↪ Fin M) (i j : Fin N) :
    extendStrands ι (singleChord (R := ℂ) i j) = singleChord (ι i) (ι j) := by
  refine GradedCompletion.ext fun n => ?_
  rcases eq_or_ne n 1 with rfl | h
  · exact extendStrands_singleChord ι i j
  · rw [← lof_component, ← lof_component, component_extendStrands,
      component_singleChord_of_ne _ _ h, component_singleChord_of_ne _ _ h, map_zero]

/-- A chord placed on clusters is the sum of the chords between the clusters. -/
theorem onClusters_singleChord (f : Fin N → Fin (k + 1)) {i j : Fin k} (h : i ≠ j) :
    onClusters f (singleChord (R := ℂ) i j) =
      ∑ a with f a = i.castSucc, ∑ b with f b = j.castSucc, singleChord a b := by
  rw [onClusters, AlgHom.comp_apply, extendStrands_singleChord_eq]
  refine GradedCompletion.ext fun n => ?_
  rcases eq_or_ne n 1 with rfl | hn
  · rw [pullStrands_singleChord f (by simpa using h)]
    simp only [map_sum]
    rfl
  · rw [map_sum, ← lof_component, component_pullStrands, component_singleChord_of_ne _ _ hn,
      map_zero, map_zero]
    refine (Finset.sum_eq_zero fun a _ => ?_).symm
    rw [map_sum]
    exact Finset.sum_eq_zero fun b _ => by
      rw [← lof_component, component_singleChord_of_ne _ _ hn, map_zero]

/-- A substituted series agrees with the words up to an order. -/
theorem subst_sub_sum_mem_degreeGE {X : Type*} [Fintype X] (v : X → ChordSeries ℂ N)
    (hv : ∀ i, GradedCompletion.component 0 (v i) = 0) (s : FreeSeries ℂ X) (K : ℕ) :
    FreeSeries.subst v hv s - ∑ j ∈ range K, ∑ g : Fin j → X,
      FreeSeries.coeff (List.ofFn g) s • (List.ofFn fun i => v (g i)).prod ∈ degreeGE K := by
  have hterm : ∀ j, FreeAlgebra.lift ℂ v (GradedCompletion.component j s) =
      ∑ g : Fin j → X, FreeSeries.coeff (List.ofFn g) s •
        (List.ofFn fun i => v (g i)).prod := fun j => by
    rw [FreeSeries.component_eq_sum, map_sum]
    refine sum_congr rfl fun g _ => ?_
    simp [FreeSeries.wordProd, map_list_prod, List.map_ofFn, Function.comp_def]
  have hdeg : ∀ j, ∀ g : Fin j → X, (List.ofFn fun i => v (g i)).prod ∈ degreeGE j := by
    intro j
    induction j with
    | zero => exact fun g => mem_degreeGE_zero _
    | succ j ih =>
      intro g
      rw [List.ofFn_succ, List.prod_cons]
      simpa [add_comm] using mul_mem_degreeGE (GradedCompletion.mem_degreeGE_one.2 (hv (g 0)))
        (ih fun i => g i.succ)
  intro n hn
  rw [map_sub, sub_eq_zero, FreeSeries.subst, GradedCompletion.component_extend, map_sum]
  simp only [hterm]
  refine sum_subset (range_subset_range.2 (show n + 1 ≤ K by omega)) fun j _ hj => ?_
  simp only [mem_range, not_lt] at hj
  rw [map_sum]
  refine sum_eq_zero fun g _ => ?_
  rw [map_smul, hdeg j g n (by omega), smul_zero]

/-- An exponential agrees with its partial sum up to an order. -/
theorem exp_sub_sum_mem_degreeGE (r : ℂ) (x : ChordSeries ℂ N)
    (h0 : GradedCompletion.component 0 (r • x) = 0) (m : ℕ) :
    GradedCompletion.exp (r • x) h0 -
      ∑ j ∈ range (m + 1), ((j.factorial : ℂ)⁻¹ * r ^ j) • x ^ j ∈ degreeGE (m + 1) :=
          fun n hn => by
  rw [map_sub, sub_eq_zero, GradedCompletion.exp, GradedCompletion.component_evalSeries, map_sum,
    sum_subset (range_subset_range.2 (show n + 1 ≤ m + 1 by omega)) fun j _ hj => by
      simp only [mem_range, not_lt] at hj
      rw [GradedCompletion.pow_mem_degreeGE h0 j n (by omega), smul_zero]]
  refine sum_congr rfl fun j _ => ?_
  rw [PowerSeries.coeff_exp, smul_pow, map_smul, map_smul, smul_smul]
  simp [one_div]

namespace Realizes

variable {T : Fin N → Fin N → B} {Y Y' : B} {y y' : ChordSeries ℂ N}

/-- One realises one. -/
theorem one : Realizes m T 1 1 := ⟨1, map_one _, by simp⟩

/-- Sums. -/
theorem add (h : Realizes m T Y y) (h' : Realizes m T Y' y') :
    Realizes m T (Y + Y') (y + y') := by
  obtain ⟨u, rfl, hu⟩ := h
  obtain ⟨u', rfl, hu'⟩ := h'
  refine ⟨u + u', map_add _ _ _, ?_⟩
  rw [map_add, add_sub_add_comm]
  exact Submodule.add_mem _ hu hu'

/-- Multiples. -/
theorem smul (c : ℂ) (h : Realizes m T Y y) : Realizes m T (c • Y) (c • y) := by
  obtain ⟨u, rfl, hu⟩ := h
  exact ⟨c • u, map_smul _ _ _, by rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ c hu⟩

/-- Products. -/
theorem mul (h : Realizes m T Y y) (h' : Realizes m T Y' y') :
    Realizes m T (Y * Y') (y * y') := by
  obtain ⟨u, rfl, hu⟩ := h
  obtain ⟨u', rfl, hu'⟩ := h'
  refine ⟨u * u', map_mul _ _ _, ?_⟩
  rw [map_mul, show y * y' - chordLift u * chordLift u' =
    y * (y' - chordLift u') + (y - chordLift u) * chordLift u' by noncomm_ring]
  exact Submodule.add_mem _ (by simpa using mul_mem_degreeGE (mem_degreeGE_zero y) hu')
    (by simpa using mul_mem_degreeGE hu (mem_degreeGE_zero (chordLift u')))

/-- Only the orders up to `m` matter. -/
theorem congr (h : Realizes m T Y y) (he : y' - y ∈ degreeGE (m + 1)) : Realizes m T Y y' := by
  obtain ⟨u, rfl, hu⟩ := h
  exact ⟨u, rfl, by simpa using Submodule.add_mem _ he hu⟩

/-- The element of two strands realises their chord. -/
theorem chord {a b : Fin N} (hab : a ≠ b) : Realizes m T (T a b) (singleChord a b) :=
  ⟨FreeAlgebra.ι ℂ ⟨(a, b), hab⟩, by simp [familyLift], by simp [chordLift]⟩

/-- A series placed on clusters is realised at a family by the value at the family merged along
the clusters. -/
theorem onClusters (f : Fin N → Fin (k + 1)) {y : ChordSeries ℂ k}
    (h : Realizes m (fun i j => merge f T i.castSucc j.castSucc) Y y) :
    Realizes m T Y (ChordSeries.onClusters f y) := by
  classical
  obtain ⟨u, rfl, hu⟩ := h
  set L : Fin N → Fin N → FreeAlgebra ℂ (StrandPair N) := fun a b =>
    if hab : a ≠ b then FreeAlgebra.ι ℂ ⟨(a, b), hab⟩ else 0 with hL
  set φ : FreeAlgebra ℂ (StrandPair k) →ₐ[ℂ] FreeAlgebra ℂ (StrandPair N) :=
    FreeAlgebra.lift ℂ fun p =>
      ∑ a with f a = p.1.1.castSucc, ∑ b with f b = p.1.2.castSucc, L a b with hφ
  have hne : ∀ (p : StrandPair k) {a b : Fin N}, a ∈ univ.filter (f · = p.1.1.castSucc) →
      b ∈ univ.filter (f · = p.1.2.castSucc) → a ≠ b := by
    intro p a b ha hb e
    simp only [mem_filter, mem_univ, true_and] at ha hb
    exact p.2 (Fin.castSucc_injective _ (by rw [← ha, ← hb, e]))
  refine ⟨φ u, ?_, ?_⟩
  · refine AlgHom.congr_fun (φ₁ := (familyLift T).comp φ)
        (FreeAlgebra.hom_ext (funext fun p => ?_)) u
    simp only [Function.comp_apply, AlgHom.comp_apply, hφ, familyLift, FreeAlgebra.lift_ι_apply,
      merge_of_ne f T ((Fin.castSucc_injective _).ne p.2), map_sum]
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    simp [hL, hne p ha hb]
  · rw [show chordLift (φ u) = ChordSeries.onClusters f (chordLift u) from
      AlgHom.congr_fun (φ₁ := chordLift.comp φ) (φ₂ := (ChordSeries.onClusters f).comp chordLift)
        (FreeAlgebra.hom_ext (funext fun p => ?_)) u, ← map_sub]
    · exact map_mem_degreeGE
        (fun n => (FramedChordSpace.pullStrands f).comp
            (FramedChordSpace.extendStrands Fin.castSuccEmb))
        (fun x n => by
          rw [ChordSeries.onClusters, AlgHom.comp_apply, component_pullStrands,
            component_extendStrands, LinearMap.comp_apply]) hu
    · simp only [Function.comp_apply, AlgHom.comp_apply, hφ, chordLift, FreeAlgebra.lift_ι_apply,
        map_sum, onClusters_singleChord f p.2]
      refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
      simp [hL, hne p ha hb]

/-- A series on some of the strands is realised by the value at the family of those strands. -/
theorem extendStrands (ι : Fin M ↪ Fin N) {y : ChordSeries ℂ M}
    (h : Realizes m (fun a b => T (ι a) (ι b)) Y y) :
    Realizes m T Y (ChordSeries.extendStrands ι y) := by
  obtain ⟨u, rfl, hu⟩ := h
  set φ : FreeAlgebra ℂ (StrandPair M) →ₐ[ℂ] FreeAlgebra ℂ (StrandPair N) :=
    FreeAlgebra.lift ℂ fun p => FreeAlgebra.ι ℂ ⟨(ι p.1.1, ι p.1.2), ι.injective.ne p.2⟩ with hφ
  refine ⟨φ u, AlgHom.congr_fun (φ₁ := (familyLift T).comp φ)
    (FreeAlgebra.hom_ext (funext fun p => ?_)) u, ?_⟩
  · simp [hφ, familyLift]
  · rw [show chordLift (φ u) = ChordSeries.extendStrands ι (chordLift u) from
      AlgHom.congr_fun (φ₁ := chordLift.comp φ) (φ₂ := (ChordSeries.extendStrands ι).comp chordLift)
        (FreeAlgebra.hom_ext (funext fun p => ?_)) u, ← map_sub]
    · exact map_mem_degreeGE (fun n => FramedChordSpace.extendStrands ι)
        (fun x n => component_extendStrands ι x n) hu
    · simp [hφ, chordLift, extendStrands_singleChord_eq]

end Realizes

section Analytic

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
  {I : Submodule ℂ 𝔸} {T : Fin N → Fin N → 𝔸}

namespace Realizes

/-- Exponentials of multiples. -/
theorem evalExp (hN : IsNilpotentSpace I (m + 1)) {X : 𝔸} {x : ChordSeries ℂ N} (hX : X ∈ I)
    (h : Realizes m T X x) (c : ℂ) (hx : GradedCompletion.component 0 (c • x) = 0) :
    Realizes m T (NormedSpace.exp (c • X)) (GradedCompletion.exp (c • x) hx) := by
  have hp : ∀ j, Realizes m T (X ^ j) (x ^ j) := fun j => by
    induction j with
    | zero => simpa using one
    | succ j ih => rw [pow_succ, pow_succ]; exact ih.mul h
  have hs : Realizes m T (NormedSpace.exp (c • X))
      (∑ j ∈ range (m + 1 + 1), ((j.factorial : ℂ)⁻¹ * c ^ j) • x ^ j) := by
    rw [hN.exp_smul_eq_sum hX c]
    induction m + 1 + 1 with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ n ih => rw [sum_range_succ, sum_range_succ]; exact ih.add ((hp n).smul _)
  exact hs.congr fun n hn => exp_sub_sum_mem_degreeGE c x hx (m + 1) n (by omega)

/-- Half the element of two strands exponentiates to half a chord. -/
theorem expHalfChord (hN : IsNilpotentSpace I (m + 1)) {a b : Fin N} (hab : a ≠ b)
    (hmem : T a b ∈ I) :
    Realizes m T (NormedSpace.exp ((1 / 2 : ℂ) • T a b)) (ChordSeries.expHalfChord a b) := by
  have e : (algebraMap ℚ ℂ (1 / 2) : ℂ) = 1 / 2 := by simp
  unfold ChordSeries.expHalfChord
  simp only [e]
  exact evalExp hN hmem (chord hab) _ (by simp [component_zero_singleChord])

/-- Minus half the element of two strands exponentiates to minus half a chord. -/
theorem expNegHalfChord (hN : IsNilpotentSpace I (m + 1)) {a b : Fin N} (hab : a ≠ b)
    (hmem : T a b ∈ I) :
    Realizes m T (NormedSpace.exp ((-(1 / 2) : ℂ) • T a b)) (ChordSeries.expNegHalfChord a b) := by
  have e : (algebraMap ℚ ℂ (-(1 / 2)) : ℂ) = -(1 / 2) := by simp
  unfold ChordSeries.expNegHalfChord
  simp only [e]
  exact evalExp hN hmem (chord hab) _ (by simp [component_zero_singleChord])

/-- The associator of the two normalised elements of neighbours realises the KZ associator. -/
theorem kzAssociator {T : Fin 3 → Fin 3 → 𝔸} (hN : IsNilpotentSpace I (m + 1))
    (hA : T 0 1 ∈ I) (hB : T 1 2 ∈ I) :
    Realizes m T (phi ((2 * Real.pi * Complex.I : ℂ)⁻¹ • T 0 1)
      ((2 * Real.pi * Complex.I : ℂ)⁻¹ • T 1 2)) FiniteType.kzAssociator := by
  set c : ℂ := (2 * Real.pi * Complex.I)⁻¹
  set p : Fin 2 → StrandPair 3 := ![⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩]
  set u : FreeAlgebra ℂ (StrandPair 3) := ∑ j ∈ range (m + 1), ∑ g : Fin j → Fin 2,
    FreeSeries.coeff (List.ofFn g) kzSeries • (List.ofFn fun i => FreeAlgebra.ι ℂ (p (g i))).prod
  have hs : ∀ {l : ℕ} (g : Fin l → Fin 2),
      (List.ofFn fun i => ![c • T 0 1, c • T 1 2] (g i)).prod =
        c ^ l • (List.ofFn fun i => T (p (g i)).1.1 (p (g i)).1.2).prod := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      intro g
      rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, ih fun i => g i.succ,
        mul_smul_comm, pow_succ, mul_smul]
      congr 1
      rcases Fin.exists_fin_two.1 ⟨g 0, rfl⟩ with h | h <;> simp [h, p]
  refine ⟨u, ?_, ?_⟩
  · rw [KZ.phi_eq_sum hN (I.smul_mem c hA) (I.smul_mem c hB)]
    simp only [u, map_sum, map_smul, map_list_prod, List.map_ofFn, Function.comp_def, familyLift,
      FreeAlgebra.lift_ι_apply]
    refine sum_congr rfl fun j _ => sum_congr rfl fun g _ => ?_
    rw [hs g, smul_smul, kzSeries, FreeSeries.coeff_ofCoeff, List.length_ofFn, div_eq_mul_inv,
      ← inv_pow]
  · have hu : chordLift u = ∑ j ∈ range (m + 1), ∑ g : Fin j → Fin 2,
        FreeSeries.coeff (List.ofFn g) kzSeries •
          (List.ofFn fun i => ![singleChord 0 1, singleChord 1 2] (g i)).prod := by
      simp only [u, map_sum, map_smul, map_list_prod, List.map_ofFn, Function.comp_def, chordLift,
        FreeAlgebra.lift_ι_apply]
      refine sum_congr rfl fun j _ => sum_congr rfl fun g _ => ?_
      congr 3 with i
      rcases Fin.exists_fin_two.1 ⟨g i, rfl⟩ with h | h <;> simp [h, p]
    rw [hu, FiniteType.kzAssociator]
    exact subst_sub_sum_mem_degreeGE _ _ kzSeries (m + 1)

/-- The associator of the normalised elements between neighbouring ones of three clusters realises
the KZ associator placed on the clusters. -/
theorem kzAssociator_clusters (hN : IsNilpotentSpace I (m + 1)) (hmem : ∀ a b, T a b ∈ I)
    (f : Fin N → Fin 4) :
    Realizes m T (phi ((2 * Real.pi * Complex.I : ℂ)⁻¹ • merge f T 0 1)
      ((2 * Real.pi * Complex.I : ℂ)⁻¹ • merge f T 1 2))
        (ChordSeries.onClusters f FiniteType.kzAssociator) :=
  by
    refine onClusters f ?_
    have h := kzAssociator (T := fun i j : Fin 3 => merge f T i.castSucc j.castSucc) hN
      (merge_mem hmem f _ _) (merge_mem hmem f _ _)
    exact h

end Realizes

end Analytic

end Canon.FiniteType.ChordSeries
