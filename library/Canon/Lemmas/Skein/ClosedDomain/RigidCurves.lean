/-
Freely homotopic curve systems have the same class when homotopy determines them up to isotopy.
-/
import Canon.Lemmas.Skein.ClosedDomain.DiscComponents
import Canon.Lemmas.Surface.CurveSystemDisc
import Canon.Lemmas.Surface.NormalCurve.Reverse
import Canon.Lemmas.Surface.NormalCurve.SubSystem

/-!
# Curves determined by their free homotopy classes

On an oriented surface the free homotopy classes of the curves determine a curve system up to
isotopy, if no curve is null-homotopic (`Surface.HomotopyDeterminesCurves`).  Granted this, the
class in the skein algebra of a finite disjoint union of smooth simple closed curves only depends
on the free homotopy classes of the curves, for every ring and every parameter `A`: the curves
which bound discs are the null-homotopic ones, and each of them contributes the factor
`-A² - A⁻²` (`Skein.curveClass_iUnion_eq_pow_smul`).

## Main definitions and results

* `Surface.HomotopyDeterminesCurves`.
* `Surface.HomotopyDeterminesCurves.curveClass_eq`: curve systems which are freely homotopic curve
  by curve have the same class.
* `Surface.HomotopyDeterminesCurves.curveClass_eq_of_equiv`: the same when the curves correspond
  by a bijection and may be run backwards.
-/

open scoped Manifold ContDiff
open TopologicalSpace Set Skein

noncomputable section

namespace Surface

/-- The free homotopy classes of the curves determine the curve systems of the surface `S` up to
isotopy: no curve of a smooth multicurve is null-homotopic, and two curve systems without
null-homotopic curves which are freely homotopic curve by curve sweep out isotopic subsets. -/
structure HomotopyDeterminesCurves (S : Type*) [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] : Prop where
  /-- The curves of a smooth multicurve are not null-homotopic. -/
  not_nullHomotopic : ∀ {n : ℕ} {γ : Fin n → ℝ → S}, IsCurveSystem γ →
    IsSmoothMulticurve (⋃ i, range (γ i)) → ∀ i x, ¬ LoopHomotopic (γ i) fun _ => x
  /-- Homotopic curve systems without null-homotopic curves are isotopic. -/
  smoothIsotopic : ∀ {n : ℕ} {γ γ' : Fin n → ℝ → S}, IsCurveSystem γ → IsCurveSystem γ' →
    (∀ i x, ¬ LoopHomotopic (γ i) fun _ => x) → (∀ i, LoopHomotopic (γ i) (γ' i)) →
      SmoothIsotopic (⋃ i, range (γ i)) (⋃ i, range (γ' i))

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]

/-- A curve of a curve system bounds a smooth disc exactly when it is freely homotopic to a
constant curve. -/
theorem HomotopyDeterminesCurves.boundsSmoothDisk_range_iff (hS : HomotopyDeterminesCurves S)
    {n : ℕ} {γ : Fin n → ℝ → S} (hγ : IsCurveSystem γ) (i : Fin n) :
    BoundsSmoothDisk (range (γ i)) ↔ ∃ x, LoopHomotopic (γ i) fun _ => x := by
  constructor
  · intro h
    exact h.exists_loopHomotopic_const (hγ.contMDiff i).continuous (hγ.periodic i)
      fun t => mem_range_self t
  · rintro ⟨x, hx⟩
    by_contra hb
    have hsys : IsCurveSystem fun _ : Fin 1 => γ i :=
      hγ.comp_injective (ι := fun _ : Fin 1 => i) fun a b _ => Subsingleton.elim a b
    have hmc : IsSmoothMulticurve (⋃ _ : Fin 1, range (γ i)) :=
      ⟨1, fun _ => range (γ i), fun _ => ⟨hγ.isSmoothSimpleClosedCurve i, hb⟩,
        fun a b hab => absurd (Subsingleton.elim a b) hab, rfl⟩
    exact hS.not_nullHomotopic hsys hmc 0 x hx

/-- **Freely homotopic curve systems have the same class.**  Two curve systems of an oriented
surface, with the same number of curves, which are freely homotopic curve by curve sweep out
subsets with the same class in the skein algebra, for every parameter: the curves which bound
discs correspond and each contributes the factor `-A² - A⁻²`, and the other curves form
isotopic multicurves. -/
theorem HomotopyDeterminesCurves.curveClass_eq (hS : HomotopyDeterminesCurves S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R] (A : Rˣ) {n : ℕ}
    {γ γ' : Fin n → ℝ → S} (hγ : IsCurveSystem γ) (hγ' : IsCurveSystem γ')
    (hH : ∀ i, LoopHomotopic (γ i) (γ' i)) :
    curveClass o R A (⋃ i, range (γ i)) = curveClass o R A (⋃ i, range (γ' i)) := by
  have hT : ∀ i, BoundsSmoothDisk (range (γ i)) ↔ BoundsSmoothDisk (range (γ' i)) := fun i => by
    rw [hS.boundsSmoothDisk_range_iff hγ, hS.boundsSmoothDisk_range_iff hγ']
    exact ⟨fun ⟨x, hx⟩ => ⟨x, (hH i).symm.trans hx⟩, fun ⟨x, hx⟩ => ⟨x, (hH i).trans hx⟩⟩
  obtain ⟨m, ι, hι, hιr⟩ := exists_injective_range_eq fun i => ¬ BoundsSmoothDisk (range (γ i))
  have hιn : ∀ j, ¬ BoundsSmoothDisk (range (γ (ι j))) := fun j => by
    have : ι j ∈ {i | ¬ BoundsSmoothDisk (range (γ i))} := hιr ▸ mem_range_self j
    exact this
  have e1 : (⋃ i ∈ {i | ¬ BoundsSmoothDisk (range (γ i))}, range (γ i)) =
      ⋃ j, range (γ (ι j)) := by
    rw [← hιr, biUnion_range]
  have e2 : (⋃ i ∈ {i | ¬ BoundsSmoothDisk (range (γ' i))}, range (γ' i)) =
      ⋃ j, range (γ' (ι j)) := by
    have : {i | ¬ BoundsSmoothDisk (range (γ' i))} = range ι := by
      rw [hιr]
      exact Set.ext fun i => not_congr (hT i).symm
    rw [this, biUnion_range]
  have e3 : {i | BoundsSmoothDisk (range (γ' i))} = {i | BoundsSmoothDisk (range (γ i))} :=
    Set.ext fun i => (hT i).symm
  rw [curveClass_iUnion_eq_pow_smul o R A (c := fun i => range (γ i))
      hγ.isSmoothSimpleClosedCurve hγ.pairwise_disjoint_range,
    curveClass_iUnion_eq_pow_smul o R A (c := fun i => range (γ' i))
      hγ'.isSmoothSimpleClosedCurve hγ'.pairwise_disjoint_range, e1, e2, e3]
  congr 1
  have hsys := hγ.comp_injective hι
  exact curveClass_eq_of_smoothIsotopic o R A (c := fun j => range (γ (ι j)))
    hsys.isSmoothSimpleClosedCurve hsys.pairwise_disjoint_range
    (hS.smoothIsotopic hsys (hγ'.comp_injective hι)
      (fun j x hx => hιn j ((hS.boundsSmoothDisk_range_iff hγ (ι j)).2 ⟨x, hx⟩))
      fun j => hH (ι j))

/-- Two curve systems of an oriented surface whose curves correspond bijectively, each curve of
the first being freely homotopic to its partner run forwards or backwards, sweep out subsets
with the same class in the skein algebra. -/
theorem HomotopyDeterminesCurves.curveClass_eq_of_equiv (hS : HomotopyDeterminesCurves S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R] (A : Rˣ) {n n' : ℕ}
    {γ : Fin n → ℝ → S} {γ' : Fin n' → ℝ → S} (hγ : IsCurveSystem γ) (hγ' : IsCurveSystem γ')
    (σ : Fin n ≃ Fin n') {ε : Fin n → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hH : ∀ i, LoopHomotopic (γ i) fun s => γ' (σ i) (ε i * s)) :
    curveClass o R A (⋃ i, range (γ i)) = curveClass o R A (⋃ i, range (γ' i)) := by
  obtain ⟨hsys, hU⟩ := hγ'.comp_equiv_mul σ hε
  rw [← hU]
  exact hS.curveClass_eq o R A hγ hsys hH

end Surface
