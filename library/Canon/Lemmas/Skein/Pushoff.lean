/-
Parallel copies of disjoint closed curves on an oriented surface.
-/
import Canon.Lemmas.Skein.BandLevels
import Canon.Lemmas.Skein.BandLevelSlide
import Canon.Lemmas.Skein.SurfaceFraming
import Canon.Lemmas.Surface.SmoothMulticurve

/-!
# Parallel copies of disjoint closed curves on an oriented surface

Pairwise disjoint smooth simple closed curves on an oriented surface are the centre lines of a
family of pairwise disjoint embedded annuli, the bands of the family.  Taking `k i` levels of the
`i`-th band gives a disjoint union of closed curves, the parallel copies of the curves with the
multiplicities `k i`.  Its class in the skein algebra of the surface is the monomial in the
classes of the curves with the exponents `k i`, and it is a smooth multicurve when no curve of
the family bounds a disc.

## Main definitions and results

* `Skein.pushoff`: the parallel copies in a family of bands, with given multiplicities.
* `Skein.exists_isBandFamily_bandLevel_eq`: disjoint smooth simple closed curves of an oriented
  surface are the centre lines of a family of bands.
* `Skein.curveClass_iUnion`: the class of a disjoint union of smooth simple closed curves is the
  product of the classes of the curves.
* `Skein.curveClass_pushoff`: the class of the parallel copies is a monomial in the classes of
  the centre lines.
* `Skein.smoothIsotopic_bandLevel_zero`: a level of a band is isotopic to its centre line.
* `Skein.isSmoothMulticurve_pushoff`: the parallel copies of curves which bound no disc form a
  smooth multicurve.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open Surface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The union of the parallel copies in a family of bands of the surface: in the `i`-th band the
`k i` levels `0, 1 / (2 k i), …, (k i - 1) / (2 k i)`. -/
def pushoff {n : ℕ} (b : Fin n → ℝ × ℝ → F) (k : Fin n → ℕ) : Set F :=
  ⋃ a : (Σ i : Fin n, Fin (k i)), bandLevel (b a.1) ((a.2 : ℝ) / (2 * k a.1))

/-- Pairwise disjoint smooth simple closed curves of an oriented surface are the centre lines of
a family of bands of the surface. -/
theorem exists_isBandFamily_bandLevel_eq (o : Manifold.Orientation (𝓡∂ 2) F) {n : ℕ}
    {c : Fin n → Set F} (hc : ∀ i, IsSmoothSimpleClosedCurve (c i))
    (hd : Pairwise (Function.onFun Disjoint c)) :
    ∃ b : Fin n → ℝ × ℝ → F, IsBandFamily (𝓡∂ 2) b ∧ ∀ i, bandLevel (b i) 0 = c i :=
  exists_isBandFamily_range_eq o hc hd

/-- The class of a finite disjoint union of smooth simple closed curves is the ordered product
of the classes of the curves. -/
theorem curveClass_iUnion (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] (A : Rˣ)
    {n : ℕ} {c : Fin n → Set F} (hc : ∀ i, IsSmoothSimpleClosedCurve (c i))
    (hd : Pairwise (Function.onFun Disjoint c)) :
    curveClass o R A (⋃ i, c i) = (List.ofFn fun i => curveClass o R A (c i)).prod := by
  choose γ hγ hper himm hinj hint hrange using hc
  have hc' : c = fun i => range (γ i) := funext fun i => (hrange i).symm
  subst hc'
  refine curveClass_iUnion_range o R A hγ hper (fun i t h0 => ?_) (fun i j t t' e => ?_) hint
  · have h1 : (1 : ℝ) = 0 := @himm i t (1 : ℝ) (0 : ℝ) (by rw [h0]; rfl)
    exact one_ne_zero h1
  · have hij : i = j := by
      by_contra hij
      exact Set.disjoint_left.1 (hd hij) (mem_range_self t) (e ▸ mem_range_self t')
    subst hij
    exact ⟨rfl, hinj i t t' e⟩

/-- The levels of the parallel copies in a band lie between `0` and `1 / 2`. -/
theorem abs_pushoffLevel_le {k : ℕ} (j : Fin k) : |((j : ℕ) : ℝ) / (2 * (k : ℝ))| ≤ 1 / 2 := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 j.pos
  have hj : ((j : ℕ) : ℝ) ≤ k := Nat.cast_le.2 j.isLt.le
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  linarith

/-- The parallel copies in a band are at different levels. -/
theorem pushoffLevel_injective (k : ℕ) :
    Function.Injective fun j : Fin k => ((j : ℕ) : ℝ) / (2 * (k : ℝ)) := by
  intro j j' h
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 j.pos
  have h2 : (2 * (k : ℝ)) ≠ 0 := by positivity
  exact Fin.ext (Nat.cast_injective ((div_left_inj' h2).1 h))

/-- The class of the parallel copies in a family of bands is the monomial in the classes of the
centre lines of the bands, with the numbers of copies as exponents. -/
theorem curveClass_pushoff (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] (A : Rˣ)
    {n : ℕ} {b : Fin n → ℝ × ℝ → F} (hb : IsBandFamily (𝓡∂ 2) b) (k : Fin n → ℕ) :
    curveClass o R A (pushoff b k) =
      (List.ofFn fun i => curveClass o R A (bandLevel (b i) 0) ^ k i).prod := by
  have key := curveClass_iUnion_level o R A hb k (fun i j => (j : ℝ) / (2 * k i))
    (fun i j => (abs_pushoffLevel_le j).trans (by norm_num))
    (fun i j j' e => pushoffLevel_injective (k i) e)
  have hset : pushoff b k =
      ⋃ i, ⋃ j : Fin (k i), range fun s : ℝ => b i (s, (j : ℝ) / (2 * k i)) := by
    unfold pushoff bandLevel
    exact Set.iUnion_sigma _
  rw [hset, key]
  rfl

/-- A level of a band of the surface, at height at most `1 / 2` in absolute value, is smoothly
isotopic to the centre line of the band. -/
theorem smoothIsotopic_bandLevel_zero {n : ℕ} {b : Fin n → ℝ × ℝ → F}
    (hb : IsBandFamily (𝓡∂ 2) b) (i : Fin n) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    SmoothIsotopic (bandLevel (b i) t) (bandLevel (b i) 0) := by
  obtain ⟨Φ, h1, h0, hΦ⟩ := exists_isotopy_bandLevel hb (fun _ => t) fun _ => ht
  refine ⟨Φ, h1, h0, ?_⟩
  unfold bandLevel
  rw [← range_comp]
  exact congrArg range (funext fun s => hΦ i s)

/-- The parallel copies of curves which bound no smooth disc form a smooth multicurve. -/
theorem isSmoothMulticurve_pushoff {n : ℕ} {b : Fin n → ℝ × ℝ → F} (hb : IsBandFamily (𝓡∂ 2) b)
    (hdisc : ∀ i, ¬ BoundsSmoothDisk (bandLevel (b i) 0)) (k : Fin n → ℕ) :
    IsSmoothMulticurve (pushoff b k) := by
  let e : (Σ i : Fin n, Fin (k i)) ≃ Fin (Fintype.card (Σ i : Fin n, Fin (k i))) :=
    Fintype.equivFin _
  have hle : ∀ a : (Σ i : Fin n, Fin (k i)), |(a.2 : ℝ) / (2 * k a.1)| ≤ 1 / 2 := fun a =>
    abs_pushoffLevel_le a.2
  have hle1 : ∀ a : (Σ i : Fin n, Fin (k i)), |(a.2 : ℝ) / (2 * k a.1)| ≤ 1 := fun a =>
    (hle a).trans (by norm_num)
  refine ⟨_, fun j => bandLevel (b (e.symm j).1) (((e.symm j).2 : ℝ) / (2 * k (e.symm j).1)),
    fun j => ⟨isSmoothSimpleClosedCurve_bandLevel hb _ (hle1 _), fun h => hdisc (e.symm j).1
      ((smoothIsotopic_bandLevel_zero hb _ (hle _)).boundsSmoothDisk h)⟩, fun j j' hjj' => ?_, ?_⟩
  · have hne : e.symm j ≠ e.symm j' := fun h => hjj' (e.symm.injective h)
    show Disjoint (bandLevel (b (e.symm j).1) (((e.symm j).2 : ℝ) / (2 * k (e.symm j).1)))
      (bandLevel (b (e.symm j').1) (((e.symm j').2 : ℝ) / (2 * k (e.symm j').1)))
    generalize e.symm j = a at hne ⊢
    generalize e.symm j' = a' at hne ⊢
    obtain ⟨i, m⟩ := a
    obtain ⟨i', m'⟩ := a'
    refine disjoint_bandLevel hb (hle1 ⟨i, m⟩) (hle1 ⟨i', m'⟩) ?_
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨h1, h2⟩ := hcon
    subst h1
    exact hne (congrArg (Sigma.mk i) (pushoffLevel_injective (k i) h2))
  · unfold pushoff
    exact (e.symm.surjective.iUnion_comp fun a : (Σ i : Fin n, Fin (k i)) =>
      bandLevel (b a.1) ((a.2 : ℝ) / (2 * k a.1))).symm

end Skein
