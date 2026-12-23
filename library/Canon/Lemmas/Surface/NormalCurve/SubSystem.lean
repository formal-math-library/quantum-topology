/-
Curve systems: part of a curve system, and the curve systems of an open subset of a surface.
-/
import Canon.Lemmas.Surface.NormalCurve
import Canon.Lemmas.Skein.BandFamilyOpens

/-!
# Parts of curve systems, and curve systems of open subsets

Two operations on the curve systems of a surface (`Surface.IsCurveSystem`), used to compare the
multicurves of a punctured surface with those of the surface with the punctures filled in.

## Main results

* `Surface.exists_injective_range_eq`: the indices `i : Fin n` with a given property are
  enumerated by an injective map from some `Fin m`.
* `Surface.IsCurveSystem.comp_injective`,
  `Surface.IdealTriangulation.IsNormalSystem.comp_injective`: some of the curves of a (normal)
  curve system form a (normal) curve system.
* `Surface.IsCurveSystem.coe_opens`, `Surface.IsCurveSystem.of_coe_opens`: closed curves of an
  open subset of a surface form a curve system of it exactly when they form one of the surface.
* `Surface.image_val_iUnion_range`: the subset they sweep out.
-/

open scoped Manifold ContDiff
open TopologicalSpace Set

namespace Surface

/-- The indices `i : Fin n` with a given property are enumerated by an injective map from some
`Fin m`. -/
theorem exists_injective_range_eq {n : ℕ} (p : Fin n → Prop) :
    ∃ (m : ℕ) (ι : Fin m → Fin n), Function.Injective ι ∧ range ι = {i | p i} := by
  classical
  let J : Finset (Fin n) := Finset.univ.filter p
  refine ⟨J.card, fun j => (J.equivFin.symm j : Fin n),
    fun a b h => J.equivFin.symm.injective (Subtype.ext h), ?_⟩
  ext i
  constructor
  · rintro ⟨j, rfl⟩
    exact (Finset.mem_filter.1 (J.equivFin.symm j).2).2
  · intro hi
    exact ⟨J.equivFin ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩, by simp⟩

/-- The image in a space of the union of the curves `γ i` with values in a subset is the union
of the curves seen in the space. -/
theorem image_val_iUnion_range {S : Type*} {U : Set S} {n : ℕ} (γ : Fin n → ℝ → U) :
    (Subtype.val '' ⋃ i, range (γ i) : Set S) = ⋃ i, range fun t => (γ i t : S) := by
  rw [image_iUnion]
  exact iUnion_congr fun i => (range_comp _ _).symm

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {F E : Type*}

/-- Some of the curves of a curve system form a curve system. -/
theorem IsCurveSystem.comp_injective {n m : ℕ} {γ : Fin n → ℝ → S} (hγ : IsCurveSystem γ)
    {ι : Fin m → Fin n} (hι : Function.Injective ι) : IsCurveSystem fun j => γ (ι j) :=
  ⟨fun j => hγ.contMDiff (ι j), fun j => hγ.periodic (ι j), fun j => hγ.mfderiv_ne_zero (ι j),
    fun i j t t' h => ⟨hι (hγ.eq_imp (ι i) (ι j) t t' h).1, (hγ.eq_imp (ι i) (ι j) t t' h).2⟩,
    fun j => hγ.isInteriorPoint (ι j)⟩

/-- Some of the curves of a normal curve system of an ideal triangulation form a normal curve
system. -/
theorem IdealTriangulation.IsNormalSystem.comp_injective {lam : IdealTriangulation S F E}
    {n m : ℕ} {γ : Fin n → ℝ → S} (hγ : lam.IsNormalSystem γ) {ι : Fin m → Fin n}
    (hι : Function.Injective ι) : lam.IsNormalSystem fun j => γ (ι j) :=
  ⟨hγ.toIsCurveSystem.comp_injective hι, fun j => hγ.exists_mem_edgeSet (ι j),
    fun j => hγ.isEdgeTransverse (ι j), fun j => hγ.hasNoReturn (ι j)⟩

/-- The curves of a curve system of an open subset of a surface form a curve system of the
surface. -/
theorem IsCurveSystem.coe_opens {U : Opens S} {n : ℕ} {γ : Fin n → ℝ → U}
    (hγ : IsCurveSystem γ) : IsCurveSystem fun i t => (γ i t : S) := by
  refine ⟨fun i => contMDiff_subtype_val.comp (hγ.contMDiff i),
    fun i t => congrArg Subtype.val (hγ.periodic i t), fun i t => ?_,
    fun i j t t' h => hγ.eq_imp i j t t' (Subtype.ext h),
    fun i t => (Skein.isInteriorPoint_opens_iff _).1 (hγ.isInteriorPoint i t)⟩
  have h1 : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : U → S) (γ i t) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ i) t :=
    (hγ.contMDiff i).mdifferentiableAt (by simp)
  have h3 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => (γ i t : S)) t =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : U → S) (γ i t)).comp
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ i) t) := mfderiv_comp t h1 h2
  rw [h3, Manifold.mfderiv_opens_subtype_val]
  exact hγ.mfderiv_ne_zero i t

/-- Closed curves in an open subset of a surface which form a curve system of the surface form
a curve system of the open subset. -/
theorem IsCurveSystem.of_coe_opens {U : Opens S} {n : ℕ} {γ : Fin n → ℝ → U}
    (hγ : IsCurveSystem fun i t => (γ i t : S)) : IsCurveSystem γ := by
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ i) := fun i =>
    (ContMDiff.subtypeVal_comp_iff U (γ i)).1 (hγ.contMDiff i)
  refine ⟨hsm, fun i t => Subtype.ext (hγ.periodic i t), fun i t h0 => ?_,
    fun i j t t' h => hγ.eq_imp i j t t' (congrArg Subtype.val h),
    fun i t => (Skein.isInteriorPoint_opens_iff _).2 (hγ.isInteriorPoint i t)⟩
  have h1 : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : U → S) (γ i t) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ i) t := (hsm i).mdifferentiableAt (by simp)
  have h3 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => (γ i t : S)) t =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : U → S) (γ i t)).comp
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ i) t) := mfderiv_comp t h1 h2
  refine hγ.mfderiv_ne_zero i t ?_
  rw [h3, h0, ContinuousLinearMap.comp_zero]

end Surface
