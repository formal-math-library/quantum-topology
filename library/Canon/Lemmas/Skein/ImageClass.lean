/-
The classes of the images of framed links under an orientation-preserving embedding.
-/
import Canon.Lemmas.Skein.Cable
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.ModuleLift

/-!
# Classes of images of framed links

Let `j : M → M'` be a smooth injective orientation-preserving map of oriented manifolds.  The
image `j '' L` of a framed link `L` of `M` is swept out by bands, so it is the underlying set of
a framed link of `M'`.  This file proves that the assignment `L ↦ [j '' L]`, with values in the
skein module of `M'`, is constant on isotopy classes and satisfies the two skein relations.
These are the three facts which make `L ↦ [j '' L]` pass to the skein module of `M`; they are
stated for arbitrary framed links of `M'` with the underlying sets `j '' L`, so that the
definition of the induced homomorphism can use them.

## Main results

* `Skein.FramedLink.exists_bands_image_of_preserves`: the image of a framed link is swept out by
  bands.
* `Skein.FramedLink.coe_ofSet_image`: the underlying set of the image link.
* `Skein.SkeinModule.mk_image_eq_of_isotopic`, `Skein.SkeinModule.mk_image_skeinTriple`,
  `Skein.SkeinModule.mk_image_trivialUnion`: the classes of the images respect isotopy, skein
  triples and unions with a trivial framed knot.
-/

open Set Function
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I ∞ M] [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- The image of a framed link under a smooth injective orientation-preserving map is swept out
by a family of bands. -/
theorem FramedLink.exists_bands_image_of_preserves {j : M → M'} (hj : ContMDiff I I' ∞ j)
    (hinj : Injective j) (ho : o.Preserves o' j) (L : FramedLink I M) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M'), IsBandFamily I' b ∧ j '' (L : Set M) = bandSet b := by
  obtain ⟨n, b, hb, hLb⟩ := L.exists_bands
  have hLb : (L : Set M) = bandSet b := hLb
  exact ⟨n, fun i p => j (b i p), hb.comp_of_preserves hj hinj ho, by rw [bandSet_comp j b, hLb]⟩

/-- The framed link of `M'` built on the image `j '' L` of a framed link under a smooth injective
orientation-preserving map has this image as its underlying set. -/
theorem FramedLink.coe_ofSet_image [T2Space M'] {j : M → M'} (hj : ContMDiff I I' ∞ j)
    (hinj : Injective j)
    (ho : o.Preserves o' j) (L : FramedLink I M) :
    ((FramedLink.ofSet I' (j '' (L : Set M)) : FramedLink I' M') : Set M') =
      j '' (L : Set M) :=
  FramedLink.coe_ofSet (FramedLink.exists_bands_image_of_preserves hj hinj ho L)

namespace SkeinModule

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- A smooth injective orientation-preserving map sends isotopic framed links to framed links
with the same class in the skein module: framed links `K`, `K₁` of `M'` whose underlying sets are
the images of isotopic framed links have the same class. -/
theorem mk_image_eq_of_isotopic [T2Space M'] {j : M → M'} (hj : ContMDiff I I' ∞ j)
    (hinj : Injective j)
    (ho : o.Preserves o' j) (L L₁ : FramedLink I M) (h : L.IsotopicB L₁)
    (K K₁ : FramedLink I' M') (hK : (K : Set M') = j '' (L : Set M))
    (hK₁ : (K₁ : Set M') = j '' (L₁ : Set M)) :
    mk o' R A K = mk o' R A K₁ := by
  obtain ⟨m, c, hc, hce⟩ := (∅ : FramedLink I' M').exists_bands
  have hce : (∅ : Set M') = bandSet c := hce
  refine mk_eq_of_isotopic o' R A (FramedLink.IsotopicB.of_image_union hj hinj ho hc
    (by rw [← hce]; exact disjoint_empty _) h _ _ ?_ ?_)
  · rw [hK, ← hce, Set.union_empty]
  · rw [hK₁, ← hce, Set.union_empty]

/-- A smooth injective orientation-preserving map sends a skein triple to a skein triple: the
classes of framed links `Kp`, `K0`, `Ki` of `M'` whose underlying sets are the three images
satisfy `[j(L₊)] = A [j(L₀)] + A⁻¹ [j(L∞)]`. -/
theorem mk_image_skeinTriple [T2Space M'] {j : M → M'} (hj : ContMDiff I I' ∞ j)
    (hinj : Injective j)
    (ho : o.Preserves o' j) (Lp L0 Li : FramedLink I M) (h : IsSkeinTriple o Lp L0 Li)
    (Kp K0 Ki : FramedLink I' M') (hKp : (Kp : Set M') = j '' (Lp : Set M))
    (hK0 : (K0 : Set M') = j '' (L0 : Set M)) (hKi : (Ki : Set M') = j '' (Li : Set M)) :
    mk o' R A Kp = (A : R) • mk o' R A K0 + ((A⁻¹ : Rˣ) : R) • mk o' R A Ki := by
  obtain ⟨m, c, hc, hce⟩ := (∅ : FramedLink I' M').exists_bands
  have hce : (∅ : Set M') = bandSet c := hce
  refine mk_skeinTriple o' R A (h.of_image_union hj hinj ho hc
    (by rw [← hce]; exact disjoint_empty _) ?_ ?_ ?_)
  · rw [hKp, ← hce, Set.union_empty]
  · rw [hK0, ← hce, Set.union_empty]
  · rw [hKi, ← hce, Set.union_empty]

/-- A smooth injective orientation-preserving map sends the union of a framed link with a
trivial framed knot to such a union: the classes of framed links `K`, `K₁` of `M'` whose
underlying sets are the images satisfy `[j(L ⊔ O)] = -(A² + A⁻²) [j(L)]`. -/
theorem mk_image_trivialUnion {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j) (L L₁ : FramedLink I M) (h : IsTrivialUnion o L L₁)
    (K K₁ : FramedLink I' M') (hK : (K : Set M') = j '' (L : Set M))
    (hK₁ : (K₁ : Set M') = j '' (L₁ : Set M)) :
    mk o' R A K₁ =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • mk o' R A K) := by
  refine mk_trivialUnion o' R A (h.of_image_union hj hinj ho (disjoint_empty _) ?_ ?_)
  · rw [hK, Set.union_empty]
  · rw [hK₁, Set.union_empty]

end SkeinModule

end Skein
