/-
Vertical framed links over the images of a link of a surface under a family of embeddings of the
surface into itself.
-/
import Canon.Lemmas.Skein.CurveLink
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Pushing the curves of a surface along embeddings of the surface

Let `K` be a link of a surface `F` (finitely many disjoint smooth simple closed curves) and
`g u : F → F` a smooth family of injective immersions of the surface into itself.  As long as
the images `g u '' K.carrier` stay in the interior of `F`, the vertical framed links over them
are isotopic, so their classes in the skein module of `F × ℝ` agree.

A *push* of a set `C` is here a family `φ u`, `0 ≤ u ≤ 1`, of injective immersions which starts
at the identity and maps `C` and the interior of the surface into the interior for `u > 0`.  The
class of the vertical framed link over `φ 1 '' K.carrier` does not depend on the push of
`K.carrier`, and for a link in the interior it is the class of the vertical framed link over the
link itself.  The hypotheses on a push are listed one by one, so that the statements apply to
any way of bundling them.

## Main results

* `Skein.SkeinModule.mk_ofSet_image_eq_of_family`: the class over `g 0 '' K.carrier` is the
  class over `g 1 '' K.carrier`.
* `Skein.SkeinModule.mk_ofSet_eq_image_of_push`: for a link in the interior, the class over the
  link is the class over its image under the end of a push.
* `Skein.SkeinModule.mk_ofSet_image_eq_image_of_push`: the ends of two pushes give the same
  class.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}
  [IsManifold I ∞ F] (o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The values of the smooth step `Real.smoothTransition` lie in `[0, 1]`. -/
theorem smoothStep_mem_Icc (u : ℝ) : Real.smoothTransition u ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩

namespace SkeinModule

/-- **Moving a link along a family of embeddings.**  Let `g u : F → F`, `u` real, be injective
immersions of the surface depending smoothly on `u`, and `K` a link of the surface whose images
`g u '' K.carrier`, `0 ≤ u ≤ 1`, lie in the interior of `F`.  Then the vertical framed links
over `g 0 '' K.carrier` and over `g 1 '' K.carrier` have the same class. -/
theorem mk_ofSet_image_eq_of_family [T2Space F] {g : ℝ → F → F}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × F => g p.1 p.2)
    (hinj : ∀ u, Function.Injective (g u))
    (himm : ∀ u x, Function.Injective (mfderiv I I (g u) x)) (K : Knot.Link I F n)
    (hint : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, I.IsInteriorPoint (g u (K i t))) {a b : ℝ}
    (hab : a < b) :
    mk o R A (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) ((g 0 '' K.carrier) ×ˢ Icc a b)) =
      mk o R A (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) ((g 1 '' K.carrier) ×ˢ Icc a b)) := by
  have := K.isManifold
  have := K.t2Space
  have hgu : ∀ u, ContMDiff I I ∞ (g u) := fun u =>
    hg.comp (contMDiff_const.prodMk contMDiff_id)
  have key := mk_ofSet_eq_of_link_family o R A
    (Φ := fun u => K.map (g u) (hgu u) (hinj u) (himm u))
    (fun i => hg.comp (contMDiff_fst.prodMk ((K.contMDiff i).comp contMDiff_snd))) hint hab
  rwa [Knot.Link.carrier_map, Knot.Link.carrier_map] at key

/-- **A link in the interior and its image under a push.**  Let `φ u : F → F` depend smoothly
on `u`, with `φ 0` the identity, `φ u` an injective immersion for `0 ≤ u ≤ 1`, and `φ u` mapping
interior points of `F` to interior points for `0 < u ≤ 1`.  For a link `K` lying in the interior
of `F`, the vertical framed links over `K.carrier` and over `φ 1 '' K.carrier` have the same
class. -/
theorem mk_ofSet_eq_image_of_push [T2Space F] {φ : ℝ → F → F}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × F => φ p.1 p.2) (hφ0 : ∀ x, φ 0 x = x)
    (hφi : ∀ u ∈ Icc (0 : ℝ) 1, Function.Injective (φ u) ∧
      ∀ x, Function.Injective (mfderiv I I (φ u) x))
    (hφint : ∀ u ∈ Ioc (0 : ℝ) 1, MapsTo (φ u) (I.interior F) (I.interior F))
    (K : Knot.Link I F n) (hK : ∀ i t, I.IsInteriorPoint (K i t)) {a b : ℝ} (hab : a < b) :
    mk o R A (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) (K.carrier ×ˢ Icc a b)) =
      mk o R A (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) ((φ 1 '' K.carrier) ×ˢ Icc a b)) := by
  have key := mk_ofSet_image_eq_of_family o R A
    (g := fun u => φ (Real.smoothTransition u))
    (hφ.comp ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd))
    (fun u => (hφi _ (smoothStep_mem_Icc u)).1)
    (fun u => (hφi _ (smoothStep_mem_Icc u)).2) K ?_ hab
  · simp only [Real.smoothTransition.zero, Real.smoothTransition.one] at key
    rwa [show φ 0 '' K.carrier = K.carrier from by
      rw [show φ 0 = id from funext hφ0, image_id]] at key
  · intro u _ i t
    rcases (Real.smoothTransition.nonneg u).eq_or_lt with h0 | h0
    · simp only [← h0, hφ0]
      exact hK i t
    · exact hφint _ ⟨h0, Real.smoothTransition.le_one u⟩ (hK i t)

/-- **The image of a link under the end of a push does not depend on the push.**  Let `K` be a
link of the surface, which may meet the boundary, and let `φ` and `ψ` be two families of maps
`F → F`, each smooth in the parameter and the point, the identity at `0`, an injective immersion
for parameters in `[0, 1]`, and mapping the points of `K.carrier` and the interior points of `F`
to interior points for parameters in `(0, 1]`.  Then the vertical framed links over
`φ 1 '' K.carrier` and over `ψ 1 '' K.carrier` have the same class: both are joined to the
vertical framed link over `φ 1 '' (ψ 1 '' K.carrier)`, the first through the curves
`φ 1 '' (ψ u '' K.carrier)` and the second through the curves `φ u '' (ψ 1 '' K.carrier)`, which
all lie in the interior. -/
theorem mk_ofSet_image_eq_image_of_push [T2Space F] {φ ψ : ℝ → F → F} (K : Knot.Link I F n)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × F => φ p.1 p.2) (hφ0 : ∀ x, φ 0 x = x)
    (hφi : ∀ u ∈ Icc (0 : ℝ) 1, Function.Injective (φ u) ∧
      ∀ x, Function.Injective (mfderiv I I (φ u) x))
    (hφint : ∀ u ∈ Ioc (0 : ℝ) 1, MapsTo (φ u) (K.carrier ∪ I.interior F) (I.interior F))
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × F => ψ p.1 p.2) (hψ0 : ∀ x, ψ 0 x = x)
    (hψi : ∀ u ∈ Icc (0 : ℝ) 1, Function.Injective (ψ u) ∧
      ∀ x, Function.Injective (mfderiv I I (ψ u) x))
    (hψint : ∀ u ∈ Ioc (0 : ℝ) 1, MapsTo (ψ u) (K.carrier ∪ I.interior F) (I.interior F))
    {a b : ℝ} (hab : a < b) :
    mk o R A (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) ((φ 1 '' K.carrier) ×ˢ Icc a b)) =
      mk o R A (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) ((ψ 1 '' K.carrier) ×ˢ Icc a b)) := by
  have := K.isManifold
  have := K.t2Space
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h1' : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := right_mem_Ioc.2 zero_lt_one
  have hφu : ∀ u, ContMDiff I I ∞ (φ u) := fun u =>
    hφ.comp (contMDiff_const.prodMk contMDiff_id)
  have hψu : ∀ u, ContMDiff I I ∞ (ψ u) := fun u =>
    hψ.comp (contMDiff_const.prodMk contMDiff_id)
  have hKc : ∀ i t, K i t ∈ K.carrier := fun i t => mem_iUnion.2 ⟨i, mem_range_self t⟩
  -- the link pushed in by `ψ`, then moved along `φ`
  have e1 := mk_ofSet_eq_image_of_push o R A hφ hφ0 hφi
    (fun u hu x hx => hφint u hu (Or.inr hx))
    (K.map (ψ 1) (hψu 1) (hψi 1 h1).1 (hψi 1 h1).2)
    (fun i t => hψint 1 h1' (Or.inl (hKc i t))) hab
  rw [Knot.Link.carrier_map] at e1
  -- the family `φ 1 ∘ ψ u`
  have e2 := mk_ofSet_image_eq_of_family o R A
    (g := fun u => φ 1 ∘ ψ (Real.smoothTransition u))
    ((hφu 1).comp (hψ.comp
      ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)))
    (fun u => (hφi 1 h1).1.comp (hψi _ (smoothStep_mem_Icc u)).1) ?_ K ?_ hab
  · simp only [Real.smoothTransition.zero, Real.smoothTransition.one] at e2
    rw [show φ 1 ∘ ψ 0 = φ 1 from funext fun x => by simp [hψ0], image_comp] at e2
    rw [e2, ← e1]
  · intro u x
    have hc : mfderiv I I (φ 1 ∘ ψ (Real.smoothTransition u)) x =
        (mfderiv I I (φ 1) (ψ (Real.smoothTransition u) x)).comp
          (mfderiv I I (ψ (Real.smoothTransition u)) x) :=
      mfderiv_comp x ((hφu 1).mdifferentiableAt (by simp))
        ((hψu _).mdifferentiableAt (by simp))
    rw [hc]
    exact ((hφi 1 h1).2 _).comp ((hψi _ (smoothStep_mem_Icc u)).2 x)
  · intro u _ i t
    rcases (Real.smoothTransition.nonneg u).eq_or_lt with h0 | h0
    · simp only [Function.comp_apply, ← h0, hψ0]
      exact hφint 1 h1' (Or.inl (hKc i t))
    · exact hφint 1 h1' (Or.inr (hψint _ ⟨h0, Real.smoothTransition.le_one u⟩
        (Or.inl (hKc i t))))

end SkeinModule

end Skein
