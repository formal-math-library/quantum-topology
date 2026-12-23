/-
Band families under smooth maps and under smooth one-parameter families of maps.
-/
import Canon.Skein.FramedLink
import Canon.Lemmas.Skein.Stack
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Pushing band families forward

A smooth map `f : M → N` which is injective on a family of bands, has injective differential at
its points and sends them to interior points of `N` carries the family to a family of bands of
`N`.  A smooth one-parameter family of such maps therefore carries a framed link through an
isotopy of bands.  In particular a smooth one-parameter family of diffeomorphisms of `M` moves
every framed link by an isotopy of bands.

## Main statements

* `Skein.IsBandFamily.comp_of_injOn`: the pushed family is a family of bands.
* `Skein.FramedLink.exists_bands_image`: the image of a framed link is swept out by bands.
* `Skein.FramedLink.bandIsotopic_of_family`: a smooth family of maps that are embeddings along a
  framed link `L` joins the images of `L` at times `0` and `1` by an isotopy of bands.
* `Skein.injective_mfderiv_of_leftInverse`, `Skein.surjective_mfderiv_of_rightInverse`,
  `Skein.isInteriorPoint_of_rightInverse`: a smooth map with a smooth inverse has bijective
  differential and preserves interior points.
* `Skein.FramedLink.bandIsotopic_of_inverse_families`: a smooth family of maps of `M` with smooth
  inverses moves a framed link by an isotopy of bands.
* `Skein.FramedLink.IsotopicB.of_bandIsotopic_le`: an equivalence relation on framed links that
  contains the isotopies of bands contains isotopy.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A smooth map `f : M → N` that is injective on the set swept out by a family of bands, has
injective differential at the points of that set and sends them to interior points of `N`,
carries the family to a family of bands of `N`. -/
theorem IsBandFamily.comp_of_injOn {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {f : M → N} (hf : ContMDiff I J ∞ f) (hinj : Set.InjOn f (bandSet b))
    (hd : ∀ x ∈ bandSet b, Function.Injective (mfderiv I J f x))
    (hint : ∀ x ∈ bandSet b, J.IsInteriorPoint (f x)) :
    IsBandFamily J (fun i p => f (b i p)) := by
  obtain ⟨hsm, hper, hder, hemb, -⟩ := hb
  have hmem : ∀ i s t, |t| ≤ 1 → b i (s, t) ∈ bandSet b := fun i s t ht => ⟨i, s, t, ht, rfl⟩
  refine ⟨fun i => hf.comp (hsm i), fun i s t => ?_, fun i s t ht => ?_,
    fun i j s t s' t' ht ht' h => ?_, fun i s t ht => hint _ (hmem i s t ht)⟩
  · show f (b i (s + 1, t)) = f (b i (s, t))
    rw [hper i s t]
  · have h1 : MDifferentiableAt I J f (b i (s, t)) := hf.mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (b i) (s, t) := (hsm i).mdifferentiableAt (by simp)
    have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun p => f (b i p)) (s, t) =
        (mfderiv I J f (b i (s, t))).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, t)) :=
      mfderiv_comp (s, t) h1 h2
    rw [h3]
    exact (hd _ (hmem i s t ht)).comp (hder i s t ht)
  · exact hemb i j s t s' t' ht ht' (hinj (hmem i s t ht) (hmem j s' t' ht') h)

/-- The image of a framed link under a smooth map that is injective on it, has injective
differential at its points and sends them to interior points, is swept out by a family of bands:
it is the underlying set of a framed link. -/
theorem FramedLink.exists_bands_image (L : FramedLink I M) {f : M → N} (hf : ContMDiff I J ∞ f)
    (hinj : Set.InjOn f (L : Set M))
    (hd : ∀ x ∈ (L : Set M), Function.Injective (mfderiv I J f x))
    (hint : ∀ x ∈ (L : Set M), J.IsInteriorPoint (f x)) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → N), IsBandFamily J b ∧ f '' (L : Set M) = bandSet b := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have hL' : (L : Set M) = bandSet b := hL
  rw [hL'] at hinj hd hint ⊢
  exact ⟨n, fun i p => f (b i p), hb.comp_of_injOn hf hinj hd hint, (bandSet_comp f b).symm⟩

/-- A smooth one-parameter family of maps `F u : M → N`, each of which for `u` in `[0, 1]` is
injective on the framed link `L`, has injective differential at its points and sends them to
interior points of `N`, joins the images of `L` at the times `0` and `1` by an isotopy of
bands. -/
theorem FramedLink.bandIsotopic_of_family {L : FramedLink I M} {L₀ L₁ : FramedLink J N}
    (F : ℝ → M → N) (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ fun p : ℝ × M => F p.1 p.2)
    (hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, Set.InjOn (F u) (L : Set M))
    (hd : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ (L : Set M), Function.Injective (mfderiv I J (F u) x))
    (hint : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ (L : Set M), J.IsInteriorPoint (F u x))
    (h0 : (L₀ : Set N) = F 0 '' (L : Set M)) (h1 : (L₁ : Set N) = F 1 '' (L : Set M)) :
    L₀.BandIsotopic L₁ := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have hL' : (L : Set M) = bandSet b := hL
  rw [hL'] at hinj hd hint h0 h1
  have hFu : ∀ u : ℝ, ContMDiff I J ∞ (F u) := fun u =>
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨n, fun u i p => F u (b i p), fun i => ?_, fun u hu => ?_, ?_, ?_⟩
  · have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × ℝ × ℝ => (p.1, b i p.2)) :=
      contDiff_fst.contMDiff.prodMk ((hb.1 i).comp contDiff_snd.contMDiff)
    exact hF.comp h2
  · exact hb.comp_of_injOn (hFu u) (hinj u hu) (hd u hu) (hint u hu)
  · rw [h0, bandSet_comp]
  · rw [h1, bandSet_comp]

/-- If `g ∘ f` is the identity, with `f` differentiable at `x` and `g` at `f x`, then the
differential of `f` at `x` is injective. -/
theorem injective_mfderiv_of_leftInverse {f : M → N} {g : N → M} {x : M}
    (hf : MDifferentiableAt I J f x) (hg : MDifferentiableAt J I g (f x))
    (hgf : ∀ y, g (f y) = y) : Function.Injective (mfderiv I J f x) := by
  have h3 : mfderiv I I (fun y => g (f y)) x = (mfderiv J I g (f x)).comp (mfderiv I J f x) :=
    mfderiv_comp x hg hf
  have h4 : (fun y => g (f y)) = id := funext hgf
  rw [h4, mfderiv_id] at h3
  have key : ∀ v, mfderiv J I g (f x) (mfderiv I J f x v) = v := fun v =>
    (DFunLike.congr_fun h3 v).symm
  intro v w hvw
  rw [← key v, ← key w, hvw]

/-- If `f ∘ g` is the identity, with `g` differentiable at `y` and `f` at `g y`, then the
differential of `f` at `g y` is surjective. -/
theorem surjective_mfderiv_of_rightInverse {f : M → N} {g : N → M} {y : N}
    (hf : MDifferentiableAt I J f (g y)) (hg : MDifferentiableAt J I g y)
    (hfg : ∀ z, f (g z) = z) : Function.Surjective (mfderiv I J f (g y)) := by
  have h3 : mfderiv J J (fun z => f (g z)) y = (mfderiv I J f (g y)).comp (mfderiv J I g y) :=
    mfderiv_comp y hf hg
  have h4 : (fun z => f (g z)) = id := funext hfg
  rw [h4, mfderiv_id] at h3
  exact fun v => ⟨mfderiv J I g y v, (DFunLike.congr_fun h3 v).symm⟩

/-- A differentiable map with a differentiable two-sided inverse sends interior points to
interior points. -/
theorem isInteriorPoint_of_rightInverse {f : M → N} {g : N → M} (hf : MDifferentiable I J f)
    (hg : MDifferentiable J I g) (hgf : ∀ y, g (f y) = y) (hfg : ∀ z, f (g z) = z) {x : M}
    (hx : I.IsInteriorPoint x) : J.IsInteriorPoint (f x) := by
  have h1 : Function.Surjective (mfderiv I J f (g (f x))) :=
    surjective_mfderiv_of_rightInverse (hf _) (hg _) hfg
  rw [hgf x] at h1
  exact (hf x).isInteriorPoint_of_surjective_mfderiv h1 hx

/-- A smooth one-parameter family of maps `F u : M → M` which for `u` in `[0, 1]` have smooth
two-sided inverses `G u` moves a framed link `L` from `F 0 '' L` to `F 1 '' L` by an isotopy of
bands. -/
theorem FramedLink.bandIsotopic_of_inverse_families {L L₀ L₁ : FramedLink I M} (F G : ℝ → M → M)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => F p.1 p.2)
    (hG : ∀ u ∈ Set.Icc (0 : ℝ) 1, ContMDiff I I ∞ (G u))
    (hGF : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x, G u (F u x) = x)
    (hFG : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ y, F u (G u y) = y)
    (h0 : (L₀ : Set M) = F 0 '' (L : Set M)) (h1 : (L₁ : Set M) = F 1 '' (L : Set M)) :
    L₀.BandIsotopic L₁ := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have hL' : (L : Set M) = bandSet b := hL
  have hFu : ∀ u : ℝ, MDifferentiable I I (F u) := fun u =>
    (hF.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
  have hGu : ∀ u ∈ Set.Icc (0 : ℝ) 1, MDifferentiable I I (G u) := fun u hu =>
    (hG u hu).mdifferentiable (by simp)
  refine FramedLink.bandIsotopic_of_family (L := L) F hF
    (fun u hu => (Function.LeftInverse.injective (hGF u hu)).injOn)
    (fun u hu x _ => injective_mfderiv_of_leftInverse (hFu u x) (hGu u hu _) (hGF u hu))
    (fun u hu x hx => ?_) h0 h1
  rw [hL'] at hx
  obtain ⟨i, s, t, ht, rfl⟩ := hx
  exact isInteriorPoint_of_rightInverse (hFu u) (hGu u hu) (hGF u hu) (hFG u hu)
    (hb.2.2.2.2 i s t ht)

/-- To show that a relation `r` between framed links contains isotopy it suffices that `r` is an
equivalence relation containing the isotopies of bands. -/
theorem FramedLink.IsotopicB.of_bandIsotopic_le {r : FramedLink I M → FramedLink I M → Prop}
    (hr : Equivalence r) (hband : ∀ L L' : FramedLink I M, L.BandIsotopic L' → r L L')
    {L L' : FramedLink I M} (h : L.IsotopicB L') : r L L' := by
  induction h with
  | rel x y hxy => exact hband x y hxy
  | refl x => exact hr.refl x
  | symm x y _ ih => exact hr.symm ih
  | trans x y z _ _ ih1 ih2 => exact hr.trans ih1 ih2

end Skein
