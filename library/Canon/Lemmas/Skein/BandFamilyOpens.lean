/-
Band families and isotopies of bands in an open subset of a manifold.
-/
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Framed links in an open subset

An open subset `U` of a manifold `N` is a manifold, and a family of bands of `U` is the same
thing as a family of bands of `N` all of whose maps take their values in `U`.  Hence a framed
link of `N` swept out by such bands is the image of a framed link of `U`, and an isotopy of
bands of `N` through such families is an isotopy of bands of `U`.

## Main statements

* `Skein.IsBandFamily.subtype_val`, `Skein.IsBandFamily.of_subtype_val`: the two directions of
  the comparison of band families.
* `Skein.FramedLink.exists_of_forall_mem_opens`: a band family of `N` with values in `U` sweeps
  out the image of a framed link of `U`.
* `Skein.FramedLink.bandIsotopic_of_forall_mem_opens`: a smooth family of band families of `N`
  with values in `U` joins the corresponding framed links of `U` by an isotopy of bands.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {U : TopologicalSpace.Opens N}

/-- A point of an open subset is an interior point of the open subset exactly when it is an
interior point of the ambient manifold. -/
theorem isInteriorPoint_opens_iff (x : U) : I.IsInteriorPoint x ↔ I.IsInteriorPoint (x : N) :=
  Iff.rfl

/-- A family of bands of an open subset is a family of bands of the ambient manifold. -/
theorem IsBandFamily.subtype_val {n : ℕ} {b : Fin n → ℝ × ℝ → U} (hb : IsBandFamily I b) :
    IsBandFamily I (fun i p => (b i p : N)) := by
  refine hb.comp_of_injOn contMDiff_subtype_val Subtype.val_injective.injOn (fun x _ => ?_)
    (fun x hx => ?_)
  · rw [Manifold.mfderiv_opens_subtype_val]
    exact fun v w h => h
  · obtain ⟨i, s, t, ht, rfl⟩ := hx
    exact (isInteriorPoint_opens_iff _).1 (hb.2.2.2.2 i s t ht)

/-- A family of maps into an open subset which is a family of bands of the ambient manifold is
a family of bands of the open subset. -/
theorem IsBandFamily.of_subtype_val {n : ℕ} {b : Fin n → ℝ × ℝ → U}
    (hb : IsBandFamily I (fun i p => (b i p : N))) : IsBandFamily I b := by
  obtain ⟨hsm, hper, hder, hemb, hint⟩ := hb
  have hsm' : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i) := fun i =>
    (ContMDiff.subtypeVal_comp_iff U (b i)).1 (hsm i)
  refine ⟨hsm', fun i s t => Subtype.ext (hper i s t), fun i s t ht => ?_,
    fun i j s t s' t' ht ht' h => hemb i j s t s' t' ht ht' (congrArg Subtype.val h),
    fun i s t ht => (isInteriorPoint_opens_iff _).2 (hint i s t ht)⟩
  have h1 : MDifferentiableAt I I (Subtype.val : U → N) (b i (s, t)) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (b i) (s, t) := (hsm' i).mdifferentiableAt (by simp)
  have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p => (b i p : N)) (s, t) =
      (mfderiv I I (Subtype.val : U → N) (b i (s, t))).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, t)) :=
    mfderiv_comp (s, t) h1 h2
  have h4 := hder i s t ht
  rw [h3] at h4
  exact Function.Injective.of_comp h4

namespace FramedLink

/-- A family of bands of `N` whose maps take their values in the open subset `U` sweeps out the
image of a framed link of `U`. -/
theorem exists_of_forall_mem_opens [IsManifold I ∞ N] [T2Space N] {n : ℕ} {b : Fin n → ℝ × ℝ → N} (hb : IsBandFamily I b)
    (hU : ∀ i p, b i p ∈ U) :
    ∃ K : FramedLink I U, Subtype.val '' (K : Set U) = bandSet b := by
  have hb' : IsBandFamily I (fun i p => (⟨b i p, hU i p⟩ : U)) :=
    IsBandFamily.of_subtype_val (U := U) hb
  refine ⟨⟨bandSet fun i p => (⟨b i p, hU i p⟩ : U), n, _, hb', rfl⟩, ?_⟩
  exact (bandSet_comp Subtype.val fun i p => (⟨b i p, hU i p⟩ : U)).symm

/-- A smooth family of band families of `N`, all of whose maps take their values in the open
subset `U`, joins the framed links of `U` whose images it sweeps out at the times `0` and `1` by
an isotopy of bands of `U`. -/
theorem bandIsotopic_of_forall_mem_opens {n : ℕ} {F : ℝ → Fin n → ℝ × ℝ → N}
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => F p.1 i p.2)
    (hband : ∀ u ∈ Set.Icc (0 : ℝ) 1, IsBandFamily I (F u)) (hU : ∀ u i p, F u i p ∈ U)
    {K₀ K₁ : FramedLink I U} (h0 : Subtype.val '' (K₀ : Set U) = bandSet (F 0))
    (h1 : Subtype.val '' (K₁ : Set U) = bandSet (F 1)) : K₀.BandIsotopic K₁ := by
  refine ⟨n, fun u i p => (⟨F u i p, hU u i p⟩ : U), fun i => ?_, fun u hu => ?_, ?_, ?_⟩
  · exact (ContMDiff.subtypeVal_comp_iff U
      (fun p : ℝ × ℝ × ℝ => (⟨F p.1 i p.2, hU p.1 i p.2⟩ : U))).1 (hF i)
  · exact IsBandFamily.of_subtype_val (U := U) (hband u hu)
  · apply Set.image_injective.2 Subtype.val_injective
    rw [h0]
    exact bandSet_comp Subtype.val fun i p => (⟨F 0 i p, hU 0 i p⟩ : U)
  · apply Set.image_injective.2 Subtype.val_injective
    rw [h1]
    exact bandSet_comp Subtype.val fun i p => (⟨F 1 i p, hU 1 i p⟩ : U)

/-- The image in `N` of a framed link of the open subset `U` is swept out by a family of bands
of `N` whose maps take their values in `U`. -/
theorem exists_bands_subtype_val (L : FramedLink I U) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → N), IsBandFamily I b ∧ (∀ i p, b i p ∈ U) ∧
      Subtype.val '' (L : Set U) = bandSet b := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have hL' : (L : Set U) = bandSet b := hL
  exact ⟨n, fun i p => (b i p : N), hb.subtype_val, fun i p => (b i p).2, by
    rw [hL', bandSet_comp]⟩

end FramedLink

end Skein
