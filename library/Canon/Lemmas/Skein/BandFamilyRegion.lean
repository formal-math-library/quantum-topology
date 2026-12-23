/-
Band families pushed forward from an open region of a normed space.
-/
import Canon.Lemmas.Skein.BandFamilyOpens
import Canon.Lemmas.Skein.Shadow.Lift
import Canon.Lemmas.Skein.StripSurgery

/-!
# Band families through an open region

Explicit bands are often drawn in an open region `Ω` of a normed space `V` (a region of the plane
over which a surface is a graph, say) and carried to a manifold `N` by a smooth injective
immersion `f : Ω → N`.  A band of `V` is a map defined on the whole plane of parameters, and only
the strip `ℝ × [-1, 1]` matters; to keep all its values in `Ω` the second parameter is clamped
(`Skein.StripSurgery.clamp`, the identity on `[-3/2, 3/2]` with values in `[-2, 2]`).

## Main definitions and statements

* `Skein.clampBand b`: the band `b` with its second parameter clamped.
* `Skein.IsBandFamily.clampBand`, `Skein.bandSet_clampBand`: clamping keeps a family of bands of
  a normed space and the set it sweeps out.
* `Skein.IsBandFamily.comp_opens`, `Skein.bandSet_comp_opens`: a family of bands of `V` with all
  values in `Ω`, followed by a smooth injective immersion of `Ω`, is a family of bands, and it
  sweeps out the image of the set swept out in `Ω`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {X : Type*}

/-- A band with its second parameter clamped: it agrees with the band on the strip
`ℝ × [-3/2, 3/2]`, and all its values are values of the band on the strip `ℝ × [-2, 2]`. -/
def clampBand (b : ℝ × ℝ → X) (p : ℝ × ℝ) : X :=
  b (p.1, StripSurgery.clamp p.2)

/-- On the strip `ℝ × [-1, 1]` the clamped band is the band. -/
theorem clampBand_apply_of_abs_le (b : ℝ × ℝ → X) (s : ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    clampBand b (s, t) = b (s, t) := by
  rw [clampBand, StripSurgery.clamp_of_abs_le (ht.trans (by norm_num))]

/-- Every value of the clamped band is a value of the band on the strip `ℝ × [-2, 2]`. -/
theorem clampBand_mem {b : ℝ × ℝ → X} {T : Set X} (h : ∀ s t, |t| ≤ 2 → b (s, t) ∈ T)
    (p : ℝ × ℝ) : clampBand b p ∈ T :=
  h _ _ (StripSurgery.abs_clamp_le _)

/-- Clamping the bands does not change the set they sweep out. -/
theorem bandSet_clampBand {n : ℕ} (b : Fin n → ℝ × ℝ → X) :
    bandSet (fun i => clampBand (b i)) = bandSet b := by
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, s, t, ht, (clampBand_apply_of_abs_le (b i) s ht).symm⟩
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, s, t, ht, clampBand_apply_of_abs_le (b i) s ht⟩

/-- A family of bands of a normed space stays a family of bands when the second parameter is
clamped. -/
theorem IsBandFamily.clampBand {n : ℕ} {b : Fin n → ℝ × ℝ → V} (hb : IsBandFamily 𝓘(ℝ, V) b) :
    IsBandFamily 𝓘(ℝ, V) fun i => clampBand (b i) := by
  have hsm : ∀ i, ContDiff ℝ ∞ (b i) := fun i => contMDiff_iff_contDiff.1 (hb.1 i)
  refine hb.of_eq_on_strip (fun i => ?_) (fun i s t => hb.2.1 i s _)
    (fun i s t ht => clampBand_apply_of_abs_le (b i) s ht)
  exact (hsm i).comp (contDiff_fst.prodMk (StripSurgery.contDiff_clamp.comp contDiff_snd))

variable {Ω : TopologicalSpace.Opens V}

/-- A family of bands of a normed space `V` all of whose values lie in the open region `Ω`,
followed by a smooth injective map `f : Ω → N` with injective differentials whose values are
interior points, is a family of bands of `N`. -/
theorem IsBandFamily.comp_opens {n : ℕ} {b : Fin n → ℝ × ℝ → V} (hb : IsBandFamily 𝓘(ℝ, V) b)
    (hΩ : ∀ i p, b i p ∈ Ω) {f : Ω → N} (hf : ContMDiff 𝓘(ℝ, V) J ∞ f) (hinj : Injective f)
    (hd : ∀ x, Injective (mfderiv 𝓘(ℝ, V) J f x)) (hint : ∀ x, J.IsInteriorPoint (f x)) :
    IsBandFamily J fun i p => f ⟨b i p, hΩ i p⟩ := by
  have hb' : IsBandFamily 𝓘(ℝ, V) (fun i p => (⟨b i p, hΩ i p⟩ : Ω)) :=
    IsBandFamily.of_subtype_val (U := Ω) hb
  exact hb'.comp_of_injOn hf hinj.injOn (fun x _ => hd x) (fun x _ => hint x)

omit [NormedSpace ℝ V] in
/-- The set swept out by a family of bands of an open region followed by a map `f` is the image
under `f` of the set swept out in the region. -/
theorem bandSet_comp_opens {n : ℕ} (b : Fin n → ℝ × ℝ → V) (hΩ : ∀ i p, b i p ∈ Ω)
    (f : Ω → X) :
    bandSet (fun i p => f ⟨b i p, hΩ i p⟩) = f '' (Subtype.val ⁻¹' bandSet b) := by
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨⟨b i (s, t), hΩ i (s, t)⟩, ⟨i, s, t, ht, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨i, s, t, ht, hy⟩, rfl⟩
    exact ⟨i, s, t, ht, congrArg f (Subtype.ext hy)⟩

/-- A differentiable map `f` of an open region `Ω` of a normed space `V` which has a
differentiable left inverse, a map `P` to `V` with `P (f x) = x` for all `x` in `Ω`, has
injective differentials. -/
theorem injective_mfderiv_of_comp_eq_subtype_val {f : Ω → N} {P : N → V} {x : Ω}
    (hf : MDifferentiableAt 𝓘(ℝ, V) J f x) (hP : MDifferentiableAt J 𝓘(ℝ, V) P (f x))
    (hPf : ∀ y : Ω, P (f y) = y) : Injective (mfderiv 𝓘(ℝ, V) J f x) := by
  have h1 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun y => P (f y)) x =
      (mfderiv J 𝓘(ℝ, V) P (f x)).comp (mfderiv 𝓘(ℝ, V) J f x) :=
    mfderiv_comp x hP hf
  have h2 : (fun y => P (f y)) = (Subtype.val : Ω → V) := funext hPf
  rw [h2, Manifold.mfderiv_opens_subtype_val] at h1
  have key : ∀ v, mfderiv J 𝓘(ℝ, V) P (f x) (mfderiv 𝓘(ℝ, V) J f x v) = v := fun v =>
    (DFunLike.congr_fun h1 v).symm
  intro v w hvw
  rw [← key v, ← key w, hvw]

end Skein
