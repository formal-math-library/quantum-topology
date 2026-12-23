import Canon.Lemmas.StableMappingClass.Classifying.FaceExtension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Smooth families of maps on a manifold over an extended simplex

A family of maps from a manifold, with or without boundary, to a normed space parametrised by an
extended simplex is smooth when it is the restriction of a map on the product with the ambient
space that is smooth on the product.  A family that is smooth on each boundary hyperplane extends
smoothly from them.

## Main results

* `StableMappingClass.Classifying.IsSmoothFamily.exists_eq_on_boundary`: the extension.
-/

open scoped Manifold ContDiff
open HigherBord HigherBord.ExtSimplex

noncomputable section

namespace StableMappingClass.Classifying

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ B H) {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m l : ℕ}

/-- The family `g` is the restriction of a smooth map on the product of the manifold with the
ambient space of the extended simplex. -/
def IsSmoothFamily (g : P → ExtSimplex l → V) : Prop :=
  ∃ G : P × (Fin (l + 1) → ℝ) → V,
    ContMDiff (I.prod 𝓘(ℝ, Fin (l + 1) → ℝ)) 𝓘(ℝ, V) ∞ G ∧ ∀ p s, G (p, s.1) = g p s

variable {I}

namespace IsSmoothFamily

/-- A smooth map of the manifold is a constant smooth family. -/
theorem of_map {f : P → V} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) :
    IsSmoothFamily I fun p (_ : ExtSimplex l) => f p :=
  ⟨fun x => f x.1, hf.comp contMDiff_fst, fun _ _ => rfl⟩

/-- The zero family is smooth. -/
theorem zero : IsSmoothFamily I fun (_ : P) (_ : ExtSimplex l) => (0 : V) :=
  ⟨fun _ => 0, contMDiff_const, fun _ _ => rfl⟩

/-- A smooth function of the parameter is a smooth family. -/
theorem of_param {c : ExtSimplex l → V} (hc : IsSmooth c) :
    IsSmoothFamily I fun (_ : P) s => c s := by
  obtain ⟨C, hC, hCc⟩ := hc
  exact ⟨fun x => C x.2, hC.contMDiff.comp contMDiff_snd, fun _ s => hCc s⟩

/-- Sums of smooth families are smooth. -/
theorem add {g h : P → ExtSimplex l → V} (hg : IsSmoothFamily I g) (hh : IsSmoothFamily I h) :
    IsSmoothFamily I fun p s => g p s + h p s := by
  obtain ⟨G, hG, hGg⟩ := hg
  obtain ⟨K, hK, hKh⟩ := hh
  exact ⟨fun x => G x + K x, hG.add hK, fun p s => congrArg₂ (· + ·) (hGg p s) (hKh p s)⟩

/-- Differences of smooth families are smooth. -/
theorem sub {g h : P → ExtSimplex l → V} (hg : IsSmoothFamily I g) (hh : IsSmoothFamily I h) :
    IsSmoothFamily I fun p s => g p s - h p s := by
  obtain ⟨G, hG, hGg⟩ := hg
  obtain ⟨K, hK, hKh⟩ := hh
  exact ⟨fun x => G x - K x, hG.sub hK, fun p s => congrArg₂ (· - ·) (hGg p s) (hKh p s)⟩

/-- Multiples of smooth families by smooth families of numbers are smooth. -/
theorem smul {c : P → ExtSimplex l → ℝ} {g : P → ExtSimplex l → V} (hc : IsSmoothFamily I c)
    (hg : IsSmoothFamily I g) : IsSmoothFamily I fun p s => c p s • g p s := by
  obtain ⟨C, hC, hCc⟩ := hc
  obtain ⟨G, hG, hGg⟩ := hg
  exact ⟨fun x => C x • G x, hC.smul hG, fun p s => congrArg₂ (· • ·) (hCc p s) (hGg p s)⟩

/-- Pullback along a map of extended simplices keeps smoothness. -/
theorem comp_map {g : P → ExtSimplex l → V} (hg : IsSmoothFamily I g)
    (f : Fin (m + 1) → Fin (l + 1)) : IsSmoothFamily I fun p s => g p (map f s) := by
  obtain ⟨G, hG, hGg⟩ := hg
  exact ⟨fun x => G (x.1, pushforward f x.2),
    hG.comp (contMDiff_fst.prodMk ((pushforward f).contMDiff.comp contMDiff_snd)),
    fun p s => hGg p (map f s)⟩

/-- Composition with a smooth map of normed spaces keeps smoothness. -/
theorem comp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : P → ExtSimplex l → V}
    (hg : IsSmoothFamily I g) {φ : V → W} (hφ : ContDiff ℝ ∞ φ) :
    IsSmoothFamily I fun p s => φ (g p s) := by
  obtain ⟨G, hG, hGg⟩ := hg
  exact ⟨fun x => φ (G x), hφ.contMDiff.comp hG, fun p s => congrArg φ (hGg p s)⟩

/-- Pairs of smooth families are smooth. -/
theorem prodMk {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : P → ExtSimplex l → V}
    {h : P → ExtSimplex l → W} (hg : IsSmoothFamily I g) (hh : IsSmoothFamily I h) :
    IsSmoothFamily I fun p s => (g p s, h p s) := by
  obtain ⟨G, hG, hGg⟩ := hg
  obtain ⟨K, hK, hKh⟩ := hh
  exact ⟨fun x => (G x, K x), hG.prodMk_space hK, fun p s => Prod.ext (hGg p s) (hKh p s)⟩

/-- The members of a smooth family are smooth. -/
theorem contMDiff_member {g : P → ExtSimplex l → V} (hg : IsSmoothFamily I g) (s : ExtSimplex l) :
    ContMDiff I 𝓘(ℝ, V) ∞ fun p => g p s := by
  obtain ⟨G, hG, hGg⟩ := hg
  simpa [Function.comp_def, hGg] using hG.comp (contMDiff_id.prodMk (contMDiff_const (c := s.1)))

/-- A smooth family is continuous in both variables. -/
theorem continuous {g : P → ExtSimplex l → V} (hg : IsSmoothFamily I g) :
    Continuous fun w : P × ExtSimplex l => g w.1 w.2 := by
  obtain ⟨G, hG, hGg⟩ := hg
  exact (hG.continuous.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).congr fun w => hGg w.1 w.2

/-- **A family on the extended simplex that is smooth on each face extends from the boundary.** -/
theorem exists_eq_on_boundary (g : P → ExtSimplex (l + 1) → V)
    (hg : ∀ j : Fin (l + 2), IsSmoothFamily I fun p s => g p (map j.succAbove s)) :
    ∃ G : P → ExtSimplex (l + 1) → V, IsSmoothFamily I G ∧
      ∀ j p s, s.1 j = 0 → G p s = g p s :=
  IsExtensionClass.exists_eq_on_boundary (V := fun _ : P => V)
    (good := fun _ h => IsSmoothFamily I h)
    ⟨fun _ => zero, fun hg hh => hg.add hh, fun hg hh => hg.sub hh,
      fun i hg => (of_param (isSmooth_coord i)).smul hg, fun f hg => hg.comp_map f⟩ g hg

end IsSmoothFamily

end StableMappingClass.Classifying
