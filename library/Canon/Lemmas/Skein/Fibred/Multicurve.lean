/-
Smooth multicurves in the zero section of an `I`-bundle and the skein module.
-/
import Canon.Lemmas.Surface.SmoothMulticurve
import Canon.Lemmas.Skein.Fibred.ZeroSection
import Canon.Lemmas.Skein.Fibred.SmoothlyFibred
import Canon.Lemmas.Skein.Fibred.Span
import Canon.Lemmas.Skein.Fibred.DiscRemoval
import Canon.Lemmas.Skein.Fibred.ShadowUnique
import Canon.Lemmas.Skein.CoreFraming
import Canon.Lemmas.Skein.CoreTwist
import Canon.Skein.Framing

/-!
# Smooth multicurves in the zero section of an `I`-bundle

Let `M` be an oriented three-manifold which is an `I`-bundle over a surface `F`, with projection
`p` and zero section `s`.  The curves of a smooth multicurve of `F`, read in the zero section,
form a core system of `M`, and every core system in the zero section projects to smooth simple
closed curves.  So the copy of a smooth multicurve in the zero section has a framing, and its
framings are sent by a diagram map to unit multiples of the class of a diagram without crossings
on the multicurve.

Choose a framing of one multicurve in every isotopy class of smooth multicurves.  The classes of
the chosen framed links span the Kauffman bracket skein module of `M`: the framed links whose
cores lie in the zero section span, a core whose shadow bounds a smooth disc can be removed, and
the framed links on cores without such shadows are unit multiples of the chosen framing of the
class of the shadow.

The statements are made for a smooth map `p` with a smooth section `s`, both preserving interior
points (`Skein.Fibred.IsSectioned`): the projection and the zero section of a smooth `I`-bundle,
or the first projection of a thickened surface with its section at the height `0`.  The image of
`s` is called the zero section throughout.

## Main results

* `Skein.Fibred.exists_isCoreSystem_zeroSection`, `Skein.Fibred.isSmoothSimpleClosedCurve_shadow`:
  smooth multicurves and core systems in the zero section.
* `Skein.Fibred.exists_framedLink_isFramingOf`: framings exist.
* `Skein.Fibred.exists_surfaceDiagram_of_isSectioned`: the image of a framing under a diagram
  map; `Skein.Fibred.exists_surfaceDiagram_of_isFramingOf` is the case of an `I`-bundle.
* `Skein.Fibred.span_range_mk_eq_top`: the chosen framings span the skein module.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

omit [IsManifold I ∞ M] in
/-- The curves of a smooth multicurve, read in the zero section, form a core
system. -/
theorem exists_isCoreSystem_zeroSection {p : M → F} {s : F → M}
    (hps : IsSectioned I (𝓡∂ 2) p s) {C : Set F}
    (hC : IsSmoothMulticurve C) :
    ∃ (n : ℕ) (c : Fin n → ℝ → M), IsCoreSystem I c ∧ (∀ i t, c i t = s (p (c i t))) ∧
      (⋃ i, Set.range (c i)) = s '' C := by
  obtain ⟨n, K, hK, hdisj, rfl⟩ := hC
  choose γ hγ hper hinj hsimple hint hrange using fun i => (hK i).1
  have hs : ContMDiff (𝓡∂ 2) I ∞ s := hps.contMDiff_section
  have hp : ContMDiff I (𝓡∂ 2) ∞ p := hps.contMDiff_proj
  refine ⟨n, fun i t => s (γ i t), ⟨fun i => hs.comp (hγ i),
    fun i t => congrArg s (hper i t), fun i t => ?_, fun i j t t' h => ?_,
    fun i t => hps.isInteriorPoint_section (hint i t)⟩,
    fun i t => congrArg s (hps.proj_section _).symm, ?_⟩
  · -- the velocity of `s ∘ γ i` is nonzero, since `p ∘ s ∘ γ i = γ i`
    have h1 : p ∘ (fun t => s (γ i t)) = γ i := funext fun t => hps.proj_section _
    have h2 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := 𝓡∂ 2) (g := p)
      (f := fun t => s (γ i t)) t ((hp _).mdifferentiableAt (by simp))
      (((hs.comp (hγ i)) t).mdifferentiableAt (by simp))
    rw [h1] at h2
    have h3 := hinj i t
    rw [h2] at h3
    exact Function.Injective.of_comp h3
  · have h1 : γ i t = γ j t' := by
      have := congrArg p h
      rwa [hps.proj_section, hps.proj_section] at this
    have hij : i = j := by
      by_contra hne
      have h2 : γ i t ∈ K i := by rw [← hrange i]; exact Set.mem_range_self t
      have h3 : γ i t ∈ K j := by rw [h1, ← hrange j]; exact Set.mem_range_self t'
      exact Set.disjoint_left.1 (hdisj hne) h2 h3
    subst hij
    exact ⟨rfl, hsimple i t t' h1⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨i, t, rfl⟩
      exact ⟨γ i t, ⟨i, by rw [← hrange i]; exact Set.mem_range_self t⟩, rfl⟩
    · rintro ⟨y, ⟨i, hy⟩, rfl⟩
      rw [← hrange i] at hy
      obtain ⟨t, rfl⟩ := hy
      exact ⟨i, t, rfl⟩

omit [IsManifold I ∞ M] in
/-- The shadows of the curves of a core system in the zero section are smooth
simple closed curves of the surface. -/
theorem isSmoothSimpleClosedCurve_shadow {p : M → F} {s : F → M}
    (hps : IsSectioned I (𝓡∂ 2) p s) {n : ℕ} {c : Fin n → ℝ → M}
    (hc : IsCoreSystem I c) (hcs : ∀ i t, c i t = s (p (c i t))) (i : Fin n) :
    IsSmoothSimpleClosedCurve (Set.range fun t => p (c i t)) := by
  obtain ⟨hsm, hper, hinj, hsep, hint⟩ := hc
  have hs : ContMDiff (𝓡∂ 2) I ∞ s := hps.contMDiff_section
  have hp : ContMDiff I (𝓡∂ 2) ∞ p := hps.contMDiff_proj
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t => p (c i t) := hp.comp (hsm i)
  refine ⟨fun t => p (c i t), hγ, fun t => congrArg p (hper i t), fun t => ?_,
    fun t t' h => ?_, fun t => hps.isInteriorPoint_proj (hint i t), rfl⟩
  · -- the velocity of `p ∘ c i` is nonzero, since `s ∘ p ∘ c i = c i`
    have h1 : s ∘ (fun t => p (c i t)) = c i := funext fun t => (hcs i t).symm
    have h2 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 2) (I'' := I) (g := s)
      (f := fun t => p (c i t)) t ((hs _).mdifferentiableAt (by simp))
      ((hγ t).mdifferentiableAt (by simp))
    rw [h1] at h2
    have h3 := hinj i t
    rw [h2] at h3
    exact Function.Injective.of_comp h3
  · have h1 : c i t = c i t' := by
      rw [hcs i t, hcs i t']
      exact congrArg s h
    exact (hsep i i t t' h1).2

/-- **Framings exist.**  The copy in the zero section of a smooth multicurve is framed
by some framed link. -/
theorem exists_framedLink_isFramingOf [T2Space M] (hE : Module.finrank ℝ E = 3) {p : M → F}
    {s : F → M} (hps : IsSectioned I (𝓡∂ 2) p s) {C : Set F}
    (hC : IsSmoothMulticurve C) : ∃ L : FramedLink I M, L.IsFramingOf (s '' C) := by
  obtain ⟨n, c, hc, -, hcC⟩ := exists_isCoreSystem_zeroSection hps hC
  obtain ⟨b, hb, hbc⟩ := hc.exists_isBandFamily hE
  refine ⟨⟨bandSet b, n, b, hb, rfl⟩, inferInstance, inferInstance, n, b, hb, rfl, ?_⟩
  rw [← hcC]
  ext x
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_ofPred_eq, hbc]

omit [IsManifold I ∞ M] [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- A point of the copy in the zero section of a subset of the surface is the point of the zero
section over its projection, which lies in the subset. -/
theorem eq_section_proj_of_mem_image {p : M → F} {s : F → M}
    (hps : IsSectioned I (𝓡∂ 2) p s) {C : Set F} {x : M}
    (hx : x ∈ s '' C) : x = s (p x) ∧ p x ∈ C := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [hps.proj_section]
  exact ⟨rfl, hy⟩

/-- **The diagram of a framing.**  The diagram map sends the class of a framing of the
copy of a smooth multicurve `C` in the zero section to a unit multiple of the class of a diagram
without crossings on `C`. -/
theorem exists_surfaceDiagram_of_isSectioned [T2Space M] {p : M → F} {s : F → M}
    (hps : IsSectioned I (𝓡∂ 2) p s) (o : Manifold.Orientation I M) (hfib : IsFibred o p)
    {R : Type*} [CommRing R] {A : Rˣ} {T : Set F → Prop}
    {Φ : SkeinModule o R A →ₗ[R] LoopSkein T R A (∅ : Set F)}
    (hΦ : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (L : FramedLink I M)
      (D : SurfaceDiagram (∅ : Set F)), IsBandFamily I b → (L : Set M) = bandSet b →
      IsRegularOver o p (fun i s => b i (s, 0)) Set.univ →
      IsShadowDiagram o p (fun i s => b i (s, 0)) D →
      ∃ k : ℤ, Φ (SkeinModule.mk o R A L) = (((-(A ^ 3)) ^ k : Rˣ) : R) • LoopSkein.mk T R A D)
    {C : Set F} {L : FramedLink I M} (hL : L.IsFramingOf (s '' C)) :
    ∃ (D : SurfaceDiagram (∅ : Set F)) (k : ℤ), D.carrier = C ∧ D.crossings = ∅ ∧
      Φ (SkeinModule.mk o R A L) = (((-(A ^ 3)) ^ k : Rˣ) : R) • LoopSkein.mk T R A D := by
  obtain ⟨-, -, n, b, hb, hLb, hK⟩ := hL
  have hc := isCoreSystem_of_isBandFamily hb
  have hmem : ∀ i t, b i (t, 0) ∈ s '' C := fun i t => by
    rw [hK]
    exact ⟨i, t, rfl⟩
  have hcs : ∀ i t, b i (t, 0) = s (p (b i (t, 0))) := fun i t =>
    (eq_section_proj_of_mem_image hps (hmem i t)).1
  obtain ⟨hreg, h0⟩ := isRegularOver_of_zeroSection hps o hc hcs
  have hp := isSmoothlyFibred_of_isSectioned hfib hps
  obtain ⟨D, hD⟩ := exists_isShadowDiagram hp hc hreg
  obtain ⟨k, hk⟩ := hΦ n b L D hb hLb hreg hD
  refine ⟨D, k, ?_, hD.crossings_eq_empty hp hc hreg h0, hk⟩
  rw [hD.1]
  ext y
  constructor
  · rintro ⟨i, t, rfl⟩
    exact (eq_section_proj_of_mem_image hps (hmem i t)).2
  · intro hy
    have h1 : s y ∈ s '' C := ⟨y, hy, rfl⟩
    rw [hK] at h1
    obtain ⟨i, t, hit⟩ := h1
    exact ⟨i, t, by show p (b i (t, 0)) = y; rw [hit, hps.proj_section]⟩

/-- **The diagram of a framing in an `I`-bundle.**  For the projection of a smooth `I`-bundle
over a surface with its zero section, the diagram map sends the class of a framing of the copy
of a smooth multicurve `C` in the zero section to a unit multiple of the class of a diagram
without crossings on `C`. -/
theorem exists_surfaceDiagram_of_isFramingOf [T2Space M]
    (hE : Module.finrank ℝ E = 3) {p : M → F} {s : F → M}
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) (o : Manifold.Orientation I M)
    {R : Type*} [CommRing R] {A : Rˣ} {T : Set F → Prop}
    {Φ : SkeinModule o R A →ₗ[R] LoopSkein T R A (∅ : Set F)}
    (hΦ : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (L : FramedLink I M)
      (D : SurfaceDiagram (∅ : Set F)), IsBandFamily I b → (L : Set M) = bandSet b →
      IsRegularOver o p (fun i s => b i (s, 0)) Set.univ →
      IsShadowDiagram o p (fun i s => b i (s, 0)) D →
      ∃ k : ℤ, Φ (SkeinModule.mk o R A L) = (((-(A ^ 3)) ^ k : Rˣ) : R) • LoopSkein.mk T R A D)
    {C : Set F} {L : FramedLink I M} (hL : L.IsFramingOf (s '' C)) :
    ∃ (D : SurfaceDiagram (∅ : Set F)) (k : ℤ), D.carrier = C ∧ D.crossings = ∅ ∧
      Φ (SkeinModule.mk o R A L) = (((-(A ^ 3)) ^ k : Rˣ) : R) • LoopSkein.mk T R A D :=
  exists_surfaceDiagram_of_isSectioned hps.isSectioned o
    (isFibred_of_isIBundleWithZeroSection hE (by simp) hps o) hΦ hL

/-- A core system in the zero section none of whose shadows bounds a smooth disc: the
framed links on it are multiples of the chosen framing of the class of its shadow. -/
theorem coreSpan_le_span_range_aux [T2Space M] (hE : Module.finrank ℝ E = 3)
    {p : M → F} {s : F → M} (hps : IsSectioned I (𝓡∂ 2) p s)
    (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)
    {L : SmoothMulticurveClass F → FramedLink I M}
    (hL : ∀ c, ∃ C ∈ c, (L c).IsFramingOf (s '' C)) {n : ℕ} (c : Fin n → ℝ → M)
    (hc : IsCoreSystem I c) (hcs : ∀ i t, c i t = s (p (c i t)))
    (hd : ∀ i, ¬ BoundsSmoothDisk (Set.range fun t => p (c i t))) :
    coreSpan o R A c ≤ Submodule.span R (Set.range fun c => SkeinModule.mk o R A (L c)) := by
  have hCm : IsSmoothMulticurve (⋃ i, Set.range fun t => p (c i t)) := by
    refine ⟨n, fun i => Set.range fun t => p (c i t),
      fun i => ⟨isSmoothSimpleClosedCurve_shadow hps hc hcs i, hd i⟩, ?_, rfl⟩
    intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro y ⟨t, rfl⟩ ⟨t', ht'⟩
    refine hij (hc.2.2.2.1 i j t t' ?_).1
    rw [hcs i t, hcs j t']
    exact congrArg s ht'.symm
  obtain ⟨C', ⟨hC', hcl⟩, -, -, n', b', hb', hLb', hK⟩ :=
    hL (SmoothMulticurveClass.mk _ hCm)
  obtain ⟨Φ, hΦ1, hΦ0, hΦC⟩ := (SmoothMulticurveClass.mk_eq_mk_iff hCm hC').1 hcl.symm
  obtain ⟨hc1, heq⟩ := coreSpan_eq_of_isotopy hps o R A hc hcs Φ hΦ1 hΦ0
  have hc' := isCoreSystem_of_isBandFamily hb'
  have hU : (⋃ i, Set.range fun t => s (Φ (1, p (c i t))).2) =
      ⋃ j, Set.range fun t => b' j (t, 0) := by
    have h2 : (⋃ j, Set.range fun t => b' j (t, 0)) = s '' C' := by
      rw [hK]
      ext x
      simp only [Set.mem_iUnion, Set.mem_range, Set.mem_ofPred_eq]
    rw [h2, ← hΦC]
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨i, t, rfl⟩
      exact ⟨_, ⟨_, ⟨i, t, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨i, t, rfl⟩, rfl⟩, rfl⟩
      exact ⟨i, t, rfl⟩
  rw [heq, coreSpan_eq_of_iUnion_range_eq o R A hc1 hc' hU,
    coreSpan_eq_span_singleton o hE R A hb' (fun _ _ => rfl) hLb']
  exact Submodule.span_mono (Set.singleton_subset_iff.2 ⟨_, rfl⟩)

/-- **Cores in the zero section.**  The framed links on a core system in the zero
section are combinations of the chosen framings of the classes of smooth multicurves. -/
theorem coreSpan_le_span_range [T2Space M] (hE : Module.finrank ℝ E = 3)
    {p : M → F} {s : F → M} (hps : IsSectioned I (𝓡∂ 2) p s)
    (o : Manifold.Orientation I M) (hfib : IsFibred o p) (R : Type*) [CommRing R] (A : Rˣ)
    {L : SmoothMulticurveClass F → FramedLink I M}
    (hL : ∀ c, ∃ C ∈ c, (L c).IsFramingOf (s '' C)) :
    ∀ (n : ℕ) (c : Fin n → ℝ → M), IsCoreSystem I c → (∀ i t, c i t = s (p (c i t))) →
      coreSpan o R A c ≤ Submodule.span R (Set.range fun c => SkeinModule.mk o R A (L c)) := by
  intro n
  induction n with
  | zero =>
    intro c hc hcs
    exact coreSpan_le_span_range_aux hE hps o R A hL c hc hcs fun i => i.elim0
  | succ n ih =>
    intro c hc hcs
    by_cases hd : ∃ i, BoundsSmoothDisk (Set.range fun t => p (c i t))
    · obtain ⟨i₀, hi₀⟩ := hd
      obtain ⟨e, he, he', hball, hC⟩ := hi₀
      exact (coreSpan_le_of_chart_disc hE hps o hfib R A hc hcs i₀ he he' hball hC).trans
        (ih _ (hc.comp_injective Fin.succAbove_right_injective) fun j t => hcs _ t)
    · exact coreSpan_le_span_range_aux hE hps o R A hL c hc hcs fun i h => hd ⟨i, h⟩

/-- **The chosen framings span.** -/
theorem span_range_mk_eq_top [T2Space M] (hE : Module.finrank ℝ E = 3)
    {p : M → F} {s : F → M} (hps : IsSectioned I (𝓡∂ 2) p s)
    (o : Manifold.Orientation I M) (hfib : IsFibred o p) (R : Type*) [CommRing R] (A : Rˣ)
    {L : SmoothMulticurveClass F → FramedLink I M}
    (hL : ∀ c, ∃ C ∈ c, (L c).IsFramingOf (s '' C)) :
    Submodule.span R (Set.range fun c => SkeinModule.mk o R A (L c)) = ⊤ := by
  rw [eq_top_iff, ← simpleSpan_eq_top hfib R A, simpleSpan, Submodule.span_le]
  rintro _ ⟨L', ⟨n, b, hb, hLb, hreg, h0⟩, rfl⟩
  have hc := isCoreSystem_of_isBandFamily hb
  obtain ⟨hc', heq⟩ := coreSpan_eq_coreSpan_zeroSection hps hfib R A hc hreg h0
  have h1 := mk_mem_coreSpan o R A hb hLb
  rw [heq] at h1
  exact coreSpan_le_span_range hE hps o hfib R A hL n _ hc'
    (fun i t => by rw [hps.proj_section]) h1

end Skein.Fibred
