/-
The closed components of a relative framed link over a surface: cores in the zero section
without trivial components.
-/
import Canon.Lemmas.Skein.Relative.UnionRest
import Canon.Lemmas.Skein.Fibred.RestrictOpens
import Canon.Lemmas.Skein.Fibred.Multicurve
import Canon.Lemmas.Surface.SmoothDiskOpens

/-!
# The closed components of a relative framed link over a surface

Let `p : W → F` be a fibred map from an oriented three-manifold to a surface with boundary, with
a section `s`, and let `b`, `a` parametrise a relative framed link of `W` whose closed bands lie
over the complement `V` of the shadow of its rectangles.  The part of `W` over `V` is again
fibred over `V` with a section, so its Kauffman bracket skein module is spanned by framings of
smooth multicurves of `V` read in the zero section.  Adding the rectangles, the class of the
relative framed link is a combination of classes of relative framed links with the same
rectangles whose closed bands have their cores in the zero section, no shadow of a closed core
bounding a smooth disc of the surface.

## Main results

* `Skein.Fibred.exists_isCoreSystem_zeroSection_of_curves`: disjoint smooth simple closed curves
  of the base, read in the zero section, form a core system with these shadows.
* `Skein.RelFibred.mk_mem_span_closed_zeroSection`: the closed components of a relative framed
  link in the zero section, without trivial components.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.Fibred

open Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- Pairwise disjoint smooth simple closed curves of the base, read in the zero section, form a
core system, whose curves have the given curves as shadows. -/
theorem exists_isCoreSystem_zeroSection_of_curves {p : M → F} {s : F → M}
    (hps : IsSectioned I (𝓡∂ 2) p s) {n : ℕ} {K : Fin n → Set F}
    (hK : ∀ i, IsSmoothSimpleClosedCurve (K i)) (hdisj : Pairwise (Function.onFun Disjoint K)) :
    ∃ c : Fin n → ℝ → M, IsCoreSystem I c ∧ (∀ i t, c i t = s (p (c i t))) ∧
      ∀ i, (range fun t => p (c i t)) = K i := by
  choose γ hγ hper hinj hsimple hint hrange using hK
  have hs : ContMDiff (𝓡∂ 2) I ∞ s := hps.contMDiff_section
  have hp : ContMDiff I (𝓡∂ 2) ∞ p := hps.contMDiff_proj
  refine ⟨fun i t => s (γ i t), ⟨fun i => hs.comp (hγ i),
    fun i t => congrArg s (hper i t), fun i t => ?_, fun i j t t' h => ?_,
    fun i t => hps.isInteriorPoint_section (hint i t)⟩,
    fun i t => congrArg s (hps.proj_section _).symm, fun i => ?_⟩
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
      have h2 : γ i t ∈ K i := by rw [← hrange i]; exact mem_range_self t
      have h3 : γ i t ∈ K j := by rw [h1, ← hrange j]; exact mem_range_self t'
      exact disjoint_left.1 (hdisj hne) h2 h3
    subst hij
    exact ⟨rfl, hsimple i t t' h1⟩
  · rw [← hrange i]
    exact congrArg range (funext fun t => hps.proj_section _)

end Skein.Fibred

namespace Skein.RelFibred

open Skein.Fibred Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- **The closed components in the zero section.**  Let `p : W → F` be a fibred map from an
oriented three-manifold to a surface, with a section `s`, and let `b`, `a` parametrise a
relative framed link of `W` whose framed points lie over points of the boundary of the surface
and whose closed bands lie over the complement of the shadow of the rectangles.  Then its class
in the relative skein module is a combination of classes of relative framed links with the same
rectangles `a` and closed bands `b'` such that the cores of the `b'` lie in the zero section,
the shadow of no core bounds a smooth disc of the surface, and the bands `b'` again lie over the
complement of the shadow of the rectangles. -/
theorem mk_mem_span_closed_zeroSection (hE : Module.finrank ℝ E = 3) {p : W → F} {s : F → W}
    (hps : IsSectioned I (𝓡∂ 2) p s) (o : Manifold.Orientation I W) (hfib : IsFibred o p)
    (R : Type*) [CommRing R] (A : Rˣ) {k : ℕ} {ξ : Fin k → ℝ → W} {n m : ℕ}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I univ ξ b a)
    (hbd : ∀ i, ¬ (𝓡∂ 2).IsInteriorPoint (p (ξ i 0)))
    (hover : ∀ i σ t, |t| ≤ 1 → p (b i (σ, t)) ∉ p '' arcSet a) :
    Directed.RelSkeinModule.mk o univ ξ R A (bandSet b ∪ arcSet a) ∈ Submodule.span R
      {x | ∃ (n' : ℕ) (b' : Fin n' → ℝ × ℝ → W), IsRelLinkParam I univ ξ b' a ∧
        (∀ i σ, b' i (σ, 0) = s (p (b' i (σ, 0)))) ∧
        (∀ i, ¬ BoundsSmoothDisk (range fun σ => p (b' i (σ, 0)))) ∧
        (∀ i σ t, |t| ≤ 1 → p (b' i (σ, t)) ∉ p '' arcSet a) ∧
        x = Directed.RelSkeinModule.mk o univ ξ R A (bandSet b' ∪ arcSet a)} := by
  have hpc : Continuous p := hps.contMDiff_proj.continuous
  have hcl : IsClosed (p '' arcSet a) := (h.isCompact_arcSet.image hpc).isClosed
  -- the part of the manifold over the complement of the shadow of the rectangles
  let V : TopologicalSpace.Opens F := ⟨(p '' arcSet a)ᶜ, hcl.isOpen_compl⟩
  let U : TopologicalSpace.Opens W := ⟨p ⁻¹' (p '' arcSet a)ᶜ, hcl.isOpen_compl.preimage hpc⟩
  let p' : U → V := fun x => ⟨p x, x.2⟩
  have hsV : ∀ y : V, s y ∈ U := fun y => by
    change p (s y) ∈ (p '' arcSet a)ᶜ
    rw [hps.proj_section]
    exact y.2
  let s' : V → U := fun y => ⟨s y, hsV y⟩
  have hps' : IsSectioned I (𝓡∂ 2) p' s' := hps.restrict_opens (fun _ => rfl) fun _ => rfl
  have hfib' : IsFibred (o.restrictOpens U) p' := hfib.restrict_opens (fun _ => rfl) fun _ hx => hx
  have hUa : (U : Set W) ⊆ interior univ \ arcSet a := fun x hx =>
    ⟨by rw [interior_univ]; exact mem_univ x, fun hxa => hx ⟨x, hxa, rfl⟩⟩
  obtain ⟨f, hf⟩ := Directed.RelSkeinModule.exists_unionArcs_opens o R A h hUa
  -- every point outside `V` is joined outside `V` to a boundary point of the surface
  have hV : ∀ x : F, x ∉ V → ∃ S : Set F, IsPreconnected S ∧ x ∈ S ∧ (∀ z ∈ S, z ∉ V) ∧
      ∃ y ∈ S, ¬ (𝓡∂ 2).IsInteriorPoint y := by
    intro x hx
    obtain ⟨_, ⟨j, σ, t, hσ0, hσ1, ht, rfl⟩, rfl⟩ := not_not.1 hx
    have hrect : IsPreconnected (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
      ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).isPreconnected
    have hsub : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j q ∈ arcSet a := fun q hq =>
      ⟨j, q.1, q.2, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩
    refine ⟨p '' (a j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)),
      (hrect.image _ (h.2.2.1 j).continuousOn).image _ hpc.continuousOn,
      ⟨_, ⟨(σ, t), ⟨⟨hσ0, hσ1⟩, abs_le.1 ht⟩, rfl⟩, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ hz
      exact hz ⟨_, hsub q hq, rfl⟩
    · obtain ⟨i, _, hi⟩ := h.2.2.2.2.2.2.2.1 j
      have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
      refine ⟨p (a j (0, 0)), ⟨_, ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, h0⟩, rfl⟩, rfl⟩, ?_⟩
      rw [(hi 0 h0).1, neg_zero]
      exact hbd i
  -- the closed bands form a framed link of the part over `V`
  obtain ⟨c, hc, hcb⟩ := h.1.exists_opens (U := U) fun i σ t ht => hover i σ t ht
  let K : FramedLink I U := ⟨bandSet c, n, c, hc, rfl⟩
  have hK : (K : Set U) = bandSet c := rfl
  -- a framing for every class of multicurves of `V`
  have hex : ∀ cl : SmoothMulticurveClass V, ∃ L : FramedLink I U,
      (∃ C ∈ cl, L.IsFramingOf (s' '' C)) ∧ ∃ (n' : ℕ) (b' : Fin n' → ℝ × ℝ → U),
        IsBandFamily I b' ∧ (L : Set U) = bandSet b' ∧
        (∀ i σ, b' i (σ, 0) = s' (p' (b' i (σ, 0)))) ∧
        ∀ i, ¬ BoundsSmoothDisk (range fun σ => p' (b' i (σ, 0))) := by
    intro cl
    obtain ⟨⟨C, hC⟩, rfl⟩ := Quot.exists_rep cl
    obtain ⟨n', K', hK', hdisj, hCK⟩ := id hC
    obtain ⟨c₀, hc₀, hc₀s, hc₀K⟩ :=
      exists_isCoreSystem_zeroSection_of_curves hps' (fun i => (hK' i).1) hdisj
    obtain ⟨b', hb', hbc⟩ := hc₀.exists_isBandFamily hE
    refine ⟨⟨bandSet b', n', b', hb', rfl⟩,
      ⟨C, ⟨hC, rfl⟩, inferInstance, inferInstance, n', b', hb', rfl, ?_⟩,
      n', b', hb', rfl, fun i σ => ?_, fun i => ?_⟩
    · rw [hCK]
      ext x
      simp only [mem_image, mem_iUnion, mem_ofPred_eq, hbc]
      constructor
      · rintro ⟨y, ⟨i, hy⟩, rfl⟩
        rw [← hc₀K i] at hy
        obtain ⟨σ, rfl⟩ := hy
        exact ⟨i, σ, hc₀s i σ⟩
      · rintro ⟨i, σ, rfl⟩
        exact ⟨p' (c₀ i σ), ⟨i, by rw [← hc₀K i]; exact mem_range_self σ⟩, (hc₀s i σ).symm⟩
    · rw [hbc]
      exact hc₀s i σ
    · simp only [hbc]
      rw [hc₀K i]
      exact (hK' i).2
  choose L hL hLb using hex
  have hspan := span_range_mk_eq_top hE hps' (o.restrictOpens U) hfib' R A hL
  have hmem : SkeinModule.mk (o.restrictOpens U) R A K ∈
      Submodule.span R (range fun cl => SkeinModule.mk (o.restrictOpens U) R A (L cl)) := by
    rw [hspan]
    exact Submodule.mem_top
  have h2 := Submodule.mem_map_of_mem (f := f) hmem
  have e : Subtype.val '' bandSet c = bandSet b := image_val_bandSet hcb
  rw [Submodule.map_span, hf, hK, e] at h2
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨_, ⟨cl, rfl⟩, rfl⟩
  obtain ⟨n', b', hb', hLb', hsec, hdisc⟩ := hLb cl
  have hmemU : ∀ i q, p (b' i q : W) ∉ p '' arcSet a := fun i q => (b' i q).2
  refine ⟨n', fun i q => (b' i q : W), ⟨hb'.subtype_val, fun _ _ _ _ => ?_, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1, fun i j σ t _ q hq he => ?_, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2⟩, fun i σ => congrArg Subtype.val (hsec i σ), fun i hD => ?_,
    fun i σ t _ => hmemU i (σ, t), ?_⟩
  · rw [interior_univ]
    exact mem_univ _
  · exact hmemU i (σ, t)
      ⟨a j q, ⟨j, q.1, q.2, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩, congrArg p he.symm⟩
  · refine hdisc i (BoundsSmoothDisk.of_image_val ?_ hV)
    have h3 : Subtype.val '' (range fun σ => p' (b' i (σ, 0))) =
        range fun σ => p (b' i (σ, 0) : W) := by
      rw [← range_comp]
      rfl
    rw [h3]
    exact hD
  · rw [hf, hLb']
    have h3 : Subtype.val '' bandSet b' = bandSet fun i q => (b' i q : W) :=
      (bandSet_comp Subtype.val b').symm
    rw [h3]

end Skein.RelFibred
