/-
Framed links beside a fixed relative framed link: the map of Kauffman bracket skein modules they
induce, and two framings of the closed components of a relative framed link.
-/
import Canon.Lemmas.Skein.Relative.Directed
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.CoreTwist
import Canon.Lemmas.Skein.OpensRestrict
import Canon.Lemmas.Skein.Relative.Classes
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Box
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Framed links beside a fixed relative framed link

Let `W` be an oriented manifold with a region `N` and framed points `ξ` on the boundary of `N`,
and let `b₀`, `a` parametrise the closed bands and the rectangles of a relative framed link, the
*rest*.  Let `j : M → W` be a smooth injective orientation-preserving map of an oriented manifold
`M` whose range lies in the interior of `N` and misses the rest; the case in view is the
inclusion of an open subset of the interior of `N`.  Then `j` carries the framed links of `M` to
closed components that can be added to the rest (`Skein.IsRelLinkParam.isRelLink_image_union`),
compatibly with isotopies and with the two Kauffman bracket skein relations.  So the closed
components of a relative framed link can be treated inside the skein module of the complement of
the other components.

## Main statements

* `Skein.IsRelLinkParam.isRelSkeinTriple_image_union`: a skein triple of `M` gives a skein triple
  of relative framed links.
* `Skein.Directed.RelSkeinModule.exists_unionRest`: a linear map from the skein module of `M` to the
  relative skein module sends the class of every framed link `L` to the class of
  `j '' L ∪ (bandSet b₀ ∪ arcSet a)`.
* `Skein.Directed.RelSkeinModule.exists_unionArcs_opens`: the case of an open subset `U` of the
  interior of `N` which misses the rectangles, with the rectangles alone as the rest.
* `Skein.IsRelLinkParam.exists_zpow_smul_mk_eq_of_core_eq`: two relative framed links with the
  same rectangles whose closed bands have the same cores have classes that differ by a power of
  `-A³`.
-/

open Set Function
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M]
  {o : Manifold.Orientation I W} {o' : Manifold.Orientation I' M}
  {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W} {n₀ m : ℕ} {b₀ : Fin n₀ → ℝ × ℝ → W}
  {a : Fin m → ℝ × ℝ → W}

/-! ### The skein relation -/

/-- A skein triple of framed links gives a skein triple of the relative framed links made of
their images beside a fixed relative framed link: here `j` is a smooth injective
orientation-preserving map whose range lies in the interior of the region and misses the fixed
link. -/
theorem IsRelLinkParam.isRelSkeinTriple_image_union (h₀ : IsRelLinkParam I N ξ b₀ a) {j : M → W}
    (hj : ContMDiff I' I ∞ j) (hinj : Injective j) (ho : o'.Preserves o j)
    (hN : range j ⊆ interior N) (hdisj : Disjoint (range j) (bandSet b₀ ∪ arcSet a))
    {Lp L0 Li : FramedLink I' M} (h : IsSkeinTriple o' Lp L0 Li) :
    Directed.IsRelSkeinTriple o N ξ (j '' (Lp : Set M) ∪ (bandSet b₀ ∪ arcSet a))
      (j '' (L0 : Set M) ∪ (bandSet b₀ ∪ arcSet a))
      (j '' (Li : Set M) ∪ (bandSet b₀ ∪ arcSet a)) := by
  obtain ⟨φ, hφ, ⟨n, b, hb, hLb, hover, hunder⟩, e1, e2, e3, e4, e5⟩ := h
  refine ⟨h₀.isRelLink_image_union hj hinj ho hN hdisj L0,
    h₀.isRelLink_image_union hj hinj ho hN hdisj Li, j ∘ φ, hφ.comp hj hinj ho, ?_,
    ⟨n + n₀, m, Fin.append (fun i p => j (b i p)) b₀, a,
      h₀.append_bands (hb.comp_of_preserves hj hinj ho) (fun i s t _ => hN ⟨_, rfl⟩) ?_, ?_,
      Or.inl (hover.comp_append j b₀), Or.inl (hunder.comp_append j b₀)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [image_comp]
    exact (image_subset_range _ _).trans hN
  · rw [bandSet_comp]
    exact hdisj.mono_left (image_subset_range _ _)
  · rw [bandSet_append, bandSet_comp, union_assoc, hLb]
  · rw [image_comp, image_comp, image_union_inter_image hinj hdisj, e1]
  · rw [image_comp, image_comp, image_union_inter_image hinj hdisj, e2]
  · rw [image_comp, image_comp, image_union_inter_image hinj hdisj, e3]
  · rw [image_comp, image_union_diff_image hinj hdisj, image_union_diff_image hinj hdisj, e4]
  · rw [image_comp, image_union_diff_image hinj hdisj, image_union_diff_image hinj hdisj, e5]

/-! ### The map of skein modules -/

/-- **Closed components beside a fixed relative framed link.**  Let `b₀`, `a` parametrise a
relative framed link in the region `N` and let `j : M → W` be a smooth injective
orientation-preserving map whose range lies in the interior of `N` and misses this link.  Then
some linear map from the Kauffman bracket skein module of `M` to the relative skein module sends
the class of every framed link `L` of `M` to the class of `j '' L` together with the given
link. -/
theorem Directed.RelSkeinModule.exists_unionRest (R : Type*) [CommRing R] (A : Rˣ) {j : M → W}
    (hj : ContMDiff I' I ∞ j) (hinj : Injective j) (ho : o'.Preserves o j)
    (h₀ : IsRelLinkParam I N ξ b₀ a) (hdisj : Disjoint (range j) (bandSet b₀ ∪ arcSet a))
    (hN : range j ⊆ interior N) :
    ∃ f : SkeinModule o' R A →ₗ[R] Directed.RelSkeinModule o N ξ R A, ∀ L : FramedLink I' M,
      f (SkeinModule.mk o' R A L) =
        Directed.RelSkeinModule.mk o N ξ R A (j '' (L : Set M) ∪ (bandSet b₀ ∪ arcSet a)) := by
  refine ⟨SkeinModule.lift o' R A
    (fun L => Directed.RelSkeinModule.mk o N ξ R A (j '' (L : Set M) ∪ (bandSet b₀ ∪ arcSet a)))
    ?_ ?_ ?_, fun L => SkeinModule.lift_mk ..⟩
  · intro L L₁ h
    exact FramedLink.IsotopicB.map_eq
      (f := fun K : FramedLink I' M =>
        Directed.RelSkeinModule.mk o N ξ R A (j '' (K : Set M) ∪ (bandSet b₀ ∪ arcSet a)))
      (fun _ _ hK => Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o N ξ R A
        (h₀.relIsotopic_image_union hj hinj ho hN hdisj hK)) h
  · intro Lp L0 Li h
    exact Directed.RelSkeinModule.mk_eq_of_isRelSkeinTriple o N ξ R A
      (h₀.isRelSkeinTriple_image_union hj hinj ho hN hdisj h)
  · intro L L₁ h
    exact Directed.RelSkeinModule.mk_eq_of_isRelTrivialUnion o N ξ R A
      (h₀.isRelTrivialUnion_image_union hj hinj ho hN hdisj h)

/-! ### The rectangles alone as the rest -/

/-- The rectangles of a relative framed link sweep out a compact set. -/
theorem IsRelLinkParam.isCompact_arcSet {n : ℕ} {b : Fin n → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) : IsCompact (arcSet a) := by
  have he : arcSet a = ⋃ j, a j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    ext x
    simp only [arcSet, mem_ofPred_eq, mem_iUnion, mem_image, mem_prod, mem_Icc, Prod.exists]
    constructor
    · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
      exact ⟨j, s, t, ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩, rfl⟩
    · rintro ⟨j, s, t, ⟨⟨hs0, hs1⟩, ht⟩, rfl⟩
      exact ⟨j, s, t, hs0, hs1, abs_le.2 ht, rfl⟩
  rw [he]
  exact isCompact_iUnion fun j =>
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (h.2.2.1 j).continuousOn

/-- The rectangles of a relative framed link sweep out a closed set. -/
theorem IsRelLinkParam.isClosed_arcSet {n : ℕ} {b : Fin n → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) : IsClosed (arcSet a) :=
  h.isCompact_arcSet.isClosed

/-- **Closed components beside the rectangles of a relative framed link.**  Let `b`, `a`
parametrise a relative framed link in the region `N` and let `U` be an open subset of the
interior of `N` which misses the rectangles `a`.  Then some linear map from the Kauffman bracket
skein module of `U` to the relative skein module sends the class of every framed link `L` of `U`
to the class of `L` together with the rectangles. -/
theorem Directed.RelSkeinModule.exists_unionArcs_opens (o : Manifold.Orientation I W) (R : Type*)
    [CommRing R] (A : Rˣ) {n : ℕ} {b : Fin n → ℝ × ℝ → W} (h : IsRelLinkParam I N ξ b a)
    {U : TopologicalSpace.Opens W} (hU : (U : Set W) ⊆ interior N \ arcSet a) :
    ∃ f : SkeinModule (o.restrictOpens U) R A →ₗ[R] Directed.RelSkeinModule o N ξ R A,
      ∀ L : FramedLink I U, f (SkeinModule.mk (o.restrictOpens U) R A L) =
        Directed.RelSkeinModule.mk o N ξ R A (Subtype.val '' (L : Set U) ∪ arcSet a) := by
  -- the rectangles alone are a relative framed link
  have he : bandSet (fun i : Fin 0 => i.elim0 : Fin 0 → ℝ × ℝ → W) = ∅ := by
    ext x
    simp only [bandSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨i, -⟩
    exact i.elim0
  have h₀ : IsRelLinkParam I N ξ (fun i : Fin 0 => i.elim0) a :=
    ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
      fun i => i.elim0, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun i => i.elim0, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩
  have hrange : range (Subtype.val : U → W) = (U : Set W) := Subtype.range_coe
  obtain ⟨f, hf⟩ := Directed.RelSkeinModule.exists_unionRest (o := o) (o' := o.restrictOpens U) R A
    (j := (Subtype.val : U → W)) contMDiff_subtype_val Subtype.val_injective
    (o.restrictOpens_preserves U) h₀
    (by
      rw [hrange, he, empty_union]
      exact disjoint_left.2 fun x hx hxa => (hU hx).2 hxa)
    (by
      rw [hrange]
      exact fun x hx => (hU hx).1)
  refine ⟨f, fun L => ?_⟩
  rw [hf, he, empty_union]

/-! ### Two framings of the closed cores -/

/-- **Two framings of the closed cores of a relative framed link.**  Let `W` be an oriented
three-manifold and let `b`, `a` and `b'`, `a` parametrise two relative framed links with the same
rectangles `a` whose closed bands `b i` and `b' i` have the same cores.  Then in the relative
Kauffman bracket skein module the class of the second link is a power of `-A³` times the class
of the first. -/
theorem IsRelLinkParam.exists_zpow_smul_mk_eq_of_core_eq (o : Manifold.Orientation I W)
    (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R] (A : Rˣ) {n : ℕ}
    {b b' : Fin n → ℝ × ℝ → W} (h : IsRelLinkParam I N ξ b a) (h' : IsRelLinkParam I N ξ b' a)
    (hcore : ∀ i s, b' i (s, 0) = b i (s, 0)) :
    ∃ z : ℤ, Directed.RelSkeinModule.mk o N ξ R A (bandSet b' ∪ arcSet a) =
      (((-(A ^ 3)) ^ z : Rˣ) : R) • Directed.RelSkeinModule.mk o N ξ R A
        (bandSet b ∪ arcSet a) := by
  -- the complement of the rectangles in the interior of the region
  let U : TopologicalSpace.Opens W :=
    ⟨interior N \ arcSet a, isOpen_interior.sdiff h.isClosed_arcSet⟩
  have hU : ∀ {c : Fin n → ℝ × ℝ → W}, IsRelLinkParam I N ξ c a →
      ∀ i s t, |t| ≤ 1 → c i (s, t) ∈ U := by
    rintro c hc i s t ht
    refine ⟨hc.2.1 i s t ht, ?_⟩
    rintro ⟨j, s', t', hs0, hs1, ht', he⟩
    exact hc.2.2.2.2.2.1 i j s t ht (s', t') ⟨⟨hs0, hs1⟩, abs_le.1 ht'⟩ he.symm
  -- the closed bands as bands of the complement
  obtain ⟨c, hc, hcb⟩ := h.1.exists_opens (U := U) (hU h)
  obtain ⟨c', hc', hcb'⟩ := h'.1.exists_opens (U := U) (hU h')
  have h0 : |(0 : ℝ)| ≤ 1 := by rw [abs_zero]; exact zero_le_one
  have hcore' : ∀ i s, c' i (s, 0) = c i (s, 0) := fun i s =>
    Subtype.ext (by rw [hcb' i s 0 h0, hcb i s 0 h0, hcore])
  let K : FramedLink I U := ⟨bandSet c, n, c, hc, rfl⟩
  let K' : FramedLink I U := ⟨bandSet c', n, c', hc', rfl⟩
  have hK : (K : Set U) = bandSet c := rfl
  have hK' : (K' : Set U) = bandSet c' := rfl
  obtain ⟨z, hz⟩ := Skein.exists_zpow_smul_mk_eq_of_core_eq (o.restrictOpens U) hE R A hc hc'
    hcore' hK hK'
  obtain ⟨f, hf⟩ := Directed.RelSkeinModule.exists_unionArcs_opens o R A h (U := U) fun _ hx => hx
  refine ⟨z, ?_⟩
  have key := congrArg f hz
  have e : Subtype.val '' bandSet c = bandSet b := image_val_bandSet hcb
  have e' : Subtype.val '' bandSet c' = bandSet b' := image_val_bandSet hcb'
  rw [map_smul, hf, hf, hK, hK', e, e'] at key
  exact key

end Skein
