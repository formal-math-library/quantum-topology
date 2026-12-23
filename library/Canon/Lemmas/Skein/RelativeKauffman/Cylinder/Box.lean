/-
Closed components of a relative link of the cylinder inside a box.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Defs
import Canon.Lemmas.Skein.RelativeKauffman.Basic
import Canon.Lemmas.Skein.Kauffman.Spanning
import Canon.Lemmas.Skein.Kauffman.Basic
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.BallCompress

/-!
# Closed components in a box

If some closed components of a relative link of the cylinder lie in an open box whose closure
the rest of the link misses, then, in the relative Kauffman skein module divided by the relations
removing a trivial component, the class of the link is a multiple of the class of the link
without these components.

The proof sends `ℝ³` onto a small open cube inside the box by an orientation-preserving
embedding `ψ`.  The assignment `C ↦ ψ(C) ∪ L`, for framed links `C` of `ℝ³` and the rest `L` of
the link, respects isotopy and the three relations, so it induces a linear map from the Kauffman
skein module of `ℝ³` to the relative module modulo trivial components.
In the former every class is a multiple of the class of the empty link.  The closed components
are first shrunk into the small cube by homotheties about the centre of the box, an isotopy of
relative links.

## Main results

* `Skein.IsRelLinkParam.append_bands`, `Skein.IsRelLinkParam.relIsotopic_of_band_family`: closed
  bands added to a relative link, and families of them.
* `Skein.IsRelLinkParam.isRelLink_image_union`, `relIsotopic_image_union`,
  `isRelKauffmanQuadruple_image_union`, `isRelFramingTwist_image_union`,
  `isRelTrivialUnion_image_union`: framed links, their isotopies and their relations under an
  orientation-preserving embedding into the interior of the region, beside a relative link.
* `Skein.Directed.RelKauffmanSkeinModule.mk_add_mk_eq`, `mk_eq_smul_mk`,
  `mkQ_mk_eq_of_isRelTrivialUnion`: the relations of the relative module.
* `Skein.IsRelLinkParam.exists_linearMap_image_union`: the linear map `[C] ↦ [ψ(C) ∪ L]`.
* `Skein.RelKauffmanCylinder.boxMap`: the map of `ℝ³` onto a small open cube.
* `Skein.RelKauffmanCylinder.exists_smul_of_box`: closed components in a box.
-/

open scoped Manifold ContDiff Topology

open Set Function

noncomputable section

namespace Skein

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W} {n m : ℕ}
  {b : Fin n → ℝ × ℝ → W} {a₀ : Fin m → ℝ × ℝ → W}

/-- Closed bands in the interior of the region which miss a relative link may be added to it: put
in front of the annuli of a parametrisation of the link they give a parametrisation of a relative
link. -/
theorem IsRelLinkParam.append_bands (h : IsRelLinkParam I N ξ b a₀) {n' : ℕ}
    {c : Fin n' → ℝ × ℝ → W} (hc : IsBandFamily I c)
    (hcN : ∀ i s t, |t| ≤ 1 → c i (s, t) ∈ interior N)
    (hd : Disjoint (bandSet c) (bandSet b ∪ arcSet a₀)) :
    IsRelLinkParam I N ξ (Fin.append c b) a₀ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨hc.append h1 (hd.mono_right subset_union_left), fun i s t ht => ?_, h3, h4, h5,
    fun i j s t ht p hp => ?_, h7, h8, h9⟩
  · induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact hcN i s t ht
    | right i =>
      rw [Fin.append_right]
      exact h2 i s t ht
  · induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      intro heq
      exact Set.disjoint_left.1 hd ⟨i, s, t, ht, rfl⟩
        (Or.inr ⟨j, p.1, p.2, hp.1.1, hp.1.2, abs_le.2 hp.2, heq.symm⟩)
    | right i =>
      rw [Fin.append_right]
      exact h6 i j s t ht p hp

/-- A smooth family of closed bands in the interior of the region which miss a relative link for
all times in `[0, 1]` is an isotopy of relative links, the link itself being kept fixed. -/
theorem IsRelLinkParam.relIsotopic_of_band_family (h : IsRelLinkParam I N ξ b a₀) {n' : ℕ}
    {F : ℝ → Fin n' → ℝ × ℝ → W}
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => F q.1 i q.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (F u))
    (hFN : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, |t| ≤ 1 → F u i (s, t) ∈ interior N)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, Disjoint (bandSet (F u)) (bandSet b ∪ arcSet a₀)) :
    Directed.RelBandIsotopic I N ξ (bandSet (F 0) ∪ (bandSet b ∪ arcSet a₀))
      (bandSet (F 1) ∪ (bandSet b ∪ arcSet a₀)) := by
  refine ⟨n' + n, m, fun u => Fin.append (F u) b, fun _ => a₀,
    contMDiff_bands_append (F' := fun _ => b) hF (contMDiff_bands_const h.1), fun j => ?_,
    fun u hu => h.append_bands (hband u hu) (hFN u hu) (hd u hu), ?_, ?_⟩
  · exact (h.2.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2
  · rw [bandSet_append, union_assoc]
  · rw [bandSet_append, union_assoc]

end General

section Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M]
  {o : Manifold.Orientation I' M} {o' : Manifold.Orientation I W}
  {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W} {n m : ℕ} {b : Fin n → ℝ × ℝ → W}
  {a₀ : Fin m → ℝ × ℝ → W} {j : M → W}

/-- The image of a framed link under an orientation-preserving embedding into the interior of the
region, beside a relative link which misses the range of the embedding, adds closed bands to the
relative link. -/
theorem IsRelLinkParam.exists_image_union (h : IsRelLinkParam I N ξ b a₀)
    (hj : ContMDiff I' I ∞ j) (hinj : Injective j) (ho : o.Preserves o' j)
    (hjN : range j ⊆ interior N) (hd : Disjoint (range j) (bandSet b ∪ arcSet a₀))
    (C : FramedLink I' M) :
    ∃ (n' : ℕ) (b' : Fin n' → ℝ × ℝ → W), IsRelLinkParam I N ξ b' a₀ ∧
      j '' (C : Set M) ∪ (bandSet b ∪ arcSet a₀) = bandSet b' ∪ arcSet a₀ := by
  obtain ⟨n', c, hc, hCc⟩ := C.exists_bands
  have hCc : (C : Set M) = bandSet c := hCc
  refine ⟨n' + n, Fin.append (fun i p => j (c i p)) b,
    h.append_bands (hc.comp_of_preserves hj hinj ho) (fun i s t _ => hjN ⟨_, rfl⟩) ?_, ?_⟩
  · rw [bandSet_comp]
    exact hd.mono_left (image_subset_range _ _)
  · rw [bandSet_append, bandSet_comp, union_assoc, hCc]

/-- The image of a framed link under an orientation-preserving embedding into the interior of the
region, beside a relative link which misses the range of the embedding, is a relative link. -/
theorem IsRelLinkParam.isRelLink_image_union (h : IsRelLinkParam I N ξ b a₀)
    (hj : ContMDiff I' I ∞ j) (hinj : Injective j) (ho : o.Preserves o' j)
    (hjN : range j ⊆ interior N) (hd : Disjoint (range j) (bandSet b ∪ arcSet a₀))
    (C : FramedLink I' M) :
    Directed.IsRelLink I N ξ (j '' (C : Set M) ∪ (bandSet b ∪ arcSet a₀)) := by
  obtain ⟨n', b', h', hset⟩ := h.exists_image_union hj hinj ho hjN hd C
  exact ⟨n', m, b', a₀, h', hset⟩

/-- An isotopy of bands of framed links gives an isotopy of the relative links made of their
images beside a fixed relative link. -/
theorem IsRelLinkParam.relIsotopic_image_union (h : IsRelLinkParam I N ξ b a₀)
    (hj : ContMDiff I' I ∞ j) (hinj : Injective j) (ho : o.Preserves o' j)
    (hjN : range j ⊆ interior N) (hd : Disjoint (range j) (bandSet b ∪ arcSet a₀))
    {C C₁ : FramedLink I' M} (hiso : C.BandIsotopic C₁) :
    Directed.RelBandIsotopic I N ξ (j '' (C : Set M) ∪ (bandSet b ∪ arcSet a₀))
      (j '' (C₁ : Set M) ∪ (bandSet b ∪ arcSet a₀)) := by
  obtain ⟨n', F, hF, hband, e0, e1⟩ := hiso
  have key := h.relIsotopic_of_band_family (F := fun u i p => j (F u i p))
    (fun i => hj.comp (hF i)) (fun u hu => (hband u hu).comp_of_preserves hj hinj ho)
    (fun u hu i s t _ => hjN ⟨_, rfl⟩) (fun u hu => by
      rw [bandSet_comp]
      exact hd.mono_left (image_subset_range _ _))
  simp only [bandSet_comp] at key
  rw [e0, e1]
  exact key

/-- Isotopic framed links have images beside a fixed relative link in one isotopy class of
relative links. -/
theorem IsRelLinkParam.quot_mk_image_union_eq (h : IsRelLinkParam I N ξ b a₀)
    (hj : ContMDiff I' I ∞ j) (hinj : Injective j) (ho : o.Preserves o' j)
    (hjN : range j ⊆ interior N) (hd : Disjoint (range j) (bandSet b ∪ arcSet a₀))
    {C C₁ : FramedLink I' M} (hiso : C.IsotopicB C₁) :
    (Quot.mk _ ⟨_, h.isRelLink_image_union hj hinj ho hjN hd C⟩ : Directed.RelLinkClass I N ξ) =
      Quot.mk _ ⟨_, h.isRelLink_image_union hj hinj ho hjN hd C₁⟩ := by
  induction hiso with
  | rel S T hST =>
    exact Quot.sound (Relation.EqvGen.rel _ _ (h.relIsotopic_image_union hj hinj ho hjN hd hST))
  | refl S => rfl
  | symm S T _ ih => exact ih.symm
  | trans S T V _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A Kauffman quadruple of framed links gives a Kauffman quadruple of the relative links made of
their images beside a fixed relative link. -/
theorem IsRelLinkParam.isRelKauffmanQuadruple_image_union (h : IsRelLinkParam I N ξ b a₀)
    (hj : ContMDiff I' I ∞ j) (hinj : Injective j) (ho : o.Preserves o' j)
    (hjN : range j ⊆ interior N) (hd : Disjoint (range j) (bandSet b ∪ arcSet a₀))
    {Lp Lm L0 Li : FramedLink I' M} (hq : IsKauffmanQuadruple o Lp Lm L0 Li) :
    Directed.IsRelKauffmanQuadruple o' N ξ (j '' (Lp : Set M) ∪ (bandSet b ∪ arcSet a₀))
      (j '' (Lm : Set M) ∪ (bandSet b ∪ arcSet a₀)) (j '' (L0 : Set M) ∪ (bandSet b ∪ arcSet a₀))
      (j '' (Li : Set M) ∪ (bandSet b ∪ arcSet a₀)) := by
  obtain ⟨φ, hφ, ⟨n₁, b₁, hb₁, hLb₁, hover, hunder⟩, ⟨n₂, b₂, hb₂, hLb₂, hover', hunder'⟩,
    e1, e2, e3, e4, e5, e6, e7⟩ := hq
  have hdb : ∀ {n' : ℕ} (c : Fin n' → ℝ × ℝ → M),
      Disjoint (bandSet fun i p => j (c i p)) (bandSet b ∪ arcSet a₀) := fun c => by
    rw [bandSet_comp]
    exact hd.mono_left (image_subset_range _ _)
  refine ⟨h.isRelLink_image_union hj hinj ho hjN hd L0,
    h.isRelLink_image_union hj hinj ho hjN hd Li, j ∘ φ, hφ.comp hj hinj ho, ?_,
    ⟨n₁ + n, m, Fin.append (fun i p => j (b₁ i p)) b, a₀,
      h.append_bands (hb₁.comp_of_preserves hj hinj ho) (fun i s t _ => hjN ⟨_, rfl⟩) (hdb b₁),
      ?_, Or.inl (hover.comp_append j b), Or.inl (hunder.comp_append j b)⟩,
    ⟨n₂ + n, m, Fin.append (fun i p => j (b₂ i p)) b, a₀,
      h.append_bands (hb₂.comp_of_preserves hj hinj ho) (fun i s t _ => hjN ⟨_, rfl⟩) (hdb b₂),
      ?_, Or.inl (hover'.comp_append j b), Or.inl (hunder'.comp_append j b)⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [image_comp]
    exact (image_subset_range _ _).trans hjN
  · rw [bandSet_append, bandSet_comp, union_assoc, hLb₁]
  · rw [bandSet_append, bandSet_comp, union_assoc, hLb₂]
  · rw [image_comp, image_comp, image_union_inter_image hinj hd, e1]
  · rw [image_comp, image_comp, image_union_inter_image hinj hd, e2]
  · rw [image_comp, image_comp, image_union_inter_image hinj hd, e3]
  · rw [image_comp, image_comp, image_union_inter_image hinj hd, e4]
  · rw [image_comp, image_union_diff_image hinj hd, image_union_diff_image hinj hd, e5]
  · rw [image_comp, image_union_diff_image hinj hd, image_union_diff_image hinj hd, e6]
  · rw [image_comp, image_union_diff_image hinj hd, image_union_diff_image hinj hd, e7]

/-- A twist of the framing of a framed link gives a twist of the framing of the relative links
made of the images beside a fixed relative link. -/
theorem IsRelLinkParam.isRelFramingTwist_image_union (h : IsRelLinkParam I N ξ b a₀)
    (hj : ContMDiff I' I ∞ j) (hinj : Injective j) (ho : o.Preserves o' j)
    (hjN : range j ⊆ interior N) (hd : Disjoint (range j) (bandSet b ∪ arcSet a₀))
    {L L₁ : FramedLink I' M} (ht : IsFramingTwist o L L₁) :
    Directed.IsRelFramingTwist o' N ξ (j '' (L : Set M) ∪ (bandSet b ∪ arcSet a₀))
      (j '' (L₁ : Set M) ∪ (bandSet b ∪ arcSet a₀)) := by
  obtain ⟨φ, hφ, ⟨n₁, b₁, hb₁, hLb₁, hflat⟩, e1, e2, e3⟩ := ht
  refine ⟨h.isRelLink_image_union hj hinj ho hjN hd L₁, j ∘ φ, hφ.comp hj hinj ho, ?_,
    ⟨n₁ + n, m, Fin.append (fun i p => j (b₁ i p)) b, a₀,
      h.append_bands (hb₁.comp_of_preserves hj hinj ho) (fun i s t _ => hjN ⟨_, rfl⟩) ?_,
      ?_, Or.inl (hflat.comp_append j b)⟩, ?_, ?_, ?_⟩
  · rw [image_comp]
    exact (image_subset_range _ _).trans hjN
  · rw [bandSet_comp]
    exact hd.mono_left (image_subset_range _ _)
  · rw [bandSet_append, bandSet_comp, union_assoc, hLb₁]
  · rw [image_comp, image_comp, image_union_inter_image hinj hd, e1]
  · rw [image_comp, image_comp, image_union_inter_image hinj hd, e2]
  · rw [image_comp, image_union_diff_image hinj hd, image_union_diff_image hinj hd, e3]

/-- The union of a framed link with a trivial framed knot gives the union with a trivial framed
knot of the relative links made of the images beside a fixed relative link. -/
theorem IsRelLinkParam.isRelTrivialUnion_image_union (h : IsRelLinkParam I N ξ b a₀)
    (hj : ContMDiff I' I ∞ j) (hinj : Injective j) (ho : o.Preserves o' j)
    (hjN : range j ⊆ interior N) (hd : Disjoint (range j) (bandSet b ∪ arcSet a₀))
    {L L₁ : FramedLink I' M} (hu : IsTrivialUnion o L L₁) :
    Directed.IsRelTrivialUnion o' N ξ (j '' (L : Set M) ∪ (bandSet b ∪ arcSet a₀))
      (j '' (L₁ : Set M) ∪ (bandSet b ∪ arcSet a₀)) := by
  obtain ⟨φ, hφ, hdisj, e⟩ := hu
  refine ⟨h.isRelLink_image_union hj hinj ho hjN hd L,
    h.isRelLink_image_union hj hinj ho hjN hd L₁, j ∘ φ, hφ.comp hj hinj ho, ?_, ?_, ?_⟩
  · rw [image_comp]
    exact (image_subset_range _ _).trans hjN
  · rw [image_comp, disjoint_union_right]
    exact ⟨(disjoint_image_iff hinj).2 hdisj, hd.mono_left (image_subset_range _ _)⟩
  · rw [e, image_union, image_comp, union_right_comm]

end Transport

namespace Directed.RelKauffmanSkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] (o : Manifold.Orientation I W) (N : Set W) {k : ℕ}
  (ξ : Fin k → ℝ → W) (R : Type*) [CommRing R] (a x : Rˣ)

/-- Relative links in one isotopy class have the same class in the relative Kauffman skein
module. -/
theorem mk_eq_mk_of_quot_eq {L L' : Directed.RelLink I N ξ}
    (h : (Quot.mk _ L : Directed.RelLinkClass I N ξ) = Quot.mk _ L') :
    mk o N ξ R a x L = mk o N ξ R a x L' :=
  congrArg (fun c : Directed.RelLinkClass I N ξ =>
    (Submodule.span R (Directed.relKauffmanRelators o N ξ R a x)).mkQ (Finsupp.single c (1 : R))) h

end Directed.RelKauffmanSkeinModule

section LinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M]
  {o : Manifold.Orientation I' M} {o' : Manifold.Orientation I W}
  {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W} {n m : ℕ} {b : Fin n → ℝ × ℝ → W}
  {a₀ : Fin m → ℝ × ℝ → W} {j : M → W}

/-- **The union with a fixed relative link.**  Let `j` be an orientation-preserving embedding of
an oriented manifold `M` into the interior of the region, and let a relative link miss its range.
Then there is a linear map from the module of the skein and framing relations of `M`, divided by the
relations removing a trivial component, to the relative Kauffman skein module divided by these
relations, which sends the class of a framed link `C` to the class of the relative link made of the
image of `C` and the fixed relative link. -/
theorem IsRelLinkParam.exists_linearMap_image_union (h : IsRelLinkParam I N ξ b a₀)
    (hj : ContMDiff I' I ∞ j) (hinj : Injective j) (ho : o.Preserves o' j)
    (hjN : range j ⊆ interior N) (hd : Disjoint (range j) (bandSet b ∪ arcSet a₀))
    (R : Type*) [CommRing R] (a x : Rˣ) :
    ∃ f : (KauffmanLinkModule o R a x ⧸ KauffmanLinkModule.trivialComponentRelations o R a x)
        →ₗ[R] (Directed.RelKauffmanSkeinModule o' N ξ R a x ⧸
          Directed.RelKauffmanSkeinModule.trivialComponentRelations o' N ξ R a x),
      ∀ C : FramedLink I' M,
        f ((KauffmanLinkModule.trivialComponentRelations o R a x).mkQ
          (KauffmanLinkModule.mk o R a x C)) =
        (Directed.RelKauffmanSkeinModule.trivialComponentRelations o' N ξ R a x).mkQ
          (Directed.RelKauffmanSkeinModule.mk o' N ξ R a x
            ⟨_, h.isRelLink_image_union hj hinj ho hjN hd C⟩) := by
  have hrel := h.isRelLink_image_union hj hinj ho hjN hd
  obtain ⟨f, hf, -⟩ := KauffmanLinkModule.existsUnique_linearMap_mkQ o R a x
    (fun C : FramedLink I' M =>
      (Directed.RelKauffmanSkeinModule.trivialComponentRelations o' N ξ R a x).mkQ
        (Directed.RelKauffmanSkeinModule.mk o' N ξ R a x ⟨_, hrel C⟩))
    (fun C C₁ hiso => congrArg _ (Directed.RelKauffmanSkeinModule.mk_eq_mk_of_quot_eq o' N ξ R a x
      (h.quot_mk_image_union_eq hj hinj ho hjN hd hiso)))
    (fun Lp Lm L0 Li hq => by
      rw [← map_add, Directed.RelKauffmanSkeinModule.mk_add_mk_eq o' N ξ R a x (Lp := ⟨_, hrel Lp⟩)
        (Lm := ⟨_, hrel Lm⟩) (L0 := ⟨_, hrel L0⟩) (Li := ⟨_, hrel Li⟩)
        (h.isRelKauffmanQuadruple_image_union hj hinj ho hjN hd hq), map_smul, map_add])
    (fun L L₁ ht => by
      rw [Directed.RelKauffmanSkeinModule.mk_eq_smul_mk o' N ξ R a x (L := ⟨_, hrel L⟩)
        (L' := ⟨_, hrel L₁⟩) (h.isRelFramingTwist_image_union hj hinj ho hjN hd ht), map_smul])
    (fun L L₁ hu => Directed.RelKauffmanSkeinModule.mkQ_mk_eq_of_isRelTrivialUnion o' N ξ R a x
      (L := ⟨_, hrel L⟩) (L' := ⟨_, hrel L₁⟩)
      (h.isRelTrivialUnion_image_union hj hinj ho hjN hd hu))
  exact ⟨f, hf⟩

end LinearMap

/-! ### A small cube inside the box -/

/-- The compression of `ℝ³` into an open cube is injective. -/
private theorem injective_ballCompress_aux {ε : ℝ} (hε : 0 < ε) :
    Injective (ballCompress ε) := by
  have hmono : StrictMono (compressLine ε) := strictMono_of_deriv_pos (deriv_compressLine_pos hε)
  intro p p' hpp'
  ext k
  exact hmono.injective ((ballCompress_apply ε p k).symm.trans
    ((congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v k) hpp').trans (ballCompress_apply ε p' k)))

/-- A smooth map of manifolds with a smooth left inverse carries families of bands to families
of bands, if the target has no boundary. -/
theorem IsBandFamily.comp_of_leftInverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [BoundarylessManifold J N] {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) {f : M → N} {g : N → M} (hf : ContMDiff I J ∞ f)
    (hg : ContMDiff J I ∞ g) (hgf : ∀ p, g (f p) = p) :
    IsBandFamily J (fun i p => f (b i p)) :=
  hb.comp_of_injOn hf (LeftInverse.injective hgf).injOn
    (fun _ _ => injective_mfderiv_of_leftInverse (hf.mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp)) hgf)
    (fun _ _ => BoundarylessManifold.isInteriorPoint)

namespace RelKauffmanCylinder

/-- The map of `ℝ³` onto a small open cube about the point `q`: the compression of `ℝ³` into the
open cube of half-side `4` about the origin, followed by the homothety of ratio `l` and the
translation by `q`. -/
def boxMap (q : E3) (l : ℝ) (p : E3) : E3 :=
  l • ballCompress 1 p + q

/-- The coordinates of the map onto a small cube. -/
theorem boxMap_apply (q : E3) (l : ℝ) (p : E3) (k : Fin 3) :
    boxMap q l p k = l * compressLine 1 (p k) + q k :=
  rfl

/-- The map onto a small cube is smooth. -/
theorem contDiff_boxMap (q : E3) (l : ℝ) : ContDiff ℝ ∞ (boxMap q l) :=
  ((contDiff_ballCompress 1).const_smul l).add contDiff_const

/-- The map onto a small cube is injective. -/
theorem injective_boxMap (q : E3) {l : ℝ} (hl : l ≠ 0) : Injective (boxMap q l) := fun _ _ h =>
  injective_ballCompress_aux one_pos (smul_right_injective E3 hl (add_right_cancel h))

/-- On the standard ball the map onto a small cube is the homothety followed by the
translation. -/
theorem boxMap_of_mem_standardBall (q : E3) (l : ℝ) {p : E3} (hp : p ∈ standardBall) :
    boxMap q l p = l • p + q := by
  rw [boxMap, ballCompress_of_mem_standardBall one_pos hp]

/-- The map onto a small cube preserves the standard orientation. -/
theorem preserves_boxMap (q : E3) {l : ℝ} (hl : 0 < l) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      (boxMap q l) := by
  intro p
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hd : DifferentiableAt ℝ (ballCompress 1) p :=
    (contDiff_ballCompress 1).differentiable (by simp) p
  have hf : fderiv ℝ (boxMap q l) p = l • fderiv ℝ (ballCompress 1) p := by
    have h1 : boxMap q l = fun v => l • ballCompress 1 v + q := rfl
    rw [h1, fderiv_add_const, fderiv_fun_const_smul hd]
  have hM : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix
      fun j => fderiv ℝ (boxMap q l) p (EuclideanSpace.single j (1 : ℝ))) =
      Matrix.diagonal fun k => l * deriv (compressLine 1) (p k) := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rw [hf, _root_.smul_apply, PiLp.smul_apply, fderiv_ballCompress_apply,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [Module.Basis.det_apply, hM, Matrix.det_diagonal]
  exact Finset.prod_pos fun k _ => mul_pos hl (deriv_compressLine_pos one_pos (p k))

set_option linter.unusedVariables false in
/-- **Closed components in a box.**  If some annuli of a relative link lie in an open box inside
the cylinder whose closure the rest of the link misses, the class of the link, in the quotient by
the relations removing a trivial component, is a multiple of the class of the link without
them. -/
theorem exists_smul_of_box {R : Type*} [CommRing R] (a x : Rˣ) {k : ℕ} (ξ : Fin k → ℝ → E3)
    (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ) {ρ z₁ z₂ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hz₁ : 0 < z₁)
    (hz : z₁ < z₂) (hz₂ : z₂ < 1) {n n' m : ℕ} {b : Fin n → ℝ × ℝ → E3}
    {b' : Fin n' → ℝ × ℝ → E3} {a₀ : Fin m → ℝ × ℝ → E3}
    (h : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a₀) (hb' : IsBandFamily 𝓘(ℝ, E3) b')
    (hin : ∀ i s t, |t| ≤ 1 → b' i (s, t) 0 ^ 2 + b' i (s, t) 1 ^ 2 < ρ ^ 2 ∧
      z₁ < b' i (s, t) 2 ∧ b' i (s, t) 2 < z₂)
    (hout : ∀ p ∈ bandSet b ∪ arcSet a₀, ¬ (p 0 ^ 2 + p 1 ^ 2 ≤ ρ ^ 2 ∧ z₁ ≤ p 2 ∧ p 2 ≤ z₂))
    (hL : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ (bandSet b ∪ arcSet a₀))
    (hL' : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ (bandSet b ∪ arcSet a₀ ∪ bandSet b')) :
    ∃ r : R, qmk (Manifold.Orientation.euclidean 3) ξ a x ⟨_, hL'⟩ =
      r • qmk (Manifold.Orientation.euclidean 3) ξ a x ⟨_, hL⟩ := by
  -- the centre of the box and the ratio of the homothety
  obtain ⟨q, hq0, hq1, hq2⟩ : ∃ q : E3, q 0 = 0 ∧ q 1 = 0 ∧ q 2 = (z₁ + z₂) / 2 :=
    ⟨!₂[0, 0, (z₁ + z₂) / 2], by simp, by simp, by simp⟩
  obtain ⟨l, hl0, hlρ, hlz⟩ : ∃ l : ℝ, 0 < l ∧ 8 * l ≤ ρ ∧ 8 * l ≤ (z₂ - z₁) / 2 :=
    ⟨min ρ ((z₂ - z₁) / 2) / 8, div_pos (lt_min hρ (by linarith)) (by norm_num),
      by linarith [min_le_left ρ ((z₂ - z₁) / 2)], by linarith [min_le_right ρ ((z₂ - z₁) / 2)]⟩
  -- the open box lies in the interior of the cylinder
  have hbox : ∀ p : E3, p 0 ^ 2 + p 1 ^ 2 < ρ ^ 2 ∧ z₁ < p 2 ∧ p 2 < z₂ → p ∈ interior cyl := by
    have hc2 : Continuous fun p : E3 => p 2 := by fun_prop
    have hopen : IsOpen {p : E3 | p 0 ^ 2 + p 1 ^ 2 < ρ ^ 2 ∧ z₁ < p 2 ∧ p 2 < z₂} :=
      (isOpen_lt (by fun_prop) continuous_const).and
        ((isOpen_lt continuous_const hc2).and (isOpen_lt hc2 continuous_const))
    have hsub : {p : E3 | p 0 ^ 2 + p 1 ^ 2 < ρ ^ 2 ∧ z₁ < p 2 ∧ p 2 < z₂} ⊆ cyl :=
      fun p hp => ⟨by nlinarith [hp.1], by linarith [hp.2.1], by linarith [hp.2.2]⟩
    exact fun p hp => interior_maximal hsub hopen hp
  -- the map onto a small cube about the centre takes its values in the box
  have hψbox : ∀ p : E3, boxMap q l p 0 ^ 2 + boxMap q l p 1 ^ 2 < ρ ^ 2 ∧
      z₁ < boxMap q l p 2 ∧ boxMap q l p 2 < z₂ := by
    intro p
    have hc : ∀ k, |l * compressLine 1 (p k)| < 4 * l := fun k => by
      rw [abs_mul, abs_of_pos hl0, mul_comm]
      have := abs_compressLine_lt one_pos (p k)
      nlinarith
    have h0 := abs_lt.1 (hc 0)
    have h1 := abs_lt.1 (hc 1)
    have h2 := abs_lt.1 (hc 2)
    rw [boxMap_apply, boxMap_apply, boxMap_apply, hq0, hq1, hq2]
    refine ⟨?_, by linarith, by linarith⟩
    nlinarith [h0.1, h0.2, h1.1, h1.2]
  have hψ : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (boxMap q l) := (contDiff_boxMap q l).contMDiff
  have hinj : Injective (boxMap q l) := injective_boxMap q hl0.ne'
  have ho := preserves_boxMap q hl0
  have hψN : range (boxMap q l) ⊆ interior cyl := by
    rintro _ ⟨p, rfl⟩
    exact hbox _ (hψbox p)
  have hψd : Disjoint (range (boxMap q l)) (bandSet b ∪ arcSet a₀) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hp
    exact hout _ hp ⟨(hψbox p).1.le, (hψbox p).2.1.le, (hψbox p).2.2.le⟩
  have hrel := h.isRelLink_image_union hψ hinj ho hψN hψd
  obtain ⟨f, hf⟩ := h.exists_linearMap_image_union hψ hinj ho hψN hψd R a x
  -- the homotheties about the centre map the box into itself
  have hstar : ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ p : E3,
      p 0 ^ 2 + p 1 ^ 2 < ρ ^ 2 ∧ z₁ < p 2 ∧ p 2 < z₂ →
      (s • (p - q) + q) 0 ^ 2 + (s • (p - q) + q) 1 ^ 2 < ρ ^ 2 ∧
        z₁ < (s • (p - q) + q) 2 ∧ (s • (p - q) + q) 2 < z₂ := by
    intro s hs0 hs1 p hp
    have e : ∀ k, (s • (p - q) + q) k = s * (p k - q k) + q k := fun k => rfl
    rw [e 0, e 1, e 2, hq0, hq1, hq2]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.2 hs2) (add_nonneg (sq_nonneg (p 0)) (sq_nonneg (p 1))),
        hp.1]
    · nlinarith [mul_pos hs0 (sub_pos.2 hp.2.1), hp.2.1, hp.2.2]
    · nlinarith [mul_pos hs0 (sub_pos.2 hp.2.2), hp.2.1, hp.2.2]
  have hsm : ∀ s : ℝ, ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ fun p : E3 => s • (p - q) + q := fun s =>
    ContDiff.contMDiff (by fun_prop)
  have hhom : ∀ s : ℝ, s ≠ 0 → IsBandFamily 𝓘(ℝ, E3) (fun i p => s • (b' i p - q) + q) :=
    fun s hs => hb'.comp_of_leftInverse (f := fun p => s • (p - q) + q)
      (g := fun p => s⁻¹ • (p - q) + q) (hsm s) (hsm s⁻¹) fun p => by
        show s⁻¹ • (s • (p - q) + q - q) + q = p
        rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hs, one_smul, sub_add_cancel]
  -- the family of homotheties shrinking the closed components into the small cube
  have hl3 : 3 * l < 1 := by linarith
  have hs : ∀ u ∈ Icc (0 : ℝ) 1, 0 < 1 - u * (1 - 3 * l) ∧ 1 - u * (1 - 3 * l) ≤ 1 :=
    fun u hu => ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
  have hFsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E3) ∞ fun w : ℝ × ℝ × ℝ =>
      (1 - w.1 * (1 - 3 * l)) • (b' i w.2 - q) + q := fun i => by
    have hb'i : ContDiff ℝ ∞ (b' i) := contMDiff_iff_contDiff.1 (hb'.1 i)
    exact ContDiff.contMDiff (((contDiff_const.sub (contDiff_fst.mul contDiff_const)).smul
      ((hb'i.comp contDiff_snd).sub contDiff_const)).add contDiff_const)
  have hFbox : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, |t| ≤ 1 →
      ((1 - u * (1 - 3 * l)) • (b' i (s, t) - q) + q) 0 ^ 2 +
        ((1 - u * (1 - 3 * l)) • (b' i (s, t) - q) + q) 1 ^ 2 < ρ ^ 2 ∧
      z₁ < ((1 - u * (1 - 3 * l)) • (b' i (s, t) - q) + q) 2 ∧
      ((1 - u * (1 - 3 * l)) • (b' i (s, t) - q) + q) 2 < z₂ := fun u hu i s t ht =>
    hstar _ (hs u hu).1 (hs u hu).2 _ (hin i s t ht)
  have hiso := h.relIsotopic_of_band_family
    (F := fun u i p => (1 - u * (1 - 3 * l)) • (b' i p - q) + q) hFsm
    (fun u hu => hhom _ (hs u hu).1.ne') (fun u hu i s t ht => hbox _ (hFbox u hu i s t ht))
    (fun u hu => by
      rw [Set.disjoint_left]
      rintro _ ⟨i, s, t, ht, rfl⟩ hp
      exact hout _ hp ⟨(hFbox u hu i s t ht).1.le, (hFbox u hu i s t ht).2.1.le,
        (hFbox u hu i s t ht).2.2.le⟩)
  have hF0 : bandSet (fun i p => (1 - (0 : ℝ) * (1 - 3 * l)) • (b' i p - q) + q) =
      bandSet b' := by
    congr 1
    funext i p
    rw [zero_mul, sub_zero, one_smul, sub_add_cancel]
  -- the closed components in the small cube are the image of a framed link of `ℝ³`
  have hc : IsBandFamily 𝓘(ℝ, E3) (fun i p => (3 : ℝ) • (b' i p - q)) :=
    hb'.comp_of_leftInverse (f := fun p => (3 : ℝ) • (p - q))
      (g := fun p => (3 : ℝ)⁻¹ • p + q) (ContDiff.contMDiff (by fun_prop))
      (ContDiff.contMDiff (by fun_prop)) fun p => by
        show (3 : ℝ)⁻¹ • (3 : ℝ) • (p - q) + q = p
        rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, sub_add_cancel]
  have hball : ∀ i s t, |t| ≤ 1 → (3 : ℝ) • (b' i (s, t) - q) ∈ standardBall := by
    intro i s t ht
    obtain ⟨h1, h2, h3⟩ := hin i s t ht
    have e : ∀ k, ((3 : ℝ) • (b' i (s, t) - q)) k = 3 * (b' i (s, t) k - q k) := fun k => rfl
    intro k
    rw [e k, abs_le]
    fin_cases k
    · show -3 ≤ 3 * (b' i (s, t) 0 - q 0) ∧ 3 * (b' i (s, t) 0 - q 0) ≤ 3
      rw [hq0]
      constructor <;> nlinarith [sq_nonneg (b' i (s, t) 1)]
    · show -3 ≤ 3 * (b' i (s, t) 1 - q 1) ∧ 3 * (b' i (s, t) 1 - q 1) ≤ 3
      rw [hq1]
      constructor <;> nlinarith [sq_nonneg (b' i (s, t) 0)]
    · show -3 ≤ 3 * (b' i (s, t) 2 - q 2) ∧ 3 * (b' i (s, t) 2 - q 2) ≤ 3
      rw [hq2]
      constructor <;> linarith
  have himage : boxMap q l '' bandSet (fun i p => (3 : ℝ) • (b' i p - q)) =
      bandSet (fun i p => (1 - (1 : ℝ) * (1 - 3 * l)) • (b' i p - q) + q) := by
    have hval : ∀ i s t, |t| ≤ 1 → boxMap q l ((3 : ℝ) • (b' i (s, t) - q)) =
        (1 - (1 : ℝ) * (1 - 3 * l)) • (b' i (s, t) - q) + q := fun i s t ht => by
      rw [boxMap_of_mem_standardBall q l (hball i s t ht), smul_smul]
      congr 2
      ring
    ext y
    constructor
    · rintro ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
      exact ⟨i, s, t, ht, (hval i s t ht).symm⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨_, ⟨i, s, t, ht, rfl⟩, hval i s t ht⟩
  -- the class of the framed link is a multiple of the class of the empty link
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1
    (KauffmanSphere.mkQ_mem_span_empty_euclidean a x
      ⟨bandSet (fun i p => (3 : ℝ) • (b' i p - q)), n', _, hc, rfl⟩)
  have h1 := congrArg f hr
  rw [map_smul, hf, hf] at h1
  refine ⟨r, ?_⟩
  have hX0 : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ
      (bandSet (fun i p => (1 - (0 : ℝ) * (1 - 3 * l)) • (b' i p - q) + q) ∪
        (bandSet b ∪ arcSet a₀)) := by
    rw [hF0, union_comm]
    exact hL'
  have hX1 : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ
      (bandSet (fun i p => (1 - (1 : ℝ) * (1 - 3 * l)) • (b' i p - q) + q) ∪
        (bandSet b ∪ arcSet a₀)) := by
    rw [← himage]
    exact hrel ⟨bandSet (fun i p => (3 : ℝ) • (b' i p - q)), n', _, hc, rfl⟩
  have e1 : (⟨_, hL'⟩ : Directed.RelLink 𝓘(ℝ, E3) cyl ξ) = ⟨_, hX0⟩ :=
    Subtype.mk_eq_mk.2 (by rw [hF0, union_comm])
  have e2 : (Quot.mk _ ⟨_, hX0⟩ : Directed.RelLinkClass 𝓘(ℝ, E3) cyl ξ) = Quot.mk _ ⟨_, hX1⟩ :=
    Quot.sound (Relation.EqvGen.rel _ _ hiso)
  have e3 : (⟨_, hX1⟩ : Directed.RelLink 𝓘(ℝ, E3) cyl ξ) =
      ⟨_, hrel ⟨bandSet (fun i p => (3 : ℝ) • (b' i p - q)), n', _, hc, rfl⟩⟩ :=
    Subtype.mk_eq_mk.2 (by rw [← himage]; rfl)
  have e4 : (⟨_, hrel ∅⟩ : Directed.RelLink 𝓘(ℝ, E3) cyl ξ) = ⟨_, hL⟩ :=
    Subtype.mk_eq_mk.2 (by rw [FramedLink.coe_empty, image_empty, empty_union])
  rw [e1, qmk, Directed.RelKauffmanSkeinModule.mk_eq_mk_of_quot_eq _ cyl ξ R a x e2, e3, ← h1, e4]

end RelKauffmanCylinder

end Skein
