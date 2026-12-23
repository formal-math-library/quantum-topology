/-
The relative Kauffman skein module of the cylinder under renumbering of the framed points and
under the reflection of the cylinder.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Basic
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Defs
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Manifold.Orientation.Euclidean

/-!
# Transport of the relative Kauffman skein module

The relative Kauffman skein module divided by the relations removing a trivial component is
carried along maps of relative framed links which respect isotopies and the three relations
(`Skein.Directed.RelKauffmanSkeinModule.exists_linearMap_of_map`, `exists_linearEquiv_of_map`).  An
orientation-preserving linear automorphism of a normed space is such a map
(`Skein.Directed.RelKauffmanSkeinModule.exists_linearEquiv_continuousLinearEquiv`), for any
numbering of the image framed points.  For the cylinder this gives:

* `Skein.RelKauffmanCylinder.exists_linearEquiv_relabel`, `isMatched_relabel`: renumbering the
  framed points changes neither the relative links nor the module; matchings are conjugated.
* `Skein.RelKauffmanCylinder.exists_linearEquiv_mirror`, `isMatched_mirror`,
  `isFramedPoints_mirror`: the reflection `(x, y, z) ↦ (x, -y, z)` carries the module of the
  opposite orientation to the module of the standard orientation with the reflected framed
  points.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace Directed.RelKauffmanSkeinModule

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {W' : Type*} [TopologicalSpace W'] [ChartedSpace H' W']
  [T2Space W'] [IsManifold I' ∞ W']
  {o : Manifold.Orientation I W} {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {o' : Manifold.Orientation I' W'} {N' : Set W'} {k' : ℕ} {ξ' : Fin k' → ℝ → W'}
  {R : Type*} [CommRing R] {a x : Rˣ}

/-- Two linear maps on the relative Kauffman skein module divided by the relations removing a
trivial component are equal when they agree on the classes of the relative framed links. -/
theorem hom_ext_mkQ {P : Type*} [AddCommGroup P] [Module R P]
    {f g : (Directed.RelKauffmanSkeinModule o N ξ R a x ⧸
      trivialComponentRelations o N ξ R a x) →ₗ[R] P}
    (h : ∀ L : Directed.RelLink I N ξ,
      f ((trivialComponentRelations o N ξ R a x).mkQ (mk o N ξ R a x L)) =
        g ((trivialComponentRelations o N ξ R a x).mkQ (mk o N ξ R a x L))) : f = g := by
  refine Submodule.linearMap_qext _ ?_
  refine Submodule.linearMap_qext (Submodule.span R (Directed.relKauffmanRelators o N ξ R a x)) ?_
  refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
  obtain ⟨L⟩ := c
  exact h L

/-- **Transport of the module along a map of links.**  A map `F` of subsets which carries
relative framed links, their isotopies, Kauffman quadruples, twists of the framing and unions
with a trivial framed knot of one region to those of another induces a linear map of the relative
Kauffman skein modules divided by the relations removing a trivial component, class to class. -/
theorem exists_linearMap_of_map (a x : Rˣ) (F : Set W → Set W')
    (hlink : ∀ L, Directed.IsRelLink I N ξ L → Directed.IsRelLink I' N' ξ' (F L))
    (hiso : ∀ L L', Directed.RelBandIsotopic I N ξ L L' →
      Directed.RelBandIsotopic I' N' ξ' (F L) (F L'))
    (hquad : ∀ Lp Lm L0 Li, Directed.IsRelKauffmanQuadruple o N ξ Lp Lm L0 Li →
      Directed.IsRelKauffmanQuadruple o' N' ξ' (F Lp) (F Lm) (F L0) (F Li))
    (htwist : ∀ L L', Directed.IsRelFramingTwist o N ξ L L' →
      Directed.IsRelFramingTwist o' N' ξ' (F L) (F L'))
    (htriv : ∀ L L', Directed.IsRelTrivialUnion o N ξ L L' →
      Directed.IsRelTrivialUnion o' N' ξ' (F L) (F L')) :
    ∃ f : (Directed.RelKauffmanSkeinModule o N ξ R a x ⧸
      trivialComponentRelations o N ξ R a x) →ₗ[R]
        (Directed.RelKauffmanSkeinModule o' N' ξ' R a x ⧸ trivialComponentRelations o' N' ξ' R a x),
      ∀ (L : Directed.RelLink I N ξ) (L' : Directed.RelLink I' N' ξ'), L'.1 = F L.1 →
        f ((trivialComponentRelations o N ξ R a x).mkQ (mk o N ξ R a x L)) =
          (trivialComponentRelations o' N' ξ' R a x).mkQ (mk o' N' ξ' R a x L') := by
  classical
  let e : Directed.RelLink I N ξ → Directed.RelLink I' N' ξ' := fun L => ⟨F L.1, hlink L.1 L.2⟩
  obtain ⟨f, hf, -⟩ := existsUnique_linearMap_mkQ o N ξ R a x
    (fun L => (trivialComponentRelations o' N' ξ' R a x).mkQ (mk o' N' ξ' R a x (e L)))
    (fun L L' h => congrArg _ (mk_eq_mk_of_relIsotopic o' N' ξ' R a x (hiso _ _ h)))
    (fun Lp Lm L0 Li h => mkQ_mk_add_mkQ_mk_eq o' N' ξ' R a x (hquad _ _ _ _ h))
    (fun L L' h => mkQ_mk_eq_smul_mkQ_mk o' N' ξ' R a x (htwist _ _ h))
    (fun L L' h => mkQ_mk_eq_of_isRelTrivialUnion o' N' ξ' R a x (htriv _ _ h))
  refine ⟨f, fun L L' hL' => ?_⟩
  have h1 : L' = e L := Subtype.ext hL'
  rw [h1, hf]

/-- **Transport of the module along a bijection of links.**  Two maps of subsets, inverse to each
other on relative framed links, each carrying relative framed links, their isotopies, Kauffman
quadruples, twists of the framing and unions with a trivial framed knot of one region to those of
the other, induce a linear equivalence of the relative Kauffman skein modules divided by the
relations removing a trivial component, class to class. -/
theorem exists_linearEquiv_of_map (a x : Rˣ) (F : Set W → Set W') (G : Set W' → Set W)
    (hlink : ∀ L, Directed.IsRelLink I N ξ L → Directed.IsRelLink I' N' ξ' (F L))
    (hiso : ∀ L L', Directed.RelBandIsotopic I N ξ L L' →
      Directed.RelBandIsotopic I' N' ξ' (F L) (F L'))
    (hquad : ∀ Lp Lm L0 Li, Directed.IsRelKauffmanQuadruple o N ξ Lp Lm L0 Li →
      Directed.IsRelKauffmanQuadruple o' N' ξ' (F Lp) (F Lm) (F L0) (F Li))
    (htwist : ∀ L L', Directed.IsRelFramingTwist o N ξ L L' →
      Directed.IsRelFramingTwist o' N' ξ' (F L) (F L'))
    (htriv : ∀ L L', Directed.IsRelTrivialUnion o N ξ L L' →
      Directed.IsRelTrivialUnion o' N' ξ' (F L) (F L'))
    (hlink' : ∀ L, Directed.IsRelLink I' N' ξ' L → Directed.IsRelLink I N ξ (G L))
    (hiso' : ∀ L L', Directed.RelBandIsotopic I' N' ξ' L L' →
      Directed.RelBandIsotopic I N ξ (G L) (G L'))
    (hquad' : ∀ Lp Lm L0 Li, Directed.IsRelKauffmanQuadruple o' N' ξ' Lp Lm L0 Li →
      Directed.IsRelKauffmanQuadruple o N ξ (G Lp) (G Lm) (G L0) (G Li))
    (htwist' : ∀ L L', Directed.IsRelFramingTwist o' N' ξ' L L' →
      Directed.IsRelFramingTwist o N ξ (G L) (G L'))
    (htriv' : ∀ L L', Directed.IsRelTrivialUnion o' N' ξ' L L' →
      Directed.IsRelTrivialUnion o N ξ (G L) (G L'))
    (hGF : ∀ L, Directed.IsRelLink I N ξ L → G (F L) = L)
    (hFG : ∀ L, Directed.IsRelLink I' N' ξ' L → F (G L) = L) :
    ∃ f : (Directed.RelKauffmanSkeinModule o N ξ R a x ⧸
      trivialComponentRelations o N ξ R a x) ≃ₗ[R]
        (Directed.RelKauffmanSkeinModule o' N' ξ' R a x ⧸ trivialComponentRelations o' N' ξ' R a x),
      ∀ (L : Directed.RelLink I N ξ) (L' : Directed.RelLink I' N' ξ'), L'.1 = F L.1 →
        f ((trivialComponentRelations o N ξ R a x).mkQ (mk o N ξ R a x L)) =
          (trivialComponentRelations o' N' ξ' R a x).mkQ (mk o' N' ξ' R a x L') := by
  obtain ⟨f, hf⟩ := exists_linearMap_of_map (R := R) a x F hlink hiso hquad htwist htriv
  obtain ⟨g, hg⟩ := exists_linearMap_of_map (R := R) a x G hlink' hiso' hquad' htwist' htriv'
  refine ⟨LinearEquiv.ofLinearMap f g ?_ ?_, hf⟩
  · refine hom_ext_mkQ fun L' => ?_
    rw [LinearMap.comp_apply, hg L' ⟨G L'.1, hlink' _ L'.2⟩ rfl,
      hf ⟨G L'.1, hlink' _ L'.2⟩ L' (hFG _ L'.2).symm]
    rfl
  · refine hom_ext_mkQ fun L => ?_
    rw [LinearMap.comp_apply, hf L ⟨F L.1, hlink _ L.2⟩ rfl,
      hg ⟨F L.1, hlink _ L.2⟩ L (hGF _ L.2).symm]
    rfl

end Abstract

end Directed.RelKauffmanSkeinModule

/-! ## Linear automorphisms of a normed space and relative links -/

section Linear

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The set swept out by the images of a family of rectangles is the image of the set swept out
by the family. -/
theorem arcSet_map {X Y : Type*} (g : X → Y) {m : ℕ} (a : Fin m → ℝ × ℝ → X) :
    arcSet (fun j p => g (a j p)) = g '' arcSet a := by
  ext y
  constructor
  · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
    exact ⟨a j (s, t), ⟨j, s, t, hs0, hs1, ht, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, s, t, hs0, hs1, ht, rfl⟩, rfl⟩
    exact ⟨j, s, t, hs0, hs1, ht, rfl⟩

/-- In a normed space, as a manifold over itself, the boundary of a region is its topological
frontier. -/
theorem regionBoundary_eq_frontier (N : Set V) : regionBoundary 𝓘(ℝ, V) N = frontier N := by
  unfold regionBoundary
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty, inter_empty, union_empty]

variable (Φ : V ≃L[ℝ] V)

/-- A linear automorphism carries the boundary of a region to the boundary of its image. -/
theorem mem_regionBoundary_image_iff (N : Set V) (p : V) :
    Φ p ∈ regionBoundary 𝓘(ℝ, V) (Φ '' N) ↔ p ∈ regionBoundary 𝓘(ℝ, V) N := by
  rw [regionBoundary_eq_frontier, regionBoundary_eq_frontier]
  have h : Φ '' frontier N = frontier (Φ '' N) := Φ.toHomeomorph.image_frontier N
  rw [← h]
  exact Φ.injective.mem_set_image

/-- A linear automorphism carries the interior of a region to the interior of its image. -/
theorem mem_interior_image_iff (N : Set V) (p : V) :
    Φ p ∈ interior (Φ '' N) ↔ p ∈ interior N := by
  have h : Φ '' interior N = interior (Φ '' N) := Φ.toHomeomorph.image_interior N
  rw [← h]
  exact Φ.injective.mem_set_image

/-- A linear automorphism is smooth. -/
theorem contMDiff_continuousLinearEquiv : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ Φ :=
  Φ.contDiff.contMDiff

variable {Φ} {N N' : Set V} {k k' : ℕ} {ξ : Fin k → ℝ → V} {ξ' : Fin k' → ℝ → V}

/-- **Transport of parametrisations.**  A linear automorphism `Φ` of a normed space carries a
parametrisation of a relative framed link of the region `N` to one of the region `Φ(N)`, for any
system of framed points which consists of the images of the given framed points. -/
theorem IsRelLinkParam.map (hN : Φ '' N = N') (h1 : ∀ i, ∃ i', ∀ t, Φ (ξ i t) = ξ' i' t)
    (h2 : ∀ i', ∃ i, ∀ t, ξ' i' t = Φ (ξ i t)) {n m : ℕ} {b : Fin n → ℝ × ℝ → V}
    {a : Fin m → ℝ × ℝ → V} (h : IsRelLinkParam 𝓘(ℝ, V) N ξ b a) :
    IsRelLinkParam 𝓘(ℝ, V) N' ξ' (fun i p => Φ (b i p)) (fun j p => Φ (a j p)) := by
  subst hN
  obtain ⟨hb, hbi, hsm, hder, hemb, hba, hN, hend, hall⟩ := h
  have hΦ := contMDiff_continuousLinearEquiv Φ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hb.comp_of_injOn hΦ Φ.injective.injOn (fun x _ => ?_)
      (fun x _ => BoundarylessManifold.isInteriorPoint)
    rw [mfderiv_eq_fderiv, Φ.fderiv]
    exact Φ.injective
  · intro i s t ht
    exact (mem_interior_image_iff Φ N _).2 (hbi i s t ht)
  · intro j
    exact hΦ.comp_contMDiffOn (hsm j)
  · intro j p hp
    have h0 := hder j p hp
    rw [mfderivWithin_eq_fderivWithin] at h0 ⊢
    have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p :=
      (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num)) p hp
    have h3 : fderivWithin ℝ (fun p => Φ (a j p)) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p =
        (Φ : V →L[ℝ] V).comp (fderivWithin ℝ (a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p) :=
      Φ.comp_fderivWithin hu
    rw [h3]
    exact Φ.injective.comp h0
  · intro j j' p hp p' hp' h
    exact hemb j j' p hp p' hp' (Φ.injective h)
  · intro i j s t ht p hp h
    exact hba i j s t ht p hp (Φ.injective h)
  · intro j p hp
    exact ⟨mem_image_of_mem Φ (hN j p hp).1,
      (mem_regionBoundary_image_iff Φ N _).trans (hN j p hp).2⟩
  · intro j
    obtain ⟨i, i', hi⟩ := hend j
    obtain ⟨i₁, hi₁⟩ := h1 i
    obtain ⟨i₂, hi₂⟩ := h1 i'
    exact ⟨i₁, i₂, fun t ht => ⟨by rw [← hi₁, ← (hi t ht).1], by rw [← hi₂, ← (hi t ht).2]⟩⟩
  · intro i'
    obtain ⟨i, hi⟩ := h2 i'
    obtain ⟨j, hj⟩ := hall i
    exact ⟨j, hj.imp (fun h => by rw [hi, ← h]) (fun h => by rw [hi, ← h])⟩

/-- Two parametrisations without annuli have the same (empty) family of annuli. -/
theorem IsRelLinkParam.of_fin_zero {b b' : Fin 0 → ℝ × ℝ → V} {m : ℕ} {a : Fin m → ℝ × ℝ → V}
    (h : IsRelLinkParam 𝓘(ℝ, V) N ξ b a) : IsRelLinkParam 𝓘(ℝ, V) N ξ b' a := by
  rwa [Subsingleton.elim b' b]

/-- A linear automorphism carries relative framed links to relative framed links. -/
theorem Directed.IsRelLink.map (hN : Φ '' N = N') (h1 : ∀ i, ∃ i', ∀ t, Φ (ξ i t) = ξ' i' t)
    (h2 : ∀ i', ∃ i, ∀ t, ξ' i' t = Φ (ξ i t)) {L : Set V} (h : Directed.IsRelLink 𝓘(ℝ, V) N ξ L) :
    Directed.IsRelLink 𝓘(ℝ, V) N' ξ' (Φ '' L) := by
  obtain ⟨n, m, b, a, hpar, rfl⟩ := h
  exact ⟨n, m, _, _, hpar.map hN h1 h2, by rw [image_union, bandSet_comp, arcSet_map]⟩

/-- A linear automorphism carries isotopies of relative framed links to isotopies. -/
theorem Directed.RelBandIsotopic.map (hN : Φ '' N = N') (h1 : ∀ i, ∃ i', ∀ t, Φ (ξ i t) = ξ' i' t)
    (h2 : ∀ i', ∃ i, ∀ t, ξ' i' t = Φ (ξ i t)) {L L' : Set V}
    (h : Directed.RelBandIsotopic 𝓘(ℝ, V) N ξ L L') :
    Directed.RelBandIsotopic 𝓘(ℝ, V) N' ξ' (Φ '' L) (Φ '' L') := by
  obtain ⟨n, m, b, a, hb, ha, hpar, rfl, rfl⟩ := h
  have hΦ := contMDiff_continuousLinearEquiv Φ
  exact ⟨n, m, fun u i p => Φ (b u i p), fun u j p => Φ (a u j p), fun i => hΦ.comp (hb i),
    fun j => hΦ.comp_contMDiffOn (ha j), fun u hu => (hpar u hu).map hN h1 h2,
    by rw [image_union, bandSet_comp, arcSet_map],
    by rw [image_union, bandSet_comp, arcSet_map]⟩

/-- A strip of a standard picture cut across a band stays so under a map. -/
theorem IsCrossStrip.map {X Y : Type*} (g : X → Y) {n : ℕ} {b : Fin n → ℝ × ℝ → X}
    {φ : EuclideanSpace ℝ (Fin 3) → X} {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsCrossStrip b φ σ) :
    IsCrossStrip (fun i p => g (b i p)) (g ∘ φ) σ := by
  obtain ⟨i, t₀, c, e, hc, he, h⟩ := h
  exact ⟨i, t₀, c, e, hc, he, fun t ht s hs => congrArg g (h t ht s hs)⟩

/-- A strip of a standard picture cut across a rectangle stays so under a map. -/
theorem IsArcCrossStrip.map {X Y : Type*} (g : X → Y) {m : ℕ} {a : Fin m → ℝ × ℝ → X}
    {φ : EuclideanSpace ℝ (Fin 3) → X} {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsArcCrossStrip a φ σ) :
    IsArcCrossStrip (fun j p => g (a j p)) (g ∘ φ) σ := by
  obtain ⟨j, t₀, c, e, hc, he, h⟩ := h
  exact ⟨j, t₀, c, e, hc, he, fun t ht s hs =>
    ⟨(h t ht s hs).1, (h t ht s hs).2.1, congrArg g (h t ht s hs).2.2⟩⟩

variable {o o' : Manifold.Orientation 𝓘(ℝ, V) V}

/-- The image of the standard ball of an oriented coordinate ball inside a region lies inside
the image of the region. -/
theorem image_comp_standardBall_subset (hN : Φ '' N = N') {φ : EuclideanSpace ℝ (Fin 3) → V}
    (h : φ '' standardBall ⊆ interior N) : (Φ ∘ φ) '' standardBall ⊆ interior N' := by
  subst hN
  rw [image_comp]
  rintro _ ⟨p, hp, rfl⟩
  exact (mem_interior_image_iff Φ N p).2 (h hp)

/-- An orientation-preserving linear automorphism carries Kauffman quadruples of relative framed
links to Kauffman quadruples. -/
theorem Directed.IsRelKauffmanQuadruple.map (ho : o.Preserves o' Φ) (hN : Φ '' N = N')
    (h1 : ∀ i, ∃ i', ∀ t, Φ (ξ i t) = ξ' i' t) (h2 : ∀ i', ∃ i, ∀ t, ξ' i' t = Φ (ξ i t))
    {Lp Lm L0 Li : Set V} (h : Directed.IsRelKauffmanQuadruple o N ξ Lp Lm L0 Li) :
    Directed.IsRelKauffmanQuadruple o' N' ξ' (Φ '' Lp) (Φ '' Lm) (Φ '' L0) (Φ '' Li) := by
  obtain ⟨h0, hi, φ, hφ, hφN, ⟨n, m, b, a, hpar, hLp, hover, hunder⟩,
    ⟨n', m', b', a', hpar', hLm, hover', hunder'⟩, e1, e2, e3, e4, e5, e6, e7⟩ := h
  have hΦ := contMDiff_continuousLinearEquiv Φ
  refine ⟨h0.map hN h1 h2, hi.map hN h1 h2, Φ ∘ φ, hφ.comp hΦ Φ.injective ho,
    image_comp_standardBall_subset hN hφN,
    ⟨n, m, _, _, hpar.map hN h1 h2, by rw [hLp, image_union, bandSet_comp, arcSet_map],
      hover.imp (IsCrossStrip.map Φ) (IsArcCrossStrip.map Φ),
      hunder.imp (IsCrossStrip.map Φ) (IsArcCrossStrip.map Φ)⟩,
    ⟨n', m', _, _, hpar'.map hN h1 h2, by rw [hLm, image_union, bandSet_comp, arcSet_map],
      hover'.imp (IsCrossStrip.map Φ) (IsArcCrossStrip.map Φ),
      hunder'.imp (IsCrossStrip.map Φ) (IsArcCrossStrip.map Φ)⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [image_comp, image_comp, ← image_inter Φ.injective, e1]
  · rw [image_comp, image_comp, ← image_inter Φ.injective, e2]
  · rw [image_comp, image_comp, ← image_inter Φ.injective, e3]
  · rw [image_comp, image_comp, ← image_inter Φ.injective, e4]
  · rw [image_comp, ← image_sdiff Φ.injective, ← image_sdiff Φ.injective, e5]
  · rw [image_comp, ← image_sdiff Φ.injective, ← image_sdiff Φ.injective, e6]
  · rw [image_comp, ← image_sdiff Φ.injective, ← image_sdiff Φ.injective, e7]

/-- An orientation-preserving linear automorphism carries positive twists of the framing of
relative framed links to positive twists. -/
theorem Directed.IsRelFramingTwist.map (ho : o.Preserves o' Φ) (hN : Φ '' N = N')
    (h1 : ∀ i, ∃ i', ∀ t, Φ (ξ i t) = ξ' i' t) (h2 : ∀ i', ∃ i, ∀ t, ξ' i' t = Φ (ξ i t))
    {L L' : Set V} (h : Directed.IsRelFramingTwist o N ξ L L') :
    Directed.IsRelFramingTwist o' N' ξ' (Φ '' L) (Φ '' L') := by
  obtain ⟨hL', φ, hφ, hφN, ⟨n, m, b, a, hpar, hL, hflat⟩, e1, e2, e3⟩ := h
  have hΦ := contMDiff_continuousLinearEquiv Φ
  refine ⟨hL'.map hN h1 h2, Φ ∘ φ, hφ.comp hΦ Φ.injective ho,
    image_comp_standardBall_subset hN hφN,
    ⟨n, m, _, _, hpar.map hN h1 h2, by rw [hL, image_union, bandSet_comp, arcSet_map],
      hflat.imp (IsCrossStrip.map Φ) (IsArcCrossStrip.map Φ)⟩, ?_, ?_, ?_⟩
  · rw [image_comp, image_comp, ← image_inter Φ.injective, e1]
  · rw [image_comp, image_comp, ← image_inter Φ.injective, e2]
  · rw [image_comp, ← image_sdiff Φ.injective, ← image_sdiff Φ.injective, e3]

/-- An orientation-preserving linear automorphism carries unions of relative framed links with a
trivial framed knot to such unions. -/
theorem Directed.IsRelTrivialUnion.map (ho : o.Preserves o' Φ) (hN : Φ '' N = N')
    (h1 : ∀ i, ∃ i', ∀ t, Φ (ξ i t) = ξ' i' t) (h2 : ∀ i', ∃ i, ∀ t, ξ' i' t = Φ (ξ i t))
    {L L' : Set V} (h : Directed.IsRelTrivialUnion o N ξ L L') :
    Directed.IsRelTrivialUnion o' N' ξ' (Φ '' L) (Φ '' L') := by
  obtain ⟨hL, hL', φ, hφ, hφN, hd, e⟩ := h
  have hΦ := contMDiff_continuousLinearEquiv Φ
  refine ⟨hL.map hN h1 h2, hL'.map hN h1 h2, Φ ∘ φ, hφ.comp hΦ Φ.injective ho,
    image_comp_standardBall_subset hN hφN, ?_, ?_⟩
  · rw [image_comp]
    exact (disjoint_image_iff Φ.injective).2 hd
  · rw [e, image_union, image_comp]

/-- A linear automorphism carries framed points on the boundary of a region to framed points on
the boundary of its image. -/
theorem IsFramedPoints.map (hN : Φ '' N = N') (h : IsFramedPoints 𝓘(ℝ, V) N ξ) :
    IsFramedPoints 𝓘(ℝ, V) N' (fun i t => Φ (ξ i t)) := by
  subst hN
  obtain ⟨hsm, hder, hinj, hbd⟩ := h
  have hΦ := contMDiff_continuousLinearEquiv Φ
  refine ⟨fun i => hΦ.comp_contMDiffOn (hsm i), fun i t ht => ?_,
    fun i j t ht t' ht' h => hinj i j t ht t' ht' (Φ.injective h),
    fun i t ht => (mem_regionBoundary_image_iff Φ N _).2 (hbd i t ht)⟩
  have h0 := hder i t ht
  rw [mfderivWithin_eq_fderivWithin] at h0 ⊢
  have hu : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1) t := uniqueDiffOn_Icc (by norm_num) t ht
  have h3 : fderivWithin ℝ (fun t => Φ (ξ i t)) (Icc (-1 : ℝ) 1) t =
      (Φ : V →L[ℝ] V).comp (fderivWithin ℝ (ξ i) (Icc (-1 : ℝ) 1) t) :=
    Φ.comp_fderivWithin hu
  rw [h3]
  intro hz
  apply h0
  refine ContinuousLinearMap.ext fun v => ?_
  have h4 : Φ (fderivWithin ℝ (ξ i) (Icc (-1 : ℝ) 1) t v) = 0 :=
    congrArg (fun A : ℝ →L[ℝ] V => A v) hz
  exact Φ.injective (h4.trans (map_zero Φ).symm)

/-- **Transport of the module by a linear automorphism.**  An orientation-preserving linear
automorphism `Φ` of a normed space which carries the region `N` onto `N'`, and the framed points
`ξ` onto the framed points `ξ'` up to their numbering, induces a linear equivalence of the
relative Kauffman skein modules divided by the relations removing a trivial component, which
sends the class of a relative framed link `L` to the class of `Φ(L)`. -/
theorem Directed.RelKauffmanSkeinModule.exists_linearEquiv_continuousLinearEquiv (Φ : V ≃L[ℝ] V)
    (ho : o.Preserves o' Φ) (hN : Φ '' N = N') {ξ' : Fin k → ℝ → V}
    (h1 : ∀ i, ∃ i', ∀ t, Φ (ξ i t) = ξ' i' t) (h2 : ∀ i', ∃ i, ∀ t, ξ' i' t = Φ (ξ i t))
    {R : Type*} [CommRing R] (a x : Rˣ) :
    ∃ f : (Directed.RelKauffmanSkeinModule o N ξ R a x ⧸
          Directed.RelKauffmanSkeinModule.trivialComponentRelations o N ξ R a x) ≃ₗ[R]
        (Directed.RelKauffmanSkeinModule o' N' ξ' R a x ⧸
          Directed.RelKauffmanSkeinModule.trivialComponentRelations o' N' ξ' R a x),
      ∀ (L : Directed.RelLink 𝓘(ℝ, V) N ξ) (L' : Directed.RelLink 𝓘(ℝ, V) N' ξ'), L'.1 = Φ '' L.1 →
        f ((Directed.RelKauffmanSkeinModule.trivialComponentRelations o N ξ R a x).mkQ
            (Directed.RelKauffmanSkeinModule.mk o N ξ R a x L)) =
          (Directed.RelKauffmanSkeinModule.trivialComponentRelations o' N' ξ' R a x).mkQ
            (Directed.RelKauffmanSkeinModule.mk o' N' ξ' R a x L') := by
  have ho' : o'.Preserves o Φ.symm :=
    ho.of_inverse (fun y => Φ.apply_symm_apply y)
      ((contMDiff_continuousLinearEquiv Φ).mdifferentiable (by simp))
      ((contMDiff_continuousLinearEquiv Φ.symm).mdifferentiable (by simp))
  have hN' : Φ.symm '' N' = N := by rw [← hN, Φ.symm_image_image]
  have h1' : ∀ i', ∃ i, ∀ t, Φ.symm (ξ' i' t) = ξ i t := fun i' => by
    obtain ⟨i, hi⟩ := h2 i'
    exact ⟨i, fun t => by rw [hi, Φ.symm_apply_apply]⟩
  have h2' : ∀ i, ∃ i', ∀ t, ξ i t = Φ.symm (ξ' i' t) := fun i => by
    obtain ⟨i', hi'⟩ := h1 i
    exact ⟨i', fun t => by rw [← hi', Φ.symm_apply_apply]⟩
  exact Directed.RelKauffmanSkeinModule.exists_linearEquiv_of_map a x (fun L => Φ '' L)
    (fun L => Φ.symm '' L) (fun _ h => h.map hN h1 h2) (fun _ _ h => h.map hN h1 h2)
    (fun _ _ _ _ h => h.map ho hN h1 h2) (fun _ _ h => h.map ho hN h1 h2)
    (fun _ _ h => h.map ho hN h1 h2) (fun _ h => h.map hN' h1' h2')
    (fun _ _ h => h.map hN' h1' h2') (fun _ _ _ _ h => h.map ho' hN' h1' h2')
    (fun _ _ h => h.map ho' hN' h1' h2') (fun _ _ h => h.map ho' hN' h1' h2')
    (fun L _ => Φ.symm_image_image L) (fun L _ => Φ.image_symm_image L)

end Linear

/-! ## Renumbering and reflection for the cylinder -/

namespace RelKauffmanCylinder

/-- **Renumbering the framed points** changes neither the relative links nor the
module; the matching is conjugated. -/
theorem exists_linearEquiv_relabel (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {R : Type*} [CommRing R]
    (a x : Rˣ) {k : ℕ} (ξ : Fin k → ℝ → E3) (σ : Equiv.Perm (Fin k)) :
    ∃ f : (Directed.RelKauffmanSkeinModule o cyl (fun i => ξ (σ i)) R a x ⧸
        Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl
        (fun i => ξ (σ i)) R a x) ≃ₗ[R]
        (Directed.RelKauffmanSkeinModule o cyl ξ R a x ⧸
          Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl ξ R a x),
      ∀ (L : Set E3) (hL : Directed.IsRelLink 𝓘(ℝ, E3) cyl (fun i => ξ (σ i)) L)
        (hL' : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L),
        f (qmk o (fun i => ξ (σ i)) a x ⟨L, hL⟩) = qmk o ξ a x ⟨L, hL'⟩ := by
  obtain ⟨f, hf⟩ := Directed.RelKauffmanSkeinModule.exists_linearEquiv_continuousLinearEquiv
    (o := o) (o' := o) (N := cyl) (N' := cyl) (ξ := fun i => ξ (σ i)) (ξ' := ξ)
    (ContinuousLinearEquiv.refl ℝ E3) (Manifold.Orientation.Preserves.id o) (image_id _)
    (fun i => ⟨σ i, fun _ => rfl⟩)
    (fun i' => ⟨σ⁻¹ i', fun t => by simp⟩) (R := R) a x
  exact ⟨f, fun L hL hL' => hf ⟨L, hL⟩ ⟨L, hL'⟩ (image_id L).symm⟩

/-- Renumbering the framed points does not change the parametrisations of relative links. -/
theorem isRelLinkParam_relabel {k : ℕ} (ξ : Fin k → ℝ → E3) (σ : Equiv.Perm (Fin k)) {n m : ℕ}
    (b : Fin n → ℝ × ℝ → E3) (a : Fin m → ℝ × ℝ → E3) :
    IsRelLinkParam 𝓘(ℝ, E3) cyl (fun i => ξ (σ i)) b a ↔ IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a := by
  constructor
  · intro h
    exact IsRelLinkParam.map (Φ := ContinuousLinearEquiv.refl ℝ E3) (image_id _)
      (fun i => ⟨σ i, fun _ => rfl⟩) (fun i' => ⟨σ⁻¹ i', fun t => by simp⟩) h
  · intro h
    exact IsRelLinkParam.map (Φ := ContinuousLinearEquiv.refl ℝ E3) (image_id _)
      (fun i => ⟨σ⁻¹ i, fun t => by simp⟩) (fun i' => ⟨σ i', fun _ => rfl⟩) h

/-- Renumbering and matchings. -/
theorem isMatched_relabel {n : ℕ} (ξ : Fin (2 * n) → ℝ → E3) (σ m : Equiv.Perm (Fin (2 * n)))
    (L : Set E3) : IsMatched (fun i => ξ (σ i)) m L ↔ IsMatched ξ (σ * m * σ⁻¹) L := by
  constructor
  · rintro ⟨a, hpar, hL, hm⟩
    refine ⟨a, (isRelLinkParam_relabel ξ σ _ a).1 hpar, hL, fun j => ?_⟩
    obtain ⟨i, hi0, hi1⟩ := hm j
    exact ⟨σ i, hi0, by simpa using hi1⟩
  · rintro ⟨a, hpar, hL, hm⟩
    refine ⟨a, (isRelLinkParam_relabel ξ σ _ a).2 hpar, hL, fun j => ?_⟩
    obtain ⟨i, hi0, hi1⟩ := hm j
    exact ⟨σ⁻¹ i, by simpa using hi0, by simpa using hi1⟩

/-- The matrix of the reflection of `ℝ³` in the plane `y = 0`. -/
def sideMirrorMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, -1, 0; 0, 0, 1]

/-- The reflection has determinant `-1`. -/
theorem det_sideMirrorMatrix : sideMirrorMatrix.det = -1 := by
  simp [sideMirrorMatrix, Matrix.det_fin_three]

/-- The reflection of `ℝ³` in the plane `y = 0`, as a linear map. -/
def sideMirrorLin : E3 →ₗ[ℝ] E3 :=
  Matrix.toLpLin 2 2 sideMirrorMatrix

/-- The reflection has determinant `-1` as a linear map. -/
theorem det_sideMirrorLin : LinearMap.det sideMirrorLin = -1 := by
  unfold sideMirrorLin
  rw [Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, det_sideMirrorMatrix]

/-- The reflection sends `(x, y, z)` to `(x, -y, z)`. -/
theorem sideMirrorLin_apply (p : E3) : sideMirrorLin p = !₂[p 0, -p 1, p 2] := by
  ext k
  fin_cases k <;>
    simp [sideMirrorLin, sideMirrorMatrix, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]

/-- The reflection of `ℝ³` in the plane `y = 0`, `(x, y, z) ↦ (x, -y, z)`, as a continuous
linear equivalence. -/
def sideMirror : E3 ≃L[ℝ] E3 :=
  (LinearMap.equivOfDetNeZero sideMirrorLin
    (by rw [det_sideMirrorLin]; norm_num)).toContinuousLinearEquiv

/-- The reflection sends `(x, y, z)` to `(x, -y, z)`. -/
theorem sideMirror_apply (p : E3) : sideMirror p = !₂[p 0, -p 1, p 2] :=
  sideMirrorLin_apply p

/-- The reflection as a function. -/
theorem coe_sideMirror : (sideMirror : E3 → E3) = fun p => !₂[p 0, -p 1, p 2] :=
  funext sideMirror_apply

/-- The reflection is an involution. -/
theorem sideMirror_sideMirror (p : E3) : sideMirror (sideMirror p) = p := by
  rw [sideMirror_apply, sideMirror_apply]
  ext k
  fin_cases k <;> simp

/-- The reflection is its own inverse. -/
theorem sideMirror_symm_apply (p : E3) : sideMirror.symm p = sideMirror p := by
  rw [ContinuousLinearEquiv.symm_apply_eq, sideMirror_sideMirror]

/-- The reflection maps the cylinder onto itself. -/
theorem image_sideMirror_cyl : sideMirror '' cyl = cyl := by
  ext p
  rw [ContinuousLinearEquiv.image_eq_preimage_symm, mem_preimage, sideMirror_symm_apply,
    sideMirror_apply]
  simp [cyl]

/-- The reflection reverses the standard orientation of `ℝ³`. -/
theorem preserves_sideMirror :
    (-Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      sideMirror := by
  have h := Manifold.Orientation.preserves_ofModel_continuousLinearEquiv sideMirror
    (Orientation.reindex ℝ E3 (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation)
  have hmap : Orientation.map (Fin (Module.finrank ℝ E3)) sideMirror.toLinearEquiv
      (Orientation.reindex ℝ E3 (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) =
      -Orientation.reindex ℝ E3 (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation := by
    rw [Orientation.map_eq_neg_iff_det_neg _ _ (by simp)]
    have : (sideMirror.toLinearEquiv : E3 →ₗ[ℝ] E3) = sideMirrorLin := by
      ext p : 1
      rfl
    rw [this, det_sideMirrorLin]
    norm_num
  rw [hmap] at h
  have h' : (Manifold.Orientation.euclidean 3).Preserves (-Manifold.Orientation.euclidean 3)
      sideMirror := h
  rw [← Manifold.Orientation.preserves_neg_neg_iff, Manifold.Orientation.neg_neg] at h'
  exact h'

/-- **The other orientation.**  The reflection `(x, y, z) ↦ (x, -y, z)` maps the
cylinder to itself and carries the module of the opposite orientation with the framed points
`ξ` to the module of the standard orientation with the reflected framed points, class to class;
links of rectangles keep their matching. -/
theorem exists_linearEquiv_mirror {R : Type*} [CommRing R] (a x : Rˣ) {k : ℕ}
    (ξ : Fin k → ℝ → E3) (_hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ) :
    ∃ f : (Directed.RelKauffmanSkeinModule (-Manifold.Orientation.euclidean 3) cyl ξ R a x ⧸
        Directed.RelKauffmanSkeinModule.trivialComponentRelations
          (-Manifold.Orientation.euclidean 3) cyl ξ
          R a x) ≃ₗ[R]
        (Directed.RelKauffmanSkeinModule (Manifold.Orientation.euclidean 3) cyl
            (fun i t => (!₂[ξ i t 0, -ξ i t 1, ξ i t 2] : E3)) R a x ⧸
          Directed.RelKauffmanSkeinModule.trivialComponentRelations
            (Manifold.Orientation.euclidean 3) cyl
            (fun i t => (!₂[ξ i t 0, -ξ i t 1, ξ i t 2] : E3)) R a x),
      ∀ (L : Directed.RelLink 𝓘(ℝ, E3) cyl ξ)
        (L' : Directed.RelLink 𝓘(ℝ, E3) cyl (fun i t => (!₂[ξ i t 0, -ξ i t 1, ξ i t 2] : E3))),
        L'.1 = (fun p : E3 => (!₂[p 0, -p 1, p 2] : E3)) '' L.1 →
        f (qmk (-Manifold.Orientation.euclidean 3) ξ a x L) =
          qmk (Manifold.Orientation.euclidean 3) _ a x L' := by
  obtain ⟨f, hf⟩ := Directed.RelKauffmanSkeinModule.exists_linearEquiv_continuousLinearEquiv
    (N := cyl) (N' := cyl) (ξ := ξ) (ξ' := fun i t => (!₂[ξ i t 0, -ξ i t 1, ξ i t 2] : E3))
    sideMirror preserves_sideMirror image_sideMirror_cyl
    (fun i => ⟨i, fun t => sideMirror_apply _⟩) (fun i => ⟨i, fun t => (sideMirror_apply _).symm⟩)
    (R := R) a x
  exact ⟨f, fun L L' hL' => hf L L' (by rw [hL', coe_sideMirror])⟩

/-- The reflection and links of rectangles. -/
theorem isMatched_mirror {n : ℕ} (ξ : Fin (2 * n) → ℝ → E3) (m : Equiv.Perm (Fin (2 * n)))
    (L : Set E3) :
    IsMatched (fun i t => (!₂[ξ i t 0, -ξ i t 1, ξ i t 2] : E3)) m
        ((fun p : E3 => (!₂[p 0, -p 1, p 2] : E3)) '' L) ↔ IsMatched ξ m L := by
  rw [← coe_sideMirror]
  constructor
  · rintro ⟨a, hpar, hL, hm⟩
    have hpar' := IsRelLinkParam.map (Φ := sideMirror) (ξ' := ξ) image_sideMirror_cyl
      (fun i => ⟨i, fun t => by rw [← sideMirror_apply, sideMirror_sideMirror]⟩)
      (fun i => ⟨i, fun t => by rw [← sideMirror_apply, sideMirror_sideMirror]⟩) hpar
    refine ⟨fun j p => sideMirror (a j p), hpar'.of_fin_zero, ?_, fun j => ?_⟩
    · rw [arcSet_map, ← hL, ← image_comp]
      have h1 : (sideMirror : E3 → E3) ∘ sideMirror = id := funext sideMirror_sideMirror
      rw [h1, image_id]
    · obtain ⟨i, hi0, hi1⟩ := hm j
      beta_reduce at hi0 hi1
      refine ⟨i, ?_, ?_⟩
      · show sideMirror (a j (0, 0)) = ξ i 0
        rw [hi0, ← sideMirror_apply, sideMirror_sideMirror]
      · show sideMirror (a j (1, 0)) = ξ (m i) 0
        rw [hi1, ← sideMirror_apply, sideMirror_sideMirror]
  · rintro ⟨a, hpar, hL, hm⟩
    have hpar' := IsRelLinkParam.map (Φ := sideMirror)
      (ξ' := fun i t => (!₂[ξ i t 0, -ξ i t 1, ξ i t 2] : E3)) image_sideMirror_cyl
      (fun i => ⟨i, fun t => sideMirror_apply _⟩) (fun i => ⟨i, fun t => (sideMirror_apply _).symm⟩)
      hpar
    refine ⟨fun j p => sideMirror (a j p), hpar'.of_fin_zero, by rw [arcSet_map, hL],
      fun j => ?_⟩
    obtain ⟨i, hi0, hi1⟩ := hm j
    refine ⟨i, ?_, ?_⟩
    · show sideMirror (a j (0, 0)) = _
      rw [hi0, sideMirror_apply]
    · show sideMirror (a j (1, 0)) = _
      rw [hi1, sideMirror_apply]

/-- The reflected framed points are framed points on the lateral surface. -/
theorem isFramedPoints_mirror {k : ℕ} (ξ : Fin k → ℝ → E3) (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1) :
    IsFramedPoints 𝓘(ℝ, E3) cyl (fun i t => (!₂[ξ i t 0, -ξ i t 1, ξ i t 2] : E3)) ∧
      ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
        (!₂[ξ i t 0, -ξ i t 1, ξ i t 2] : E3) 0 ^ 2 + (!₂[ξ i t 0, -ξ i t 1, ξ i t 2] : E3) 1 ^ 2 =
          1 := by
  refine ⟨?_, fun i t ht => ?_⟩
  · have h := IsFramedPoints.map (Φ := sideMirror) image_sideMirror_cyl hξ
    have he : (fun i t => sideMirror (ξ i t)) =
        fun i t => (!₂[ξ i t 0, -ξ i t 1, ξ i t 2] : E3) :=
      funext fun i => funext fun t => sideMirror_apply _
    rw [he] at h
    exact h
  · have h := hside i t ht
    simpa using h

end RelKauffmanCylinder

end Skein
