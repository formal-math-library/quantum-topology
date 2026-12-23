/-
Embeddings of marked surfaces: the image of a tangle, and the homomorphism of skein algebras.
-/
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Skein.ArcTangle
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.MullerAlgebra
import Canon.Lemmas.Skein.TangleEnds
import Canon.Lemmas.Skein.TangleStack

/-!
# Embeddings of marked surfaces and their skein algebras

Let `j : S → S'` be a smooth injective orientation-preserving map between oriented surfaces with
marked sets `P` and `P'`, which sends boundary points to boundary points and marked points to
marked points, and does not join two components of `P` inside `P'`: an *embedding of marked
surfaces*, for instance the inclusion of an open piece of `S'` that contains all the marked
points it touches.  The map `(x, t) ↦ (j x, t)` of the thickened surfaces then carries
`P`-tangles to `P'`-tangles, isotopies to isotopies, skein triples to skein triples, and unions
with a trivial loop or a trivial arc to unions of the same kind; it commutes with stacking.
Hence it induces a homomorphism of the skein algebras of the marked surfaces.

## Main definitions and statements

* `Skein.IsMarkedEmbedding o o' P P' j`: the hypotheses on `j`.
* `Skein.IsMarkedEmbedding.isTangleParam`: the image of a parametrised tangle.
* `Skein.StatedTangle.mapEmbedding`: the image of a stated tangle, with
  `Skein.StatedTangle.IsotopicB.mapEmbedding`, `Skein.StatedTangle.IsSkeinTriple.mapEmbedding`,
  `Skein.StatedTangle.IsTrivialLoopUnion.mapEmbedding`,
  `Skein.StatedTangle.IsContractibleArcUnion.mapEmbedding` and
  `Skein.StatedTangle.mapEmbedding_stack`.
* `Skein.StatedTangle.mapEmbedding_arcTangle`: the image of a tangle with one rectangle.
* `Skein.MullerSkein.exists_algHom_mapEmbedding`: the homomorphism of skein algebras that sends
  the class of a tangle to the class of its image.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']

/-- The map `j : S → S'` is an *embedding of marked surfaces* from `(S, P)` to `(S', P')`, for
the orientations `o` and `o'`: it is smooth, injective and orientation preserving, it sends
boundary points to boundary points and points of `P` to points of `P'`, and two points of `P`
whose images lie in one connected component of `P'` lie in one connected component of `P`. -/
structure IsMarkedEmbedding (o : Manifold.Orientation I S) (o' : Manifold.Orientation I' S')
    (P : Set S) (P' : Set S') (j : S → S') : Prop where
  contMDiff : ContMDiff I I' ∞ j
  injective : Function.Injective j
  preserves : o.Preserves o' j
  boundary : ∀ x ∈ I.boundary S, j x ∈ I'.boundary S'
  mapsTo : ∀ x ∈ P, j x ∈ P'
  component : ∀ x ∈ P, ∀ y ∈ P,
    connectedComponentIn P' (j x) = connectedComponentIn P' (j y) →
      connectedComponentIn P x = connectedComponentIn P y

namespace IsMarkedEmbedding

variable {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'} {P : Set S}
  {P' : Set S'} {j : S → S'}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- An embedding of marked surfaces sends a point to a boundary point exactly when the point is a
boundary point. -/
theorem mem_boundary_iff (h : IsMarkedEmbedding o o' P P' j) {x : S} :
    j x ∈ I'.boundary S' ↔ x ∈ I.boundary S := by
  refine ⟨fun hx => ?_, h.boundary x⟩
  by_contra hx'
  have h1 : I.IsInteriorPoint x := by
    rw [← ModelWithCorners.compl_interior] at hx'
    exact not_not.1 hx'
  have h2 : I'.IsInteriorPoint (j x) := isInteriorPoint_of_preserves h.contMDiff h.preserves h1
  rw [← ModelWithCorners.compl_interior] at hx
  exact hx h2

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The map of the thickened surfaces given by an embedding of marked surfaces is smooth. -/
theorem contMDiff_prodMap (h : IsMarkedEmbedding o o' P P' j) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map j (id : ℝ → ℝ)) :=
  h.contMDiff.prodMap contMDiff_id

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The map of the thickened surfaces given by an embedding of marked surfaces is injective. -/
theorem injective_prodMap (h : IsMarkedEmbedding o o' P P' j) :
    Function.Injective (Prod.map j (id : ℝ → ℝ)) :=
  h.injective.prodMap Function.injective_id

/-- The map of the thickened surfaces given by an embedding of marked surfaces preserves the
orientations of the thickened surfaces. -/
theorem preserves_prodMap (h : IsMarkedEmbedding o o' P P' j) :
    (thickenedOrientation o).Preserves (thickenedOrientation o') (Prod.map j (id : ℝ → ℝ)) :=
  Manifold.Orientation.Preserves.prodMap h.preserves
    (fun x => Manifold.Orientation.preservesAt_id _ x)
    (h.contMDiff.mdifferentiable (by simp)) mdifferentiable_id

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The map of the thickened surfaces given by an embedding of marked surfaces sends a point to a
boundary point exactly when the point is a boundary point. -/
theorem prodMap_mem_boundary_iff (h : IsMarkedEmbedding o o' P P' j) {p : S × ℝ} :
    Prod.map j (id : ℝ → ℝ) p ∈ (I'.prod 𝓘(ℝ, ℝ)).boundary (S' × ℝ) ↔
      p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
  rw [TangleStack.mem_boundary_prod_real_iff, TangleStack.mem_boundary_prod_real_iff]
  exact h.mem_boundary_iff

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- An embedding of marked surfaces carries a system of bands of the thickened surface to a
system of bands. -/
theorem isBandSystem (h : IsMarkedEmbedding o o' P P' j)
    (hc : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a) :
    IsBandSystem (I'.prod 𝓘(ℝ, ℝ)) (fun i => Prod.map j (id : ℝ → ℝ) ∘ c i)
      (fun k => Prod.map j (id : ℝ → ℝ) ∘ a k) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  refine ⟨h1.comp_of_preserves h.contMDiff_prodMap h.injective_prodMap h.preserves_prodMap,
    fun k => h.contMDiff_prodMap.comp_contMDiffOn (h2 k), fun k p hp => ?_,
    fun k k' p hp p' hp' heq => h4 k k' p hp p' hp' (h.injective_prodMap heq),
    fun k p hp => h.prodMap_mem_boundary_iff.trans (h5 k p hp), ?_⟩
  · have hd : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) (Prod.map j (id : ℝ → ℝ))
        (a k p) := h.contMDiff_prodMap.mdifferentiableAt (by simp)
    rw [mfderiv_comp_mfderivWithin p hd (((h2 k).mdifferentiableOn (by simp)) p hp)
      (TangleStack.uniqueMDiffOn_bandRect p hp)]
    exact (injective_mfderiv_of_preserves h.preserves_prodMap _).comp (h3 k p hp)
  · rw [TangleStack.bandSet_comp, TangleStack.arcBandSet_comp]
    exact (disjoint_image_iff h.injective_prodMap).2 h6

/-- An embedding of marked surfaces from `(S, P)` to `(S', P')` carries a boundary tangle with
end locus `P` to a boundary tangle with end locus `P'`. -/
theorem isTangleParam (h : IsMarkedEmbedding o o' P P' j) (hc : IsTangleParam I P c a) :
    IsTangleParam I' P' (fun i => Prod.map j (id : ℝ → ℝ) ∘ c i)
      (fun k => Prod.map j (id : ℝ → ℝ) ∘ a k) := by
  refine ⟨h.isBandSystem hc.1, fun k t ht s hs => ?_, fun k t ht => hc.2.2.1 k t ht, ?_⟩
  · have h2 := hc.2.1 k t ht s hs
    exact ⟨h.mapsTo _ h2.1, congrArg j h2.2⟩
  · rw [TangleStack.bandSystemSet_comp]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpb hqb hpq hheight
    have hpb' := h.prodMap_mem_boundary_iff.1 hpb
    have hqb' := h.prodMap_mem_boundary_iff.1 hqb
    have hpP : p.1 ∈ P := by
      obtain ⟨k, t, ht, s, hs, rfl⟩ := hc.exists_end_of_mem_boundary hp hpb'
      exact (hc.2.1 k t ht s hs).1
    have hqP : q.1 ∈ P := by
      obtain ⟨k, t, ht, s, hs, rfl⟩ := hc.exists_end_of_mem_boundary hq hqb'
      exact (hc.2.1 k t ht s hs).1
    rw [hc.2.2.2 p hp q hq hpb' hqb' (h.component p.1 hpP q.1 hqP hpq) hheight]

end IsMarkedEmbedding

namespace StatedTangle

variable {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'} {P : Set S}
  {P' : Set S'} {j : S → S'} {L : Type*}

/-- The image of a stated tangle of the marked surface `(S, P)` under an embedding of marked
surfaces into `(S', P')`: the image of its bands and of its labelled ends under the map
`(x, t) ↦ (j x, t)` of the thickened surfaces. -/
def mapEmbedding (h : IsMarkedEmbedding o o' P P' j) (T : StatedTangle I P L) :
    StatedTangle I' P' L :=
  ⟨(Prod.map j (id : ℝ → ℝ) '' T.1.1, fun l => Prod.map j (id : ℝ → ℝ) '' T.1.2 l), by
    obtain ⟨n, m, c, a, σ, hc, hB, he⟩ := T.2
    refine ⟨n, m, fun i => Prod.map j (id : ℝ → ℝ) ∘ c i, fun k => Prod.map j (id : ℝ → ℝ) ∘ a k,
      σ, h.isTangleParam hc, ?_, ?_⟩
    · rw [TangleStack.bandSystemSet_comp, hB]
    · funext l
      rw [TangleStack.bandEnds_comp, he]⟩

/-- The bands of the image of a stated tangle. -/
theorem mapEmbedding_fst (h : IsMarkedEmbedding o o' P P' j) (T : StatedTangle I P L) :
    (T.mapEmbedding h).1.1 = Prod.map j (id : ℝ → ℝ) '' T.1.1 :=
  rfl

/-- The ends with a given label of the image of a stated tangle. -/
theorem mapEmbedding_snd (h : IsMarkedEmbedding o o' P P' j) (T : StatedTangle I P L) (l : L) :
    (T.mapEmbedding h).1.2 l = Prod.map j (id : ℝ → ℝ) '' T.1.2 l :=
  rfl

/-- The image of a stated tangle given by a parametrisation is given by the composed
parametrisation. -/
theorem mapEmbedding_eq_of_eq (h : IsMarkedEmbedding o o' P P' j) {T : StatedTangle I P L}
    {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {σ : Fin m → Bool → L}
    (hT : T.1 = (bandSystemSet c a, bandEnds a σ)) :
    (T.mapEmbedding h).1 = (bandSystemSet (fun i => Prod.map j (id : ℝ → ℝ) ∘ c i)
      (fun k => Prod.map j (id : ℝ → ℝ) ∘ a k),
      bandEnds (fun k => Prod.map j (id : ℝ → ℝ) ∘ a k) σ) := by
  refine Prod.ext ?_ (funext fun l => ?_)
  · rw [mapEmbedding_fst, hT]
    exact (TangleStack.bandSystemSet_comp _ c a).symm
  · rw [mapEmbedding_snd, hT]
    exact (TangleStack.bandEnds_comp _ a σ l).symm

/-- The image of a tangle with one rectangle under an embedding of marked surfaces is the tangle
with one rectangle of any parametrisation that agrees on the rectangle `[0, 1] × [-1, 1]` with
the composed one. -/
theorem mapEmbedding_arcTangle (h : IsMarkedEmbedding o o' P P' j) {a : ℝ × ℝ → S × ℝ}
    {a' : ℝ × ℝ → S' × ℝ}
    (ha : IsTangleParam I P (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a))
    (ha' : IsTangleParam I' P' (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a'))
    (heq : ∀ p ∈ bandRect, Prod.map j (id : ℝ → ℝ) (a p) = a' p) (ε₁ ε₂ : L) :
    (arcTangle ha ε₁ ε₂).mapEmbedding h = arcTangle ha' ε₁ ε₂ := by
  have h0 : ∀ s ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), s) ∈ bandRect := fun s hs =>
    ⟨⟨le_rfl, zero_le_one⟩, hs⟩
  have h1 : ∀ s ∈ Icc (-1 : ℝ) 1, ((1 : ℝ), s) ∈ bandRect := fun s hs =>
    ⟨⟨zero_le_one, le_rfl⟩, hs⟩
  refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
  · rw [mapEmbedding_fst, arcTangle_bands, arcTangle_bands, image_image]
    exact image_congr heq
  · ext x
    rw [mapEmbedding_snd, mem_arcTangle_ends]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨s, hs, hy⟩ := (mem_arcTangle_ends ha ε₁ ε₂ l y).1 hy
      refine ⟨s, hs, ?_⟩
      rcases hy with ⟨e, rfl⟩ | ⟨e, rfl⟩
      · exact Or.inl ⟨e, (heq _ (h0 s hs)).symm⟩
      · exact Or.inr ⟨e, (heq _ (h1 s hs)).symm⟩
    · rintro ⟨s, hs, hx⟩
      rcases hx with ⟨e, rfl⟩ | ⟨e, rfl⟩
      · exact ⟨a (0, s), (mem_arcTangle_ends ha ε₁ ε₂ l _).2 ⟨s, hs, Or.inl ⟨e, rfl⟩⟩,
          heq _ (h0 s hs)⟩
      · exact ⟨a (1, s), (mem_arcTangle_ends ha ε₁ ε₂ l _).2 ⟨s, hs, Or.inr ⟨e, rfl⟩⟩,
          heq _ (h1 s hs)⟩

/-- An embedding of marked surfaces carries isotopic tangles to isotopic tangles. -/
theorem IsotopicB.mapEmbedding (h : IsMarkedEmbedding o o' P P' j) {T T' : StatedTangle I P L}
    (hT : T.IsotopicB T') : (T.mapEmbedding h).IsotopicB (T'.mapEmbedding h) := by
  obtain ⟨n, m, c, a, σ, hsm, hpar, h0, h1⟩ := hT
  refine ⟨n, m, fun u i => Prod.map j (id : ℝ → ℝ) ∘ c u i,
    fun u k => Prod.map j (id : ℝ → ℝ) ∘ a u k, σ,
    ⟨fun i => h.contMDiff_prodMap.comp (hsm.1 i),
      fun k => h.contMDiff_prodMap.comp_contMDiffOn (hsm.2 k)⟩,
    fun u hu => h.isTangleParam (hpar u hu), mapEmbedding_eq_of_eq h h0,
    mapEmbedding_eq_of_eq h h1⟩

/-- An embedding of marked surfaces carries skein triples to skein triples. -/
theorem IsSkeinTriple.mapEmbedding (h : IsMarkedEmbedding o o' P P' j)
    {Tp T0 Ti : StatedTangle I P L} (hT : IsSkeinTriple o Tp T0 Ti) :
    IsSkeinTriple o' (Tp.mapEmbedding h) (T0.mapEmbedding h) (Ti.mapEmbedding h) := by
  obtain ⟨φ, hφ, ⟨n, m, c, a, hc, hTp, hover, hunder⟩, hp, h0, hi, hp0, hpi, he0, hei⟩ := hT
  have hinj := h.injective_prodMap
  have himg : (Prod.map j (id : ℝ → ℝ) ∘ φ) '' standardBall =
      Prod.map j (id : ℝ → ℝ) '' (φ '' standardBall) := image_comp _ _ _
  refine ⟨Prod.map j (id : ℝ → ℝ) ∘ φ,
    hφ.comp h.contMDiff_prodMap hinj h.preserves_prodMap,
    ⟨n, m, fun i => Prod.map j (id : ℝ → ℝ) ∘ c i, fun k => Prod.map j (id : ℝ → ℝ) ∘ a k,
      h.isTangleParam hc, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mapEmbedding_fst, hTp, TangleStack.bandSystemSet_comp]
  · rcases hover with ⟨i, t₀, r, e, hr, he, hs⟩ | ⟨k, t₀, r, e, hr, he, hs⟩
    · exact Or.inl ⟨i, t₀, r, e, hr, he, fun t ht s hs' =>
        congrArg (Prod.map j (id : ℝ → ℝ)) (hs t ht s hs')⟩
    · exact Or.inr ⟨k, t₀, r, e, hr, he, fun t ht s hs' =>
        ⟨(hs t ht s hs').1, (hs t ht s hs').2.1,
          congrArg (Prod.map j (id : ℝ → ℝ)) (hs t ht s hs').2.2⟩⟩
  · rcases hunder with ⟨i, t₀, r, e, hr, he, hs⟩ | ⟨k, t₀, r, e, hr, he, hs⟩
    · exact Or.inl ⟨i, t₀, r, e, hr, he, fun t ht s hs' =>
        congrArg (Prod.map j (id : ℝ → ℝ)) (hs t ht s hs')⟩
    · exact Or.inr ⟨k, t₀, r, e, hr, he, fun t ht s hs' =>
        ⟨(hs t ht s hs').1, (hs t ht s hs').2.1,
          congrArg (Prod.map j (id : ℝ → ℝ)) (hs t ht s hs').2.2⟩⟩
  · rw [mapEmbedding_fst, himg, ← image_inter hinj, hp, image_comp]
  · rw [mapEmbedding_fst, himg, ← image_inter hinj, h0, image_comp]
  · rw [mapEmbedding_fst, himg, ← image_inter hinj, hi, image_comp]
  · rw [mapEmbedding_fst, mapEmbedding_fst, himg, ← image_sdiff hinj, ← image_sdiff hinj, hp0]
  · rw [mapEmbedding_fst, mapEmbedding_fst, himg, ← image_sdiff hinj, ← image_sdiff hinj, hpi]
  · funext l
    rw [mapEmbedding_snd, mapEmbedding_snd, he0]
  · funext l
    rw [mapEmbedding_snd, mapEmbedding_snd, hei]

/-- An embedding of marked surfaces carries the union of a tangle with a trivial loop to the
union of the image of the tangle with a trivial loop. -/
theorem IsTrivialLoopUnion.mapEmbedding (h : IsMarkedEmbedding o o' P P' j)
    {T T' : StatedTangle I P L} (hT : IsTrivialLoopUnion o T T') :
    IsTrivialLoopUnion o' (T.mapEmbedding h) (T'.mapEmbedding h) := by
  obtain ⟨φ, hφ, hdisj, hT', he⟩ := hT
  have hinj := h.injective_prodMap
  refine ⟨Prod.map j (id : ℝ → ℝ) ∘ φ,
    hφ.comp h.contMDiff_prodMap hinj h.preserves_prodMap, ?_, ?_, ?_⟩
  · rw [mapEmbedding_fst, image_comp]
    exact (disjoint_image_iff hinj).2 hdisj
  · rw [mapEmbedding_fst, mapEmbedding_fst, hT', image_union, image_comp]
  · funext l
    rw [mapEmbedding_snd, mapEmbedding_snd, he]

/-- An embedding of marked surfaces carries the union of a tangle with a trivial arc to the
union of the image of the tangle with a trivial arc. -/
theorem IsContractibleArcUnion.mapEmbedding (h : IsMarkedEmbedding o o' P P' j)
    {T T' : StatedTangle I P L} (hT : T.IsContractibleArcUnion T') :
    (T.mapEmbedding h).IsContractibleArcUnion (T'.mapEmbedding h) := by
  obtain ⟨n, m, c, a, σ, k, D, hc, hT', hT0, hD, htop, hside, hDinj, hdisj⟩ := hT
  have hinj := h.injective_prodMap
  refine ⟨n, m, fun i => Prod.map j (id : ℝ → ℝ) ∘ c i, fun k => Prod.map j (id : ℝ → ℝ) ∘ a k,
    σ, k, Prod.map j (id : ℝ → ℝ) ∘ D, h.isTangleParam hc, mapEmbedding_eq_of_eq h hT', ?_,
    h.contMDiff_prodMap.continuous.comp_continuousOn hD, fun t ht => ?_, fun u hu => ?_,
    fun p hp p' hp' hpp => hDinj p hp p' hp' (hinj hpp), ?_⟩
  · refine Prod.ext ?_ (funext fun l => ?_)
    · rw [mapEmbedding_fst, hT0]
      change Prod.map j (id : ℝ → ℝ) '' (bandSystemSet c a \ a k '' bandRect) =
        bandSystemSet (fun i => Prod.map j (id : ℝ → ℝ) ∘ c i)
          (fun k => Prod.map j (id : ℝ → ℝ) ∘ a k) \ (Prod.map j (id : ℝ → ℝ) ∘ a k) '' bandRect
      rw [image_sdiff hinj, TangleStack.bandSystemSet_comp, image_comp]
    · rw [mapEmbedding_snd, hT0]
      change Prod.map j (id : ℝ → ℝ) '' (bandEnds a σ l \ a k '' bandRect) =
        bandEnds (fun k => Prod.map j (id : ℝ → ℝ) ∘ a k) σ l \
          (Prod.map j (id : ℝ → ℝ) ∘ a k) '' bandRect
      rw [image_sdiff hinj, TangleStack.bandEnds_comp, image_comp]
  · exact ⟨congrArg (Prod.map j (id : ℝ → ℝ)) (htop t ht).1, h.mapsTo _ (htop t ht).2⟩
  · exact ⟨congrArg (Prod.map j (id : ℝ → ℝ)) (hside u hu).1,
      congrArg (Prod.map j (id : ℝ → ℝ)) (hside u hu).2⟩
  · rw [mapEmbedding_fst, image_comp]
    exact (disjoint_image_iff hinj).2 hdisj

/-- The image of the empty tangle is the empty tangle. -/
theorem mapEmbedding_empty (h : IsMarkedEmbedding o o' P P' j) :
    (empty I P L).mapEmbedding h = empty I' P' L :=
  Subtype.ext (Prod.ext (image_empty _) (funext fun _ => image_empty _))

/-- The image of a stack of two tangles is the stack of their images. -/
theorem mapEmbedding_stack (h : IsMarkedEmbedding o o' P P' j) (T₁ T₂ : StatedTangle I P L) :
    (T₁.stack T₂).mapEmbedding h = (T₁.mapEmbedding h).stack (T₂.mapEmbedding h) := by
  have key : ∀ (g : ℝ → ℝ) (A : Set (S × ℝ)),
      Prod.map j (id : ℝ → ℝ) '' (Prod.map (id : S → S) g '' A) =
        Prod.map (id : S' → S') g '' (Prod.map j (id : ℝ → ℝ) '' A) := by
    intro g A
    rw [image_image, image_image]
    rfl
  refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
  · change Prod.map j (id : ℝ → ℝ) '' (_ ∪ _) = _ ∪ _
    rw [image_union, key, key]
    rfl
  · change Prod.map j (id : ℝ → ℝ) '' (_ ∪ _) = _ ∪ _
    rw [image_union, key, key]
    rfl

end StatedTangle

namespace MullerSkein

variable {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'} {P : Set S}
  {P' : Set S'} {j : S → S'}

/-- **An embedding of marked surfaces induces a homomorphism of skein algebras**: there is a
homomorphism from the skein algebra of `(S, P)` to the skein algebra of `(S', P')` that sends
the class of every tangle to the class of its image. -/
theorem exists_algHom_mapEmbedding (h : IsMarkedEmbedding o o' P P' j) (R : Type*) [CommRing R]
    (q : Rˣ) :
    ∃ F : MullerSkein o P R q →ₐ[R] MullerSkein o' P' R q,
      ∀ T : StatedTangle I P Unit, F (mk o P R q T) = mk o' P' R q (T.mapEmbedding h) := by
  obtain ⟨F, hF⟩ := exists_lift o P R q (fun T => mk o' P' R q (T.mapEmbedding h))
    (fun T T' hT => mk_eq_of_isotopic o' P' R q (hT.mapEmbedding h))
    (fun Tp T0 Ti hT => mk_skein o' P' R q (hT.mapEmbedding h))
    (fun T T' hT => mk_trivialLoop o' P' R q (hT.mapEmbedding h))
    (fun T T' hT => mk_contractibleArc o' P' R q (hT.mapEmbedding h))
  have hmul : ∀ x y, F (x * y) = F x * F y := by
    intro x y
    induction x using induction_on with
    | hmk T₁ =>
      induction y using induction_on with
      | hmk T₂ =>
        rw [mk_mul_mk, hF, hF, hF, mk_mul_mk, StatedTangle.mapEmbedding_stack]
      | hzero => simp
      | hadd y₁ y₂ h₁ h₂ => rw [mul_add, map_add, map_add, mul_add, h₁, h₂]
      | hsmul r y hy => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hy]
    | hzero => simp
    | hadd x₁ x₂ h₁ h₂ => rw [add_mul, map_add, map_add, add_mul, h₁, h₂]
    | hsmul r x hx => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hx]
  have hone : F 1 = 1 := by
    rw [one_def, hF, StatedTangle.mapEmbedding_empty, ← one_def]
  exact ⟨AlgHom.ofLinearMap F hone hmul, hF⟩

end MullerSkein

end Skein
