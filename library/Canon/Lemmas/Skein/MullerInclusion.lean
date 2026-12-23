/-
Images of the tangles of a marked surface under a map of surfaces that respects the marked points.
-/
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.MullerAlgebra
import Canon.Lemmas.Skein.TangleEnds
import Canon.Lemmas.Skein.TangleStack

/-!
# Tangles of a marked surface under maps of surfaces

Let `j : S → S'` be a smooth injective orientation-preserving map between oriented surfaces with
sets `P` and `P'` of marked points, such that `j` sends `P` into `P'`, sends the points of `P` on
the boundary of `S` to boundary points of `S'`, and does not join two components of `P` inside
`P'`.  Nothing is asked of the other boundary points of `S`: they may go to interior points of
`S'`, as for a piece of a surface cut out by curves.  The map `(x, t) ↦ (j x, t)` of the
thickened surfaces then carries `P`-tangles to `P'`-tangles, isotopies to isotopies, skein
triples to skein triples, and unions with a trivial loop or a trivial arc to unions of the same
kind, and it commutes with stacking.  Hence it induces a homomorphism of the skein algebras of
the marked surfaces.

## Main definitions and statements

* `Skein.tangleImage j T`: the images of the bands and of the labelled ends of a tangle.
* `Skein.IsTangleParam.comp_prodMap`, `Skein.IsStatedTangle.tangleImage`: the image of a tangle
  is a tangle.
* `Skein.StatedTangle.IsotopicB.of_tangleImage`, `Skein.StatedTangle.IsSkeinTriple.of_tangleImage`,
  `Skein.StatedTangle.IsTrivialLoopUnion.of_tangleImage`,
  `Skein.StatedTangle.IsContractibleArcUnion.of_tangleImage`, `Skein.tangleImage_stack`: the
  relations between tangles and the stack pass to the images.
* `Skein.MullerSkein.exists_algHom_tangleImage`: the homomorphism of skein algebras that sends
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

/-- The image of the data `(B, e)` of a stated tangle of the thickened surface `S × ℝ` under the
map `(x, t) ↦ (j x, t)` given by a map `j : S → S'` of surfaces: the image of the set `B` of
points of the bands, and for every label `l` the image of the set `e l` of points of the ends
labelled `l`. -/
def tangleImage {L : Type*} (j : S → S') (T : Set (S × ℝ) × (L → Set (S × ℝ))) :
    Set (S' × ℝ) × (L → Set (S' × ℝ)) :=
  (Prod.map j (id : ℝ → ℝ) '' T.1, fun l => Prod.map j (id : ℝ → ℝ) '' T.2 l)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ S] [IsManifold I' ∞ S']
  [TopologicalSpace S] [ChartedSpace H S] [TopologicalSpace S'] [ChartedSpace H' S']
  [TopologicalSpace H] [TopologicalSpace H'] in
/-- The image of the data given by a parametrisation is given by the composed
parametrisation. -/
theorem tangleImage_bandSystem {L : Type*} (j : S → S') {n m : ℕ} (c : Fin n → ℝ × ℝ → S × ℝ)
    (a : Fin m → ℝ × ℝ → S × ℝ) (σ : Fin m → Bool → L) :
    tangleImage j (bandSystemSet c a, bandEnds a σ) =
      (bandSystemSet (fun i => Prod.map j (id : ℝ → ℝ) ∘ c i)
        (fun k => Prod.map j (id : ℝ → ℝ) ∘ a k),
        bandEnds (fun k => Prod.map j (id : ℝ → ℝ) ∘ a k) σ) :=
  Prod.ext (TangleStack.bandSystemSet_comp _ c a).symm
    (funext fun l => (TangleStack.bandEnds_comp _ a σ l).symm)

variable {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'} {P : Set S}
  {P' : Set S'} {j : S → S'}

section Image

variable (hj : ContMDiff I I' ∞ j) (hinj : Function.Injective j) (ho : o.Preserves o' j)
  (hP : ∀ x ∈ P, j x ∈ P') (hb : ∀ x ∈ P, x ∈ I.boundary S → j x ∈ I'.boundary S')
  (hcomp : ∀ x ∈ P, ∀ y ∈ P,
    connectedComponentIn P' (j x) = connectedComponentIn P' (j y) →
      connectedComponentIn P x = connectedComponentIn P y)

include hj ho in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A smooth orientation-preserving map of surfaces sends only boundary points to boundary
points, and so does the map of the thickened surfaces that it gives. -/
theorem mem_boundary_of_prodMap_mem_boundary {p : S × ℝ}
    (hp : Prod.map j (id : ℝ → ℝ) p ∈ (I'.prod 𝓘(ℝ, ℝ)).boundary (S' × ℝ)) :
    p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
  rw [TangleStack.mem_boundary_prod_real_iff] at hp ⊢
  by_contra hx'
  have h1 : I.IsInteriorPoint p.1 := by
    rw [← ModelWithCorners.compl_interior] at hx'
    exact not_not.1 hx'
  have h2 : I'.IsInteriorPoint (j p.1) := isInteriorPoint_of_preserves hj ho h1
  rw [← ModelWithCorners.compl_interior] at hp
  exact hp h2

include hj hinj ho hP hb hcomp in
/-- A smooth injective orientation-preserving map of surfaces that sends the set `P` into `P'`
and the boundary points in `P` to boundary points, and does not join two components of `P`
inside `P'`, carries a boundary tangle with end locus `P` to a boundary tangle with end locus
`P'`. -/
theorem IsTangleParam.comp_prodMap {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hc : IsTangleParam I P c a) :
    IsTangleParam I' P' (fun i => Prod.map j (id : ℝ → ℝ) ∘ c i)
      (fun k => Prod.map j (id : ℝ → ℝ) ∘ a k) := by
  have hsm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map j (id : ℝ → ℝ)) :=
    hj.prodMap contMDiff_id
  have hinj' : Function.Injective (Prod.map j (id : ℝ → ℝ)) :=
    hinj.prodMap Function.injective_id
  have ho' : (thickenedOrientation o).Preserves (thickenedOrientation o')
      (Prod.map j (id : ℝ → ℝ)) :=
    Manifold.Orientation.Preserves.prodMap ho
      (fun x => Manifold.Orientation.preservesAt_id _ x)
      (hj.mdifferentiable (by simp)) mdifferentiable_id
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hends, hmono, hheight⟩ := hc
  refine ⟨⟨h1.comp_of_preserves hsm hinj' ho', fun k => hsm.comp_contMDiffOn (h2 k),
    fun k p hp => ?_, fun k k' p hp p' hp' heq => h4 k k' p hp p' hp' (hinj' heq),
    fun k p hp => ⟨fun hpb => (h5 k p hp).1 (mem_boundary_of_prodMap_mem_boundary hj ho hpb),
      fun hp01 => ?_⟩, ?_⟩, fun k t ht s hs => ?_, fun k t ht => hmono k t ht, ?_⟩
  · have hd : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) (Prod.map j (id : ℝ → ℝ))
        (a k p) := hsm.mdifferentiableAt (by simp)
    rw [mfderiv_comp_mfderivWithin p hd (((h2 k).mdifferentiableOn (by simp)) p hp)
      (TangleStack.uniqueMDiffOn_bandRect p hp)]
    exact (injective_mfderiv_of_preserves ho' _).comp (h3 k p hp)
  · have hpb : a k p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := (h5 k p hp).2 hp01
    have hpP : (a k p).1 ∈ P := by
      have ht : p.1 ∈ ({0, 1} : Set ℝ) := hp01
      exact (hends k p.1 ht p.2 hp.2).1
    rw [TangleStack.mem_boundary_prod_real_iff] at hpb ⊢
    exact hb _ hpP hpb
  · rw [TangleStack.bandSet_comp, TangleStack.arcBandSet_comp]
    exact (disjoint_image_iff hinj').2 h6
  · have h2' := hends k t ht s hs
    exact ⟨hP _ h2'.1, congrArg j h2'.2⟩
  · have hc : IsTangleParam I P c a := ⟨⟨h1, h2, h3, h4, h5, h6⟩, hends, hmono, hheight⟩
    rw [TangleStack.bandSystemSet_comp]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpb hqb hpq hh
    have hpb' := mem_boundary_of_prodMap_mem_boundary hj ho hpb
    have hqb' := mem_boundary_of_prodMap_mem_boundary hj ho hqb
    have hpP : p.1 ∈ P := by
      obtain ⟨k, t, ht, s, hs, rfl⟩ := hc.exists_end_of_mem_boundary hp hpb'
      exact (hends k t ht s hs).1
    have hqP : q.1 ∈ P := by
      obtain ⟨k, t, ht, s, hs, rfl⟩ := hc.exists_end_of_mem_boundary hq hqb'
      exact (hends k t ht s hs).1
    rw [hheight p hp q hq hpb' hqb' (hcomp p.1 hpP q.1 hqP hpq) hh]

include hj hinj ho hP hb hcomp in
/-- The image of a stated tangle of the marked surface `(S, P)` is a stated tangle of the marked
surface `(S', P')`. -/
theorem IsStatedTangle.tangleImage {L : Type*} {T : Set (S × ℝ) × (L → Set (S × ℝ))}
    (hT : IsStatedTangle I P L T.1 T.2) :
    IsStatedTangle I' P' L (tangleImage j T).1 (tangleImage j T).2 := by
  obtain ⟨n, m, c, a, σ, hc, hB, he⟩ := hT
  have hT' : T = (bandSystemSet c a, bandEnds a σ) := Prod.ext hB he
  refine ⟨n, m, fun i => Prod.map j (id : ℝ → ℝ) ∘ c i, fun k => Prod.map j (id : ℝ → ℝ) ∘ a k,
    σ, hc.comp_prodMap hj hinj ho hP hb hcomp, ?_, ?_⟩
  · rw [hT', tangleImage_bandSystem]
  · rw [hT', tangleImage_bandSystem]

variable {L : Type*}

include hj hinj ho hP hb hcomp in
/-- Isotopic tangles have isotopic images. -/
theorem StatedTangle.IsotopicB.of_tangleImage {T T' : StatedTangle I P L}
    (hT : T.IsotopicB T') {U U' : StatedTangle I' P' L} (hU : U.1 = tangleImage j T.1)
    (hU' : U'.1 = tangleImage j T'.1) : U.IsotopicB U' := by
  have hsm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map j (id : ℝ → ℝ)) :=
    hj.prodMap contMDiff_id
  obtain ⟨n, m, c, a, σ, hsmooth, hpar, h0, h1⟩ := hT
  refine ⟨n, m, fun u i => Prod.map j (id : ℝ → ℝ) ∘ c u i,
    fun u k => Prod.map j (id : ℝ → ℝ) ∘ a u k, σ,
    ⟨fun i => hsm.comp (hsmooth.1 i), fun k => hsm.comp_contMDiffOn (hsmooth.2 k)⟩,
    fun u hu => (hpar u hu).comp_prodMap hj hinj ho hP hb hcomp, ?_, ?_⟩
  · rw [hU, h0, tangleImage_bandSystem]
  · rw [hU', h1, tangleImage_bandSystem]

include hj hinj ho hP hb hcomp in
/-- The images of the three tangles of a skein triple form a skein triple. -/
theorem StatedTangle.IsSkeinTriple.of_tangleImage {Tp T0 Ti : StatedTangle I P L}
    (hT : StatedTangle.IsSkeinTriple o Tp T0 Ti) {Up U0 Ui : StatedTangle I' P' L}
    (hUp : Up.1 = tangleImage j Tp.1) (hU0 : U0.1 = tangleImage j T0.1)
    (hUi : Ui.1 = tangleImage j Ti.1) : StatedTangle.IsSkeinTriple o' Up U0 Ui := by
  have hsm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map j (id : ℝ → ℝ)) :=
    hj.prodMap contMDiff_id
  have hinj' : Function.Injective (Prod.map j (id : ℝ → ℝ)) :=
    hinj.prodMap Function.injective_id
  have ho' : (thickenedOrientation o).Preserves (thickenedOrientation o')
      (Prod.map j (id : ℝ → ℝ)) :=
    Manifold.Orientation.Preserves.prodMap ho
      (fun x => Manifold.Orientation.preservesAt_id _ x)
      (hj.mdifferentiable (by simp)) mdifferentiable_id
  have hp1 : Up.1.1 = Prod.map j (id : ℝ → ℝ) '' Tp.1.1 := congrArg Prod.fst hUp
  have h01 : U0.1.1 = Prod.map j (id : ℝ → ℝ) '' T0.1.1 := congrArg Prod.fst hU0
  have hi1 : Ui.1.1 = Prod.map j (id : ℝ → ℝ) '' Ti.1.1 := congrArg Prod.fst hUi
  have hp2 : ∀ l, Up.1.2 l = Prod.map j (id : ℝ → ℝ) '' Tp.1.2 l := fun l =>
    congrFun (congrArg Prod.snd hUp) l
  have h02 : ∀ l, U0.1.2 l = Prod.map j (id : ℝ → ℝ) '' T0.1.2 l := fun l =>
    congrFun (congrArg Prod.snd hU0) l
  have hi2 : ∀ l, Ui.1.2 l = Prod.map j (id : ℝ → ℝ) '' Ti.1.2 l := fun l =>
    congrFun (congrArg Prod.snd hUi) l
  obtain ⟨φ, hφ, ⟨n, m, c, a, hc, hTp, hover, hunder⟩, hp, h0, hi, hp0, hpi, he0, hei⟩ := hT
  have himg : (Prod.map j (id : ℝ → ℝ) ∘ φ) '' standardBall =
      Prod.map j (id : ℝ → ℝ) '' (φ '' standardBall) := image_comp _ _ _
  refine ⟨Prod.map j (id : ℝ → ℝ) ∘ φ, hφ.comp hsm hinj' ho',
    ⟨n, m, fun i => Prod.map j (id : ℝ → ℝ) ∘ c i, fun k => Prod.map j (id : ℝ → ℝ) ∘ a k,
      hc.comp_prodMap hj hinj ho hP hb hcomp, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp1, hTp, TangleStack.bandSystemSet_comp]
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
  · rw [hp1, himg, ← image_inter hinj', hp, image_comp]
  · rw [h01, himg, ← image_inter hinj', h0, image_comp]
  · rw [hi1, himg, ← image_inter hinj', hi, image_comp]
  · rw [hp1, h01, himg, ← image_sdiff hinj', ← image_sdiff hinj', hp0]
  · rw [hp1, hi1, himg, ← image_sdiff hinj', ← image_sdiff hinj', hpi]
  · funext l
    rw [hp2, h02, he0]
  · funext l
    rw [hp2, hi2, hei]

include hj hinj ho in
/-- The image of the union of a tangle with a trivial loop is the union of the image of the
tangle with a trivial loop. -/
theorem StatedTangle.IsTrivialLoopUnion.of_tangleImage {T T' : StatedTangle I P L}
    (hT : StatedTangle.IsTrivialLoopUnion o T T') {U U' : StatedTangle I' P' L}
    (hU : U.1 = tangleImage j T.1) (hU' : U'.1 = tangleImage j T'.1) :
    StatedTangle.IsTrivialLoopUnion o' U U' := by
  have hsm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map j (id : ℝ → ℝ)) :=
    hj.prodMap contMDiff_id
  have hinj' : Function.Injective (Prod.map j (id : ℝ → ℝ)) :=
    hinj.prodMap Function.injective_id
  have ho' : (thickenedOrientation o).Preserves (thickenedOrientation o')
      (Prod.map j (id : ℝ → ℝ)) :=
    Manifold.Orientation.Preserves.prodMap ho
      (fun x => Manifold.Orientation.preservesAt_id _ x)
      (hj.mdifferentiable (by simp)) mdifferentiable_id
  have h1 : U.1.1 = Prod.map j (id : ℝ → ℝ) '' T.1.1 := congrArg Prod.fst hU
  have h1' : U'.1.1 = Prod.map j (id : ℝ → ℝ) '' T'.1.1 := congrArg Prod.fst hU'
  obtain ⟨φ, hφ, hdisj, hT', he⟩ := hT
  refine ⟨Prod.map j (id : ℝ → ℝ) ∘ φ, hφ.comp hsm hinj' ho', ?_, ?_, ?_⟩
  · rw [h1, image_comp]
    exact (disjoint_image_iff hinj').2 hdisj
  · rw [h1', h1, hT', image_union, image_comp]
  · funext l
    have h2 : U.1.2 l = Prod.map j (id : ℝ → ℝ) '' T.1.2 l := congrFun (congrArg Prod.snd hU) l
    have h2' : U'.1.2 l = Prod.map j (id : ℝ → ℝ) '' T'.1.2 l :=
      congrFun (congrArg Prod.snd hU') l
    rw [h2', h2, he]

include hj hinj ho hP hb hcomp in
/-- The image of the union of a tangle with a trivial arc is the union of the image of the
tangle with a trivial arc. -/
theorem StatedTangle.IsContractibleArcUnion.of_tangleImage {T T' : StatedTangle I P L}
    (hT : T.IsContractibleArcUnion T') {U U' : StatedTangle I' P' L}
    (hU : U.1 = tangleImage j T.1) (hU' : U'.1 = tangleImage j T'.1) :
    U.IsContractibleArcUnion U' := by
  have hsm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map j (id : ℝ → ℝ)) :=
    hj.prodMap contMDiff_id
  have hinj' : Function.Injective (Prod.map j (id : ℝ → ℝ)) :=
    hinj.prodMap Function.injective_id
  obtain ⟨n, m, c, a, σ, k, D, hc, hT', hT0, hD, htop, hside, hDinj, hdisj⟩ := hT
  refine ⟨n, m, fun i => Prod.map j (id : ℝ → ℝ) ∘ c i, fun k => Prod.map j (id : ℝ → ℝ) ∘ a k,
    σ, k, Prod.map j (id : ℝ → ℝ) ∘ D, hc.comp_prodMap hj hinj ho hP hb hcomp, ?_, ?_,
    hsm.continuous.comp_continuousOn hD, fun t ht => ?_, fun u hu => ?_,
    fun p hp p' hp' hpp => hDinj p hp p' hp' (hinj' hpp), ?_⟩
  · rw [hU', hT', tangleImage_bandSystem]
  · rw [hU, hT0]
    refine Prod.ext ?_ (funext fun l => ?_)
    · change Prod.map j (id : ℝ → ℝ) '' (bandSystemSet c a \ a k '' bandRect) =
        bandSystemSet (fun i => Prod.map j (id : ℝ → ℝ) ∘ c i)
          (fun k => Prod.map j (id : ℝ → ℝ) ∘ a k) \ (Prod.map j (id : ℝ → ℝ) ∘ a k) '' bandRect
      rw [image_sdiff hinj', TangleStack.bandSystemSet_comp, image_comp]
    · change Prod.map j (id : ℝ → ℝ) '' (bandEnds a σ l \ a k '' bandRect) =
        bandEnds (fun k => Prod.map j (id : ℝ → ℝ) ∘ a k) σ l \
          (Prod.map j (id : ℝ → ℝ) ∘ a k) '' bandRect
      rw [image_sdiff hinj', TangleStack.bandEnds_comp, image_comp]
  · exact ⟨congrArg (Prod.map j (id : ℝ → ℝ)) (htop t ht).1, hP _ (htop t ht).2⟩
  · exact ⟨congrArg (Prod.map j (id : ℝ → ℝ)) (hside u hu).1,
      congrArg (Prod.map j (id : ℝ → ℝ)) (hside u hu).2⟩
  · rw [congrArg Prod.fst hU, image_comp]
    exact (disjoint_image_iff hinj').2 hdisj

end Image

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ S] [IsManifold I' ∞ S'] in
/-- The image of the empty tangle is the empty tangle. -/
theorem tangleImage_empty {L : Type*} (j : S → S') :
    tangleImage j (StatedTangle.empty I P L).1 = (StatedTangle.empty I' P' L).1 :=
  Prod.ext (image_empty _) (funext fun _ => image_empty _)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ S] [IsManifold I' ∞ S'] in
/-- The image of a stack of two tangles is the stack of their images. -/
theorem tangleImage_stack {L : Type*} (j : S → S') (T₁ T₂ : StatedTangle I P L)
    {U₁ U₂ : StatedTangle I' P' L} (h₁ : U₁.1 = tangleImage j T₁.1)
    (h₂ : U₂.1 = tangleImage j T₂.1) : tangleImage j (T₁.stack T₂).1 = (U₁.stack U₂).1 := by
  have key : ∀ (g : ℝ → ℝ) (A : Set (S × ℝ)),
      Prod.map j (id : ℝ → ℝ) '' (Prod.map (id : S → S) g '' A) =
        Prod.map (id : S' → S') g '' (Prod.map j (id : ℝ → ℝ) '' A) := by
    intro g A
    rw [image_image, image_image]
    rfl
  refine Prod.ext ?_ (funext fun l => ?_)
  · change Prod.map j (id : ℝ → ℝ) '' (_ ∪ _) = _ ∪ _
    rw [image_union, key, key, congrArg Prod.fst h₁, congrArg Prod.fst h₂]
    rfl
  · change Prod.map j (id : ℝ → ℝ) '' (_ ∪ _) = _ ∪ _
    rw [image_union, key, key, congrFun (congrArg Prod.snd h₁) l,
      congrFun (congrArg Prod.snd h₂) l]
    rfl

namespace MullerSkein

/-- **A map of marked surfaces induces a homomorphism of skein algebras.**  Let `j : S → S'` be a
smooth injective orientation-preserving map that sends `P` into `P'` and the boundary points in
`P` to boundary points, and does not join two components of `P` inside `P'`.  Then there is a
homomorphism from the skein algebra of `(S, P)` to the skein algebra of `(S', P')` that sends
the class of every tangle to the class of its image. -/
theorem exists_algHom_tangleImage (hj : ContMDiff I I' ∞ j) (hinj : Function.Injective j)
    (ho : o.Preserves o' j) (hP : ∀ x ∈ P, j x ∈ P')
    (hb : ∀ x ∈ P, x ∈ I.boundary S → j x ∈ I'.boundary S')
    (hcomp : ∀ x ∈ P, ∀ y ∈ P,
      connectedComponentIn P' (j x) = connectedComponentIn P' (j y) →
        connectedComponentIn P x = connectedComponentIn P y)
    (R : Type*) [CommRing R] (q : Rˣ) :
    ∃ F : MullerSkein o P R q →ₐ[R] MullerSkein o' P' R q,
      ∀ (T : StatedTangle I P Unit) (U : StatedTangle I' P' Unit), U.1 = tangleImage j T.1 →
        F (mk o P R q T) = mk o' P' R q U := by
  let img : StatedTangle I P Unit → StatedTangle I' P' Unit := fun T =>
    ⟨tangleImage j T.1, IsStatedTangle.tangleImage hj hinj ho hP hb hcomp T.2⟩
  obtain ⟨F, hF⟩ := exists_lift o P R q (fun T => mk o' P' R q (img T))
    (fun T T' hT => mk_eq_of_isotopic o' P' R q
      (hT.of_tangleImage hj hinj ho hP hb hcomp rfl rfl))
    (fun Tp T0 Ti hT => mk_skein o' P' R q
      (hT.of_tangleImage hj hinj ho hP hb hcomp rfl rfl rfl))
    (fun T T' hT => mk_trivialLoop o' P' R q (hT.of_tangleImage hj hinj ho rfl rfl))
    (fun T T' hT => mk_contractibleArc o' P' R q
      (hT.of_tangleImage hj hinj ho hP hb hcomp (U := img T) (U' := img T') rfl rfl))
  have hF' : ∀ (T : StatedTangle I P Unit) (U : StatedTangle I' P' Unit),
      U.1 = tangleImage j T.1 → F (mk o P R q T) = mk o' P' R q U := by
    intro T U hU
    rw [hF]
    exact congrArg (mk o' P' R q) (Subtype.ext hU.symm)
  have hmul : ∀ x y, F (x * y) = F x * F y := by
    intro x y
    induction x using induction_on with
    | hmk T₁ =>
      induction y using induction_on with
      | hmk T₂ =>
        rw [mk_mul_mk, hF, hF, hF, mk_mul_mk]
        exact congrArg (mk o' P' R q) (Subtype.ext (tangleImage_stack j T₁ T₂ rfl rfl))
      | hzero => simp
      | hadd y₁ y₂ h₁ h₂ => rw [mul_add, map_add, map_add, mul_add, h₁, h₂]
      | hsmul r y hy => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hy]
    | hzero => simp
    | hadd x₁ x₂ h₁ h₂ => rw [add_mul, map_add, map_add, add_mul, h₁, h₂]
    | hsmul r x hx => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hx]
  have hone : F 1 = 1 := by
    rw [one_def, one_def]
    exact hF' _ _ (tangleImage_empty j).symm
  exact ⟨AlgHom.ofLinearMap F hone hmul, hF'⟩

end MullerSkein

end Skein
