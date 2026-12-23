/-
The splitting homomorphism commutes with embeddings of the surfaces that are the identity near
the seam.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Skein.Cut.Commute
import Canon.Lemmas.Skein.Cut.SplittingHom
import Canon.Lemmas.Skein.Cut.States
import Canon.Lemmas.Skein.StatedEmbedding

/-!
# Lifts of tangles through embeddings of a cut

Let `pr : S₀ → S` and `pr' : S₀' → S'` be two cuts of surfaces and `j₀ : S₀ → S₀'`, `j : S → S'`
two embeddings with `pr' ∘ j₀ = j ∘ pr`, such that the square is cartesian: a point of `S₀'` over
a point `j x` is the image under `j₀` of a point over `x`.  Then the image under `j₀` of a lift
of a stated tangle `T` of `S` is a lift of the image of `T` under `j`, and for a tangle
transverse to the wall every lift of the image is of this form: a lift is determined by its
states on the wall, and these are carried back by `j`.

This is applied to the splitting homomorphisms `θ` of an edge gluing `pr : S₀ → S` and `θ'` of its
restriction `pr'` to open parts `V₀` and `V`, with embeddings `j₀ : S₀ → V₀` and `j : S → V` that
are the identity near the seam, such as the end of an isotopy which pushes the surfaces off a
point: `θ'` after the map of `j` is the map of `j₀` after `θ`.

## Main statements

* `Skein.IsTransverseAtB.comp_of_leftInverse`,
  `Skein.StatedTangle.IsVerticallyTransverse.mapEmbedding_of_leftInverse`: transversality to a
  subset passes to the image under an embedding with a left inverse that is smooth near the
  image of the subset.
* `Skein.IsSplittingHom.mapEmbedding_mem_lifts`: the image of a lift is a lift of the image.
* `Skein.IsSplittingHom.lifts_mapEmbedding_eq_image`: the lifts of the image of a tangle
  transverse to the wall are the images of its lifts.
* `Skein.IsSplittingHom.apply_mapEmbedding_of_push`: the splitting homomorphisms of an edge
  gluing and of its restriction commute with the maps of two embeddings that are the identity
  near the seam.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace

namespace Skein

section Transverse

universe u u'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type u'} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'} {j : S → S'} {g : S' → S}
  {N' : Set S'} {c : Set S} {c' : Set S'}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [FiniteDimensional ℝ E']
  [IsManifold I' ∞ S'] in
/-- A curve that crosses the subset `c` transversally is carried by a map `j` to a curve that
crosses the subset `c'` transversally, when `j` has a left inverse `g` which is smooth on an open
set `N'` containing `c'`, on which `c'` is the preimage of `c` under `g`. -/
theorem IsTransverseAtB.comp_of_leftInverse (hg : ∀ x, g (j x) = x) (hN' : IsOpen N')
    (hgN' : ContMDiffOn I' I ∞ g N') (hcN' : c' ⊆ N') (hc' : ∀ z ∈ N', z ∈ c' ↔ g z ∈ c)
    {γ : ℝ → S} {t : ℝ} (hγ : j (γ t) ∈ c') (h : IsTransverseAtB I c γ t) :
    IsTransverseAtB I' c' (fun τ => j (γ τ)) t := by
  obtain ⟨U, hU, φ, hφ, hcU, d, hd, hder⟩ := h
  have hjN : j (γ t) ∈ N' := hcN' hγ
  refine ⟨N' ∩ g ⁻¹' U, ?_, φ ∘ g, ?_, ?_, d, hd, ?_⟩
  · refine Filter.inter_mem (hN'.mem_nhds hjN) ?_
    exact (hgN'.continuousOn.continuousAt (hN'.mem_nhds hjN)).preimage_mem_nhds
      (by rw [hg]; exact hU)
  · exact hφ.comp (hgN'.mono inter_subset_left) fun z hz => hz.2
  · ext z
    constructor
    · rintro ⟨hz, hzN, hzU⟩
      have h1 : g z ∈ c ∩ U := ⟨(hc' z hzN).1 hz, hzU⟩
      rw [hcU] at h1
      exact ⟨⟨hzN, hzU⟩, h1.2⟩
    · rintro ⟨⟨hzN, hzU⟩, hz0⟩
      have h1 : g z ∈ c ∩ U := by
        rw [hcU]
        exact ⟨hzU, hz0⟩
      exact ⟨(hc' z hzN).2 h1.1, hzN, hzU⟩
  · have heq : ((φ ∘ g) ∘ fun τ => j (γ τ)) = φ ∘ γ := funext fun τ => congrArg φ (hg (γ τ))
    rw [heq]
    exact hder

/-- A stated tangle vertically transverse to the subset `c` is carried by an embedding `j` of
the surfaces to a stated tangle vertically transverse to the subset `c'`, when `j` has a left
inverse `g` which is smooth on an open set `N'` containing `c'`, on which `c'` is the preimage
of `c` under `g`. -/
theorem StatedTangle.IsVerticallyTransverse.mapEmbedding_of_leftInverse
    (hj : IsMarkedEmbedding o o' (I.boundary S) (I'.boundary S') j) (hg : ∀ x, g (j x) = x)
    (hN' : IsOpen N') (hgN' : ContMDiffOn I' I ∞ g N') (hcN' : c' ⊆ N')
    (hc' : ∀ z ∈ N', z ∈ c' ↔ g z ∈ c) {T : StatedSurfaceTangle I S}
    (hT : T.IsVerticallyTransverse c) : (T.mapEmbedding hj).IsVerticallyTransverse c' := by
  obtain ⟨n, m, cl, a, σ, hp, hTe, h₁, h₂, h₃⟩ := hT
  have hmem : ∀ x, j x ∈ c' → x ∈ c := fun x hx => by
    have h1 := (hc' _ (hcN' hx)).1 hx
    rwa [hg] at h1
  have hcross : ∀ (b : ℝ × ℝ → S × ℝ) (p : ℝ × ℝ), j (b p).1 ∈ c' →
      IsVerticalCrossing I c b p →
      IsVerticalCrossing I' c' (Prod.map j (id : ℝ → ℝ) ∘ b) p := by
    rintro b p hp ⟨hv, hmono, htr⟩
    exact ⟨fun s hs => congrArg j (hv s hs), hmono,
      htr.comp_of_leftInverse hg hN' hgN' hcN' hc' hp⟩
  refine ⟨n, m, fun i => Prod.map j (id : ℝ → ℝ) ∘ cl i, fun k => Prod.map j (id : ℝ → ℝ) ∘ a k,
    σ, hj.isTangleParam hp, StatedTangle.mapEmbedding_eq_of_eq hj hTe,
    fun i p hp2 hpc => hcross (cl i) p hpc (h₁ i p hp2 (hmem _ hpc)),
    fun k p hpR hpc => hcross (a k) p hpc (h₂ k p hpR (hmem _ hpc)), ?_⟩
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpc hqc hh
  rw [h₃ p hp q hq (hmem _ hpc) (hmem _ hqc) hh]

end Transverse

namespace IsSplittingHom

section Lifts

universe u u'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace H S₀] [IsManifold I ∞ S₀]
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S₀' S' : Type u'} [TopologicalSpace S₀'] [ChartedSpace H' S₀'] [IsManifold I' ∞ S₀']
  [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  {o₀ : Manifold.Orientation I S₀} {o : Manifold.Orientation I S}
  {o₀' : Manifold.Orientation I' S₀'} {o' : Manifold.Orientation I' S'}
  {j₀ : S₀ → S₀'} {j : S → S'} {pr : S₀ → S} {pr' : S₀' → S'}

/-- **The image of a lift is a lift of the image.**  Let `j₀` and `j` be embeddings of the
surfaces with `pr' ∘ j₀ = j ∘ pr`, such that every point over a point `j x` is the image under
`j₀` of a point over `x`.  Then the image under `j₀` of a lift along `pr` of a stated tangle is
a lift along `pr'` of the image of the tangle under `j`. -/
theorem mapEmbedding_mem_lifts
    (hj₀ : IsMarkedEmbedding o₀ o₀' (I.boundary S₀) (I'.boundary S₀') j₀)
    (hj : IsMarkedEmbedding o o' (I.boundary S) (I'.boundary S') j)
    (hcomm : ∀ z, pr' (j₀ z) = j (pr z))
    (hcart : ∀ z' x, pr' z' = j x → ∃ z, j₀ z = z' ∧ pr z = x)
    {T : StatedSurfaceTangle I S} {T₀ : StatedSurfaceTangle I S₀} (hT₀ : T₀ ∈ lifts pr T) :
    T₀.mapEmbedding hj₀ ∈ lifts pr' (T.mapEmbedding hj) := by
  obtain ⟨h1, h2, h3⟩ := hT₀
  -- a labelled end of the image over a point `j x` comes from a labelled end over `x`
  have key : ∀ (l : ℤˣ) (z : S₀) (q' : S₀' × ℝ), (z, q'.2) ∈ T₀.1.2 l →
      pr' q'.1 = j (pr z) → q' ∈ (T₀.mapEmbedding hj₀).1.2 l := by
    intro l z q' hz hq'
    obtain ⟨z₂, hz₂, hzz⟩ := hcart q'.1 (pr z) hq'
    exact ⟨(z₂, q'.2), (h3 () () l (z₂, q'.2) (z, q'.2) hzz rfl).2 hz, Prod.ext hz₂ rfl⟩
  refine ⟨fun _ => ?_, fun _ l p hp => ?_, fun _ _ l p q hpq hh => ?_⟩
  · ext p
    rw [StatedTangle.mapEmbedding_fst, mem_preimage, StatedTangle.mapEmbedding_fst, h1 ()]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(pr q.1, q.2), hq, Prod.ext (hcomm q.1).symm rfl⟩
    · rintro ⟨q, hq, hqp⟩
      obtain ⟨z, hz, hzx⟩ := hcart p.1 q.1 (congrArg Prod.fst hqp).symm
      refine ⟨(z, p.2), ?_, Prod.ext hz rfl⟩
      have e : ((pr z, p.2) : S × ℝ) = q := Prod.ext hzx (congrArg Prod.snd hqp).symm
      change ((pr z, p.2) : S × ℝ) ∈ T.1.1
      rw [e]
      exact hq
  · rw [StatedTangle.mapEmbedding_snd, StatedTangle.mapEmbedding_snd]
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hb : pr q.1 ∈ I.boundary S := by
        have h4 : j (pr q.1) ∈ I'.boundary S' := by
          rw [← hcomm]
          exact hp
        exact hj.mem_boundary_iff.1 h4
      exact ⟨(pr q.1, q.2), (h2 () l q hb).1 hq, Prod.ext (hcomm q.1).symm rfl⟩
    · rintro ⟨q, hq, hqp⟩
      obtain ⟨z, hz, hzx⟩ := hcart p.1 q.1 (congrArg Prod.fst hqp).symm
      have e : ((pr z, p.2) : S × ℝ) = q := Prod.ext hzx (congrArg Prod.snd hqp).symm
      have hb : pr z ∈ I.boundary S := by
        rw [hzx]
        exact T.fst_mem_of_mem_ends hq
      exact ⟨(z, p.2), (h2 () l (z, p.2) hb).2 (e ▸ hq), Prod.ext hz rfl⟩
  · constructor
    · rintro ⟨p₀, hp₀, rfl⟩
      exact key l p₀.1 q (by rw [← hh]; exact hp₀) (hpq.symm.trans (hcomm p₀.1))
    · rintro ⟨q₀, hq₀, rfl⟩
      exact key l q₀.1 p (by rw [hh]; exact hq₀) (hpq.trans (hcomm q₀.1))

end Lifts

section Cut

universe u u'

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]
  {S₀' S' : Type u'} [TopologicalSpace S₀'] [ChartedSpace (EuclideanHalfSpace 2) S₀']
  [IsManifold (𝓡∂ 2) ∞ S₀'] [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S']
  {o₀ : Manifold.Orientation (𝓡∂ 2) S₀} {o : Manifold.Orientation (𝓡∂ 2) S}
  {o₀' : Manifold.Orientation (𝓡∂ 2) S₀'} {o' : Manifold.Orientation (𝓡∂ 2) S'}
  {j₀ : S₀ → S₀'} {j : S → S'} {pr : S₀ → S} {pr' : S₀' → S'} {W : Set S} {W' : Set S'}

/-- **The lifts of the image of a transverse tangle.**  Let `pr` and `pr'` cut two surfaces
along the walls `W` and `W'`, and let `j₀` and `j` be embeddings of the surfaces with
`pr' ∘ j₀ = j ∘ pr`, such that every point over a point `j x` is the image under `j₀` of a point
over `x`, and `j x` lies on `W'` exactly when `x` lies on `W`.  If a stated tangle and its image
under `j` are transverse to the walls, then the lifts of the image are the images under `j₀` of
the lifts of the tangle. -/
theorem lifts_mapEmbedding_eq_image [T2Space S₀] [T2Space S₀'] (hpr : IsCutMap pr W)
    (hpr' : IsCutMap pr' W')
    (hj₀ : IsMarkedEmbedding o₀ o₀' ((𝓡∂ 2).boundary S₀) ((𝓡∂ 2).boundary S₀') j₀)
    (hj : IsMarkedEmbedding o o' ((𝓡∂ 2).boundary S) ((𝓡∂ 2).boundary S') j)
    (hcomm : ∀ z, pr' (j₀ z) = j (pr z))
    (hcart : ∀ z' x, pr' z' = j x → ∃ z, j₀ z = z' ∧ pr z = x) (hW : ∀ x, j x ∈ W' ↔ x ∈ W)
    {T : StatedSurfaceTangle (𝓡∂ 2) S} (hT : T.IsWallTransverse W)
    (hT' : (T.mapEmbedding hj).IsWallTransverse W') :
    lifts pr' (T.mapEmbedding hj) =
      (fun T₀ : StatedSurfaceTangle (𝓡∂ 2) S₀ => T₀.mapEmbedding hj₀) '' lifts pr T := by
  refine Subset.antisymm (fun T₀' hT₀' => ?_) ?_
  · have hΛ' := hpr'.isWallLabelling_wallLabels hT' hT₀'
    set Λ' := wallLabels (S₀ := fun _ : Unit => S₀') (fun _ => pr') W' (fun _ => T₀') with hΛ'def
    -- the states on the wall of the lift, carried back by `j`, are a labelling
    have hΛ : IsWallLabelling (wallEnds W T) fun l => Prod.map j (id : ℝ → ℝ) ⁻¹' Λ' l := by
      refine ⟨fun l q hq => ?_, fun p hp => ?_, fun l =>
        (hΛ'.2.2 l).preimage (hj.contMDiff.continuous.prodMap continuous_id)⟩
      · obtain ⟨⟨q', hq', hqq'⟩, hqW⟩ := hΛ'.1 l hq
        have e : q' = q := hj.injective_prodMap hqq'
        exact ⟨e ▸ hq', (hW q.1).1 hqW⟩
      · exact hΛ'.2.1 _ ⟨⟨p, hp.1, rfl⟩, (hW p.1).2 hp.2⟩
    obtain ⟨T₀, ⟨hT₀, hT₀lab⟩, -⟩ := hpr.existsUnique_mem_lifts hT hΛ
    refine ⟨T₀, hT₀, ?_⟩
    obtain ⟨T₁, -, huniq⟩ := hpr'.existsUnique_mem_lifts hT' hΛ'
    refine (huniq _ ⟨mapEmbedding_mem_lifts hj₀ hj hcomm hcart hT₀, ?_⟩).trans
      (huniq _ ⟨hT₀', rfl⟩).symm
    -- the states on the wall of the image of the lift
    funext l
    ext q'
    constructor
    · intro hq'
      obtain ⟨hqW, -, y', hy', p, hp, hpy⟩ : q'.1 ∈ W' ∧ ∃ _ : Unit, ∃ y' : S₀', pr' y' = q'.1 ∧
          (y', q'.2) ∈ Prod.map j₀ (id : ℝ → ℝ) '' T₀.1.2 l := hq'
      have e₁ : j₀ p.1 = y' := congrArg Prod.fst hpy
      have e₂ : p.2 = q'.2 := congrArg Prod.snd hpy
      have e₃ : j (pr p.1) = q'.1 := by rw [← hcomm, e₁, hy']
      have h4 : ((pr p.1, p.2) : S × ℝ) ∈
          wallLabels (S₀ := fun _ : Unit => S₀) (fun _ => pr) W (fun _ => T₀) l :=
        ⟨(hW _).1 (e₃ ▸ hqW), (), p.1, rfl, hp⟩
      rw [hT₀lab] at h4
      have e₄ : Prod.map j (id : ℝ → ℝ) (pr p.1, p.2) = q' := Prod.ext e₃ e₂
      exact e₄ ▸ h4
    · intro hq'
      obtain ⟨⟨q, hq, rfl⟩, hqW⟩ := hΛ'.1 l hq'
      have h4 : q.1 ∈ W ∧ ∃ _ : Unit, ∃ y : S₀, pr y = q.1 ∧ (y, q.2) ∈ T₀.1.2 l := by
        change q ∈ wallLabels (S₀ := fun _ : Unit => S₀) (fun _ => pr) W (fun _ => T₀) l
        rw [hT₀lab]
        exact hq'
      obtain ⟨-, -, y, hy, hyl⟩ := h4
      have e : pr' (j₀ y) = j q.1 := by rw [hcomm, hy]
      exact ⟨hqW, (), j₀ y, e, (y, q.2), hyl, rfl⟩
  · rintro _ ⟨T₀, hT₀, rfl⟩
    exact mapEmbedding_mem_lifts hj₀ hj hcomm hcart hT₀

end Cut

universe u

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {a b : Set S₀} {pr : S₀ → S}

/-- **The splitting homomorphism commutes with a push off a point.**  Let `θ` be the splitting
homomorphism of the edge gluing `pr : S₀ → S` and `θ'` the splitting homomorphism of its
restriction `pr'` to open parts `V₀` of `S₀` and `V` of `S`.  Let `j₀ : S₀ → V₀` and `j : S → V`
be embeddings of the surfaces with `pr' ∘ j₀ = j ∘ pr` which are the identity near the seam: `j`
fixes the points of an open set `N` containing the seam, and `j₀` the points over `N`.  Then
`θ'` after the linear map of `j` is the linear map of `j₀` after `θ`. -/
theorem apply_mapEmbedding_of_push {R : Type*} [CommRing R] {r : Rˣ}
    {θ : StatedSkein o R r →ₐ[R] StatedSkein o₀ R r} (hθ : IsSplittingHom a b pr θ)
    {V₀ : Opens S₀} {V : Opens S} {pr' : V₀ → V}
    {θ' : StatedSkein (o.restrictOpens V) R r →ₐ[R] StatedSkein (o₀.restrictOpens V₀) R r}
    (hθ' : IsSplittingHom (Subtype.val ⁻¹' a) (Subtype.val ⁻¹' b) pr' θ')
    (hpr' : ∀ x : V₀, (pr' x : S) = pr x) {j₀ : S₀ → V₀} {j : S → V}
    (hj₀ : IsMarkedEmbedding o₀ (o₀.restrictOpens V₀) ((𝓡∂ 2).boundary S₀)
      ((𝓡∂ 2).boundary V₀) j₀)
    (hj : IsMarkedEmbedding o (o.restrictOpens V) ((𝓡∂ 2).boundary S) ((𝓡∂ 2).boundary V) j)
    (hcomm : ∀ z, pr' (j₀ z) = j (pr z)) {N : Set S} (hN : IsOpen N) (haN : pr '' a ⊆ N)
    (hjN : ∀ x ∈ N, (j x : S) = x) (hj₀N : ∀ z, pr z ∈ N → (j₀ z : S₀) = z)
    {s : StatedSkein o R r →ₗ[R] StatedSkein (o.restrictOpens V) R r}
    (hs : ∀ T : StatedSurfaceTangle (𝓡∂ 2) S,
      s (StatedSkein.mk o R r T) = StatedSkein.mk (o.restrictOpens V) R r (T.mapEmbedding hj))
    {s₀ : StatedSkein o₀ R r →ₗ[R] StatedSkein (o₀.restrictOpens V₀) R r}
    (hs₀ : ∀ T : StatedSurfaceTangle (𝓡∂ 2) S₀,
      s₀ (StatedSkein.mk o₀ R r T) =
        StatedSkein.mk (o₀.restrictOpens V₀) R r (T.mapEmbedding hj₀))
    (x : StatedSkein o R r) : θ' (s x) = s₀ (θ x) := by
  obtain ⟨hpr, hsum⟩ := hθ
  obtain ⟨hprV, hsum'⟩ := hθ'
  have := hpr.t2Space
  have := hpr.secondCountableTopology
  have := hpr.t2Space_source
  -- a point that `j` sends into `N` is fixed
  have hjx : ∀ x : S, (j x : S) ∈ N → (j x : S) = x := fun x hx =>
    hj.injective (Subtype.ext (hjN _ hx))
  -- the seam of the restricted gluing
  have hW' : pr' '' (Subtype.val ⁻¹' a) = Subtype.val ⁻¹' (pr '' a) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hpr' z).symm⟩
    · rintro ⟨z, hz, hzy⟩
      have hz' : (j₀ z : S₀) = z := hj₀N z (haN ⟨z, hz, rfl⟩)
      refine ⟨j₀ z, ?_, Subtype.ext ?_⟩
      · rw [mem_preimage, hz']
        exact hz
      · rw [hpr', hz', hzy]
  have hW : ∀ x, j x ∈ pr' '' (Subtype.val ⁻¹' a) ↔ x ∈ pr '' a := by
    intro x
    rw [hW', mem_preimage]
    constructor
    · intro hx
      rw [← hjx x (haN hx)]
      exact hx
    · intro hx
      rw [hjN x (haN hx)]
      exact hx
  -- the square is cartesian
  have hcart : ∀ (z' : V₀) (x : S), pr' z' = j x → ∃ z, j₀ z = z' ∧ pr z = x := by
    intro z' x hzx
    obtain ⟨z₁, rfl⟩ := hpr.isQuotientMap.surjective x
    have h1 : pr (j₀ z₁ : S₀) = pr (z' : S₀) := by rw [← hpr', ← hpr', hcomm, hzx]
    have hseam : pr (z' : S₀) ∈ pr '' a → ∃ z, j₀ z = z' ∧ pr z = pr z₁ := by
      intro hmem
      have e1 : ((j (pr z₁) : V) : S) = pr (z' : S₀) := by rw [← hzx, hpr']
      have e2 : pr (z' : S₀) = pr z₁ := by
        rw [← e1]
        exact hjx _ (e1 ▸ haN hmem)
      exact ⟨(z' : S₀), Subtype.ext (hj₀N _ (haN hmem)), e2⟩
    rcases hpr.eq_or_mem_of_eq h1 with h2 | h2 | h2
    · exact ⟨z₁, Subtype.ext h2, rfl⟩
    · exact hseam (hpr.image_eq ▸ mem_image_of_mem pr h2.2)
    · exact hseam (mem_image_of_mem pr h2.2)
  -- a left inverse of `j`, the inclusion over `N`
  have hg : ∀ x, Function.extend j id (Subtype.val : V → S) (j x) = x := fun x =>
    hj.injective.extend_apply id _ x
  have hgN : ∀ z : V, (z : S) ∈ N → Function.extend j id (Subtype.val : V → S) z = (z : S) :=
    fun z hz => by
      have e : j (z : S) = z := Subtype.ext (hjN _ hz)
      rw [← e, hg, e]
  have hgsm : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (Function.extend j id (Subtype.val : V → S))
      (Subtype.val ⁻¹' N : Set V) :=
    (contMDiff_subtype_val.contMDiffOn (s := (Subtype.val ⁻¹' N : Set V))).congr
      fun z hz => hgN z hz
  have htrans : ∀ T : StatedSurfaceTangle (𝓡∂ 2) S, T.IsVerticallyTransverse (pr '' a) →
      (T.mapEmbedding hj).IsVerticallyTransverse (pr' '' (Subtype.val ⁻¹' a)) := fun T hT =>
    hT.mapEmbedding_of_leftInverse hj hg (hN.preimage continuous_subtype_val) hgsm
      (by rw [hW']; exact preimage_mono haN)
      (fun z hz => by rw [hW', mem_preimage, hgN z hz])
  have hw : ∀ T : StatedSurfaceTangle (𝓡∂ 2) S,
      T.IsWallTransverse (pr '' a) ↔ T.IsVerticallyTransverse (pr '' a) :=
    StatedTangle.isWallTransverse_iff hpr.isPreconnected_image
  have hw' : ∀ T : StatedSurfaceTangle (𝓡∂ 2) V,
      T.IsWallTransverse (pr' '' (Subtype.val ⁻¹' a)) ↔
        T.IsVerticallyTransverse (pr' '' (Subtype.val ⁻¹' a)) :=
    StatedTangle.isWallTransverse_iff hprV.isPreconnected_image
  -- the two composites agree on the classes of the tangles transverse to the seam
  have key : θ'.toLinearMap ∘ₗ s = s₀ ∘ₗ θ.toLinearMap := by
    refine StatedSkein.linearMap_ext (o := o) (R := R) (r := r) fun T => ?_
    obtain ⟨T₁, hiso, hT₁⟩ :=
      StatedTangle.exists_isotopicB_isWallTransverse (by simp) o hpr.isWallCurve T
    have hmk : StatedSkein.mk o R r T₁ = StatedSkein.mk o R r T := by
      unfold StatedSkein.mk
      rw [Quot.sound hiso]
    have hT₁v := (hw T₁).1 hT₁
    have hT₁' := htrans T₁ hT₁v
    have hinj : InjOn (fun T₀ : StatedSurfaceTangle (𝓡∂ 2) S₀ => T₀.mapEmbedding hj₀)
        (lifts pr T₁) := by
      intro T₀ _ T₀' _ h12
      have hi := hj₀.injective_prodMap
      exact Subtype.ext (Prod.ext
        (hi.image_injective (congrArg (fun T : StatedSurfaceTangle (𝓡∂ 2) V₀ => T.1.1) h12))
        (funext fun l => hi.image_injective
          (congrArg (fun T : StatedSurfaceTangle (𝓡∂ 2) V₀ => T.1.2 l) h12)))
    rw [← hmk, LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, hs, hsum' _ hT₁', hsum _ hT₁v,
      lifts_mapEmbedding_eq_image hpr.isCutMap hprV.isCutMap hj₀ hj hcomm hcart hW hT₁
        ((hw' _).2 hT₁'), finsum_mem_image hinj]
    refine Eq.trans ?_
      (AddMonoidHom.map_finsum_mem _ s₀.toAddMonoidHom (finite_lifts pr T₁)).symm
    exact finsum_mem_congr rfl fun T₀ _ => (hs₀ T₀).symm
  exact LinearMap.congr_fun key x

end IsSplittingHom

end Skein
