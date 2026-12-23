/-
Transport of transversality and of lifts of stated tangles along diffeomorphisms.
-/
import Canon.Lemmas.QuantumTrace.ModelTriangle
import Canon.Lemmas.Skein.ModelChangeWallTransverse

/-!
# Lifts of stated tangles under a diffeomorphism of cut surfaces

Let the surface `S₁` be cut into copies of a surface `D₁` by a family of maps `χ₁ f : D₁ → S₁`
and the surface `S₂` into copies of a surface `D₂` by a family of maps `χ₂ g : D₂ → S₂`, and let
a diffeomorphism `j : S₁ → S₂` carry the pieces of the first cut to the pieces of the second:
`χ₂ (τ f) ∘ b f = j ∘ χ₁ f` for a bijection `τ` of the indices and diffeomorphisms `b f` from
`D₁` onto `D₂`.  Then the image under `j` of a stated tangle that is vertically transverse to a
family of subsets is vertically transverse to the images of the subsets, and the lifts of the
image to the pieces are the images under the `b f` of the lifts of the tangle.

## Main results

* `Skein.StatedTangle.IsJointlyVerticallyTransverse.mapEmbedding_diffeomorph`: joint vertical
  transversality passes through a diffeomorphism.
* `Skein.StatedTangle.IsFaceLift.of_mapEmbedding`: the images of the pieces of a lift form a lift
  of the image.
* `Skein.IsTriangularDecomposition.bijOn_lifts_mapEmbedding`: the lifts of the image are the
  images of the lifts.
* `Skein.IsTriangularDecomposition.finsum_lifts_mapEmbedding`: the sum over the lifts of the
  image is the sum over the lifts of the tangle, the pieces being replaced by their images.
-/

open Set Function
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe u

namespace Skein

section Transverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type u} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']

/-- **Joint vertical transversality passes through a diffeomorphism.**  If a diffeomorphism `Φ`
of surfaces is an embedding of marked surfaces for the boundaries, then the image of a stated
tangle that is vertically transverse to all the members of a family of subsets at once is
vertically transverse to all their images at once. -/
theorem StatedTangle.IsJointlyVerticallyTransverse.mapEmbedding_diffeomorph
    (Φ : S ≃ₘ^∞⟮I, I'⟯ S') {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'}
    (he : IsMarkedEmbedding o o' (I.boundary S) (I'.boundary S') Φ) {ι : Type*}
    {c : ι → Set S} {T : StatedSurfaceTangle I S} (hT : T.IsJointlyVerticallyTransverse c) :
    (T.mapEmbedding he).IsJointlyVerticallyTransverse fun k => Φ '' c k := by
  obtain ⟨n, m, cl, a, σ, hp, hTeq, hk⟩ := hT
  have hmem : ∀ (k : ι) (x : S), Φ x ∈ Φ '' c k ↔ x ∈ c k :=
    fun k x => Φ.injective.mem_set_image
  refine ⟨n, m, fun i => Prod.map Φ (id : ℝ → ℝ) ∘ cl i, fun l => Prod.map Φ (id : ℝ → ℝ) ∘ a l,
    σ, he.isTangleParam hp, StatedTangle.mapEmbedding_eq_of_eq he hTeq, fun k =>
      ⟨fun i p hp2 hpW => ?_, fun l p hp2 hpW => ?_, ?_⟩⟩
  · exact ((hk k).1 i p hp2 ((hmem k _).1 hpW)).comp_diffeomorph Φ
  · exact ((hk k).2.1 l p hp2 ((hmem k _).1 hpW)).comp_diffeomorph Φ
  · rw [StatedTangle.mapEmbedding_fst]
    rintro _ ⟨p, hpT, rfl⟩ _ ⟨q, hqT, rfl⟩ hpW hqW hheight
    rw [(hk k).2.2 p hpT q hqT ((hmem k _).1 hpW) ((hmem k _).1 hqW) hheight]

end Transverse

section Lift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S₁ S₂ D₁ D₂ : Type u} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂]
  [TopologicalSpace D₁] [ChartedSpace H D₁] [IsManifold I ∞ D₁]
  [TopologicalSpace D₂] [ChartedSpace H D₂] [IsManifold I ∞ D₂]
  {o₁ : Manifold.Orientation I S₁} {o₂ : Manifold.Orientation I S₂}
  {o₁' : Manifold.Orientation I D₁} {o₂' : Manifold.Orientation I D₂} {F₁ F₂ : Type*}
  {χ₁ : F₁ → D₁ → S₁} {χ₂ : F₂ → D₂ → S₂}
  (τ : F₁ ≃ F₂) {j : S₁ → S₂} {k : S₂ → S₁} {b : F₁ → D₁ → D₂} {c : F₁ → D₂ → D₁}

/-- **The images of the pieces of a lift form a lift of the image.**  Let a diffeomorphism `j`,
with inverse `k`, carry the pieces of a cut of `S₁` to the pieces of a cut of `S₂`:
`χ₂ (τ f) ∘ b f = j ∘ χ₁ f` for diffeomorphisms `b f` from the model `D₁` of the pieces of the
first cut onto the model `D₂` of the pieces of the second one, with inverses `c f`.  If the
family `T₀` is a lift of the stated tangle `K` of `S₁` to the pieces of the first cut, and `T₀'`
is the family of the images of the `T₀ f` under the `b f`, re-indexed through `τ`, then `T₀'` is
a lift of the image of `K` under `j` to the pieces of the second cut. -/
theorem StatedTangle.IsFaceLift.of_mapEmbedding (h1 : ∀ x, k (j x) = x) (h2 : ∀ y, j (k y) = y)
    (hj : IsMarkedEmbedding o₁ o₂ (I.boundary S₁) (I.boundary S₂) j)
    (hk : IsMarkedEmbedding o₂ o₁ (I.boundary S₂) (I.boundary S₁) k)
    (hb1 : ∀ f x, c f (b f x) = x) (hb2 : ∀ f y, b f (c f y) = y)
    (hb : ∀ f, IsMarkedEmbedding o₁' o₂' (I.boundary D₁) (I.boundary D₂) (b f))
    (hcomm : ∀ f y, χ₂ (τ f) (b f y) = j (χ₁ f y))
    {K : StatedSurfaceTangle I S₁} {T₀ : F₁ → StatedSurfaceTangle I D₁}
    {T₀' : F₂ → StatedSurfaceTangle I D₂} (hT : ∀ f, T₀' (τ f) = (T₀ f).mapEmbedding (hb f))
    (h : StatedTangle.IsFaceLift χ₁ K T₀) :
    StatedTangle.IsFaceLift χ₂ (K.mapEmbedding hj) T₀' := by
  obtain ⟨hB, hE, hG⟩ := h
  -- the characteristic maps of the first cut, read through the inverses
  have hcomm' : ∀ f y, χ₁ f (c f y) = k (χ₂ (τ f) y) := fun f y => by
    rw [← h1 (χ₁ f (c f y)), ← hcomm f (c f y), hb2]
  have hends : ∀ (f : F₁) (l : ℤˣ) (p : D₂ × ℝ),
      p ∈ (T₀' (τ f)).1.2 l ↔ (c f p.1, p.2) ∈ (T₀ f).1.2 l := fun f l p => by
    rw [hT f, StatedTangle.mapEmbedding_snd_eq_preimage (hb f) (hb2 f) (hb1 f)]
    rfl
  have hendsj : ∀ (l : ℤˣ) (p : S₂ × ℝ),
      p ∈ (K.mapEmbedding hj).1.2 l ↔ (k p.1, p.2) ∈ K.1.2 l := fun l p => by
    rw [StatedTangle.mapEmbedding_snd_eq_preimage hj h2 h1]
    rfl
  refine ⟨fun g => ?_, fun g l p hp => ?_, fun g g' l p q hpq hheight => ?_⟩
  · obtain ⟨f, rfl⟩ := τ.surjective g
    rw [hT f, StatedTangle.mapEmbedding_fst_eq_preimage (hb f) (hb2 f) (hb1 f),
      StatedTangle.mapEmbedding_fst_eq_preimage hj h2 h1, hB f]
    ext p
    change (χ₁ f (c f p.1), p.2) ∈ K.1.1 ↔ (k (χ₂ (τ f) p.1), p.2) ∈ K.1.1
    rw [hcomm']
  · obtain ⟨f, rfl⟩ := τ.surjective g
    have hmem : χ₁ f (c f p.1) ∈ I.boundary S₁ := by
      rw [hcomm']
      exact hk.boundary _ hp
    refine (hends f l p).trans (((hE f l (c f p.1, p.2) hmem).trans ?_).trans
      (hendsj l (χ₂ (τ f) p.1, p.2)).symm)
    change (χ₁ f (c f p.1), p.2) ∈ K.1.2 l ↔ (k (χ₂ (τ f) p.1), p.2) ∈ K.1.2 l
    rw [hcomm']
  · obtain ⟨f, rfl⟩ := τ.surjective g
    obtain ⟨f', rfl⟩ := τ.surjective g'
    refine (hends f l p).trans ((hG f f' l (c f p.1, p.2) (c f' q.1, q.2) ?_ hheight).trans
      (hends f' l q).symm)
    change χ₁ f (c f p.1) = χ₁ f' (c f' q.1)
    rw [hcomm', hcomm', hpq]

/-- **The lifts of the image of a stated tangle are the images of its lifts.**  Let a
diffeomorphism `j`, with inverse `k`, carry the pieces of a cut of `S₁` to the pieces of a cut
of `S₂`: `χ₂ (τ f) ∘ b f = j ∘ χ₁ f` for diffeomorphisms `b f` from the model `D₁` of the pieces
of the first cut onto the model `D₂` of the pieces of the second one, with inverses `c f`.  Then
sending a family of stated tangles of `D₁` to the family of the images under the `b f`,
re-indexed through `τ`, is a bijection from the lifts of a stated tangle `K` of `S₁` onto the
lifts of its image under `j`. -/
theorem IsTriangularDecomposition.bijOn_lifts_mapEmbedding (h1 : ∀ x, k (j x) = x)
    (h2 : ∀ y, j (k y) = y)
    (hj : IsMarkedEmbedding o₁ o₂ (I.boundary S₁) (I.boundary S₂) j)
    (hk : IsMarkedEmbedding o₂ o₁ (I.boundary S₂) (I.boundary S₁) k)
    (hb1 : ∀ f x, c f (b f x) = x) (hb2 : ∀ f y, b f (c f y) = y)
    (hb : ∀ f, IsMarkedEmbedding o₁' o₂' (I.boundary D₁) (I.boundary D₂) (b f))
    (hc : ∀ f, IsMarkedEmbedding o₂' o₁' (I.boundary D₂) (I.boundary D₁) (c f))
    (hcomm : ∀ f y, χ₂ (τ f) (b f y) = j (χ₁ f y)) (K : StatedSurfaceTangle I S₁) :
    BijOn (fun (T₀ : F₁ → StatedSurfaceTangle I D₁) (g : F₂) =>
        (T₀ (τ.symm g)).mapEmbedding (hb (τ.symm g)))
      (IsTriangularDecomposition.lifts χ₁ K)
      (IsTriangularDecomposition.lifts χ₂ (K.mapEmbedding hj)) := by
  have hcomm' : ∀ f y, χ₁ f (c f y) = k (χ₂ (τ f) y) := fun f y => by
    rw [← h1 (χ₁ f (c f y)), ← hcomm f (c f y), hb2]
  have hinv : ∀ T₀ : F₁ → StatedSurfaceTangle I D₁,
      (fun f => ((T₀ (τ.symm (τ f))).mapEmbedding (hb (τ.symm (τ f)))).mapEmbedding (hc f)) =
        T₀ := fun T₀ => funext fun f => by
    have key : ∀ f', f' = f →
        ((T₀ f').mapEmbedding (hb f')).mapEmbedding (hc f) = T₀ f := by
      rintro f' rfl
      exact StatedTangle.mapEmbedding_mapEmbedding (hb f') (hc f') (hb1 f') _
    exact key _ (τ.symm_apply_apply f)
  refine ⟨fun T₀ hT₀ => ?_, fun T₀ _ T₁ _ h01 => ?_, fun T₀' hT₀' => ?_⟩
  · refine StatedTangle.IsFaceLift.of_mapEmbedding τ h1 h2 hj hk hb1 hb2 hb hcomm (fun f => ?_)
      hT₀
    have key : ∀ f', f' = f →
        (T₀ f').mapEmbedding (hb f') = (T₀ f).mapEmbedding (hb f) := by
      rintro f' rfl
      rfl
    exact key _ (τ.symm_apply_apply f)
  · rw [← hinv T₀, ← hinv T₁]
    exact funext fun f => congrArg (fun T => T.mapEmbedding (hc f)) (congrFun h01 (τ f))
  · refine ⟨fun f => (T₀' (τ f)).mapEmbedding (hc f), ?_, funext fun g => ?_⟩
    · have h3 := StatedTangle.IsFaceLift.of_mapEmbedding (χ₁ := χ₂) (χ₂ := χ₁) τ.symm h2 h1 hk hj
        (b := fun g => c (τ.symm g)) (c := fun g => b (τ.symm g))
        (fun g y => hb2 (τ.symm g) y) (fun g x => hb1 (τ.symm g) x) (fun g => hc (τ.symm g))
        (fun g y => by
          change χ₁ (τ.symm g) (c (τ.symm g) y) = k (χ₂ g y)
          rw [hcomm', Equiv.apply_symm_apply])
        (T₀' := fun f => (T₀' (τ f)).mapEmbedding (hc f))
        (fun g => congrArg (fun T => T.mapEmbedding (hc (τ.symm g)))
          (congrArg T₀' (τ.apply_symm_apply g))) hT₀'
      rwa [StatedTangle.mapEmbedding_mapEmbedding hj hk h1] at h3
    · change ((T₀' (τ (τ.symm g))).mapEmbedding (hc (τ.symm g))).mapEmbedding (hb (τ.symm g)) =
        T₀' g
      rw [τ.apply_symm_apply]
      exact StatedTangle.mapEmbedding_mapEmbedding (hc _) (hb _) (hb2 _) _

/-- **The sum over the lifts of the image.**  With the hypotheses of
`Skein.IsTriangularDecomposition.bijOn_lifts_mapEmbedding`, a sum over the lifts of the image
of a stated tangle under `j` is the sum over the lifts of the tangle, every family of pieces
being replaced by the family of the images of the pieces. -/
theorem IsTriangularDecomposition.finsum_lifts_mapEmbedding (h1 : ∀ x, k (j x) = x)
    (h2 : ∀ y, j (k y) = y)
    (hj : IsMarkedEmbedding o₁ o₂ (I.boundary S₁) (I.boundary S₂) j)
    (hk : IsMarkedEmbedding o₂ o₁ (I.boundary S₂) (I.boundary S₁) k)
    (hb1 : ∀ f x, c f (b f x) = x) (hb2 : ∀ f y, b f (c f y) = y)
    (hb : ∀ f, IsMarkedEmbedding o₁' o₂' (I.boundary D₁) (I.boundary D₂) (b f))
    (hc : ∀ f, IsMarkedEmbedding o₂' o₁' (I.boundary D₂) (I.boundary D₁) (c f))
    (hcomm : ∀ f y, χ₂ (τ f) (b f y) = j (χ₁ f y)) (K : StatedSurfaceTangle I S₁)
    {M : Type*} [AddCommMonoid M] (G : (F₂ → StatedSurfaceTangle I D₂) → M) :
    ∑ᶠ T₀' ∈ IsTriangularDecomposition.lifts χ₂ (K.mapEmbedding hj), G T₀' =
      ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ₁ K,
        G fun g => (T₀ (τ.symm g)).mapEmbedding (hb (τ.symm g)) :=
  (finsum_mem_eq_of_bijOn _
    (IsTriangularDecomposition.bijOn_lifts_mapEmbedding τ h1 h2 hj hk hb1 hb2 hb hc hcomm K)
    fun _ _ => rfl).symm

end Lift

end Skein
