/-
The mirror image in the height of a stated tangle.
-/
import Canon.Lemmas.Skein.HeightMirror
import Canon.Lemmas.Skein.RibbonPictureSets
import Canon.Lemmas.Skein.TangleSkeinStack
import Canon.Skein.Stated

/-!
# The mirror image of a stated tangle

The reflection `(x, h) ↦ (x, -h)` of a thickened surface carries stated tangles to stated
tangles, when each band is parametrised with the variable across it reversed, so that the framing
at the ends still points upwards.  The mirror image depends on the isotopy class only, the mirror
image of a stack is the stack of the mirror images in the opposite order, and the mirror image of
a skein triple is a skein triple with the two smoothings exchanged.

## Main definitions and results

* `Skein.StatedTangle.reflect`: the mirror image, with every end keeping its label.
* `Skein.StatedTangle.IsotopicB.reflect`: mirror images of isotopic tangles are isotopic.
* `Skein.StatedTangle.reflect_stack`: the mirror image of a stack.
* `Skein.StatedTangle.IsSkeinTriple.reflect`, `Skein.StatedTangle.IsTrivialLoopUnion.reflect`:
  the mirror images of the two pictures of the skein relations.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

/-- The reflection `(t, s) ↦ (t, -s)` of the variable across a band, as a linear map. -/
def acrossReversal : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The reflection of the variable across a band changes the sign of the second variable. -/
@[simp]
theorem acrossReversal_apply (p : ℝ × ℝ) : acrossReversal p = (p.1, -p.2) :=
  rfl

/-- The reflection of the variable across a band is injective. -/
theorem injective_acrossReversal : Injective acrossReversal := fun p q h => by
  simpa [Prod.ext_iff] using h

/-- The reflection of the variable across a band keeps the rectangle. -/
theorem acrossReversal_mem_bandRect {p : ℝ × ℝ} (hp : p ∈ bandRect) : acrossReversal p ∈ bandRect :=
  ⟨hp.1, by simpa using hp.2.2, by simpa using neg_le.1 hp.2.1⟩

/-- The reflection of the variable across a band, as an involution of a map of the plane. -/
theorem acrossReversal_acrossReversal (p : ℝ × ℝ) : acrossReversal (acrossReversal p) = p := by
  simp

/-- The reflection of the variable across a band maps the rectangle onto itself. -/
theorem image_acrossReversal_bandRect : acrossReversal '' bandRect = bandRect :=
  Subset.antisymm (image_subset_iff.2 fun _ hp => acrossReversal_mem_bandRect hp)
    fun p hp => ⟨acrossReversal p, acrossReversal_mem_bandRect hp, acrossReversal_acrossReversal p⟩

variable {S : Type*}

/-- The mirror image of a parametrised band: the band followed by the reflection in the height,
with the variable across it reversed. -/
def mirroredBand (b : ℝ × ℝ → S × ℝ) : ℝ × ℝ → S × ℝ :=
  heightMirror ∘ b ∘ acrossReversal

/-- The mirror image of a band at a point. -/
theorem mirroredBand_apply (b : ℝ × ℝ → S × ℝ) (t s : ℝ) :
    mirroredBand b (t, s) = ((b (t, -s)).1, -(b (t, -s)).2) :=
  rfl

section Sets

variable {n m : ℕ} (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)

/-- The mirror images of annuli sweep out the mirror image of the annuli. -/
theorem bandSet_mirroredBand :
    bandSet (fun i => mirroredBand (c i)) = heightMirror '' bandSet c := by
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨c i (s, -t), ⟨i, s, -t, by rwa [abs_neg], rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
    exact ⟨i, s, -t, by rwa [abs_neg], by simp [mirroredBand]⟩

/-- The mirror images of rectangles sweep out the mirror image of the rectangles. -/
theorem arcBandSet_mirroredBand :
    arcBandSet (fun j => mirroredBand (a j)) = heightMirror '' arcBandSet a := by
  simp only [arcBandSet, image_iUnion, mirroredBand, image_comp, image_acrossReversal_bandRect]

/-- The mirror images of a system of bands sweep out the mirror image of the system. -/
theorem bandSystemSet_mirroredBand :
    bandSystemSet (fun i => mirroredBand (c i)) (fun j => mirroredBand (a j)) =
      heightMirror '' bandSystemSet c a := by
  rw [bandSystemSet, bandSystemSet, bandSet_mirroredBand, arcBandSet_mirroredBand, image_union]

/-- The mirror images of the rectangles have the mirror images of the ends as ends, with the same
labels. -/
theorem bandEnds_mirroredBand {L : Type*} (σ : Fin m → Bool → L) (l : L) :
    bandEnds (fun j => mirroredBand (a j)) σ l = heightMirror '' bandEnds a σ l := by
  ext x
  constructor
  · rintro ⟨j, s, hs, ⟨hl, rfl⟩ | ⟨hl, rfl⟩⟩
    · exact ⟨_, ⟨j, -s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, Or.inl ⟨hl, rfl⟩⟩, rfl⟩
    · exact ⟨_, ⟨j, -s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, Or.inr ⟨hl, rfl⟩⟩, rfl⟩
  · rintro ⟨_, ⟨j, s, hs, ⟨hl, rfl⟩ | ⟨hl, rfl⟩⟩, rfl⟩
    · exact ⟨j, -s, ⟨by linarith [hs.2], by linarith [hs.1]⟩,
        Or.inl ⟨hl, by simp [mirroredBand]⟩⟩
    · exact ⟨j, -s, ⟨by linarith [hs.2], by linarith [hs.1]⟩,
        Or.inr ⟨hl, by simp [mirroredBand]⟩⟩

end Sets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S]

/-- The reflection in the height keeps the boundary of the thickened surface. -/
theorem heightMirror_mem_boundary_iff {p : S × ℝ} :
    heightMirror p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔
      p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) :=
  TangleStack.prodMap_id_mem_boundary_iff

/-- The derivative of the change of sign does not vanish. -/
theorem deriv_neg_ne_zero (t : ℝ) : deriv (Neg.neg : ℝ → ℝ) t ≠ 0 := by
  rw [(hasDerivAt_neg t).deriv]
  norm_num

/-- The mirror image of a family of embedded annuli is a family of embedded annuli. -/
theorem isBandFamily_mirroredBand {n : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    (hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c) :
    IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun i => mirroredBand (c i)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  refine ⟨fun i => contMDiff_heightMirror.comp ((h1 i).comp acrossReversal.contDiff.contMDiff),
    fun i s t => ?_, fun i s t ht => ?_, fun i j s t s' t' ht ht' heq => ?_, fun i s t ht => ?_⟩
  · simp only [mirroredBand, comp_apply, acrossReversal_apply, h2]
  · have hd1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) acrossReversal (s, t) :=
      acrossReversal.differentiableAt.mdifferentiableAt
    have hd2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i) (acrossReversal (s, t)) :=
      (h1 i).mdifferentiableAt (by simp)
    refine Height.injective_mfderiv_prodMap_id_comp (h := Neg.neg) (f := c i ∘ acrossReversal)
      (hd2.comp (s, t) hd1) ?_ differentiable_neg.differentiableAt (deriv_neg_ne_zero _)
    rw [mfderiv_comp (s, t) hd2 hd1, mfderiv_eq_fderiv, acrossReversal.fderiv]
    exact (h3 i s (-t) (by rwa [abs_neg])).comp injective_acrossReversal
  · obtain ⟨hij, ht'', k, hk⟩ :=
      h4 i j s (-t) s' (-t') (by rwa [abs_neg]) (by rwa [abs_neg]) (injective_heightMirror heq)
    exact ⟨hij, neg_inj.1 ht'', k, hk⟩
  · exact Height.prodMap_id_mem_interior_iff.2 (h5 i s (-t) (by rwa [abs_neg]))

/-- The mirror image of a system of bands is a system of bands. -/
theorem isBandSystem_mirroredBand {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hc : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a) :
    IsBandSystem (I.prod 𝓘(ℝ, ℝ)) (fun i => mirroredBand (c i)) (fun j => mirroredBand (a j)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  refine ⟨isBandFamily_mirroredBand h1, fun j => ?_, fun j p hp => ?_,
    fun j j' p hp p' hp' heq => ?_, fun j p hp => ?_, ?_⟩
  · exact contMDiff_heightMirror.comp_contMDiffOn ((h2 j).comp
      acrossReversal.contDiff.contMDiff.contMDiffOn fun _ hp => acrossReversal_mem_bandRect hp)
  · have hmap : MapsTo acrossReversal bandRect bandRect := fun _ hp =>
      acrossReversal_mem_bandRect hp
    have hd1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) acrossReversal bandRect p :=
      acrossReversal.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
    have hd2 := ((h2 j).mdifferentiableOn (by simp)) _ (acrossReversal_mem_bandRect hp)
    have hu := TangleStack.uniqueMDiffOn_bandRect p hp
    refine TangleStack.injective_mfderivWithin_push (h := Neg.neg) (f := a j ∘ acrossReversal) hp
      (hd2.comp p hd1 hmap) ?_ differentiable_neg.differentiableAt (deriv_neg_ne_zero _)
    rw [mfderivWithin_comp p hd2 hd1 hmap hu, mfderivWithin_eq_fderivWithin,
      acrossReversal.fderivWithin hu.uniqueDiffWithinAt]
    exact (h3 j _ (acrossReversal_mem_bandRect hp)).comp injective_acrossReversal
  · obtain ⟨hj, hpp⟩ := h4 j j' _ (acrossReversal_mem_bandRect hp) _
      (acrossReversal_mem_bandRect hp') (injective_heightMirror heq)
    exact ⟨hj, injective_acrossReversal hpp⟩
  · exact heightMirror_mem_boundary_iff.trans (h5 j _ (acrossReversal_mem_bandRect hp))
  · rw [bandSet_mirroredBand, arcBandSet_mirroredBand]
    exact (disjoint_image_iff injective_heightMirror).2 h6

/-- The mirror image of a boundary tangle, with the variable across each band reversed, is a
boundary tangle: the framing at the ends points upwards. -/
theorem isTangleParam_mirroredBand {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hc : IsTangleParam I X c a) :
    IsTangleParam I X (fun i => mirroredBand (c i)) (fun j => mirroredBand (a j)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  have hneg : ∀ s ∈ Icc (-1 : ℝ) 1, -s ∈ Icc (-1 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨isBandSystem_mirroredBand h1, fun j t ht s hs => ?_, fun j t ht s hs s' hs' hss => ?_, ?_⟩
  · refine ⟨(h2 j t ht (-s) (hneg s hs)).1, ?_⟩
    simpa [mirroredBand_apply] using (h2 j t ht (-s) (hneg s hs)).2
  · simpa [mirroredBand_apply] using h3 j t ht (hneg s' hs') (hneg s hs) (neg_lt_neg hss)
  · rw [bandSystemSet_mirroredBand]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpb hqb hpq hheight
    rw [h4 p hp q hq (heightMirror_mem_boundary_iff.1 hpb) (heightMirror_mem_boundary_iff.1 hqb)
      hpq (neg_inj.1 hheight)]

namespace StatedTangle

variable {X : Set S} {L : Type*}

/-- The mirror image of a stated tangle under the reflection `(x, h) ↦ (x, -h)` of the thickened
surface: the images of its bands and of its ends, each end keeping its label. -/
def reflect (T : StatedTangle I X L) : StatedTangle I X L :=
  ⟨(heightMirror '' T.1.1, fun l => heightMirror '' T.1.2 l), by
    obtain ⟨n, m, c, a, σ, hp, hB, he⟩ := T.2
    exact ⟨n, m, fun i => mirroredBand (c i), fun j => mirroredBand (a j), σ,
      isTangleParam_mirroredBand hp, (hB ▸ (bandSystemSet_mirroredBand c a).symm :),
      funext fun l => (by rw [he, bandEnds_mirroredBand])⟩⟩

/-- The bands of the mirror image. -/
theorem reflect_fst (T : StatedTangle I X L) : T.reflect.1.1 = heightMirror '' T.1.1 :=
  rfl

/-- The ends of the mirror image. -/
theorem reflect_snd (T : StatedTangle I X L) (l : L) :
    T.reflect.1.2 l = heightMirror '' T.1.2 l :=
  rfl

/-- The mirror image of the mirror image is the tangle. -/
theorem reflect_reflect (T : StatedTangle I X L) : T.reflect.reflect = T :=
  Subtype.ext (Prod.ext (by simp [reflect_fst, image_image, heightMirror_heightMirror])
    (funext fun l => by simp [reflect_snd, image_image, heightMirror_heightMirror]))

/-- The mirror image of the empty tangle is empty. -/
theorem reflect_empty : (empty I X L).reflect = empty I X L :=
  Subtype.ext (Prod.ext (image_empty heightMirror) (funext fun _ => image_empty heightMirror))

/-- The mirror image of a stack is the stack of the mirror images in the opposite order. -/
theorem reflect_stack (T₁ T₂ : StatedTangle I X L) :
    (T₁.stack T₂).reflect = T₂.reflect.stack T₁.reflect := by
  have key : ∀ A B : Set (S × ℝ),
      heightMirror '' (Prod.map id Height.up '' A ∪ Prod.map id Height.down '' B) =
        Prod.map id Height.up '' (heightMirror '' B) ∪
          Prod.map id Height.down '' (heightMirror '' A) := fun A B => by
    rw [image_union, image_image, image_image, image_image, image_image, union_comm]
    exact congrArg₂ _ (image_congr fun p _ => heightMirror_prodMap_down p)
      (image_congr fun p _ => heightMirror_prodMap_up p)
  exact Subtype.ext (Prod.ext (key _ _) (funext fun _ => key _ _))

/-- Mirror images of isotopic tangles are isotopic. -/
theorem IsotopicB.reflect {T T' : StatedTangle I X L} (h : T.IsotopicB T') :
    T.reflect.IsotopicB T'.reflect := by
  obtain ⟨n, m, c, a, σ, ⟨hc, ha⟩, hp, hT, hT'⟩ := h
  have hι : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      fun p : ℝ × ℝ × ℝ => (p.1, acrossReversal p.2) :=
    (contDiff_fst.prodMk (acrossReversal.contDiff.comp contDiff_snd)).contMDiff
  have hset : ∀ u, (bandSystemSet (fun i => mirroredBand (c u i)) (fun j => mirroredBand (a u j)),
      bandEnds (fun j => mirroredBand (a u j)) σ) =
        (heightMirror '' bandSystemSet (c u) (a u),
          fun l => heightMirror '' bandEnds (a u) σ l) := fun u =>
    Prod.ext (bandSystemSet_mirroredBand _ _) (funext (bandEnds_mirroredBand _ _))
  refine ⟨n, m, fun u i => mirroredBand (c u i), fun u j => mirroredBand (a u j), σ,
    ⟨fun i => contMDiff_heightMirror.comp ((hc i).comp hι), fun j => ?_⟩,
    fun u hu => isTangleParam_mirroredBand (hp u hu), ?_, ?_⟩
  · exact contMDiff_heightMirror.comp_contMDiffOn ((ha j).comp hι.contMDiffOn
      fun p hp' => ⟨trivial, acrossReversal_mem_bandRect hp'.2⟩)
  · rw [hset]
    exact Prod.ext (by rw [reflect_fst, hT]) (funext fun l => by rw [reflect_snd, hT])
  · rw [hset]
    exact Prod.ext (by rw [reflect_fst, hT']) (funext fun l => by rw [reflect_snd, hT'])

end StatedTangle

/-! ### The pictures of the skein relations -/

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S}

/-- The mirror image of an oriented coordinate ball, composed with the reflection of `ℝ³`, is an
oriented coordinate ball of the thickened surface. -/
theorem IsOrientedBall.heightMirror_comp_crossingMirror {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation o) φ) :
    IsOrientedBall (thickenedOrientation o) ((heightMirror ∘ φ) ∘ crossingMirror) := by
  refine IsOrientedBall.comp_crossingMirror ⟨contMDiff_heightMirror.comp hφ.1, fun x => ?_,
    injective_heightMirror.comp_injOn hφ.2.2⟩
  exact (preserves_heightMirror o (φ x)).comp (hφ.2.1 x)
    (contMDiff_heightMirror.mdifferentiableAt (by simp)) (hφ.1.mdifferentiableAt (by simp))

namespace StatedTangle

variable {X : Set S} {L : Type*}

/-- **The mirror image of a skein triple** is a skein triple with the two smoothings
exchanged. -/
theorem IsSkeinTriple.reflect {Tp TA TB : StatedTangle I X L}
    (h : StatedTangle.IsSkeinTriple o Tp TA TB) :
    StatedTangle.IsSkeinTriple o Tp.reflect TB.reflect TA.reflect := by
  obtain ⟨φ, hφ, ⟨n, m, c, a, hca, hTp, hover, hunder⟩, e1, e2, e3, e4, e5, e6, e7⟩ := h
  set ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ := (heightMirror ∘ φ) ∘ crossingMirror with hψ
  have hinj := injective_heightMirror (F := S)
  have himg : ∀ A, ψ '' (A ∩ standardBall) =
      heightMirror '' (φ '' (crossingMirror '' A ∩ standardBall)) := fun A => by
    rw [hψ, image_comp_crossingMirror, image_comp]
  have hball : ψ '' standardBall = heightMirror '' (φ '' standardBall) := by
    rw [hψ, image_comp_crossingMirror_standardBall, image_comp]
  have hover' : ∀ t s : ℝ, crossingMirror (overRibbon (t, s)) = overRibbon (-t, s) := fun t s => by
    simp [overRibbon, crossingMirror_ribbonOver, hill_neg]
  have hunder' : ∀ t s : ℝ, crossingMirror (underRibbon (t, s)) = underRibbon (t, s) :=
    crossingMirror_ribbonUnder
  refine ⟨ψ, hφ.heightMirror_comp_crossingMirror,
    ⟨n, m, _, _, isTangleParam_mirroredBand hca, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bandSystemSet_mirroredBand, reflect_fst, hTp]
  · rcases hover with ⟨i, t₀, v, e, hv, he, h⟩ | ⟨j, t₀, v, e, hv, he, h⟩
    · refine Or.inl ⟨i, t₀, -v, -e, neg_ne_zero.2 hv, by rwa [abs_neg], fun t ht s hs => ?_⟩
      have h' := h (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ s hs
      rw [mul_neg] at h'
      simp only [hψ, comp_apply, hover', mirroredBand, acrossReversal_apply, neg_mul, neg_neg]
      rw [h']
    · refine Or.inr ⟨j, t₀, -v, -e, neg_ne_zero.2 hv, by rwa [abs_neg], fun t ht s hs => ?_⟩
      have h' := h (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ s hs
      rw [mul_neg] at h'
      rw [neg_mul]
      refine ⟨h'.1, h'.2.1, ?_⟩
      simp only [hψ, comp_apply, hover', mirroredBand, acrossReversal_apply, neg_mul, neg_neg]
      rw [h'.2.2]
  · rcases hunder with ⟨i, t₀, v, e, hv, he, h⟩ | ⟨j, t₀, v, e, hv, he, h⟩
    · refine Or.inl ⟨i, t₀, v, -e, hv, by rwa [abs_neg], fun t ht s hs => ?_⟩
      simp only [hψ, comp_apply, hunder', mirroredBand, acrossReversal_apply, neg_mul, neg_neg]
      rw [h t ht s hs]
    · refine Or.inr ⟨j, t₀, v, -e, hv, by rwa [abs_neg], fun t ht s hs => ?_⟩
      obtain ⟨h1, h2, h3⟩ := h t ht s hs
      refine ⟨h1, h2, ?_⟩
      simp only [hψ, comp_apply, hunder', mirroredBand, acrossReversal_apply, neg_mul, neg_neg]
      rw [h3]
  · rw [reflect_fst, hball, ← image_inter hinj, e1, himg, image_crossingMirror_ribbonCrossing]
  · rw [reflect_fst, hball, ← image_inter hinj, e3, himg, image_crossingMirror_ribbonZero]
  · rw [reflect_fst, hball, ← image_inter hinj, e2, himg, image_crossingMirror_ribbonInfty]
  · rw [reflect_fst, reflect_fst, hball, ← image_sdiff hinj, ← image_sdiff hinj, e5]
  · rw [reflect_fst, reflect_fst, hball, ← image_sdiff hinj, ← image_sdiff hinj, e4]
  · exact funext fun l => by rw [reflect_snd, reflect_snd, e7]
  · exact funext fun l => by rw [reflect_snd, reflect_snd, e6]

/-- The mirror image of a union with a trivial loop is a union with a trivial loop. -/
theorem IsTrivialLoopUnion.reflect {T T' : StatedTangle I X L}
    (h : StatedTangle.IsTrivialLoopUnion o T T') :
    StatedTangle.IsTrivialLoopUnion o T.reflect T'.reflect := by
  obtain ⟨φ, hφ, hdisj, hT', he⟩ := h
  refine ⟨_, hφ.heightMirror_comp_crossingMirror, ?_, ?_, ?_⟩
  · rw [image_comp_crossingMirror_standardBall, image_comp, reflect_fst]
    exact (disjoint_image_iff injective_heightMirror).2 hdisj
  · rw [reflect_fst, hT', image_union, reflect_fst, image_comp (heightMirror ∘ φ) crossingMirror,
      image_crossingMirror_standardAnnulus, image_comp]
  · exact funext fun l => by rw [reflect_snd, reflect_snd, he]

end StatedTangle

end Skein
