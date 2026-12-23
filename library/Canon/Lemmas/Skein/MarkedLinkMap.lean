/-
Smooth embeddings of surfaces carry links of a marked surface to links of a marked surface.
-/
import Canon.Skein.MarkedSkein
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.TangleStack

/-!
# The image of a link of a marked surface under an embedding of surfaces

Let `j : S → S'` be a smooth injective map of manifolds with injective differential at every
point which sends a point to a boundary point exactly when the point is a boundary point, and let
`B ⊆ S`, `B' ⊆ S'` be sets of marked points such that `j x` is marked exactly when `x` is.  Then
the thickening `(x, t) ↦ (j x, t)` of `j` carries a parametrisation of a link of the marked
surface `(S, B)` to a parametrisation of a link of `(S', B')`, so the image of a link is a link,
and the image of a link with an arc parallel to the boundary has an arc parallel to the boundary.

## Main results

* `Skein.IsBandSystem.prodMap_id`: the thickening carries a system of bands to a system of bands.
* `Skein.IsMarkedLinkParam.map`: the thickening carries a parametrisation of a link of `(S, B)`
  to a parametrisation of a link of `(S', B')`.
* `Skein.IsMarkedLink.map`: the image of a link of `(S, B)` is a link of `(S', B')`.
* `Skein.MarkedLink.HasBoundaryParallelArc.map`: the image of a link with an arc parallel to the
  boundary has an arc parallel to the boundary.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S']
  {j : S → S'} {B : Set S} {B' : Set S'}

/-- The thickening `(x, t) ↦ (j x, t)` of a map `j` has injective differential at a point over a
point where `j` is differentiable with injective differential. -/
theorem injective_mfderiv_prodMap_id_real {p : S × ℝ} (hj : MDifferentiableAt I I' j p.1)
    (hd : Function.Injective (mfderiv I I' j p.1)) :
    Function.Injective
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) (Prod.map j (id : ℝ → ℝ)) p) := by
  rw [mfderiv_prodMap hj mdifferentiableAt_id, mfderiv_id]
  exact hd.prodMap Function.injective_id

/-- The thickening of a map which sends boundary points, and only them, to boundary points
sends a point to a boundary point exactly when the point is a boundary point. -/
theorem prodMap_id_real_mem_boundary_iff (hbd : ∀ x, j x ∈ I'.boundary S' ↔ x ∈ I.boundary S)
    {p : S × ℝ} :
    Prod.map j (id : ℝ → ℝ) p ∈ (I'.prod 𝓘(ℝ, ℝ)).boundary (S' × ℝ) ↔
      p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
  rw [TangleStack.mem_boundary_prod_real_iff, TangleStack.mem_boundary_prod_real_iff]
  exact hbd p.1

/-- The thickening of a smooth injective map of surfaces with injective differential which sends
boundary points, and only them, to boundary points carries a system of bands of the thickened
surface to a system of bands. -/
theorem IsBandSystem.prodMap_id (hj : ContMDiff I I' ∞ j) (hinj : Function.Injective j)
    (hd : ∀ x, Function.Injective (mfderiv I I' j x))
    (hbd : ∀ x, j x ∈ I'.boundary S' ↔ x ∈ I.boundary S)
    {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hc : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a) :
    IsBandSystem (I'.prod 𝓘(ℝ, ℝ)) (fun i => Prod.map j (id : ℝ → ℝ) ∘ c i)
      (fun k => Prod.map j (id : ℝ → ℝ) ∘ a k) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  have hΦ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map j (id : ℝ → ℝ)) :=
    hj.prodMap contMDiff_id
  have hΦinj : Function.Injective (Prod.map j (id : ℝ → ℝ)) :=
    hinj.prodMap Function.injective_id
  have hΦd : ∀ p : S × ℝ, Function.Injective
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) (Prod.map j (id : ℝ → ℝ)) p) := fun p =>
    injective_mfderiv_prodMap_id_real (hj.mdifferentiableAt (by simp)) (hd p.1)
  refine ⟨h1.comp_of_injOn hΦ hΦinj.injOn (fun x _ => hΦd x) fun x hx => ?_,
    fun k => hΦ.comp_contMDiffOn (h2 k), fun k p hp => ?_,
    fun k k' p hp p' hp' heq => h4 k k' p hp p' hp' (hΦinj heq),
    fun k p hp => (prodMap_id_real_mem_boundary_iff hbd).trans (h5 k p hp), ?_⟩
  · obtain ⟨i, s, t, ht, rfl⟩ := hx
    have h7 : c i (s, t) ∉ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
      rw [← ModelWithCorners.compl_interior]
      exact not_not.2 (h1.2.2.2.2 i s t ht)
    have h8 : Prod.map j (id : ℝ → ℝ) (c i (s, t)) ∉ (I'.prod 𝓘(ℝ, ℝ)).boundary (S' × ℝ) :=
      fun h => h7 ((prodMap_id_real_mem_boundary_iff hbd).1 h)
    rw [← ModelWithCorners.compl_interior] at h8
    exact not_not.1 h8
  · have hdΦ : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ))
        (Prod.map j (id : ℝ → ℝ)) (a k p) := hΦ.mdifferentiableAt (by simp)
    rw [mfderiv_comp_mfderivWithin p hdΦ (((h2 k).mdifferentiableOn (by simp)) p hp)
      (TangleStack.uniqueMDiffOn_bandRect p hp)]
    exact (hΦd _).comp (h3 k p hp)
  · rw [TangleStack.bandSet_comp, TangleStack.arcBandSet_comp]
    exact (disjoint_image_iff hΦinj).2 h6

/-- A smooth injective map of surfaces with injective differential which sends boundary points,
and only them, to boundary points carries a parametrisation of a link of the marked surface
`(S, B)` to a parametrisation of a link of `(S', B')`, when `j x` is marked exactly when `x`
is. -/
theorem IsMarkedLinkParam.map (hj : ContMDiff I I' ∞ j) (hinj : Function.Injective j)
    (hd : ∀ x, Function.Injective (mfderiv I I' j x))
    (hbd : ∀ x, j x ∈ I'.boundary S' ↔ x ∈ I.boundary S) (hB : ∀ x, j x ∈ B' ↔ x ∈ B)
    {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hc : IsMarkedLinkParam I B c a) :
    IsMarkedLinkParam I' B' (fun i => Prod.map j (id : ℝ → ℝ) ∘ c i)
      (fun k => Prod.map j (id : ℝ → ℝ) ∘ a k) := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  have hΦ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map j (id : ℝ → ℝ)) :=
    hj.prodMap contMDiff_id
  refine ⟨h1.prodMap_id hj hinj hd hbd, fun k p hp q hq hpq ht => h2 k p hp q hq hpq ht,
    fun k t ht => ?_, fun k => ?_⟩
  · obtain ⟨p, hp, huniq⟩ := h3 k t ht
    exact ⟨p, ⟨hp.1, hp.2.1, (hB _).2 hp.2.2⟩,
      fun q hq => huniq q ⟨hq.1, hq.2.1, (hB _).1 hq.2.2⟩⟩
  · obtain ⟨G, hG, hsys, hends, hzero, hflat⟩ := h4 k
    have hempty : (fun i => Prod.map j (id : ℝ → ℝ) ∘ (Fin.elim0 : Fin 0 → ℝ × ℝ → S × ℝ) i) =
        (Fin.elim0 : Fin 0 → ℝ × ℝ → S' × ℝ) := funext fun i => i.elim0
    refine ⟨fun u l => Prod.map j (id : ℝ → ℝ) ∘ G u l, ⟨fun i => i.elim0,
      fun l => hΦ.comp_contMDiffOn (hG.2 l)⟩, fun u hu => ?_,
      fun u hu p hp hp' => congrArg (Prod.map j (id : ℝ → ℝ)) (hends u hu p hp hp'),
      fun p hp => congrArg (Prod.map j (id : ℝ → ℝ)) (hzero p hp), fun p hp => ?_⟩
    · have h5 := (hsys u hu).prodMap_id hj hinj hd hbd
      rwa [hempty] at h5
    · have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q => (G 1 0 q).1) bandRect :=
        contMDiff_fst.comp_contMDiffOn ((hsys 1 ⟨zero_le_one, le_rfl⟩).2.1 0)
      have hcomp : (fun q => ((Prod.map j (id : ℝ → ℝ) ∘ G 1 0) q).1) =
          j ∘ fun q => (G 1 0 q).1 := rfl
      rw [hcomp, mfderiv_comp_mfderivWithin p (hj.mdifferentiableAt (by simp))
        ((hsm.mdifferentiableOn (by simp)) p hp) (TangleStack.uniqueMDiffOn_bandRect p hp)]
      exact (hd _).comp (hflat p hp)

/-- The image of a link of the marked surface `(S, B)` under such a map is a link of
`(S', B')`. -/
theorem IsMarkedLink.map (hj : ContMDiff I I' ∞ j) (hinj : Function.Injective j)
    (hd : ∀ x, Function.Injective (mfderiv I I' j x))
    (hbd : ∀ x, j x ∈ I'.boundary S' ↔ x ∈ I.boundary S) (hB : ∀ x, j x ∈ B' ↔ x ∈ B)
    {L : Set (S × ℝ)} (hL : IsMarkedLink I B L) :
    IsMarkedLink I' B' (Prod.map j (id : ℝ → ℝ) '' L) := by
  obtain ⟨n, m, c, a, hc, rfl⟩ := hL
  exact ⟨n, m, _, _, hc.map hj hinj hd hbd hB, (TangleStack.bandSystemSet_comp _ c a).symm⟩

/-- The image under such a map of a link with an arc parallel to the boundary has an arc
parallel to the boundary. -/
theorem MarkedLink.HasBoundaryParallelArc.map (hj : ContMDiff I I' ∞ j)
    (hinj : Function.Injective j) (hd : ∀ x, Function.Injective (mfderiv I I' j x))
    (hbd : ∀ x, j x ∈ I'.boundary S' ↔ x ∈ I.boundary S) (hB : ∀ x, j x ∈ B' ↔ x ∈ B)
    {L : MarkedLink I B} {L' : MarkedLink I' B'}
    (hL' : L'.1 = Prod.map j (id : ℝ → ℝ) '' L.1) (hL : L.HasBoundaryParallelArc) :
    L'.HasBoundaryParallelArc := by
  obtain ⟨n, m, c, a, hc, hLc, k, e, h, he, hcont, hinjh, hedge, hwall, hmeet⟩ := hL
  have hΦinj : Function.Injective (Prod.map j (id : ℝ → ℝ)) :=
    hinj.prodMap Function.injective_id
  have hΦc : Continuous (Prod.map j (id : ℝ → ℝ)) := hj.continuous.prodMap continuous_id
  refine ⟨n, m, _, _, hc.map hj hinj hd hbd hB, ?_, k, e, Prod.map j (id : ℝ → ℝ) ∘ h, he,
    hΦc.comp_continuousOn hcont, hΦinj.comp_injOn hinjh,
    fun t ht => congrArg (Prod.map j (id : ℝ → ℝ)) (hedge t ht),
    fun p hp hp' => (prodMap_id_real_mem_boundary_iff hbd).2 (hwall p hp hp'), ?_⟩
  · rw [hL', hLc, TangleStack.bandSystemSet_comp]
  · rw [hL', image_comp, ← image_inter hΦinj, hmeet, image_comp]

end Skein
