/-
Trivial components of framed links in connected three-manifolds.
-/
import Canon.Lemmas.FurtherTheory.Homfly.SplitCircle
import Canon.Lemmas.Skein.FlatChart
import Canon.Lemmas.Skein.Kauffman.CurlRelation
import Canon.Lemmas.Skein.Kauffman.EmptyLinkRelations

/-!
# Trivial components in connected three-manifolds

In a connected oriented three-manifold without boundary the union of a framed link with a trivial
framed knot is unique up to isotopy.  So the relation which removes a trivial component holds in the
Kauffman skein module for every framed link, as it holds for a trivial knot beside one of the bands.

## Main results

* `Skein.IsTrivialUnion.isotopicB`: the union with a trivial framed knot is unique.
* `Skein.KauffmanSkeinModule.trivialComponentRelations_eq_bot`: **a trivial component can be
  removed** in every connected three-manifold.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

open FurtherTheory.SplitCircle Homfly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M}

/-- Isotopic framed oriented links are isotopic as framed links. -/
private theorem isotopicB_of_isotopic {L L' : OrientedFramedLink I M} (h : L.Isotopic L')
    {K K' : FramedLink I M} (hK : (K : Set M) = bandSet L.2.1)
    (hK' : (K' : Set M) = bandSet L'.2.1) : K.IsotopicB K' := by
  induction h generalizing K K' with
  | rel L L' h =>
    obtain ⟨F, σ, e, hF, hfam, he, h0, h1⟩ := h
    refine .rel _ _ ⟨L.1, F, hF, hfam, by rw [hK, h0], hK'.trans (Set.ext fun x => ⟨?_, ?_⟩)⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      have he' : e (σ.symm i) * e (σ.symm i) = 1 := by
        rw [← abs_mul_abs_self, he, one_mul]
      exact ⟨σ.symm i, s, e (σ.symm i) * t, by rwa [abs_mul, he, one_mul], by
        rw [h1, σ.apply_symm_apply, ← mul_assoc, he', one_mul]⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨σ i, s, e i * t, by rwa [abs_mul, he, one_mul], (h1 i s t).symm⟩
  | refl L =>
    obtain rfl : K = K' := FramedLink.ext (hK.trans hK'.symm)
    exact .refl _
  | symm L L' _ ih => exact .symm _ _ (ih hK' hK)
  | trans L₁ L₂ L₃ _ _ ih₁ ih₂ =>
    exact .trans _ ⟨bandSet L₂.2.1, L₂.1, L₂.2.1, L₂.2.2, rfl⟩ _ (ih₁ hK rfl) (ih₂ rfl hK')

/-- Small circles beside two families of bands which give one class. -/
private theorem isotopicB_of_sameBeside {n n' : ℕ} {b : Fin n → ℝ × ℝ → M}
    {b' : Fin n' → ℝ × ℝ → M} (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (hbb' : SameBeside o b b') {L L' K K' : FramedLink I M} (hL : (L : Set M) = bandSet b)
    (hK : (K : Set M) = bandSet b') (h : IsTrivialUnion o L L') (h' : IsTrivialUnion o K K') :
    L'.IsotopicB K' := by
  obtain ⟨φ, hφ, hd, e⟩ := h
  obtain ⟨φ', hφ', hd', e'⟩ := h'
  have hset {m : ℕ} (c : Fin m → ℝ × ℝ → M) (ψ : EuclideanSpace ℝ (Fin 3) → M) :
      bandSet c ∪ ψ '' standardAnnulus = bandSet (Fin.append c (circleBand ψ)) := by
    rw [bandSet_append, ← image_flatRing_stripDomain]
    refine congrArg _ (Set.ext fun x => ⟨?_, ?_⟩)
    · rintro ⟨_, ⟨⟨s, t⟩, ht, rfl⟩, rfl⟩
      refine ⟨0, s / (2 * Real.pi), t, ht, ?_⟩
      show ψ (flatRing (2 * Real.pi * (s / (2 * Real.pi)), t)) = _
      rw [mul_div_cancel₀ s Real.two_pi_pos.ne']
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨_, ⟨(2 * Real.pi * s, t), ht, rfl⟩, rfl⟩
  rw [hL] at hd
  rw [hK] at hd'
  exact isotopicB_of_isotopic (Quotient.exact (hbb' φ φ' (isBandFamily_append hb hφ hd)
    (isBandFamily_append hb' hφ' hd') hφ hφ' hd hd'))
      (e.trans ((congrArg (· ∪ _) hL).trans (hset _ _)))
      (e'.trans ((congrArg (· ∪ _) hK).trans (hset _ _)))

variable [BoundarylessManifold I M] [PreconnectedSpace M]

/-- **The union with a trivial framed knot is unique** up to isotopy, in a connected
three-manifold. -/
theorem IsTrivialUnion.isotopicB (hE : Module.finrank ℝ E = 3) {L L' K K' : FramedLink I M}
    (hLK : L.IsotopicB K) (h : IsTrivialUnion o L L') (h' : IsTrivialUnion o K K') :
    L'.IsotopicB K' := by
  induction hLK generalizing L' K' with
  | rel L K hLK =>
    obtain ⟨n, F, hF, hfam, hL, hK⟩ := hLK
    exact isotopicB_of_sameBeside (hfam 0 (by simp)) (hfam 1 (by simp))
      (SameBeside.of_family o hE hF hfam) hL hK h h'
  | refl L =>
    obtain ⟨n, b, hb, hL⟩ := L.exists_bands
    exact isotopicB_of_sameBeside hb hb (SameBeside.refl o hE hb) hL hL h h'
  | symm L K _ ih => exact .symm _ _ (ih h' h)
  | trans L J K _ _ ih₁ ih₂ =>
    have ⟨φ, _⟩ := h
    obtain ⟨J', hJ⟩ := exists_isTrivialUnion o hE J
      (BoundarylessManifold.isInteriorPoint (I := I) (x := φ 0))
    exact .trans _ _ _ (ih₁ h hJ) (ih₂ hJ h')

/-- **A trivial component can be removed from every framed link** in a connected oriented
three-manifold: the relations removing a trivial component vanish in the Kauffman skein module, over
every commutative ring and at all units `a`, `x`. -/
theorem KauffmanSkeinModule.trivialComponentRelations_eq_bot (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R] (a x : Rˣ) :
    trivialComponentRelations o R a x = ⊥ := by
  refine (trivialComponentRelations_eq_bot_iff o R a x).2 (Submodule.span_le.2 ?_)
  rintro _ ⟨L, L', h, rfl⟩
  rcases eq_empty_or_nonempty (L : Set M) with hL | hL
  · obtain rfl : L = ∅ := (FramedLink.eq_empty_iff L).2 hL
    exact KauffmanLinkModule.mk_sub_smul_mk_empty_mem_emptyLinkRelations o R a x
      (isTrivialUnion_empty_iff.1 h)
  · obtain ⟨L₁, L₂, hL₁, ht⟩ := L.exists_isFramingTwist o hE hL
    obtain ⟨K, K', hK, hKK', e⟩ := KauffmanLinkModule.exists_isTrivialUnion_mk_eq o ht
    have hLK : L.IsotopicB K := .trans _ _ _ hL₁ (.symm _ _ hK)
    rw [KauffmanLinkModule.mk_eq_mk_of_isotopic o R a x hLK,
      KauffmanLinkModule.mk_eq_mk_of_isotopic o R a x (h.isotopicB hE hLK hKK'), e, sub_self]
    exact zero_mem _

end Skein
