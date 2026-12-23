/-
At `A = -1`, inserting a framed link next to a shrunk link is multiplying by its class.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiHomotopyCores
import Canon.Lemmas.Skein.Homotopy.Invariance
import Canon.Lemmas.Skein.CharacterRing.Assembly
import Canon.Lemmas.Skein.StackUnion
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.BallExistence

/-!
# Insertion next to a shrunk link at `A = -1`

Let `j` be a self-map of the thickened twice-punctured disc that is joined to the identity, and
`K` a framed link outside its range.  The skein module has the linear map `[L] ↦ [j(L) ∪ K]`.
This file shows that at `A = -1` this map is the left multiplication by the class of `K`.

The reason is the homotopy invariance of the skein class at `A = -1`: the class of a framed link
then depends only on the free homotopy classes of its core curves.  The product `[K] [L]` is the
class of the union of `L` with a translate of `K` high above `L`.  The core curves of this
translate are homotopic to those of `K`, by lowering the heights, and the core curves of `j(L)`
are homotopic to those of `L`, by following the family that joins `j` to the identity.  So the
two unions have the same class.

## Main statement

* `Skein.TwicePuncturedDisc.unionRight_neg_one_eq_mul`: at `A = -1` the insertion of a framed
  link is the multiplication by its class.
-/

open scoped Manifold ContDiff
open Set Real Function TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

/-- **At `A = -1` the insertion of a framed link is the multiplication by its class.**  Let
`G (u, ·)`, for `u` in `[0, 1]`, be a continuous family of maps of the plane which send the
interior of the twice-punctured disc into itself, starting from the identity, and let the map
`j = (x, t) ↦ (G (1, x), w t)` of the thickened disc be smooth, injective and
orientation-preserving.  For a framed link `K` outside the range of `j`, the linear map
`[L] ↦ [j(L) ∪ K]` is, at `A = -1`, the multiplication by the class of `K` on the left: at
`A = -1` the class of a framed link depends only on the free homotopy classes of its core
curves, and `j(L) ∪ K` has the core curves of the link `K` placed above `L`, up to homotopy. -/
theorem unionRight_neg_one_eq_mul (R : Type*) [CommRing R]
    {G : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {w : ℝ → ℝ}
    (hG : Continuous G) (hG0 : ∀ p, G (0, p) = p)
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Opens.interior twicePuncturedDisc,
      G (u, p) ∈ Opens.interior twicePuncturedDisc)
    (hj : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (ofPlaneMap (fun p => G (1, p)) w))
    (hinj : Injective (ofPlaneMap (fun p => G (1, p)) w))
    (ho : (thickenedOrientation orientation).Preserves (thickenedOrientation orientation)
      (ofPlaneMap (fun p => G (1, p)) w))
    {K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hdisj : Disjoint (range (ofPlaneMap (fun p => G (1, p)) w))
      (K : Set (Opens.interior twicePuncturedDisc × ℝ)))
    (E : SkeinAlgebra orientation R (-1)) :
    SkeinModule.unionRight (thickenedOrientation orientation) (thickenedOrientation orientation)
        R (-1) (ofPlaneMap (fun p => G (1, p)) w) K E =
      SkeinModule.mk (thickenedOrientation orientation) R (-1) K * E := by
  have hE3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by
    simp
  suffices key : SkeinModule.unionRight (thickenedOrientation orientation)
      (thickenedOrientation orientation) R (-1) (ofPlaneMap (fun p => G (1, p)) w) K =
        SkeinAlgebra.mul orientation R (-1)
          (SkeinModule.mk (thickenedOrientation orientation) R (-1) K) from
    LinearMap.congr_fun key E
  refine SkeinModule.hom_ext _ R _ fun L => ?_
  rw [SkeinModule.unionRight_mk hj hinj ho hdisj L]
  change _ = SkeinModule.mk (thickenedOrientation orientation) R (-1) K *
    SkeinModule.mk (thickenedOrientation orientation) R (-1) L
  -- a translate of `K` above `L`
  obtain ⟨a, ha⟩ := exists_forall_lt_add_height K.isCompact_coe L.isCompact_coe
  obtain ⟨m, bK, hbK, hKb⟩ := K.exists_bands
  obtain ⟨n, bL, hbL, hLb⟩ := L.exists_bands
  have hKb : (K : Set (Opens.interior twicePuncturedDisc × ℝ)) = bandSet bK := hKb
  have hLb : (L : Set (Opens.interior twicePuncturedDisc × ℝ)) = bandSet bL := hLb
  have hbK' : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) fun i p => ((bK i p).1, (bK i p).2 + a) :=
    hbK.prodMap_id (h := fun t => t + a) (contDiff_id.add contDiff_const) fun t => by
      rw [deriv_add_const, deriv_id'']
      exact one_pos
  let K' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ) :=
    ⟨_, m, _, hbK', rfl⟩
  have hK' : (K' : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      Prod.map id (fun t => t + a) '' (K : Set (Opens.interior twicePuncturedDisc × ℝ)) := by
    rw [hKb, ← bandSet_comp]
    rfl
  have hd : Disjoint (K' : Set (Opens.interior twicePuncturedDisc × ℝ))
      (L : Set (Opens.interior twicePuncturedDisc × ℝ)) := by
    rw [Set.disjoint_left]
    intro q hq hqL
    rw [hK'] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact lt_irrefl _ (ha p hp _ hqL)
  have hU : ((K'.union L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (Opens.interior twicePuncturedDisc × ℝ)) : Set (Opens.interior twicePuncturedDisc × ℝ)) =
        Prod.map id (fun t => t + a) '' (K : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
          (L : Set (Opens.interior twicePuncturedDisc × ℝ)) := by
    rw [FramedLink.coe_union hd, hK']
  rw [SkeinAlgebra.mk_mul_mk_eq_mk_union_add_height orientation R (-1)
    (fun p hp q hq _ => ha p hp q hq) hU]
  -- the core curves of the two unions
  have hcK : K.HasCores fun i => hbK.coreLoop i := FramedLink.hasCores_coreLoop hbK hKb
  have hcK' : K'.HasCores fun i => hbK'.coreLoop i := FramedLink.hasCores_coreLoop hbK' rfl
  have hcL : L.HasCores fun i => hbL.coreLoop i := FramedLink.hasCores_coreLoop hbL hLb
  have hbjL : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ))
      fun i p => ofPlaneMap (fun p => G (1, p)) w (bL i p) :=
    hbL.comp_of_preserves hj hinj ho
  have hjL : ((L.map (ofPlaneMap (fun p => G (1, p)) w) : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (Opens.interior twicePuncturedDisc × ℝ)) : Set (Opens.interior twicePuncturedDisc × ℝ)) =
        ofPlaneMap (fun p => G (1, p)) w '' (L : Set (Opens.interior twicePuncturedDisc × ℝ)) :=
    FramedLink.coe_map hj hinj ho L
  have hcjL : (L.map (ofPlaneMap (fun p => G (1, p)) w) : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (Opens.interior twicePuncturedDisc × ℝ)).HasCores fun i => hbjL.coreLoop i :=
    FramedLink.hasCores_coreLoop hbjL (by rw [hjL, hLb, bandSet_comp])
  have hdj : Disjoint (K : Set (Opens.interior twicePuncturedDisc × ℝ))
      ((L.map (ofPlaneMap (fun p => G (1, p)) w) : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (Opens.interior twicePuncturedDisc × ℝ)) :
          Set (Opens.interior twicePuncturedDisc × ℝ)) := by
    rw [hjL]
    exact (hdisj.mono_left (image_subset_range _ _)).symm
  have h1 := hcK.append hcjL hdj (L'' := (L.map (ofPlaneMap (fun p => G (1, p)) w)).union K)
    (by rw [FramedLink.coe_map_union hj hinj ho L hdisj, hjL, Set.union_comm])
  have h2 := hcK'.append hcL hd (L'' := K'.union L) (FramedLink.coe_union hd)
  refine Skein.Homotopy.mk_eq_of_hasCores_of_homotopic _ hE3 R h1 h2 fun i => ?_
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left, Fin.append_left]
    refine (homotopic_of_eq_addHeight (a := a) fun z => ?_).symm
    obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
    rw [IsBandFamily.coreLoop_exp, IsBandFamily.coreLoop_exp]
  | right i =>
    rw [Fin.append_right, Fin.append_right]
    refine homotopic_of_eq_ofPlaneMap (w := w) hG hG0 hmem fun z => ?_
    obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
    rw [IsBandFamily.coreLoop_exp, IsBandFamily.coreLoop_exp]

end Skein.TwicePuncturedDisc
