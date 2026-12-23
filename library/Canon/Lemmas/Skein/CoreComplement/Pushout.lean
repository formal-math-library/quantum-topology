/-
The skein module of a three-manifold as a pushout over the complement of two circles.
-/
import Canon.Lemmas.Skein.TwoCores.Isotopy
import Canon.Lemmas.Skein.OpensChart

/-!
# The skein module presented off two circles

Let `c₁`, `c₂` be disjoint tubed circles (`Skein.IsTubedCircle`) of an oriented Hausdorff
three-manifold `M`, let `W` be the complement of `c₁ ∪ c₂`, and `U₁`, `U₂` the complements of
`c₂` and of `c₁`, so that `W = U₁ ∩ U₂` and `M = U₁ ∪ U₂`.

Every framed link of `M` is isotopic to a framed link of `W`, and two framed links of `W` which
are isotopic in `M` are joined by a chain of isotopies in `U₁` or in `U₂`
(`Canon.Lemmas.Skein.TwoCores.Isotopy`).  If moreover every skein triple of `M`, and every union
with a trivial framed knot, is carried by isotopies to one of `W`, then the skein module of `M`
is the quotient of the skein module of `W` by the sum of the kernels of the maps to the skein
modules of `U₁` and `U₂`: sending a framed link of `M` to the class of an isotopic framed link
of `W` is well defined modulo these kernels and respects the skein relations, which gives a
left inverse of the map from the quotient.

## Main results

* `Skein.SkeinModule.surjective_map_val_of_isTubedCircle`: the skein module of `W` maps onto the
  skein module of `M`.
* `Skein.SkeinModule.surjective_and_ker_map_val_of_isTubedCircle`: moreover the kernel is the
  sum of the kernels of the maps to the skein modules of `U₁` and `U₂`.
-/

open Set Function TopologicalSpace
open scoped Manifold ContDiff

namespace Skein

namespace SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] {c₁ c₂ : Set M} {W U₁ U₂ : Opens M}
  {R : Type*} [CommRing R] {A : Rˣ}

/-- The map of skein modules induced by the inclusion of an open subset sends the class of a
framed link to the class of its image. -/
theorem map_val_mk (o : Manifold.Orientation I M) (K : FramedLink I W) :
    map (o.restrictOpens W) o R A (Subtype.val : W → M) (mk (o.restrictOpens W) R A K) =
      mk o R A (K.map Subtype.val) :=
  map_mk contMDiff_subtype_val Subtype.val_injective (o.restrictOpens_preserves W) K

/-- The map of skein modules induced by the inclusion of an open subset factors through the skein
module of every larger open subset. -/
theorem map_val_eq_comp_inclusion (o : Manifold.Orientation I M) {W U : Opens M} (h : W ≤ U) :
    map (o.restrictOpens W) o R A (Subtype.val : W → M) =
      (map (o.restrictOpens U) o R A (Subtype.val : U → M)).comp
        (map (o.restrictOpens W) (o.restrictOpens U) R A (Opens.inclusion h)) :=
  map_comp contMDiff_subtype_val Subtype.val_injective (o.restrictOpens_preserves U)
    (contMDiff_inclusion h) (inclusion_injective h) (preserves_inclusion o h)

/-- **Links off two circles span.**  Let `c₁`, `c₂` be disjoint tubed circles of an oriented
Hausdorff three-manifold `M` and `W` the complement of `c₁ ∪ c₂`.  The skein module of `W` maps
onto the skein module of `M`. -/
theorem surjective_map_val_of_isTubedCircle (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (h₁ : IsTubedCircle I c₁) (h₂ : IsTubedCircle I c₂)
    (hd : Disjoint c₁ c₂) (hW : (W : Set M) = (c₁ ∪ c₂)ᶜ) :
    Surjective (map (o.restrictOpens W) o R A (Subtype.val : W → M)) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← span_range_mk o R A, Submodule.span_le]
  rintro _ ⟨L, rfl⟩
  obtain ⟨K, hK⟩ := FramedLink.exists_isotopicB_map_val_compl_circles hE h₁ h₂ hd hW L
  exact ⟨mk (o.restrictOpens W) R A K, by rw [map_val_mk, mk_eq_of_isotopic o R A hK]⟩

/-- Framed links of the complement `W` of two disjoint tubed circles whose images are isotopic in
`M` have the same class in the skein module of `W` modulo the kernels of the maps to the skein
modules of the complements `U₁`, `U₂` of the single circles. -/
theorem mk_sub_mk_mem_ker_sup_ker (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
    (h₁ : IsTubedCircle I c₁) (h₂ : IsTubedCircle I c₂) (hd : Disjoint c₁ c₂)
    (hW : (W : Set M) = (c₁ ∪ c₂)ᶜ) (hU₁ : (U₁ : Set M) = c₂ᶜ) (hU₂ : (U₂ : Set M) = c₁ᶜ)
    (hWU₁ : W ≤ U₁) (hWU₂ : W ≤ U₂) {K K' : FramedLink I W}
    (h : (K.map (Subtype.val : W → M) : FramedLink I M).IsotopicB (K'.map Subtype.val)) :
    mk (o.restrictOpens W) R A K - mk (o.restrictOpens W) R A K' ∈
      LinearMap.ker (map (o.restrictOpens W) (o.restrictOpens U₁) R A (Opens.inclusion hWU₁)) ⊔
        LinearMap.ker
          (map (o.restrictOpens W) (o.restrictOpens U₂) R A (Opens.inclusion hWU₂)) := by
  have hstep : ∀ {U : Opens M} (hWU : W ≤ U) {X Y : FramedLink I W},
      (X.map (Opens.inclusion hWU) : FramedLink I U).IsotopicB (Y.map (Opens.inclusion hWU)) →
      mk (o.restrictOpens W) R A X - mk (o.restrictOpens W) R A Y ∈
        LinearMap.ker (map (o.restrictOpens W) (o.restrictOpens U) R A (Opens.inclusion hWU)) :=
    fun {U} hWU {X Y} hXY => by
      rw [LinearMap.mem_ker, map_sub,
        map_mk (contMDiff_inclusion hWU) (inclusion_injective hWU) (preserves_inclusion o hWU),
        map_mk (contMDiff_inclusion hWU) (inclusion_injective hWU) (preserves_inclusion o hWU),
        mk_eq_of_isotopic _ R A hXY, sub_self]
  have hchain := FramedLink.reflTransGen_of_isotopicB_map_val hE h₁ h₂ hd hW hU₂ hU₁ hWU₂ hWU₁ h
  clear h
  induction hchain with
  | refl =>
    rw [sub_self]
    exact Submodule.zero_mem _
  | tail _ hXY ih =>
    rw [← sub_add_sub_cancel]
    refine Submodule.add_mem _ ih ?_
    rcases hXY with hXY | hXY
    · exact Submodule.mem_sup_right (hstep hWU₂ hXY)
    · exact Submodule.mem_sup_left (hstep hWU₁ hXY)

/-- **The skein module presented off two circles.**  Let `c₁`, `c₂` be disjoint tubed circles of
an oriented Hausdorff three-manifold `M`, `W` the complement of `c₁ ∪ c₂`, and `U₁`, `U₂` the
complements of `c₂` and of `c₁`.  Suppose that every skein triple of `M` is carried by isotopies
of its three links to the image of a skein triple of `W`, and likewise every union with a
trivial framed knot.  Then the skein module of `W` maps onto the skein module of `M`, and the
kernel is the sum of the kernels of the maps to the skein modules of `U₁` and `U₂`. -/
theorem surjective_and_ker_map_val_of_isTubedCircle (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (h₁ : IsTubedCircle I c₁) (h₂ : IsTubedCircle I c₂)
    (hd : Disjoint c₁ c₂) (hW : (W : Set M) = (c₁ ∪ c₂)ᶜ) (hU₁ : (U₁ : Set M) = c₂ᶜ)
    (hU₂ : (U₂ : Set M) = c₁ᶜ) (hWU₁ : W ≤ U₁) (hWU₂ : W ≤ U₂)
    (hR3 : ∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li →
      ∃ Kp K0 Ki : FramedLink I W, IsSkeinTriple (o.restrictOpens W) Kp K0 Ki ∧
        Lp.IsotopicB (Kp.map Subtype.val) ∧ L0.IsotopicB (K0.map Subtype.val) ∧
        Li.IsotopicB (Ki.map Subtype.val))
    (hR2 : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' →
      ∃ K K' : FramedLink I W, IsTrivialUnion (o.restrictOpens W) K K' ∧
        L.IsotopicB (K.map Subtype.val) ∧ L'.IsotopicB (K'.map Subtype.val)) :
    Surjective (map (o.restrictOpens W) o R A (Subtype.val : W → M)) ∧
      LinearMap.ker (map (o.restrictOpens W) o R A (Subtype.val : W → M)) =
        LinearMap.ker (map (o.restrictOpens W) (o.restrictOpens U₁) R A (Opens.inclusion hWU₁)) ⊔
          LinearMap.ker
            (map (o.restrictOpens W) (o.restrictOpens U₂) R A (Opens.inclusion hWU₂)) := by
  refine ⟨surjective_map_val_of_isTubedCircle o hE h₁ h₂ hd hW, le_antisymm ?_ ?_⟩
  · -- the class of an isotopic link of `W`, modulo the two kernels
    set P : Submodule R (SkeinModule (o.restrictOpens W) R A) :=
      LinearMap.ker (map (o.restrictOpens W) (o.restrictOpens U₁) R A (Opens.inclusion hWU₁)) ⊔
        LinearMap.ker
          (map (o.restrictOpens W) (o.restrictOpens U₂) R A (Opens.inclusion hWU₂)) with hP
    have hex : ∀ L : FramedLink I M, ∃ K : FramedLink I W, L.IsotopicB (K.map Subtype.val) :=
      FramedLink.exists_isotopicB_map_val_compl_circles hE h₁ h₂ hd hW
    choose κ hκ using hex
    have hwd : ∀ {K K' : FramedLink I W},
        (K.map (Subtype.val : W → M) : FramedLink I M).IsotopicB (K'.map Subtype.val) →
        P.mkQ (mk (o.restrictOpens W) R A K) = P.mkQ (mk (o.restrictOpens W) R A K') :=
      fun {K K'} h => (Submodule.Quotient.eq P).2
        (mk_sub_mk_mem_ker_sup_ker o hE h₁ h₂ hd hW hU₁ hU₂ hWU₁ hWU₂ h)
    have hval : ∀ {L : FramedLink I M} {K : FramedLink I W}, L.IsotopicB (K.map Subtype.val) →
        P.mkQ (mk (o.restrictOpens W) R A (κ L)) = P.mkQ (mk (o.restrictOpens W) R A K) :=
      fun {L K} h => hwd (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hκ L)) h)
    let r : SkeinModule o R A →ₗ[R] SkeinModule (o.restrictOpens W) R A ⧸ P :=
      lift o R A (fun L => P.mkQ (mk (o.restrictOpens W) R A (κ L)))
        (fun L L' h => hval (Relation.EqvGen.trans _ _ _ h (hκ L')))
        (fun Lp L0 Li h => by
          obtain ⟨Kp, K0, Ki, hK, hp, h0, hi⟩ := hR3 Lp L0 Li h
          rw [hval hp, hval h0, hval hi, mk_skeinTriple _ R A hK, map_add, map_smul, map_smul])
        (fun L L' h => by
          obtain ⟨K, K', hK, hL, hL'⟩ := hR2 L L' h
          rw [hval hL, hval hL', mk_trivialUnion _ R A hK, map_neg, map_smul])
    have hr : r.comp (map (o.restrictOpens W) o R A (Subtype.val : W → M)) = P.mkQ :=
      hom_ext _ R A fun K => by
        rw [LinearMap.comp_apply, map_val_mk, lift_mk]
        exact hval (Relation.EqvGen.refl _)
    intro x hx
    have hx' : P.mkQ x = 0 := by
      rw [← hr, LinearMap.comp_apply, LinearMap.mem_ker.1 hx, map_zero]
    exact (Submodule.Quotient.mk_eq_zero P).1 hx'
  · refine sup_le ?_ ?_
    · rw [map_val_eq_comp_inclusion o hWU₁]
      exact LinearMap.ker_le_ker_comp _ _
    · rw [map_val_eq_comp_inclusion o hWU₂]
      exact LinearMap.ker_le_ker_comp _ _

end SkeinModule

end Skein
