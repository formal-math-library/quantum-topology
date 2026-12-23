/-
The inverse of the map of Theorem 3.10 (b), from regions in which the 2-handle is cut.
-/
import Canon.Lemmas.Skein.Relative.SlideMap

/-!
# The inverse of the map on the quotient by the arc-slide ideal

Let `h` be a 2-handle attached to a region `N`.  The inverse of the map from the quotient of
the relative skein module of `N` by the arc-slide ideal to the relative skein module of `N ∪ h`
is built from a family of regions `U w` between `N` and `N ∪ h`, such as the complements in
`N ∪ h` of the cocores of the handle, each with a linear map `e w` from its relative skein
module back to that of `N` which fixes the classes of the relative framed links of `N`.  A
relative framed link `X` of one of the regions has the value `e w [X]` in the quotient; this
file proves that the values extend to a linear map on the relative skein module of `N ∪ h` as
soon as

* two regions give the same value modulo the arc-slide ideal,
* every relative framed link of `N ∪ h` is isotopic to one of some region,
* an isotopy in `N ∪ h` between links of the regions is a chain of isotopies inside regions,
* every skein triple and every union with a trivial knot of `N ∪ h` is, up to isotopy of its
  links, one of some region.

## Main results

* `Skein.relIsotopic_of_eqvGen`: relative framed links joined by a chain of isotopies of bands
  of subsets are isotopic.
* `Skein.Directed.RelSkeinModule.exists_linearMap_slideQuotient_of_regions`: the linear map from the
  relative skein module of `N ∪ h` to the quotient.
* `Skein.Directed.RelSkeinModule.exists_linearEquiv_slideQuotient_of_regions`: the isomorphism of
  Theorem 3.10 (b), when the maps `e w` are isomorphisms.
-/

open scoped Manifold ContDiff

open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}

/-- Two subsets joined by a chain of isotopies of bands are relative framed links together. -/
theorem isRelLink_iff_of_eqvGen {L L' : Set W}
    (hLL' : Relation.EqvGen (Directed.RelBandIsotopic I N ξ) L L') :
    Directed.IsRelLink I N ξ L ↔ Directed.IsRelLink I N ξ L' := by
  induction hLL' with
  | rel L L' hs => exact iff_of_true hs.isRelLink_fst hs.isRelLink_snd
  | refl L => exact Iff.rfl
  | symm L L' _ ih => exact ih.symm
  | trans L L' L'' _ _ ih ih' => exact ih.trans ih'

/-- Relative framed links which are joined by a chain of isotopies of bands of subsets are
isotopic. -/
theorem relIsotopic_of_eqvGen {L L' : Set W}
    (hLL' : Relation.EqvGen (Directed.RelBandIsotopic I N ξ) L L') (hL : Directed.IsRelLink I N ξ L)
    (hL' : Directed.IsRelLink I N ξ L') : Directed.RelIsotopic I N ξ ⟨L, hL⟩ ⟨L', hL'⟩ := by
  induction hLL' with
  | rel L L' hs => exact Relation.EqvGen.rel _ _ hs
  | refl L => exact Relation.EqvGen.refl _
  | symm L L' _ ih => exact Relation.EqvGen.symm _ _ (ih hL' hL)
  | trans L L' L'' hs _ ih ih' =>
    have hm : Directed.IsRelLink I N ξ L' := (isRelLink_iff_of_eqvGen hs).1 hL
    exact Relation.EqvGen.trans _ _ _ (ih hL hm) (ih' hm hL')

namespace Directed.RelSkeinModule

variable {o : Manifold.Orientation I W} {h γ : Set W} {R : Type*} [CommRing R] {A : Rˣ}
  {ι : Type*} {U : ι → Set W}

/-- **The inverse map of Theorem 3.10 (b), from regions in which the handle is cut.**  Let
`U w` be regions whose relative framed links are relative framed links of `N ∪ h` and contain
those of `N`, and let `e w` be linear maps from their relative skein modules to that of `N`
which fix the classes of the relative framed links of `N`.  Suppose that

* `hslide`: for a relative framed link of two of the regions, the two maps give the same value
  modulo the arc-slide ideal of the handle;
* `hoff`: every relative framed link of `N ∪ h` is isotopic in `N ∪ h` to a relative framed
  link of one of the regions;
* `hchain`: relative framed links of regions which are isotopic in `N ∪ h` are joined by a
  chain of isotopies of bands, each inside one region;
* `htriple`, `hunion`: every skein triple of `N ∪ h`, and every union with a trivial knot, is
  a skein triple, respectively a union with a trivial knot, of one of the regions, up to
  isotopy in `N ∪ h` of each of its links.

Then there is a linear map from the relative skein module of `N ∪ h` to the quotient of the
relative skein module of `N` by the arc-slide ideal which sends the class of every relative
framed link of `N` to its class in the quotient. -/
theorem exists_linearMap_slideQuotient_of_regions [Nonempty ι]
    (hNU : ∀ w L, Directed.IsRelLink I N ξ L → Directed.IsRelLink I (U w) ξ L)
    (hUM : ∀ w X, Directed.IsRelLink I (U w) ξ X → Directed.IsRelLink I (N ∪ h) ξ X)
    (e : ∀ w, Directed.RelSkeinModule o (U w) ξ R A →ₗ[R] Directed.RelSkeinModule o N ξ R A)
    (he : ∀ w L, Directed.IsRelLink I N ξ L → e w (mk o (U w) ξ R A L) = mk o N ξ R A L)
    (hslide : ∀ w w' X, Directed.IsRelLink I (U w) ξ X → Directed.IsRelLink I (U w') ξ X →
      e w (mk o (U w) ξ R A X) - e w' (mk o (U w') ξ R A X) ∈ arcSlideIdeal o N h γ ξ R A)
    (hoff : ∀ Z, Directed.IsRelLink I (N ∪ h) ξ Z →
      ∃ w X, Directed.IsRelLink I (U w) ξ X ∧
        Relation.EqvGen (Directed.RelBandIsotopic I (N ∪ h) ξ) Z X)
    (hchain : ∀ X Y : Directed.RelLink I (N ∪ h) ξ, (∃ w, Directed.IsRelLink I (U w) ξ X.1) →
      (∃ w, Directed.IsRelLink I (U w) ξ Y.1) → Directed.RelIsotopic I (N ∪ h) ξ X Y →
      Relation.EqvGen (fun X Y => ∃ w, Directed.RelBandIsotopic I (U w) ξ X Y) X.1 Y.1)
    (htriple : ∀ Lp L0 Li, Directed.IsRelSkeinTriple o (N ∪ h) ξ Lp L0 Li →
      ∃ w Xp X0 Xi, Directed.IsRelSkeinTriple o (U w) ξ Xp X0 Xi ∧
        Relation.EqvGen (Directed.RelBandIsotopic I (N ∪ h) ξ) Lp Xp ∧
        Relation.EqvGen (Directed.RelBandIsotopic I (N ∪ h) ξ) L0 X0 ∧
        Relation.EqvGen (Directed.RelBandIsotopic I (N ∪ h) ξ) Li Xi)
    (hunion : ∀ L L', Directed.IsRelTrivialUnion o (N ∪ h) ξ L L' →
      ∃ w X X', Directed.IsRelTrivialUnion o (U w) ξ X X' ∧
        Relation.EqvGen (Directed.RelBandIsotopic I (N ∪ h) ξ) L X ∧
        Relation.EqvGen (Directed.RelBandIsotopic I (N ∪ h) ξ) L' X') :
    ∃ g : Directed.RelSkeinModule o (N ∪ h) ξ R A →ₗ[R]
        Directed.RelSkeinModule o N ξ R A ⧸ arcSlideIdeal o N h γ ξ R A,
      ∀ L, Directed.IsRelLink I N ξ L →
        g (mk o (N ∪ h) ξ R A L) = Submodule.Quotient.mk (mk o N ξ R A L) := by
  classical
  -- the value of a relative framed link of one of the regions
  obtain ⟨φ, hφ⟩ : ∃ φ : Set W → Directed.RelSkeinModule o N ξ R A ⧸ arcSlideIdeal o N h γ ξ R A,
      ∀ w X, Directed.IsRelLink I (U w) ξ X →
        φ X = Submodule.Quotient.mk (e w (mk o (U w) ξ R A X)) := by
    refine ⟨fun X => if hX : ∃ w, Directed.IsRelLink I (U w) ξ X then
      Submodule.Quotient.mk (e hX.choose (mk o (U hX.choose) ξ R A X)) else 0,
      fun w X hw => ?_⟩
    have hX : ∃ w, Directed.IsRelLink I (U w) ξ X := ⟨w, hw⟩
    simp only [dif_pos hX]
    exact (Submodule.Quotient.eq _).2 (hslide _ _ X hX.choose_spec hw)
  -- it is constant along isotopies inside the regions
  have hstep : ∀ X Y, Relation.EqvGen (fun X Y => ∃ w, Directed.RelBandIsotopic I (U w) ξ X Y) X Y →
      φ X = φ Y := by
    intro X Y hXY
    induction hXY with
    | rel X Y hs =>
      obtain ⟨w, hw⟩ := hs
      rw [hφ w X hw.isRelLink_fst, hφ w Y hw.isRelLink_snd,
        mk_eq_mk_of_relBandIsotopic o (U w) ξ R A hw]
    | refl X => rfl
    | symm X Y _ ih => exact ih.symm
    | trans X Y Z _ _ ih ih' => exact ih.trans ih'
  -- hence along isotopies in `N ∪ h` between links of the regions
  have hwd : ∀ X Y, (∃ w, Directed.IsRelLink I (U w) ξ X) → (∃ w, Directed.IsRelLink I (U w) ξ Y) →
      Relation.EqvGen (Directed.RelBandIsotopic I (N ∪ h) ξ) X Y → φ X = φ Y := by
    intro X Y hX hY hXY
    obtain ⟨w, hw⟩ := hX
    obtain ⟨w', hw'⟩ := hY
    exact hstep X Y (hchain ⟨X, hUM w X hw⟩ ⟨Y, hUM w' Y hw'⟩ ⟨w, hw⟩ ⟨w', hw'⟩
      (relIsotopic_of_eqvGen hXY _ _))
  -- the value of an arbitrary subset: that of a link of a region isotopic to it
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Set W → Directed.RelSkeinModule o N ξ R A ⧸ arcSlideIdeal o N h γ ξ R A,
      ∀ L X, (∃ w, Directed.IsRelLink I (U w) ξ X) →
        Relation.EqvGen (Directed.RelBandIsotopic I (N ∪ h) ξ) L X → Φ L = φ X := by
    refine ⟨fun L => if hL : ∃ X, (∃ w, Directed.IsRelLink I (U w) ξ X) ∧
        Relation.EqvGen (Directed.RelBandIsotopic I (N ∪ h) ξ) L X then φ hL.choose else 0,
      fun L X hX hLX => ?_⟩
    have hL : ∃ X, (∃ w, Directed.IsRelLink I (U w) ξ X) ∧
        Relation.EqvGen (Directed.RelBandIsotopic I (N ∪ h) ξ) L X := ⟨X, hX, hLX⟩
    simp only [dif_pos hL]
    exact hwd _ _ hL.choose_spec.1 hX
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hL.choose_spec.2) hLX)
  refine ⟨lift Φ (fun L L' hLL' => ?_) (fun Lp L0 Li ht => ?_) (fun L L' hu => ?_),
    fun L hL => ?_⟩
  · obtain ⟨w, X, hX, hLX⟩ := hoff L hLL'.isRelLink_fst
    rw [hΦ L X ⟨w, hX⟩ hLX, hΦ L' X ⟨w, hX⟩ (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hLL')) hLX)]
  · obtain ⟨w, Xp, X0, Xi, hX, hp, h0, hi⟩ := htriple Lp L0 Li ht
    rw [hΦ Lp Xp ⟨w, hX.isRelLink_pos⟩ hp, hΦ L0 X0 ⟨w, hX.1⟩ h0, hΦ Li Xi ⟨w, hX.2.1⟩ hi,
      hφ w Xp hX.isRelLink_pos, hφ w X0 hX.1, hφ w Xi hX.2.1,
      mk_eq_of_isRelSkeinTriple o (U w) ξ R A hX, map_add, map_smul, map_smul]
    rfl
  · obtain ⟨w, X, X', hX, hLX, hLX'⟩ := hunion L L' hu
    rw [hΦ L X ⟨w, hX.1⟩ hLX, hΦ L' X' ⟨w, hX.2.1⟩ hLX', hφ w X hX.1, hφ w X' hX.2.1,
      mk_eq_of_isRelTrivialUnion o (U w) ξ R A hX, map_neg, map_smul]
    rfl
  · obtain ⟨w⟩ := ‹Nonempty ι›
    have hLU := hNU w L hL
    rw [lift_mk _ _ _ _ (hUM w L hLU), hΦ L L ⟨w, hLU⟩ (Relation.EqvGen.refl _), hφ w L hLU,
      he w L hL]

/-- **Theorem 3.10 (b), from regions in which the handle is cut.**  Let `U w` be regions
between `N` and `N ∪ h`, with the framed points on their boundaries, and let `e w` be linear
isomorphisms from their relative skein modules to that of `N` which fix the classes of the
relative framed links of `N`.  Under the four hypotheses of
`Skein.Directed.RelSkeinModule.exists_linearMap_slideQuotient_of_regions`, the quotient of the
relative skein module of `N` by the arc-slide ideal of the handle is isomorphic to the relative
skein module of `N ∪ h`, by the map which sends the class of every relative framed link of `N` to
its class in `N ∪ h`. -/
theorem exists_linearEquiv_slideQuotient_of_regions [Nonempty ι]
    (hξ : IsFramedPoints I (N ∪ h) ξ) (hξU : ∀ w, IsFramedPoints I (U w) ξ)
    (hNU : ∀ w, N ⊆ U w) (hUM : ∀ w, U w ⊆ N ∪ h)
    (e : ∀ w, Directed.RelSkeinModule o (U w) ξ R A ≃ₗ[R] Directed.RelSkeinModule o N ξ R A)
    (he : ∀ w L, Directed.IsRelLink I N ξ L → e w (mk o (U w) ξ R A L) = mk o N ξ R A L)
    (hslide : ∀ w w' X, Directed.IsRelLink I (U w) ξ X → Directed.IsRelLink I (U w') ξ X →
      e w (mk o (U w) ξ R A X) - e w' (mk o (U w') ξ R A X) ∈ arcSlideIdeal o N h γ ξ R A)
    (hoff : ∀ Z, Directed.IsRelLink I (N ∪ h) ξ Z →
      ∃ w X, Directed.IsRelLink I (U w) ξ X ∧
        Relation.EqvGen (Directed.RelBandIsotopic I (N ∪ h) ξ) Z X)
    (hchain : ∀ X Y : Directed.RelLink I (N ∪ h) ξ, (∃ w, Directed.IsRelLink I (U w) ξ X.1) →
      (∃ w, Directed.IsRelLink I (U w) ξ Y.1) → Directed.RelIsotopic I (N ∪ h) ξ X Y →
      Relation.EqvGen (fun X Y => ∃ w, Directed.RelBandIsotopic I (U w) ξ X Y) X.1 Y.1)
    (htriple : ∀ Lp L0 Li, Directed.IsRelSkeinTriple o (N ∪ h) ξ Lp L0 Li →
      ∃ w Xp X0 Xi, Directed.IsRelSkeinTriple o (U w) ξ Xp X0 Xi ∧
        Relation.EqvGen (Directed.RelBandIsotopic I (N ∪ h) ξ) Lp Xp ∧
        Relation.EqvGen (Directed.RelBandIsotopic I (N ∪ h) ξ) L0 X0 ∧
        Relation.EqvGen (Directed.RelBandIsotopic I (N ∪ h) ξ) Li Xi)
    (hunion : ∀ L L', Directed.IsRelTrivialUnion o (N ∪ h) ξ L L' →
      ∃ w X X', Directed.IsRelTrivialUnion o (U w) ξ X X' ∧
        Relation.EqvGen (Directed.RelBandIsotopic I (N ∪ h) ξ) L X ∧
        Relation.EqvGen (Directed.RelBandIsotopic I (N ∪ h) ξ) L' X') :
    ∃ f : (Directed.RelSkeinModule o N ξ R A ⧸ arcSlideIdeal o N h γ ξ R A) ≃ₗ[R]
        Directed.RelSkeinModule o (N ∪ h) ξ R A,
      ∀ L, Directed.IsRelLink I N ξ L →
        f (Submodule.Quotient.mk (mk o N ξ R A L)) = mk o (N ∪ h) ξ R A L := by
  obtain ⟨g, hg⟩ := exists_linearMap_slideQuotient_of_regions (h := h) (γ := γ)
    (fun w L hL => hL.of_subset (hNU w) (hξU w)) (fun w X hX => hX.of_subset (hUM w) hξ)
    (fun w => (e w : Directed.RelSkeinModule o (U w) ξ R A →ₗ[R] Directed.RelSkeinModule o N ξ R A))
    he hslide
    hoff hchain htriple hunion
  -- `g` after the map induced by the inclusion is the quotient map
  have hgi : ∀ x, g (inclusion o R A subset_union_left hξ x) =
      (Submodule.Quotient.mk x : Directed.RelSkeinModule o N ξ R A ⧸
        arcSlideIdeal o N h γ ξ R A) := by
    intro x
    induction x using induction_on with
    | mk L hL => rw [inclusion_mk o R A _ hξ hL, hg L hL]
    | zero => rw [map_zero, map_zero, Submodule.Quotient.mk_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy, Submodule.Quotient.mk_add]
    | smul r x hx => rw [map_smul, map_smul, hx, Submodule.Quotient.mk_smul]
  refine ⟨LinearEquiv.ofLinearMap (slideQuotientMap o N h γ R A hξ) g ?_ ?_,
    fun L hL => slideQuotientMap_mk o N h γ R A hξ hL⟩
  · refine hom_ext fun Z hZ => ?_
    obtain ⟨w, X, hX, hZX⟩ := hoff Z hZ
    -- the class of `X` in its region comes from the relative skein module of `N`
    have hid : ∀ x, e w (inclusion o R A (hNU w) (hξU w) x) = x := by
      intro x
      induction x using induction_on with
      | mk L hL => rw [inclusion_mk o R A _ (hξU w) hL, he w L hL]
      | zero => rw [map_zero, map_zero]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | smul r x hx => rw [map_smul, map_smul, hx]
    have hi : inclusion o R A (hNU w) (hξU w) (e w (mk o (U w) ξ R A X)) =
        mk o (U w) ξ R A X := (e w).injective (hid _)
    -- the two inclusions compose to the inclusion of `N` in `N ∪ h`
    have hcomp : ∀ x, inclusion o R A (hUM w) hξ (inclusion o R A (hNU w) (hξU w) x) =
        inclusion o R A subset_union_left hξ x := by
      intro x
      induction x using induction_on with
      | mk L hL =>
        rw [inclusion_mk o R A _ (hξU w) hL,
          inclusion_mk o R A _ hξ (hL.of_subset (hNU w) (hξU w)), inclusion_mk o R A _ hξ hL]
      | zero => rw [map_zero, map_zero, map_zero]
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
      | smul r x hx => rw [map_smul, map_smul, map_smul, hx]
    have hZ' : mk o (N ∪ h) ξ R A Z =
        inclusion o R A subset_union_left hξ (e w (mk o (U w) ξ R A X)) := by
      rw [← hcomp, hi, inclusion_mk o R A _ hξ hX]
      exact mk_eq_mk_of_relIsotopic o (N ∪ h) ξ R A
        (relIsotopic_of_eqvGen hZX hZ (hX.of_subset (hUM w) hξ))
    rw [LinearMap.comp_apply, LinearMap.id_apply, hZ', hgi]
    exact (arcSlideIdeal o N h γ ξ R A).liftQ_apply _ _
  · refine quotient_hom_ext fun L hL => ?_
    rw [LinearMap.comp_apply, LinearMap.id_apply, slideQuotientMap_mk o N h γ R A hξ hL,
      hg L hL]

end Directed.RelSkeinModule

end Skein
