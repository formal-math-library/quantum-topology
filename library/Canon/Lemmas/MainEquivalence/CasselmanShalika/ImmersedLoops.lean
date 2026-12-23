import Canon.Lemmas.MainEquivalence.CasselmanShalika.LoopFamily
import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitLoopCharts
import Canon.Lemmas.MainEquivalence.LocallyClosed.ClosedLoci
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedPairs

/-!
# Immersed families of loops

Let the lattices of a family of loops, translated by a loop over the ground field, form an immersed
subscheme of a lattice ambient.  Then the map of the family to the affine Grassmannian is bijective
on maps, and its values are a locally closed part: they are the points of one cut-out locus that
avoid a second one.

## Main definitions and results

* `SatakeTheory.OneLabel.groundTranslation`: translation of the affine Grassmannian by a loop.
* `SatakeTheory.OneLabel.bijective_map_ofLoop`, `SatakeTheory.OneLabel.exists_cutOut_of_isImmersion`:
  the two statements.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement HopfAlgebra Opposite
open DerivedGeometry.ClassicalPrestack (prodLift toFinal)
open DerivedGeometry.ClosedSupport (pointRange pointRange_subset)
open LanglandsTheory.Kashiwara (CutOut avoiding cutOut_pointRange)

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Translation of the affine Grassmannian by a loop over the ground field. -/
def groundTranslation (y : LoopGroup k H (CommAlgCat.of k k)) :
    (framedChains k H 1).toBasedCategory ⥤ᵇ (framedChains k H 1).toBasedCategory :=
  (prodLift (toFinal _) (BasedFunctor.id _)).comp ((LoopFamily.ofGround y).translate 1)

theorem groundTranslation_obj (y : LoopGroup k H (CommAlgCat.of k k)) (P : FramedChain k H 1) :
    (groundTranslation y).obj P = (⟨P.base, fun i => constantLoop k H P.base y * P.loop i⟩ :
      FramedChain k H 1) := by
  refine congrArg (FramedChain.mk P.base) (funext fun i => congrArg₂ (· * ·)
    (DiscChange.loops_ofUnit_one _ _) ?_)
  change (DiscChange.ofUnit (𝟙 P.base) 1).loops H (P.loop i) = _
  rw [DiscChange.ofUnit_id_one, DiscChange.loops_id]

variable {ρ : MatrixRealisation k H} {N : ℕ}

/-- **Bundles with lattices in a closed part** are cut out. -/
theorem cutOut_framedLinePoint {T : Set (ρ.latticeAmbient N k).left} (hT : IsClosed T) :
    CutOut (framedLines ρ N) {P | pointRange ((framedLinePoint ρ N).functor.obj P) ⊆ T}
      {P | pointRange ((framedLinePoint ρ N).functor.obj P) ⊆ Tᶜ} := by
  have h := (cutOut_pointRange (ρ.latticeAmbient N k).hom hT.isOpen_compl).preimage
    (framedLinePoint ρ N).functor
  rwa [compl_compl] at h

variable {A : CommAlgCat.{u} k} {U : LoopGroup k H A} {y : LoopGroup k H (CommAlgCat.of k k)}
  (h : HasLevel ρ N (constantLoop k H A y * U))

/-- The values of a translated family up to arcs are the loops with their lattices. -/
theorem map_loopPointOver_eq_iff {R : CommAlgCat.{u} k} {φ : A ⟶ R} {g : LoopGroup k H R} :
    (∃ hg : HasLevel ρ N (constantLoop k H R y * g),
      (algSpec (.of k)).map φ.op ≫ loopPointOver h = loopPointOver hg) ↔
        g⁻¹ * (DiscChange.ofUnit φ 1).loops H U ∈ (ArcGroup.toLoopGroup k H R).range := by
  have e : (DiscChange.ofUnit φ 1).loops H (constantLoop k H A y * U) =
      constantLoop k H R y * (DiscChange.ofUnit φ 1).loops H U := (map_mul _ _ _).trans
    (congrArg (· * _) ((DiscChange.loops_ofUnit_one _ _).trans (map_constantLoop k H φ y)))
  constructor
  · rintro ⟨hg, hc⟩
    rw [map_loopPointOver, loopPointOver_eq_iff, e] at hc
    obtain ⟨c, hc⟩ := hc
    refine ⟨c⁻¹, ?_⟩
    rw [mul_assoc, mul_right_inj] at hc
    rw [← hc, map_inv]
    group
  · rintro ⟨c, hc⟩
    have e' : (DiscChange.ofUnit φ 1).loops H (constantLoop k H A y * U) *
        ArcGroup.toLoopGroup k H R c⁻¹ = constantLoop k H R y * g := by
      rw [e, map_inv, hc]
      group
    exact ⟨e' ▸ (h.push φ).mul_toLoopGroup c⁻¹, (map_loopPointOver _ _).trans
      ((loopPointOver_eq_iff _ _).2 ⟨c⁻¹, e'⟩)⟩

/-- The points under the values of a family of loops. -/
theorem nonempty_hom_ofLoop_iff {P : FramedChain k H 1} :
    (∃ z, Nonempty ((LoopFamily.ofLoop U).point.obj z ⟶ P)) ↔ ∃ φ : A ⟶ P.base,
      (P.loop 0)⁻¹ * (DiscChange.ofUnit φ 1).loops H U ∈
        (ArcGroup.toLoopGroup k H P.base).range := by
  have key {R : CommAlgCat.{u} k} (ψ : A ⟶ R) (f : R ⟶ P.base) :
      (DiscChange.ofUnit (ψ ≫ f) 1).loops H U =
        (DiscChange.ofUnit f 1).loops H ((DiscChange.ofUnit ψ 1).loops H U) := by
    rw [DiscChange.ofUnit_comp_one]
    rfl
  refine ⟨fun ⟨z, ⟨f⟩⟩ => ⟨z.2 ≫ FramedChain.Hom.base f, ?_⟩, fun ⟨φ, h⟩ => ⟨⟨P.base, φ⟩,
    ⟨(⟨𝟙 P.base, Fin.forall_fin_one.2 ?_⟩ : FramedChain.Hom
      ⟨P.base, fun _ => (DiscChange.ofUnit φ 1).loops H U⟩ P)⟩⟩⟩
  · exact (key z.2 _).symm ▸ FramedChain.Hom.isArc f 0
  · rwa [← key, Category.comp_id]

/-- The map to the affine Grassmannian of an immersed family of loops is bijective on maps. -/
theorem bijective_map_ofLoop [Mono (windowPoint h)]
    (z z' : (ClassicalPrestack.ofFunctor (coyoneda.obj (op A))).obj) :
    Function.Bijective ((LoopFamily.ofLoop U).point.map : (z ⟶ z') → _) := by
  refine ⟨fun f g e => Subtype.ext (congrArg FramedChain.Hom.base e), fun g => ?_⟩
  have key {R S : CommAlgCat.{u} k} (ψ : A ⟶ R) (χ : A ⟶ S) (f : R ⟶ S)
      (hf : ((DiscChange.ofUnit χ 1).loops H U)⁻¹ * (DiscChange.ofUnit f 1).loops H
        ((DiscChange.ofUnit ψ 1).loops H U) ∈ (ArcGroup.toLoopGroup k H S).range) : ψ ≫ f = χ := by
    refine CommAlgCat.hom_ext (MainEquivalence.eq_of_inv_mul_mem h ?_).symm
    rw [← DiscChange.loops_ofUnit_one, ← DiscChange.loops_ofUnit_one, DiscChange.ofUnit_comp_one]
    exact hf
  exact ⟨⟨FramedChain.Hom.base g, key z.2 z'.2 _ (FramedChain.Hom.isArc g 0)⟩,
    FramedChain.Hom.ext rfl⟩

/-- **The bundles of an immersed family of loops** are a locally closed part of the affine
Grassmannian. -/
theorem exists_cutOut_of_isImmersion [IsImmersion (windowPoint h)] :
    ∃ S O S' O', CutOut (framedChains k H 1) S O ∧ CutOut (framedChains k H 1) S' O' ∧
      ∀ P, IsReduced ((framedChains k H 1).p.obj P) →
        (P ∈ S ∩ O' ↔ ∃ z, Nonempty ((LoopFamily.ofLoop U).point.obj z ⟶ P)) := by
  let s := Set.range (windowPoint h)
  let q := (framedLinePoint ρ N).functor
  let J (T : Set (ρ.latticeAmbient N k).left) : Set (framedChains k H 1).obj :=
    (lineLevel ρ N).ι.obj '' {P | pointRange (q.obj P) ⊆ T}
  have e : {P | ofLevel (framedToLoops k H 1) ρ N 0 1 P} = {P | lineLevel ρ N P} :=
    Set.ext fun _ => lineLevel_iff.symm
  have hJ {T} (hT : IsClosed T) : CutOut (framedChains k H 1) (J T) (avoiding _ (J T)) :=
    (e ▸ cutOut_ofLevel (framedToLoops k H 1) ρ N 0 1 :).image (cutOut_framedLinePoint hT)
      fun f h => (pointRange_subset (q.map f)).trans h
  have hs : IsClosed (coborder s)ᶜ :=
    (windowPoint h).isLocallyClosed_range.isOpen_coborder.isClosed_compl
  refine ⟨_, _, _, _, (hJ (isClosed_closure (s := s))).preimage (groundTranslation y),
    (hJ hs).preimage (groundTranslation y), fun (P : FramedChain k H 1) hP => ?_⟩
  change (groundTranslation y).obj P ∈ J _ ∧ (groundTranslation y).obj P ∈ avoiding _ (J _) ↔ _
  rw [groundTranslation_obj, nonempty_hom_ofLoop_iff]
  constructor
  · rintro ⟨⟨Q, hr, hQ⟩, hav⟩
    obtain ⟨_, hQ'⟩ := Q
    obtain rfl := hQ
    let Q : (framedLines ρ N).obj := ⟨_, hQ'⟩
    have hr' : pointRange (q.obj Q) ⊆ (coborder s)ᶜᶜ :=
      ((cutOut_framedLinePoint hs).mem_open_iff (a := Q) hP).2 fun c f _ hc hcD =>
        hav c.obj f.hom hc ⟨c, hcD, rfl⟩
    have hi : IsImmersion (loopPointOver h).left := inferInstanceAs (IsImmersion (windowPoint h))
    have : _root_.IsReduced P.base := hP
    have hP' : IsReduced ((algSpec (.of k)).obj (op P.base)).left :=
      inferInstanceAs (IsReduced (Spec (.of P.base)))
    obtain ⟨t, ht⟩ := exists_lift_over_of_range_subset (loopPointOver h) (loopPointOver hQ')
      fun x hx => (closure_inter_coborder (s := s)).le ⟨hr hx, not_not.1 (hr' hx)⟩
    obtain ⟨φ, rfl⟩ := (algSpec.fullyFaithful (R := .of k)).map_surjective t
    exact ⟨φ.unop, (map_loopPointOver_eq_iff h).1 ⟨hQ', ht⟩⟩
  · rintro ⟨φ, hφ⟩
    obtain ⟨hQ, e⟩ := (map_loopPointOver_eq_iff h).2 hφ
    let Q : (framedLines ρ N).obj :=
      ⟨(⟨P.base, fun i => constantLoop k H P.base y * P.loop i⟩ : FramedChain k H 1), hQ⟩
    have hr : pointRange (q.obj Q) ⊆ s := by
      rintro _ ⟨x, rfl⟩
      exact ⟨((algSpec (.of k)).map φ.op).left x, congr($(congrArg Over.Hom.left e) x)⟩
    refine ⟨⟨Q, hr.trans subset_closure, rfl⟩, ?_⟩
    rintro _ f hb ⟨c, hc, rfl⟩
    have : Nontrivial (FramedChain.base c.obj) := hb
    obtain ⟨x⟩ : Nonempty (Spec (.of (FramedChain.base c.obj))) :=
      inferInstanceAs (Nonempty (PrimeSpectrum (FramedChain.base c.obj)))
    have hx : (loopPointOver c.property).left x ∈ pointRange (q.obj c) := ⟨x, rfl⟩
    exact hc hx (subset_coborder (hr (pointRange_subset
      (q.map ((lineLevel ρ N).homMk f : Q ⟶ c)) hx)))

end SatakeTheory.OneLabel
