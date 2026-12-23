import Canon.Lemmas.MainEquivalence.CasselmanShalika.ImmersedLoops
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ReachedSupport
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ZeroOver
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.SupportCovers

/-!
# Crystals on immersed families of loops

Let the lattices of a family of loops form an immersed subscheme of a lattice ambient.  A crystal on
the ambient that vanishes off this subscheme is the trace of one on the affine Grassmannian that
vanishes off the bundles of the family, and both have the same restriction to the family.

## Main results

* `SatakeTheory.OneLabel.exists_crystal_of_immersed`
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement Opposite
open DerivedGeometry.ClassicalPrestack (ofFunctor ofFunctorMap restrictPointsι restrictPointsLift)
open DerivedGeometry.ClosedSupport (pointRange pointRange_subset)
open LanglandsTheory.CrystalPoint (schemePrestack)
open LanglandsTheory.Kashiwara (avoiding mem_avoiding_iff)

namespace SatakeTheory.OneLabel

/-- Natural points agree if their values do. -/
theorem NaturalPoint.ext_app {k : Type u} [Field k] {A : ClassicalPrestack k}
    {Y : Over (Spec (.of k))} {y y' : NaturalPoint A Y} (h : ∀ x, y.app x = y'.app x) : y = y' := by
  cases y
  cases y'
  congr
  exact funext h

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H} {N : ℕ}
  {A : CommAlgCat.{u} k} {U : LoopGroup k H A} (h : HasLevel ρ N U)

/-- The lattices of the bundles of a family of loops. -/
theorem exists_comp_framedLinePoint : ∃ F : (ofFunctor (coyoneda.obj (op A))).toBasedCategory ⥤ᵇ
    (framedLines ρ N).toBasedCategory,
      F.comp (restrictPointsι (framedChains k H 1) (lineLevel ρ N) lineLevel_of_hom) =
        (LoopFamily.ofLoop U).point ∧
      F.comp (framedLinePoint ρ N).functor = ofFunctorMap (coyonedaEquiv.symm (loopPointOver h) :
        coyoneda.obj (op A) ⟶ (Scheme.schemePoints (.of k)).obj (ρ.latticeAmbient N k)) := by
  let F : (ofFunctor (coyoneda.obj (op A))).toBasedCategory ⥤ᵇ (framedLines ρ N).toBasedCategory :=
    restrictPointsLift (LoopFamily.ofLoop U).point fun z => h.push z.2
  have hf {R S : CommAlgCat.{u} k} (φ : A ⟶ R) (ψ : A ⟶ S) (f : R ⟶ S) (e : φ ≫ f = ψ) :
      (algSpec (.of k)).map f.op ≫ (algSpec (.of k)).map φ.op ≫ loopPointOver h =
        (algSpec (.of k)).map ψ.op ≫ loopPointOver h := by
    rw [← e, op_comp, Functor.map_comp, Category.assoc]
  let y : NaturalPoint (ofFunctor (coyoneda.obj (op A))) (ρ.latticeAmbient N k) :=
    ⟨fun z => (framedLinePoint ρ N).app (F.obj z), fun f => (framedLinePoint ρ N).map_app (F.map f)⟩
  let y' : NaturalPoint (ofFunctor (coyoneda.obj (op A))) (ρ.latticeAmbient N k) :=
    ⟨fun z => (algSpec (.of k)).map z.2.op ≫ loopPointOver h, fun f => hf _ _ _ f.2⟩
  have hy : y = y' := NaturalPoint.ext_app fun z => (map_loopPointOver h z.2).symm
  exact ⟨F, rfl, congrArg NaturalPoint.functor hy⟩

variable [hi : IsImmersion (windowPoint h)]

/-- The lattices of the bundles that avoid an immersed family avoid its lattices. -/
theorem framedLinePoint_mem_avoiding {x : (framedLines ρ N).obj}
    (hx : x.obj ∈ avoiding (framedChains k H 1)
      {P | ∃ z, Nonempty ((LoopFamily.ofLoop U).point.obj z ⟶ P)}) :
    (framedLinePoint ρ N).functor.obj x ∈ avoiding _
      {a | pointRange a ⊆ Set.range (loopPointOver h).left} := by
  refine (mem_avoiding_iff fun f h => (pointRange_subset f).trans h).2 fun b g hb hn hr => ?_
  let P : FramedChain k H 1 := x.obj
  let φ : P.base ⟶ b.1 := g.1
  have hP : HasLevel ρ N (P.loop 0) := x.property
  have hQ := hP.push φ
  have hg : loopPointOver hQ = b.2 := (map_loopPointOver hP φ).symm.trans g.2
  have hi' : IsImmersion (loopPointOver h).left := hi
  have hP' : IsReduced ((algSpec (.of k)).obj (op b.1)).left :=
    have : _root_.IsReduced b.1 := hb
    inferInstanceAs (IsReduced (Spec (.of b.1)))
  have hr' : Set.range (loopPointOver hQ).left ⊆ Set.range (loopPointOver h).left :=
    (congrArg (fun z : (algSpec (.of k)).obj (op b.1) ⟶ _ => Set.range z.left ⊆ _) hg).mpr hr
  obtain ⟨t, ht⟩ := exists_lift_over_of_range_subset (loopPointOver h) (loopPointOver hQ) hr'
  obtain ⟨ψ, rfl⟩ := (algSpec.fullyFaithful (R := .of k)).map_surjective t
  obtain ⟨c, hc⟩ := (loopPointOver_eq_iff _ _).1 ((map_loopPointOver h ψ.unop).symm.trans ht)
  exact hx (P.push φ) (P.toPush φ) hn (nonempty_hom_ofLoop_iff.2 ⟨ψ.unop, c⁻¹,
    (map_inv _ c).trans (eq_inv_mul_of_mul_eq (mul_inv_eq_of_eq_mul hc.symm))⟩)

variable [CharZero k]

/-- **Crystals on an immersed family of loops.** -/
theorem exists_crystal_of_immersed {K : Crystals (schemePrestack (ρ.latticeAmbient N k))}
    (hK : ZeroOver (avoiding _ {a | pointRange a ⊆ Set.range (loopPointOver h).left}) K) :
    ∃ W : Crystals (framedChains k H 1),
      ZeroOver {x | (framedToLoops k H 1).obj x ∈ avoiding _ {Q | ofLevel
        (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) ρ N 0 1 Q}} W ∧
      Nonempty ((crystalPullback (restrictPointsι (framedChains k H 1) (lineLevel ρ N)
        lineLevel_of_hom)).obj W ≅ (crystalPullback (framedLinePoint ρ N).functor).obj K) ∧
      Nonempty ((crystalPullback (LoopFamily.ofLoop U).point).obj W ≅
        (crystalPullback (ofFunctorMap (coyonedaEquiv.symm (loopPointOver h) :
          coyoneda.obj (op A) ⟶ (Scheme.schemePoints (.of k)).obj (ρ.latticeAmbient N k)))).obj K) ∧
      ZeroOver (avoiding _ {P | ∃ z, Nonempty ((LoopFamily.ofLoop U).point.obj z ⟶ P)}) W := by
  obtain ⟨W, hW, ⟨j⟩⟩ := (isLocusCover_lines (ρ := ρ) (N := N)).exists_crystalPullback_iso
    ((crystalPullback (framedLinePoint ρ N).functor).obj K)
  obtain ⟨F, h₁, h₂⟩ := exists_comp_framedLinePoint h
  let V : Set (framedChains k H 1).obj :=
    avoiding _ {P | ∃ z, Nonempty ((LoopFamily.ofLoop U).point.obj z ⟶ P)}
  let G := restrictPointsι (framedChains k H 1) (lineLevel ρ N) lineLevel_of_hom
  have hV : ZeroOver (G.obj ⁻¹' V) ((crystalPullback G).obj W) := (zeroOver_crystalPullback
    (fun x hx => framedLinePoint_mem_avoiding h hx) hK).of_iso j.symm
  refine ⟨W, hW, ⟨j⟩, ?_, MainEquivalence.zeroOver_of_cutOut ((cutOut_ofLevel (BasedFunctor.id
    (loopPrestack k H (Fin 2)).toBasedCategory) ρ N 0 1).preimage (framedToLoops k H 1))
    (fun f => mem_avoiding_of_hom f) (fun y hy => (MainEquivalence.zeroOver_pullback_iff
      (G := G) (O := V)).1 hV y ⟨hy.1, ⟨_, lineLevel_iff.2 hy.2⟩, rfl⟩) fun y hy => hW y hy.2⟩
  rw [← h₁, ← h₂, crystalPullback_comp, crystalPullback_comp]
  exact ⟨(crystalPullback F).mapIso j⟩

end SatakeTheory.OneLabel

end
