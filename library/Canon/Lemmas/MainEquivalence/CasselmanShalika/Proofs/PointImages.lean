import Canon.Lemmas.LanglandsTheory.Tori.PointId
import Canon.Lemmas.MainEquivalence.CasselmanShalika.GroundPairs
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.WhittakerCrystals
import Canon.Lemmas.MainEquivalence.LocallyClosed.Proofs.ProductCrystals
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.IdleLoops

/-!
# Direct images to a point

The class of a loop over the ground field is a cut-out locus of the affine Grassmannian.  The direct
image to a point of a crystal that vanishes off this locus is its value at the loop.

## Main results

* `CategoryTheory.Functor.IsUniversalArrowTo.isIso_map_comp`: universal arrows for a functor with a
  retraction.
* `SatakeTheory.MainEquivalence.cutOut_ofGround`: the class of a loop.
* `SatakeTheory.MainEquivalence.nonempty_iso_loopValue`: direct images.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry HopfAlgebra SatakeTheory.OneLabel
  LanglandsStatement LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (deRhamMap toFinal)
open InfinityCat.Operators (isEquivalence_underlyingToColours underlyingToColoursIso)
open LanglandsTheory.Kashiwara (CutOut avoiding)

/-- **Universal arrows and retractions**: a universal arrow for a functor with a retraction that is
bijective on the maps out of its source. -/
theorem CategoryTheory.Functor.IsUniversalArrowTo.isIso_map_comp {C D : Type*} [Category* C]
    [Category* D] {G : D ⥤ C} {F : C ⥤ D} (e : G ⋙ F ≅ 𝟭 D) {M : C} {N : D} {η : M ⟶ G.obj N}
    (hη : G.IsUniversalArrowTo η) (h : ∀ W, Function.Bijective (F.map : (M ⟶ G.obj W) → _)) :
    IsIso (F.map η ≫ e.hom.app N) := by
  refine isIso_of_coyoneda_map_bijective _ fun W => ?_
  have h' : (fun φ : N ⟶ W => (F.map η ≫ e.hom.app N) ≫ φ) =
      (e.app W).homToEquiv ∘ F.map ∘ fun φ => η ≫ G.map φ := funext fun φ => by
    have := e.hom.naturality φ
    dsimp at this
    simp [this]
  exact h' ▸ (Equiv.bijective _).comp ((h W).comp (hη W))

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [Field k] [CharZero k] {E X : ClassicalPrestack k}
  {Φ : E.toBasedCategory ⥤ᵇ X.toBasedCategory} {S O : Set X.obj}

/-- **Maps out of a sheaf that vanishes off a cut-out locus** are seen on a cover of the locus. -/
theorem _root_.SatakeTheory.CoversLocus.bijective_colourPullback_map (hΦ : CoversLocus Φ S)
    (hff : ∀ a b : E.obj, IsReduced (E.p.obj b) → Function.Bijective (Φ.map : (a ⟶ b) → _))
    (h : CutOut X S O) {M : sheafColours X.deRham} (hM : zeroColours O M)
    (N : sheafColours X.deRham) :
    Function.Bijective ((colourPullback (deRhamMap Φ)).map : (M ⟶ N) → _) := by
  have : (toSheafColours X.deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor X.deRham)
  have : (toSheafColours E.deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor E.deRham)
  obtain ⟨M', hM', ⟨e⟩⟩ := hM
  exact bijective_map_of_square (F := toSheafColours X.deRham) (F' := toSheafColours E.deRham)
    (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback (deRhamMap Φ)))
    (hΦ.bijective_hoPullback_map hff h (mem_zeroCrystals_iff.2 hM')) e.symm
    ((toSheafColours X.deRham).objObjPreimageIso N).symm

end

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The points of the affine Grassmannian with the class of a loop over the ground field. -/
theorem nonempty_ofGround_hom_iff (g : LoopGroup k H k) {Q : FramedChain k H 1} :
    (∃ R, Nonempty ((LoopFamily.ofGround g).point.obj R ⟶ (Q : (framedChains k H 1).obj))) ↔
      (Q.loop 0)⁻¹ * constantLoop k H Q.base g ∈ (ArcGroup.toLoopGroup k H Q.base).range := by
  have e (R : CommAlgCat.{u} k) : (LoopFamily.ofGround g).loop R = constantLoop k H R g :=
    DiscChange.loops_ofUnit_one _ _
  have e' (h : LoopGroup k H Q.base) : (DiscChange.ofUnit (𝟙 Q.base) 1).loops H h = h := by
    rw [DiscChange.ofUnit_id_one, DiscChange.loops_id]
  constructor
  · rintro ⟨R, ⟨f⟩⟩
    have h := FramedChain.Hom.isArc f 0
    have h' := (LoopFamily.ofGround g).loops_loop (Z := ClassicalPrestack.base k)
      (FramedChain.Hom.base f)
    exact (congrArg (_ * ·) (h'.trans (e _)) ▸ h :)
  · refine fun h => ⟨Q.base, ⟨(⟨𝟙 Q.base, fun i => ?_⟩ :
      FramedChain.Hom ((LoopFamily.ofGround g).point.obj Q.base) Q)⟩⟩
    obtain rfl := Subsingleton.elim i 0
    exact (congrArg (_ * · ∈ _) ((e' _).trans (e Q.base))).mpr h

/-- **The class of a loop over the ground field is cut out.** -/
theorem cutOut_ofGround (ρ : MatrixRealisation k H) (g : LoopGroup k H k) :
    CutOut (framedChains k H 1) {Q | ∃ R, Nonempty ((LoopFamily.ofGround g).point.obj R ⟶ Q)}
      (avoiding _ {Q | ∃ R, Nonempty ((LoopFamily.ofGround g).point.obj R ⟶ Q)}) := by
  have h : {Q | ofLevel ((groundPair g 0).comp (lastPair k H)) ρ 0 0 1 Q} =
      {Q | ∃ R, Nonempty ((LoopFamily.ofGround g).point.obj R ⟶ Q)} := Set.ext fun Q => by
    refine hasLevel_zero_iff.trans (Iff.trans ?_ (nonempty_ofGround_hom_iff g).symm)
    have e : (LoopFamily.ofGround g).loop (FramedChain.base Q) =
        constantLoop k H (FramedChain.base Q) g := DiscChange.loops_ofUnit_one _ _
    exact iff_of_eq (congrArg (fun x => (FramedChain.loop Q 0)⁻¹ * x ∈
      (ArcGroup.toLoopGroup k H (FramedChain.base Q)).range) e)
  exact h ▸ cutOut_ofLevel _ ρ 0 0 1

variable [CharZero k]

/-- **The direct image to a point** of a sheaf that vanishes off the class of a loop is its value at
this loop. -/
theorem nonempty_iso_loopValue (ρ : MatrixRealisation k H) {g : LoopGroup k H k}
    {M : sheafColours (framedChains k H 1).deRham} (hM : zeroColours (avoiding _
      {Q | ∃ R, Nonempty ((LoopFamily.ofGround g).point.obj R ⟶ Q)}) M)
    {N : sheafColours (ClassicalPrestack.base k).deRham}
    {η : M ⟶ (colourPullback (deRhamMap (toFinal _))).obj N}
    (hη : (colourPullback (deRhamMap (toFinal _))).IsUniversalArrowTo η) :
    Nonempty (N ≅ loopValue M g) := by
  obtain ⟨e, -, -⟩ := exists_colourPullback_id
    (φ := deRhamMap (LoopFamily.ofGround g).point) (ψ := deRhamMap (toFinal (framedChains k H 1)))
    (LanglandsTheory.hom_deRham_base_ext _ _)
  have := hη.isIso_map_comp e fun W => CoversLocus.bijective_colourPullback_map
    (coversLocus_of_forall fun _ _ => Iff.rfl) (fun R R' _ => ⟨fun f f' h =>
      congrArg FramedChain.Hom.base h, fun f => ⟨FramedChain.Hom.base f, rfl⟩⟩)
    (cutOut_ofGround ρ g) hM _
  exact ⟨(@asIso _ _ _ _ _ this).symm⟩

end SatakeTheory.MainEquivalence

end
