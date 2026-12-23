import Canon.Lemmas.SatakeTheory.CrystalMaps.FieldSums
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.CurveFactors
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.OpenChains

/-!
# Sums of crystals over an open of the curve

Over an affine open of the curve with a coordinate, a crystal on the chains of one step whose
pullback to the Grassmannian is perverse up to a shift is the coproduct of a family of crystals as
soon as it is so on the Grassmannian.  So the decomposition of the value of a functor at a
representation into products with crystals on the curve can be checked there.

## Main results

* `SatakeTheory.LocalHecke.exists_isColimit_openChains`: coproducts of crystals.
* `SatakeTheory.LocalHecke.isIsotypicIn_of_chartedOpen`: isotypic values.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands InfinityCat DerivedGeometry SSet
  Simplicial LanglandsStatement LanglandsTheory LanglandsSpectral HopfAlgebra
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (QCoh exists_sheafClass_eq pullbackClass pullbackClass_pullbackClass
  pullbackClass_sheafClass sheafClass sheafClass_eq_iff)
open SatakeTheory.OpenWindow

noncomputable section

namespace SatakeTheory

/-- Coproducts come from a functor that keeps them and is bijective on the maps between them. -/
theorem exists_isColimit_of_bijective_map {C D : Type*} [Category* C] [Category* D] (T : C ⥤ D)
    {J : Type*} [PreservesColimitsOfShape (Discrete J) T] {M : J → C} [HasCoproduct M] {B : C}
    {φ : ∀ j, T.obj (M j) ⟶ T.obj B} (hφ : Nonempty (IsColimit (Cofan.mk (T.obj B) φ)))
    (hT : ∀ X Y, Nonempty (T.obj X ≅ T.obj B) → Nonempty (T.obj Y ≅ T.obj B) →
      Function.Bijective (T.map : (X ⟶ Y) → _)) :
    ∃ m : ∀ j, M j ⟶ B, Nonempty (IsColimit (Cofan.mk B m)) := by
  obtain ⟨hφ⟩ := hφ
  let e : T.obj (∐ M) ≅ T.obj B := (isColimitCofanMkObjOfIsColimit T M (Sigma.ι M)
    (coproductIsCoproduct M)).coconePointUniqueUpToIso hφ
  obtain ⟨f, hf⟩ := (hT _ B ⟨e⟩ ⟨Iso.refl _⟩).2 e.hom
  obtain ⟨g, hg⟩ := (hT B _ ⟨Iso.refl _⟩ ⟨e⟩).2 e.inv
  let i : ∐ M ≅ B := ⟨f, g, (hT _ _ ⟨e⟩ ⟨e⟩).1 (by simp [hf, hg]),
    (hT _ _ ⟨Iso.refl _⟩ ⟨Iso.refl _⟩).1 (by simp [hf, hg])⟩
  exact ⟨fun j => Sigma.ι M j ≫ f,
    ⟨(coproductIsCoproduct M).ofIsoColimit (Cofan.ext i fun _ => rfl)⟩⟩

namespace LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : IsReductive k H) (𝒜 : HalfFormAtlas X) (F₀ : AdjointForm k H) {V : X.left.Opens}
  {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s) {J : Type u} {b : ℤ}
  {T : J → HoCrystals (chartedOpen V 𝒜 F₀ hH)}

include hV hs in
/-- **Coproducts of crystals on the chains over an open are seen on the Grassmannian over it**, for
a crystal that is perverse there up to a shift. -/
theorem exists_isColimit_openChains {B : HoCrystals (chainsIn hL V)}
    (hB : HasChartBound (chartedOpen V 𝒜 F₀ hH) b
      ((hoPullback (openChains hL hH 𝒜 F₀)).obj B).as.as)
    (hB' : ∀ N, HasChartBound (chartedOpen V 𝒜 F₀ hH) (b - 1) N →
      Subsingleton ((hoPullback (openChains hL hH 𝒜 F₀)).obj B ⟶ hoObj N))
    {φ : ∀ j, T j ⟶ (hoPullback (openChains hL hH 𝒜 F₀)).obj B}
    (hφ : Nonempty (IsColimit (Cofan.mk _ φ))) {M : J → HoCrystals (chainsIn hL V)}
    (e : ∀ j, Nonempty ((hoPullback (openChains hL hH 𝒜 F₀)).obj (M j) ≅ T j)) :
    ∃ m : ∀ j, M j ⟶ B, Nonempty (IsColimit (Cofan.mk B m)) := by
  have := Prestack.hasCoproducts_hoFunctor_qcoh (chainsIn hL V).deRham
  have : PreservesColimitsOfShape (Discrete J) (hoPullback (openChains (V := V) hL hH 𝒜 F₀)) :=
    Prestack.preservesCoproducts_hoFunctor_underlyingPullback _ J
  exact exists_isColimit_of_bijective_map (hoPullback (openChains hL hH 𝒜 F₀))
    (nonempty_isColimit_cofan_of_iso (fun j => (e j).some) hφ.some)
    fun M N ⟨i⟩ ⟨j⟩ => bijective_hoPullback_openChains_of_mem hL hH 𝒜 F₀ hV hs (M := M.as.as)
      (N := N.as.as) (𝒩 := {N | HasChartBound (chartedOpen V 𝒜 F₀ hH) b N})
      (fun J N N' hN ⟨c, ⟨hc⟩⟩ => hasChartBound_of_isColimit hN hc)
      (fun N N' hN hN' => HasChartBound.of_isSuspension hN hN')
      (fun N hN N' hN' =>
        have := hB' N' ((hasChartBound_iff_of_isSuspension hN').1 ((sub_add_cancel b 1).symm ▸ hN))
        ⟨fun f g => (cancel_epi i.inv).1 (Subsingleton.elim _ _)⟩)
      (hB.of_retract ⟨j.hom, j.inv, j.hom_inv_id⟩)

variable [InnerFibration (automorphicFamily.proj k H X)] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {F G : OneLabelFunctor (FDComod.{u, u} k A) (twistedIndex k H X)} {W : FDComod.{u, u} k A}

include hV hs in
/-- **Values are isotypic when they are so on the Grassmannian** over the open. -/
theorem isIsotypicIn_of_chartedOpen
    (hW : HasChartBound (chartedOpen V 𝒜 F₀ hH) b ((hoPullback (openChains hL hH 𝒜 F₀)).obj
      ((crystalsIn hL V).obj (F.toFiber.obj W))).as.as)
    (hW' : ∀ N, HasChartBound (chartedOpen V 𝒜 F₀ hH) (b - 1) N → Subsingleton
      ((hoPullback (openChains hL hH 𝒜 F₀)).obj ((crystalsIn hL V).obj (F.toFiber.obj W)) ⟶
        hoObj N))
    {φ : ∀ j, T j ⟶
      (hoPullback (openChains hL hH 𝒜 F₀)).obj ((crystalsIn hL V).obj (F.toFiber.obj W))}
    (hφ : Nonempty (IsColimit (Cofan.mk _ φ)))
    (hT : ∀ j, ∃ (E : (QCoh (CrystalPoint.schemePrestack (openOver V)).deRham : SSet.{u + 1}) _⦋0⦌)
      (W' : FDComod.{u, u} k A), Simple W' ∧ Prestack.IsConnectiveSheaf _ E ∧
        sheafClass (T j).as.as =
          pullbackClass (deRhamMap (openChains hL hH 𝒜 F₀) ≫ curveIn hL V) (sheafClass E) *
            pullbackClass (deRhamMap (openChains hL hH 𝒜 F₀))
              (classIn hL V (G.toFiber.obj W'))) : IsIsotypicIn hL F G V W := by
  choose E W' hW'' hE hE' using hT
  choose M hM using fun j => exists_sheafClass_eq
    (pullbackClass (curveIn hL V) (sheafClass (E j)) * classIn hL V (G.toFiber.obj (W' j)))
  have e (j) : Nonempty ((hoPullback (openChains hL hH 𝒜 F₀)).obj (hoObj (M j)) ≅ T j) := by
    refine sheafClass_eq_iff.1 ((((pullbackClass_sheafClass _ _).symm.trans
      (congrArg _ (hM j))).trans ?_).trans (hE' j).symm)
    rw [map_mul, pullbackClass_pullbackClass]
  obtain ⟨m, hm⟩ := exists_isColimit_openChains hL hH 𝒜 F₀ hV hs hW hW' hφ e
  exact ⟨J, E, W', fun j => hoObj (M j), m, hm, fun j => ⟨hW'' j, hE j, hM j⟩⟩

end LocalHecke

end SatakeTheory

end
