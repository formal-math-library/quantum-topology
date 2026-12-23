import Canon.Lemmas.CategoryTheory.NaturalUniversalArrows
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.ExteriorColours
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SheafKernels
import Canon.Lemmas.MainEquivalence.MovingDivisors.ForgottenRoots
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.RootedPairs

/-!
# Kernels that do not see the root of the first point

Let `K` be a kernel on pairs of points of which the first one has a square root of a line. If its
products with some sheaves come from the pairs without this root, the functor with kernel `K` is
given on these sheaves by direct images from such pairs.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_iso_comp_leftAdjoint`: universal arrows through a
  fully faithful functor.
* `SatakeTheory.MainEquivalence.exists_lift_of_hasKernel`: the sheaves on pairs without the root.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory LanglandsSpectral LanglandsStatement
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

/-- **Universal arrows through a fully faithful functor** `G`: if `b` is `b'` followed by `G`, a
left adjoint of `b'` gives the targets of universal arrows to `b` from values of `G`. -/
theorem nonempty_iso_comp_leftAdjoint {J C D E : Type*} [Category* J] [Category* C]
    [Category* D] [Category* E] {G : C ⥤ D}
    (hG : ∀ a b, Function.Bijective (G.map : (a ⟶ b) → _)) {b : E ⥤ D} {b' : E ⥤ C}
    (e : b' ⋙ G ≅ b) {N : J ⥤ C} {H : J ⥤ D} (i : N ⋙ G ≅ H) {Φ : J ⥤ E} {η : H ⟶ Φ ⋙ b}
    (hη : ∀ j, b.IsUniversalArrowTo (η.app j)) {R : C ⥤ E} (adj : R ⊣ b') :
    Nonempty (Φ ≅ N ⋙ R) := by
  let ζ : N ⋙ G ⟶ (N ⋙ R) ⋙ b :=
    Functor.whiskerRight (Functor.whiskerLeft N adj.unit) G ≫ Functor.whiskerLeft (N ⋙ R) e.hom
  obtain ⟨j, -⟩ := Functor.IsUniversalArrowTo.exists_natIso i.symm hη (η' := ζ) fun x =>
    (Functor.IsUniversalArrowTo.comp_iso_iff e (G.map (adj.unit.app (N.obj x)))).2 fun W => by
      have h : (fun φ : R.obj (N.obj x) ⟶ W => G.map (adj.unit.app (N.obj x)) ≫
          (b' ⋙ G).map φ) = G.map ∘ fun φ => adj.unit.app (N.obj x) ≫ b'.map φ :=
        funext fun φ => (G.map_comp _ _).symm
      exact h ▸ (hG _ _).comp (adj.isUniversalArrowTo_unit (N.obj x) W)
  exact ⟨j⟩

variable {k : Type u} [Field k] [CharZero k] {Y B T₂ : ClassicalPrestack k} {L : StackLine Y}
  {τ : Y.toBasedCategory ⥤ᵇ B.toBasedCategory} {τ₂ : T₂.toBasedCategory ⥤ᵇ B.toBasedCategory}

/-- **Kernels that do not see the root of the first point**: a functor with such a kernel is given
by direct images of sheaves on pairs without this root. -/
theorem exists_lift_of_hasKernel
    {K : sheafColours (fiberProduct ((squareRootGerbeProj L).comp τ) τ₂).deRham}
    {Φ : sheafColours (squareRootGerbe L).deRham ⥤ sheafColours T₂.deRham}
    (hΦ : HasKernel (deRhamMap (fiberProductFst _ _)) (deRhamMap (fiberProductSnd _ _)) K Φ)
    (hft : ∀ a : (fiberProduct τ τ₂).obj, IsReduced ((fiberProduct τ τ₂).p.obj a) →
      ∃ x : (fiberProduct τ τ₂).obj, Algebra.FiniteType k ((fiberProduct τ τ₂).p.obj x) ∧
        Nonempty (x ⟶ a))
    {A : ObjectProperty (sheafColours (squareRootGerbe L).deRham)}
    (hA : ∀ F, A F → ∃ N, Nonempty ((colourPullback (deRhamMap (fiberProductFst _ _)) ⋙
      tensorRight K).obj F ≅
        (colourPullback (deRhamMap (mapFirst (squareRootGerbeProj L) τ τ₂))).obj N)) :
    ∃ N : A.FullSubcategory ⥤ sheafColours (fiberProduct τ τ₂).deRham,
      Nonempty (N ⋙ colourPullback (deRhamMap (mapFirst (squareRootGerbeProj L) τ τ₂)) ≅
        A.ι ⋙ colourPullback (deRhamMap (fiberProductFst _ _)) ⋙ tensorRight K) ∧
      ∀ {R}, (R ⊣ colourPullback (deRhamMap (fiberProductSnd τ τ₂))) →
        Nonempty (A.ι ⋙ Φ ≅ N ⋙ R) := by
  have hG := bijective_map_mapFirst (L := L) hft
  let G := colourPullback (deRhamMap (mapFirst (squareRootGerbeProj L) τ τ₂))
  have : G.Full := ⟨fun f => (hG _ _).2 f⟩
  have : G.Faithful := ⟨fun {_ _} _ _ h => (hG _ _).1 h⟩
  let H := A.ι ⋙ colourPullback (deRhamMap (fiberProductFst _ _)) ⋙ tensorRight K
  have hH (F) : G.essImage (H.obj F) := by
    obtain ⟨N, ⟨i⟩⟩ := hA F.obj F.property
    exact ⟨N, ⟨i.symm⟩⟩
  let i : Functor.essImage.liftFunctor H G hH ⋙ G ≅ H := Functor.essImage.liftFunctorCompIso H G hH
  obtain ⟨η, hη⟩ := hΦ
  have w := (LanglandsTheory.deRhamMap_comp_eq _ _).trans
    (congrArg deRhamMap (mapFirst_comp_fiberProductSnd (squareRootGerbeProj L) τ τ₂))
  exact ⟨_, ⟨i⟩, fun adj => nonempty_iso_comp_leftAdjoint (Φ := A.ι ⋙ Φ) hG
    (colourPullbackIso w) i (η := Functor.whiskerLeft A.ι η) (fun F => hη F.obj) adj⟩

end SatakeTheory.MainEquivalence

end
