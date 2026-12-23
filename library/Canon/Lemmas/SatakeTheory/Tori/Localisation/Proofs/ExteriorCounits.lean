import Canon.Lemmas.LanglandsSpectral.SL.Proofs.CouniversalBaseChange
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.MarkedHomology

/-!
# Universal counits of exterior products

Let a sheaf `E` on a base have a universal counit `ev^* g ⟶ p^* E` for pullback along a map `ev`
with perfect fibres and along a universally left adjointable projection `p`.  After a strict base
change of `ev` the product of `E` with a sheaf whose pullback comes from the target of `ev` has one
too, as long as restriction is bijective on maps out of the product of `ev^* g` with this sheaf.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.bijective_pullback_comp_of_isPullback`: base change of couniversal arrows.
* `SatakeTheory.hasUniversalCounit_pullback_tensor`: the statement.
-/

universe u

open CategoryTheory DerivedGeometry InfinityCat Simplicial Opposite SSet MonoidalCategory
open DerivedGeometry.Prestack InfinityCat.Operators LanglandsSpectral
open InfinityCat.SymmetricMonoidalInfinityCategory
open scoped Cardinal

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {Y W W₀ Y₀ Q B S : Prestack k} {ev : Y ⟶ W} {s : W₀ ⟶ W} {res : Y₀ ⟶ W₀} {i : Y₀ ⟶ Q} {q : Q ⟶ Y}

/-- Base change of couniversal arrows along a composite. -/
theorem bijective_pullback_comp_of_isPullback
    (hev : ∀ (A : Prestack k) (a : A ⟶ W),
      (∃ y : (dgPoints A : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) →
        InfinityCat.IsCompactlyGenerated.{u} (QCoh (fibreProduct a ev) : SSet.{u + 1}) ∧
          ∀ x : (QCoh (fibreProduct a ev) : SSet.{u + 1}) _⦋0⦌, SSet.IsCardinalCompact.{u} ℵ₀ x ↔
            InfinityCat.IsDualisable (qcohProj (fibreProduct a ev)) x)
    (hs : SSet.leftFibrations s.hom.left)
    (h : IsPullback res.hom.left (i ≫ q).hom.left s.hom.left ev.hom.left)
    {g : qcohHo.obj (op W)} {y : qcohHo.obj (op Y)} {θ : (sheafPullback ev).obj g ⟶ y}
    (hθ : (sheafPullback ev).op.IsUniversalArrowTo (N := op g) θ.op) :
    ∃ e : (sheafPullback res).obj ((sheafPullback s).obj g) =
        (sheafPullback i).obj ((sheafPullback q).obj ((sheafPullback ev).obj g)),
      ∀ Z, Function.Bijective fun φ : Z ⟶ (sheafPullback s).obj g =>
        (sheafPullback res).map φ ≫ eqToHom e ≫
          (sheafPullback i).map ((sheafPullback q).map θ) := by
  have w : res ≫ s = (i ≫ q) ≫ ev := ObjectProperty.hom_ext _ (Over.OverMorphism.ext h.w)
  have key : ∀ (T : qcohHo.obj (op Y) ⥤ qcohHo.obj (op Y₀))
      (_ : T = sheafPullback q ⋙ sheafPullback i)
      (e : sheafPullback ev ⋙ T = sheafPullback s ⋙ sheafPullback res),
      (sheafPullback res).op.IsUniversalArrowTo (N := op ((sheafPullback s).obj g))
        (eqToHom (Functor.congr_obj e g).symm ≫ T.map θ).op →
      ∃ e : (sheafPullback res).obj ((sheafPullback s).obj g) =
        (sheafPullback i).obj ((sheafPullback q).obj ((sheafPullback ev).obj g)),
      ∀ Z, Function.Bijective fun φ : Z ⟶ (sheafPullback s).obj g =>
        (sheafPullback res).map φ ≫ eqToHom e ≫
          (sheafPullback i).map ((sheafPullback q).map θ) := by
    rintro _ rfl e h
    exact ⟨_, (isUniversalArrowTo_op_iff_bijective _).1 h⟩
  have e := sheafPullback_square w.symm
  exact key _ (sheafPullback_comp i q) e
    (isUniversalArrowTo_op_of_isPullback ev hev s hs res (i ≫ q) h w θ hθ e)

omit [SSet.Quasicategory (DGAlgebra k)] in
/-- Unique factorisation through an arrow pulled back twice passes to the monoidal homotopy
categories. -/
theorem exists_bijective_colourPullback {p : Y ⟶ S} {V : qcohHo.obj (op W₀)} {M : qcohHo.obj (op Y)}
    {N : qcohHo.obj (op S)} {θ : M ⟶ (sheafPullback p).obj N}
    {e : (sheafPullback res).obj V = (sheafPullback i).obj ((sheafPullback q).obj M)}
    (h : ∀ Z, Function.Bijective fun φ : Z ⟶ V =>
      (sheafPullback res).map φ ≫ eqToHom e ≫ (sheafPullback i).map ((sheafPullback q).map θ)) :
    ∃ j : (colourPullback res).obj ((toSheafColours W₀).obj V) ≅
        (colourPullback q ⋙ colourPullback i).obj ((toSheafColours Y).obj M),
      ∀ Z, Function.Bijective fun φ : Z ⟶ (toSheafColours W₀).obj V =>
        (colourPullback res).map φ ≫ j.hom ≫
          (colourPullback q ⋙ colourPullback i).map
            ((toSheafColours Y).map θ ≫
              (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback p)).inv.app N) := by
  have : (toSheafColours W₀).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor W₀)
  have : (toSheafColours Y₀).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Y₀)
  let ν {U V : Prestack k} (φ : U ⟶ V) : sheafPullback φ ⋙ toSheafColours U ≅
      toSheafColours V ⋙ colourPullback φ :=
    (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback φ)).symm
  exact exists_bijective_map_comp (T := sheafPullback q ⋙ sheafPullback i) (UA := toSheafColours Y)
    (T' := colourPullback q ⋙ colourPullback i) (ν res)
    (Functor.isoWhiskerLeft (sheafPullback q) (ν i) ≪≫
      Functor.isoWhiskerRight (ν q) (colourPullback i)) (eqToIso e) h
    ((ν p).app N)

/-- **Universal counits of tensor products with pullbacks from the base.** -/
theorem hasUniversalCounit_pullback_tensor {b : Q ⟶ B} {r : B ⟶ S} {p : Y ⟶ S}
    (hev : ∀ (A : Prestack k) (a : A ⟶ W),
      (∃ y : (dgPoints A : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) →
        InfinityCat.IsCompactlyGenerated.{u} (QCoh (fibreProduct a ev) : SSet.{u + 1}) ∧
          ∀ x : (QCoh (fibreProduct a ev) : SSet.{u + 1}) _⦋0⦌, SSet.IsCardinalCompact.{u} ℵ₀ x ↔
            InfinityCat.IsDualisable (qcohProj (fibreProduct a ev)) x)
    (hs : SSet.leftFibrations s.hom.left)
    (h : IsPullback res.hom.left (i ≫ q).hom.left s.hom.left ev.hom.left)
    (hp : IsUniversallyLeftAdjointable p) (hp' : SSet.leftFibrations p.hom.left)
    (sq : IsPullback q.hom.left b.hom.left p.hom.left r.hom.left)
    {g : qcohHo.obj (op W)} {E : qcohHo.obj (op S)}
    {θ : (sheafPullback ev).obj g ⟶ (sheafPullback p).obj E}
    (hθ : (sheafPullback ev).op.IsUniversalArrowTo (N := op g) θ.op)
    (hu : (sheafPullback p).IsUniversalArrowTo θ) {K : sheafColours B}
    (hi : ∀ N : sheafColours B, Function.Bijective ((colourPullback i).map :
      ((colourPullback q).obj ((toSheafColours Y).obj ((sheafPullback ev).obj g)) ⊗
        (colourPullback b).obj K ⟶ (colourPullback b).obj N) → _))
    {P : sheafColours W₀}
    (eP : (colourPullback res).obj P ≅ (colourPullback b ⋙ colourPullback i).obj K)
    {G : sheafColours Y₀ ⥤ sheafColours W₀} (adj : colourPullback res ⊣ G)
    (hadj : ∀ A B, IsIso (adj.projectionMapRight A B)) :
    HasUniversalCounit (colourPullback res) (colourPullback b ⋙ colourPullback i)
      ((colourPullback r).obj ((toSheafColours S).obj E) ⊗ K) := by
  obtain ⟨e₀, hco⟩ := bijective_pullback_comp_of_isPullback hev hs h hθ
  obtain ⟨j, hj⟩ := exists_bijective_colourPullback hco
  obtain ⟨e, _, he⟩ := exists_colourPullback_square
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w) : q ≫ p = b ≫ r)
  have h₂ := isUniversalArrowTo_tensor_restrict hp hp' sq (fun A => ⟨_, he A⟩)
    ((isUniversalArrowTo_colourPullback_iff p θ).2 hu) hi
  have h₃ := bijective_map_comp_map (T := colourPullback q) (T' := colourPullback i) hj
    (e.hom.app ((toSheafColours S).obj E))
  exact hasUniversalCounit_tensor adj (Q := colourPullback b ⋙ colourPullback i) j h₃ h₂ eP

end SatakeTheory

end
