import Canon.Lemmas.LanglandsSpectral.SL.Proofs.CouniversalBaseChange
import Canon.Lemmas.SatakeTheory.Tori.Characters.Couniversal
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.ClassTensor

/-!
# Base change of the parts of a pushforward

Let `σ : T ⟶ Y` and its composite with `p : Y ⟶ D` have perfect fibres over affines, and let `V` be
a pushforward along `σ`.  An arrow `O ⊗ p^* E ⟶ V` through which all arrows out of tensor products
with the line bundle `O` factor uniquely restricts along a left fibration `D₀ ⟶ D` to one with the
same property.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10.

## Main results

* `SatakeTheory.Tori.exists_iso_couniversal_restrict`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat MonoidalCategory
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
open scoped Cardinal

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k]

/-- The fibres over affines have compactly generated sheaves, the compact ones dualisable. -/
abbrev HasPerfectFibres {Y W : Prestack k} (f : Y ⟶ W) : Prop :=
  ∀ (A : Prestack k) (a : A ⟶ W), (∃ y : (dgPoints A : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) →
    InfinityCat.IsCompactlyGenerated.{u} (QCoh (fibreProduct a f) : SSet.{u + 1}) ∧
      ∀ x : (QCoh (fibreProduct a f) : SSet.{u + 1}) _⦋0⦌, SSet.IsCardinalCompact.{u} ℵ₀ x ↔
        InfinityCat.IsDualisable (qcohProj (fibreProduct a f)) x

/-- Base change of couniversal arrows along a map with perfect fibres, for functors equal to the
pullbacks. -/
theorem couniversal_of_isPullback {Y W W₀ Y₀ : Prestack k} {f : Y ⟶ W} (hf : HasPerfectFibres f)
    {s : W₀ ⟶ W} (hs : SSet.leftFibrations s.hom.left) {f₀ : Y₀ ⟶ W₀} {t : Y₀ ⟶ Y}
    (h : IsPullback f₀.hom.left t.hom.left s.hom.left f.hom.left) (w : f₀ ≫ s = t ≫ f)
    {F : qcohHo.obj (op W) ⥤ qcohHo.obj (op Y)} (hF : F = sheafPullback f)
    {F₀ : qcohHo.obj (op W₀) ⥤ qcohHo.obj (op Y₀)} (hF₀ : F₀ = sheafPullback f₀)
    (e : F ⋙ sheafPullback t = sheafPullback s ⋙ F₀) {M : qcohHo.obj (op W)}
    {y : qcohHo.obj (op Y)} (q : F.obj M ⟶ y)
    (hq : ∀ Z, Function.Bijective fun φ : Z ⟶ M => F.map φ ≫ q) :
    ∀ Z, Function.Bijective fun φ : Z ⟶ (sheafPullback s).obj M =>
      F₀.map φ ≫ eqToHom (Functor.congr_obj e M).symm ≫ (sheafPullback t).map q := by
  have := quasicategory_dgAlgebra k
  subst hF hF₀
  exact (isUniversalArrowTo_op_iff_bijective _).1 (isUniversalArrowTo_op_of_isPullback f hf s hs f₀
    t h w q ((isUniversalArrowTo_op_iff_bijective q).2 hq) e)

variable {Y D T Y₀ D₀ T₀ : Prestack k} {p : Y ⟶ D} {σ : T ⟶ Y} {p₀ : Y₀ ⟶ D₀} {σ₀ : T₀ ⟶ Y₀}
  {s : D₀ ⟶ D} {t : Y₀ ⟶ Y} {r : T₀ ⟶ T} (hs : SSet.leftFibrations s.hom.left)
  (hY : IsPullback p₀.hom.left t.hom.left s.hom.left p.hom.left)
  (hT : IsPullback σ₀.hom.left r.hom.left t.hom.left σ.hom.left)
  (wY : p₀ ≫ s = t ≫ p) (wT : σ₀ ≫ t = r ≫ σ)
  (hσ : HasPerfectFibres σ) (hq : HasPerfectFibres (σ ≫ p))

include hs hY hT wY wT hσ hq in
/-- **Base change of the parts of a pushforward.** -/
theorem exists_iso_couniversal_restrict (c : (SheafClasses Y)ˣ) :
    ∃ θ : (sheafPullback p ⋙ tensorClass (c : SheafClasses Y)) ⋙ sheafPullback t ≅
        sheafPullback s ⋙ sheafPullback p₀ ⋙ tensorClass (pullbackClass t (c : SheafClasses Y)),
      ∀ {V : qcohHo.obj (op Y)} {L : qcohHo.obj (op T)} (v : (sheafPullback σ).obj V ⟶ L),
        (∀ Z, Function.Bijective fun φ : Z ⟶ V => (sheafPullback σ).map φ ≫ v) →
        ∀ {E : qcohHo.obj (op D)}
          (a : (sheafPullback p ⋙ tensorClass (c : SheafClasses Y)).obj E ⟶ V),
          (∀ Z, Function.Bijective fun φ : Z ⟶ E =>
            (sheafPullback p ⋙ tensorClass (c : SheafClasses Y)).map φ ≫ a) →
          ∀ Z, Function.Bijective fun φ : Z ⟶ (sheafPullback s).obj E =>
            (sheafPullback p₀ ⋙ tensorClass (pullbackClass t (c : SheafClasses Y))).map φ ≫
              θ.inv.app E ≫ (sheafPullback t).map a := by
  obtain ⟨κ⟩ := nonempty_tensorClass_comp_sheafPullback_iso t (c : SheafClasses Y)
  obtain ⟨κ'⟩ := nonempty_tensorClass_comp_sheafPullback_iso σ (c : SheafClasses Y)
  have : (tensorClass (pullbackClass σ (c : SheafClasses Y))).IsEquivalence :=
    isEquivalence_tensorClass (Units.map (pullbackClass σ) c)
  have : (tensorClass (pullbackClass t (c : SheafClasses Y))).IsEquivalence :=
    isEquivalence_tensorClass (Units.map (pullbackClass t) c)
  have ht : SSet.leftFibrations t.hom.left :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hY hs
  have e : sheafPullback p ⋙ sheafPullback t = sheafPullback s ⋙ sheafPullback p₀ :=
    sheafPullback_square wY.symm
  have e' : sheafPullback σ ⋙ sheafPullback r = sheafPullback t ⋙ sheafPullback σ₀ :=
    sheafPullback_square wT.symm
  have h₁ : ∀ {V : qcohHo.obj (op Y)} {L : qcohHo.obj (op T)} (v : (sheafPullback σ).obj V ⟶ L),
      (∀ Z, Function.Bijective fun φ : Z ⟶ V => (sheafPullback σ).map φ ≫ v) →
        ∀ Z, Function.Bijective fun φ : Z ⟶ (sheafPullback t).obj V =>
          (sheafPullback σ₀).map φ ≫ eqToHom (Functor.congr_obj e' V).symm ≫
            (sheafPullback r).map v :=
    fun v hv => couniversal_of_isPullback hσ ht hT wT rfl rfl e' v hv
  have e₂ : (sheafPullback p ⋙ sheafPullback σ) ⋙ sheafPullback r =
      sheafPullback s ⋙ sheafPullback p₀ ⋙ sheafPullback σ₀ := by
    rw [Functor.assoc, e', ← Functor.assoc, e, Functor.assoc]
  have h₂ : ∀ {M : qcohHo.obj (op D)} {L : qcohHo.obj (op T)}
      (q : (sheafPullback p ⋙ sheafPullback σ).obj M ⟶ L),
      (∀ Z, Function.Bijective fun φ : Z ⟶ M => (sheafPullback p ⋙ sheafPullback σ).map φ ≫ q) →
        ∀ Z, Function.Bijective fun φ : Z ⟶ (sheafPullback s).obj M =>
          (sheafPullback p₀ ⋙ sheafPullback σ₀).map φ ≫ eqToHom (Functor.congr_obj e₂ M).symm ≫
            (sheafPullback r).map q :=
    fun q hq' => couniversal_of_isPullback hq hs (hT.paste_horiz hY)
      (by rw [Category.assoc, wY, ← Category.assoc, wT, Category.assoc])
      (sheafPullback_comp _ _).symm (sheafPullback_comp _ _).symm e₂ q hq'
  exact exists_iso_couniversal e e' κ κ' h₁ h₂

end SatakeTheory.Tori

end
