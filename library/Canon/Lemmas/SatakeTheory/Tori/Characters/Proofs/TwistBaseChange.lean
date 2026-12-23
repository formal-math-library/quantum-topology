import Canon.Lemmas.SatakeTheory.Tori.Characters.CouniversalFamilies
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.LineBaseChange

/-!
# Base change of twisted families of couniversal arrows

A natural family of couniversal arrows of pullback followed by the tensor product with a line bundle
restricts along left fibrations to one of the same kind, if the fibres have perfect sheaves.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10.

## Main results

* `SatakeTheory.Tori.exists_natTrans_couniversal_restrict`
-/

universe u

open CategoryTheory Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {Y W W₀ Y₀ : Prestack k} {f : Y ⟶ W}
  (hf : HasPerfectFibres f) {s : W₀ ⟶ W} (hs : SSet.leftFibrations s.hom.left) {f₀ : Y₀ ⟶ W₀}
  {t : Y₀ ⟶ Y} (h : IsPullback f₀.hom.left t.hom.left s.hom.left f.hom.left) (w : f₀ ≫ s = t ≫ f)
  (c : (SheafClasses Y)ˣ) {𝓜 : Type*} [Category* 𝓜] {E : 𝓜 ⥤ qcohHo.obj (op W)}
  {Q : 𝓜 ⥤ qcohHo.obj (op Y)}

include hf hs h w in
/-- **Twisted families of couniversal arrows restrict** along left fibrations. -/
theorem exists_natTrans_couniversal_restrict
    (e : E ⋙ sheafPullback f ⋙ tensorClass (c : SheafClasses Y) ⟶ Q) (he : ∀ M N, Function.Bijective
      fun φ : N ⟶ E.obj M => (sheafPullback f ⋙ tensorClass (c : SheafClasses Y)).map φ ≫ e.app M) :
    ∃ e' : (E ⋙ sheafPullback s) ⋙ sheafPullback f₀ ⋙
        tensorClass (pullbackClass t (c : SheafClasses Y)) ⟶ Q ⋙ sheafPullback t,
      ∀ M N, Function.Bijective fun φ : N ⟶ (E ⋙ sheafPullback s).obj M =>
        (sheafPullback f₀ ⋙ tensorClass (pullbackClass t (c : SheafClasses Y))).map φ ≫
          e'.app M := by
  obtain ⟨κ⟩ := nonempty_tensorClass_comp_sheafPullback_iso t (c : SheafClasses Y)
  have : (tensorClass (c : SheafClasses Y)).IsEquivalence := isEquivalence_tensorClass c
  have : (tensorClass (pullbackClass t (c : SheafClasses Y))).IsEquivalence :=
    isEquivalence_tensorClass (Units.map (pullbackClass t) c)
  have e₀ : sheafPullback f ⋙ sheafPullback t = sheafPullback s ⋙ sheafPullback f₀ :=
    sheafPullback_square w.symm
  exact exists_natTrans_couniversal_square e₀ κ
    (fun η hη => couniversal_of_isPullback hf hs h w rfl rfl e₀ η hη) e he

end SatakeTheory.Tori

end
