import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.HomCongr

/-!
# Couniversal arrows from adjunctions

Let `RB` and `RA` be right adjoint to `PB` and `PA`.  If `PA` and `PB` correspond under an
equivalence on the values of a left adjoint functor `Φ`, then values of `RB` and `RA` at
corresponding objects have the same parts for `Φ`, naturally.

## Main results

* `SatakeTheory.Tori.exists_parts_of_adjunctions`: the parts;
* `SatakeTheory.Tori.exists_natTrans_couniversal_of_adjunction`: the counit before an equivalence.
-/

open CategoryTheory

namespace SatakeTheory.Tori

variable {𝓜 C D A B : Type*} [Category* 𝓜] [Category* C] [Category* D] [Category* A] [Category* B]
  {PB : C ⥤ B} {RB : B ⥤ C} (adjB : PB ⊣ RB) {QB : 𝓜 ⥤ B}

include adjB in
/-- **The counit before an equivalence** is a natural family of couniversal arrows. -/
theorem exists_natTrans_couniversal_of_adjunction {P : C ⥤ D} {K : D ⥤ B} [K.Full] [K.Faithful]
    {Q : 𝓜 ⥤ D} (p : P ⋙ K ≅ PB) (q : Q ⋙ K ≅ QB) :
    ∃ v : (QB ⋙ RB) ⋙ P ⟶ Q, ∀ M N, Function.Bijective fun g : N ⟶ (QB ⋙ RB).obj M =>
      P.map g ≫ v.app M := by
  choose v hv using fun M => K.map_surjective
    (p.hom.app (RB.obj (QB.obj M)) ≫ adjB.counit.app (QB.obj M) ≫ q.inv.app M)
  refine ⟨⟨v, fun {M M'} m => K.map_injective ?_⟩, fun M N => ?_⟩
  · have hp := p.hom.naturality (RB.map (QB.map m))
    have hq := q.inv.naturality m
    simp only [Functor.comp_map] at hp hq
    simp [hv, reassoc_of% hp, hq]
  · have hK : Function.Bijective fun g : P.obj N ⟶ Q.obj M => K.map g :=
      ⟨K.map_injective, K.map_surjective⟩
    refine (Function.Bijective.of_comp_iff' hK _).1 (Eq.mp (congrArg Function.Bijective
      (funext fun g => ?_)) (((p.symm.app N).homCongr (q.symm.app M)).bijective.comp
        (adjB.homEquiv N (QB.obj M)).symm.bijective))
    have hp := p.hom.naturality g
    simp only [Functor.comp_map] at hp
    simp [hv, reassoc_of% hp, Adjunction.homEquiv_counit, Iso.homCongr]

variable {PA : C ⥤ A} {RA : A ⥤ C} (adjA : PA ⊣ RA) {QA : 𝓜 ⥤ A} {T : B ⥤ A} [T.IsEquivalence]
  (h₀ : QB ⋙ T ≅ QA) {Φ : D ⥤ C} [Φ.IsLeftAdjoint] (h₁ : Φ ⋙ PA ≅ (Φ ⋙ PB) ⋙ T)

include adjB adjA h₀ h₁ in
/-- **Parts of the values of right adjoints** whose left adjoints correspond on the values of a
functor. -/
theorem exists_parts_of_adjunctions :
    ∃ (E : 𝓜 ⥤ D) (a : E ⋙ Φ ⟶ QB ⋙ RB) (b : E ⋙ Φ ⟶ QA ⋙ RA),
      (∀ M N, Function.Bijective fun g : N ⟶ E.obj M => Φ.map g ≫ a.app M) ∧
        ∀ M N, Function.Bijective fun g : N ⟶ E.obj M => Φ.map g ≫ b.app M := by
  let adj := Adjunction.ofIsLeftAdjoint Φ
  let a : (QB ⋙ RB ⋙ Φ.rightAdjoint) ⋙ Φ ⟶ QB ⋙ RB := Functor.whiskerLeft (QB ⋙ RB) adj.counit
  have ha M N : Function.Bijective fun g : N ⟶ (QB ⋙ RB ⋙ Φ.rightAdjoint).obj M =>
      Φ.map g ≫ a.app M :=
    (congrArg Function.Bijective (funext fun g => adj.homEquiv_counit _ _ g)).mp
      (adj.homEquiv N (RB.obj (QB.obj M))).symm.bijective
  let θ : (QB ⋙ RB ⋙ Φ.rightAdjoint) ⋙ Φ ⋙ PA ⟶ QA :=
    Functor.whiskerLeft _ h₁.hom ≫ Functor.whiskerRight (Functor.whiskerRight a PB ≫
      Functor.whiskerLeft QB adjB.counit) T ≫ h₀.hom
  have hθ M N : Function.Bijective fun g : N ⟶ (QB ⋙ RB ⋙ Φ.rightAdjoint).obj M =>
      PA.map (Φ.map g) ≫ θ.app M := by
    have hT : Function.Bijective fun g : PB.obj (Φ.obj N) ⟶ QB.obj M => T.map g :=
      ⟨T.map_injective, T.map_surjective⟩
    refine Eq.mp (congrArg Function.Bijective (funext fun g => ?_))
      (((h₁.symm.app N).homCongr (h₀.app M)).bijective.comp
        (hT.comp ((adjB.homEquiv _ _).symm.bijective.comp (ha M N))))
    have hn := h₁.hom.naturality g
    simp only [Functor.comp_map] at hn
    simp [θ, reassoc_of% hn, Adjunction.homEquiv_counit, Iso.homCongr]
  refine ⟨_, a, ⟨fun M => adjA.homEquiv _ _ (θ.app M), fun {M M'} m => ?_⟩, ha, fun M N => ?_⟩
  · have hn := θ.naturality m
    simp only [Functor.comp_map] at hn
    refine (adjA.homEquiv_naturality_left _ _).symm.trans (Eq.trans ?_
      (adjA.homEquiv_naturality_right _ _))
    exact congrArg _ hn
  · exact (congrArg Function.Bijective (funext fun g => adjA.homEquiv_naturality_left _ _)).mp
      ((adjA.homEquiv _ _).bijective.comp (hθ M N))

end SatakeTheory.Tori
