import Canon.Lemmas.AlgebraicGeometry.SubalgebraPoints
import Canon.Lemmas.MainEquivalence.Uniformisation.DiscCentre

/-!
# Frames of bundles over algebras of finite type

Let a bundle be the inverse image of one over an algebra of finite type. Then the value of a frame
on the disc at the centre is defined over a subalgebra of finite type, and so are the values of the
covectors there.

## Main results

* `SatakeTheory.MainEquivalence.exists_frame_of_fg`: frames over algebras of finite type.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  ClassicalLanglands Opposite
open DerivedGeometry.ClassicalPrestack (Covector)
open LanglandsStatement (hopfGroup)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t} {E : BunPoint X (hopfGroup k H)}

/-- **Frames over algebras of finite type**: the value at the centre of a frame of a bundle that
comes from an algebra of finite type is defined over a subalgebra of finite type. -/
theorem exists_frame_of_fg {w : BunPoint X (hopfGroup k H)} [Algebra.FinitePresentation k w.algebra]
    [Algebra.Smooth k H] (g : w ⟶ E) (r : DiscFrame ht E) :
    ∃ S : Subalgebra k E.algebra, S.FG ∧ g.map.hom.range ≤ S ∧
      ∀ {y : BunPoint X (hopfGroup k H)} (m : w ⟶ y) (j : y ⟶ E), m ≫ j = g →
        Function.Injective j.map.hom → S ≤ j.map.hom.range →
        ∃ s : DiscFrame ht y, ∀ {ζ : Covector (X := bunStack X (hopfGroup k H)) y}
          {ξ : Covector (X := bunStack X (hopfGroup k H)) E}, ζ.IsMap j ξ → ∀ v,
            loopForm r ξ (pole (tangentBaseChange j.map.hom v)) =
              j.map.hom (loopForm s ζ (pole v)) := by
  let c (A : CommAlgCat.{u} k) := discCentre k A ≫ discMapOver ht A
  have hc {A B : CommAlgCat.{u} k} (φ : A ⟶ B) :
      c B ≫ X ◁ (algSpec (.of k)).map φ.op = algHomEquivSpec φ.hom ≫ c A := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (discOverMap_discMapOver ht φ).symm).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (discCentre_naturality φ)).trans
      (Category.assoc _ _ _))
  let Q := w.torsor.pullback (c w.algebra)
  have hQ : LocallyOfFinitePresentation Q.tot.hom := by
    have h₁ := Q.locallyOfFinitePresentation
    have h₂ : LocallyOfFinitePresentation ((Spec (.of w.algebra)).asOver (Spec (.of k))).hom :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
        (RingHom.finitePresentation_algebraMap.mpr inferInstance)
    rw [← Over.w Q.proj]
    infer_instance
  have hr : (discCentre k E.algebra ≫ r.hom ≫ g.torsor.hom) ≫ w.torsor.proj =
      algHomEquivSpec g.map.hom ≫ c w.algebra := by
    rw [Category.assoc, Category.assoc, g.torsor.isPullback.w, reassoc_of% r.hom_proj, ← hc]
    exact (Category.assoc _ _ _).symm
  obtain ⟨S, a, hS, ha⟩ : ∃ (S : Subalgebra k E.algebra)
      (a : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Q.tot), S.FG ∧ algHomEquivSpec S.val ≫ a =
        (w.torsor.isPullback_pullbackFst (c w.algebra)).lift _ _ hr :=
    have ⟨S, a, ha⟩ := Scheme.exists_subalgebra_point (A := E.algebra) (X := Q.tot)
      ((w.torsor.isPullback_pullbackFst (c w.algebra)).lift _ _ hr)
    ⟨S.1, a, S.2, ha⟩
  obtain ⟨b, hb⟩ := algHomEquivSpec.surjective (a ≫ Q.proj)
  have hgb : S.val.comp b = g.map.hom := algHomEquivSpec.injective (by
    rw [algHomEquivSpec_comp, hb, reassoc_of% ha]
    exact IsPullback.lift_snd _ _ _ _)
  refine ⟨S, hS, ?_, fun {y} m j hg hj hSj => ?_⟩
  · rw [← hgb]
    rintro _ ⟨z, rfl⟩
    exact (b z).2
  subst hg
  obtain ⟨τ, hτ⟩ : ∃ τ : S →ₐ[k] y.algebra, j.map.hom.comp τ = S.val :=
    ⟨(AlgEquiv.ofInjective j.map.hom hj).symm.toAlgHom.comp (Subalgebra.inclusion hSj),
      AlgHom.ext fun b => congrArg Subtype.val
        ((AlgEquiv.ofInjective _ hj).apply_symm_apply (Subalgebra.inclusion hSj b))⟩
  have hτb : τ.comp b = m.map.hom :=
    AlgHom.ext fun z => hj ((DFunLike.congr_fun hτ _).trans (DFunLike.congr_fun hgb z))
  have hs₀ : (algHomEquivSpec τ ≫ a ≫ w.torsor.pullbackFst (c w.algebra)) ≫ w.torsor.proj =
      c y.algebra ≫ X ◁ (algSpec (.of k)).map m.map.op := by
    rw [hc, ← hτb, algHomEquivSpec_comp, hb, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc]
    exact congrArg (algHomEquivSpec τ ≫ a ≫ ·) (w.torsor.isPullback_pullbackFst (c w.algebra)).w
  obtain ⟨s, hs, hs'⟩ := y.torsor.exists_disc_point (discMapOver ht y.algebra)
    (m.torsor.isPullback.lift_snd _ _ hs₀)
  have hj' : (discOverMap j.map ≫ s) ≫ y.torsor.proj =
      discMapOver ht E.algebra ≫ X ◁ (algSpec (.of k)).map j.map.op := by
    rw [Category.assoc, hs]
    exact discOverMap_discMapOver ht j.map
  let r' : DiscFrame ht E := ⟨j.torsor.isPullback.lift _ _ hj', j.torsor.isPullback.lift_snd _ _ _⟩
  have h₀ : discCentre k E.algebra ≫ r'.hom = discCentre k E.algebra ≫ r.hom := by
    refine (m ≫ j).torsor.isPullback.hom_ext ?_ ?_
    · have h₁ : r'.hom ≫ (m ≫ j).torsor.hom = discOverMap j.map ≫ s ≫ m.torsor.hom :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m.torsor.hom)
          (j.torsor.isPullback.lift_fst _ _ hj')).trans (Category.assoc _ _ _))
      have h₂ : discCentre k y.algebra ≫ s ≫ m.torsor.hom =
          algHomEquivSpec τ ≫ a ≫ w.torsor.pullbackFst (c w.algebra) := by
        rw [reassoc_of% hs']
        exact m.torsor.isPullback.lift_fst _ _ hs₀
      have h₃ : algHomEquivSpec S.val = algHomEquivSpec j.map.hom ≫ algHomEquivSpec τ := by
        rw [← hτ, algHomEquivSpec_comp]
      rw [Category.assoc, Category.assoc, h₁, reassoc_of% discCentre_naturality j.map, h₂,
        ← reassoc_of% h₃, reassoc_of% ha]
      exact (w.torsor.isPullback_pullbackFst (c w.algebra)).lift_fst _ _ hr
    · rw [Category.assoc, Category.assoc, r'.hom_proj, r.hom_proj]
  refine ⟨⟨s, hs⟩, fun {ζ ξ} hζ v => (loopForm_pole_eq h₀ ξ _).trans ?_⟩
  rw [← tangentBaseChange_pole]
  exact loopForm_of_isMap_of_frame (j.torsor.isPullback.lift_fst _ _ hj') hζ _

end SatakeTheory.MainEquivalence

end
