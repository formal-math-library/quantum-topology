import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.MovedPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.MovedTorsors

/-!
# Bundles with a frame that move with a point

A bundle with a frame on the disc around a point of the curve may be deformed together with the
point and the frame, constant off the point.  The modifications of the deformed bundle by a loop
with constant coefficients have values of covectors that are given by residue forms.

## Main results

* `SatakeTheory.CoarseFunctor.exists_movedFrame`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open DerivedGeometry.ClassicalPrestack
open scoped LaurentSeries

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))} {V : X.left.Opens}
  [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {s : Γ(X.left, V)} (hV : IsAffineOpen V)
  (hs : IsCoordinate X.hom s) {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
  (hx : ⊤ ≤ x.left ⁻¹ᵁ V)

/-- **A torsor with a frame on the disc around a point, reglued by a loop.** -/
abbrev LoopGlued {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme R)}
    {σ : discOver k R ⟶ E.tot} (hσ : σ ≫ E.proj = (pointCover hx hV hs).discι)
    (γ : LoopGroup k H R) :=
  (pointCover hx hV hs).Glued _ (lift ((pointCover hx hV hs).puncturedFrame E hσ)
    (groupPoint (A := .of k (R : Type u)⸨X⸩) γ) ≫ (E.pullback (pointCover hx hV hs).offι).act)

/-- **A bundle with a frame moves with a point**, in the direction `v` of the frame and `a` of the
coordinate: the covectors of its modifications by constant loops `γ` have the values of the residue
form at `Ad γ⁻¹ (v - a γ' γ⁻¹)`. -/
theorem exists_movedFrame
    {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme R)}
    {σ : discOver k R ⟶ E.tot} (hσ : σ ≫ E.proj = (pointCover hx hV hs).discι)
    (v : tangentSpace k H (R : Type u)⸨X⸩) (a : R) :
    ∃ (x' : testScheme (dual R) ⟶ X) (hx' : ⊤ ≤ x'.left ⁻¹ᵁ V)
      (E' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme (dual R)))
      (n : MapOver (X ◁ testHom (dualπ R)) E E') (σ' : discOver k (dual R) ⟶ E'.tot)
      (hσ' : σ' ≫ E'.proj = (pointCover hx' hV hs).discι), testHom (dualπ R) ≫ x' = x ∧
      discOverMap (dualπ R) ≫ σ' = σ ≫ n.hom ∧
      ∀ (γ : LoopGroup k H R) (S : LoopGlued hV hs hx hσ γ)
        (S' : LoopGlued hV hs hx' hσ'
          (pointsMap k H (LaurentSeries.mapCoeffAlgHom (dualι R).hom) γ))
        (η : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k))))
          (bunPoint R S.torsor)) (n' : MapOver (X ◁ testHom (dualπ R)) S.torsor S'.torsor)
        {o : (pointCover hx hV hs).off ⟶ (pointCover hx' hV hs).off}
        (m : MapOver o (E.pullback (pointCover hx hV hs).offι)
          (E'.pullback (pointCover hx' hV hs).offι)),
        o ≫ (pointCover hx' hV hs).offι =
          (pointCover hx hV hs).offι ≫ X ◁ testHom (dualπ R) →
        m.hom ≫ E'.pullbackFst _ = E.pullbackFst _ ≫ n.hom →
        S.off.hom ≫ n'.hom = m.hom ≫ S'.off.hom →
        deformationValue η n' = pointForm hV hs hx S.frame_proj η (tangentAdjoint γ⁻¹
          (v - (laurentConst R).hom a • velocity (LaurentSeries.derivationT k R) γ)) := by
  obtain ⟨x', hx', f, i, hx₀, hf, hi, hi'⟩ := exists_movedCover hV hs hx a
  let c : CommAlgCat.of k (R : Type u)⸨X⸩ ⟶ CommAlgCat.of k (dual R : Type u)⸨X⸩ :=
    CommAlgCat.ofHom (LaurentSeries.mapCoeffAlgHom (dualι R).hom)
  let π : CommAlgCat.of k (dual R : Type u)⸨X⸩ ⟶ CommAlgCat.of k (R : Type u)⸨X⸩ :=
    CommAlgCat.ofHom (LaurentSeries.mapCoeffAlgHom (dualπ R).hom)
  have he := laurentConst_eps_mul_eps R
  have h₁ : i.punctured ≫ f.punctured = 𝟙 _ := by
    rw [hi', hf]
    exact puncturedDiscOverMap_moveLaurent a
  obtain ⟨E', n, σ', hσ', b, hn, hb, hm⟩ := DiscCover.exists_movedTorsor f i hσ
    (g := groupPoint (smallPoint c he v)) h₁ (by
      rw [hi']
      exact (testHom_groupPoint π _).trans ((congrArg groupPoint
        (pointsMap_smallPoint c he (mapCoeffAlgHom_eps R) v)).trans groupPoint_one))
  refine ⟨x', hx', E', n, σ', hσ', hx₀, (congrArg (· ≫ σ') hi.symm).trans hn,
    fun γ S S' η n' o m ho hmn hn' ↦ ?_⟩
  let w := tangentAdjoint γ⁻¹
    (v - (laurentConst R).hom a • velocity (LaurentSeries.derivationT k R) γ)
  have hl := DiscCover.closed_loop (H := H) (C := pointCover hx hV hs) (laurentConst R) (𝟙 _)
    (pointCover_puncι_snd hV hs hx) w
  have h₂ : f.toThick.punctured ≫ DiscCover.loop (C := pointCover hx hV hs) (laurentConst R) (𝟙 _)
      (pointCover_puncι_snd hV hs hx) w = 𝟙 _ ≫ groupPoint (smallPoint (moveLaurent a) he w) :=
    DiscCover.toThick_comp_loop (moveLaurent a) he f (laurentConst R) _ rfl
      (laurentConst_comp_moveLaurent a) ((Category.comp_id _).trans
        (hf.trans (Category.id_comp _).symm)) (pointCover_puncι_snd hV hs hx') w
  have h₃ : f.punctured ≫ groupPoint (A := .of k (R : Type u)⸨X⸩) γ =
      groupPoint (pointsMap k H (moveLaurent a).hom γ) :=
    (congrArg (· ≫ groupPoint (A := .of k (R : Type u)⸨X⸩) γ) hf).trans (testHom_groupPoint _ _)
  have h₄ := flowFor_mul c he ((laurentConst R).hom a • LaurentSeries.derivationT k R) γ v
  rw [velocity_smul] at h₄
  refine (DiscCover.deformationValue_eq_loopValue_ofFrame f
    ((pointCover hx' hV hs).puncturedFrame_proj E' hσ') b hb S S' η hl ?_ n' ho m
    (hm m ho hmn) hn').trans rfl
  rw [h₃, h₂, Category.id_comp]
  exact (groupPoint_mul _ _).symm.trans ((congrArg groupPoint h₄.symm).trans (groupPoint_mul _ _))

end SatakeTheory.CoarseFunctor
