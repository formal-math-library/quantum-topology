import Canon.Lemmas.MainEquivalence.Levels.LevelSections
import Canon.Lemmas.MainEquivalence.Uniformisation.PointsUnder
import Canon.Lemmas.MainEquivalence.Uniformisation.VersalFrames
import Canon.Lemmas.MainEquivalence.Uniformisation.VersalLoops

/-!
# Versal families of bundles with a section on the disc

A versal family of bundles over an affine scheme `Spec C` that maps to a curve has, over a smooth
covering, a section on the disc at the point of the curve, with which it is versal up to arcs that
are `1` to a given order.

## Main results

* `SatakeTheory.MainEquivalence.exists_versal_level`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands LanglandsStatement LanglandsSpectral Opposite SatakeTheory.OpenWindow
open DerivedGeometry.ClassicalPrestack (HasRelativeLifting)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : CommAlgCat.{u} k} {ν : testScheme C ⟶ X}
  {V : X.left.Opens} (hν : ⊤ ≤ ν.left ⁻¹ᵁ V) {s : Γ(X.left, V)}
  (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {E : BunPoint X (hopfGroup k H)} {η : C ⟶ E.algebra}
  (hη : HasRelativeLifting (W := bunStack X (hopfGroup k H)) (w := E) η) (I : Type u) [Fintype I]
  [Nonempty I]

include hη in
/-- **Versal families have sections** on the disc over smooth coverings, and are versal with them up
to arcs of a level. -/
theorem exists_versal_level {m : ℕ} (hm : m ≠ 0) :
    ∃ (Q : BunPoint X (hopfGroup k H)) (n : E ⟶ Q) (r : discOver k Q.algebra ⟶ Q.torsor.tot)
      (hr : r ≫ Q.torsor.proj = movingι hV hs ((pointsUnder hν).obj (Under.mk (η ≫ n.map)))),
      n.map.hom.toRingHom.Smooth ∧ Function.Surjective (PrimeSpectrum.comap n.map.hom.toRingHom) ∧
        (OffPoint.ofTorsor (C := discsUnder hν hV hs I) (A := Under.mk (η ≫ n.map)) Q.torsor r
          hr).IsVersal (thickenings C) fun A => levelArcs (hopfGroup k H) m A.right := by
  let R : Under C := Under.mk η
  let b := movingι hV hs ((pointsUnder hν).obj R)
  obtain ⟨W, v, s₀, hv, hv', hs₀, h⟩ := exists_levelSection (E.torsor.pullback b) hm
  let v' : R ⟶ Under.mk (η ≫ v) := Under.homMk v rfl
  let Q : BunPoint X (hopfGroup k H) := ⟨W, E.torsor.pullback (X ◁ testHom v)⟩
  let n : E ⟶ Q := ⟨v, .ofPullback _ _⟩
  have hb : discOverMap v ≫ b =
      movingι hV hs ((pointsUnder hν).obj (Under.mk (η ≫ v))) ≫ X ◁ testHom v :=
    movingι_naturality hV hs ((pointsUnder hν).map v')
  let r : discOver k W ⟶ Q.torsor.tot := n.torsor.isPullback.lift (s₀ ≫ E.torsor.pullbackFst b)
    (movingι hV hs ((pointsUnder hν).obj (Under.mk (η ≫ v)))) (by
      rw [Category.assoc, E.torsor.pullbackFst_proj, reassoc_of% hs₀, hb])
  have hr : r ≫ n.torsor.hom = s₀ ≫ E.torsor.pullbackFst b := n.torsor.isPullback.lift_fst _ _ _
  refine ⟨Q, n, r, n.torsor.isPullback.lift_snd _ _ _, hv, hv', ?_⟩
  refine isVersal_ofTorsor (C := discsUnder hν hV hs I) v' n.torsor _ ?_ ?_
  · intro A A₀ f hf N N₀ q w₀ t₀
    obtain ⟨g, hg, hg'⟩ := hη (t := ⟨A.right, N⟩) (t₀ := ⟨A₀.right, N₀⟩) ⟨f.right, q⟩ hf.1 hf.2
      ⟨w₀.right, t₀⟩ A.hom ((Under.w f).trans (Under.w w₀).symm)
    exact ⟨Under.homMk g.map hg', g.torsor, Under.UnderMorphism.ext (congrArg BunPoint.Hom.map hg),
      congrArg (fun z => z.torsor.hom) hg⟩
  · intro A A₀ f hf i w₀ hi τ hτ hτ₀
    let hP := E.torsor.isPullback_pullbackFst b
    let τ' := hP.lift τ (discOverMap i.right) hτ
    have h₁ : τ' ≫ E.torsor.pullbackFst b = τ := hP.lift_fst _ _ _
    have h₂ : τ' ≫ (E.torsor.pullback b).proj = discOverMap i.right := hP.lift_snd _ _ _
    have hi' : i.right ≫ f.right = v ≫ w₀.right := congrArg (fun z => z.right) hi
    have h₃ : discOverMap f.right ≫ τ' = discOverMap w₀.right ≫ s₀ := by
      refine hP.hom_ext ?_ ?_
      · rw [Category.assoc, h₁, Category.assoc, ← hr]
        exact hτ₀
      · rw [Category.assoc, h₂, Category.assoc, hs₀, ← discOverMap_comp, ← discOverMap_comp, hi']
    obtain ⟨w, hw, hw', a, ha, hτa⟩ := h f.right hf.1 i.right w₀.right hi' τ' h₂ h₃
    refine ⟨Under.homMk w ?_, Under.UnderMorphism.ext hw, Under.UnderMorphism.ext hw', a, ha, ?_⟩
    · exact (Category.assoc _ _ _).trans ((congrArg (η ≫ ·) hw).trans (Under.w i))
    · have h₄ := SchemeTorsor.lift_act_comp_hom (.ofPullback E.torsor b) τ' a
      have h₅ : τ' ≫ (SchemeTorsor.MapOver.ofPullback E.torsor b).hom = τ := h₁
      rw [h₅, hτa, Category.assoc] at h₄
      exact h₄.symm.trans (congrArg (discOverMap w ≫ ·) hr.symm)

end SatakeTheory.MainEquivalence

end
