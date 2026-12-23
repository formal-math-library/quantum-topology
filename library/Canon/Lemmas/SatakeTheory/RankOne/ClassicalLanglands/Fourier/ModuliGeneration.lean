import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.TorsorCoordinates
import Canon.Lemmas.ClassicalLanglands.Connection.ConnectionFunctor
import Canon.Lemmas.ClassicalLanglands.Connection.ConnectionTorsor
import Canon.Lemmas.ClassicalLanglands.Fourier.FibrationCoordinates
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.FibrationGeneration

/-!
# Inverse images generate along the moduli of connections

If `V` represents the connections on the pullbacks of an invertible module `M` on `A × B`, the
tuples of functions translating one tautological family to the other are coordinates on `V ×_B V`
which vanish on the diagonal. So when `V ⟶ B` is flat and affine, inverse images along it generate
the derived category of quasi-coherent modules of `V` as a triangulated category.

## Main results

* `ClassicalLanglands.exists_coordinates_connectionFunctor`: the coordinates.
* `ClassicalLanglands.triangulatedGenerates_qcPullback_point`: generation.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry CategoryTheory Limits MonoidalCategory
  CartesianMonoidalCategory Opposite DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands

open _root_.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] {A B : Over (Spec (CommRingCat.of k))} [GrpObj A]
  [IsAbelianVariety A] [IsCommMonObj A] (F : InvariantFrame A) {M : (A ⊗ B).left.Modules}
  (hM : Scheme.Modules.IsInvertible M) {V : Over B.left}
  (e : (connectionFunctor F hM).RepresentableBy V)

include e in
/-- The fibre square of the moduli of connections has coordinates over the second factor vanishing
on the diagonal, translating the second tautological family of derivatives to the first. -/
theorem exists_coordinates_connectionFunctor {P : Scheme.{u}} {p₁ p₂ : P ⟶ V.left}
    (H : IsPullback p₁ p₂ V.hom V.hom) {Δ : V.left ⟶ P} (h₁ : Δ ≫ p₁ = 𝟙 _)
    (h₂ : Δ ≫ p₂ = 𝟙 _) :
    ∃ δ : Fin F.rank → Γ(P, ⊤),
      FrameDerivative.translate (e.homEquiv (Over.homMk p₂ rfl : Over.mk (p₂ ≫ V.hom) ⟶ V)) δ =
        e.homEquiv (Over.homMk p₁ H.w) ∧
      (∀ i, Δ.appTop (δ i) = 0) ∧ Scheme.Modules.IsCoordinates p₂ δ := by
  let act : ∀ Y : Over B.left, (ULift.{u} (Fin F.rank) → Γ(Y.left, ⊤)) →
      (connectionFunctor F hM).obj (op Y) → (connectionFunctor F hM).obj (op Y) :=
    fun Y v a => FrameDerivative.translate a fun i => v ⟨i⟩
  have hnat : ∀ {Y Z : Over B.left} (g : Y ⟶ Z) (v : ULift.{u} (Fin F.rank) → Γ(Z.left, ⊤))
      (a : (connectionFunctor F hM).obj (op Z)), (connectionFunctor F hM).map g.op (act Z v a) =
        act Y (fun i => g.left.appTop (v i)) ((connectionFunctor F hM).map g.op a) :=
    fun {Y Z} g v a => restrictDerivatives_eq F hM g
      ((isPullbackDerivative_restrictDerivatives F hM g a).translate hM fun i => v ⟨i⟩)
  have hbij : ∀ (Y : Over B.left) (a : (connectionFunctor F hM).obj (op Y)),
      Function.Bijective fun v => act Y v a := fun Y a =>
    (FrameDerivative.bijective_translate (hM.pullback _) a).comp
      ((Equiv.ulift.arrowCongr (Equiv.refl _)).bijective)
  have hzero : ∀ (Y : Over B.left) (a : (connectionFunctor F hM).obj (op Y)), act Y 0 a = a :=
    fun Y a => FrameDerivative.ext (funext fun i => funext fun W => AddMonoidHom.ext fun s => by
      rw [FrameDerivative.translate_apply]
      simp only [pullGlobal, pullSection, Pi.zero_apply]
      exact (congrArg (a.op i W s + ·) ((congrArg (· • s) (map_zero _)).trans
        (zero_smul _ s))).trans
        (add_zero _))
  obtain ⟨δ, hδ, hδ₀, hiso⟩ := RepresentableLocal.exists_coordinates_of_representableBy
    (ULift.{u} (Fin F.rank)) e act hnat hbij hzero H h₁ h₂
  exact ⟨fun i => δ ⟨i⟩, hδ, fun i => hδ₀ ⟨i⟩,
    @Scheme.Modules.isCoordinates_of_isIso_homOfVector _ _ p₂ _ (fun i => δ ⟨i⟩) hiso⟩

include e in
/-- When `V ⟶ B` is flat and affine, inverse images along it generate the derived category of
quasi-coherent modules of `V` as a triangulated category. -/
theorem triangulatedGenerates_qcPullback_point [IsAffineHom (point V).left]
    [Flat (point V).left]
    [HasDerivedCategory.{w'} (Scheme.Modules.qcProp ((Over.map B.hom).obj V).left).FullSubcategory]
    [HasDerivedCategory.{w} (Scheme.Modules.qcProp B.left).FullSubcategory] :
    ObjectProperty.TriangulatedGenerates
      (Scheme.Modules.qcPullback (point V).left).mapDerivedCategory.essImage := by
  have H : IsPullback (pullback.fst V.hom V.hom) (pullback.snd V.hom V.hom) V.hom V.hom :=
    IsPullback.of_hasPullback _ _
  obtain ⟨δ, -, hδ₀, hδ⟩ := exists_coordinates_connectionFunctor F hM e H
    (pullback.lift_fst (𝟙 V.left) (𝟙 V.left) rfl) (pullback.lift_snd _ _ _)
  have : IsAffineHom (pullback.fst V.hom V.hom) :=
    MorphismProperty.of_isPullback H.flip (inferInstanceAs (IsAffineHom (point V).left))
  exact Scheme.Modules.triangulatedGenerates_qcPullback (π := (point V).left) δ hδ H
    (pullback.lift_fst (𝟙 V.left) (𝟙 V.left) rfl) (pullback.lift_snd _ _ _) hδ₀

end SatakeTheory.RankOne.ClassicalLanglands

end
